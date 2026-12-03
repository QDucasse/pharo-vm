/*
 * RISC-V JITDomain: turns the extension on for the VM process, through the
 * PR_RISCV_JITDOMAIN prctl.
 *
 * VM code runs in domain 0, generated code in domain 1: the VM enters it with
 * a domain call, and it leaves through the gates with domain calls back. For
 * now both have every right on every key, so the domain transitions are
 * checked (pads, labels, gates, the domain return stack) but no access is
 * restricted yet.
 *
 * Each memory page carries a key, which selects the rights of a domain on it:
 *   K_VM      0  everything not listed below: VM code and data, libc, the C
 *                stack, the stack page structs, the gates' globals
 *   K_HEAP    1  the Spur heap and the Smalltalk stack pages
 *   K_GLOBALS 2  the globals machine code reaches (jitDomainGlobals' first page)
 *   K_CODE    3  the code zone, except the gate area
 *   K_GATES   4  the gate area at the start of the code zone
 *   K_DRS     7  the domain return stacks, which QEMU keys itself
 */

#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#include "pharovm/pharo.h"
#include "pharovm/debug.h"

#define PR_RISCV_JITDOMAIN        0x4A444F4D  /* "JDOM" */
#define PR_JITDOMAIN_ENABLE       1
#define PR_JITDOMAIN_SET_MATRICES 2
#define PR_JITDOMAIN_DRS_ALLOC    4

#define JD_NDOMS  8
#define JD_DRSKEY 7         /* never accessible to any domain */
#define JD_RWX    7         /* {X, W, R} */

#define JD_DOM_VM  0
#define JD_DOM_JIT 1

#define JD_KEY_HEAP    1
#define JD_KEY_GLOBALS 2
#define JD_KEY_CODE    3
#define JD_KEY_GATES   4

/* The size of jitDomainGlobals' pages (JITDOMAIN_GLOBALS_PAGE_SIZE in the generated sources) */
#define JD_GLOBALS_PAGE_SIZE 4096

extern usqInt varBaseAddress(void);

/* Whether jitdomainEnable has run: before, there are no keys to tag pages with */
static int jitdomainEnabled;

struct jitdomain_matrices {
	uint64_t drights[3];    /* {X, W, R} per (domain, key), 3 bits each */
	uint64_t dtarget;       /* typed-access target per domain, 3 bits each */
	uint64_t dgate;         /* allowed domcall targets per domain, 8 bits each */
};

static void
setRights(struct jitdomain_matrices *m, unsigned dom, unsigned key, unsigned rights)
{
	for (unsigned b = 0; b < 3; b++) {
		unsigned bit = 3 * (JD_NDOMS * dom + key) + b;
		if ((rights >> b) & 1)
			m->drights[bit / 64] |= 1ULL << (bit % 64);
	}
}

static int
jdPrctl(unsigned long op, unsigned long arg)
{
	return prctl(PR_RISCV_JITDOMAIN, op, arg, 0, 0);
}

/* The keys come from pkey_alloc, which answers the lowest free one: check that they are the numbers above */
static void
allocateKeys(void)
{
	for (long expected = JD_KEY_HEAP; expected <= JD_KEY_GATES; expected++) {
		long key = syscall(SYS_pkey_alloc, 0, 0);
		if (key != expected) {
			logError("JITDomain: pkey_alloc answered %ld (%s), expected key %ld",
				key, key < 0 ? strerror(errno) : "wrong key", expected);
			exit(1);
		}
	}
}

/* Tag the pages of [start, end), both page aligned, with key, keeping their protection prot */
static void
keyPages(usqInt start, usqInt end, int prot, long key, const char *what)
{
	usqInt pageMask = getpagesize() - 1;

	if ((start & pageMask) || (end & pageMask) || end < start) {
		logError("JITDomain: %s [%p, %p) is not page aligned", what, (void *)start, (void *)end);
		exit(1);
	}
	if (syscall(SYS_pkey_mprotect, start, end - start, prot, key)) {
		logError("JITDomain: pkey_mprotect of %s [%p, %p) with key %ld failed (%s)",
			what, (void *)start, (void *)end, key, strerror(errno));
		exit(1);
	}
	logDebug("JITDomain: key %ld on %s [%p, %p)", key, what, (void *)start, (void *)end);
}

/* A segment of the Spur heap, or the Smalltalk stack pages (see sqAllocateMemory) */
void
jitdomainKeyHeap(usqInt start, usqInt end)
{
	if (jitdomainEnabled)
		keyPages(start, end, PROT_READ | PROT_WRITE, JD_KEY_HEAP, "heap segment");
}

/* The code zone (see allocateJITMemory); its gate area gets its own key once the gates are generated */
void
jitdomainKeyCode(usqInt start, usqInt end)
{
	if (jitdomainEnabled)
		keyPages(start, end, PROT_READ | PROT_WRITE | PROT_EXEC, JD_KEY_CODE, "code zone");
}

/* The gate area, once its routines are generated (see Cogit >> closeJitDomainGateArea) */
void
jitdomainKeyGates(usqInt start, usqInt end)
{
	keyPages(start, end, PROT_READ | PROT_WRITE | PROT_EXEC, JD_KEY_GATES, "gate area");
}

/* The stack page structs, above the stack pages in the same mapping (see CoInterpreter >> captureJitDomainStackZone) */
void
jitdomainKeyVM(usqInt start, usqInt end)
{
	keyPages(start, end, PROT_READ | PROT_WRITE, 0, "VM data");
}

/* Once per process, before any domain instruction runs */
void
jitdomainEnable(void)
{
	struct jitdomain_matrices m;

	if (jdPrctl(PR_JITDOMAIN_ENABLE, 0)) {
		logError("JITDomain: PR_JITDOMAIN_ENABLE failed (%s); this VM needs a RISC-V hart with JITDomain",
			strerror(errno));
		exit(1);
	}

	memset(&m, 0, sizeof(m));
	for (unsigned key = 0; key < JD_DRSKEY; key++) {
		setRights(&m, JD_DOM_VM, key, JD_RWX);
		setRights(&m, JD_DOM_JIT, key, JD_RWX);
	}
	for (unsigned d = 0; d < JD_NDOMS; d++)
		m.dtarget |= (uint64_t)d << (3 * d);
	m.dgate = 1ULL << (8 * JD_DOM_VM + JD_DOM_JIT) | 1ULL << (8 * JD_DOM_JIT + JD_DOM_VM);

	if (jdPrctl(PR_JITDOMAIN_SET_MATRICES, (unsigned long)&m)) {
		logError("JITDomain: PR_JITDOMAIN_SET_MATRICES failed (%s)", strerror(errno));
		exit(1);
	}

	allocateKeys();
	jitdomainEnabled = 1;
	/* The first page of jitDomainGlobals, below VarBaseReg; the second, the gates' globals, stays K_VM */
	keyPages(varBaseAddress() - JD_GLOBALS_PAGE_SIZE, varBaseAddress(), PROT_READ | PROT_WRITE, JD_KEY_GLOBALS,
		"machine code's globals");
}

/* In each thread that runs Smalltalk: its domain return stack */
void
jitdomainThreadInit(void)
{
	if (jdPrctl(PR_JITDOMAIN_DRS_ALLOC, 0)) {
		logError("JITDomain: PR_JITDOMAIN_DRS_ALLOC failed (%s)", strerror(errno));
		exit(1);
	}
}
