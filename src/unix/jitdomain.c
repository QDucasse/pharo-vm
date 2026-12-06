/*
 * RISC-V JITDomain: turns the extension on for the VM process, through the
 * PR_RISCV_JITDOMAIN prctl.
 *
 * VM code runs in domain 0, generated code in domain 1: the VM enters it with
 * a domain call, and it leaves through the gates with domain calls back. Domain
 * 2 runs no code: it holds the rights of domain 1's typed accesses.
 *
 * Each memory page carries a key, which selects the rights of a domain on it
 * (see setMatrices):
 *   K_VM      0  everything not listed below: VM code and data, libc, the C
 *                stack, the stack page structs, the gates' globals
 *   K_HEAP    1  the Spur heap and the Smalltalk stack pages
 *   K_GLOBALS 2  the globals machine code reaches (jitDomainGlobals' first page)
 *   K_CODE    3  the code zone, except the gate area
 *   K_GATES   4  the gate area at the start of the code zone
 *   K_JITREAD 5  VM data machine code reads but must not write: the method cache
 *   K_DRS     7  the domain return stacks, which QEMU keys itself
 */

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#if !defined(MAP_FIXED_NOREPLACE)
# define MAP_FIXED_NOREPLACE 0
#endif

#include "pharovm/pharo.h"
#include "pharovm/debug.h"

#define PR_RISCV_JITDOMAIN        0x4A444F4D  /* "JDOM" */
#define PR_JITDOMAIN_ENABLE       1
#define PR_JITDOMAIN_SET_MATRICES 2
#define PR_JITDOMAIN_DRS_ALLOC    4

#define JD_NDOMS  8
#define JD_DRSKEY 7         /* never accessible to any domain */
#define JD_R      1         /* rights bits {X, W, R}, R lowest */
#define JD_W      2
#define JD_X      4
#define JD_RW     (JD_R | JD_W)
#define JD_RX     (JD_R | JD_X)
#define JD_RWX    (JD_R | JD_W | JD_X)

#define JD_DOM_VM         0
#define JD_DOM_JIT        1
#define JD_DOM_JITGLOBALS 2  /* no code runs there: the rights of JIT's typed accesses */

#define JD_KEY_VM      0
#define JD_KEY_HEAP    1
#define JD_KEY_GLOBALS 2
#define JD_KEY_CODE    3
#define JD_KEY_GATES   4
#define JD_KEY_JITREAD 5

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
	for (long expected = JD_KEY_HEAP; expected <= JD_KEY_JITREAD; expected++) {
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

/* The code zone (see allocateJITMemory); its gate area then gets its own key (see jitdomainKeyGates) */
void
jitdomainKeyCode(usqInt start, usqInt end)
{
	if (jitdomainEnabled)
		keyPages(start, end, PROT_READ | PROT_WRITE | PROT_EXEC, JD_KEY_CODE, "code zone");
}

/* The gate area, before its routines are generated (see Cogit >> initializeCodeZoneFrom:upTo:) */
void
jitdomainKeyGates(usqInt start, usqInt end)
{
	keyPages(start, end, PROT_READ | PROT_WRITE | PROT_EXEC, JD_KEY_GATES, "gate area");
}

/* The method cache, page aligned (see CoInterpreter >> keyJitDomainMethodCache) */
void
jitdomainKeyJitRead(usqInt start, usqInt end)
{
	keyPages(start, end, PROT_READ | PROT_WRITE, JD_KEY_JITREAD, "method cache");
}

/* The stack page structs, above the stack pages in the same mapping (see CoInterpreter >> captureJitDomainStackZone) */
void
jitdomainKeyVM(usqInt start, usqInt end)
{
	keyPages(start, end, PROT_READ | PROT_WRITE, JD_KEY_VM, "VM data");
}

/*
 * Guard pages around the Smalltalk stack pages (see CoInterpreter >> captureJitDomainStackZone). The gates only
 * check that the stack and frame pointers machine code hands them lie in the stack pages, and the VM then reads
 * and writes at offsets from them: an offset that leaves the zone faults on a guard instead of reaching VM data.
 * One page is mapped below the zone, which starts at stackStart; topGuard is the page between the stack pages and
 * their structs, inside the zone's mapping.
 */
void
jitdomainGuardStackZone(usqInt stackStart, usqInt topGuard)
{
	usqInt pageSize = getpagesize();
	void *below = (void *)(stackStart - pageSize);
	/* Without MAP_FIXED_NOREPLACE the address is a hint, never replacing a mapping: checked below either way */
	void *guard = mmap(below, pageSize, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);

	if (guard != below) {
		logError("JITDomain: cannot map the guard page [%p, %p) below the stack pages (%s)",
			below, (void *)stackStart, guard == MAP_FAILED ? strerror(errno) : "placed elsewhere");
		if (guard != MAP_FAILED)
			munmap(guard, pageSize);
		exit(1);
	}
	logDebug("JITDomain: guard page below the stack pages [%p, %p)", below, (void *)stackStart);
	keyPages(topGuard, topGuard + pageSize, PROT_NONE, JD_KEY_VM, "guard page above the stack pages");
}

/*
 * The rights of the domains on the keys. The VM domain writes the gate area
 * while it generates its routines, and only executes it once it is sealed.
 */
static void
setMatrices(int gatesSealed)
{
	struct jitdomain_matrices m;

	memset(&m, 0, sizeof(m));
	setRights(&m, JD_DOM_VM, JD_KEY_VM, JD_RWX);
	setRights(&m, JD_DOM_VM, JD_KEY_HEAP, JD_RW);
	setRights(&m, JD_DOM_VM, JD_KEY_GLOBALS, JD_RW);
	setRights(&m, JD_DOM_VM, JD_KEY_CODE, JD_RW);
	setRights(&m, JD_DOM_VM, JD_KEY_GATES, gatesSealed ? JD_RX : JD_RWX);
	setRights(&m, JD_DOM_VM, JD_KEY_JITREAD, JD_RW);
	setRights(&m, JD_DOM_JIT, JD_KEY_HEAP, JD_RW);
	setRights(&m, JD_DOM_JIT, JD_KEY_CODE, JD_RX);
	setRights(&m, JD_DOM_JIT, JD_KEY_JITREAD, JD_R);
	setRights(&m, JD_DOM_JITGLOBALS, JD_KEY_GLOBALS, JD_RW);
	for (unsigned d = 0; d < JD_NDOMS; d++)
		m.dtarget |= (uint64_t)d << (3 * d);
	/* JIT's typed accesses use JITGLOBALS' rights: the only way it reaches K_GLOBALS */
	m.dtarget &= ~(7ULL << (3 * JD_DOM_JIT));
	m.dtarget |= (uint64_t)JD_DOM_JITGLOBALS << (3 * JD_DOM_JIT);
	m.dgate = 1ULL << (8 * JD_DOM_VM + JD_DOM_JIT) | 1ULL << (8 * JD_DOM_JIT + JD_DOM_VM);

	if (jdPrctl(PR_JITDOMAIN_SET_MATRICES, (unsigned long)&m)) {
		logError("JITDomain: PR_JITDOMAIN_SET_MATRICES failed (%s)", strerror(errno));
		exit(1);
	}
}

struct fileMapping {
	uintptr_t start, end;
	int prot;
	unsigned long dev, inode;
};

/*
 * A private file mapping shows the file's current contents until the process writes the page: FilePlugin writing
 * libPharoVMCore.so would rewrite the running VM. Write every page of each loaded ELF object (a file with an
 * executable mapping) once, so that each holds a private copy the keys protect. Shared file mappings are refused.
 */
static void
privatizeObjectMappings(void)
{
	FILE *maps = fopen("/proc/self/maps", "r");
	struct fileMapping *m = NULL;
	size_t n = 0, cap = 0, pageSize = getpagesize();
	char *line = NULL, perms[5];
	size_t lineSize = 0;

	if (!maps) {
		logError("JITDomain: cannot open /proc/self/maps (%s)", strerror(errno));
		exit(1);
	}
	while (getline(&line, &lineSize, maps) > 0) {
		struct fileMapping f;
		unsigned major, minor;

		if (sscanf(line, "%lx-%lx %4s %*x %x:%x %lu", &f.start, &f.end, perms, &major, &minor, &f.inode) != 6) {
			logError("JITDomain: cannot parse /proc/self/maps line: %s", line);
			exit(1);
		}
		if (!f.inode)
			continue;
		if (perms[3] == 's') {
			logError("JITDomain: shared file mapping, which the file's writes reach: %s", line);
			exit(1);
		}
		f.dev = (unsigned long)major << 32 | minor;
		f.prot = (perms[0] == 'r' ? PROT_READ : 0) | (perms[1] == 'w' ? PROT_WRITE : 0)
			| (perms[2] == 'x' ? PROT_EXEC : 0);
		if (n == cap && !(m = realloc(m, (cap = cap ? 2 * cap : 64) * sizeof(*m)))) {
			logError("JITDomain: out of memory reading /proc/self/maps");
			exit(1);
		}
		m[n++] = f;
	}
	free(line);
	fclose(maps);

	for (size_t i = 0; i < n; i++) {
		int isObject = 0;

		for (size_t j = 0; j < n && !isObject; j++)
			isObject = m[j].dev == m[i].dev && m[j].inode == m[i].inode && (m[j].prot & PROT_EXEC);
		/* The gaps ld.so leaves between segments are PROT_NONE: nothing reads them */
		if (!isObject || m[i].prot == PROT_NONE)
			continue;
		if (mprotect((void *)m[i].start, m[i].end - m[i].start, m[i].prot | PROT_READ | PROT_WRITE)) {
			logError("JITDomain: cannot make [%p, %p) writable to copy it (%s)",
				(void *)m[i].start, (void *)m[i].end, strerror(errno));
			exit(1);
		}
		for (uintptr_t p = m[i].start; p < m[i].end; p += pageSize)
			*(volatile char *)p = *(volatile char *)p;
		if (mprotect((void *)m[i].start, m[i].end - m[i].start, m[i].prot)) {
			logError("JITDomain: cannot restore the protection of [%p, %p) (%s)",
				(void *)m[i].start, (void *)m[i].end, strerror(errno));
			exit(1);
		}
		logDebug("JITDomain: private copy of [%p, %p)", (void *)m[i].start, (void *)m[i].end);
	}
	free(m);
}

/* The gate area's routines are generated: the VM domain may no longer write it (see Cogit >> closeJitDomainGateArea) */
void
jitdomainSealGates(void)
{
	setMatrices(1);
	logDebug("JITDomain: gate area sealed");
}

/* Once per process, before any domain instruction runs */
void
jitdomainEnable(void)
{
	if (jdPrctl(PR_JITDOMAIN_ENABLE, 0)) {
		logError("JITDomain: PR_JITDOMAIN_ENABLE failed (%s); this VM needs a RISC-V hart with JITDomain",
			strerror(errno));
		exit(1);
	}
	setMatrices(0);

	/* Before PR_SET_DUMPABLE, which closes /proc/self/maps */
	privatizeObjectMappings();

	/* The kernel ignores keys, so FilePlugin writing /proc/self/mem reaches any page.
	   Not dumpable, the VM's /proc entries belong to root and a non-root VM cannot open them. */
	if (prctl(PR_SET_DUMPABLE, 0, 0, 0, 0)) {
		logError("JITDomain: PR_SET_DUMPABLE failed (%s)", strerror(errno));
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
