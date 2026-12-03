/*
 * RISC-V JITDomain: the memory layout the interpreter needs (see src/unix/jitdomain.c).
 *
 * Machine code reads the method cache (megamorphic inline caches, perform:) but must not write it, as the VM
 * trusts its entries, primitive function pointers included. Under JITDOMAIN the cache fills whole pages of its
 * own, which take a key machine code may only read (see CoInterpreter >> keyJitDomainMethodCache).
 */

#ifndef PHAROVM_JITDOMAIN_H
#define PHAROVM_JITDOMAIN_H

#if JITDOMAIN
# define JITDOMAIN_PAGE_SIZE 4096
# define JITDOMAIN_ROUND_TO_PAGES(bytes) (((bytes) + JITDOMAIN_PAGE_SIZE - 1) / JITDOMAIN_PAGE_SIZE * JITDOMAIN_PAGE_SIZE)
# define METHOD_CACHE_SLOTS \
	(JITDOMAIN_ROUND_TO_PAGES((MethodCacheSize + 1) * sizeof(sqIntptr_t)) / sizeof(sqIntptr_t))
# define METHOD_CACHE_ALIGNMENT __attribute__((aligned(JITDOMAIN_PAGE_SIZE)))
#else
# define METHOD_CACHE_SLOTS (MethodCacheSize + 1)
# define METHOD_CACHE_ALIGNMENT
#endif

#endif /* PHAROVM_JITDOMAIN_H */
