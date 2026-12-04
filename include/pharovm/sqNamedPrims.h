extern sqExport vm_exports[];
extern sqExport os_exports[];

#if JITDOMAIN
/* The builtin plugins (cmake/plugins.builtin.cmake): with the VM's own exports, every named primitive there is */
extern sqExport FilePlugin_exports[];
extern sqExport FileAttributesPlugin_exports[];
extern sqExport LargeIntegers_exports[];
extern sqExport MiscPrimitivePlugin_exports[];
extern sqExport LocalePlugin_exports[];
#endif

sqExport *pluginExports[] = {
	vm_exports,
	os_exports,
#if JITDOMAIN
	FilePlugin_exports,
	FileAttributesPlugin_exports,
	LargeIntegers_exports,
	MiscPrimitivePlugin_exports,
	LocalePlugin_exports,
#endif
//	SecurityPlugin_exports,
	NULL
};
