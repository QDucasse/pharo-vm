# With JITDOMAIN the primitive surface is fixed at build time: the plugins the image needs are compiled into the
# VM library as builtin plugins (SQUEAK_BUILTIN_PLUGIN), listed in pluginExports (include/pharovm/sqNamedPrims.h),
# and the VM loads no other module (see findAndLoadModule in src/common/sqNamedPrims.c). No plugin is built as a
# shared library.

# Compile plugin NAME into the VM library, with the include directories of NAME and of the plugins in ARGN
macro(add_vm_builtin_plugin NAME GENERATED)
    message(STATUS "Adding builtin plugin ${NAME} including generated code ${GENERATED}")

    file(GLOB ${NAME}_SOURCES
        ${CMAKE_CURRENT_SOURCE_DIR}/plugins/${NAME}/src/common/*.c
        ${CMAKE_CURRENT_SOURCE_DIR}/plugins/${NAME}/src/unix/*.c
    )
    if(${GENERATED})
        list(APPEND ${NAME}_SOURCES "${PHARO_CURRENT_GENERATED}/plugins/src/${NAME}/${NAME}.c")
    endif()

    set(${NAME}_INCLUDES)
    foreach(PLUGIN ${NAME} ${ARGN})
        list(APPEND ${NAME}_INCLUDES
            ${CMAKE_CURRENT_SOURCE_DIR}/plugins/${PLUGIN}/include/common
            ${CMAKE_CURRENT_SOURCE_DIR}/plugins/${PLUGIN}/include/unix)
    endforeach()

    target_sources(${VM_LIBRARY_NAME} PRIVATE ${${NAME}_SOURCES})
    set_source_files_properties(${${NAME}_SOURCES} PROPERTIES
        COMPILE_DEFINITIONS SQUEAK_BUILTIN_PLUGIN
        INCLUDE_DIRECTORIES "${${NAME}_INCLUDES}")
endmacro()

# The plugins a headless image loads to start and evaluate code. Not MiscPrimitivePlugin: it bounds its string and
# bitmap loops by sizes from object headers, which machine code forges, and each of its primitives falls back to the
# Smalltalk method it was translated from.
add_vm_builtin_plugin(FilePlugin TRUE)
add_vm_builtin_plugin(FileAttributesPlugin FALSE FilePlugin)
add_vm_builtin_plugin(LargeIntegers FALSE)
add_vm_builtin_plugin(LocalePlugin FALSE)
