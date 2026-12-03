"
The variables a VM class lists in jitDomainGlobalNames and jitDomainGateGlobalNames are referenced through JG() and JGATE() and, under JITDOMAIN, emitted as the fields of two structs on both sides of a page boundary (CCodeGeneratorGlobalStructure >> emitJitDomainGlobalsOn:).
"
Class {
	#name : 'VMJITDomainGlobalsTranslationTest',
	#superclass : 'TestCase',
	#instVars : [
		'ccg'
	],
	#category : 'VMMakerTests',
	#package : 'VMMakerTests'
}

{ #category : 'helpers' }
VMJITDomainGlobalsTranslationTest >> cTextOf: aSelector [

	| printer stream |
	stream := WriteStream on: String new.
	printer := CSlangPrettyPrinter new.
	printer writeStream: stream.
	((ccg methodNamed: aSelector) asCASTIn: ccg) acceptVisitor: printer.
	^ stream contents
]

{ #category : 'helpers' }
VMJITDomainGlobalsTranslationTest >> cVariables [

	^ (String streamContents: [ :stream | ccg emitCVariablesOn: stream ]) withUnixLineEndings
]

{ #category : 'running' }
VMJITDomainGlobalsTranslationTest >> setUp [

	super setUp.
	SpurMemoryManager initBytesPerWord: 8.
	ccg := CCodeGeneratorGlobalStructure new.
	ccg vmMaker: VMMaker new.
	ccg vmMaker vmmakerConfiguration: VMMakerConfiguration.
	ccg vmClass: VMJITDomainGlobalsMock.
	ccg addClass: VMJITDomainGlobalsMock.
	ccg
		inferTypes;
		prepareMethods
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testAddressOfAJitDomainGlobalIsTheAddressOfItsField [

	self assert: ((self cTextOf: #addressOfJitGlobal) includesSubstring: '&JG(jitGlobal)')
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testJitDomainGlobalsAreFieldsOnBothSidesOfAPageBoundaryUnderJITDOMAIN [

	| variables |
	variables := self cVariables.
	self assert: (variables includesSubstring: '#if JITDOMAIN
# define JITDOMAIN_GLOBALS_PAGE_SIZE 4096
struct jitDomainGlobalFields {
	sqInt jitGlobal;
};
struct jitDomainGateGlobalFields {
	sqInt gateGlobal;
};
static struct {
	char padding[JITDOMAIN_GLOBALS_PAGE_SIZE - sizeof(struct jitDomainGlobalFields)];
	struct jitDomainGlobalFields fields;
	struct jitDomainGateGlobalFields gateFields;
	char gatePadding[JITDOMAIN_GLOBALS_PAGE_SIZE - sizeof(struct jitDomainGateGlobalFields)];
} jitDomainGlobals __attribute__((aligned(JITDOMAIN_GLOBALS_PAGE_SIZE)));
_Static_assert(sizeof(jitDomainGlobals) == 2 * JITDOMAIN_GLOBALS_PAGE_SIZE, "jitDomainGlobals fills its pages");
# define JG(v) (jitDomainGlobals.fields.v)
# define JGATE(v) (jitDomainGlobals.gateFields.v)
#else' withUnixLineEndings).
	self deny: (variables includesSubstring: 'otherGlobal;
};' withUnixLineEndings)
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testJitDomainGlobalsStayOrdinaryGlobalsWithoutJITDOMAIN [

	| variables |
	variables := self cVariables.
	self assert: (variables includesSubstring: '#if !JITDOMAIN
_iss sqInt jitGlobal;
#endif' withUnixLineEndings).
	self assert: (variables includesSubstring: '#if !JITDOMAIN
_iss sqInt gateGlobal;
#endif' withUnixLineEndings).
	self assert: (variables includesSubstring: '# define JG(v) GIV(v)
# define JGATE(v) GIV(v)' withUnixLineEndings)
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testGateGlobalsAreReferencedThroughJGATE [

	self assert: ((self cTextOf: #readGateGlobal) includesSubstring: 'return JGATE(gateGlobal)')
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testOtherGlobalsAreNotReferencedThroughJG [

	| text |
	text := self cTextOf: #readOtherGlobal.
	self deny: (text includesSubstring: 'JG(').
	self assert: (text includesSubstring: 'GIV(otherGlobal)')
]

{ #category : 'tests' }
VMJITDomainGlobalsTranslationTest >> testReadsAndWritesOfAJitDomainGlobalGoThroughJG [

	self assert: ((self cTextOf: #readJitGlobal) includesSubstring: 'return JG(jitGlobal)').
	self assert: ((self cTextOf: #writeJitGlobal:) includesSubstring: 'JG(jitGlobal) = ')
]
