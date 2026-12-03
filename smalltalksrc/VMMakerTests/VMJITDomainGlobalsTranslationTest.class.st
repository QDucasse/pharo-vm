"
The variables a VM class lists in jitDomainGlobalNames are referenced through JG() and, under JITDOMAIN, emitted as the fields of a struct at the end of a page of their own (CCodeGeneratorGlobalStructure >> emitJitDomainGlobalsOn:).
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
VMJITDomainGlobalsTranslationTest >> testJitDomainGlobalsAreFieldsAtTheEndOfAPageUnderJITDOMAIN [

	| variables |
	variables := self cVariables.
	self assert: (variables includesSubstring: '#if JITDOMAIN
# define JITDOMAIN_GLOBALS_PAGE_SIZE 4096
struct jitDomainGlobalFields {
	sqInt jitGlobal;
};
static struct {
	char padding[JITDOMAIN_GLOBALS_PAGE_SIZE - sizeof(struct jitDomainGlobalFields)];
	struct jitDomainGlobalFields fields;
} jitDomainGlobals __attribute__((aligned(JITDOMAIN_GLOBALS_PAGE_SIZE)));' withUnixLineEndings).
	self assert: (variables includesSubstring: '# define JG(v) (jitDomainGlobals.fields.v)').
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
	self assert: (variables includesSubstring: '# define JG(v) GIV(v)')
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
