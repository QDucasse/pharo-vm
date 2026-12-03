"
A VM class with a JITDomain global (jitGlobal) and an ordinary one (otherGlobal), translated by VMJITDomainGlobalsTranslationTest.
"
Class {
	#name : 'VMJITDomainGlobalsMock',
	#superclass : 'VMClass',
	#instVars : [
		'jitGlobal',
		'otherGlobal'
	],
	#category : 'VMMakerTests',
	#package : 'VMMakerTests'
}

{ #category : 'translation' }
VMJITDomainGlobalsMock class >> jitDomainGlobalNames [

	^ #( 'jitGlobal' )
]

{ #category : 'generation-targets' }
VMJITDomainGlobalsMock >> addressOfJitGlobal [

	^ (self addressOf: jitGlobal) asUnsignedInteger
]

{ #category : 'generation-targets' }
VMJITDomainGlobalsMock >> readJitGlobal [

	^ jitGlobal
]

{ #category : 'generation-targets' }
VMJITDomainGlobalsMock >> readOtherGlobal [

	^ otherGlobal
]

{ #category : 'generation-targets' }
VMJITDomainGlobalsMock >> writeJitGlobal: aValue [

	jitGlobal := aValue
]
