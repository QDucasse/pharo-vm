"
I am a JITDomain fault raised by the simulated JITDomain state of a RISC-V simulator.
As a domain CFI fault (cause 25), my subcode is #LPAD for a domcall whose target is not a matching domlpad, #DRS for
a bad Domain Return Stack access, #GATE for a domcall that dgate forbids, #DSP for an access to udsp outside the VM
domain (DOM0), or #DSPRANGE for a udsp write outside [dsp, dspbase].
As a domain access fault (cause 24), my subcode is #KEY: a fetch, load or store that the rights of its effective
domain do not allow on the key of the page it touches. My address is then the faulting address (xtval), and my pc the
instruction that made the access.
"
Class {
	#name : 'JITDomainFault',
	#superclass : 'Error',
	#instVars : [
		'subcode',
		'pc',
		'address'
	],
	#category : 'VMMakerTests-Unicorn',
	#package : 'VMMakerTests',
	#tag : 'Unicorn'
}

{ #category : 'signalling' }
JITDomainFault class >> signal: aSubcode pc: anAddress [

	^ self new
		subcode: aSubcode;
		pc: anAddress;
		signal: 'Domain CFI fault ' , aSubcode , ' at 16r' , (anAddress printStringBase: 16)
]

{ #category : 'instance creation' }
JITDomainFault class >> subcode: aSubcode pc: aPc address: anAddress [

	"A fault to signal later, when a Unicorn hook has stopped the emulation"

	^ self new
		subcode: aSubcode;
		pc: aPc;
		address: anAddress;
		messageText: 'Domain access fault ' , aSubcode , ' at 16r' , (anAddress printStringBase: 16) , ' (pc 16r'
			, (aPc printStringBase: 16) , ')';
		yourself
]

{ #category : 'accessing' }
JITDomainFault >> address [

	^ address
]

{ #category : 'accessing' }
JITDomainFault >> address: anAddress [

	address := anAddress
]

{ #category : 'accessing' }
JITDomainFault >> pc [

	^ pc
]

{ #category : 'accessing' }
JITDomainFault >> pc: anAddress [

	pc := anAddress
]

{ #category : 'accessing' }
JITDomainFault >> subcode [

	^ subcode
]

{ #category : 'accessing' }
JITDomainFault >> subcode: aSymbol [

	subcode := aSymbol
]
