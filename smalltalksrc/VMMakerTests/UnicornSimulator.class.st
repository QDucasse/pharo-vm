Class {
	#name : 'UnicornSimulator',
	#superclass : 'ProcessorSimulator',
	#instVars : [
		'stopReason',
		'invalidAccessHandler'
	],
	#category : 'VMMakerTests-Unicorn',
	#package : 'VMMakerTests',
	#tag : 'Unicorn'
}

{ #category : 'instance creation' }
UnicornSimulator class >> supportsISA: isa [

	^ #( #ARMv5 #ARMv8 #IA32 #X64 #aarch64 #riscv64 ) includes: isa
]

{ #category : 'initialization' }
UnicornSimulator >> createUnicorn [

	self subclassResponsibility
]

{ #category : 'executing' }
UnicornSimulator >> doStartAt: startAddress until: until timeout: timeout count: count [

	| result error startTime currentTime remainingTimeout remainingCount |

	self instructionPointerRegisterValue: startAddress.
	startTime := Time millisecondClockValue.
	remainingTimeout := timeout.
	remainingCount := count.
	[ true ]
		whileTrue: [
			[result :=  simulator
				startAt: self instructionPointerRegisterValue
				until: until
				timeout: remainingTimeout
				count: remainingCount.

				stopReason ifNotNil: [
						error := stopReason.
						stopReason := nil.
						self undoStoresOfStoppedInstruction.
						error signal ].

			"If execution did not stop because of a stop reason, verify the error code,
			 unless the simulator emulates the rejected instruction itself"
			(self emulateRejectedInstructionAfter: result)
				ifFalse: [ simulator verifyErrorCode: result ] ]
				on: UnicornInvalidMemoryAccess do: [ :invalidAccess |

					self instructionPointerRegisterValue = until ifTrue: [ ^ 0 ].

					(self handleInvalidAccess: invalidAccess)
						ifFalse: [ ^ result ]].

			stopReason ifNotNil: [ ^ result ].

			count ~= 0 ifTrue: [ | lastCount |
				lastCount := simulator lastInstructionCount.
				remainingCount := remainingCount - lastCount.
				remainingCount <= 0 ifTrue: [ ^ result ]].

			timeout ~= 0 ifTrue: [
				currentTime := Time millisecondClockValue.
				remainingTimeout := remainingTimeout - (currentTime - startTime).

				remainingTimeout <= 0
					ifTrue: [
						UnicornTimeout new
								target: until;
								signal ]].
			self instructionPointerRegisterValue = until
				ifTrue: [ ^ result ]]
]

{ #category : 'executing' }
UnicornSimulator >> emulateRejectedInstructionAfter: anErrorCode [

	"Unicorn stopped with anErrorCode. Answer whether the instruction it rejected was emulated here,
	 in which case the instruction pointer was moved past it and execution can go on"

	^ false
]

{ #category : 'stack-access' }
UnicornSimulator >> finishMappingMemory [

	"Do nothing in the case of Unicorn, is useful if the simulator used has to map memory by hand"
]

{ #category : 'handling invalid accesses' }
UnicornSimulator >> handleInvalidAccess: invalidAccess [

	| previousInstructionPointer hasToContinue |
	previousInstructionPointer := self instructionPointerRegisterValue.

	"If the called handler want to resume execution but it has not set a next instruction pointer to execute I will calculate it"

	(hasToContinue := invalidAccessHandler value: invalidAccess)
		ifTrue: [ previousInstructionPointer = self instructionPointerRegisterValue
			ifTrue: [
					self instructionPointerRegisterValue:
						self lastExecutedInstructionAddress + self lastExecutedInstructionSize
				] ].

	^ hasToContinue
]

{ #category : 'initialization' }
UnicornSimulator >> initialize [

	super initialize.
	simulator := self createUnicorn.
	self initializeUnicorn.

	registerAliases := Dictionary new.
	self initializeRegisterAliases.

	invalidAccessHandler := [ :invalidAccess |
		self cogit handleSimulationTrap: (UnicornSimulationTrap simulator: self error: invalidAccess).
		true]
]

{ #category : 'initialization' }
UnicornSimulator >> initializeUnicorn [

	simulator
		registerInvalidMemoryAccessHook: UcHookType invalidMemoryAccess value
		doing: [ :type :address :size :value |
			simulator stop.
			stopReason := UnicornInvalidMemoryAccess new
				type: type;
				address: address;
				size: size;
				value: value;
				yourself.
			false ]
]

{ #category : 'handling invalid accesses' }
UnicornSimulator >> invalidAccessHandler: aFullBlockClosure [
	invalidAccessHandler := aFullBlockClosure
]

{ #category : 'initialization' }
UnicornSimulator >> registerCodeHook: aBlock [

	"Evaluate aBlock with the address and size of every instruction before Unicorn executes it. An error in aBlock
	 stops the emulation and is signalled once Unicorn returns. Each instruction then calls back into Smalltalk: slow"

	| type callback handle |
	type := UcHookType enumerationDictionary at: #UC_HOOK_CODE.
	callback := FFICallback
		signature: #(void (void *uc, uint64 address, uint32 size, void *user_data))
		block: [ :uc :address :size :userData |
			[ aBlock value: address value: size ] on: Error do: [ :error |
				stopReason ifNil: [ stopReason := error freeze ].
				simulator stop ] ].
	handle := ByteArray new: Smalltalk wordSize.
	simulator verifyErrorCode: (simulator addHookOfType: type withCallback: callback forHandle: handle).
	simulator registerHook: (UcHook new
		handle: handle;
		type: type;
		callback: callback;
		yourself)
]

{ #category : 'initialization' }
UnicornSimulator >> registerHook: aBlock atAddress: anAddress [

	simulator
		registerInvalidMemoryAccessHook: UcHookType fetchingAccess value
		doing: [ :type :address :size :value |
			address = anAddress ifTrue: [ aBlock value ] ]
]

{ #category : 'executing' }
UnicornSimulator >> startAt: begin until: until timeout: timeout count: count [

	^ self doStartAt: begin until: until timeout: timeout count: count.

]

{ #category : 'executing' }
UnicornSimulator >> undoStoresOfStoppedInstruction [

	"A hook stopped the emulation at an instruction. Unicorn does not execute it further, except for its stores,
	 which still reach memory: subclasses whose hooks stop stores undo them here"
]
