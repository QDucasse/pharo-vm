"
I test the JITDomain instructions of the RISC-V backend: their encodings against the assembler, and their execution
under the JITDomain model of UnicornRISCVSimulator (see JITDomainHartState).
"
Class {
	#name : 'VMRISCV64JITDomainTest',
	#superclass : 'VMSimpleStackBasedCogitAbstractTest',
	#category : 'VMMakerTests-JitTests',
	#package : 'VMMakerTests',
	#tag : 'JitTests'
}

{ #category : 'tests' }
VMRISCV64JITDomainTest class >> wordSizeParameters [

	^ ParametrizedTestMatrix new
		addCase: { #ISA -> #'riscv64' . #wordSize -> 8 . #jitDomain -> true };
		yourself
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileAsMachineCode: aBlock [

	"Compile at the start of the fixed code area, past the gate area: the code runs in the JIT domain (see
	 Cogit >> isInJitDomainGateArea:)"

	cogit methodZone manageFrom: cogit jitDomainFixedCodeStart to: memory getMemoryMap codeZoneEnd.
	^ self compile: aBlock bytecodes: 10
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileDomainCallTo: anAddress domain: aDomain label: aLabel [

	"Answer the start and end addresses of: TempReg := anAddress; domcall TempReg; ClassReg := 7"

	| start end |
	start := self compile: [
		cogit MoveCw: anAddress R: TempReg.
		cogit gen: (self opcode: #DomCallR) operand: TempReg operand: aDomain operand: aLabel.
		cogit MoveCq: 7 R: ClassReg.
		end := cogit Label ] bytecodes: 10.
	^ start -> end address
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileDomainCallee: aDomain label: aLabel [

	"A callee entered by domcall: domlpad; ReceiverResultReg := 42; domret"

	^ self compile: [
		cogit gen: (self opcode: #DomLpad) operand: aDomain operand: aLabel.
		cogit MoveCq: 42 R: ReceiverResultReg.
		cogit gen: (self opcode: #DomRet) ] bytecodes: 10
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileStore: aValue into: anObject [

	"TempReg := anObject; ClassReg := aValue; ordinary store into the second slot; ReceiverResultReg := 7"

	^ self compileWithEnd: [
		cogit MoveCw: anObject R: TempReg.
		cogit MoveCq: aValue R: ClassReg.
		cogit MoveR: ClassReg Mw: 16 r: TempReg.
		cogit MoveCq: 7 R: ReceiverResultReg ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileWithEnd: aBlock [

	| start end |
	start := self compile: [ aBlock value. end := cogit Label ] bytecodes: 10.
	^ start -> end address
]

{ #category : 'accessing' }
VMRISCV64JITDomainTest >> hart [

	^ machineSimulator jitDomain
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> key: aKey object: anObject [

	self hart key: aKey from: anObject to: anObject + 32
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> keyMethodZone: aKey [

	"Key the code the tests compile and its out-of-line literals, which may lie on the next page"

	self hart key: aKey from: cogit methodZone baseAddress to: cogit methodZone zoneEnd
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> opcode: aSymbol [

	^ CogOutOfLineLiteralsRiscV64Compiler classPool at: aSymbol
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> runFromTo: startToEnd [

	machineSimulator startAt: startToEnd key until: startToEnd value timeout: 0 count: 1000
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> runInJITDomainFrom: startToEnd [

	"Run code keyed K3 in the JIT domain, which may read and execute it, with key checks on"

	self keyMethodZone: 3.
	self hart domain: 1 key: 3 rights: 'rx'.
	self hart curdom: 1.
	machineSimulator enableJITDomainKeys.
	self runFromTo: startToEnd
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> should: aBlock faultWith: aSubcode [

	| fault |
	fault := nil.
	aBlock on: JITDomainFault do: [ :e | fault := e ].
	self assert: fault notNil description: 'no domain CFI fault'.
	self assert: fault subcode equals: aSubcode
]

{ #category : 'running' }
VMRISCV64JITDomainTest >> setUp [

	super setUp.
	"These tests exercise the hart as from reset, in the VM domain, unless they say otherwise"
	self hart
		curdom: 0;
		dspbase: 16r10000;
		dsp: 16r10000
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> runUdsp: funct3 rs1: rs1 source: aValue [

	"Run one CSR instruction on udsp, with rd = ClassReg (x23) and, for the register forms, rs1 = TempReg (x22)
	 holding aValue. The backend only emits csrw and csrr, so the csrr is patched into the form under test."

	| startToEnd word |
	startToEnd := self compileWithEnd: [
		cogit MoveCq: aValue R: TempReg.
		cogit MoveCq: 16r5A R: ClassReg.
		cogit gen: (self opcode: #MoveUdspR) operand: ClassReg ].
	word := 16r8C6 << 20 bitOr: (rs1 << 15 bitOr: (funct3 << 12 bitOr: (23 << 7 bitOr: 16r73))).
	machineSimulator
		memoryAt: startToEnd value - 4
		write: ((ByteArray new: 4) unsignedLongAt: 1 put: word bigEndian: false; yourself)
		size: 4.
	self runFromTo: startToEnd
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> should: aBlock faultWithKeyAt: anAddress [

	| fault |
	fault := nil.
	aBlock on: JITDomainFault do: [ :e | fault := e ].
	self assert: fault notNil description: 'no domain access fault'.
	self assert: fault subcode equals: #KEY.
	self assert: fault address equals: anAddress.
	self assert: machineSimulator instructionPointerRegisterValue equals: fault pc.
	^ fault
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testAccessToADrsKeyedPageFaultsWhateverTheRights [

	| object |
	object := self newObjectWithSlots: 2.
	self key: JITDomainHartState drsKey object: object.
	self hart domain: 1 key: JITDomainHartState drsKey rights: 'rwx'.
	self
		should: [ self runInJITDomainFrom: (self compileStore: 99 into: object) ]
		faultWithKeyAt: object + 16
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainCallFromTheWrongDomainFaultsWithGate [

	"dgate allows only calls between the VM domain (0) and the JIT domain (1), so a call into domain 2 faults"

	| callee |
	callee := self compileDomainCallee: 2 label: 0.
	self should: [ self runFromTo: (self compileDomainCallTo: callee domain: 2 label: 0) ] faultWith: #GATE
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainCallReachesThePadAndDomainReturnComesBack [

	| callee |
	callee := self compileDomainCallee: 1 label: 3.
	self runFromTo: (self compileDomainCallTo: callee domain: 1 label: 3).

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: self hart curdom equals: 0.
	self assert: self hart drsDepth equals: 0.
	self assert: self hart dsp equals: 16r10000.
	self assert: (self hart events collect: [ :e | e first ]) asArray equals: #( #domcall #domret ).
	self assert: (self hart events first at: 5) equals: 1
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainCallToAPadOfAnotherDomainFaultsWithLpad [

	| callee |
	callee := self compileDomainCallee: 0 label: 0.
	self should: [ self runFromTo: (self compileDomainCallTo: callee domain: 1 label: 0) ] faultWith: #LPAD
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainCallToAPadWithAnotherLabelFaultsWithLpad [

	| callee |
	callee := self compileDomainCallee: 1 label: 3.
	self should: [ self runFromTo: (self compileDomainCallTo: callee domain: 1 label: 4) ] faultWith: #LPAD
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testDomainCallToAPadWithoutExecuteRightFaultsWithKey [

	"The fetch of the pad is checked as by the callee domain: the caller (DOM0) may execute the page, the callee
	 (DOM1) may not"

	| callee caller |
	callee := self compileDomainCallee: 1 label: 3.
	caller := self compileDomainCallTo: callee domain: 1 label: 3.
	self keyMethodZone: 3.
	self hart domain: 0 key: 3 rights: 'rwx'.
	self hart domain: 1 key: 3 rights: 'rw'.
	machineSimulator enableJITDomainKeys.
	self should: [ self runFromTo: caller ] faultWithKeyAt: callee.
	self assert: self hart curdom equals: 0
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainCallToCodeWithoutAPadFaultsWithLpad [

	| callee |
	callee := self compile: [ cogit MoveCq: 42 R: ReceiverResultReg. cogit gen: (self opcode: #DomRet) ] bytecodes: 10.
	self should: [ self runFromTo: (self compileDomainCallTo: callee domain: 1 label: 0) ] faultWith: #LPAD
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testDomainCallWithKeysReachesThePadAndComesBack [

	| callee caller |
	callee := self compileDomainCallee: 1 label: 3.
	caller := self compileDomainCallTo: callee domain: 1 label: 3.
	self keyMethodZone: 3.
	self hart domain: 0 key: 3 rights: 'rwx'.
	self hart domain: 1 key: 3 rights: 'rx'.
	machineSimulator enableJITDomainKeys.
	self runFromTo: caller.
	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: self hart curdom equals: 0
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testDomainReturnWithAnEmptyStackFaultsWithDrs [

	self should: [ self runFromTo: (self compileWithEnd: [ cogit gen: (self opcode: #DomRet) ]) ] faultWith: #DRS
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testEncodingsMatchTheAssembler [

	"Expected words from riscv64-linux-gnu-as with the .insn macros of jitdomain.h"

	| backEnd |
	backEnd := cogit backEnd.
	self assert: (backEnd domainLandingPad: 1 label: 0) equals: 16r2000205B.
	self assert: (backEnd domainLandingPad: 0 label: 5) equals: 16r0050205B.
	self assert: (backEnd domainLandingPad: 7 label: 511) equals: 16rFFF0205B.
	self assert: (backEnd domainCallTo: 6 domain: 1 label: 3) equals: 16r2033005B.
	self assert: backEnd domainReturn equals: 16r0000105B.
	self assert: (backEnd typedLoadDoubleWordFromAddressInRegister: 26 withOffset: -2048 toRegister: 10) equals: 16r800D350B.
	self assert: (backEnd typedLoadDoubleWordFromAddressInRegister: 26 withOffset: 2047 toRegister: 10) equals: 16r7FFD350B.
	self assert: (backEnd typedStoreDoubleWordFromRegister: 11 toAddressInRegister: 26 withOffset: 8) equals: 16r00BD342B.
	self assert: (backEnd typedStoreDoubleWordFromRegister: 11 toAddressInRegister: 26 withOffset: -8) equals: 16rFEBD3C2B.
	self assert: (backEnd csrReadWrite: 16r8C6 register: 5 into: 0) equals: 16r8C629073.
	self assert: (backEnd csrRead: 16r8C6 into: 5) equals: 16r8C6022F3
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testFetchWithoutExecuteRightFaultsWithKey [

	| startToEnd |
	startToEnd := self compileWithEnd: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	self keyMethodZone: 3.
	self hart domain: 1 key: 3 rights: 'rw'.
	self hart curdom: 1.
	machineSimulator receiverRegisterValue: 0.
	machineSimulator enableJITDomainKeys.
	self should: [ self runFromTo: startToEnd ] faultWithKeyAt: startToEnd key.
	self assert: machineSimulator receiverRegisterValue equals: 0
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testInstructionsAreConcretizedInFourBytes [

	| start words |
	start := self compile: [
		cogit gen: (self opcode: #DomLpad) operand: 1 operand: 0.
		cogit gen: (self opcode: #DomCallR) operand: 6 operand: 1 operand: 3.
		cogit gen: (self opcode: #DomRet).
		cogit gen: (self opcode: #MoveDMwrR) operand: -2048 operand: 26 operand: 10.
		cogit gen: (self opcode: #MoveRDMwr) operand: 11 operand: 8 operand: 26.
		cogit gen: (self opcode: #MoveRUdsp) operand: 5.
		cogit gen: (self opcode: #MoveUdspR) operand: 5 ] bytecodes: 10.
	words := (0 to: 6) collect: [ :i | (machineSimulator memoryAt: start + (4 * i) readNext: 4) unsignedLongAt: 1 bigEndian: false ].
	self assert: words asArray equals: #( 16r2000205B 16r2033005B 16r0000105B 16r800D350B 16r00BD342B 16r8C629073 16r8C6022F3 )
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testGlobalsOutsideTwoKilobytesOfVarBaseAreNotReachedThroughIt [

	"ld/sd x, off(x26) would need an offset outside the signed 12 bits"

	| base start firstWord |
	base := cogit varBaseAddress.
	#( 2048 -2056 ) do: [ :offset |
		start := self compile: [
			cogit MoveAw: base + offset R: 10 ] bytecodes: 10.
		firstWord := (machineSimulator memoryAt: start readNext: 4) unsignedLongAt: 1 bigEndian: false.
		"rs1, funct3 and opcode of ld a0, off(x26)"
		self deny: (firstWord bitAnd: 16rFF07F) equals: 16rD3003 ]
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testJitDomainGlobalsAreSimulatedOnBothSidesOfVarBase [

	"As CoInterpreter >> varBaseAddress lays them out in C: the globals machine code reaches below VarBaseReg,
	 those only the gates reach from it up, both within reach"

	| base addressOf |
	base := cogit varBaseAddress.
	self assert: base \\ 4096 equals: 0.
	addressOf := [ :name | | selector |
		selector := (name , 'Address') asSymbol.
		(interpreter respondsTo: selector)
			ifTrue: [ interpreter perform: selector ]
			ifFalse: [ memory perform: selector ] ].
	CoInterpreter jitDomainGlobalNames do: [ :name |
		self assert: ((addressOf value: name) between: base - 2048 and: base - 8) ].
	CoInterpreter jitDomainGateGlobalNames do: [ :name |
		self assert: ((addressOf value: name) between: base and: base + 2040) ]
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testMachineCodeCannotReachTheGlobalsAboveVarBase [

	"Above VarBaseReg are the globals only the gates reach (see CoInterpreter >> varBaseAddress): the method zone
	 runs in the JIT domain, so the Cogit refuses to emit such an access there"

	#( 0 8 2040 ) do: [ :offset |
		self
			should: [ self compileAsMachineCode: [ cogit MoveAw: cogit varBaseAddress + offset R: 10 ] ]
			raise: Error.
		self
			should: [ self compileAsMachineCode: [ cogit MoveR: 10 Aw: cogit varBaseAddress + offset ] ]
			raise: Error ]
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testMachineCodeCannotReachAVariableOfTheVMByItsAddress [

	"Out of VarBaseReg's reach, an absolute access goes through a literal holding the address: a variable of the
	 VM. The gate area runs in the VM domain and may; the Cogit refuses to emit one in the rest of the code zone,
	 which runs in the JIT domain"

	| far accesses |
	far := cogit varBaseAddress + (1 << 20).
	accesses := { [ cogit MoveAw: far R: 10 ]. [ cogit MoveR: 10 Aw: far ]. [ cogit MoveAb: far R: 10 ]. [ cogit MoveR: 10 Ab: far ] }.
	accesses do: [ :access | self compile: access bytecodes: 10 ].
	accesses do: [ :access | self should: [ self compileAsMachineCode: access ] raise: Error ]
]

{ #category : 'tests - encoding' }
VMRISCV64JITDomainTest >> testMachineCodeReachesTheGlobalsBelowVarBaseWithTypedAccesses [

	"Below VarBaseReg are the globals machine code reaches (see CoInterpreter >> varBaseAddress), within the
	 signed 12-bit offset of one typed load or store"

	| base start words |
	base := cogit varBaseAddress.
	start := self compileAsMachineCode: [
		cogit MoveAw: base - 8 R: 10.
		cogit MoveR: 10 Aw: base - 2048 ].
	words := (0 to: 1) collect: [ :i | (machineSimulator memoryAt: start + (4 * i) readNext: 4) unsignedLongAt: 1 bigEndian: false ].
	"dld a0, -8(x26); dsd a0, -2048(x26)"
	self assert: words asArray equals: #( 16rFF8D350B 16r80AD302B )
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testKeysAreNotCheckedUntilEnabled [

	"No rights at all, but no hooks either"

	| object |
	object := self newObjectWithSlots: 2.
	self key: 1 object: object.
	self hart curdom: 1.
	self runFromTo: (self compileStore: 99 into: object).
	self assert: (memory fetchPointer: 1 ofObject: object) equals: 99
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testOrdinaryAccessesWithTheRightsRun [

	| object |
	object := self newObjectWithSlots: 2.
	self key: 1 object: object.
	self hart domain: 1 key: 1 rights: 'rw'.
	self runInJITDomainFrom: (self compileStore: 99 into: object).
	self assert: (memory fetchPointer: 1 ofObject: object) equals: 99.
	self assert: machineSimulator receiverRegisterValue equals: 7
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testOrdinaryStoreToAnUnkeyedPageFaultsWithKey [

	"Pages without a key have key 0 (K_VM), on which the JIT domain has no rights"

	| object |
	object := self newObjectWithSlots: 2.
	self
		should: [ self runInJITDomainFrom: (self compileStore: 99 into: object) ]
		faultWithKeyAt: object + 16
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testOrdinaryStoreWithoutWriteRightFaultsWithKeyAndWritesNothing [

	"Unicorn still performs a store its hook stopped: the simulator puts the old bytes back"

	| object before fault |
	object := self newObjectWithSlots: 2.
	before := memory fetchPointer: 1 ofObject: object.
	self key: 1 object: object.
	self hart domain: 1 key: 1 rights: 'r'.
	machineSimulator receiverRegisterValue: 0.
	fault := self
		should: [ self runInJITDomainFrom: (self compileStore: 99 into: object) ]
		faultWithKeyAt: object + 16.
	self assert: ((machineSimulator memoryAt: fault pc readNext: 4) first bitAnd: 16r7F) equals: 16r23.
	self assert: (memory fetchPointer: 1 ofObject: object) equals: before.
	self assert: machineSimulator receiverRegisterValue equals: 0
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testPadReachedWithoutDomainCallIsANop [

	self runFromTo: (self compileWithEnd: [
		cogit gen: (self opcode: #DomLpad) operand: 1 operand: 3.
		cogit MoveCq: 42 R: ReceiverResultReg ]).
	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: self hart curdom equals: 0
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testTypedAccessesUseTheRightsOfTheTypedTarget [

	"With dtarget[1] = 2, the JIT domain reaches through typed accesses what only DOM2 may access"

	| object |
	object := self newObjectWithSlots: 2.
	self key: 2 object: object.
	self hart domain: 2 key: 2 rights: 'rw'.
	self hart domain: 1 typedTarget: 2.
	self runInJITDomainFrom: (self compileWithEnd: [
		cogit MoveCw: object R: TempReg.
		cogit MoveCq: 99 R: ClassReg.
		cogit gen: (self opcode: #MoveRDMwr) operand: ClassReg operand: 16 operand: TempReg.
		cogit gen: (self opcode: #MoveDMwrR) operand: 16 operand: TempReg operand: ReceiverResultReg ]).
	self assert: machineSimulator receiverRegisterValue equals: 99.
	self assert: (memory fetchPointer: 1 ofObject: object) equals: 99
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testTypedStoreThenTypedLoad [

	| object |
	object := self newObjectWithSlots: 2.
	self runFromTo: (self compileWithEnd: [
		cogit MoveCw: object R: TempReg.
		cogit MoveCq: 99 R: ClassReg.
		cogit gen: (self opcode: #MoveRDMwr) operand: ClassReg operand: 16 operand: TempReg.
		cogit gen: (self opcode: #MoveDMwrR) operand: 16 operand: TempReg operand: ReceiverResultReg ]).
	self assert: machineSimulator receiverRegisterValue equals: 99.
	self assert: (memory fetchPointer: 1 ofObject: object) equals: 99.
	self assert: (self hart events collect: [ :e | e first ]) asArray equals: #( #typedStore #typedLoad )
]

{ #category : 'tests - keys' }
VMRISCV64JITDomainTest >> testTypedStoreWithoutTheRightsOfTheTypedTargetFaultsWithKey [

	"The JIT domain may write the page itself, but its typed accesses are checked as DOM2's"

	| object |
	object := self newObjectWithSlots: 2.
	self key: 1 object: object.
	self hart domain: 1 key: 1 rights: 'rw'.
	self hart domain: 1 typedTarget: 2.
	self
		should: [
			self runInJITDomainFrom: (self compileWithEnd: [
				cogit MoveCw: object R: TempReg.
				cogit MoveCq: 99 R: ClassReg.
				cogit gen: (self opcode: #MoveRDMwr) operand: ClassReg operand: 16 operand: TempReg ]) ]
		faultWithKeyAt: object + 16
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspClearFormBelowDspFaultsWithDsprange [

	self hart dsp: 16rF800.
	self should: [ self runUdsp: 3 rs1: 22 source: 16r0800 ] faultWith: #DSPRANGE.
	self assert: self hart dsp equals: 16rF800.
	self assert: machineSimulator classRegisterValue equals: 16r5A
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspIsNotReadableOutsideDomainZero [

	self hart curdom: 1.
	self should: [ self runFromTo: (self compileWithEnd: [ cogit gen: (self opcode: #MoveUdspR) operand: ClassReg ]) ]
		faultWith: #DSP
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspIsNotWritableOutsideDomainZero [

	"DSP beats DSPRANGE: 16r2000 is also below dsp"

	self hart curdom: 1.
	self should: [
		self runFromTo: (self compileWithEnd: [
			cogit MoveCq: 16r2000 R: TempReg.
			cogit gen: (self opcode: #MoveRUdsp) operand: TempReg ]) ] faultWith: #DSP.
	self assert: self hart dsp equals: 16r10000
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspReadsAreNeverRangeChecked [

	"dsp above dspbase: every write faults, but csrrs/csrrc with rs1 = x0 or a zero immediate only read"

	self hart dsp: 16r20000.
	#( 2 3 6 7 ) do: [ :funct3 |
		self runUdsp: funct3 rs1: 0 source: 0.
		self assert: machineSimulator classRegisterValue equals: 16r20000 ].
	self assert: self hart dsp equals: 16r20000
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspSetFormWithAZeroRegisterIsAWrite [

	"rs1 is not x0, so csrrs writes dsp | 0 = dsp, which is checked: above dspbase it faults"

	self hart dsp: 16r20000.
	self should: [ self runUdsp: 2 rs1: 22 source: 0 ] faultWith: #DSPRANGE.
	self assert: machineSimulator classRegisterValue equals: 16r5A
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspSetFormsWriteTheMergedValue [

	self hart dsp: 16rF000.
	self runUdsp: 2 rs1: 22 source: 16r0800.
	self assert: self hart dsp equals: 16rF800.
	self assert: machineSimulator classRegisterValue equals: 16rF000.
	"csrrsi with the immediate 8"
	self runUdsp: 6 rs1: 8 source: 0.
	self assert: self hart dsp equals: 16rF808.
	self assert: machineSimulator classRegisterValue equals: 16rF800
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspWriteAboveDspbaseFaultsWithDsprange [

	self hart dsp: 16rF000.
	self should: [ self runUdsp: 1 rs1: 22 source: 16r10008 ] faultWith: #DSPRANGE.
	self assert: self hart dsp equals: 16rF000
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspWriteBelowDspFaultsWithDsprange [

	"Moving dsp down would replay popped records"

	self hart dsp: 16rF000.
	self should: [
		self runFromTo: (self compileWithEnd: [
			cogit MoveCq: 16rE000 R: TempReg.
			cogit gen: (self opcode: #MoveRUdsp) operand: TempReg ]) ] faultWith: #DSPRANGE.
	self assert: self hart dsp equals: 16rF000
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testUdspWriteMovesDspUpToDspbase [

	self hart dsp: 16rF000.
	self runFromTo: (self compileWithEnd: [
		cogit MoveCq: 16r10000 R: TempReg.
		cogit gen: (self opcode: #MoveRUdsp) operand: TempReg.
		cogit gen: (self opcode: #MoveUdspR) operand: ClassReg ]).
	self assert: self hart dsp equals: 16r10000.
	self assert: machineSimulator classRegisterValue equals: 16r10000
]

{ #category : 'tests - execution' }
VMRISCV64JITDomainTest >> testWildcardPadAcceptsAnyLabel [

	| callee |
	callee := self compileDomainCallee: 1 label: 0.
	self runFromTo: (self compileDomainCallTo: callee domain: 1 label: 5).
	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: self hart drsDepth equals: 0
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> addressOfGlobal: aName [

	"The address of a global machine code may reach, as CoInterpreter >> varBaseAddress lays them out"

	| selector |
	selector := (aName , 'Address') asSymbol.
	^ (interpreter respondsTo: selector)
		ifTrue: [ interpreter perform: selector ]
		ifFalse: [ memory perform: selector ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> compileAsMachineCodeWithEnd: aBlock [

	| start end |
	start := self compileAsMachineCode: [ aBlock value. end := cogit Label ].
	^ start -> end address
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> loadFrom: anAddress [

	"Ordinary load of the word at anAddress into ReceiverResultReg; ClassReg := 7"

	^ [
		cogit MoveCw: anAddress R: TempReg.
		cogit MoveMw: 0 r: TempReg R: ReceiverResultReg.
		cogit MoveCq: 7 R: ClassReg ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> methodCacheInMemory [

	"Move the method cache to simulated memory, as machine code finds it in the VM, and answer its first entry"

	| entrySize entries |
	entrySize := VMMethodCacheConstants classVarNamed: 'MethodCacheEntrySize'.
	entries := VMMethodCacheConstants classVarNamed: 'MethodCacheSize'.
	interpreter moveMethodCacheToMemoryAt: (memory memoryManager allocate: entrySize * entries * self wordSize).
	^ interpreter methodCacheAddress + self wordSize
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> runUnderTheVMKeysIn: aDomain from: startToEnd [

	self keyMemoryAsTheVMDoes.
	self hart curdom: aDomain.
	self runFromTo: startToEnd
]

{ #category : 'helpers' }
VMRISCV64JITDomainTest >> store: aValue at: anAddress [

	"Ordinary store of aValue at anAddress; ClassReg := 7"

	^ [
		cogit MoveCw: anAddress R: TempReg.
		cogit MoveCq: aValue R: ReceiverResultReg.
		cogit MoveR: ReceiverResultReg Mw: 0 r: TempReg.
		cogit MoveCq: 7 R: ClassReg ]
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeCannotReadTheGlobalsAboveVarBase [

	"From VarBaseReg up are the globals only the gates reach: K_VM, on which the JIT domain has no rights"

	| global |
	global := self addressOfGlobal: CoInterpreter jitDomainGateGlobalNames first.
	self
		should: [
			self
				runUnderTheVMKeysIn: cogit jitDomainCode
				from: (self compileAsMachineCodeWithEnd: (self loadFrom: global)) ]
		faultWithKeyAt: global
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeCannotRunTheGateArea [

	"Machine code enters the gate area only by a domain call, which switches to the VM domain"

	| startToEnd |
	startToEnd := self compileWithEnd: [ cogit MoveCq: 7 R: ClassReg ].
	self assert: startToEnd key < cogit jitDomainFixedCodeStart.
	self
		should: [ self runUnderTheVMKeysIn: cogit jitDomainCode from: startToEnd ]
		faultWithKeyAt: startToEnd key
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeCannotWriteMachineCode [

	self
		should: [
			self
				runUnderTheVMKeysIn: cogit jitDomainCode
				from: (self compileAsMachineCodeWithEnd: (self store: 0 at: cogit jitDomainFixedCodeStart)) ]
		faultWithKeyAt: cogit jitDomainFixedCodeStart
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeCannotWriteTheGateArea [

	| gateArea |
	gateArea := memory getMemoryMap codeZoneStart.
	self
		should: [
			self
				runUnderTheVMKeysIn: cogit jitDomainCode
				from: (self compileAsMachineCodeWithEnd: (self store: 0 at: gateArea)) ]
		faultWithKeyAt: gateArea
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeCannotWriteTheMethodCache [

	"The VM trusts the entries of the method cache, primitive function pointers included"

	| entry |
	entry := self methodCacheInMemory.
	self
		should: [
			self
				runUnderTheVMKeysIn: cogit jitDomainCode
				from: (self compileAsMachineCodeWithEnd: (self store: 99 at: entry)) ]
		faultWithKeyAt: entry.
	self assert: (memory longAt: entry) equals: 0
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeReadsAndWritesTheHeap [

	| object |
	object := self newObjectWithSlots: 2.
	self
		runUnderTheVMKeysIn: cogit jitDomainCode
		from: (self compileAsMachineCodeWithEnd: (self store: 99 at: object + 16)).
	self assert: (memory fetchPointer: 1 ofObject: object) equals: 99.
	self assert: machineSimulator classRegisterValue equals: 7
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeReadsTheMethodCache [

	"Megamorphic inline caches and perform: probe it"

	| entry |
	entry := self methodCacheInMemory.
	memory longAt: entry put: 16r1234.
	self
		runUnderTheVMKeysIn: cogit jitDomainCode
		from: (self compileAsMachineCodeWithEnd: (self loadFrom: entry)).
	self assert: machineSimulator receiverRegisterValue equals: 16r1234
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysMachineCodeReachesTheGlobalsBelowVarBaseOnlyWithTypedAccesses [

	"Below VarBaseReg are the globals machine code reaches: K_GLOBALS, which only DOM2, the typed target of the
	 JIT domain, may access"

	| global offset |
	global := self addressOfGlobal: CoInterpreter jitDomainGlobalNames first.
	offset := global - cogit varBaseAddress.
	machineSimulator baseRegisterValue: cogit varBaseAddress.
	self
		runUnderTheVMKeysIn: cogit jitDomainCode
		from: (self compileAsMachineCodeWithEnd: [
			cogit gen: (self opcode: #MoveDMwrR) operand: offset operand: VarBaseReg operand: ReceiverResultReg.
			cogit gen: (self opcode: #MoveRDMwr) operand: ReceiverResultReg operand: offset operand: VarBaseReg ]).
	self
		assert: (self hart events collect: [ :event | event first -> event third ]) asArray
		equals: { #typedLoad -> global. #typedStore -> global }.
	self
		should: [ self runFromTo: (self compileAsMachineCodeWithEnd: (self loadFrom: global)) ]
		faultWithKeyAt: global
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysTheVMCannotWriteTheSealedGateArea [

	"The VM domain runs the gate area, and once it is sealed may no longer write it"

	| startToEnd gateArea |
	gateArea := memory getMemoryMap codeZoneStart.
	startToEnd := self compileWithEnd: (self store: 0 at: gateArea).
	self
		should: [ self runUnderTheVMKeysIn: cogit jitDomainVM from: startToEnd ]
		faultWithKeyAt: gateArea
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainTest >> testUnderTheVMKeysTheVMCannotRunMachineCode [

	"The VM domain enters machine code only by a domain call, which switches to the JIT domain"

	| startToEnd |
	startToEnd := self compileAsMachineCodeWithEnd: [ cogit MoveCq: 7 R: ClassReg ].
	self
		should: [ self runUnderTheVMKeysIn: cogit jitDomainVM from: startToEnd ]
		faultWithKeyAt: startToEnd key
]
