"
I test how machine code leaves for the VM under JITDOMAIN: each trampoline is a gate, entered through a thunk.

- Gates (the trampolines, the enilopmarts and the routines called from C) stay at the start of the code zone.
  A gate starts with domlpad 0, 1 and returns with domret.
- From the next page boundary on, the fixed code area holds a thunk per gate and the helpers machine code calls
  without leaving. A thunk is:
      auipc/addi x5, gate
      domcall x0, x5, 0, 1
      ret
  Machine code calls the thunk, and every variable
  that records a trampoline records its thunk.
- The enilopmarts reset the Domain Return Stack to the base the VM captured on entry, dropping the records of the
  exits that never returned.
"
Class {
	#name : 'VMRISCV64JITDomainExitTest',
	#superclass : 'VMSimpleStackBasedCogitAbstractTest',
	#category : 'VMMakerTests-JitTests',
	#package : 'VMMakerTests',
	#tag : 'JitTests'
}

{ #category : 'tests' }
VMRISCV64JITDomainExitTest class >> wordSizeParameters [

	^ ParametrizedTestMatrix new
		addCase: { #ISA -> #'riscv64' . #wordSize -> 8 . #jitDomain -> true };
		addCase: { #ISA -> #'riscv64' . #wordSize -> 8 . #jitDomain -> true . #jitDomainGateChecks -> false };
		yourself
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> addressesNamed: aString [

	"The addresses the run-time table records for aString: the gate, then the thunk"

	| table |
	table := cogit instVarNamed: 'trampolineAddresses'.
	^ ((0 to: (cogit instVarNamed: 'trampolineTableIndex') - 1 by: 2)
		select: [ :i | (table at: i) = aString ])
		collect: [ :i | table at: i + 1 ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> assertPrimitiveGateStopsOnArgumentCount: argumentCount [

	"The primitive gate stops on argumentCount, set by machine code: it calls nothing and does not return"

	| function thunk startToEnd |
	self jitDomainGateChecks ifFalse: [ ^ self skip ].
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	interpreter argumentCount: argumentCount.
	machineSimulator
		temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function);
		receiverRegisterValue: 0.

	"Unicorn reports the ebreak as an invalid instruction"
	self should: [ self runFromTo: startToEnd ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopArgumentCount.
	self assert: machineSimulator receiverRegisterValue equals: 0
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> assertStoppedFor: reason [

	"Machine code stopped at a gate's ebreak, followed by the word that says why"

	| pc |
	pc := machineSimulator instructionPointerRegisterValue.
	self assert: (self wordAt: pc) equals: 16r00100073.
	self assert: (self wordAt: pc + 4) equals: (cogit jitDomainStopMarker bitOr: reason)
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> assertPrimitiveGateStopsOnSlot: slot [

	"The primitive gate stops on slot, forged by machine code: it calls nothing and does not return"

	| function thunk startToEnd |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	cogit jitDomainPrimitiveSlotFor: function.
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	machineSimulator
		temporaryRegisterValue: slot;
		receiverRegisterValue: 0;
		classRegisterValue: 0.

	"Unicorn reports the ebreak as an invalid instruction"
	self should: [ self runFromTo: startToEnd ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopSlot.
	self assert: machineSimulator receiverRegisterValue equals: 0.
	self assert: machineSimulator classRegisterValue equals: 0
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> base [

	^ self domainReturnStackBase
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> callThunk: thunk [

	"Compile a call site: CallRT: thunk; ClassReg := 7. Answer its start and end addresses."

	| start end |
	start := self compile: [
		cogit CallRT: thunk.
		cogit MoveCq: 7 R: ClassReg.
		end := cogit Label ] bytecodes: 10.
	^ start -> end address
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> callThunk: thunk withSP: sp fp: fp [

	"Call thunk from machine code with the stack and frame pointers sp and fp. Answer true if the gate ran its
	 C function, which sets ReceiverResultReg to 42, and false if it stopped at an ebreak first"

	| startToEnd |
	startToEnd := self callThunk: thunk.
	"Machine code calls the thunk: from the JIT domain, also after a gate stopped in the VM domain"
	self hart curdom: cogit jitDomainCode.
	machineSimulator
		receiverRegisterValue: 0;
		smalltalkStackPointerRegisterValue: sp;
		framePointerRegisterValue: fp.
	[ self runFromTo: startToEnd ]
		on: UnicornError
		do: [ :e |
			self assertStoppedFor: cogit jitDomainStopStackPointers.
			self assert: machineSimulator receiverRegisterValue equals: 0.
			^ false ].
	self assert: machineSimulator receiverRegisterValue equals: 42.
	^ true
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> compileResumableCode: aBlock [

	"Compile machine code a frame can be resumed in: a call, then aBlock's code at the return address, then
	 ClassReg := 7. Answer the return address and the end address. The call is never run."

	| start resume end |
	start := self compile: [
		cogit CallRT: cogit jitDomainResumeStub.
		resume := cogit Label.
		aBlock value.
		cogit MoveCq: 7 R: ClassReg.
		end := cogit Label ] bytecodes: 10.
	^ resume address -> end address
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> enterMachineCodeAt: target until: end [

	"Run ceEnterCogCodePopReceiverReg from the VM domain, as the VM does: it pops the receiver (13) and the
	 target from the Smalltalk stack and enters machine code at the target through the resume stub"

	| sp |
	sp := self stackPagesMiddle.
	memory longAt: sp put: 13.
	memory longAt: sp + 8 put: target.
	interpreter stackPointer: sp; framePointer: sp + 32.
	machineSimulator receiverRegisterValue: 0; classRegisterValue: 0.
	self hart curdom: cogit jitDomainVM.
	self runFromTo: (self addressesNamed: 'ceEnterCogCodePopReceiverReg') first -> end
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> entryPad [

	"domlpad DOM1, 0: the pad of every address the VM enters machine code at"

	^ cogit backEnd domainLandingPad: cogit jitDomainCode label: 0
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> fakeCFunction: aBlock [

	"Machine code standing for a C function: aBlock's code, then ret. Answer its address."

	^ self gateWith: [
		cogit zeroOpcodeIndex.
		aBlock value.
		cogit RetN: 0 ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> gateWith: aBlock [

	"Generate a gate whose code aBlock generates, as generateTrampolines does, and answer its address"

	| gate |
	cogit allocateOpcodes: 80 bytecodes: 0.
	aBlock value.
	gate := cogit methodZoneBase.
	cogit outputInstructionsForGeneratedRuntimeAt: gate.
	^ gate
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> generateRunTime [

	cogit generateTrampolines.
	cogit methodZone manageFrom: cogit methodZoneBase to: memory getMemoryMap codeZoneEnd
]

{ #category : 'accessing' }
VMRISCV64JITDomainExitTest >> hart [

	^ machineSimulator jitDomain
]

{ #category : 'running' }
VMRISCV64JITDomainExitTest >> jitCompilerClass [

	^ StackToRegisterMappingCogit
]

{ #category : 'methods under test' }
VMRISCV64JITDomainExitTest >> methodWithABlock [

	^ [ self foo ]
]

{ #category : 'methods under test' }
VMRISCV64JITDomainExitTest >> methodWithAPrimitive [

	"A primitive machine code calls through the primitive gate, setting argumentCount, newMethod and primFailCode"

	<primitive: 130>
	^ nil
]

{ #category : 'methods under test' }
VMRISCV64JITDomainExitTest >> methodWithASend [

	^ self foo
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> runFromTo: startToEnd [

	machineSimulator startAt: startToEnd key until: startToEnd value timeout: 0 count: 1000
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> should: aBlock faultWith: aSubcode [

	| fault |
	fault := nil.
	aBlock on: JITDomainFault do: [ :e | fault := e ].
	self assert: fault notNil description: 'no domain CFI fault'.
	self assert: fault subcode equals: aSubcode
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> signed: aValue bits: aNumber [

	^ aValue >= (1 << (aNumber - 1))
		ifTrue: [ aValue - (1 << aNumber) ]
		ifFalse: [ aValue ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> stackPagesMiddle [

	^ cogit getJitDomainStackZoneBottom + cogit getJitDomainStackZoneTop // 2 bitClear: 15
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> targetOfThunk: thunk [

	"Decode the gate address of auipc/addi x5"

	^ thunk
		+ ((self signed: (self wordAt: thunk) >> 12 bits: 20) << 12)
		+ (self signed: (self wordAt: thunk + 4) >> 20 bits: 12)
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCCallGatePassesArgumentsAndResult [

	"A gate that calls a fixed C routine (ceCheckProfileTick, mcprimHashMultiply) leaves the C argument and
	 result registers alone"

	| function thunk start end |
	function := self fakeCFunction: [
		cogit AddCq: 1 R: cogit backEnd cResultRegister ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	start := self compile: [
		cogit MoveCq: 41 R: cogit backEnd cResultRegister.
		cogit CallRT: thunk.
		cogit MoveR: cogit backEnd cResultRegister R: ReceiverResultReg.
		end := cogit Label ] bytecodes: 10.

	self runFromTo: start -> end address.

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: self hart drsDepth equals: 0.
	self assert: self hart dsp equals: self base
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCCallGateReloadsTheThreadPointer [

	"Machine code changes tp before calling a gate. The gate reloads the VM thread's before calling C"

	| thunk startToEnd |
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit
		genCCallGateFor: (self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ])
		called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	machineSimulator x4: 16r1000.

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator x4 equals: self vmThreadPointer
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCCallGateReloadsVarBaseReg [

	"Machine code aims VarBaseReg elsewhere before calling a gate that starts with jitDomainStartGate:. The
	 gate reloads it before addressing any VM global: the C function finds varBaseAddress"

	| function thunk start end |
	function := self fakeCFunction: [ cogit MoveR: VarBaseReg R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	start := self compile: [
		cogit MoveCq: 16r1000 R: VarBaseReg.
		cogit CallRT: thunk.
		end := cogit Label ] bytecodes: 10.

	self runFromTo: start -> end address.

	self assert: machineSimulator receiverRegisterValue equals: cogit varBaseAddress
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCCallGateRunsCOnTheCStack [

	"The gate saves the stack and frame pointers machine code called it with into stackPointer and
	 framePointer, runs the C function on the C stack the VM captured, and returns to the Smalltalk stack"

	| function thunk start end smalltalkSP smalltalkFP |
	function := self fakeCFunction: [ cogit MoveR: SPReg R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	start := self compile: [
		cogit CallRT: thunk.
		end := cogit Label ] bytecodes: 10.
	smalltalkSP := machineSimulator smalltalkStackPointerRegisterValue.
	smalltalkFP := machineSimulator framePointerRegisterValue.

	self runFromTo: start -> end address.

	self
		assert: machineSimulator receiverRegisterValue
		equals: cogit getCStackPointer asInteger - cogit jitDomainGateFrameSize.
	self assert: interpreter stackPointer equals: smalltalkSP.
	self assert: interpreter framePointer equals: smalltalkFP.
	self assert: machineSimulator smalltalkStackPointerRegisterValue equals: smalltalkSP.
	self assert: machineSimulator framePointerRegisterValue equals: smalltalkFP
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCCallGateThatDoesNotReturnStopsIfTheFunctionReturns [

	"A gate for a C routine that never returns (ceSendFromInLineCacheMiss:) stops after the call: if the routine
	 returns anyway, machine code does not resume"

	| function thunk startToEnd |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall' returns: false.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	machineSimulator classRegisterValue: 0.

	"Unicorn reports the ebreak as an invalid instruction"
	self should: [ self runFromTo: startToEnd ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopReturned.
	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 0
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCallThroughGatePassesArgumentsAndResult [

	"compileCallThroughGate:… marshals the arguments as compileCallFor:… does, calls the thunk and fetches the
	 C result"

	| function thunk startToEnd |
	function := self fakeCFunction: [
		cogit AddCq: 1 R: cogit backEnd cResultRegister ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self compileWithEnd: [
		cogit
			compileCallThroughGate: thunk
			numArgs: 1
			arg: (cogit trampolineArgConstant: 41)
			arg: nil
			arg: nil
			arg: nil
			resultReg: ClassReg
			regsToSave: cogit emptyRegisterMask ].

	self runFromTo: startToEnd.

	self assert: machineSimulator classRegisterValue equals: 42.
	self assertDomainCallThrough: thunk.
	self assert: self hart drsDepth equals: 0.
	self assert: self hart dsp equals: self base
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCannotResumePCStartsWithAnEntryPadAndGoesToItsThunk [

	"The VM installs ceCannotResumePC as a frame's pc and enters it when it resumes the frame"

	| pc thunk |
	self generateRunTime.
	pc := cogit ceCannotResumePC.
	thunk := (self addressesNamed: 'ceCannotResumeTrampoline') second.
	self assert: (pc between: cogit jitDomainFixedCodeStart and: cogit methodZoneBase - 1).
	self assert: (self addressesNamed: 'ceCannotResumePC') equals: { pc }.
	self assert: (self wordAt: pc) equals: self entryPad.

	machineSimulator startAt: pc until: thunk timeout: 0 count: 100.
	self assert: machineSimulator instructionPointerRegisterValue equals: thunk
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testCapturedBaseIsTheDomainReturnStackPointer [

	cogit genJitDomainUdspRoutines.
	self hart dsp: self base - 32.
	cogit jitDomainCaptureUdspBase.
	self assert: cogit getJitDomainUdspBase equals: self base - 32.

	self hart dsp: self base - 56.
	cogit jitDomainResetUdsp.
	self assert: self hart dsp equals: self base - 32
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testDomainCallWithoutADomainReturnStackFaults [

	"A thread without a DRS has dsp = dspbase = 0: its first domcall faults"

	| gate thunk startToEnd |
	gate := self gateWith: [
		cogit zeroOpcodeIndexForGate.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	self hart
		dspbase: 0;
		dsp: 0.

	self should: [ self runFromTo: startToEnd ] faultWith: #DRS
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testEnilopmartEntersAMethodEntryInTheJITDomain [

	| startToEnd |
	self generateRunTime.
	startToEnd := self compileWithEnd: [
		cogit genEntryPad.
		cogit MoveCq: 7 R: ClassReg ].

	self enterMachineCodeAt: startToEnd key until: startToEnd value.

	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: machineSimulator receiverRegisterValue equals: 13.
	self assert: self hart curdom equals: cogit jitDomainCode
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testEnilopmartResumesAFrameAtAReturnAddressInTheJITDomain [

	"The enilopmart drops the records above the base, then domcalls the resume stub, whose record stays: machine
	 code never returns to the enilopmart"

	| resumeToEnd |
	self generateRunTime.
	resumeToEnd := self compileResumableCode: [ ].
	self hart dsp: self base - 24.

	self enterMachineCodeAt: resumeToEnd key until: resumeToEnd value.

	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: machineSimulator receiverRegisterValue equals: 13.
	self assert: self hart curdom equals: cogit jitDomainCode.
	self assert: self hart drsDepth equals: 1.
	self assert: (self hart events detect: [ :e | e first = #domcall ]) allButFirst allButFirst
		equals: { cogit jitDomainResumeStub. cogit jitDomainVM. cogit jitDomainCode. cogit jitDomainEnterLabel }
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testEnilopmartsResetTheDomainReturnStack [

	"Enilopmarts start by dropping the records left above the base"

	| startToEnd |
	startToEnd := self compileWithEnd: [ cogit genResetUdspToBase: TempReg ].
	"Enilopmarts run in the VM domain, the only one that may write udsp"
	self hart curdom: cogit jitDomainVM.
	self hart dsp: self base - 24.
	self runFromTo: startToEnd.
	self assert: self hart dsp equals: self base
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testExternalPrimitiveLinkingLeavesMachineCodeAlone [

	"Linking an external primitive rewrites the method cache only: the machine-code call stays a call of
	 primitiveExternalCall. Machine code can write the method's header, which the rewrite would follow"

	| cogMethod methodOop before |
	self generateRunTime.
	cogit computeEntryOffsets.
	cogMethod := self jitMethod: (self class >> #methodWithASend).
	methodOop := cogMethod methodObject.
	before := (cogMethod asInteger to: cogMethod asInteger + cogMethod blockSize - 1 by: 4)
		collect: [ :address | self wordAt: address ].
	interpreter rawHeaderOf: methodOop put: cogMethod asInteger + 8.
	interpreter newMethod: methodOop.

	interpreter rewriteMethodCacheEntryForExternalPrimitiveToFunction: 0.

	self
		assert: ((cogMethod asInteger to: cogMethod asInteger + cogMethod blockSize - 1 by: 4)
			collect: [ :address | self wordAt: address ])
		equals: before
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testExternalPrimitivesCompileToPrimitiveExternalCall [

	"Machine code calls primitiveExternalCall, never the function the method's literal names, which would need
	 rewriting when the module is flushed: the answer does not depend on the method"

	self
		assert: (interpreter functionForPrimitiveExternalCall: memory nilObject)
		equals: #primitiveExternalCall
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testFullBlockStackCheckStartsWithAnEntryPad [

	"A full block's frame is resumed at its stack check too"

	| methodOop blockOop cogBlock |
	self generateRunTime.
	cogit computeEntryOffsets; computeFullBlockEntryOffsets.
	methodOop := self createMethodOopFromHostMethod: self class >> #methodWithABlock.
	blockOop := self createMethodOopFromHostMethod: (self class >> #methodWithABlock) literals first.
	"A block's last literal is its outer method"
	interpreter ultimateLiteralOf: blockOop put: methodOop.
	cogBlock := cogit cogFullBlockMethod: blockOop numCopied: 0.
	self assert: cogBlock stackCheckOffset > 0.
	self assert: (self wordAt: cogBlock asInteger + cogBlock stackCheckOffset) equals: self entryPad
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testGateReturnsThroughItsThunk [

	| gate thunk startToEnd |
	gate := self gateWith: [
		cogit zeroOpcodeIndexForGate.
		cogit MoveCq: 42 R: ReceiverResultReg.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: self hart curdom equals: cogit jitDomainCode.
	self assert: self hart drsDepth equals: 0.
	self assert: self hart dsp equals: self base
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testGateStopsOnAFramePointerOutsideTheStackPages [

	"The VM writes through framePointer, which the gate sets from the frame pointer it is entered with: it must
	 lie in the stack pages, (bottom, top], or be 0 as on returning from a base frame"

	| thunk bottom top sp |
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit
		genCCallGateFor: (self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ])
		called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	bottom := cogit getJitDomainStackZoneBottom.
	top := cogit getJitDomainStackZoneTop.
	sp := self stackPagesMiddle.

	self deny: (self callThunk: thunk withSP: sp fp: bottom).
	self assert: (self callThunk: thunk withSP: sp fp: bottom + 8).
	self assert: (self callThunk: thunk withSP: sp fp: top).
	self deny: (self callThunk: thunk withSP: sp fp: top + 8).
	self assert: (self callThunk: thunk withSP: sp fp: 0).
	self deny: (self callThunk: thunk withSP: sp fp: cogit varBaseAddress)
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testGateStopsOnAStackPointerOutsideTheStackPages [

	"The VM writes through stackPointer, which the gate sets from the stack pointer it is entered with: it must
	 lie in the stack pages, (bottom, top]"

	| thunk bottom top fp |
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit
		genCCallGateFor: (self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ])
		called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	bottom := cogit getJitDomainStackZoneBottom.
	top := cogit getJitDomainStackZoneTop.
	fp := self stackPagesMiddle.

	self assert: bottom > 0.
	self assert: top > bottom.
	self deny: (self callThunk: thunk withSP: bottom fp: fp).
	self assert: (self callThunk: thunk withSP: bottom + 8 fp: fp).
	self assert: (self callThunk: thunk withSP: top fp: fp).
	self deny: (self callThunk: thunk withSP: top + 8 fp: fp).
	self deny: (self callThunk: thunk withSP: cogit getCStackPointer asInteger fp: fp)
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testMachineCodeReturningToAnEnilopmartStops [

	| resumeToEnd |
	self generateRunTime.
	resumeToEnd := self compileResumableCode: [ cogit backEnd genDomainReturn ].

	self should: [ self enterMachineCodeAt: resumeToEnd key until: resumeToEnd value ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopEnilopmartReturned.
	self assert: self hart curdom equals: cogit jitDomainVM.
	self assert: machineSimulator classRegisterValue equals: 0
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testMayCallBackPrimitiveGateReturnsThroughTheEnilopmart [

	"The gate calls the function in the slot, then jumps to the return enilopmart, which switches back to the
	 Smalltalk stack, sets the link register to the method's return address and domrets to the thunk"

	| function enilopmart thunk startToEnd |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	enilopmart := self gateWith: [
		cogit zeroOpcodeIndex.
		cogit backEnd genLoadStackPointers.
		cogit MoveAw: interpreter instructionPointerAddress R: LinkReg.
		cogit genGateReturn ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGateReturningThrough: enilopmart called: 'testPrimitiveMayCallBack'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	interpreter instructionPointer: startToEnd key + 8.
	machineSimulator temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function).

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: interpreter primitiveFunctionPointer equals: function.
	self assert: self hart drsDepth equals: 0.
	self assert: (self hart events detect: [ :e | e first = #domcall ]) last equals: 2
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testMethodEntriesTheVMEntersStartWithAnEntryPad [

	"Besides the checked entry, the VM enters a method at its noCheckEntry (unlinked and super sends), and
	 resumes its frame at its stack check (after a stack overflow or a process switch)"

	| cogMethod |
	self generateRunTime.
	cogit computeEntryOffsets.
	cogMethod := self jitMethod: (self class >> #methodWithASend).
	self assert: (self wordAt: cogMethod asInteger + cogit entryOffset) equals: self entryPad.
	self assert: (self wordAt: cogMethod asInteger + cogit noCheckEntryOffset) equals: self entryPad.
	self assert: cogMethod stackCheckOffset > 0.
	self assert: (self wordAt: cogMethod asInteger + cogMethod stackCheckOffset) equals: self entryPad
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateAcceptsTheLargestArgumentCount [

	| function thunk startToEnd |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	interpreter argumentCount: 15.
	machineSimulator temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function).

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateCallsTheFunctionInItsSlot [

	"The primitive gate calls the function in the slot machine code passes, not the one in
	 primitiveFunctionPointer, which it sets, and returns to the call site through its thunk"

	| function forged thunk startToEnd |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	forged := self fakeCFunction: [ cogit MoveCq: 13 R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	interpreter primitiveFunctionPointer: forged.
	startToEnd := self callThunk: thunk.
	machineSimulator temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function).

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: interpreter primitiveFunctionPointer equals: function.
	self assert: self hart curdom equals: cogit jitDomainCode.
	self assert: self hart drsDepth equals: 0.
	self assert: self hart dsp equals: self base.
	self assert: (self hart events detect: [ :e | e first = #domcall ]) last equals: 2
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateReturnsToTheStackThePrimitiveLeft [

	"The primitive runs on the C stack and pops its argument through stackPointer, as primitives do. The gate
	 returns to the Smalltalk stack as the primitive left it"

	| function thunk startToEnd smalltalkSP |
	function := self fakeCFunction: [
		cogit MoveR: SPReg R: ReceiverResultReg.
		cogit MoveAw: cogit stackPointerAddress R: TempReg.
		cogit AddCq: self wordSize R: TempReg.
		cogit MoveR: TempReg Aw: cogit stackPointerAddress ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self compileWithEnd: [ cogit CallRT: thunk ].
	machineSimulator temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function).
	smalltalkSP := machineSimulator smalltalkStackPointerRegisterValue.

	self runFromTo: startToEnd.

	self
		assert: machineSimulator receiverRegisterValue
		equals: cogit getCStackPointer asInteger - cogit jitDomainGateFrameSize.
	self assert: interpreter stackPointer equals: smalltalkSP + self wordSize.
	self assert: machineSimulator smalltalkStackPointerRegisterValue equals: smalltalkSP + self wordSize
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateStopsOnANegativeArgumentCount [

	self assertPrimitiveGateStopsOnArgumentCount: -1
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateStopsOnASlotOutOfTheTable [

	self assertPrimitiveGateStopsOnSlot: cogit jitDomainPrimitiveSlots
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateStopsOnAnArgumentCountAboveTheMaximum [

	self assertPrimitiveGateStopsOnArgumentCount: 16
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateStopsOnAnEmptySlot [

	self assertPrimitiveGateStopsOnSlot: cogit jitDomainPrimitiveSlots - 1
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveSlotsAreSharedAndReused [

	"A function keeps its slot, and the slot of a forgotten function goes to the next new one"

	| first second |
	first := cogit jitDomainPrimitiveSlotFor: 16r1000.
	self assert: (cogit jitDomainPrimitiveSlotFor: 16r1000) equals: first.
	second := cogit jitDomainPrimitiveSlotFor: 16r2000.
	self deny: second equals: first.
	cogit jitDomainForgetPrimitiveFunction: 16r1000.
	self assert: (cogit jitDomainPrimitiveSlotFor: 16r3000) equals: first.
	self assert: (cogit jitDomainPrimitiveSlotFor: 16r2000) equals: second
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testResumeStubStopsOnAPadOutsideMachineCode [

	"A context's pc is image-controlled: one pointing at a pad word written in the heap must not be entered"

	| forged end |
	self generateRunTime.
	end := (self compileResumableCode: [ ]) value.
	forged := self stackPagesMiddle + 64.
	memory long32At: forged put: self entryPad.

	self should: [ self enterMachineCodeAt: forged until: end ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopResumeTarget.
	self assert: self hart curdom equals: cogit jitDomainCode.
	self assert: machineSimulator classRegisterValue equals: 0
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testResumeStubStopsOnATargetThatIsNeitherAnEntryNorAReturnAddress [

	| resumeToEnd |
	self generateRunTime.
	resumeToEnd := self compileResumableCode: [ cogit MoveCq: 5 R: ClassReg ].

	"The MoveCq: 7 after the MoveCq: 5: neither a pad nor after a call"
	self should: [ self enterMachineCodeAt: resumeToEnd key + 4 until: resumeToEnd value ] raise: UnicornError.

	self assertStoppedFor: cogit jitDomainStopResumeTarget.
	self assert: machineSimulator classRegisterValue equals: 0
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testGatesReachBothPagesOfJitDomainGlobalsWithOrdinaryAccesses [

	"The gates run in the VM domain: ordinary accesses, to the globals machine code reaches (below VarBaseReg)
	 and to their own (above it)"

	| accesses |
	self generateRunTime.
	accesses := self varBaseAccessesFrom: (cogit instVarNamed: 'codeBase') to: cogit jitDomainFixedCodeStart.
	self deny: accesses isEmpty.
	self assert: (accesses allSatisfy: [ :each | #( #ld #sd ) includes: each key ]).
	self assert: (accesses anySatisfy: [ :each | each value < 0 ]).
	self assert: (accesses anySatisfy: [ :each | each value >= 0 ])
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testMachineCodeReachesJitDomainGlobalsOnlyThroughTypedAccesses [

	"Outside the gate area, code runs in the JIT domain: typed accesses, and only below VarBaseReg"

	| accesses |
	self generateRunTime.
	cogit computeEntryOffsets.
	"No accessor depths: the primitive call is compiled without the retry"
	interpreter primitiveAccessorDepthTable:
		(Array new: (interpreter instVarNamed: 'primitiveTable') size withAll: -1).
	accesses := self varBaseAccessesFrom: cogit jitDomainFixedCodeStart to: cogit methodZoneBase.
	{ self class >> #methodWithASend. self class >> #methodWithAPrimitive } do: [ :method | | cogMethod |
		cogMethod := self jitMethod: method.
		accesses addAll: (self
			varBaseAccessesFrom: cogMethod asInteger
			to: cogMethod asInteger + cogMethod blockSize) ].
	self assert: (accesses anySatisfy: [ :each | each key == #dld ]).
	self assert: (accesses anySatisfy: [ :each | each key == #dsd ]).
	self assert: (accesses allSatisfy: [ :each | (#( #dld #dsd ) includes: each key) and: [ each value < 0 ] ])
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testRunTimeLayout [

	"Gates below the fixed code area, their thunks and the helpers in it, the method zone after it"

	| fixedStart |
	self generateRunTime.
	fixedStart := cogit jitDomainFixedCodeStart.
	self assert: fixedStart \\ 4096 equals: 0.
	self assert: (cogit fixedCodeCursor) equals: cogit methodZoneBase.

	#( 'ceSend0Args' 'ceSuperSendNArgs' 'ceMethodAbort1Args' 'cePICAbort2Args' 'cePICMissNArgs' 'ceStoreCheckTrampoline'
	   'ceCheckForInterruptsTrampoline' 'ceReturnToInterpreterTrampoline' 'ceBaseFrameReturnTrampoline'
	   'ceCallPrimitiveTrampoline' 'ceCallPrimitiveMayCallBackTrampoline' 'ceCheckProfileTickTrampoline'
	   'ceMcprimHashMultiplyTrampoline' 'ceCheckAndMaybeRetryPrimitiveTrampoline'
	   'ceSendFromInLineCacheMissTrampoline' 'ceSpecialObjectsOopTrampoline' ) do: [ :name |
		| addresses |
		addresses := self addressesNamed: name.
		self assert: addresses size equals: 2.
		self assert: addresses first < fixedStart.
		self assert: (addresses second between: fixedStart and: cogit methodZoneBase - 1) ].

	#( 'ceEnterCogCodePopReceiverReg' 'ceCallPIC0Args' 'cePrimReturnEnterCogCode' 'ceDereferenceSelectorIndex' ) do: [ :name |
		self assert: (self addressesNamed: name) size equals: 1.
		self assert: (self addressesNamed: name) first < fixedStart ].

	#( 'ceSmallMethodContext' 'ceLargeFullBlockContext' 'ceStoreCheckContextReceiver' ) do: [ :name |
		self assert: (self addressesNamed: name) size equals: 1.
		self assert: ((self addressesNamed: name) first between: fixedStart and: cogit methodZoneBase - 1) ]
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testSendsAreLinkedToThunks [

	"What call sites, relinking and isSendReturnPC: see: the send variables hold thunks, within [firstSend, lastSend]"

	| sends |
	self generateRunTime.
	sends := (0 to: 3) collect: [ :n | (cogit instVarNamed: 'ordinarySendTrampolines') at: n ].
	self assert: sends equals: ((0 to: 3) collect: [ :n | (self addressesNamed: 'ceSend' , (n = 3 ifTrue: [ 'N' ] ifFalse: [ n printString ]) , 'Args') second ]).
	self assert: (cogit instVarNamed: 'firstSend') equals: sends first.
	self assert: ((cogit instVarNamed: 'superSendTrampolines') at: 3) equals: (cogit instVarNamed: 'lastSend').
	self assert: (cogit instVarNamed: 'lastSend') < cogit methodZoneBase.
	self assert: (cogit instVarNamed: 'firstSend') >= cogit jitDomainFixedCodeStart
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testSpecialObjectsOopGateAnswersItInTempReg [

	"Machine code cannot read specialObjectsOop: the gate reads it and answers it in TempReg, and leaves the
	 registers the register allocator hands out alone"

	| startToEnd |
	self generateRunTime.
	startToEnd := self callThunk: (cogit instVarNamed: 'ceSpecialObjectsOopTrampoline').
	machineSimulator
		receiverRegisterValue: 16r1234;
		arg0RegisterValue: 16r5678.

	self runFromTo: startToEnd.

	self assert: machineSimulator x22 equals: memory specialObjectsOop.
	self assert: machineSimulator receiverRegisterValue equals: 16r1234.
	self assert: machineSimulator arg0RegisterValue equals: 16r5678.
	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: self hart curdom equals: cogit jitDomainCode.
	self assert: self hart drsDepth equals: 0
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testThunkEntersItsGateWithTheCallSiteReturnAddress [

	| thunk gate startToEnd |
	self generateRunTime.
	thunk := (self addressesNamed: 'ceSend1Args') second.
	gate := (self addressesNamed: 'ceSend1Args') first.
	startToEnd := self callThunk: thunk.

	machineSimulator startAt: startToEnd key until: gate + 4 timeout: 0 count: 100.

	self assert: machineSimulator instructionPointerRegisterValue equals: gate + 4.
	self assert: machineSimulator linkRegisterValue equals: startToEnd key + 8.
	self assert: self hart curdom equals: 0.
	self assert: self hart drsDepth equals: 1.
	self assert: self hart events last equals: { #domcall. thunk + 8. gate. cogit jitDomainCode. 0. 1 }
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testThunkToAPadWithAnotherLabelFaults [

	| gate thunk startToEnd |
	gate := self gateWith: [
		cogit zeroOpcodeIndex.
		cogit backend genDomainLandingPad: 0 label: 2.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.

	self should: [ self runFromTo: startToEnd ] faultWith: #LPAD
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testThunkToCodeWithoutAPadFaults [

	| gate thunk startToEnd |
	gate := self gateWith: [
		cogit zeroOpcodeIndex.
		cogit MoveCq: 42 R: ReceiverResultReg.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.

	self should: [ self runFromTo: startToEnd ] faultWith: #LPAD
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testThunksCallTheirGatesAtTheirPads [

	"Every gate starts with domlpad 0, label, and its thunk is auipc/addi x5, gate; domcall x0, x5, 0, label; ret.
	 The label is 2 for the primitive gates, 1 for the others."

	| ret checked |
	self generateRunTime.
	ret := 16r00008067.
	checked := 0.
	((cogit instVarNamed: 'trampolineAddresses') object first: (cogit instVarNamed: 'trampolineTableIndex'))
		pairsDo: [ :name :address |
			| addresses label |
			addresses := self addressesNamed: name.
			(addresses size = 2 and: [ address = addresses second ]) ifTrue: [
				label := (name beginsWith: 'ceCallPrimitive') ifTrue: [ 2 ] ifFalse: [ 1 ].
				self assert: (self targetOfThunk: address) equals: addresses first.
				self assert: (self wordAt: address + 8) equals: (cogit backend domainCallTo: 5 domain: 0 label: label).
				self assert: (self wordAt: address + 12) equals: ret.
				self assert: (self wordAt: addresses first) equals: (cogit backend domainLandingPad: 0 label: label).
				checked := checked + 1 ] ].
	self assert: checked > 40
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> compileWithEnd: aBlock [

	| start end |
	start := self compile: [ aBlock value. end := cogit Label ] bytecodes: 10.
	^ start -> end address
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testTrampolineGateReloadsTheThreadPointer [

	"Machine code changes tp before calling a gate that starts with zeroOpcodeIndexForGate, as every
	 trampoline does. The gate reloads the VM thread's right after its pad"

	| gate thunk startToEnd |
	gate := self gateWith: [
		cogit zeroOpcodeIndexForGate.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	machineSimulator x4: 16r1000.

	self runFromTo: startToEnd.

	self assert: machineSimulator x4 equals: self vmThreadPointer
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testTrampolineGateReloadsVarBaseReg [

	"Machine code aims VarBaseReg elsewhere before calling a gate that starts with zeroOpcodeIndexForGate,
	 as every trampoline does. The gate reloads it right after its pad"

	| gate thunk start end |
	gate := self gateWith: [
		cogit zeroOpcodeIndexForGate.
		cogit MoveR: VarBaseReg R: ReceiverResultReg.
		cogit genGateReturn ].
	thunk := cogit gateEntryFor: gate called: 'testGate'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	start := self compile: [
		cogit MoveCq: 16r1000 R: VarBaseReg.
		cogit CallRT: thunk.
		end := cogit Label ] bytecodes: 10.

	self runFromTo: start -> end address.

	self assert: machineSimulator receiverRegisterValue equals: cogit varBaseAddress
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testTrampolineStopsOnStackPointersOutsideTheStackPages [

	"Ordinary trampolines check the stack and frame pointers too, in genSmalltalkToCStackSwitch:. This one is
	 built as compileTrampolineFor:… builds them: it pushes the link register first, and checks the stack
	 pointer after the push"

	| function thunk top middle |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	thunk := cogit
		gateEntryFor: (self gateWith: [
			cogit zeroOpcodeIndexForGate.
			cogit genSmalltalkToCStackSwitch: true.
			cogit CallFullRT: function.
			cogit backEnd genLoadStackPointers.
			cogit PopR: LinkReg.
			cogit genGateReturn ])
		called: 'testTrampoline'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	top := cogit getJitDomainStackZoneTop.
	middle := self stackPagesMiddle.

	self assert: (self callThunk: thunk withSP: middle fp: middle).
	self assert: (self callThunk: thunk withSP: top + 8 fp: middle).
	self deny: (self callThunk: thunk withSP: top + 16 fp: middle).
	self deny: (self callThunk: thunk withSP: middle fp: cogit getJitDomainStackZoneBottom)
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> varBaseAccessesFrom: start to: end [

	"Answer the doubleword loads and stores off VarBaseReg (x26) in [start, end), each as kind -> offset, kind
	 being #ld, #sd, #dld or #dsd"

	| accesses |
	accesses := OrderedCollection new.
	start to: end - 1 by: 4 do: [ :address | | word kind offset |
		word := self wordAt: address.
		(((word >> 15) bitAnd: 16r1F) = 26 and: [ ((word >> 12) bitAnd: 7) = 3 ]) ifTrue: [
			kind := (Dictionary newFromPairs: #( 16r03 #ld 16r23 #sd 16r0B #dld 16r2B #dsd ))
				at: (word bitAnd: 16r7F)
				ifAbsent: [ nil ].
			kind ifNotNil: [
				offset := (kind == #ld or: [ kind == #dld ])
					ifTrue: [ word >> 20 ]
					ifFalse: [ ((word >> 25) << 5) bitOr: ((word >> 7) bitAnd: 16r1F) ].
				offset >= 2048 ifTrue: [ offset := offset - 4096 ].
				accesses add: kind -> offset ] ] ].
	^ accesses
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> wordAt: anAddress [

	^ (machineSimulator memoryAt: anAddress readNext: 4) unsignedLongAt: 1 bigEndian: false
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainExitTest >> testUnderTheVMKeysCallThroughGateRuns [

	"Machine code calls the thunk, which domcalls the gate; the gate runs C on the C stack and comes back, all
	 with the keys and rights the VM sets"

	| function thunk startToEnd |
	function := self fakeCFunction: [
		cogit AddCq: 1 R: cogit backEnd cResultRegister ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genCCallGateFor: function called: 'testCCall'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self compileWithEnd: [
		cogit
			compileCallThroughGate: thunk
			numArgs: 1
			arg: (cogit trampolineArgConstant: 41)
			arg: nil
			arg: nil
			arg: nil
			resultReg: ClassReg
			regsToSave: cogit emptyRegisterMask ].
	self keyMemoryAsTheVMDoes.

	self runFromTo: startToEnd.

	self assert: machineSimulator classRegisterValue equals: 42.
	self assertDomainCallThrough: thunk.
	self assert: self hart curdom equals: cogit jitDomainCode
]

{ #category : 'tests - VM keys' }
VMRISCV64JITDomainExitTest >> testUnderTheVMKeysEnilopmartEntersAMethod [

	| startToEnd |
	self generateRunTime.
	startToEnd := self compileWithEnd: [
		cogit genEntryPad.
		cogit MoveCq: 7 R: ClassReg ].
	self keyMemoryAsTheVMDoes.

	self enterMachineCodeAt: startToEnd key until: startToEnd value.

	self assert: machineSimulator classRegisterValue equals: 7.
	self assert: machineSimulator receiverRegisterValue equals: 13.
	self assert: self hart curdom equals: cogit jitDomainCode
]

{ #category : 'tests' }
VMRISCV64JITDomainExitTest >> testPrimitiveGateWithoutGateChecksCallsWhateverTheArgumentCount [

	"Without JITDOMAIN_GATE_CHECKS, the primitive gate leaves argumentCount alone"

	| function thunk startToEnd |
	self jitDomainGateChecks ifTrue: [ ^ self skip ].
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	cogit allocateOpcodes: 80 bytecodes: 0.
	thunk := cogit genPrimitiveCallGate.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	startToEnd := self callThunk: thunk.
	interpreter argumentCount: 16.
	machineSimulator temporaryRegisterValue: (cogit jitDomainPrimitiveSlotFor: function).

	self runFromTo: startToEnd.

	self assert: machineSimulator receiverRegisterValue equals: 42
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> methodSendingWithNumArgs: numArgs [

	"A method that pushes the receiver and numArgs arguments, sends its first literal with an extended send, whose
	 argument count takes an Extend B prefix (16rE1), and returns the result"

	| pushes |
	pushes := ByteArray new: numArgs + 1 withAll: 16r4C. "push self"
	^ methodBuilder
		newMethod;
		literals: { memory nilObject. memory nilObject };
		bytecodes: pushes , { 16rE1. numArgs >> 3. 16rEA. numArgs bitAnd: 7. 16r5C } asByteArray;
		buildMethod
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> sendNumArgsStopIn: aName [

	"The address of the word after the ebreak of the send count check in the send gate aName, or nil. The gates of
	 the run-time are at most 64 instructions long"

	| gate |
	gate := (self addressesNamed: aName) first.
	^ (0 to: 63)
		detect: [ :i | (self wordAt: gate + (4 * i)) = (cogit jitDomainStopMarker + cogit jitDomainStopSendNumArgs) ]
		ifFound: [ :i | gate + (4 * i) ]
		ifNone: [ nil ]
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> runSendGate: aName withNumArgs: numArgs [

	"Call the thunk of the send gate aName with numArgs in SendNumArgsReg, until just past its send count check"

	| startToEnd |
	startToEnd := self callThunk: (self addressesNamed: aName) second.
	"Machine code calls the thunk from the JIT domain, with an empty domain return stack, also after a gate stopped"
	self hart
		curdom: cogit jitDomainCode;
		dsp: self base.
	machineSimulator sendNumberOfArgumentsRegisterValue: numArgs.
	self runFromTo: startToEnd key -> ((self sendNumArgsStopIn: aName) + 4)
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testMethodSendingMoreThanMaxNumArgsIsLeftToTheInterpreter [

	"Under gate checks, the send gates stop on a count above MaxNumArgs: the Cogit compiles no such send"

	self jitDomainGateChecks ifFalse: [ ^ self skip ].
	self generateRunTime.
	cogit computeEntryOffsets.
	self assert: (cogit cog: (self methodSendingWithNumArgs: 15) selector: memory nilObject) notNil.
	self assert: (cogit cog: (self methodSendingWithNumArgs: 16) selector: memory nilObject) isNil
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testMethodSendingMoreThanMaxNumArgsIsCompiledWithoutGateChecks [

	self jitDomainGateChecks ifTrue: [ ^ self skip ].
	self generateRunTime.
	cogit computeEntryOffsets.
	self assert: (cogit cog: (self methodSendingWithNumArgs: 16) selector: memory nilObject) notNil
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testSendGateAcceptsTheLargestNumArgs [

	self jitDomainGateChecks ifFalse: [ ^ self skip ].
	self generateRunTime.
	self runSendGate: 'ceSendNArgs' withNumArgs: 15.
	self assert: machineSimulator instructionPointerRegisterValue equals: (self sendNumArgsStopIn: 'ceSendNArgs') + 4
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testSendGatesStopOnANumArgsOutOfBounds [

	"The four send gates that take the count in SendNumArgsReg"

	self jitDomainGateChecks ifFalse: [ ^ self skip ].
	self generateRunTime.
	#( 'ceSendNArgs' 'ceSuperSendNArgs' 'ceDirectedSuperSendNArgs' 'ceDirectedSuperBindingSendNArgs' ) do: [ :name |
		"-1, as the register holds it"
		{ 16. (1 << 64) - 1 } do: [ :numArgs |
			"Unicorn reports the ebreak as an invalid instruction"
			self should: [ self runSendGate: name withNumArgs: numArgs ] raise: UnicornError.
			self assertStoppedFor: cogit jitDomainStopSendNumArgs ] ]
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testSendGatesWithoutGateChecksDoNotCheckNumArgs [

	self jitDomainGateChecks ifTrue: [ ^ self skip ].
	self generateRunTime.
	#( 'ceSendNArgs' 'ceSuperSendNArgs' 'ceDirectedSuperSendNArgs' 'ceDirectedSuperBindingSendNArgs' ) do: [ :name |
		self assert: (self sendNumArgsStopIn: name) isNil ]
]

{ #category : 'tests - stack zone' }
VMRISCV64JITDomainExitTest >> testStackZoneHasAGuardPageBelowThePageStructs [

	"The VM reads and writes up to FoxCallerSavedIP + 256 words above a frame pointer the gates accepted (a frame's
	 receiver, cmNumArgs being 8 bits). From the top slot, that ends below the guard page, a memory page of its own
	 between the stack pages and their structs"

	| stackPages top structs guard |
	stackPages := interpreter stackPages.
	top := stackPages highestStackAddress.
	structs := (stackPages stackPageAt: 0) address.
	guard := structs - stackPages jitDomainStackGuardBytes.
	self assert: stackPages jitDomainStackGuardBytes equals: 4096.
	self assert: guard \\ 4096 equals: 0.
	self assert: guard > (top + self wordSize + (256 * self wordSize)).
	self
		assert: (stackPages stackPageAt: interpreter numStkPages - 1) address + (interpreter sizeof: VMStackPage)
		<= (stackPages minStackAddress + interpreter computeStackZoneSize)
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> freeStartTrampoline [

	"A gate built as compileTrampolineFor:… builds them, around a function that sets ReceiverResultReg to 42.
	 Answer its thunk"

	| function thunk |
	function := self fakeCFunction: [ cogit MoveCq: 42 R: ReceiverResultReg ].
	thunk := cogit
		gateEntryFor: (self gateWith: [
			cogit zeroOpcodeIndexForGate.
			cogit genSmalltalkToCStackSwitch: true.
			cogit CallFullRT: function.
			cogit backEnd genLoadStackPointers.
			cogit PopR: LinkReg.
			cogit genGateReturn ])
		called: 'testTrampoline'.
	cogit methodZone manageFrom: cogit fixedCodeCursor to: memory getMemoryMap codeZoneEnd.
	^ thunk
]

{ #category : 'helpers' }
VMRISCV64JITDomainExitTest >> callThunk: thunk withFreeStart: freeStart [

	"Call thunk from machine code with freeStart set to freeStart. Answer true if the gate ran its C function and
	 came back with the frame pointer machine code called it with, false if it stopped at an ebreak first"

	| startToEnd middle |
	startToEnd := self callThunk: thunk.
	middle := self stackPagesMiddle.
	"As machine code forges it: the setter's assertions do not apply"
	memory instVarNamed: #freeStart put: freeStart.
	"Machine code calls the thunk from the JIT domain, with an empty domain return stack, also after a gate stopped"
	self hart
		curdom: cogit jitDomainCode;
		dsp: self base.
	machineSimulator
		receiverRegisterValue: 0;
		smalltalkStackPointerRegisterValue: middle;
		framePointerRegisterValue: middle.
	[ self runFromTo: startToEnd ]
		on: UnicornError
		do: [ :e |
			self assertStoppedFor: cogit jitDomainStopFreeStart.
			self assert: machineSimulator receiverRegisterValue equals: 0.
			^ false ].
	self assert: machineSimulator receiverRegisterValue equals: 42.
	"The check used FPReg as scratch: the gate reloaded it from framePointer"
	self assert: machineSimulator framePointerRegisterValue equals: middle.
	^ true
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testTrampolineStopsOnAFreeStartOutsideEden [

	"Under gate checks, every gate checks freeStart against eden's bounds once it saved the stack pointers, in
	 genSmalltalkToCStackSwitch:"

	| thunk start limit |
	self jitDomainGateChecks ifFalse: [ ^ self skip ].
	thunk := self freeStartTrampoline.
	start := memory scavenger eden start.
	limit := memory scavenger eden limit.
	self assert: cogit getJitDomainEdenStart equals: start.
	self assert: cogit getJitDomainEdenLimit equals: limit.

	self assert: (self callThunk: thunk withFreeStart: start).
	self assert: (self callThunk: thunk withFreeStart: limit).
	self deny: (self callThunk: thunk withFreeStart: start - 8).
	self deny: (self callThunk: thunk withFreeStart: limit + 8).
	self deny: (self callThunk: thunk withFreeStart: 0).
	"-8, as the global holds it"
	self deny: (self callThunk: thunk withFreeStart: (1 << 64) - 8)
]

{ #category : 'tests - gate checks' }
VMRISCV64JITDomainExitTest >> testTrampolineWithoutGateChecksDoesNotCheckFreeStart [

	self jitDomainGateChecks ifTrue: [ ^ self skip ].
	self assert: (self callThunk: self freeStartTrampoline withFreeStart: 0)
]
