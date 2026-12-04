Class {
	#name : 'UnicornInvalidMemoryAccess',
	#superclass : 'Error',
	#instVars : [
		'type',
		'address',
		'size',
		'value'
	],
	#category : 'VMMakerTests-Unicorn',
	#package : 'VMMakerTests',
	#tag : 'Unicorn'
}

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> address [
	^ address
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> address: anObject [
	address := anObject
]

{ #category : 'testing' }
UnicornInvalidMemoryAccess >> isFetch [

	"The access types are values, not bits: UC_MEM_READ_UNMAPPED shares bits with UC_MEM_FETCH"

	^ { UcMemoryAccessType UC_MEM_FETCH. UcMemoryAccessType UC_MEM_FETCH_UNMAPPED. UcMemoryAccessType UC_MEM_FETCH_PROT }
		anySatisfy: [ :fetch | fetch value = self type value ]
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> messageText [

	^ type item asString, ' at ', address hex
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> size [
	^ size
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> size: anObject [
	size := anObject
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> type [
	^ type
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> type: anObject [
	type := anObject
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> value [
	^ value
]

{ #category : 'accessing' }
UnicornInvalidMemoryAccess >> value: anObject [
	value := anObject
]
