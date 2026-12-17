import Lean

namespace ElevenTwenty.GadgetCutParity

def clauses : List (List Int) :=
  [[1,2,-5],[1,-2,5],[-1,2,5],[-1,-2,-5],
   [5,3,-6],[5,-3,6],[-5,3,6],[-5,-3,-6],
   [6,4,7],[6,-4,-7],[-6,4,-7],[-6,-4,7],
   [-8,7],[-9,7],[-10,7],[-10,-8],[-10,-9]]

def assignmentMask : Nat := 2^1024-1
def variableWord (v : Nat) : Nat :=
  let base := 2^(2^(v-1))
  assignmentMask/(base+1)*base

def ports : List Nat :=
  let singletons := (List.range clauses.flatten.length).map (fun i => 2^i)
  let tails := (List.range 10).flatMap (fun i =>
    let v := i+1
    let slots := (clauses.flatten.zipIdx.filter (fun q => q.1.natAbs == v)).map Prod.snd
    let leaves := slots.length + (if v≤4 then 1 else 0)
    (List.range (leaves-3)).map (fun h => ((slots.drop (h+2)).map (fun k => 2^k)).sum))
  singletons ++ tails

private def prepare : List (List Int) → Nat → List (List (Nat × Nat))
  | [], _ => []
  | c::cs, offset =>
    (c.zipIdx.map (fun (lit,j) => (offset+j, if lit<0 then assignmentMask ^^^ variableWord lit.natAbs
      else variableWord lit.natAbs))) :: prepare cs (offset+c.length)

def truthWord (flip : Nat) : Nat :=
  (prepare clauses 0).foldl (fun acc c => acc &&& c.foldl
    (fun w p => w ||| (if flip.testBit p.1 then assignmentMask ^^^ p.2 else p.2)) 0) assignmentMask

/-- Fold a 1024-bit truth table to its parity bit. -/
def parityBit (x : Nat) : Bool :=
  let a := (List.range 10).foldl (fun w i => w ^^^ (w >>> (2^i))) x
  a.testBit 0

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

theorem word_bits :
    (List.range 10).all (fun i => (List.range 1024).all (fun x =>
      (variableWord (i+1)).testBit x == x.testBit i)) = true := by decide +kernel

theorem inventory_size : ports.length = 68 := by decide +kernel

def sectorClosed (s : Nat) : Bool := !(parityBit (truthWord s))

theorem no_flip : sectorClosed 0 = true := by decide +kernel
theorem all_single_flips : ports.all sectorClosed = true := by decide +kernel

def checkRow (i : Nat) : Bool :=
  let e := ports[i]!
  (ports.drop (i+1)).all (fun f => sectorClosed (e ^^^ f))

private theorem rows_0 : ([0,1,2,3] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_1 : ([4,5,6,7] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_2 : ([8,9,10,11] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_3 : ([12,13,14,15] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_4 : ([16,17,18,19] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_5 : ([20,21,22,23] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_6 : ([24,25,26,27] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_7 : ([28,29,30,31] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_8 : ([32,33,34,35] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_9 : ([36,37,38,39] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_10 : ([40,41,42,43] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_11 : ([44,45,46,47] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_12 : ([48,49,50,51] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_13 : ([52,53,54,55] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_14 : ([56,57,58,59] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_15 : ([60,61,62,63] : List Nat).all checkRow = true := by decide +kernel
private theorem rows_16 : ([64,65,66,67] : List Nat).all checkRow = true := by decide +kernel

theorem all_distinct_double_flips : (List.range 68).all checkRow = true := by
  have cover : List.range 68 =
      [0,1,2,3] ++
      [4,5,6,7] ++
      [8,9,10,11] ++
      [12,13,14,15] ++
      [16,17,18,19] ++
      [20,21,22,23] ++
      [24,25,26,27] ++
      [28,29,30,31] ++
      [32,33,34,35] ++
      [36,37,38,39] ++
      [40,41,42,43] ++
      [44,45,46,47] ++
      [48,49,50,51] ++
      [52,53,54,55] ++
      [56,57,58,59] ++
      [60,61,62,63] ++
      [64,65,66,67] := by decide +kernel
  rw [cover]
  simp only [List.all_append, rows_0, rows_1, rows_2, rows_3, rows_4, rows_5, rows_6, rows_7, rows_8, rows_9, rows_10, rows_11, rows_12, rows_13, rows_14, rows_15, rows_16, Bool.and_self]

end ElevenTwenty.GadgetCutParity
#print axioms ElevenTwenty.GadgetCutParity.word_bits
#print axioms ElevenTwenty.GadgetCutParity.inventory_size
#print axioms ElevenTwenty.GadgetCutParity.no_flip
#print axioms ElevenTwenty.GadgetCutParity.all_single_flips
#print axioms ElevenTwenty.GadgetCutParity.all_distinct_double_flips
