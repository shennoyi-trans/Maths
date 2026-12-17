import certificates.GadgetCutParity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ElevenTwenty.GadgetTruth
open ElevenTwenty.GadgetCutParity
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2048

private theorem all_congr {T : Type*} (xs : List T) (f g : T → Bool)
    (h : ∀ t ∈ xs, f t = g t) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp only [List.all_cons,h t List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem any_congr {T : Type*} (xs : List T) (f g : T → Bool)
    (h : ∀ t ∈ xs, f t = g t) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp only [List.any_cons,h t List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private def indexClauses : List (List Int) → Nat → List (List (Nat × Int))
  | [], _ => []
  | c::cs, k => (c.zipIdx.map (fun (l,j) => (k+j,l))) :: indexClauses cs (k+c.length)

def satisfied (flip assignment : Nat) : Bool :=
  (indexClauses clauses 0).all (fun c => c.any (fun p =>
    (assignment.testBit (p.2.natAbs-1) ^^ decide (p.2<0)) ^^ flip.testBit p.1))

private def litWord (flip : Nat) (p : Nat × Int) :=
  let w := if p.2<0 then assignmentMask ^^^ variableWord p.2.natAbs else variableWord p.2.natAbs
  if flip.testBit p.1 then assignmentMask ^^^ w else w

private theorem eval_and {T : Type*} (xs : List T) (f : T → Nat) (w x : Nat) :
    (xs.foldl (fun a b => a &&& f b) w).testBit x = (w.testBit x && xs.all (fun u => (f u).testBit x)) := by
  induction xs generalizing w with
  | nil => simp
  | cons a xs ih => simp [ih,Bool.and_assoc]

private theorem eval_or {T : Type*} (xs : List T) (f : T → Nat) (w x : Nat) :
    (xs.foldl (fun a b => a ||| f b) w).testBit x = (w.testBit x || xs.any (fun u => (f u).testBit x)) := by
  induction xs generalizing w with
  | nil => simp
  | cons a xs ih => simp [ih,Bool.or_assoc]

theorem truth_semantics (flip x : Nat) (hx : x<1024) :
    (truthWord flip).testBit x = satisfied flip x := by
  have eq : truthWord flip = (indexClauses clauses 0).foldl (fun acc c =>
      acc &&& c.foldl (fun w p => w ||| litWord flip p) 0) assignmentMask := by rfl
  rw [eq,eval_and]
  simp only [assignmentMask,Nat.testBit_two_pow_sub_one,hx,decide_true,Bool.true_and,satisfied]
  have valid : (indexClauses clauses 0).all (fun c => c.all
      (fun p => decide (1≤p.2.natAbs ∧ p.2.natAbs≤10))) = true := by decide +kernel
  apply all_congr
  intro c hc
  rw [eval_or]
  simp only [Nat.zero_testBit,Bool.false_or]
  apply any_congr
  intro p hp
  have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid c hc) p hp)
  have hb := List.all_eq_true.mp (List.all_eq_true.mp word_bits (p.2.natAbs-1)
    (List.mem_range.mpr (by omega))) x (List.mem_range.mpr hx)
  have hvar : (variableWord p.2.natAbs).testBit x = x.testBit (p.2.natAbs-1) := by
    simpa [Nat.sub_add_cancel bound.1] using hb
  have hu : assignmentMask.testBit x = true :=
    (Nat.testBit_two_pow_sub_one 1024 x).trans (decide_eq_true hx)
  unfold litWord
  by_cases hn : p.2<0 <;> cases flip.testBit p.1 <;>
    simp [hn,hu,hvar]

private def asBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem folded_parity (n x pos : Nat) :
    asBit (((List.range n).foldl (fun w i => w ^^^ (w >>> (2^i))) x).testBit pos) =
      ∑ k ∈ Finset.range (2^n), asBit (x.testBit (pos+k)) := by
  induction n generalizing pos with
  | zero => simp
  | succ n ih =>
    have addBit : ∀ a b, asBit (a ^^ b) = asBit a + asBit b := by decide
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,Nat.testBit_xor,Nat.testBit_shiftRight,addBit,ih]
    rw [pow_succ,Nat.mul_two,Finset.sum_range_add]
    simp [Nat.add_assoc,Nat.add_left_comm]

theorem sector_even (flip : Nat) (h : sectorClosed flip = true) :
    Even ((Finset.range 1024).filter (fun x => satisfied flip x)).card := by
  have hp : parityBit (truthWord flip) = false := by simpa [sectorClosed] using h
  have hf := folded_parity 10 (truthWord flip) 0
  change asBit (parityBit (truthWord flip)) = _ at hf
  rw [hp] at hf
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    _ = ∑ x ∈ Finset.range 1024, asBit (satisfied flip x) := by simp [asBit]
    _ = ∑ x ∈ Finset.range 1024, asBit ((truthWord flip).testBit x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [truth_semantics flip x (Finset.mem_range.mp hx)]
    _ = 0 := by simpa [asBit] using hf.symm

theorem double_sector_even (i j : Fin 68) (order : i.val < j.val) :
    Even ((Finset.range 1024).filter (fun x => satisfied (ports[i.val]! ^^^ ports[j.val]!) x)).card := by
  have checked := List.all_eq_true.mp all_distinct_double_flips i.val (List.mem_range.mpr i.isLt)
  apply sector_even
  apply List.all_eq_true.mp checked
  apply List.mem_drop_iff_getElem.mpr
  have hj : j.val < ports.length := by rw [inventory_size]; exact j.isLt
  refine ⟨j.val-(i.val+1),by omega,?_⟩
  simp [show i.val+1+(j.val-(i.val+1))=j.val by omega,hj]

end ElevenTwenty.GadgetTruth
#print axioms ElevenTwenty.GadgetTruth.truth_semantics
#print axioms ElevenTwenty.GadgetTruth.sector_even
#print axioms ElevenTwenty.GadgetTruth.double_sector_even
