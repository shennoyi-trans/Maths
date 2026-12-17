import certificates.SignWick
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace ElevenTwenty.SignAverage
open ElevenTwenty.SignWick

variable {d : ℕ}
def sign (b : Bit) : ℤ := if b = 0 then 1 else -1
private theorem sign_add : ∀ a b : Bit, sign (a+b) = sign a * sign b := by decide
def chi (x z : Row d) : ℤ := sign (∑ j, x j * z j)

theorem chi_shift (x z : Row d) (j : Fin d) :
    chi x (z+unitBit j) = chi x z * sign (x j) := by
  simp [chi, Pi.add_apply, mul_add, Finset.sum_add_distrib, unitBit, mul_ite, sign_add]

private theorem chi_swap (x z : Row d) : chi x z = chi z x := by simp [chi, mul_comm]

theorem char_sum (z : Row d) : (∑ x, chi x z) = if z=0 then (2:ℤ)^d else 0 := by
  classical
  by_cases hz : z=0
  · subst z; simp [chi, sign, ZMod.card]
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have e := Equiv.sum_comp (Equiv.addRight (unitBit j)) (fun x => chi x z)
    have flip (x : Row d) : chi (x+unitBit j) z = -chi x z := by
      rw [chi_swap, chi_shift, chi_swap z x]
      simp [sign,hj]
    simp only [Equiv.coe_addRight, flip, Finset.sum_neg_distrib] at e
    simp only [hz, ite_false]
    omega

variable {R : Type*} [CommRing R]
def eval (f : Row d → R) (x : Row d) : R := ∑ z, f z * (chi x z : R)

/-- This sum is over all original assignments; there is no field
division by two in the coefficient ring. -/
theorem sum_eval (f : Row d → R) : ∑ x, eval f x = (2:R)^d * f 0 := by
  classical
  unfold eval
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Int.cast_sum, char_sum]
  simp [apply_ite, mul_comm]

abbrev Affine (d : ℕ) (R : Type*) := R × (Fin d → R)
def value (a : Affine d R) (x : Row d) : R := a.1 + ∑ j, a.2 j * (sign (x j) : R)
def push (a : Affine d R) (f : Row d → R) (z : Row d) : R :=
  a.1*f z + ∑ j, a.2 j * f (z+unitBit j)

private theorem shifted_eval (f : Row d → R) (x : Row d) (j : Fin d) :
    (∑ z, f (z+unitBit j) * (chi x z : R)) = (sign (x j) : R)*eval f x := by
  let e := Equiv.addRight (unitBit j)
  rw [← Equiv.sum_comp e (fun z => f (z+unitBit j) * (chi x z : R))]
  unfold eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change f (z+unitBit j+unitBit j) * (chi x (z+unitBit j) : R) = _
  have cancel : z + unitBit j + unitBit j = z := by
    funext k
    simp only [Pi.add_apply, add_assoc, ZModModule.add_self, add_zero]
  rw [cancel, chi_shift, Int.cast_mul]
  ring

theorem eval_push (a : Affine d R) (f : Row d → R) (x : Row d) :
    eval (push a f) x = value a x * eval f x := by
  unfold eval push value
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [shifted_eval]
    rfl

def expand : List (Affine d R) → (Row d → R) → Row d → R
  | [], f => f
  | a::xs, f => push a (expand xs f)

theorem raw_sum (xs : List (Affine d R)) (f : Row d → R) :
    (∑ x, (xs.map (fun a => value a x)).prod * eval f x) = (2:R)^d * expand xs f 0 := by
  have eval_all (x : Row d) : eval (expand xs f) x =
      (xs.map (fun a => value a x)).prod * eval f x := by
    induction xs with
    | nil => simp [expand]
    | cons a xs ih => simp [expand, eval_push, ih, mul_assoc]
  simp_rw [← eval_all]
  exact sum_eval _

def reduced (res : R →+* Bit) (a : Affine d R) : Row d := fun j => res (a.2 j)

theorem reduction (res : R →+* Bit) (xs : List (Affine d R)) (f : Row d → R)
    (gadget : List (Row d)) (background : ∀ z, res (f z) = coeff gadget z)
    (bias : ∀ a ∈ xs, res a.1 = 0) (z : Row d) :
    res (expand xs f z) = coeff (xs.map (reduced res) ++ gadget) z := by
  induction xs generalizing z with
  | nil => simpa [expand] using background z
  | cons a xs ih =>
    simp only [expand, push, map_add, map_mul, bias a List.mem_cons_self, zero_mul, zero_add,
      map_sum, List.map_cons, List.cons_append, coeff, insertForm, reduced]
    exact Finset.sum_congr rfl (fun j _ => by rw [ih (fun b h => bias b (List.mem_cons_of_mem _ h))])

/-- A residue extension need not admit a map to F₂. Compare both
coefficient systems in the common residue ring. -/
theorem reduction_in_extension {k I : Type*} [CommRing k] (res : R →+* k)
    (embed : Bit →+* k) (mode : I → Affine d R) (A : I → Row d)
    (bias : ∀ i, res (mode i).1=0) (entries : ∀ i j, res ((mode i).2 j)=embed (A i j))
    (xs : List I) (f : Row d → R) (gadget : List (Row d))
    (bg : ∀ z, res (f z) = embed (coeff gadget z)) (z : Row d) :
    res (expand (xs.map mode) f z) = embed (coeff (xs.map A ++ gadget) z) := by
  induction xs generalizing z with
  | nil => simpa [expand] using bg z
  | cons i xs ih =>
    simp only [List.map_cons, List.cons_append, expand, push, map_add, map_mul, bias, zero_mul,
      zero_add, map_sum, entries, ih, coeff, insertForm]

end ElevenTwenty.SignAverage
#print axioms ElevenTwenty.SignAverage.raw_sum
#print axioms ElevenTwenty.SignAverage.reduction
#print axioms ElevenTwenty.SignAverage.reduction_in_extension
