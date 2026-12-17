import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace ElevenTwenty.SignWick

abbrev Bit := ZMod 2
abbrev Row (d : ℕ) := Fin d → Bit
variable {d : ℕ}

def unitBit (j : Fin d) : Row d := fun k => if k = j then 1 else 0

def insertForm (a : Row d) (f : Row d → Bit) (z : Row d) : Bit :=
  ∑ j, a j * f (z + unitBit j)

/-- Coefficient of a sign character in the product of the listed linear forms.
The exponent of each physical sign is counted modulo two. -/
def coeff : List (Row d) → Row d → Bit
  | [], z => if z = 0 then 1 else 0
  | a :: xs, z => insertForm a (coeff xs) z

def deriv (j : Fin d) (f : Row d → Bit) (z : Row d) : Bit :=
  (1 + z j) * f (z + unitBit j)

theorem deriv_insert (j : Fin d) (a : Row d) (f : Row d → Bit) (z : Row d) :
    deriv j (insertForm a f) z = a j * f z + insertForm a (deriv j f) z := by
  classical
  unfold deriv insertForm
  rw [Finset.mul_sum]
  have cancel : z + unitBit j + unitBit j = z := by
    funext k
    simp only [Pi.add_apply, add_assoc, ZModModule.add_self, add_zero]
  calc
    _ = ∑ k, ((if k = j then a k * f z else 0) +
          a k * ((1 + (z + unitBit k) j) * f (z + unitBit k + unitBit j))) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = j
      · subst k
        simp only [↓reduceIte, cancel, Pi.add_apply, unitBit]
        have one : (1+1 : Bit) = 0 := by decide
        rw [show 1 + (z j + 1) = z j by
          calc
            _ = (1+1)+z j := by ac_rfl
            _ = _ := by rw [one, zero_add]]
        ring
      · simp only [h, ite_false, zero_add]
        rw [add_right_comm z (unitBit j) (unitBit k)]
        simp only [Pi.add_apply, unitBit, Ne.symm h, ite_false, add_zero]
        ring
    _ = _ := by rw [Finset.sum_add_distrib]; simp

def deletions {α : Type*} : List α → List (α × List α)
  | [] => []
  | a :: xs => (a,xs) :: (deletions xs).map (fun q => (q.1, a :: q.2))

theorem deriv_coeff (j : Fin d) (xs : List (Row d)) (z : Row d) :
    deriv j (coeff xs) z =
      ((deletions xs).map (fun q => q.1 j * coeff q.2 z)).sum := by
  induction xs generalizing z with
  | nil =>
    simp only [deriv, coeff, deletions, List.map_nil, List.sum_nil]
    split_ifs with h
    · have hj := congrFun h j
      simp [unitBit] at hj
      rw [add_comm, hj, zero_mul]
    · simp
  | cons a xs ih =>
    change deriv j (insertForm a (coeff xs)) z = _
    rw [deriv_insert]
    simp only [deletions, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    simp only [insertForm, ih]
    induction deletions xs with
    | nil => simp
    | cons q qs hq =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [hq]
      simp only [Function.comp_apply, coeff, insertForm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Binary Wick expansion after averaging all independent physical signs. -/
theorem moment_pair_recursion (a : Row d) (xs : List (Row d)) :
    coeff (a :: xs) 0 =
      ((deletions xs).map (fun q => (∑ j, a j * q.1 j) * coeff q.2 0)).sum := by
  change (∑ j, a j * coeff xs (0 + unitBit j)) = _
  have h (j : Fin d) : coeff xs (0 + unitBit j) =
      ((deletions xs).map (fun q => q.1 j * coeff q.2 0)).sum := by
    simpa [deriv] using deriv_coeff j xs 0
  simp only [h]
  induction deletions xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

end ElevenTwenty.SignWick
#print axioms ElevenTwenty.SignWick.moment_pair_recursion
