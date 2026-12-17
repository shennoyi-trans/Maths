import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.OrderedLayers
open scoped Classical
variable {n : ℕ}

noncomputable def extVal (x : Fin n → ℝ) (i : ℕ) := if h : i<n then x ⟨i,h⟩ else 0
noncomputable def jump (x : Fin n → ℝ) (j : Fin n) := x j-extVal x (j.val+1)
noncomputable def mass (x : Fin n → ℝ) := ∑ i,x i
noncomputable def coeff (x : Fin n → ℝ) (j : Fin n) := ((j.val:ℝ)+1)*jump x j/mass x
noncomputable def vertex (x : Fin n → ℝ) (j i : Fin n) :=
  if i≤j then mass x/((j.val:ℝ)+1) else 0

theorem jump_nonneg (x : Fin n → ℝ) (order : Antitone x) (pos : ∀ i,0≤x i) (j : Fin n) :
    0≤jump x j := by
  unfold jump extVal
  split
  next h => exact sub_nonneg.mpr (order (show j≤⟨j.val+1,h⟩ from Nat.le_succ _))
  next => simpa using pos j

private theorem telescope (x : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i≤j then jump x j else 0)=x i := by
  let f (j : ℕ) := extVal x (max i.val j)
  have eq (j : Fin n) : (if i≤j then jump x j else 0)=f j.val-f (j.val+1) := by
    by_cases h : i≤j
    · have le : i.val≤j.val := h
      simp [f,jump,h,max_eq_right (show i.val≤j.val+1 by omega),extVal,j.isLt]
    · have lt : j.val<i.val := Nat.lt_of_not_ge h
      simp [f,h,max_eq_left lt.le,max_eq_left (show j.val+1≤i.val by omega)]
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => f j-f (j+1)),Finset.sum_range_sub']
  simp [f,extVal,i.isLt,Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)]

theorem reconstruct (x : Fin n → ℝ) (pos : 0<mass x) (i : Fin n) :
    (∑ j,coeff x j*vertex x j i)=x i := by
  rw [← telescope x i]
  apply Finset.sum_congr rfl
  intro j _
  unfold coeff vertex
  split
  next => field_simp [pos.ne']
  next => simp

theorem vertex_mass (x : Fin n → ℝ) (j : Fin n) : (∑ i,vertex x j i)=mass x := by
  classical
  unfold vertex
  rw [← Finset.sum_filter]
  have cut : Finset.univ.filter (fun i => i≤j)=Finset.Iic j := by ext; simp
  simp [cut,Fin.card_Iic]
  field_simp

theorem normalized (x : Fin n → ℝ) (pos : 0<mass x) : (∑ j,coeff x j)=1 := by
  apply mul_right_cancel₀ pos.ne'
  rw [one_mul,Finset.sum_mul]
  calc
    _ = ∑ j, ∑ i, coeff x j*vertex x j i := by simp only [← Finset.mul_sum,vertex_mass]
    _ = mass x := by rw [Finset.sum_comm]; simp only [reconstruct x pos,mass]

end ElevenTwenty.OrderedLayers
#print axioms ElevenTwenty.OrderedLayers.jump_nonneg
#print axioms ElevenTwenty.OrderedLayers.reconstruct
#print axioms ElevenTwenty.OrderedLayers.normalized
