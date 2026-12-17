import certificates.SignWick
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

namespace ElevenTwenty.BinaryGaussian
open ElevenTwenty.SignWick

private theorem sum_symmetric (n : ℕ) (g : Fin n → Fin n → Bit)
    (h : ∀ i j, g i j = g j i) : ∑ i, ∑ j, g i j = ∑ i, g i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => g i i)]
    simp_rw [Fin.sum_univ_succ (fun j => g _ j)]
    rw [Finset.sum_add_distrib, ih (fun i j => g i.succ j.succ) (fun i j => h _ _)]
    have same : (∑ i : Fin n, g i.succ 0) = ∑ i : Fin n, g 0 i.succ :=
      Finset.sum_congr rfl fun i _ => h _ _
    rw [same]
    have cancel := ZModModule.add_self (∑ i : Fin n, g 0 i.succ)
    calc
      _ = g 0 0 + ((∑ i : Fin n, g 0 i.succ) + ∑ i : Fin n, g 0 i.succ) +
          ∑ i : Fin n, g i.succ i.succ := by ac_rfl
      _ = _ := by rw [cancel, add_zero]

/-- Pair the first mode with one other mode. Both minors are taken in
the original index order. The identity includes singular internal blocks. -/
theorem first_pair_det {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) Bit)
    (symm : ∀ i j, A i j = A j i) (zero : A 0 0 = 0) :
    A.det = ∑ j : Fin (n+1), A 0 j.succ *
      (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)).det := by
  let sub (i j : Fin (n+1)) :=
    A.submatrix (fun k => (i.succAbove k).succ) (fun k => (j.succAbove k).succ)
  have flip (i j) : (sub i j).det = (sub j i).det := by
    rw [← Matrix.det_transpose (sub j i)]
    congr 1
    ext k l
    exact symm _ _
  have negOne : (-1 : Bit) = 1 := by decide
  let g (j i : Fin (n+1)) := A 0 j.succ * A 0 i.succ * (sub i j).det
  have inner (j : Fin (n+1)) :
      (A.submatrix Fin.succ j.succ.succAbove).det =
        ∑ i : Fin (n+1), A 0 i.succ * (sub i j).det := by
    rw [Matrix.det_succ_column_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp only [negOne, one_pow, one_mul, Matrix.submatrix_apply, Fin.succ_succAbove_zero]
    rw [symm i.succ 0]
    congr 2
    ext k l
    simp [sub, Matrix.submatrix_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [zero, mul_zero, zero_mul, zero_add, negOne, one_pow, one_mul, inner, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, g j i := by simp only [g, mul_assoc]
    _ = ∑ j, g j j := sum_symmetric _ g (fun i j => by
      unfold g
      rw [flip i j]
      ring)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      have idem : ∀ x : Bit, x*x = x := by decide
      rw [idem]

def gram {d n : ℕ} (a : Fin n → Row d) : Matrix (Fin n) (Fin n) Bit :=
  fun i j => if i=j then 0 else ∑ k, a i k * a j k

theorem gram_symm {d n : ℕ} (a : Fin n → Row d) (i j) : gram a i j = gram a j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [gram, h, Ne.symm h, mul_comm]

private theorem deletions_ofFn {α : Type*} (n : ℕ) (f : Fin (n+1) → α) :
    deletions (List.ofFn f) =
      List.ofFn (fun i => (f i, List.ofFn (fun j => f (i.succAbove j)))) := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, deletions]
  | succ n ih =>
    rw [List.ofFn_succ (f := f), deletions, ih, List.map_ofFn,
      List.ofFn_succ (f := fun i => (f i, List.ofFn (fun j => f (i.succAbove j))))]
    congr 1
    simp

/-- The constant sign coefficient of any collection of binary linear forms
is the determinant of its Gram matrix with diagonal replaced by zero. -/
theorem moment_eq_det {d : ℕ} (n : ℕ) (a : Fin n → Row d) :
    coeff (List.ofFn a) 0 = (gram a).det := by
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff]
  | one => simp [List.ofFn_succ, moment_pair_recursion, deletions, gram]
  | more n ih _ =>
    rw [List.ofFn_succ (f := a), moment_pair_recursion, deletions_ofFn, List.map_ofFn, Fin.sum_ofFn,
      first_pair_det _ (gram_symm a) (by simp [gram])]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply, ih]
    rw [show gram a 0 j.succ = ∑ k, a 0 k * a j.succ k by
      simp [gram, Ne.symm (Fin.succ_ne_zero j)]]
    congr 2
    ext i l
    by_cases h : i = l
    · subst l; simp [gram]
    · simp [gram, Matrix.submatrix_apply, h]

/-- Eliminate the internal alternating block on any chosen collection of
Newton modes. Only the actual block identity and its invertibility enter. -/
theorem moment_schur {d v b n : ℕ} (a : Fin n → Row d) (e : Fin v ⊕ Fin b ≃ Fin n)
    (H : Matrix (Fin v) (Fin v) Bit) (C : Matrix (Fin v) (Fin b) Bit)
    (D : Matrix (Fin b) (Fin b) Bit) (nonzero : H.det ≠ 0)
    (blocks : (gram a).submatrix e e =
      Matrix.fromBlocks H C C.transpose D) :
    coeff (List.ofFn a) 0 = (D + C.transpose * H⁻¹ * C).det := by
  let : Invertible H.det := invertibleOfNonzero nonzero
  let : Invertible H := Matrix.invertibleOfDetInvertible H
  have binary : ∀ x : Bit, x ≠ 0 → x=1 := by decide
  rw [moment_eq_det, ← Matrix.det_submatrix_equiv_self e (gram a), blocks,
    Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, binary _ nonzero, one_mul]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg]
  rw [ZModModule.neg_eq_self]

end ElevenTwenty.BinaryGaussian
#print axioms ElevenTwenty.BinaryGaussian.first_pair_det
#print axioms ElevenTwenty.BinaryGaussian.moment_eq_det
#print axioms ElevenTwenty.BinaryGaussian.moment_schur
