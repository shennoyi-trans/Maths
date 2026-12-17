import certificates.BinaryGaussian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ElevenTwenty.GaussianEffective
open SignWick BinaryGaussian Matrix Finset

private theorem quadratic (n : ℕ) (A : Matrix (Fin n) (Fin n) Bit) (x : Fin n → Bit)
    (symm : ∀ i j,A i j=A j i) (zero : ∀ i,A i i=0) :
    (∑ i,∑ j,x i*A i j*x j)=0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq (i : Fin n) : x i.succ*A i.succ 0*x 0=x 0*A 0 i.succ*x i.succ := by
      rw [symm i.succ 0]; ring
    have rest := ih (A.submatrix Fin.succ Fin.succ) (fun i => x i.succ)
      (fun i j => symm _ _) (fun i => zero _)
    change (∑ i : Fin n, ∑ j : Fin n, x i.succ*A i.succ j.succ*x j.succ)=0 at rest
    simp only [Fin.sum_univ_succ,zero,mul_zero,zero_mul,zero_add,sum_add_distrib,eq,
      rest,add_zero,ZModModule.add_self]

private theorem congr_diag {n b : ℕ} (A : Matrix (Fin n) (Fin n) Bit)
    (S : Matrix (Fin n) (Fin b) Bit) (symm : ∀ i j,A i j=A j i) (zero : ∀ i,A i i=0)
    (j : Fin b) : (S.transpose*A*S) j j=0 := by
  simp only [mul_apply,transpose_apply,sum_mul]
  rw [sum_comm]
  exact quadratic n A (fun i => S i j) symm zero

/-- The inverse Gram contraction remains alternating in the actual mode
    coordinates, so every same-side entry can be removed by pair updates. -/
theorem alternating {d n b : ℕ} (a : Fin n → Row d) (S : Matrix (Fin n) (Fin b) Bit) :
    let G := S.transpose*(gram a)⁻¹*S
    (∀ i j,G i j=G j i) ∧ (∀ i,G i i=0) := by
  intro G
  let H := gram a
  have sym : H.transpose=H := by ext i j; exact gram_symm a _ _
  have inv : H⁻¹.transpose=H⁻¹ := by rw [transpose_nonsing_inv,sym]
  have total : G.transpose=G := by
    change (S.transpose*H⁻¹*S).transpose=_
    rw [transpose_mul,transpose_mul,inv,transpose_transpose,←Matrix.mul_assoc]
  refine ⟨fun i j => congrFun (congrFun total j) i,?_⟩
  by_cases unit : IsUnit H.det
  · let Y := H⁻¹*S
    have eq : Y.transpose*H*Y=G := by
      dsimp only [Y]; rw [transpose_mul,inv,Matrix.mul_assoc S.transpose H⁻¹ H,
        nonsing_inv_mul H unit,Matrix.mul_one,←Matrix.mul_assoc]
    rw [←eq]
    exact congr_diag H Y (gram_symm a) (fun i => by simp [H,gram])
  · intro i; change (S.transpose*H⁻¹*S) i i=0
    simp [nonsing_inv_apply_not_isUnit H unit]

end ElevenTwenty.GaussianEffective
#print axioms ElevenTwenty.GaussianEffective.alternating
