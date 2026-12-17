import certificates.GaussianCompound
import certificates.BinaryGaussian

namespace ElevenTwenty.GaussianMinor
open ElevenTwenty.SignWick ElevenTwenty.BinaryGaussian ElevenTwenty.GaussianCompound

private theorem binary_mul_self : ∀ a : Bit, a*a=a := by decide

/-- Principal binary Gaussian coefficient for equal-size selections
across a purely bipartite block. Valid also at degree zero. -/
theorem bipartite_det {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I Bit) :
    (Matrix.fromBlocks 0 C C.transpose 0).det = C.det := by
  let A := Matrix.fromBlocks (0:Matrix I I Bit) C C.transpose (0:Matrix I I Bit)
  have h : (A*A).det = C.det*C.det*(C.det*C.det) := by
    simp [A,Matrix.fromBlocks_multiply,Matrix.det_fromBlocks_zero₂₁,Matrix.det_mul]
  rw [Matrix.det_mul, binary_mul_self, binary_mul_self, binary_mul_self] at h
  exact h

theorem equal_degree_minor {r : ℕ} (C : Matrix (Fin r) (Fin r) Bit) (hC : C.det≠0)
    (k : ℕ) :
    (Matrix.of (fun s t : Set.powersetCard (Fin r) k =>
      let X := C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm t)
      (Matrix.fromBlocks 0 X X.transpose 0).det)).det ≠ 0 := by
  simpa only [bipartite_det] using! compound_det_ne_zero C hC k

def toggle {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) Bit) (j : Fin (n+1))
    (t : Bit) : Matrix (Fin (n+2)) (Fin (n+2)) Bit :=
  fun x y => (if (x=0 ∧ y=j.succ) ∨ (y=0 ∧ x=j.succ) then t else 0) + A x y

/-- Erasing a local edge is one unipotent operation on the coefficient
indices on its side. Each changed principal determinant gains the
determinant with both endpoints deleted. -/
theorem toggle_pair {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) Bit)
    (symm : ∀ i j, A i j = A j i) (zero : A 0 0=0) (j : Fin (n+1)) (t : Bit) :
    (toggle A j t).det = A.det + t*
      (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)).det := by
  have symm' (i l) : toggle A j t i l = toggle A j t l i := by
    simp only [toggle, or_comm (a := i=0 ∧ l=j.succ), symm i l]
  have z : toggle A j t 0 0=0 := by simp [toggle,zero,(Fin.succ_ne_zero j).symm]
  have minor (i : Fin (n+1)) :
      (toggle A j t).submatrix (fun k => (i.succAbove k).succ) (fun k => (i.succAbove k).succ) =
      A.submatrix (fun k => (i.succAbove k).succ) (fun k => (i.succAbove k).succ) := by
    ext k l
    simp [toggle,Matrix.submatrix_apply]
  rw [first_pair_det _ symm' z,first_pair_det A symm zero]
  simp only [minor, toggle, Fin.succ_ne_zero, false_and, or_false, true_and, Fin.succ_inj,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [add_comm]
  simp

end ElevenTwenty.GaussianMinor
#print axioms ElevenTwenty.GaussianMinor.equal_degree_minor
#print axioms ElevenTwenty.GaussianMinor.toggle_pair
