import Mathlib.LinearAlgebra.Matrix.Rank

namespace ElevenTwenty.CrossPairing

/-- Cut rank in the original mode indices. For the connected incidence
configuration the full column span has codimension one in vertex space. -/
theorem cut_connectivity_le_cross_rank_add_one {F : Type*} [Field F]
    {n m a b : ℕ} (S : Matrix (Fin n) (Fin m) F)
    (H : Matrix (Fin n) (Fin n) F) (hH : H.det ≠ 0)
    (hS : S.rank + 1 = n) (left : Fin a → Fin m) (right : Fin b → Fin m) :
    (S.submatrix id left).rank + (S.submatrix id right).rank - S.rank ≤
      ((S.transpose * H * S).submatrix left right).rank + 1 := by
  let U := S.submatrix id left
  let V := S.submatrix id right
  have h := Matrix.rank_mul_ge (U.transpose * H) V
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero H U.transpose hH, Matrix.rank_transpose,
    Fintype.card_fin] at h
  have hm : (S.transpose * H * S).submatrix left right = U.transpose * H * V := by
    ext i j
    simp [U, V, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [hm]
  change U.rank + V.rank - S.rank ≤ (U.transpose * H * V).rank + 1
  omega

end ElevenTwenty.CrossPairing
#print axioms ElevenTwenty.CrossPairing.cut_connectivity_le_cross_rank_add_one
