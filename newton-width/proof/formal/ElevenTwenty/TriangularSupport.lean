module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace ElevenTwenty

/-- A triangular observation retains every nonzero diagonal pivot, without
conditioning on any off-diagonal entry. Geometry supplying triangularity
is an explicit hypothesis, rather than inferred from packet legality. -/
theorem triangular_support_le_rank {F ι : Type*} [Field F] [Fintype ι]
    [LinearOrder ι] (A : Matrix ι ι F) (hA : A.IsLowerTriangular) :
    Nat.card {i : ι // A i i ≠ 0} ≤ A.rank := by
  classical
  let S := {i : ι // A i i ≠ 0}
  let M : Matrix S S F := A.submatrix Subtype.val Subtype.val
  have ht : M.IsLowerTriangular := by
    intro i j hij
    exact hA hij
  have hd : M.det ≠ 0 := by
    apply ht.det_ne_zero_iff.mpr
    intro i
    exact i.property
  have hr : M.rank = Fintype.card S := Matrix.rank_of_det_ne_zero hd
  change Nat.card S ≤ A.rank
  rw [Nat.card_eq_fintype_card, ← hr]
  exact Matrix.rank_submatrix_le A Subtype.val Subtype.val

end ElevenTwenty
