import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ElevenTwenty.SelectedCrossing
open Matrix

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

private theorem rows (A : Matrix I J F) (r : ℕ) (hr : A.rank=r) :
    ∃ pick : Fin r ↪ I,(A.submatrix pick id).rank=r := by
  classical
  obtain ⟨D,a,inj,span,ind⟩ := exists_linearIndependent' F A.row
  let _ : Fintype D := Fintype.ofInjective a inj
  have hcard : Fintype.card D=r := by
    rw [←hr,A.rank_eq_finrank_span_row,←span]
    exact linearIndependent_iff_card_eq_finrank_span.mp ind
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let pick : Fin r ↪ I := e.toEmbedding.trans ⟨a,inj⟩
  have li : LinearIndependent F (A.submatrix pick id).row := ind.comp e e.injective
  exact ⟨pick,li.rank_matrix.trans (Fintype.card_fin r)⟩

/-- A nonsingular minor uses distinct original row and column labels, also
    for a rectangular crossing and in the rank-zero case. -/
theorem minor (A : Matrix I J F) :
    ∃ l : Fin A.rank ↪ I,∃ r : Fin A.rank ↪ J,(A.submatrix l r).det≠0 := by
  classical
  obtain ⟨l,leftRank⟩ := rows A _ rfl
  let L := A.submatrix l id
  obtain ⟨r,rightRank⟩ := rows L.transpose A.rank (L.rank_transpose.trans leftRank)
  refine ⟨l,r,?_⟩
  let C := A.submatrix l r
  have eq : (L.transpose.submatrix r id)=C.transpose := rfl
  rw [eq,C.rank_transpose] at rightRank
  have surj : C.mulVec.Surjective := mulVec_surjective_iff_rank_eq_card.mpr
    (rightRank.trans (Fintype.card_fin _).symm)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp (mulVec_surjective_iff_isUnit.mp surj))

end ElevenTwenty.SelectedCrossing
#print axioms ElevenTwenty.SelectedCrossing.minor
