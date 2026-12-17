import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

namespace ElevenTwenty.GaussianCompound
open Module exteriorPower

variable {F : Type*} [Field F] {r : ℕ}

/-- The exact matrix of all k-by-k minors in increasing index order. -/
noncomputable def compound (C : Matrix (Fin r) (Fin r) F) (k : ℕ) :
    Matrix (Set.powersetCard (Fin r) k) (Set.powersetCard (Fin r) k) F :=
  fun s t => (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
    (Set.powersetCard.ofFinEmbEquiv.symm t)).det

theorem compound_det_ne_zero (C : Matrix (Fin r) (Fin r) F) (h : C.det ≠ 0) (k : ℕ) :
    (compound C k).det ≠ 0 := by
  classical
  let b := Pi.basisFun F (Fin r)
  let E := (b.exteriorPower k).equivFun
  have hv : LinearIndependent F C.row := Matrix.linearIndependent_row_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr h))
  have exterior := exteriorPower.ιMulti_family_linearIndependent_field (n:=k) hv
  have coords := exterior.map' E.toLinearMap E.ker
  have eq : (compound C k).row = E ∘ (exteriorPower.ιMulti_family F k C.row) := by
    funext s t
    change _ = (b.exteriorPower k).equivFun (exteriorPower.ιMulti_family F k C.row s) t
    rw [Basis.equivFun_apply]
    change _ = ((b.exteriorPower k).coord t) _
    rw [exteriorPower.basis_coord, exteriorPower.ιMulti_family,
      exteriorPower.ιMultiDual_apply_ιMulti]
    congr 1
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp (eq ▸ coords)))

end ElevenTwenty.GaussianCompound
#print axioms ElevenTwenty.GaussianCompound.compound_det_ne_zero
