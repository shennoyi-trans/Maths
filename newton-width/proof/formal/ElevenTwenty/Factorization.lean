module

public import ElevenTwenty.CutRank
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace ElevenTwenty

variable {F V U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

/-- A cut representation with exactly `d` intermediate scalar coordinates. -/
def FactorsThrough (f : V →ₗ[F] U) (d : ℕ) : Prop :=
  ∃ g : V →ₗ[F] (Fin d → F), ∃ h : (Fin d → F) →ₗ[F] U, h.comp g = f

theorem rank_le_factor_dimension (f : V →ₗ[F] U) {d : ℕ}
    (hf : FactorsThrough f d) : Module.finrank F (LinearMap.range f) ≤ d := by
  rcases hf with ⟨g, h, rfl⟩
  calc
    Module.finrank F (LinearMap.range (h.comp g)) ≤
        Module.finrank F (LinearMap.range h) := by
      apply Submodule.finrank_mono
      rintro y ⟨x, rfl⟩
      exact ⟨g x, rfl⟩
    _ ≤ Module.finrank F (Fin d → F) := h.finrank_range_le
    _ = d := by simp

variable [FiniteDimensional F V]

theorem factorsThrough_rank (f : V →ₗ[F] U) :
    FactorsThrough f (Module.finrank F (LinearMap.range f)) := by
  classical
  let e := (Module.finBasis F (LinearMap.range f)).equivFun
  refine ⟨e.toLinearMap.comp f.rangeRestrict,
    (LinearMap.range f).subtype.comp e.symm.toLinearMap, ?_⟩
  ext x
  change ((e.symm (e (f.rangeRestrict x)) : LinearMap.range f) : U) = f x
  simp

noncomputable def minimumFactorDimension (f : V →ₗ[F] U) : ℕ := by
  classical
  exact Nat.find (⟨_, factorsThrough_rank f⟩ : ∃ d, FactorsThrough f d)

/-- The minimum is attained, including the zero map. -/
theorem minimumFactorDimension_attained (f : V →ₗ[F] U) :
    FactorsThrough f (minimumFactorDimension f) := by
  classical
  exact Nat.find_spec (⟨_, factorsThrough_rank f⟩ : ∃ d, FactorsThrough f d)

theorem minimumFactorDimension_eq_rank (f : V →ₗ[F] U) :
    minimumFactorDimension f = Module.finrank F (LinearMap.range f) := by
  classical
  apply le_antisymm
  · exact Nat.find_min' _ (factorsThrough_rank f)
  · exact rank_le_factor_dimension f (minimumFactorDimension_attained f)

end ElevenTwenty

#print axioms ElevenTwenty.rank_le_factor_dimension
#print axioms ElevenTwenty.factorsThrough_rank
#print axioms ElevenTwenty.minimumFactorDimension_attained
#print axioms ElevenTwenty.minimumFactorDimension_eq_rank
