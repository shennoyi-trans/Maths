module

public import ElevenTwenty.CutRank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

namespace ElevenTwenty

variable {F V U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

/-- Independent ordered replicas satisfying a joint linear constraint. -/
def CompatibleFrame (T : V →ₗ[F] U) (r : ℕ) :=
  {w : Fin r → V // LinearIndependent F w ∧ ∀ i, T (w i) = 0}

def compatibleFrameEquiv (T : V →ₗ[F] U) (r : ℕ) :
    CompatibleFrame T r ≃
      {w : Fin r → LinearMap.ker T // LinearIndependent F w} where
  toFun w := ⟨fun i => ⟨w.val i, w.property.2 i⟩,
    LinearIndependent.of_comp (LinearMap.ker T).subtype w.property.1⟩
  invFun w := ⟨fun i => (w.val i : V),
    w.property.map' (LinearMap.ker T).subtype (Submodule.ker_subtype _),
    fun i => (w.val i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [Finite V]

/-- Exact full-rank replica count: no packetwise independence is used. -/
theorem card_compatibleFrame (T : V →ₗ[F] U) (r : ℕ)
    (hr : r ≤ Module.finrank F (LinearMap.ker T)) :
    Nat.card (CompatibleFrame T r) =
      ∏ i : Fin r,
        (Fintype.card F ^ Module.finrank F (LinearMap.ker T) -
          Fintype.card F ^ i.val) := by
  rw [Nat.card_congr (compatibleFrameEquiv T r)]
  exact card_linearIndependent hr

/-- The syndrome is restricted to the actual global code before counting. -/
theorem card_partial_compatibleFrame (S : V →ₗ[F] U) (p : V →ₗ[F] V)
    (r : ℕ)
    (hr : r ≤ Module.finrank F (LinearMap.ker (codeProjectionSyndrome S p))) :
    Nat.card (CompatibleFrame (codeProjectionSyndrome S p) r) =
      ∏ i : Fin r,
        (Fintype.card F ^
            (Module.finrank F (LinearMap.ker S) -
              Module.finrank F (LinearMap.range (codeProjectionSyndrome S p))) -
          Fintype.card F ^ i.val) := by
  rw [card_compatibleFrame _ r hr]
  have h := finrank_split_kernel S p
  have heq : Module.finrank F (LinearMap.ker (codeProjectionSyndrome S p)) =
      Module.finrank F (LinearMap.ker S) -
        Module.finrank F (LinearMap.range (codeProjectionSyndrome S p)) := by
    rw [← h, Nat.add_sub_cancel_left]
  rw [heq]

end ElevenTwenty

#print axioms ElevenTwenty.compatibleFrameEquiv
#print axioms ElevenTwenty.card_compatibleFrame
#print axioms ElevenTwenty.card_partial_compatibleFrame
