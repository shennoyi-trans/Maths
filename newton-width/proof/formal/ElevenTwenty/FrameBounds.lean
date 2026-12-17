module

public import ElevenTwenty.ReplicaCount
public import Mathlib.Tactic.Abel

@[expose] public section
namespace ElevenTwenty

/-- The deterministic left-vertex equation forces a common additive part. -/
theorem vertex_common_additive {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (f g h : V → G) (ok : ∀ x y, f x + g y = h (x+y)) :
    ∃ L : V →+ G, (∀ x, f x = L x + f 0) ∧
      (∀ x, g x = L x + g 0) ∧ (∀ x, h x = L x + h 0) := by
  have hl (x : V) : f x + g 0 = h x := by simpa using ok x 0
  have hr (x : V) : f 0 + g x = h x := by simpa using ok 0 x
  let L : V →+ G := {
    toFun := fun x => h x - h 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      rw [← ok x y, ← hl x, ← hr y, ← hl 0]
      abel }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x
    change f x = h x - h 0 + f 0
    rw [← hl x, ← hl 0]
    abel
  · intro x
    change g x = h x - h 0 + g 0
    rw [← hr x, ← hl 0]
    abel
  · exact fun x => (sub_add_cancel (h x) (h 0)).symm

variable {F V U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [Fintype F] [Finite V]

/-- Every rank-r subspace has the same number of ambient ordered spanning frames. -/
theorem card_span_frame (W : Submodule F V) (r : ℕ)
    (hd : Module.finrank F W = r) :
    Nat.card {w : Fin r → V // LinearIndependent F w ∧
      Submodule.span F (Set.range w) = W} =
      ∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ i.val) := by
  let frameEquiv : {w : Fin r → V // LinearIndependent F w ∧
      Submodule.span F (Set.range w) = W} ≃
        {w : Fin r → W // LinearIndependent F w} := {
    toFun := fun ⟨w, hw, hs⟩ =>
      ⟨fun i => ⟨w i, hs ▸ Submodule.subset_span (Set.mem_range_self i)⟩,
        LinearIndependent.of_comp W.subtype hw⟩
    invFun := fun ⟨w, hw⟩ => by
      have hind := hw.map' W.subtype (Submodule.ker_subtype _)
      refine ⟨W.subtype ∘ w, hind, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
      · apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        exact (w i).property
      · rw [finrank_span_eq_card hind, Fintype.card_fin, hd]
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr frameEquiv, card_linearIndependent (le_of_eq hd.symm), hd]

/-- Integer form of the conditional independent-frame containment bound. -/
theorem frame_product_bound (q d l r : ℕ) (hq : 0 < q) :
    (∏ i : Fin r, (q^d - q^i.val)) * (q^l)^r ≤
      ∏ i : Fin r, (q^(d+l) - q^i.val) := by
  have hc : (q^l)^r = ∏ _ : Fin r, q^l := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  rw [Nat.sub_mul, pow_add]
  apply Nat.sub_le_sub_left
  exact Nat.le_mul_of_pos_right _ (pow_pos hq _)

theorem card_frame_containment_le (T : V →ₗ[F] U) (r : ℕ)
    (hr : r ≤ Module.finrank F (LinearMap.ker T)) :
    Nat.card (CompatibleFrame T r) * (Fintype.card F ^ Module.finrank F T.range)^r ≤
      Nat.card {w : Fin r → V // LinearIndependent F w} := by
  have h := T.finrank_range_add_finrank_ker
  have hr' : r ≤ Module.finrank F V := by omega
  rw [card_compatibleFrame T r hr, card_linearIndependent hr']
  rw [← h, Nat.add_comm (Module.finrank F T.range)]
  exact frame_product_bound _ _ _ _ Fintype.card_pos

theorem card_frame_containment_all (T : V →ₗ[F] U) (r : ℕ) :
    Nat.card (CompatibleFrame T r) * (Fintype.card F ^ Module.finrank F T.range)^r ≤
      Nat.card {w : Fin r → V // LinearIndependent F w} := by
  by_cases hr : r ≤ Module.finrank F (LinearMap.ker T)
  · exact card_frame_containment_le T r hr
  · let _ : IsEmpty (CompatibleFrame T r) := ⟨fun w => hr (by
        have h := ((compatibleFrameEquiv T r w).property).fintype_card_le_finrank
        simpa using h)⟩
    simp

end ElevenTwenty
