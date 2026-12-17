module
public import ElevenTwenty.ReplicaCount
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace ElevenTwenty

variable {F X Y Z : Type*} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z]

/-- Every nonempty affine fiber injects into the homogeneous kernel by
translation. An empty fiber contributes zero. -/
theorem affine_fiber_card_le [Finite X] (L : X →ₗ[F] Z) (b : Z) :
    Nat.card {x : X // L x = b} ≤ Nat.card (LinearMap.ker L) := by
  classical
  by_cases hb : ∃ x, L x = b
  · obtain ⟨x₀, hx₀⟩ := hb
    let f : {x : X // L x = b} → LinearMap.ker L :=
      fun x => ⟨x.val - x₀, by simp [LinearMap.mem_ker, map_sub, x.property, hx₀]⟩
    apply Nat.card_le_card_of_injective f
    intro x y h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    have ht := congrArg (fun z : X => z + x₀) hh
    simpa [f] using ht
  · have : IsEmpty {x : X // L x = b} := ⟨fun x => hb ⟨x.val, x.property⟩⟩
    simp

theorem affine_collision_fiber_iff (L : X →ₗ[F] Y →ₗ[F] Z)
    (A : Y →ₗ[F] Z) (x : X) (y : Y) :
    (L x + A) y = 0 ↔ L.flip y x = -A y := by
  change L x y + A y = 0 ↔ L x y = -A y
  exact add_eq_zero_iff_eq_neg

/-- Integer collision-count domination, uniform over every affine remainder.
No observation entries are fixed or discarded. -/
theorem affine_collision_sum_le [Fintype X] [Fintype Y]
    (L : X →ₗ[F] Y →ₗ[F] Z) (A : Y →ₗ[F] Z) :
    (∑ x : X, Nat.card (LinearMap.ker (L x + A))) ≤
      ∑ x : X, Nat.card (LinearMap.ker (L x)) := by
  classical
  let ea : (Σ x : X, LinearMap.ker (L x + A)) ≃
      (Σ y : Y, {x : X // L.flip y x = -A y}) := {
    toFun := fun p => ⟨p.2.val, p.1, (affine_collision_fiber_iff L A p.1 p.2.val).mp p.2.property⟩
    invFun := fun p => ⟨p.2.val, p.1, (affine_collision_fiber_iff L A p.2.val p.1).mpr p.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let ez : (Σ x : X, LinearMap.ker (L x)) ≃
      (Σ y : Y, LinearMap.ker (L.flip y)) := {
    toFun := fun p => ⟨p.2.val, p.1, p.2.property⟩
    invFun := fun p => ⟨p.2.val, p.1, p.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have ha := Nat.card_congr ea
  have hz := Nat.card_congr ez
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma] at ha hz ⊢
  rw [ha, hz]
  apply Finset.sum_le_sum
  intro y _
  simpa only [Nat.card_eq_fintype_card] using affine_fiber_card_le (L.flip y) (-A y)

end ElevenTwenty
