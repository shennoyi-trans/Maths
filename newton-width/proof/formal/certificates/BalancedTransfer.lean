import ElevenTwenty.FrameBounds
import Mathlib.Tactic.NormNum

namespace ElevenTwenty.BalancedTransfer

theorem four_product_lower (k : ℕ) (hk : 4 ≤ k) :
    315*(2^k)^4 ≤ 1024*∏ i : Fin 4, (2^k-2^i.val) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := ElevenTwenty.frame_product_bound 2 4 s 4 (by decide)
  have hp : (∏ i : Fin 4, ((2:ℕ)^4-2^i.val)) = 20160 := by decide +kernel
  rw [hp] at h
  calc
    _ = 1024*(20160*(2^s)^4) := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem compatible_four_lower {F V U : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] [AddCommGroup U] [Module F U]
    (q : Fintype.card F = 2) (T : V →ₗ[F] U) (hr : 4 ≤ Module.finrank F (LinearMap.ker T)) :
    315 * Nat.card {w : Fin 4 → V // LinearIndependent F w} ≤
      1024 * Nat.card (ElevenTwenty.CompatibleFrame T 4) * (2^Module.finrank F T.range)^4 := by
  have h := T.finrank_range_add_finrank_ker
  have hk : 4 ≤ Module.finrank F V := by omega
  rw [ElevenTwenty.card_compatibleFrame T 4 hr, card_linearIndependent hk, q]
  have upper : (∏ i : Fin 4, (2^Module.finrank F V - 2^i.val)) ≤ (2^Module.finrank F V)^4 := by
    calc
      _ ≤ ∏ _ : Fin 4, 2^Module.finrank F V := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
      _ = _ := by simp
  calc
    _ ≤ 315*(2^Module.finrank F V)^4 := Nat.mul_le_mul_left _ upper
    _ = 315*(2^Module.finrank F (LinearMap.ker T))^4 * (2^Module.finrank F T.range)^4 := by
      rw [← h, pow_add, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (four_product_lower _ hr)

end ElevenTwenty.BalancedTransfer
#print axioms ElevenTwenty.BalancedTransfer.four_product_lower
#print axioms ElevenTwenty.BalancedTransfer.compatible_four_lower
