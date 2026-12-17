import certificates.OuterDeviation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace ElevenTwenty.FiniteSliceTail
open OuterDeviation
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]

theorem slot (f : A → ℝ) (bound : ∀ a, |f a|≤1) (center : ∑ a, f a=0) (θ : ℝ) :
    (∑ a, Real.exp (θ*f a)) ≤ Fintype.card A * Real.exp (θ^2/2) := by
  calc
    _ ≤ ∑ a, (Real.cosh θ + f a * Real.sinh θ) := Finset.sum_le_sum
      (fun a _ => by simpa only [mul_comm θ] using Real.exp_mul_le_cosh_add_mul_sinh (bound a) θ)
    _ = Fintype.card A * Real.cosh θ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,center]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq θ) (by positivity)

theorem product_mgf (f : I → A → ℝ) (bound : ∀ i a, |f i a|≤1) (center : ∀ i, ∑ a, f i a=0) (θ : ℝ) :
    (∑ w : I → A, Real.exp (θ * ∑ i, f i (w i))) ≤
      Fintype.card (I → A) * Real.exp (Fintype.card I*(θ^2/2)) := by
  classical
  calc
    _ = ∏ i, ∑ a, Real.exp (θ*f i a) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ ∏ _ : I, (Fintype.card A * Real.exp (θ^2/2)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => slot (f i) (bound i) (center i) θ)
    _ = _ := by simp [mul_pow,Real.exp_nat_mul]

theorem hoeffding [Nonempty I] [Nonempty A]
    (f : I → A → ℝ) (bound : ∀ i a, |f i a|≤1) (center : ∀ i, ∑ a, f i a=0)
    {t : ℝ} (ht : 0≤t) :
    chance (fun w : I → A => t ≤ ∑ i, f i (w i)) ≤ Real.exp (-(t^2/(2*Fintype.card I))) := by
  let N : ℝ := Fintype.card I
  have hn : 0<N := by change (0:ℝ)<Fintype.card I; exact_mod_cast (Fintype.card_pos (α:=I))
  let θ := t/N
  have hp : 0≤θ := div_nonneg ht hn.le
  have markov (w : I → A) : mark (t≤∑ i, f i (w i)) * Real.exp (θ*t) ≤ Real.exp (θ*∑ i, f i (w i)) := by
    by_cases h : t≤∑ i, f i (w i)
    · simpa [mark,h] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hp)
    · simp [mark,h,Real.exp_nonneg]
  have sum := (Finset.sum_le_sum (s:=Finset.univ) (fun w _ => markov w)).trans
    (product_mgf f bound center θ)
  rw [← Finset.sum_mul] at sum
  have id : N*(θ^2/2) = -(t^2/(2*N))+θ*t := by dsimp [θ]; field_simp; ring
  change _ ≤ (Fintype.card (I → A):ℝ) * Real.exp (N*(θ^2/2)) at sum
  rw [id,Real.exp_add,← mul_assoc] at sum
  have le := le_of_mul_le_mul_right sum (Real.exp_pos _)
  rw [chance_eq]
  rw [Nat.card_eq_fintype_card,div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  simpa [N,mul_comm] using le

end ElevenTwenty.FiniteSliceTail
#print axioms ElevenTwenty.FiniteSliceTail.slot
#print axioms ElevenTwenty.FiniteSliceTail.product_mgf
#print axioms ElevenTwenty.FiniteSliceTail.hoeffding
