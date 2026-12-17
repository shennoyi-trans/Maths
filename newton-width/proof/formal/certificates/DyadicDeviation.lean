import Mathlib.Analysis.SpecialFunctions.Exp
import certificates.RoleLaw

namespace ElevenTwenty.DyadicDeviation

/-- Allocate the deviation of one role across all its nonempty binary slices. -/
noncomputable def weight (r : ℕ) : ℝ := (7/24)*(17/24)^r

theorem sum_weights (k : ℕ) :
    (∑ r ∈ Finset.range k, weight r) = 1-(17/24:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ]; unfold weight; ring

theorem some_slice {k : ℕ} (hk : 0<k) (x : Fin 3 → ℕ → ℝ) {t : ℝ} (ht : 0≤t)
    (big : t ≤ ∑ i, ∑ r ∈ Finset.range k, x i r) :
    ∃ i, ∃ r<k, (t/3)*weight r ≤ x i r := by
  classical
  by_contra! small
  have hrole (i : Fin 3) : (∑ r ∈ Finset.range k, x i r) < t/3 := by
    calc
      _ < ∑ r ∈ Finset.range k, (t/3)*weight r := Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_range_iff.mpr hk.ne') (fun r hr => small i r (Finset.mem_range.mp hr))
      _ = (t/3)*(1-(17/24:ℝ)^k) := by rw [← Finset.mul_sum,sum_weights]
      _ ≤ t/3 := by nlinarith [mul_nonneg ht (pow_nonneg (by norm_num : (0:ℝ)≤17/24) k)]
  rw [Fin.sum_univ_three] at big
  linarith [hrole 0,hrole 1,hrole 2]

/-- A range-two Hoeffding tail for a slice of m/(3*2^(r+1)) slots
    pays at least the same exponent at every depth. -/
theorem exponent (r : ℕ) {m t : ℝ} (hm : 0<m) :
    49*t^2/(1728*m) ≤ ((t/3)*weight r)^2/(2*(m/(3*2^(r+1)))) := by
  have scale : (1:ℝ) ≤ (2*(17/24:ℝ)^2)^r := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (49*t^2/(1728*m))*(2*(17/24:ℝ)^2)^r := le_mul_of_one_le_right (by positivity) scale
    _ = _ := by
      rw [mul_pow,← pow_mul,Nat.mul_comm 2 r,pow_mul,pow_succ (2:ℝ)]
      unfold weight
      field_simp
      ring

theorem table_budget :
    (1:ℚ)/2^35 + 1/2^45 ≤ (4/3)*(49/(1728*32768^2)) := by norm_num

end ElevenTwenty.DyadicDeviation
#print axioms ElevenTwenty.DyadicDeviation.sum_weights
#print axioms ElevenTwenty.DyadicDeviation.some_slice
#print axioms ElevenTwenty.DyadicDeviation.exponent
#print axioms ElevenTwenty.DyadicDeviation.table_budget
