import ElevenTwenty

namespace ElevenTwenty.VertexStability

/-- Absolute Walsh biases of a parity triple, with the largest first.
The only correlation inequality needed is at that largest bias. -/
theorem max_bias_dichotomy (x y z err : ℝ)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyx : y ≤ x) (hzx : z ≤ x)
    (h1 : x ≤ 1) (h : x ≤ y*z + err) :
    x ≤ 2*err ∨ (1-2*err ≤ x ∧ 1-2*err ≤ y ∧ 1-2*err ≤ z) := by
  have hx : 0 ≤ x := hy.trans hyx
  by_cases small : x ≤ 1/2
  · left
    have p := mul_le_mul hyx hzx hz hx
    nlinarith [mul_nonneg hx (sub_nonneg.mpr small)]
  · right
    have half : 0 ≤ x - 1/2 := by linarith
    have py := mul_le_mul_of_nonneg_left hzx hy
    have pz := mul_le_mul_of_nonneg_right hyx hz
    have ly : 1-2*err ≤ y := by
      nlinarith [mul_nonneg half (sub_nonneg.mpr (hyx.trans h1))]
    have lz : 1-2*err ≤ z := by
      nlinarith [mul_nonneg half (sub_nonneg.mpr (hzx.trans h1))]
    exact ⟨ly.trans hyx, ly, lz⟩

/-- A categorical variance estimate turns three role predictors into a
single dominant label, irrespective of the size of the label alphabet. -/
theorem dominant_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (q b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ q) (ht : ∑ i, p i = 1)
    (hv : 1 - ∑ i, (p i)^2 ≤ 6*b) : 1-6*b ≤ q := by
  have h : ∑ i, (p i)^2 ≤ ∑ i, p i * q := by
    apply Finset.sum_le_sum
    intro i _
    simpa [pow_two] using mul_le_mul_of_nonneg_left (hq i) (hp i)
  rw [← Finset.sum_mul, ht, one_mul] at h
  linarith

theorem stability_budgets :
    (7*9/16384 : ℚ) + 17/2048 < 1/64 ∧
    (1-7*9/16384 : ℚ)*(6-1/4) > 11/2 ∧
    (2 : ℚ)*(3/262144+9/4194304) < 1/32768 := by norm_num

/-- Signed character expectations multiply coherently on the large band.
Apply with f and g adjusted by their majority signs. -/
theorem product_bias_lower {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) (err : ℝ)
    (bf : 1-2*err ≤ ∑ i, w i*f i) (bg : 1-2*err ≤ ∑ i, w i*g i) :
    1-4*err ≤ ∑ i, w i*(f i*g i) := by
  have hp : ∑ i, (w i*f i+w i*g i-w i) ≤ ∑ i, w i*(f i*g i) := by
    apply Finset.sum_le_sum
    intro i _
    have d := mul_nonneg (hw i)
      (mul_nonneg (sub_nonneg.mpr (hf i)) (sub_nonneg.mpr (hg i)))
    linarith only [d]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ht] at hp
  linarith

theorem tilted_orbit_budgets :
    ((5-1/16 : ℚ)-4/3)*3/2 = 173/32 ∧
    (1/(2:ℚ)^38)-(2/3)/(2:ℚ)^40-1/(2:ℚ)^41-1/(2:ℚ)^43 > 1/(2:ℚ)^39 := by
  norm_num

end ElevenTwenty.VertexStability

#print axioms ElevenTwenty.VertexStability.max_bias_dichotomy
#print axioms ElevenTwenty.VertexStability.dominant_mass
#print axioms ElevenTwenty.VertexStability.stability_budgets
#print axioms ElevenTwenty.VertexStability.product_bias_lower
#print axioms ElevenTwenty.VertexStability.tilted_orbit_budgets
