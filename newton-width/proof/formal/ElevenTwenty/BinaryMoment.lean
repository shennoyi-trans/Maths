module
public import ElevenTwenty.ShiftCertificate

@[expose] public section
namespace ElevenTwenty

/-- Disjoint-side pairs are bounded by the square of the single-side
weight enumerator for any finite collection of words and positive weights. -/
theorem restricted_pair_sum_le_square {ι : Type*} [Fintype ι]
    (allowed : ι → ι → Prop) [DecidableRel allowed] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, if allowed i j then w i * w j else 0) ≤ (∑ i, w i)^2 := by
  calc
    _ ≤ ∑ i, ∑ j, w i * w j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> simp_all [mul_nonneg]
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Outward rounded monotone iteration encloses every fixed point, including
points with no symmetry. The bounding sequences can use a smaller invariant
parameter space by mapping its points to the original ordered space. -/
theorem monotone_bracket_sound {X : Type*} [Preorder X] (f : X → X)
    (hf : Monotone f) (x : X) (hx : f x = x) (lo hi : ℕ → X)
    (hlo : lo 0 ≤ x) (hhi : x ≤ hi 0) (n : ℕ)
    (down : ∀ i < n, lo (i+1) ≤ f (lo i))
    (up : ∀ i < n, f (hi i) ≤ hi (i+1)) : lo n ≤ x ∧ x ≤ hi n := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih =>
    obtain ⟨left, right⟩ := ih (fun i h => down i (Nat.lt_succ_of_lt h))
      (fun i h => up i (Nat.lt_succ_of_lt h))
    constructor
    · exact (down n (Nat.lt_succ_self n)).trans (hx ▸ hf left)
    · exact (hx ▸ hf right).trans (up n (Nat.lt_succ_self n))

theorem binary_scalar_tail_budgets :
    (205/16000 : ℚ)+1/32768 < 13/1000 ∧
    1/(12:ℚ)-1359/20000-3/400-1/128 > 1/16384 ∧
    (3/200:ℚ)-13/1000 = 1/500 := by norm_num

end ElevenTwenty
