module
public import ElevenTwenty.BinaryMoment

@[expose] public section
namespace ElevenTwenty

/-- The terms for distinct allowed symbols in a fiber. Away from the
modal symbol each unnormalized weight is at most one half. -/
theorem two_allowed_weights {G : Type*} [AddCommGroup G] [DecidableEq G]
    (w : G → ℝ) (o y d : G) (hchar : ∀ x : G, x+x=0)
    (ho : w o=1) (hw : ∀ x, 0 ≤ w x) (hs : ∀ x ≠ o, w x ≤ 1/2) :
    w y + w (y+d) ≤ 1 + w (o+d) := by
  by_cases h₁ : y=o
  · simp [h₁, ho]
  by_cases h₂ : y+d=o
  · have he : o+d=y := by rw [← h₂, add_assoc, hchar, add_zero]
    rw [h₂, ho, he, add_comm]
  · linarith [hs y h₁, hs (y+d) h₂, hw (o+d)]

/-- Fourier collision bound after summing the three pair inequalities
and applying the repaired pool gap to the squared Fourier coefficients. -/
theorem pooled_fourier_collision_bound (s norm avg eps : ℝ)
    (hn : norm ≤ 3) (hgap : 2*s ≤ norm+3*avg)
    (hparity : 3-12*eps ≤ s) : 1-8*eps ≤ avg := by linarith

/-- A modal vector occurs with probability at least the collision probability. -/
theorem collision_le_modal_mass {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hpos : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (a : ℝ) (hmax : ∀ i, p i ≤ a) :
    ∑ i, p i^2 ≤ a := by
  calc
    _ ≤ ∑ i, p i * a := Finset.sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hmax i) (hpos i)
    _ = a := by rw [← Finset.sum_mul, hmass, one_mul]

end ElevenTwenty
