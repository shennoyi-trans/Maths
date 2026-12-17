module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace ElevenTwenty
variable {ι G F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Field F]

/-- Choices at the positions where the lower symbol is nonzero and differs
from the upper symbol; all other positions are fixed to zero. -/
def prefixChoice (a : ι → G) (x : ι → Bool) (j : ι) : G :=
  if x j then a j else 0

omit [Fintype ι] [DecidableEq ι] in
theorem prefix_choice_iff (a b : ι → G) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, a j ≠ b j) (hself : ∀ g : G, g + g = 0)
    (x y : ι → Bool) :
    (∀ j, prefixChoice a x j + prefixChoice a y j = 0 ∨
      prefixChoice a x j + prefixChoice a y j = b j) ↔ x = y := by
  constructor
  · intro h
    funext j
    have hj := h j
    cases hx : x j <;> cases hy : y j <;>
      simp [prefixChoice, hx, hy, ha j, hb j] at hj ⊢
  · intro h
    subst y
    intro j
    exact Or.inl (hself _)

noncomputable def prefixMinor (a b : ι → G) : Matrix (ι → Bool) (ι → Bool) F := by
  classical
  exact fun x y => if ∀ j, prefixChoice a x j + prefixChoice a y j = 0 ∨
    prefixChoice a x j + prefixChoice a y j = b j then 1 else 0

omit [DecidableEq ι] in
theorem prefixMinor_eq_one (a b : ι → G) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, a j ≠ b j) (hself : ∀ g : G, g + g = 0) :
    prefixMinor (F := F) a b = 1 := by
  classical
  ext x y
  simp [prefixMinor, prefix_choice_iff a b ha hb hself, Matrix.one_apply]

/-- An explicit identity minor with 2^r rows, over any coefficient field. -/
theorem prefixMinor_rank (a b : ι → G) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, a j ≠ b j) (hself : ∀ g : G, g + g = 0) :
    Matrix.rank (prefixMinor (F := F) a b) = 2 ^ Fintype.card ι := by
  classical
  rw [prefixMinor_eq_one a b ha hb hself, Matrix.rank_one]
  simp

end ElevenTwenty
