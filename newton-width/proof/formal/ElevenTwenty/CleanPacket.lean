module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace ElevenTwenty

variable {ι G F V : Type*} [AddCommGroup G]

/-- Subtracting the upper alternating block from the cross block leaves
exactly its diagonal. In characteristic two subtraction is addition. -/
theorem alternating_block_cross (O : ι → ι → G) (i j : ι)
    (hself : ∀ x : G, x + x = 0) [DecidableEq ι] :
    O i j + (if i = j then 0 else O i j) =
      if i = j then O i i else 0 := by
  by_cases h : i = j
  · subst j
    simp
  · simp [h, hself]

variable [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- The observations may be arbitrary selected vertex rows of the cycle
operator. Cross-column cancellation is stated explicitly, including all
other selected directions; it is not inferred from separate local blocks. -/
theorem clean_packet_affine_matrix [DecidableEq ι]
    (obs : ι → ι → V →ₗ[F] F) (d : ι → V)
    (h : ∀ i j a, obs i j (d a) = if i = j ∧ a = j then 1 else 0)
    (v : V) (x : ι → F) :
    (fun i j => obs i j (v + ∑ a, x a • d a)) =
      (fun i j => obs i j v + if i = j then x i else 0) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [map_add, map_sum, map_smul, h]
  · simp [map_add, map_sum, map_smul, h, hij]

end ElevenTwenty
