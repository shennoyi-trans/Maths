module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
Exact projection identities for the physical/mode interface.
`A` below is the mode-to-physical linear equivalence (the transpose
of the block Pascal matrix in the research notation).
No tail estimate or layout-existence assertion is assumed here.
-/

namespace ElevenTwenty

variable {R V U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- Conjugate a mode projector to the physical coordinates. -/
def physicalProjection (A : V ≃ₗ[R] V) (p : V →ₗ[R] V) : V →ₗ[R] V :=
  A.toLinearMap.comp (p.comp A.symm.toLinearMap)

@[simp] theorem physicalProjection_apply (A : V ≃ₗ[R] V)
    (p : V →ₗ[R] V) (v : V) :
    physicalProjection A p v = A (p (A.symm v)) := rfl

theorem physicalProjection_idempotent (A : V ≃ₗ[R] V)
    (p : V →ₗ[R] V) (hp : ∀ x, p (p x) = p x) (v : V) :
    physicalProjection A p (physicalProjection A p v) =
      physicalProjection A p v := by
  simp [physicalProjection_apply, hp]

/-- The same physical flow is used on both sides of the compatibility equation. -/
theorem compatibility_iff_physical (B : V →ₗ[R] U)
    (A : V ≃ₗ[R] V) (p : V →ₗ[R] V) (v : V) :
    (B.comp A.toLinearMap) (p (A.symm v)) = 0 ↔
      B (physicalProjection A p v) = 0 := Iff.rfl

/-- Splitting a code vector into its two projected, independently valid pieces. -/
theorem projected_cycle_iff_split (S : V →ₗ[R] U)
    (p : V →ₗ[R] V) (hp : ∀ x, p (p x) = p x)
    (x : V) (hx : S x = 0) :
    S (p x) = 0 ↔
      ∃ u v : V, S u = 0 ∧ S v = 0 ∧ p u = u ∧ p v = 0 ∧ x = u + v := by
  constructor
  · intro h
    refine ⟨p x, x - p x, h, ?_, hp x, ?_, ?_⟩
    · simp [map_sub, hx, h]
    · simp [map_sub, hp]
    · rw [← add_sub_assoc, add_sub_cancel_left]
  · rintro ⟨u, v, hu, _, hpu, hpv, hsplit⟩
    rw [hsplit, map_add, hpu, hpv, add_zero]
    exact hu

variable {ι : Type*} [DecidableEq ι]

/-- Coordinate mask on actual mode indices. -/
def coordinateMask (I : Finset ι) : (ι → R) →ₗ[R] (ι → R) where
  toFun x j := if j ∈ I then x j else 0
  map_add' x y := by
    ext j
    by_cases h : j ∈ I <;> simp [h]
  map_smul' c x := by
    ext j
    by_cases h : j ∈ I <;> simp [h]

@[simp] theorem coordinateMask_apply (I : Finset ι) (x : ι → R) (j : ι) :
    coordinateMask I x j = if j ∈ I then x j else 0 := rfl

theorem coordinateMask_idempotent (I : Finset ι) (x : ι → R) :
    coordinateMask I (coordinateMask I x) = coordinateMask I x := by
  ext j
  by_cases h : j ∈ I <;> simp [h]

end ElevenTwenty

#print axioms ElevenTwenty.physicalProjection_idempotent
#print axioms ElevenTwenty.compatibility_iff_physical
#print axioms ElevenTwenty.projected_cycle_iff_split
#print axioms ElevenTwenty.coordinateMask_idempotent
