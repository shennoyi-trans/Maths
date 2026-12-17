module

public import ElevenTwenty.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace ElevenTwenty

variable {F V U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

/-- Restrict the partial syndrome to actual code vectors. -/
def codeProjectionSyndrome (S : V →ₗ[F] U) (p : V →ₗ[F] V) :
    LinearMap.ker S →ₗ[F] U :=
  (S.comp p).comp (LinearMap.ker S).subtype

theorem ranges_partition (S : V →ₗ[F] U) (p : V →ₗ[F] V) :
    LinearMap.range (S.comp p) ⊔ LinearMap.range (S.comp (LinearMap.id - p)) =
      LinearMap.range S := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro y ⟨x, rfl⟩
      exact ⟨p x, rfl⟩
    · rintro y ⟨x, rfl⟩
      exact ⟨x - p x, rfl⟩
  · rintro y ⟨x, rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨S (p x), ⟨x, rfl⟩, S (x - p x), ⟨x, rfl⟩, ?_⟩
    rw [map_sub, ← add_sub_assoc, add_sub_cancel_left]

theorem range_codeProjectionSyndrome (S : V →ₗ[F] U) (p : V →ₗ[F] V)
    (hp : ∀ x, p (p x) = p x) :
    LinearMap.range (codeProjectionSyndrome S p) =
      LinearMap.range (S.comp p) ⊓ LinearMap.range (S.comp (LinearMap.id - p)) := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    change S (p (x : V)) = y at hx
    refine ⟨⟨(x : V), hx⟩, ⟨-(x : V), ?_⟩⟩
    have hzero : S (x : V) = 0 := x.property
    change S (-(x : V) - p (-(x : V))) = y
    simp only [map_sub, map_neg, hzero, neg_zero, zero_sub, neg_neg, hx]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change S (p a) = y at ha
    change S (b - p b) = y at hb
    have hzero : S (p a - (b - p b)) = 0 := by
      rw [map_sub, ha, hb, sub_self]
    refine ⟨⟨p a - (b - p b), hzero⟩, ?_⟩
    change S (p (p a - (b - p b))) = y
    simp only [map_sub, hp, sub_self, sub_zero, ha]

variable [FiniteDimensional F V]

/-- Exact partial-syndrome rank equals the two-side connectivity expression. -/
theorem finrank_partial_syndrome (S : V →ₗ[F] U) (p : V →ₗ[F] V)
    (hp : ∀ x, p (p x) = p x) :
    Module.finrank F (LinearMap.range (S.comp p)) +
      Module.finrank F (LinearMap.range (S.comp (LinearMap.id - p))) -
      Module.finrank F (LinearMap.range S) =
      Module.finrank F (LinearMap.range (codeProjectionSyndrome S p)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (S.comp p)) (LinearMap.range (S.comp (LinearMap.id - p)))
  rw [ranges_partition, ← range_codeProjectionSyndrome S p hp] at h
  rw [← h, Nat.add_sub_cancel_left]

theorem finrank_split_kernel (S : V →ₗ[F] U) (p : V →ₗ[F] V) :
    Module.finrank F (LinearMap.range (codeProjectionSyndrome S p)) +
      Module.finrank F (LinearMap.ker (codeProjectionSyndrome S p)) =
      Module.finrank F (LinearMap.ker S) :=
  (codeProjectionSyndrome S p).finrank_range_add_finrank_ker

end ElevenTwenty

#print axioms ElevenTwenty.ranges_partition
#print axioms ElevenTwenty.range_codeProjectionSyndrome
#print axioms ElevenTwenty.finrank_partial_syndrome
#print axioms ElevenTwenty.finrank_split_kernel
