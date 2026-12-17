module
public import ElevenTwenty.CutRank
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace ElevenTwenty

variable {F V U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

/-- Observe a vector on both sides of an idempotent coordinate projection. -/
def splitObservation (S : V →ₗ[F] U) (p : V →ₗ[F] V) : V →ₗ[F] U × U :=
  (S.comp p).prod (S.comp (LinearMap.id - p))

/-- Observe the full vector together with its selected part. -/
def jointObservation (S : V →ₗ[F] U) (p : V →ₗ[F] V) : V →ₗ[F] U × U :=
  S.prod (S.comp p)

theorem range_splitObservation (S : V →ₗ[F] U) (p : V →ₗ[F] V)
    (hp : ∀ x, p (p x) = p x) :
    LinearMap.range (splitObservation S p) =
      (LinearMap.range (S.comp p)).prod
        (LinearMap.range (S.comp (LinearMap.id - p))) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨p a + (b - p b), ?_⟩
    apply Prod.ext
    · change S (p (p a + (b - p b))) = y.1
      change S (p a) = y.1 at ha
      simpa only [map_add, map_sub, hp, sub_self, add_zero] using ha
    · change S ((p a + (b - p b)) - p (p a + (b - p b))) = y.2
      simp only [map_add, map_sub, hp, sub_self, add_zero]
      change S (b - p b) = y.2 at hb
      rw [map_sub] at hb
      simpa only [add_sub_cancel_left] using hb

theorem ker_jointObservation (S : V →ₗ[F] U) (p : V →ₗ[F] V) :
    LinearMap.ker (jointObservation S p) =
      LinearMap.ker (splitObservation S p) := by
  ext x
  change (S x, S (p x)) = (0, 0) ↔ (S (p x), S (x - p x)) = (0, 0)
  simp only [Prod.mk.injEq, map_sub]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h', by rw [h, h', sub_self]⟩
  · rintro ⟨h, h'⟩
    exact ⟨by simpa only [h, sub_zero] using h', h⟩

variable [FiniteDimensional F V]

/-- Rank of the eight replicas is the sum of the two four-replica side ranks. -/
theorem finrank_jointObservation (S : V →ₗ[F] U) (p : V →ₗ[F] V)
    (hp : ∀ x, p (p x) = p x) :
    Module.finrank F (LinearMap.range (jointObservation S p)) =
      Module.finrank F (LinearMap.range (S.comp p)) +
      Module.finrank F (LinearMap.range (S.comp (LinearMap.id - p))) := by
  have h1 := (jointObservation S p).finrank_range_add_finrank_ker
  have h2 := (splitObservation S p).finrank_range_add_finrank_ker
  rw [ker_jointObservation] at h1
  have he : Module.finrank F (LinearMap.range (jointObservation S p)) =
      Module.finrank F (LinearMap.range (splitObservation S p)) := by omega
  rw [he, range_splitObservation S p hp]
  let A := LinearMap.range (S.comp p)
  let B := LinearMap.range (S.comp (LinearMap.id - p))
  let e : A.prod B ≃ₗ[F] A × B :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), ⟨x.1.property, x.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

omit [FiniteDimensional F V] in
/-- Any common invertible coordinate change preserves the joint image. -/
theorem range_precompose_equiv (T : V →ₗ[F] U) (A : V ≃ₗ[F] V) :
    LinearMap.range (T.comp A.toLinearMap) = LinearMap.range T := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨A.symm x, by simp⟩

theorem joint_rank_high_cases (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4)
    (h : 6 < a + b) :
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨ (a = 4 ∧ b = 4) := by omega

/-- A mixed global relation excludes every symbol in its forbidden affine cell. -/
theorem selector_relation_forbids (q t : U) (b ell : U →ₗ[F] F)
    (ht : t = 0 ∨ t = q) (hrel : b q = ell t) (hzero : ell q = 0) :
    b q = 0 := by
  rcases ht with ht | ht
  · rw [hrel, ht, map_zero]
  · rw [hrel, ht, hzero]

end ElevenTwenty
