module
public import ElevenTwenty.CutRank
public import ElevenTwenty.JointRank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace ElevenTwenty
variable {F U D ι : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup D] [Module F D] [Fintype ι]

/-- Coordinate multiplication in mode space. -/
def modeMultiply (w : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun x j := w j * x j
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp [mul_left_comm]

/-- Transport a mode product to the actual physical coordinate system. -/
def physicalMultiply (Z : (ι → F) ≃ₗ[F] (ι → F)) (v : ι → F) :
    (ι → F) →ₗ[F] (ι → F) :=
  Z.symm.toLinearMap.comp ((modeMultiply (Z v)).comp Z.toLinearMap)

omit [Fintype ι] in
theorem physicalMultiply_comm (Z : (ι → F) ≃ₗ[F] (ι → F)) (v h : ι → F) :
    physicalMultiply Z v h = physicalMultiply Z h v := by
  change Z.symm (fun j => Z v j * Z h j) = Z.symm (fun j => Z h j * Z v j)
  congr 1
  funext j
  exact mul_comm _ _

omit [Fintype ι] in
theorem physicalMultiply_conductor (B : (ι → F) →ₗ[F] U)
    (Z : (ι → F) ≃ₗ[F] (ι → F)) (v a : ι → F) :
    B (physicalMultiply Z v a) =
      (B.comp Z.symm.toLinearMap) (modeMultiply (Z a) (Z v)) := by
  rw [physicalMultiply_comm]
  rfl

omit [Fintype ι] in
/-- H can be a basis matrix or any surjective generator of the true cycle space. -/
theorem range_cycle_operator (B : (ι → F) →ₗ[F] U) (p : (ι → F) →ₗ[F] (ι → F))
    (H : D →ₗ[F] (ι → F)) (hH : LinearMap.range H = LinearMap.ker B) :
    LinearMap.range (B.comp (p.comp H)) =
      LinearMap.range (codeProjectionSyndrome B p) := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    have hh : H x ∈ LinearMap.ker B := by rw [← hH]; exact ⟨x, rfl⟩
    exact ⟨⟨H x, hh⟩, hx⟩
  · rintro ⟨x, hx⟩
    have hh : (x : ι → F) ∈ LinearMap.range H := by rw [hH]; exact x.property
    obtain ⟨a, ha⟩ := hh
    refine ⟨a, ?_⟩
    change B (p (H a)) = y
    rw [ha]
    exact hx

theorem finrank_cycle_operator (B : (ι → F) →ₗ[F] U)
    (p : (ι → F) →ₗ[F] (ι → F)) (hp : ∀ x, p (p x) = p x)
    (H : D →ₗ[F] (ι → F)) (hH : LinearMap.range H = LinearMap.ker B) :
    Module.finrank F (LinearMap.range (B.comp (p.comp H))) =
      Module.finrank F (LinearMap.range (B.comp p)) +
      Module.finrank F (LinearMap.range (B.comp (LinearMap.id - p))) -
      Module.finrank F (LinearMap.range B) := by
  rw [range_cycle_operator B p H hH]
  exact (finrank_partial_syndrome B p hp).symm

omit [Fintype ι] in
theorem physicalMultiply_idempotent
    (Z : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (v x : ι → ZMod 2) :
    physicalMultiply Z v (physicalMultiply Z v x) = physicalMultiply Z v x := by
  have hsquare : ∀ a : ZMod 2, a * a = a := by decide
  change Z.symm (fun j => Z v j * Z (Z.symm (fun i => Z v i * Z x i)) j) =
    Z.symm (fun j => Z v j * Z x j)
  simp only [LinearEquiv.apply_symm_apply]
  congr 1
  funext j
  rw [← mul_assoc, hsquare]

omit [Fintype ι] in
theorem range_conjugated_observation (B : (ι → F) →ₗ[F] U)
    (Z : (ι → F) ≃ₗ[F] (ι → F)) (p : (ι → F) →ₗ[F] (ι → F)) :
    LinearMap.range (B.comp (physicalProjection Z.symm p)) =
      LinearMap.range ((B.comp Z.symm.toLinearMap).comp p) := by
  simpa [physicalProjection, LinearMap.comp_assoc] using
    (range_precompose_equiv ((B.comp Z.symm.toLinearMap).comp p) Z)

omit [Fintype ι] in
theorem conjugated_complement (Z : (ι → F) ≃ₗ[F] (ι → F))
    (p : (ι → F) →ₗ[F] (ι → F)) :
    LinearMap.id - physicalProjection Z.symm p =
      physicalProjection Z.symm (LinearMap.id - p) := by
  ext x j
  simp [physicalProjection, map_sub]

/-- The physical product restricted to true cycles has exactly mode cut rank. -/
theorem finrank_conjugated_cycle_operator (B : (ι → F) →ₗ[F] U)
    (Z : (ι → F) ≃ₗ[F] (ι → F)) (p : (ι → F) →ₗ[F] (ι → F))
    (hp : ∀ x, p (p x) = p x)
    (H : D →ₗ[F] (ι → F)) (hH : LinearMap.range H = LinearMap.ker B) :
    Module.finrank F (LinearMap.range (B.comp ((physicalProjection Z.symm p).comp H))) =
      Module.finrank F (LinearMap.range ((B.comp Z.symm.toLinearMap).comp p)) +
      Module.finrank F (LinearMap.range ((B.comp Z.symm.toLinearMap).comp (LinearMap.id - p))) -
      Module.finrank F (LinearMap.range (B.comp Z.symm.toLinearMap)) := by
  rw [finrank_cycle_operator B (physicalProjection Z.symm p)
    (fun x => physicalProjection_idempotent Z.symm p hp x) H hH]
  rw [conjugated_complement, range_conjugated_observation, range_conjugated_observation]
  rw [range_precompose_equiv]

omit [Fintype ι] in
theorem modeMultiply_idempotent (w : ι → ZMod 2) (x : ι → ZMod 2) :
    modeMultiply w (modeMultiply w x) = modeMultiply w x := by
  have hsquare : ∀ a : ZMod 2, a * a = a := by decide
  funext j
  change w j * (w j * x j) = w j * x j
  rw [← mul_assoc, hsquare]

variable {U₂ D₂ : Type*} [AddCommGroup U₂] [Module (ZMod 2) U₂]
  [AddCommGroup D₂] [Module (ZMod 2) D₂] [DecidableEq ι]

theorem zeroMask_eq_complement (w : ι → ZMod 2) :
    coordinateMask (Finset.univ.filter (fun j => w j = 0)) =
      LinearMap.id - modeMultiply w := by
  have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  ext x j
  rcases hbit (w j) with hj | hj <;>
    simp [coordinateMask, modeMultiply, hj]

/-- Exact scalar-reference identity, including a surjective physical cycle generator. -/
theorem finrank_scalar_reference_operator
    (B : (ι → ZMod 2) →ₗ[ZMod 2] U₂)
    (Z : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (v : ι → ZMod 2)
    (H : D₂ →ₗ[ZMod 2] (ι → ZMod 2)) (hH : LinearMap.range H = LinearMap.ker B) :
    let S := B.comp Z.symm.toLinearMap
    let p := coordinateMask (Finset.univ.filter (fun j => Z v j = 0))
    Module.finrank (ZMod 2) (LinearMap.range (B.comp ((physicalMultiply Z v).comp H))) =
      Module.finrank (ZMod 2) (LinearMap.range (S.comp p)) +
      Module.finrank (ZMod 2) (LinearMap.range (S.comp (LinearMap.id - p))) -
      Module.finrank (ZMod 2) (LinearMap.range S) := by
  dsimp only
  have h := finrank_conjugated_cycle_operator B Z (modeMultiply (Z v))
    (modeMultiply_idempotent (Z v)) H hH
  have he : physicalProjection Z.symm (modeMultiply (Z v)) = physicalMultiply Z v := by
    rfl
  rw [he] at h
  rw [zeroMask_eq_complement, sub_sub_cancel]
  rw [add_comm]
  exact h

end ElevenTwenty
