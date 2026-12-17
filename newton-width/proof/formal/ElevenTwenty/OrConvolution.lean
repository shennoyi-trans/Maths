module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ElevenTwenty.ProductOperator

@[expose] public section
namespace ElevenTwenty
open Finset
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- Subset Pascal transform, on all 2^|ι| Boolean modes. -/
def subsetZeta (f : Finset ι → F) (d : Finset ι) : F :=
  ∑ a ∈ d.powerset, f a

/-- Physical OR convolution: all ordered pairs with union equal to d. -/
def orConvolution (f g : Finset ι → F) (d : Finset ι) : F :=
  ∑ a : Finset ι, ∑ b : Finset ι, if a ∪ b = d then f a * g b else 0

theorem subsetZeta_orConvolution (f g : Finset ι → F) (d : Finset ι) :
    subsetZeta (orConvolution f g) d = subsetZeta f d * subsetZeta g d := by
  classical
  unfold subsetZeta orConvolution
  calc
    (∑ c ∈ d.powerset, ∑ a : Finset ι, ∑ b : Finset ι,
      if a ∪ b = c then f a * g b else 0) =
      ∑ a : Finset ι, ∑ b : Finset ι, ∑ c ∈ d.powerset,
        if a ∪ b = c then f a * g b else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = ∑ a : Finset ι, ∑ b : Finset ι,
        if a ⊆ d ∧ b ⊆ d then f a * g b else 0 := by
          simp only [Finset.sum_ite_eq, Finset.mem_powerset, Finset.union_subset_iff]
    _ = (∑ a ∈ d.powerset, f a) * ∑ b ∈ d.powerset, g b := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hset : d.powerset = Finset.univ.filter (fun a : Finset ι => a ⊆ d) := by
            ext a
            simp
          simp_rw [hset, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a ⊆ d <;> simp [ha]

omit [Fintype ι] in
theorem subsetZeta_injective : Function.Injective (subsetZeta (ι := ι) (F := F)) := by
  intro f g he
  funext d
  induction d using Finset.strongInductionOn with
  | _ d ih =>
    have hs : ∑ a ∈ d.powerset, f a = ∑ a ∈ d.powerset, g a := congrFun he d
    have hd : d ∈ d.powerset := by simp
    rw [← Finset.sum_erase_add _ _ hd, ← Finset.sum_erase_add _ _ hd] at hs
    have hr : ∑ a ∈ d.powerset.erase d, f a = ∑ a ∈ d.powerset.erase d, g a := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ha
      exact ih a (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
    rw [hr] at hs
    exact add_left_cancel hs

def subsetZetaLinear : (Finset ι → F) →ₗ[F] (Finset ι → F) where
  toFun := subsetZeta
  map_add' f g := by ext d; simp [subsetZeta, Finset.sum_add_distrib]
  map_smul' c f := by ext d; simp [subsetZeta, Finset.mul_sum]

noncomputable def subsetZetaEquiv : (Finset ι → F) ≃ₗ[F] (Finset ι → F) :=
  LinearEquiv.ofBijective subsetZetaLinear
    ⟨subsetZeta_injective, (LinearMap.injective_iff_surjective).mp subsetZeta_injective⟩

theorem orConvolution_transport (f g : Finset ι → F) :
    orConvolution f g = (subsetZetaEquiv (ι := ι) (F := F)).symm
      (fun d => subsetZeta f d * subsetZeta g d) := by
  apply (subsetZetaEquiv (ι := ι) (F := F)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact funext (subsetZeta_orConvolution f g)

theorem orConvolution_comm (f g : Finset ι → F) :
    orConvolution f g = orConvolution g f := by
  apply subsetZeta_injective
  funext d
  rw [subsetZeta_orConvolution, subsetZeta_orConvolution, mul_comm]

theorem orConvolution_self (f : Finset ι → ZMod 2) : orConvolution f f = f := by
  apply subsetZeta_injective
  funext d
  rw [subsetZeta_orConvolution]
  have h : ∀ x : ZMod 2, x * x = x := by decide
  exact h _

theorem orConvolution_assoc (f g h : Finset ι → F) :
    orConvolution (orConvolution f g) h = orConvolution f (orConvolution g h) := by
  apply subsetZeta_injective
  funext d
  simp only [subsetZeta_orConvolution, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem subsetZeta_add (f g : Finset ι → F) (d : Finset ι) :
    subsetZeta (f + g) d = subsetZeta f d + subsetZeta g d := by
  simp [subsetZeta, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem subsetZeta_smul (c : F) (f : Finset ι → F) (d : Finset ι) :
    subsetZeta (c • f) d = c * subsetZeta f d := by
  simp [subsetZeta, Finset.mul_sum]

theorem orConvolution_add_right (f g h : Finset ι → F) :
    orConvolution f (g + h) = orConvolution f g + orConvolution f h := by
  apply subsetZeta_injective
  funext d
  simp only [subsetZeta_add, subsetZeta_orConvolution, mul_add]

theorem orConvolution_smul_right (c : F) (f g : Finset ι → F) :
    orConvolution f (c • g) = c • orConvolution f g := by
  apply subsetZeta_injective
  funext d
  rw [subsetZeta_orConvolution, subsetZeta_smul, subsetZeta_smul, subsetZeta_orConvolution]
  exact mul_left_comm _ _ _

def orLeft (f : Finset ι → F) : (Finset ι → F) →ₗ[F] (Finset ι → F) where
  toFun := orConvolution f
  map_add' := orConvolution_add_right f
  map_smul' c g := orConvolution_smul_right c f g

theorem orLeft_eq_physicalMultiply (f : Finset ι → F) :
    orLeft f = physicalMultiply subsetZetaEquiv f := by
  apply LinearMap.ext
  intro g
  exact orConvolution_transport f g

theorem orLeft_idempotent (f g : Finset ι → ZMod 2) : orLeft f (orLeft f g) = orLeft f g := by
  change orConvolution f (orConvolution f g) = orConvolution f g
  rw [← orConvolution_assoc, orConvolution_self]

variable {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]

theorem or_cycle_alternating (B : (Finset ι → ZMod 2) →ₗ[ZMod 2] U)
    (v : Finset ι → ZMod 2) (hv : B v = 0) : B (orConvolution v v) = 0 := by
  rw [orConvolution_self, hv]

/-- Simultaneous Pascal transforms on arbitrarily many equal-sized packets. -/
noncomputable def packetZetaEquiv (π : Type*) :
    ((π × Finset ι) → F) ≃ₗ[F] ((π × Finset ι) → F) where
  toFun f j := (subsetZetaEquiv (ι := ι) (F := F)) (fun a => f (j.1, a)) j.2
  invFun f j := (subsetZetaEquiv (ι := ι) (F := F)).symm (fun a => f (j.1, a)) j.2
  left_inv f := by
    funext j
    exact congrFun ((subsetZetaEquiv (ι := ι) (F := F)).symm_apply_apply (fun a => f (j.1,a))) j.2
  right_inv f := by
    funext j
    exact congrFun ((subsetZetaEquiv (ι := ι) (F := F)).apply_symm_apply (fun a => f (j.1,a))) j.2
  map_add' f g := by
    funext j
    exact congrFun ((subsetZetaEquiv (ι := ι) (F := F)).map_add
      (fun a => f (j.1,a)) (fun a => g (j.1,a))) j.2
  map_smul' c f := by
    funext j
    exact congrFun ((subsetZetaEquiv (ι := ι) (F := F)).map_smul c
      (fun a => f (j.1,a))) j.2

def packetOrConvolution {π : Type*} (f g : (π × Finset ι) → F) (j : π × Finset ι) : F :=
  orConvolution (fun a => f (j.1,a)) (fun a => g (j.1,a)) j.2

theorem packet_product_transport {π : Type*} (f g : (π × Finset ι) → F) :
    packetZetaEquiv π (packetOrConvolution f g) =
      fun j => packetZetaEquiv π f j * packetZetaEquiv π g j := by
  funext j
  exact subsetZeta_orConvolution (fun a => f (j.1,a)) (fun a => g (j.1,a)) j.2

theorem packet_physicalMultiply {π : Type*} (f g : (π × Finset ι) → F) :
    physicalMultiply (packetZetaEquiv π) f g = packetOrConvolution f g := by
  apply (packetZetaEquiv π).injective
  change packetZetaEquiv π ((packetZetaEquiv π).symm
    (fun j => packetZetaEquiv π f j * packetZetaEquiv π g j)) = _
  rw [LinearEquiv.apply_symm_apply, packet_product_transport]

end ElevenTwenty
