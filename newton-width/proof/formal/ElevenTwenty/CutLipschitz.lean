module
public import ElevenTwenty.CutRank
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
namespace ElevenTwenty

open Finset
open scoped symmDiff
variable {F U ι : Type*} [Field F] [AddCommGroup U] [Module F U]
  [FiniteDimensional F U] [DecidableEq ι]

noncomputable def columnRank (F : Type*) [Field F] [Module F U]
    (c : ι → U) (I : Finset ι) := Module.finrank F (Submodule.span F (c '' (I : Set ι)))

theorem columnRank_sdiff_bound (c : ι → U) (I J : Finset ι) :
    columnRank F c I ≤ columnRank F c J + (I \ J).card := by
  classical
  let Q := fun T : Finset ι => Submodule.span F (c '' (T : Set ι))
  have hle : Q I ≤ Q J ⊔ Q (I \ J) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, hi, rfl⟩
    by_cases hj : i ∈ J
    · exact (le_sup_left : Q J ≤ _) (Submodule.subset_span ⟨i, hj, rfl⟩)
    · exact (le_sup_right : Q (I \ J) ≤ _) (Submodule.subset_span ⟨i, mem_sdiff.mpr ⟨hi,hj⟩, rfl⟩)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (Q J) (Q (I \ J))
  have hmono := Submodule.finrank_mono hle
  have hsmall : Module.finrank F (Q (I \ J)) ≤ (I \ J).card := by
    change Module.finrank F (Submodule.span F (c '' ((I \ J : Finset ι) : Set ι))) ≤ _
    rw [← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le
  change Module.finrank F (Q I) ≤ Module.finrank F (Q J) + _
  omega

variable [Fintype ι]
noncomputable def columnConnectivity (F : Type*) [Field F] [Module F U]
    (c : ι → U) (I : Finset ι) :=
  columnRank F c I + columnRank F c Iᶜ - columnRank F c univ

/-- Swapping I and J gives the reverse bound and hence the absolute Lipschitz inequality. -/
theorem columnConnectivity_lipschitz (c : ι → U) (I J : Finset ι) :
    columnConnectivity F c I ≤ columnConnectivity F c J + (I ∆ J).card := by
  have h1 := columnRank_sdiff_bound (F := F) c I J
  have h2 := columnRank_sdiff_bound (F := F) c Iᶜ Jᶜ
  have he : Iᶜ \ Jᶜ = J \ I := by ext x; simp [and_comm]
  rw [he] at h2
  have hd : Disjoint (I \ J) (J \ I) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  change _ ≤ _ + ((I \ J) ∪ (J \ I)).card
  rw [card_union_of_disjoint hd]
  unfold columnConnectivity
  omega
end ElevenTwenty
