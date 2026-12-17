module
public import ElevenTwenty.CutLipschitz
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace ElevenTwenty

open Finset
variable {F U ι : Type*} [Field F] [AddCommGroup U] [Module F U]
  [FiniteDimensional F U] [DecidableEq ι]

noncomputable def columnNullity (c : ι → U) (I : Finset ι) : ℕ :=
  I.card - columnRank F c I

/-- Deleting coordinates costs at most their number, with no independence premise. -/
theorem columnNullity_delete (c : ι → U) (I H : Finset ι) :
    columnNullity (F := F) c I ≤
      columnNullity (F := F) c (I \ H) + (I ∩ H).card := by
  classical
  have hmono : columnRank F c (I \ H) ≤ columnRank F c I := by
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    exact Set.image_mono (by intro i hi; exact (mem_sdiff.mp hi).1)
  have hsmall : columnRank F c (I \ H) ≤ (I \ H).card := by
    unfold columnRank
    rw [← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le
  have hc := card_sdiff_add_card_inter I H
  unfold columnNullity
  omega

/-- Integer exponential-moment extraction, valid even when all zero sets depend. -/
theorem shortening_moment_delete {Ω : Type*} [Fintype Ω]
    (c : ι → U) (Z : Ω → Finset ι) (H : Finset ι) :
    (∑ ω, 2 ^ columnNullity (F := F) c (Z ω)) ≤
      2 ^ H.card * ∑ ω, 2 ^ columnNullity (F := F) c (Z ω \ H) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  have hd := columnNullity_delete (F := F) c (Z ω) H
  have hi : (Z ω ∩ H).card ≤ H.card := card_le_card inter_subset_right
  have he : columnNullity (F := F) c (Z ω) ≤
      H.card + columnNullity (F := F) c (Z ω \ H) := by omega
  simpa only [pow_add] using Nat.pow_le_pow_right (by decide : 0 < 2) he

theorem twice_top_three_count (e : ℕ) :
    2 * (1 + e + e.choose 2) = e * e + e + 2 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
      rw [Nat.choose_succ_succ' e 1]
      simp only [Nat.choose_one_right]
      nlinarith

/-- Exact starting range for the three-layer m/2400 reserve. -/
theorem top_three_budget (e : ℕ) (he : 19 ≤ e) :
    2400 * (1 + e + e.choose 2) ≤ 2 ^ e := by
  have hpoly : ∀ n : ℕ, 19 ≤ n → 1200 * (n*n+n+2) ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
        rw [pow_succ]
        have : n ≤ n*n := by nlinarith
        nlinarith
  have h := hpoly e he
  have hc := twice_top_three_count e
  nlinarith

theorem shortening_budget_margins :
    (1 / 2400 : ℚ) + 1 / 96 = 13 / 1200 ∧
    (1 / 48 : ℚ) - 13 / 1200 = 1 / 100 := by norm_num

end ElevenTwenty
