module

public import ElevenTwenty.ActiveSupport
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ElevenTwenty

open Finset
open scoped symmDiff

/-- A strictly increasing enumeration cannot place its i-th element before i. -/
theorem packet_index_le {h n : ℕ} (f : Fin h ↪o Fin n) (i : Fin h) :
    i.val ≤ (f i).val := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < h := by omega
    have hs : (f ⟨i, hi'⟩).val < (f ⟨i+1, hi⟩).val :=
      f.strictMono (show (⟨i,hi'⟩ : Fin h) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi') hs)

/-- The first h order statistics give an attained minimum over all h-packet selections. -/
theorem packet_sorted_minimum {n h : ℕ} (d : Fin n → ℤ) (hh : h ≤ n) :
    IsLeast {v : ℤ | ∃ J : Finset (Fin n), J.card = h ∧ v = ∑ j ∈ J, d j}
      (∑ i : Fin h, d (Tuple.sort d (Fin.castLE hh i))) := by
  let e := Tuple.sort d
  constructor
  · refine ⟨univ.map ((Fin.castLEEmb hh).trans e.toEmbedding), by simp, ?_⟩
    simp [e, Fin.castLEEmb]
  · rintro v ⟨J, hc, rfl⟩
    let T := J.map e.symm.toEmbedding
    have ht : T.card = h := by simpa [T] using hc
    let f := T.orderEmbOfFin ht
    calc
      _ ≤ ∑ i : Fin h, d (e (f i)) := by
        apply sum_le_sum
        intro i _
        exact Tuple.monotone_sort d (show Fin.castLE hh i ≤ f i from packet_index_le f i)
      _ = ∑ i ∈ T, d (e i) := by
        conv_rhs => rw [← T.map_orderEmbOfFin_univ ht]
        rw [Finset.sum_map]
        rfl
      _ = ∑ j ∈ J, d j := by simp [T]

variable {ι : Type*} [DecidableEq ι]

/-- Complete a prescribed active part by taking the required number of zeros. -/
theorem active_completion_iff (A Z : Finset ι) (hAZ : Disjoint A Z) (t : ℕ) :
    (∃ Y ⊆ Z, (A ∪ Y).card = t) ↔ t - Z.card ≤ A.card ∧ A.card ≤ t := by
  constructor
  · rintro ⟨Y, hY, ht⟩
    rw [card_union_of_disjoint (hAZ.mono_right hY)] at ht
    have := card_le_card hY
    omega
  · rintro ⟨hl, hu⟩
    obtain ⟨Y, hY, hc⟩ := Z.exists_subset_card_eq (show t - A.card ≤ Z.card by omega)
    exact ⟨Y, hY, by rw [card_union_of_disjoint (hAZ.mono_right hY), hc]; omega⟩

/-- Exact fiber count for an arbitrary physical partition map, with E the active set. -/
theorem packet_distance_decomposition {n : ℕ} (g : ι → Fin n)
    (E I : Finset ι) (J : Finset (Fin n)) :
    ((E.filter (fun x => (x ∈ I ∧ g x ∉ J) ∨ (x ∉ I ∧ g x ∈ J))).card : ℤ) =
      (∑ j : Fin n, (((E ∩ I).filter (fun x => g x = j)).card : ℤ)) +
      ∑ j ∈ J, ((((E \ I).filter (fun x => g x = j)).card : ℤ) -
        (((E ∩ I).filter (fun x => g x = j)).card : ℤ)) := by
  let A := E ∩ I
  let B := E \ I
  have he : E.filter (fun x => (x ∈ I ∧ g x ∉ J) ∨ (x ∉ I ∧ g x ∈ J)) =
      A.filter (fun x => g x ∉ J) ∪ B.filter (fun x => g x ∈ J) := by
    ext x
    simp only [A,B,mem_filter,mem_union,mem_inter,mem_sdiff]
    tauto
  have hd : Disjoint (A.filter (fun x => g x ∉ J)) (B.filter (fun x => g x ∈ J)) := by
    apply disjoint_left.mpr
    intro x ha hb
    exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hall := sum_card_fiberwise_eq_card_filter A univ g
  have ha := sum_card_fiberwise_eq_card_filter A J g
  have hb := sum_card_fiberwise_eq_card_filter B J g
  have hp := card_filter_add_card_filter_not (s := A) (p := fun x => g x ∈ J)
  simp at hall
  rw [he, card_union_of_disjoint hd]
  change _ = (∑ j : Fin n, ((A.filter (fun x => g x = j)).card : ℤ)) + _
  rw [sum_sub_distrib]
  simp only [Nat.cast_add, ← Nat.cast_sum]
  change _ = ((∑ j, (A.filter (fun x => g x = j)).card : ℕ) : ℤ) +
    (((∑ j ∈ J, (B.filter (fun x => g x = j)).card : ℕ) : ℤ) -
    ((∑ j ∈ J, (A.filter (fun x => g x = j)).card : ℕ) : ℤ))
  rw [hall, hb, ha]
  omega

/-- Combine the physical fiber counts and the order statistics into one minimization. -/
theorem packet_active_distance_min {n h : ℕ} (hh : h ≤ n) (g : ι → Fin n)
    (E I : Finset ι) :
    let a := fun j => (((E ∩ I).filter (fun x => g x = j)).card : ℤ)
    let d := fun j => (((E \ I).filter (fun x => g x = j)).card : ℤ) - a j
    IsLeast {v : ℤ | ∃ J : Finset (Fin n), J.card = h ∧
        v = ((E.filter (fun x => (x ∈ I ∧ g x ∉ J) ∨ (x ∉ I ∧ g x ∈ J))).card : ℤ)}
      ((∑ j, a j) + ∑ i : Fin h, d (Tuple.sort d (Fin.castLE hh i))) := by
  intro a d
  obtain ⟨⟨J, hc, hv⟩, hmin⟩ := packet_sorted_minimum d hh
  constructor
  · exact ⟨J, hc, by rw [hv, packet_distance_decomposition]⟩
  · rintro v ⟨T, ht, rfl⟩
    rw [packet_distance_decomposition]
    exact add_le_add (le_refl (∑ j, a j)) (hmin ⟨T, ht, rfl⟩)

end ElevenTwenty
