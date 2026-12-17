import certificates.WalshLift
import Mathlib.Data.Finset.Powerset

namespace ElevenTwenty.WalshDifferences
open WalshLift

variable {P X R : Type*} [Fintype P] [DecidableEq P] [Fintype X] [CommRing R]
variable (w : X → R) (b d : X → P → R)

def sample (t : Finset P) := contraction w b d (fun i => if i ∈ t then 1 else 0)

theorem sample_eq (t : Finset P) : sample w b d t = ∑ s ∈ t.powerset, response w b d s := by
  classical
  rw [sample,expand_ports]
  have prod (s : Finset P) :
      (∏ i ∈ s, (if i ∈ t then 1 else 0 : R)) = if s⊆t then 1 else 0 := by
    by_cases h : s⊆t
    · simp only [h,↓reduceIte]
      exact Finset.prod_eq_one (fun i hi => by simp [h hi])
    · simp only [h,↓reduceIte]
      obtain ⟨i,hi,ht⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hi (by simp [ht])
  simp_rw [prod,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp

theorem zero : response w b d ∅ = sample w b d ∅ := by simp [sample_eq]

omit [Fintype P] in
private theorem ps_one (i : P) : ({i} : Finset P).powerset = insert ∅ {{i}} := by
  change (insert i (∅ : Finset P)).powerset = _
  rw [Finset.powerset_insert,Finset.powerset_empty]
  ext s
  simp

theorem single (i : P) : response w b d {i} = sample w b d {i} - sample w b d ∅ := by
  simp [sample_eq,ps_one]

theorem mixed (i j : P) (h : i ≠ j) :
    response w b d {i,j} =
      sample w b d {i,j} - sample w b d {i} - sample w b d {j} + sample w b d ∅ := by
  classical
  have pairi : ({i,j} : Finset P) ≠ {i} := by simpa [Finset.insert_eq_of_mem, Finset.ext_iff] using
    (show ∃ a, ¬ ((a=i ∨ a=j) ↔ a=i) from ⟨j,by simp [Ne.symm h]⟩)
  have pairj : ({i,j} : Finset P) ≠ {j} := by simpa using h
  have ps : ({i,j} : Finset P).powerset = {∅,{i},{j},{i,j}} := by
    rw [Finset.powerset_insert,ps_one]
    ext u
    simp [or_left_comm]
  have a : (∅ : Finset P) ∉ ({{i},{j},{i,j}} : Finset (Finset P)) := by
    simp
    intro eq
    have hi : i ∈ ({i,j} : Finset P) := by simp
    simp [← eq] at hi
  have e : ({i} : Finset P) ∉ ({{j},{i,j}} : Finset (Finset P)) := by simp [h,Ne.symm pairi]
  have f : ({j} : Finset P) ∉ ({{i,j}} : Finset (Finset P)) := by simpa using Ne.symm pairj
  simp only [sample_eq,ps,ps_one,Finset.powerset_empty,Finset.sum_insert a,Finset.sum_insert e,
    Finset.sum_insert f,Finset.sum_singleton]
  simp
  ring

end ElevenTwenty.WalshDifferences
#print axioms ElevenTwenty.WalshDifferences.sample_eq
#print axioms ElevenTwenty.WalshDifferences.single
#print axioms ElevenTwenty.WalshDifferences.mixed
