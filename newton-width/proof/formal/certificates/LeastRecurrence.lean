import certificates.OrderedRecurrence

namespace ElevenTwenty.LeastRecurrence
open OrderedRecurrence
open scoped Classical

variable {R : Type} [CommSemiring R] {n P : ℕ}
abbrev Word (n P : ℕ) := Fin n → Fin P
def digits (v : Word n P) (i : Fin n) := (v i).val

def realizes (ok : Word n P → Prop) (F : Word n P → R) (d : ℕ) : Prop :=
  ∃ A : Machine R n d,∀ v,ok v → evaluate A (digits v)=F v

/-- A diagonal recurrence with one state for each possible input
    supplies a finite witness even if some words are excluded. -/
theorem exists_width (ok : Word n P → Prop) (F : Word n P → R) : ∃ d,realizes ok F d := by
  classical
  let d := Fintype.card (Word n P)
  let idx := (Fintype.equivFin (Word n P)).symm
  let mask (i : Fin n) (z : ℕ) (j : Fin d) : R := if (idx j i).val=z then 1 else 0
  let diag := Matrix.diagonalRingHom (Fin d) R
  let A : Machine R n d := ⟨fun _ j => F (idx j),fun i z => diag (mask i z),fun _ _ => 1⟩
  refine ⟨d,A,fun v _ => ?_⟩
  let gates := fun i => mask i (digits v i)
  have steps : (List.ofFn (fun i => A.step i (digits v i))).prod=Matrix.diagonal (∏ i,gates i) := by
    change (List.ofFn (fun i => diag (gates i))).prod=diag (∏ i,gates i)
    calc
      _ = ((List.ofFn gates).map diag).prod := by simp [List.map_ofFn,Function.comp_def]
      _ = diag (List.ofFn gates).prod := (map_list_prod diag _).symm
      _ = _ := by rw [List.prod_ofFn]
  have decideWord (j : Fin d) : (∏ i,gates i) j=if idx j=v then 1 else 0 := by
    rw [Finset.prod_apply]
    by_cases eq : idx j=v
    · simp [eq,gates,mask,digits]
    · have diff : ∃ i,idx j i≠v i := by
        by_contra! h
        exact eq (funext h)
      obtain ⟨i,hi⟩ := diff
      rw [ite_eq_right eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun h => hi (Fin.ext h)))
  unfold evaluate
  rw [steps,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,decideWord]
  change (∑ j : Fin d,F (idx j)*(if idx j=v then 1 else 0)*1)=F v
  rw [←idx.symm.sum_comp]
  simp

noncomputable def minimum (ok : Word n P → Prop) (F : Word n P → R) : ℕ := by
  classical
  exact Nat.find (exists_width ok F)

theorem attained (ok : Word n P → Prop) (F : Word n P → R) : realizes ok F (minimum ok F) := by
  classical
  exact Nat.find_spec (exists_width ok F)

theorem minimal (ok : Word n P → Prop) (F : Word n P → R) {d : ℕ} (h : realizes ok F d) :
    minimum ok F≤d := by
  classical
  exact Nat.find_min' (exists_width ok F) h

end ElevenTwenty.LeastRecurrence
#print axioms ElevenTwenty.LeastRecurrence.attained
