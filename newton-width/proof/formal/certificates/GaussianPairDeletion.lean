import certificates.GaussianMinor
import Mathlib.Logic.Equiv.Fin.Basic

namespace ElevenTwenty.GaussianPairDeletion
open SignWick GaussianMinor
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

def update (A : Matrix I I Bit) (a b : I) (c : Bit) : Matrix I I Bit := fun i j =>
  (if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then c else 0)+A i j

abbrev Other (a b : I) := {x : {i : I // i≠a} // x.val≠b}
def old {a b : I} (x : Other a b) : I := x.val.val

private noncomputable def prepend {X : Type} [DecidableEq X] {n : ℕ} (a : X)
    (e : Fin n ≃ {x : X // x≠a}) : Fin (n+1) ≃ X :=
  (finSuccEquiv' 0).trans (e.optionCongr.trans (Equiv.optionSubtypeNe a))

private theorem head {X : Type} [DecidableEq X] {n : ℕ} (a : X)
    (e : Fin n ≃ {x : X // x≠a}) : prepend a e 0=a := by simp [prepend]

private theorem tail {X : Type} [DecidableEq X] {n : ℕ} (a : X)
    (e : Fin n ≃ {x : X // x≠a}) (j : Fin n) : prepend a e j.succ=(e j).val := by
  change Equiv.optionSubtypeNe a (e.optionCongr (finSuccEquiv' 0 j.succ))=_
  rw [←Fin.zero_succAbove j,finSuccEquiv'_succAbove]; rfl

/-- Move the designated endpoints to the first two positions. All
    surviving rows and columns keep their original labels. -/
theorem det_update (A : Matrix I I Bit) (a b : I) (ne : b≠a) (c : Bit)
    (symm : ∀ i j,A i j=A j i) (zero : A a a=0) :
    (update A a b c).det=A.det+c*(A.submatrix (old (a:=a) (b:=b)) old).det := by
  classical
  let b' : {x : I // x≠a} := ⟨b,ne⟩
  let D := Other a b
  let rest : D ≃ {x : {x : I // x≠a} // x≠b'} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
      change (x.val≠b'.val) ↔ x≠b'
      exact ⟨fun h e => h (congrArg Subtype.val e),fun h e => h (Subtype.ext e)⟩)
  let base := (Fintype.equivFin D).symm
  let second := prepend b' (base.trans rest)
  let e := prepend a second
  have first : e 0=a := head _ _
  have next : e (0 : Fin (Fintype.card D+1)).succ=b := by
    change (prepend a second) _=_; rw [tail]; exact congrArg Subtype.val (head b' _)
  have last (j : Fin (Fintype.card D)) : e j.succ.succ=old (base j) := by
    change prepend a second j.succ.succ=_
    rw [tail]; change (prepend b' _ j.succ).val=_
    rw [tail]; rfl
  let Q := A.submatrix e e
  have modif : (update A a b c).submatrix e e=toggle Q 0 c := by
    ext i j
    simp only [Matrix.submatrix_apply,update,toggle,←first,←next,Equiv.apply_eq_iff_eq,Q,and_comm]
  have h := toggle_pair Q (fun i j => symm _ _) (by change A (e 0) (e 0)=0; rwa [first]) 0 c
  rw [←modif,Matrix.det_submatrix_equiv_self] at h
  have small : Q.submatrix (fun j => ((0:Fin (Fintype.card D+1)).succAbove j).succ)
      (fun j => ((0:Fin (Fintype.card D+1)).succAbove j).succ)=
      (A.submatrix (old (a:=a) (b:=b)) old).submatrix base base := by
    ext i j; simp only [Q,Matrix.submatrix_apply,Fin.zero_succAbove,last]
  simpa only [small,Q,Matrix.det_submatrix_equiv_self] using h

end ElevenTwenty.GaussianPairDeletion
#print axioms ElevenTwenty.GaussianPairDeletion.det_update
