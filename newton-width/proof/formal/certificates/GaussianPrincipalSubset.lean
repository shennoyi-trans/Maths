import certificates.GaussianPairDeletion
import certificates.GaussianSubsetShear

namespace ElevenTwenty.GaussianPrincipalSubset
open SignWick GaussianPairDeletion GaussianSubsetShear
open scoped Classical
variable {I : Type} [DecidableEq I]

noncomputable def principal (A : Matrix I I Bit) (s : Finset I) :=
  (A.submatrix (fun x : s => x.val) (fun x : s => x.val)).det

private def surviving (s : Finset I) {a b : I} (ha : a∈s) (hb : b∈s) :
    Other (⟨a,ha⟩ : s) ⟨b,hb⟩ ≃ ↥((s.erase a).erase b) where
  toFun x := ⟨x.val.val.val,Finset.mem_erase.mpr ⟨fun h => x.property (Subtype.ext h),
    Finset.mem_erase.mpr ⟨fun h => x.val.property (Subtype.ext h),x.val.val.property⟩⟩⟩
  invFun x := by
    have h := Finset.mem_erase.mp x.property
    have g := Finset.mem_erase.mp h.2
    exact ⟨⟨⟨x.val,g.2⟩,fun e => g.1 (congrArg Subtype.val e)⟩,fun e => h.1 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same update on the entire matrix induces one shear on all its
    principal determinants, measured in the original subset indices. -/
theorem update_all (A : Matrix I I Bit) (a b : I) (ne : b≠a) (c : Bit)
    (symm : ∀ i j,A i j=A j i) (zero : A a a=0) :
    principal (update A a b c)=step a b c (principal A) := by
  classical
  funext s
  let Q := A.submatrix (fun x : s => x.val) (fun x : s => x.val)
  by_cases h : a∈s ∧ b∈s
  · obtain ⟨ha,hb⟩ := h
    let x : s := ⟨a,ha⟩
    let y : s := ⟨b,hb⟩
    have eq : (update A a b c).submatrix (fun x : s => x.val) (fun x : s => x.val) =
        update Q x y c := by
      ext i j; simp only [Matrix.submatrix_apply,update,Q,Subtype.ext_iff,x,y]
    let U := A.submatrix (fun v : (s.erase a).erase b => v.val) (fun v : (s.erase a).erase b => v.val)
    have small : (Q.submatrix (old (a:=x) (b:=y)) old).det=principal A ((s.erase a).erase b) := by
      change _=U.det
      rw [←Matrix.det_submatrix_equiv_self (surviving s ha hb) U]
      rfl
    change ((update A a b c).submatrix _ _).det=_
    rw [eq,det_update Q x y (fun e => ne (congrArg Subtype.val e)) c (fun i j => symm _ _) zero,small]
    simp [step,ha,hb,principal,Q]
  · have eq : (update A a b c).submatrix (fun x : s => x.val) (fun x : s => x.val)=Q := by
      ext i j
      have absent : ¬ ((i.val=a ∧ j.val=b) ∨ (i.val=b ∧ j.val=a)) := by
        rintro (⟨e,d⟩|⟨d,e⟩)
        · exact h ⟨e ▸ i.property,d ▸ j.property⟩
        · exact h ⟨e ▸ j.property,d ▸ i.property⟩
      simp [update,Matrix.submatrix_apply,absent,Q]
    change ((update A a b c).submatrix _ _).det=_
    rw [eq]; simp [step,h,Q,principal]

end ElevenTwenty.GaussianPrincipalSubset
#print axioms ElevenTwenty.GaussianPrincipalSubset.update_all
