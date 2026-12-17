import certificates.GaussianPrincipalSubset
import certificates.GaussianBipartite
import Mathlib.Data.Finset.Sum

namespace ElevenTwenty.GaussianFlattening
open SignWick GaussianPairDeletion GaussianPrincipalSubset GaussianSubsetShear
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Both (I : Type) := I ⊕ I
noncomputable def flat (A : Matrix (Both I) (Both I) Bit) : Matrix (Finset I) (Finset I) Bit :=
  fun s t => principal A (s.disjSum t)

omit [Fintype I] in
private theorem erase_left (s t : Finset I) (a : I) :
    (s.disjSum t).erase (.inl a)=(s.erase a).disjSum t := by
  ext x; cases x <;> simp

omit [Fintype I] in
private theorem erase_right (s t : Finset I) (a : I) :
    (s.disjSum t).erase (.inr a)=s.disjSum (t.erase a) := by
  ext x; cases x <;> simp

theorem left (A : Matrix (Both I) (Both I) Bit) (a b : I) (ne : b≠a) (c : Bit)
    (symm : ∀ i j,A i j=A j i) (z : A (.inl a) (.inl a)=0) :
    (flat (update A (.inl a) (.inl b) c)).det≠0 ↔ (flat A).det≠0 := by
  have eq : flat (update A (.inl a) (.inl b) c)=rows a b c (flat A) := by
    ext s t
    rw [flat,update_all _ _ _ (fun h => ne (Sum.inl.inj h)) c symm z]
    simp only [rows,step,Finset.inl_mem_disjSum,erase_left,flat]
  rw [eq]; exact GaussianSubsetShear.det_ne_zero _ _ _ _

theorem right (A : Matrix (Both I) (Both I) Bit) (a b : I) (ne : b≠a) (c : Bit)
    (symm : ∀ i j,A i j=A j i) (z : A (.inr a) (.inr a)=0) :
    (flat (update A (.inr a) (.inr b) c)).det≠0 ↔ (flat A).det≠0 := by
  have eq : (flat (update A (.inr a) (.inr b) c)).transpose=rows a b c (flat A).transpose := by
    ext t s
    change principal (update A (.inr a) (.inr b) c) _=_
    rw [update_all _ _ _ (fun h => ne (Sum.inr.inj h)) c symm z]
    simp only [rows,step,Finset.inr_mem_disjSum,erase_right,flat,Matrix.transpose_apply]
  rw [←Matrix.det_transpose (flat (update A (.inr a) (.inr b) c)),eq,
    GaussianSubsetShear.det_ne_zero,Matrix.det_transpose]

private def disjointIndex (s t : Finset I) : (↥s ⊕ ↥t) ≃ ↥(s.disjSum t) where
  toFun := Sum.elim (fun x => ⟨.inl x.val,Finset.inl_mem_disjSum.mpr x.property⟩)
    (fun y => ⟨.inr y.val,Finset.inr_mem_disjSum.mpr y.property⟩)
  invFun := fun | ⟨.inl x,h⟩ => .inl ⟨x,Finset.inl_mem_disjSum.mp h⟩
                | ⟨.inr y,h⟩ => .inr ⟨y,Finset.inr_mem_disjSum.mp h⟩
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨(x|y),h⟩ <;> rfl

theorem bipartite {r : ℕ} (C : Matrix (Fin r) (Fin r) Bit) (hc : C.det≠0) :
    (flat (Matrix.fromBlocks 0 C C.transpose 0)).det≠0 := by
  have eq : flat (Matrix.fromBlocks 0 C C.transpose 0)=GaussianBipartite.entries C := by
    ext s t
    let e := ((s.orderIsoOfFin rfl).toEquiv.sumCongr (t.orderIsoOfFin rfl).toEquiv).trans (disjointIndex s t)
    change ((Matrix.fromBlocks 0 C C.transpose 0).submatrix _ _).det=_
    rw [← Matrix.det_submatrix_equiv_self e]
    apply congrArg Matrix.det
    ext i j
    cases i <;> cases j <;> rfl
  rw [eq]; exact GaussianBipartite.det_ne_zero C hc

end ElevenTwenty.GaussianFlattening
#print axioms ElevenTwenty.GaussianFlattening.left
#print axioms ElevenTwenty.GaussianFlattening.right
#print axioms ElevenTwenty.GaussianFlattening.bipartite
