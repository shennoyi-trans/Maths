import certificates.GaussianMinor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Group.Pi.Units

namespace ElevenTwenty.GaussianBipartite
open Matrix SignWick GaussianCompound GaussianMinor
open scoped Classical

private theorem unequal {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J Bit) (h : Fintype.card I≠Fintype.card J) :
    (fromBlocks 0 A A.transpose 0).det=0 := by
  by_contra nonzero
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nonzero))
  have l : A.mulVec.Surjective := by
    intro y; obtain ⟨x,hx⟩ := onto (Sum.elim y 0)
    refine ⟨x ∘ Sum.inr,?_⟩; funext i
    rw [fromBlocks_mulVec] at hx
    simpa using congrFun hx (.inl i)
  have r : A.transpose.mulVec.Surjective := by
    intro y; obtain ⟨x,hx⟩ := onto (Sum.elim 0 y)
    refine ⟨x ∘ Sum.inl,?_⟩; funext j
    rw [fromBlocks_mulVec] at hx
    simpa using congrFun hx (.inr j)
  exact h ((Matrix.mulVec_surjective_iff_rank_eq_card.mp l).symm.trans
    (A.rank_transpose.symm.trans (Matrix.mulVec_surjective_iff_rank_eq_card.mp r)))

variable {r : ℕ}
abbrev Subsets := Finset (Fin r)
abbrev Graded (r : ℕ) := (k : Fin (r+1)) × Set.powersetCard (Fin r) k.val

noncomputable def grade : Subsets (r:=r) ≃ Graded r where
  toFun s := ⟨⟨s.card,by have h := s.card_le_univ; simp at h; omega⟩,s,rfl⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨k,h⟩,s,hs⟩; change s.card=k at hs; subst k; rfl

noncomputable def indexed (C : Matrix (Fin r) (Fin r) Bit) : Matrix (Graded r) (Graded r) Bit :=
  fun s t => let X := C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s.2)
                                   (Set.powersetCard.ofFinEmbEquiv.symm t.2)
             (fromBlocks 0 X X.transpose 0).det

noncomputable def entries (C : Matrix (Fin r) (Fin r) Bit) :
    Matrix (Subsets (r:=r)) (Subsets (r:=r)) Bit := (indexed C).submatrix grade grade

theorem det_ne_zero (C : Matrix (Fin r) (Fin r) Bit) (hc : C.det≠0) : (entries C).det≠0 := by
  classical
  let family (k : Fin (r+1)) := compound C k.val
  have factor : indexed C = Matrix.blockDiagonal' family := by
    ext ⟨k,s⟩ ⟨j,t⟩
    by_cases hj : k=j
    · subst j; rw [Matrix.blockDiagonal'_apply_eq]; exact bipartite_det _
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
      apply unequal
      simpa only [Fintype.card_fin] using (show k.val≠j.val from fun h => hj (Fin.ext h))
  have units : IsUnit family := Pi.isUnit_iff.mpr fun k =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (compound_det_ne_zero C hc k.val))
  have all := units.map (Matrix.blockDiagonal'RingHom (fun k : Fin (r+1) => Set.powersetCard (Fin r) k.val) Bit)
  have det := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp all)
  change (Matrix.blockDiagonal' family).det≠0 at det
  rw [entries,Matrix.det_submatrix_equiv_self,factor]; exact det

end ElevenTwenty.GaussianBipartite
#print axioms ElevenTwenty.GaussianBipartite.det_ne_zero
