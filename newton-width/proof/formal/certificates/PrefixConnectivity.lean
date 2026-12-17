import ElevenTwenty.CutRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.PrefixConnectivity
open Matrix
variable {F : Type} [Field F] {b : ℕ}

def first (j : Fin (b+b)) : Bool := Fin.addCases (fun _ => true) (fun _ => false) j
def firstProjection : (Fin (b+b) → F) →ₗ[F] (Fin (b+b) → F) where
  toFun a j := if first j then a j else 0
  map_add' a c := by funext j; cases h : first j <;> simp [-Fin.natAdd_eq_addNat,h]
  map_smul' d a := by funext j; cases h : first j <;> simp [-Fin.natAdd_eq_addNat,h]

theorem idem (a : Fin (b+b) → F) : firstProjection (firstProjection a)=firstProjection a := by
  funext j; cases h : first j <;> simp [-Fin.natAdd_eq_addNat,firstProjection,h]

private def left (x : Fin b → F) : Fin (b+b) → F := Fin.addCases x (fun _ => 0)
private def right (x : Fin b → F) : Fin (b+b) → F := Fin.addCases (fun _ => 0) x
variable {I : Type} (A : Matrix I (Fin (b+b)) F)

private theorem mul_left (a : Fin b → F) :
    A.mulVec (left a)=(A.submatrix id (Fin.castAdd b)).mulVec a := by
  funext i; simp [-Fin.natAdd_eq_addNat,mulVec,dotProduct,Fin.sum_univ_add,left]
private theorem mul_right (a : Fin b → F) :
    A.mulVec (right a)=(A.submatrix id (Fin.natAdd b)).mulVec a := by
  funext i; simp [-Fin.natAdd_eq_addNat,mulVec,dotProduct,Fin.sum_univ_add,right]

private theorem ranges :
    (A.mulVecLin.comp firstProjection).range=(A.submatrix id (Fin.castAdd b)).mulVecLin.range ∧
    (A.mulVecLin.comp (LinearMap.id-firstProjection)).range=(A.submatrix id (Fin.natAdd b)).mulVecLin.range := by
  have l (a : Fin (b+b) → F) : firstProjection a=left (a ∘ Fin.castAdd b) := by
    funext j; refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [-Fin.natAdd_eq_addNat,first,firstProjection,left]
  have r (a : Fin (b+b) → F) : (LinearMap.id-firstProjection (b:=b) (F:=F) : Module.End F (Fin (b+b) → F)) a=right (a ∘ Fin.natAdd b) := by
    funext j; refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [-Fin.natAdd_eq_addNat,first,firstProjection,right]
  constructor
  · ext v; constructor
    · rintro ⟨a,rfl⟩; exact ⟨_,(mul_left A _).symm.trans (congrArg A.mulVec (l a).symm)⟩
    · rintro ⟨a,rfl⟩; refine ⟨left a,?_⟩
      change A.mulVec (firstProjection (left a))=_; rw [l,mul_left]; simp [-Fin.natAdd_eq_addNat,left,Function.comp_def]
  · ext v; constructor
    · rintro ⟨a,rfl⟩; exact ⟨_,(mul_right A _).symm.trans (congrArg A.mulVec (r a).symm)⟩
    · rintro ⟨a,rfl⟩; refine ⟨right a,?_⟩
      change A.mulVec ((LinearMap.id-firstProjection (b:=b) (F:=F) : Module.End F (Fin (b+b) → F)) (right a))=_; rw [r,mul_right]; simp [-Fin.natAdd_eq_addNat,right,Function.comp_def]

theorem rank : (A.submatrix id (Fin.castAdd b)).rank+(A.submatrix id (Fin.natAdd b)).rank-A.rank =
    Module.finrank F (codeProjectionSyndrome A.mulVecLin firstProjection).range := by
  have h := finrank_partial_syndrome A.mulVecLin firstProjection idem
  rw [(ranges A).1,(ranges A).2] at h; exact h

end ElevenTwenty.PrefixConnectivity
#print axioms ElevenTwenty.PrefixConnectivity.rank
