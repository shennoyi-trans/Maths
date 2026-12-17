import certificates.GaussianMinor

namespace ElevenTwenty.GaussianSubsetShear
open SignWick Finset
variable {I J : Type} [DecidableEq I]

/-- Multiplication of a squarefree coefficient vector by 1+c*x_i*x_j. -/
def step (i j : I) (c : Bit) (v : Finset I → Bit) (s : Finset I) : Bit :=
  v s + if i∈s ∧ j∈s then c*v ((s.erase i).erase j) else 0

theorem twice (i j : I) (c : Bit) : Function.Involutive (step i j c) := by
  intro v; funext s
  by_cases h : i∈s ∧ j∈s
  · have erased : ¬(i∈(s.erase i).erase j ∧ j∈(s.erase i).erase j) := by simp
    simp only [step,h,erased,ite_false,add_zero,add_assoc,ZModModule.add_self]
  · simp [step,h]

def rows (i j : I) (c : Bit) (A : Matrix (Finset I) J Bit) : Matrix (Finset I) J Bit :=
  fun s t => step i j c (fun x => A x t) s

theorem action [Fintype J] (i j : I) (c : Bit) (A : Matrix (Finset I) J Bit) (v : J → Bit) :
    (rows i j c A).mulVec v = step i j c (A.mulVec v) := by
  funext s
  by_cases h : i∈s ∧ j∈s
  · simp [rows,step,h,Matrix.mulVec,dotProduct,add_mul,sum_add_distrib,
      mul_assoc,mul_sum]
  · simp [rows,step,h,Matrix.mulVec,dotProduct]

/-- Local pair factors preserve nonsingularity on the original subset rows. -/
theorem det_ne_zero [Fintype I] (i j : I) (c : Bit) (A : Matrix (Finset I) (Finset I) Bit) :
    (rows i j c A).det≠0 ↔ A.det≠0 := by
  classical
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit,
    ←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := hs (step i j c y)
    rw [action] at hx
    exact ⟨x,(twice i j c).injective hx⟩
  · intro hs y
    obtain ⟨x,hx⟩ := hs (step i j c y)
    exact ⟨x,(action i j c A x).trans ((congrArg (step i j c) hx).trans (twice i j c y))⟩

end ElevenTwenty.GaussianSubsetShear
#print axioms ElevenTwenty.GaussianSubsetShear.twice
#print axioms ElevenTwenty.GaussianSubsetShear.det_ne_zero
