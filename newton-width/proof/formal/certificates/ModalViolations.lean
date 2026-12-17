import certificates.VertexLift
import certificates.SlopeError

namespace ElevenTwenty.ModalViolations
open TorusAdjacency TorusRoleFibers SignWick SlopeWalsh PoolVariance Finset

variable {x y : ℕ}
local notation "V" => Location x y
local notation "W" => Cycles x y 4
def symb (w : W) (r : Fin 3) (z : V) : G := fun i => (w i).val (r,z)

theorem parity (w : W) (z : V) : symb w 0 z+symb w 1 z=symb w 2 z := by
  funext i
  exact CharTwo.add_eq_zero.mp (VertexLift.left_zero (TorusWindow.shifts x y) (w i) z)

noncomputable def errors {K : Type} (obs : Fin 3 → V → K) (F : K → G → G) (w u : W) :=
  ∑ z,∑ r,bad (F (obs r z) (symb w r z)+symb u r z)

theorem covers {K : Type} (obs : Fin 3 → V → K) (F : K → G → G) (w u : W) :
    (∑ z,bad (violation obs (fun _ => F) z (symb w 0 z,symb w 1 z)))≤errors obs F w u := by
  apply sum_le_sum; intro z _
  let d (r : Fin 3) := F (obs r z) (symb w r z)+symb u r z
  have e : violation obs (fun _ => F) z (symb w 0 z,symb w 1 z)=d 0+d 1+d 2 := by
    unfold violation d
    rw [parity w]
    have p : symb u 0 z+symb u 1 z+symb u 2 z=0 := by rw [parity,ZModModule.add_self]
    calc
      _ = _ + (symb u 0 z+symb u 1 z+symb u 2 z) := (add_zero _).symm.trans (congrArg (_ + ·) p.symm)
      _ = _ := by dsimp only; ac_rfl
  rw [e]
  change bad (d 0+d 1+d 2)≤∑ i,bad (d i)
  by_cases zero : ∀ i,d i=0
  · simp only [zero,zero_add,bad,ite_true,sum_const_zero,le_refl]
  · obtain ⟨j,hj⟩ := not_forall.mp zero
    have pos (i : Fin 3) (_ : i∈univ) : 0≤bad (d i) := by unfold bad; split <;> norm_num
    have h := single_le_sum pos (mem_univ j)
    simp only [bad,ite_eq_right hj] at h
    exact (show bad _≤1 by unfold bad; split <;> norm_num).trans h

end ElevenTwenty.ModalViolations
#print axioms ElevenTwenty.ModalViolations.covers
