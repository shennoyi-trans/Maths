import certificates.SlopeDerivative

namespace ElevenTwenty.SlopeWalsh
open SignWick SignAverage Finset

def transpose (J : G →+ G) : G →+ G where
  toFun x i := ∑ l,J (unitBit i) l*x l
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]

private theorem coefficient (J : G →+ G) (h : G) (l : Fin 4) :
    J h l=∑ i,h i*J (unitBit i) l := by
  have basis : h=∑ i,if h i=0 then 0 else unitBit i := by
    funext k
    rw [Finset.sum_apply]
    have term (i : Fin 4) :
        (if h i=0 then (0:G) else unitBit i) k=if i=k then h k else 0 := by
      by_cases e : i=k
      · subst i
        rcases (show ∀ b : Bit,b=0 ∨ b=1 by decide) (h k) with hz|hz <;> simp [hz,unitBit]
      · by_cases hz : h i=0
        · simp [e,hz]
        · simp [e,hz,unitBit,Ne.symm e]
    simp only [term,sum_ite_eq',mem_univ,ite_true]
  calc
    _ = J (∑ i,if h i=0 then 0 else unitBit i) l := congrArg (fun v => J v l) basis
    _ = _ := by
      rw [map_sum,Finset.sum_apply]; apply sum_congr rfl; intro i _
      rcases (show ∀ b : Bit,b=0 ∨ b=1 by decide) (h i) with hz|hz <;> simp [hz]

theorem transpose_char (J : G →+ G) (h x : G) : C h (transpose J x)=C (J h) x := by
  unfold C chi
  congr 2
  change (∑ i,h i*∑ l,J (unitBit i) l*x l)=∑ l,J h l*x l
  simp only [coefficient J h,mul_sum,sum_mul,←mul_assoc]
  rw [sum_comm]

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.transpose_char
