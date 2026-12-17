import certificates.PoolCorrelation
import certificates.WalshInverse

namespace ElevenTwenty.SlopeWalsh
open SignWick SignAverage Finset PoolVariance
abbrev G := Row 4
noncomputable def hat (f : G → ℝ) (z : G) := eval f z/16

private theorem card : Fintype.card G=16 := by simp [G,Row,ZMod.card]
private theorem symmetry (x y : G) : chi x y=chi y x := by simp [chi,mul_comm]
private theorem addition (x y z : G) : chi (x+y) z=chi x z*chi y z := by
  have rule : ∀ a b : Bit,sign (a+b)=sign a*sign b := by decide
  simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,rule]

theorem inverse (f : G → ℝ) (x : G) : eval (hat f) x=f x := by
  calc
    _ = (16:ℝ)⁻¹*eval (eval f) x := by
      unfold eval; rw [mul_sum]; apply sum_congr rfl; intro z _; unfold hat eval; ring
    _ = _ := by rw [WalshInverse.square_transform]; ring

private theorem adjoint (f g : G → ℝ) :
    (∑ z,eval f z*g z)=∑ x,f x*eval g x := by
  simp only [eval,sum_mul,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro z _; rw [symmetry z x]; ring

theorem parseval (f g : G → ℝ) :
    (∑ z,hat f z*hat g z)=mean (fun x => f x*g x) := by
  calc
    _ = (∑ z,eval f z*hat g z)/16 := by
      rw [div_eq_mul_inv,sum_mul]; apply sum_congr rfl; intro z _; unfold hat; ring
    _ = _ := by rw [adjoint]; simp only [inverse,mean,card,Nat.cast_ofNat]

theorem parity (f g h : G → ℝ) :
    mean (fun s : G × G => f s.1*g s.2*h (s.1+s.2)) =
    ∑ z,hat f z*hat g z*hat h z := by
  have expand (x y : G) : f x*g y*h (x+y)=∑ z,(f x*(chi z x:ℝ))*(g y*(chi z y:ℝ))*hat h z := by
    rw [←inverse h (x+y),eval,mul_sum]
    apply sum_congr rfl; intro z _
    rw [addition,Int.cast_mul,symmetry x z,symmetry y z]; ring
  simp only [mean_prod,expand,mean_sum]
  apply sum_congr rfl; intro z _
  have one (a : G → ℝ) : mean (fun x => a x*(chi z x:ℝ))=hat a z := by
    simp only [hat,mean,eval,card,Nat.cast_ofNat]
  have factor (x y : G) :
      f x*(chi z x:ℝ)*(g y*(chi z y:ℝ))*hat h z=
      (hat h z*(f x*(chi z x:ℝ)))*(g y*(chi z y:ℝ)) := by ring
  simp only [factor,mean_mul,one]
  have swap (x : G) : hat h z*(f x*(chi z x:ℝ))*hat g z=(hat h z*hat g z)*(f x*(chi z x:ℝ)) := by ring
  simp only [swap,mean_mul,one]; ring

theorem norm (h : G → ℝ) (signs : ∀ x,h x^2=1) : (∑ z,hat h z^2)=1 := by
  simp_rw [sq]; rw [parseval]; simpa only [←sq,signs] using (mean_const (X:=G) (1:ℝ))

theorem pair_overlap (f g h : G → ℝ) (signs : ∀ x,h x^2=1) :
    (∑ z,hat f z*hat g z*hat h z)^2 ≤ ∑ z,hat f z^2*hat g z^2 := by
  have norm := norm h signs
  simpa only [mul_pow,norm,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun z => hat f z*hat g z) (hat h)

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.parseval
#print axioms ElevenTwenty.SlopeWalsh.parity
#print axioms ElevenTwenty.SlopeWalsh.pair_overlap
