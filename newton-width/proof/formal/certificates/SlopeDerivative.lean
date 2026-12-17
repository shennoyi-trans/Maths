import certificates.SlopeFrequency

namespace ElevenTwenty.SlopeWalsh
open SignWick SignAverage PoolVariance Finset

noncomputable def C (h x : G) : ℝ := chi h x
theorem c_sym (h x : G) : C h x=C x h := by simp [C,chi,mul_comm]
theorem c_add (h x y : G) : C h (x+y)=C h x*C h y := by
  have rule : ∀ a b : Bit,sign (a+b)=sign a*sign b := by decide
  simp only [C,chi,Pi.add_apply,mul_add,sum_add_distrib,rule,Int.cast_mul]
theorem c_add' (h j x : G) : C (h+j) x=C h x*C j x := by rw [c_sym,c_add,c_sym x h,c_sym x j]
theorem c_sign (h x : G) : C h x=1 ∨ C h x= -1 := by unfold C chi sign; split <;> simp
theorem c_sq (h x : G) : C h x^2=1 := by rcases c_sign h x with e|e <;> rw [e] <;> norm_num

noncomputable def miss (a : ℝ) := (1-a)/2
noncomputable def delta (F : G → G) (h j : G) (s : G × G) :=
  miss (C h (F s.1+F s.2)*C j (s.1+s.2))

theorem derivative (F : G → G) (h j : G) :
    mean (delta F h j)=(1-hat (fun x => C h (F x)) j^2)/2 := by
  let d := fun x => C h (F x)*C j x
  have m : mean d=hat (fun x => C h (F x)) j := by
    simp only [mean,d,C,hat,eval,show Fintype.card G=16 by simp [G,Row,ZMod.card],Nat.cast_ofNat]
  have prod (s : G × G) : C h (F s.1+F s.2)*C j (s.1+s.2)=d s.1*d s.2 := by
    simp only [c_add,d]; ring
  have avg : mean (fun s : G × G => d s.1*d s.2)=mean d^2 := by
    rw [mean_prod]; simp only [mean_mul]
    have flip (x : G) : d x*mean d=mean d*d x := mul_comm _ _
    simp only [flip,mean_mul,sq]
  have normalize : delta F h j=fun s => (2:ℝ)⁻¹*(1-d s.1*d s.2) := by
    funext s; simp only [delta,miss,prod,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]
  rw [normalize,mean_mul,mean_sub,mean_const,avg,m]
  ring

variable {X K : Type} [Fintype X] [Nonempty X] {obs : Fin 3 → X → K}
noncomputable def roleMean (v : Fin 3 → X → ℝ) := (∑ i,mean (v i))/3
noncomputable def nu (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) (h : G) :=
  mean (fun x => err (fun t => C h (F 0 (obs 0 x) t)) (fun t => C h (F 1 (obs 1 x) t))
    (fun t => C h (F 2 (obs 2 x) t)))

theorem derivative_frequency (gap : Gap obs) (F : Fin 3 → K → G → G) (h : G) :
    ∃ j,roleMean (fun i x => mean (delta (F i (obs i x)) h j)) ≤ 4*nu obs F h := by
  obtain ⟨j,hj⟩ := common_frequency gap (fun i k t => C h (F i k t)) (fun _ _ _ => c_sq _ _)
  refine ⟨j,?_⟩
  change 1-8*nu obs F h ≤ (∑ i,mean (fun x => hat (fun t => C h (F i (obs i x) t)) j^2))/3 at hj
  have linear (z : ℝ) : (1-z)/2=(1/2:ℝ) - (1/2:ℝ)*z := by ring
  simp only [roleMean,derivative,linear,mean_sub,mean_const,mean_mul,sum_sub_distrib,
    ← mul_sum,Fin.sum_univ_three] at hj ⊢
  linarith only [hj]

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.derivative
#print axioms ElevenTwenty.SlopeWalsh.derivative_frequency
