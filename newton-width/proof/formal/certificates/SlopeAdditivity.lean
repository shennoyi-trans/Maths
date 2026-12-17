import certificates.SlopeDerivative

namespace ElevenTwenty.SlopeWalsh
open SignWick SignAverage PoolVariance Finset

theorem mean_miss {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    mean (fun x => miss (f x))=miss (mean f) := by
  have rule (c : ℝ) : miss c=1/2-(1/2)*c := by unfold miss; ring
  simp only [rule,mean_sub,mean_const,mean_mul]

theorem char_average (x : G) : mean (fun h => C h x) = if x=0 then 1 else 0 := by
  unfold mean C
  rw [←Int.cast_sum,char_sum]
  by_cases z : x=0 <;> simp [z,G,Row,ZMod.card]

theorem balanced_difference (h : G) (hh : h≠0) :
    mean (fun s : G × G => miss (C h (s.1+s.2)))=1/2 := by
  have m : mean (C h)=0 := by
    have q : C h=fun x => C x h := funext (c_sym h)
    rw [q,char_average,ite_eq_right hh]
  rw [mean_miss,mean_prod]
  simp only [c_add,mean_mul,m,mul_zero,mean_const,miss,sub_zero]

private theorem product_sign {a b : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

private theorem tri (a b c : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    miss (a*b*c)≤miss a+miss b+miss c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num [miss]

theorem three_errors (F : G → G) (h k p q r : G) (s : G × G) :
    miss (C (p+q+r) (s.1+s.2))≤delta F h p s+delta F k q s+delta F (h+k) r s := by
  let e (j i : G) := C j (F s.1+F s.2)*C i (s.1+s.2)
  have signs (j i : G) := product_sign (c_sign j (F s.1+F s.2)) (c_sign i (s.1+s.2))
  have eq : e h p*e k q*e (h+k) r=C (p+q+r) (s.1+s.2) := by
    simp only [e,c_add']
    have factor (a b c d f : ℝ) : a*b*(c*d)*(a*c*f)=a^2*c^2*(b*d*f) := by ring
    rw [factor,c_sq,c_sq,one_mul,one_mul]
  have check := tri (e h p) (e k q) (e (h+k) r) (signs h p) (signs k q) (signs (h+k) r)
  rw [eq] at check
  exact check

variable {X K : Type} [Fintype X] [Nonempty X] {obs : Fin 3 → X → K}
theorem additive (F : Fin 3 → K → G → G) (j : G → G)
    (good : ∀ h,roleMean (fun i x => mean (delta (F i (obs i x)) h (j h)))≤4*nu obs F h)
    (small : ∀ h k,4*(nu obs F h+nu obs F k+nu obs F (h+k))<1/2) :
    ∀ h k,j (h+k)=j h+j k := by
  intro h k
  by_contra ne
  have nonzero : j h+j k+j (h+k)≠0 := by
    intro z
    apply ne
    have zz := congrArg (fun a => a+j (h+k)) z
    simpa only [add_assoc,ZModModule.add_self,add_zero,zero_add] using zz.symm
  have bound (i : Fin 3) (x : X) :=
    mean_mono (three_errors (F i (obs i x)) h k (j h) (j k) (j (h+k)))
  simp only [balanced_difference _ nonzero,mean_add] at bound
  have each (i : Fin 3) := mean_mono (bound i)
  simp only [mean_const,mean_add] at each
  have all := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,Fin.sum_univ_three] at all
  have g0 := good h; have g1 := good k; have g2 := good (h+k)
  simp only [roleMean,Fin.sum_univ_three] at g0 g1 g2
  linarith only [all,g0,g1,g2,small h k]

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.balanced_difference
#print axioms ElevenTwenty.SlopeWalsh.additive
