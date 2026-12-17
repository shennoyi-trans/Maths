import certificates.SlopeError
import certificates.SlopeTranspose

namespace ElevenTwenty.SlopeWalsh
open SignWick PoolVariance Finset

variable {X K : Type} [Fintype X] [Nonempty X]

omit [Nonempty X] in
private theorem asMean (v : Fin 3 → X → ℝ) : roleMean v=mean (fun i => mean (v i)) := by
  unfold roleMean; rw [mean]; norm_num

omit [Nonempty X] in
private theorem exchange (a : G → Fin 3 → X → ℝ) :
    mean (fun h => roleMean (a h))=roleMean (fun i x => mean (fun h => a h i x)) := by
  simp only [asMean]
  rw [commute]
  exact congrArg mean (funext (fun i => commute (fun h x => a h i x)))

noncomputable def residual (A : G →+ G) (f : G → G) (s : G × G) :=
  bad ((f s.1+A s.1)+(f s.2+A s.2))

private theorem collision (J : G →+ G) (f : G → G) (s : G × G) :
    mean (fun h => delta f h (J h) s)=(1/2)*residual (transpose J) f s := by
  have linear : ∀ h, C h (f s.1+f s.2)*C (J h) (s.1+s.2)=
      C h ((f s.1+transpose J s.1)+(f s.2+transpose J s.2)) := by
    intro h
    rw [←transpose_char,map_add,←c_add]
    congr 1
    ac_rfl
  simp only [delta,linear,miss_average,residual]

private theorem anchor (A : G →+ G) (f : G → G) : ∃ c : G,
    mean (fun t => bad ((f t+A t)+c))≤mean (residual A f) := by
  let cost (y : G) := mean (fun t => bad ((f t+A t)+(f y+A y)))
  have avg : mean (residual A f)=mean cost := by
    rw [mean_prod,commute]; rfl
  obtain ⟨y,_,hy⟩ := univ.exists_min_image cost univ_nonempty
  refine ⟨f y+A y,?_⟩
  rw [avg]
  calc
    cost y = mean (fun _ : G => cost y) := (mean_const _).symm
    _ ≤ _ := mean_mono (fun t => hy t (mem_univ t))

omit [Nonempty X] in
private theorem weighted (a : Fin 3 → X → ℝ) (c : ℝ) :
    roleMean (fun i x => c*a i x)=c*roleMean a := by simp only [roleMean,mean_mul,←mul_sum]; ring

theorem slope {obs : Fin 3 → X → K} (gap : Gap obs) (F : Fin 3 → K → G → G)
    (small : 12*errorRate obs F<1/2) :
    ∃ (A : G →+ G) (c : Fin 3 → K → G),
      roleMean (fun i x => mean (fun t => bad ((F i (obs i x) t+A t)+c i (obs i x))))≤
        4*errorRate obs F := by
  classical
  choose j hj using derivative_frequency gap F
  have hh (h k : G) : 4*(nu obs F h+nu obs F k+nu obs F (h+k))<1/2 := by
    linarith only [small,error_cap obs F h,error_cap obs F k,error_cap obs F (h+k)]
  have add := additive F j hj hh
  have zero : j 0=0 := by
    have e := add 0 0
    simpa only [zero_add,ZModModule.add_self] using e
  let J : G →+ G := { toFun := j, map_add' := add, map_zero' := zero }
  let A := transpose J
  have all := mean_mono hj
  change mean (fun h => roleMean (fun i x => mean (delta (F i (obs i x)) h (J h))))≤_ at all
  rw [exchange,mean_mul,error_mean] at all
  have swap (i : Fin 3) (x : X) := commute (fun h s => delta (F i (obs i x)) h (J h) s)
  simp only [swap,collision,mean_mul,weighted] at all
  choose c hc using fun i k => anchor A (F i k)
  refine ⟨A,c,?_⟩
  have cmp := sum_le_sum (s:=univ) (fun i _ => mean_mono (fun x => hc i (obs i x)))
  change roleMean _≤_
  unfold roleMean
  change (1/2)*roleMean (fun i x => mean (residual A (F i (obs i x)))) ≤ _ at all
  unfold roleMean at all
  linarith only [all,cmp]

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.slope
