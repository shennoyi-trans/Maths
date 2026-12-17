import certificates.SlopeAdditivity

namespace ElevenTwenty.SlopeWalsh
open SignWick PoolVariance Finset

variable {X Y : Type} [Fintype X] [Fintype Y]
theorem commute (f : X → Y → ℝ) :
    mean (fun x => mean (f x))=mean (fun y => mean (fun x => f x y)) := by
  unfold mean
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm]; ring

noncomputable def bad (v : G) : ℝ := if v=0 then 0 else 1
theorem miss_le (h x : G) : miss (C h x)≤bad x := by
  by_cases e : x=0
  · subst x; simp [miss,C,SignAverage.chi,SignAverage.sign,bad]
  · rcases c_sign h x with hz|hz <;> rw [hz] <;> simp [bad,e,miss]

theorem miss_average (v : G) : mean (fun h => miss (C h v))=(1/2)*bad v := by
  rw [mean_miss,char_average]; by_cases h : v=0 <;> simp [h,miss,bad]

variable {K : Type} [Nonempty X]
def violation (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) (x : X) (s : G × G) :=
  F 0 (obs 0 x) s.1+F 1 (obs 1 x) s.2+F 2 (obs 2 x) (s.1+s.2)
noncomputable def errorRate (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) :=
  mean (fun x => mean (fun s => bad (violation obs F x s)))

theorem projected (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) (h : G) :
    nu obs F h=mean (fun x => mean (fun s => miss (C h (violation obs F x s)))) := by
  simp only [mean_miss,nu,err,violation,c_add]
  exact mean_miss _

theorem error_cap (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) (h : G) :
    nu obs F h≤errorRate obs F := by
  rw [projected]; exact mean_mono (fun x => mean_mono (fun s => miss_le h (violation obs F x s)))

theorem error_mean (obs : Fin 3 → X → K) (F : Fin 3 → K → G → G) :
    mean (nu obs F)=(1/2)*errorRate obs F := by
  have e : nu obs F=fun h => mean (fun x => mean (fun s => miss (C h (violation obs F x s)))) :=
    funext (projected obs F)
  rw [e,commute]
  have swap (x : X) := commute (fun h s => miss (C h (violation obs F x s)))
  simp only [swap,miss_average,mean_mul,errorRate]

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.projected
#print axioms ElevenTwenty.SlopeWalsh.error_cap
#print axioms ElevenTwenty.SlopeWalsh.error_mean
