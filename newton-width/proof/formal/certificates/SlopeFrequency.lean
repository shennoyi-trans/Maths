import certificates.SlopeWalsh

namespace ElevenTwenty.SlopeWalsh
open Finset PoolVariance

noncomputable def err (a b c : G → ℝ) :=
  (1-mean (fun s : G × G => a s.1*b s.2*c (s.1+s.2)))/2

private theorem local_bound (a b c : G → ℝ) (ha : ∀ x,a x^2=1)
    (hb : ∀ x,b x^2=1) (hc : ∀ x,c x^2=1) :
    3-12*err a b c ≤ ∑ j,(hat a j^2*hat b j^2+hat b j^2*hat c j^2+hat c j^2*hat a j^2) := by
  let v := ∑ j,hat a j*hat b j*hat c j
  have ab : v^2≤_ := pair_overlap a b c hc
  have bc := pair_overlap b c a ha
  have ca := pair_overlap c a b hb
  have e1 (j : G) : hat b j*hat c j*hat a j=hat a j*hat b j*hat c j := by ring
  have e2 (j : G) : hat c j*hat a j*hat b j=hat a j*hat b j*hat c j := by ring
  simp only [e1] at bc; simp only [e2] at ca
  change v^2≤_ at bc ca
  simp only [err,parity,sum_add_distrib]
  change 3-12*((1-v)/2)≤_
  linarith only [ab,bc,ca,sq_nonneg (1-v)]

/-- For every signed parity test there is one frequency on the entire experiment. -/
theorem common_frequency {X K : Type} [Fintype X] [Nonempty X] {obs : Fin 3 → X → K}
    (gap : Gap obs) (F : Fin 3 → K → G → ℝ) (signs : ∀ i k x,F i k x^2=1) :
    let g := fun i x => F i (obs i x)
    let nu := mean (fun x => err (g 0 x) (g 1 x) (g 2 x))
    ∃ j,1-8*nu ≤ (∑ i,mean (fun x => hat (g i x) j^2))/3 := by
  intro g nu
  apply frequency gap (fun i k j => hat (F i k) j^2) nu
    (fun _ _ _ => sq_nonneg _) (fun i k => norm _ (signs i k))
  have row (x : X) := local_bound (g 0 x) (g 1 x) (g 2 x) (signs 0 _ ) (signs 1 _) (signs 2 _)
  have avg := mean_mono row
  simpa only [mean_sub,mean_const,mean_mul,mean_sum] using avg

end ElevenTwenty.SlopeWalsh
#print axioms ElevenTwenty.SlopeWalsh.common_frequency
