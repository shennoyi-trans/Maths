import certificates.PoolVariance

namespace ElevenTwenty.PoolVariance
open Finset
variable {X K : Type} [Fintype X] {obs : Fin 3 → X → K}

/-- Cross-role agreement controls the square of the global mean at a single frequency. -/
theorem correlation (h : Gap obs) (F : Fin 3 → K → ℝ) :
    let g := fun i x => F i (obs i x)
    let a := g 0; let b := g 1; let c := g 2
    2*mean (fun x => a x*b x+b x*c x+c x*a x) ≤
      mean (fun x => a x^2+b x^2+c x^2)+3*((mean a+mean b+mean c)/3)^2 := by
  intro g a b c
  have bound := h F
  simp only [Fin.sum_univ_three] at bound
  change var (fun x => a x+b x+c x)≤2*(var a+var b+var c) at bound
  have expand (x y z : ℝ) : (x+y+z)^2=x^2+y^2+z^2+2*(x*y+y*z+z*x) := by ring
  simp only [var,expand,mean_add,mean_mul] at bound
  simp only [mean_add]
  nlinarith only [bound,sq_nonneg (mean a-mean b),sq_nonneg (mean b-mean c),
    sq_nonneg (mean c-mean a)]

variable {J : Type} [Fintype J] [Nonempty J] [Nonempty X]

/-- A single frequency works on the root average whenever the three local overlap
    sums are large. The normalization and overlap hypotheses hold for squared Walsh scores. -/
theorem frequency (h : Gap obs) (F : Fin 3 → K → J → ℝ) (eps : ℝ)
    (pos : ∀ i k j,0≤F i k j) (mass : ∀ i k,∑ j,F i k j=1)
    (overlap : let g := fun i x j => F i (obs i x) j
      3-12*eps ≤ ∑ j,mean (fun x => g 0 x j*g 1 x j+g 1 x j*g 2 x j+g 2 x j*g 0 x j)) :
    ∃ j,1-8*eps≤(∑ i,mean (fun x => F i (obs i x) j))/3 := by
  classical
  let g := fun i (x : X) j => F i (obs i x) j
  let mu := fun j => (∑ i,mean (fun x => g i x j))/3
  have mu_pos (j : J) : 0≤mu j := by
    apply div_nonneg _ (by norm_num)
    apply sum_nonneg; intro i _
    exact div_nonneg (sum_nonneg (fun x _ => pos i _ j)) (Nat.cast_nonneg _)
  have mass' (i : Fin 3) (x : X) : ∑ j,g i x j=1 := mass i _
  have mu_mass : ∑ j,mu j=1 := by
    simp only [mu,div_eq_mul_inv,←sum_mul]
    rw [sum_comm]; simp only [←mean_sum,mass',mean_const,Fin.sum_univ_three]; norm_num
  have upper (i : Fin 3) (x : X) (j : J) : g i x j≤1 := by
    rw [←mass' i x]
    exact single_le_sum (fun t _ => pos i _ t) (mem_univ j)
  have squares (i : Fin 3) : (∑ j,mean (fun x => g i x j^2))≤1 := by
    rw [←mean_sum,←mean_const (X:=X) 1]
    apply mean_mono; intro x; rw [←mass' i x]
    exact sum_le_sum (fun j _ => by nlinarith [mul_nonneg (pos i (obs i x) j) (sub_nonneg.mpr (upper i x j))])
  have per (j : J) := correlation h (fun i k => F i k j)
  change ∀ j,2*mean (fun x => g 0 x j*g 1 x j+g 1 x j*g 2 x j+g 2 x j*g 0 x j) ≤
    mean (fun x => g 0 x j^2+g 1 x j^2+g 2 x j^2)+
    3*((mean (fun x => g 0 x j)+mean (fun x => g 1 x j)+mean (fun x => g 2 x j))/3)^2 at per
  have aggregate := sum_le_sum (s:=univ) (fun j _ => per j)
  have express (j : J) : (mean (fun x => g 0 x j)+mean (fun x => g 1 x j)+mean (fun x => g 2 x j))/3=mu j := by
    simp only [mu,Fin.sum_univ_three]
  simp only [express,mean_add,sum_add_distrib,← mul_sum] at aggregate
  change 3-12*eps ≤ ∑ j,mean (fun x => g 0 x j*g 1 x j+g 1 x j*g 2 x j+g 2 x j*g 0 x j) at overlap
  simp only [mean_add,sum_add_distrib] at overlap
  obtain ⟨j,_,hj⟩ := univ.exists_max_image mu univ_nonempty
  refine ⟨j,?_⟩
  have maxBound : (∑ k,mu k^2) ≤ mu j := calc
    _ ≤ ∑ k,mu k*mu j := sum_le_sum (fun k _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hj k (mem_univ k)) (mu_pos k))
    _ = _ := by rw [←sum_mul,mu_mass,one_mul]
  change 1-8*eps≤mu j
  linarith only [aggregate,overlap,squares 0,squares 1,squares 2,maxBound]

end ElevenTwenty.PoolVariance
#print axioms ElevenTwenty.PoolVariance.correlation
#print axioms ElevenTwenty.PoolVariance.frequency
