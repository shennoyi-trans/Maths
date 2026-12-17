import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.PoolVariance
open scoped BigOperators
open Finset
variable {X Y K L : Type} [Fintype X] [Fintype Y]

noncomputable def mean (f : X → ℝ) := (∑ i,f i)/(Fintype.card X:ℝ)
noncomputable def var (f : X → ℝ) := mean (fun x => f x^2)-(mean f)^2

theorem mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a)=a := by
  have nz : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,nz]

theorem mean_add (f g : X → ℝ) : mean (fun x => f x+g x)=mean f+mean g := by
  simp only [mean,sum_add_distrib,add_div]
theorem mean_sub (f g : X → ℝ) : mean (fun x => f x-g x)=mean f-mean g := by
  simp only [mean,sum_sub_distrib,sub_div]
theorem mean_mul (c : ℝ) (f : X → ℝ) : mean (fun x => c*f x)=c*mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]
theorem mean_sum {A : Type} [Fintype A] (f : A → X → ℝ) :
    mean (fun x => ∑ a,f a x)=∑ a,mean (f a) := by
  unfold mean; rw [sum_comm]; simp only [div_eq_mul_inv,sum_mul]
theorem mean_mono {f g : X → ℝ} (h : ∀ x,f x≤g x) : mean f≤mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_prod (f : X × Y → ℝ) :
    mean f=mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul,mul_inv_rev]
  ring

theorem mean_equiv {Z : Type} [Fintype Z] (e : X ≃ Z) (f : Z → ℝ) :
    mean (fun x => f (e x))=mean f := by rw [mean,mean,Equiv.sum_comp e,Fintype.card_congr e]

theorem centered [Nonempty X] (f : X → ℝ) : var f=mean (fun x => (f x-mean f)^2) := by
  have eq (x : X) : (f x-mean f)^2=f x^2-(2*mean f)*f x+(mean f)^2 := by ring
  simp only [eq,mean_add,mean_sub,mean_mul,mean_const,var]
  ring

theorem var_two [Nonempty X] (f g : X → ℝ) :
    var (fun x => f x+g x)≤2*(var f+var g) := by
  simp only [centered,← mean_add,← mean_mul]
  apply mean_mono
  intro x
  rw [mean_add f g]
  nlinarith [sq_nonneg ((f x-mean f)-(g x-mean g))]

theorem var_const [Nonempty X] (c : ℝ) : var (fun _ : X => c)=0 := by simp only [var,mean_const,sub_self]

/-- Both terms retain the conditioning coordinate. -/
theorem total (f : X × Y → ℝ) :
    var f=mean (fun x => var (fun y => f (x,y)))+var (fun x => mean (fun y => f (x,y))) := by
  unfold var
  rw [mean_prod f,mean_prod (fun x => f x^2),mean_sub]
  ring

def Gap (obs : Fin 3 → X → K) := ∀ F : Fin 3 → K → ℝ,
  var (fun x => ∑ i,F i (obs i x))≤2*∑ i,var (fun x => F i (obs i x))

theorem post {obs : Fin 3 → X → K} (h : Gap obs) (g : Fin 3 → K → L) :
    Gap (fun i x => g i (obs i x)) := fun F => h (fun i k => F i (g i k))

theorem pre {Z : Type} [Fintype Z] (e : Z ≃ X) {obs : Fin 3 → X → K} (h : Gap obs) :
    Gap (fun i z => obs i (e z)) := by
  intro F
  have transport (f : X → ℝ) : var (fun z => f (e z))=var f := by
    unfold var; rw [mean_equiv e f,mean_equiv e (fun x => f x^2)]
  rw [transport (fun x => ∑ i,F i (obs i x))]
  have each (i : Fin 3) := transport (fun x => F i (obs i x))
  simpa only [each] using h F

theorem product {u : Fin 3 → X → K} {v : Fin 3 → Y → L} (hu : Gap u) (hv : Gap v) :
    Gap (fun i (z : X × Y) => (u i z.1,v i z.2)) := by
  intro F
  let f (i : Fin 3) (z : X × Y) := F i (u i z.1,v i z.2)
  change var (fun z => ∑ i,f i z)≤2*∑ i,var (f i)
  have inner (x : X) := hv (fun i b => F i (u i x,b))
  have outer := hu (fun i a => mean (fun y => F i (a,v i y)))
  have bound := mean_mono inner
  change mean (fun x => var (fun y => ∑ i,f i (x,y)))≤
    mean (fun x => 2*∑ i,var (fun y => f i (x,y))) at bound
  change var (fun x => ∑ i,mean (fun y => f i (x,y)))≤
    2*∑ i,var (fun x => mean (fun y => f i (x,y))) at outer
  rw [mean_mul,mean_sum] at bound
  simp only [total (fun z => ∑ i,f i z),total (f _),mean_sum,sum_add_distrib]
  linarith only [outer,bound]

end ElevenTwenty.PoolVariance
#print axioms ElevenTwenty.PoolVariance.centered
#print axioms ElevenTwenty.PoolVariance.total
#print axioms ElevenTwenty.PoolVariance.product
