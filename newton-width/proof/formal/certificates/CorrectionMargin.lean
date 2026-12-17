import certificates.CorrectionPrices
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ElevenTwenty.CorrectionMargin
open Finset PoolVariance Real
variable {I : Type} [Fintype I] [Nonempty I]

theorem averaged (a : I → ℝ) (nonneg : ∀ i,0≤a i) {b : ℝ} (pos : 0<b) (h : mean a≤b) :
    (∏ i,a i)≤b^Fintype.card I := by
  have slot (i : I) : a i ≤ b*exp (a i/b-1) := by
    have p := Real.add_one_le_exp (a i/b-1)
    have eq : b*(a i/b)=a i := by field_simp
    linarith only [mul_le_mul_of_nonneg_left p pos.le,eq]
  have product := prod_le_prod₀ (s:=univ) (fun i _ => nonneg i) (fun i _ => slot i)
  simp only [prod_mul_distrib,prod_const,card_univ,←Real.exp_sum] at product
  have size : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have ha := (div_le_iff₀ size).mp h
  have power : ∑ i,(a i/b-1)≤0 := by
    simp only [sum_sub_distrib,div_eq_mul_inv,←sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [←div_eq_mul_inv,sub_nonpos,div_le_iff₀ pos]; linarith only [ha]
  exact product.trans (mul_le_of_le_one_right (pow_nonneg pos.le _) (Real.exp_le_one_iff.mpr power))

theorem ordinary (d : I → ℝ) (hd : ∀ i,0≤d i) (err : mean d≤389/2560) :
    (∏ i,(9/16+d i))≤(1829/2560:ℝ)^Fintype.card I := by
  apply averaged _ (fun i => by linarith only [hd i]) (by norm_num)
  rw [mean_add,mean_const]; linarith only [err]

theorem marked (d : I → ℝ) (hd : ∀ i,0≤d i) (err : mean d≤389/2560) :
    (∏ i,(1+(22/7)*d i))≤(13239/8960:ℝ)^Fintype.card I := by
  apply averaged _ (fun i => by linarith only [hd i]) (by norm_num)
  rw [mean_add,mean_const,mean_mul]; linarith only [err]

theorem rational_margins :
    (1039/1024:ℝ)^40≤2 ∧ 4*(1829/2560:ℝ)^5≤1 ∧ (13239/8960:ℝ)^5≤8 := by
  norm_num

theorem logs : 40*log (1039/1024)≤log 2 ∧
    5*log (1829/2560)≤ -2*log 2 ∧ 5*log (13239/8960)≤3*log 2 := by
  obtain ⟨p,a,b⟩ := rational_margins
  have price := log_le_log (by positivity) p
  have normal := log_le_log (by positivity) a
  have marked := log_le_log (by positivity) b
  rw [log_pow] at price
  rw [log_mul (by norm_num) (by positivity),log_pow,log_one,show (4:ℝ)=2^2 by norm_num,log_pow] at normal
  rw [log_pow,show (8:ℝ)=2^3 by norm_num,log_pow] at marked
  exact ⟨by exact_mod_cast price,by linarith only [normal],by exact_mod_cast marked⟩

/-- Natural logs of the normalized moment/witness ratios before paying the marginal
    role density. The same global correction count appears in both branches. -/
theorem exponents {m t j : ℝ} (hm : 0≤m) (err : 80*t≤m) (quota : 13*m≤30*j) :
    m*log (1039/1024)+10*t*log 2+m*log (1829/2560)≤ -(m/4)*log 2 ∧
    m*log (1039/1024)+10*t*log 2+m*log (13239/8960)-2*j*log 2≤ -(7*m/60)*log 2 := by
  obtain ⟨p,a,b⟩ := logs
  have pos := (log_pos (by norm_num : (1:ℝ)<2)).le
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left p hm,mul_le_mul_of_nonneg_left a hm,
    mul_le_mul_of_nonneg_left b hm,mul_le_mul_of_nonneg_right err pos,mul_le_mul_of_nonneg_right quota pos]

end ElevenTwenty.CorrectionMargin
#print axioms ElevenTwenty.CorrectionMargin.ordinary
#print axioms ElevenTwenty.CorrectionMargin.marked
#print axioms ElevenTwenty.CorrectionMargin.rational_margins
#print axioms ElevenTwenty.CorrectionMargin.exponents
