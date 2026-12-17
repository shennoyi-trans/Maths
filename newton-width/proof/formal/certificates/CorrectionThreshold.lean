import certificates.CorrectionMargin

namespace ElevenTwenty.CorrectionThreshold
open Real CorrectionMargin

/-- Simultaneous threshold for the Markov comparison on three possibly dependent
    roles. The integer d pays their combined physical density in bits. -/
theorem compare (marked : Bool) {m t j d : ℕ} (err : 80*t≤m) (support : 13*m≤30*j)
    (density : 512*d≤m) :
    let a : ℝ := if marked then 13239/8960 else 1829/2560
    exp (log 2*(m:ℝ)/32)^3*((1039:ℝ)^m*(2^d*a^m)) ≤
      1024^(m-t)*(if marked then 4^j else 1) := by
  intro a
  have ht : t≤m := by omega
  have et : 80*(t:ℝ)≤m := by exact_mod_cast err
  have sj : 13*(m:ℝ)≤30*j := by exact_mod_cast support
  have dc : 512*(d:ℝ)≤m := by exact_mod_cast density
  obtain ⟨one,two⟩ := exponents (Nat.cast_nonneg m) et sj
  have lg := (log_pos (by norm_num : (1:ℝ)<2)).le
  rw [log_div (by norm_num) (by norm_num)] at one two
  have ten : log 1024=10*log 2 := by rw [show (1024:ℝ)=2^10 by norm_num,log_pow]; norm_num
  have twice : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  rw [ten] at one two
  have positive : 0<a := by dsimp [a]; cases marked <;> norm_num
  have left : 0<exp (log 2*(m:ℝ)/32)^3*((1039:ℝ)^m*(2^d*a^m)) := by positivity
  have right : 0<(1024:ℝ)^(m-t)*(if marked then 4^j else 1) := by cases marked <;> simp
  apply (log_le_log_iff left right).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_mul (by positivity) (by cases marked <;> simp),
    log_pow,ten,Nat.cast_sub ht]
  cases marked <;> simp only [a,Bool.false_eq_true,ite_false,ite_true,log_one,add_zero,
    log_pow,twice,Nat.cast_ofNat] <;>
    nlinarith only [one,two,mul_le_mul_of_nonneg_right dc lg,
      mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) lg]

end ElevenTwenty.CorrectionThreshold
#print axioms ElevenTwenty.CorrectionThreshold.compare
