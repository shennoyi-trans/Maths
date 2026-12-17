import certificates.CorrectedRole
import certificates.PoolVariance
import certificates.OuterDeviation

namespace ElevenTwenty.ZeroModeWeight
open PacketSliceWords WeightedPascal CorrectedRole TorusAdjacency TorusRoleFibers PoolVariance OuterDeviation Finset
open scoped Classical

def weight (q _ : Symbol) : ℕ := if q=0 then 16 else 15
private theorem slot (b v : Symbol) : (∑ s : Symbol,weight (b+s) (v+s))=241 := by
  have r := Equiv.sum_comp (Equiv.addLeft b) (fun q => weight q 0)
  have eq (q : Symbol) : weight q 0=15+(if q=0 then 1 else 0) := by
    by_cases h : q=0 <;> simp [weight,h]
  change (∑ s : Symbol,weight (b+s) 0)=_
  change (∑ s,weight (b+s) 0)=∑ s,weight s 0 at r
  rw [r]; simp [eq,sum_add_distrib,Symbol,ZMod.card]

variable {P : Type} [Fintype P] {n : ℕ}
def zcount (a : P → Word n) := (univ.filter (fun s : P × Fin n => mode (a s.1) s.2=0)).card
private theorem actual (a : P → Word n) :
    (moment (fun _ _ s => s) weight a:ℝ)=15^Fintype.card (P × Fin n)*(16/15:ℝ)^zcount a := by
  let S := P × Fin n
  have eq (s : S) : (weight (mode (a s.1) s.2) (mode (a s.1) s.2):ℝ)=
    15*(if mode (a s.1) s.2=0 then (16/15) else 1) := by
    by_cases h : mode (a s.1) s.2=0 <;> norm_num [weight,h]
  unfold moment
  rw [←Fintype.prod_prod_type (fun s : S => weight (mode (a s.1) s.2) (mode (a s.1) s.2))]
  push_cast
  simp only [eq,prod_mul_distrib,prod_const,card_univ,←prod_filter,zcount]

private theorem ratio : 7680*Real.log (241/240)-512*Real.log (16/15)≤ -Real.log 2 := by
  have base : (241/240:ℝ)^15/(16/15)≤511/512 := by norm_num
  have h := Real.log_le_log (by positivity) base
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
  have b := one_add_mul_le_pow (a:= (1/511:ℝ)) (by norm_num) (512:ℕ)
  have le : (2:ℝ)≤(512/511:ℝ)^512 := by
    calc
      _ ≤ 1+512*(1/511:ℝ) := by norm_num
      _ ≤ _ := by convert b using 1; norm_num
  have l := Real.log_le_log (by norm_num) le
  rw [Real.log_pow,show (512/511:ℝ)=(511/512:ℝ)⁻¹ by norm_num,Real.log_inv] at l
  linarith only [l,h]

theorem physical {x y : ℕ} (e : Location x y ≃ P × Fin n) (r : Fin 3) :
    let N := Fintype.card (P × Fin n)
    chance (fun a => N≤15*zcount (CorrectedRole.blocks e (readRole x y 4 r a)))≤
    (2:ℝ)^(4*(orbitCount x y r-1))*Real.exp (-(Real.log 2*N/7680)) := by
  intro N
  let Y (w : Cycles x y 4) := CorrectedRole.blocks e (readRole x y 4 r w)
  let D : ℝ := (2:ℝ)^(4*(orbitCount x y r-1))
  have hp := CorrectedRole.physical e r (fun _ _ s => s) weight (fun _ _ => 241)
    (fun _ _ b v => (slot b v).le)
  have count : Nat.card (P → Word n) = 16^N := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun]
    simp only [Symbol,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,N,Fintype.card_prod]
    rw [show (16:ℕ)=2^4 by decide,←pow_mul]; congr 1; ring
  have slots : (∏ _ : P,∏ _ : Fin n,241) = 241^N := by
    simp [N,Fintype.card_prod,←pow_mul,Nat.mul_comm]
  rw [slots,count,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,←div_pow] at hp
  rw [Nat.card_eq_fintype_card] at hp
  change mean (fun w => (moment (fun _ _ s => s) weight (Y w):ℝ))≤D*(241/16)^N at hp
  have cutoff := Real.exp_pos (Real.log (16/15)*(N:ℝ)/15)
  let T := Real.exp (Real.log (16/15)*(N:ℝ)/15)
  have point (w : Cycles x y 4) : T*mark (N≤15*zcount (Y w))≤(16/15:ℝ)^zcount (Y w) := by
    by_cases h : N≤15*zcount (Y w)
    · simp only [mark,h,ite_true,mul_one,T]
      rw [←Real.exp_log (by positivity : 0<(16/15:ℝ)^zcount (Y w)),Real.log_pow,Real.exp_le_exp]
      have eq : (N:ℝ)≤15*(zcount (Y w):ℝ) := by exact_mod_cast h
      nlinarith only [mul_le_mul_of_nonneg_left eq (Real.log_nonneg (by norm_num : (1:ℝ)≤16/15))]
    · simp [mark,h]; positivity
  have compare := mean_mono point
  rw [mean_mul] at compare
  simp only [actual,mean_mul] at hp
  change (15:ℝ)^N*mean (fun w => (16/15:ℝ)^zcount (Y w))≤_ at hp
  have h := (mul_le_mul_of_nonneg_left compare (by positivity : 0≤(15:ℝ)^N)).trans hp
  have eq : (241/16:ℝ)^N=15^N*Real.exp ((N:ℝ)*Real.log (241/240)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num),←mul_pow]; norm_num
  rw [eq,mul_left_comm D] at h
  have d := le_of_mul_le_mul_left h (by positivity : 0<(15:ℝ)^N)
  rw [chance_eq,Nat.card_eq_fintype_card]
  change mean (fun w => mark (N≤15*zcount (Y w)))≤_
  apply (le_of_mul_le_mul_left · cutoff)
  apply d.trans
  rw [mul_left_comm _ D,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg N : (0:ℝ)≤N)]

end ElevenTwenty.ZeroModeWeight
#print axioms ElevenTwenty.ZeroModeWeight.physical
