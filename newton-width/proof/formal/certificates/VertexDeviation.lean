import certificates.VertexParity
import certificates.SlopeError

namespace ElevenTwenty.VertexDeviation
open TorusAdjacency TorusRoleFibers VertexParity SlopeWalsh PoolVariance OuterDeviation Finset
open scoped Classical
variable {x y : ℕ}
local notation "V" => Location (x+1) (y+1)
local notation "D" => Bit × Bit
local notation "W" => Cycles (x+1) (y+1) 4
local notation "P" => PacketSliceWords.Pair

def read (w : W) (z : V) : P := (fun i => (w i).val (0,z),fun i => (w i).val (1,z))

private theorem total (v : V → ℝ) :
    (∑ z,v z)=∑ d : D,∑ z : Slice x y d,v z.val := by
  rw [←Equiv.sum_comp (Equiv.sigmaFiberEquiv (color x y)) v,Fintype.sum_sigma]; rfl

theorem concentration (score : V → P → ℝ) (bound : ∀ z a,|score z a|≤1)
    (center : ∀ z,∑ a,score z a=0) {t : ℝ} (ht : 0<t) :
    chance (fun w : W => t≤∑ z,score z (read w z))≤
      4*Real.exp (-(t^2/(32*Fintype.card V))) := by
  classical
  let E (d : D) (w : W) := t/4≤∑ z : Slice x y d,score z.val (read w z.val)
  have cardD : Fintype.card D=4 := by simp [Fintype.card_prod,ZMod.card]
  have cover (w : W) (h : t≤∑ z,score z (read w z)) : ∃ d,E d w := by
    by_contra! e
    have lt (d : D) : (∑ z : Slice x y d,score z.val (read w z.val))<t/4 := lt_of_not_ge (e d)
    have u := sum_lt_sum_of_nonempty Finset.univ_nonempty (fun d _ => lt d)
    rw [total (fun z => score z (read w z))] at h
    rw [sum_const,card_univ,cardD,nsmul_eq_mul] at u; linarith
  apply (union _ E cover).trans
  have tail (d : D) : chance (E d)≤Real.exp (-(t^2/(32*Fintype.card V))) := by
    by_cases ne : Nonempty (Slice x y d)
    · let _ := ne
      have est := iid_tail x y d (fun z a => score z.val a) (fun z => bound z.val)
        (fun z => center z.val) (t:=t/4) (by positivity)
      apply est.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have size : (Fintype.card (Slice x y d):ℝ)≤Fintype.card V := by
        exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hp : (0:ℝ)<Fintype.card (Slice x y d) := by exact_mod_cast Fintype.card_pos
      have hv := hp.trans_le size
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr size)]
    · let _ : IsEmpty (Slice x y d) := not_nonempty_iff.mp ne
      have no (w : W) : ¬E d w := by simp [E,not_le,ht]
      simp only [chance_eq,no,mark,ite_false,sum_const_zero,zero_div,Real.exp_nonneg]
  simpa only [sum_const,card_univ,cardD,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum (s:=univ) (fun d _ => tail d)

private theorem bad_range (q : G) : 0≤bad q ∧ bad q≤1 := by unfold bad; split <;> norm_num

theorem sampled {K : Type} (obs : Fin 3 → V → K) (F : Fin 3 → K → G → G) :
    chance (fun w : W => (Fintype.card V:ℝ)*(1/2048)≤
      (Fintype.card V:ℝ)*errorRate obs F-∑ z,bad (violation obs F z (read w z))) ≤
      4*Real.exp (-(Fintype.card V:ℝ)/(32*2048^2)) := by
  let f (z : V) (p : P) := bad (violation obs F z p)
  let sc (z : V) (p : P) := mean (f z)-f z p
  have rng (z : V) (p : P) := bad_range (violation obs F z p)
  change ∀ z p,0≤f z p ∧ f z p≤1 at rng
  have bounds (z : V) (p : P) : |sc z p|≤1 := by
    have lo := mean_mono (fun a => (rng z a).1)
    have hi := mean_mono (fun a => (rng z a).2)
    simp only [mean_const] at lo hi
    rw [abs_le]; unfold sc; constructor <;> linarith [(rng z p).1,(rng z p).2]
  have center (z : V) : ∑ p,sc z p=0 := by simp [sc,mean,sum_sub_distrib]; ring
  have card : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : (Fintype.card V:ℝ)*errorRate obs F=∑ z,mean (f z) := by
    change (Fintype.card V:ℝ)*((∑ z,mean (f z))/(Fintype.card V:ℝ))=_
    field_simp
  rw [eq]
  have e := concentration sc bounds center (t:=(Fintype.card V:ℝ)*(1/2048)) (by positivity)
  have rate : -(((Fintype.card V:ℝ)*(1/2048))^2/(32*Fintype.card V))=
      -(Fintype.card V:ℝ)/(32*2048^2) := by field_simp
  simpa only [rate,sc,sum_sub_distrib] using e

end ElevenTwenty.VertexDeviation
#print axioms ElevenTwenty.VertexDeviation.concentration
#print axioms ElevenTwenty.VertexDeviation.sampled
