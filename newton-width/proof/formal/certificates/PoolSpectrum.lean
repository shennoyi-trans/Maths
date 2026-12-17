import certificates.PoolCoordinates
import certificates.PoolEven
import certificates.PoolOdd

namespace ElevenTwenty.PoolSpectrum
open PoolVariance PoolCoordinates BinaryLabelBasis RootDigits
open Finset
local instance words : Fintype W := Fintype.ofEquiv Label RepairedForms.toWord
attribute [local irreducible] Gap

theorem bool_variance (g : Bool → ℝ) : var g=((g true-g false)/2)^2 := by
  simp [var,mean]
  ring

def read (k : W × W) (t : Bool) := (k,if k.2=0 then t else false)
abbrev Obs := (W × W) × Bool
noncomputable def diff (F : Fin 3 → Obs → ℝ) (r : Fin 3) (u : W) :=
  (F r ((u,0),true)-F r ((u,0),false))/2

private theorem difference (F : Fin 3 → Obs → ℝ) (r : Fin 3) (s : Triple) :
    (F r (observation r s true)-F r (observation r s false))/2 =
      if (visible r s).2=0 then diff F r (visible r s).1 else 0 := by
  rcases h : visible r s with ⟨u,v⟩
  by_cases e : v=0 <;> simp only [observation,h,e,ite_true,ite_false,diff,sub_self,zero_div]

theorem digit_gap : Gap (fun r (s : Triple × Bool) => observation r s.1 s.2) := by
  unfold Gap; intro F
  let f (i : Fin 3) (z : Triple × Bool) := F i (observation i z.1 z.2)
  let d (i : Fin 3) (s : Triple) := (f i (s,true)-f i (s,false))/2
  have he := even (Q:=W)
  unfold Gap at he
  have outer := he (fun i k => mean (fun t => F i (read k t)))
  change var (fun s => ∑ i,mean (fun t => f i (s,t))) ≤
    2*∑ i,var (fun s => mean (fun t => f i (s,t))) at outer
  have dt (s : Triple) : ((∑ i,f i (s,true))-(∑ i,f i (s,false)))/2=∑ i,d i s := by
    simp only [d,← Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul]
  have d0 (s : Triple) : d 0 s=PoolOdd.mark (diff F 0) s := difference F 0 s
  have d1 (s : Triple) : d 1 s=PoolOdd.mark (diff F 1) (PoolOdd.rot s) := difference F 1 s
  have d2 (s : Triple) : d 2 s=PoolOdd.mark (diff F 2) (PoolOdd.rot (PoolOdd.rot s)) := difference F 2 s
  have size : Fintype.card W=64 := (Fintype.card_congr RepairedForms.toWord.symm).trans (Fintype.card_fin _)
  have sharp := PoolOdd.marked size (diff F 0) (diff F 1) (diff F 2)
  have bound : (∑ s : Triple,(∑ i,d i s)^2) ≤ 2*∑ s : Triple,∑ i,d i s^2 := by
    have nonneg : 0 ≤ ∑ s : Triple,∑ i,d i s^2 :=
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    simp only [Fin.sum_univ_three,d0,d1,d2] at nonneg ⊢
    linarith only [sharp,nonneg]
  have inner : mean (fun s => (∑ i,d i s)^2) ≤ 2*∑ i,mean (fun s => d i s^2) := by
    rw [←mean_sum,←mean_mul]
    unfold mean
    rw [←mul_sum]
    exact div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)
  change var (fun z => ∑ i,f i z) ≤ 2*∑ i,var (f i)
  simp only [total (fun z => ∑ i,f i z),total (f _),mean_sum,bool_variance,dt,sum_add_distrib]
  linarith only [outer,inner]

noncomputable def physical (r : Fin 3) (s : Digit) :=
  (SlotExchange.pair (PacketRecords.row RepairedForms.codec) (PacketRecords.col RepairedForms.codec) (tag r) s,
   SlotExchange.orientation (PacketRecords.row RepairedForms.codec) (PacketRecords.col RepairedForms.codec) (tag r) s)

theorem physical_gap : Gap physical := by
  let e : Digit ≃ Triple × Bool := Equiv.prodCongr (RepairedForms.digits.trans axes) (Equiv.refl Bool)
  have eq : physical = fun i (s : Digit) => emit i (observation i (e s).1 (e s).2) := by
    funext i s; exact full_digit i s
  rw [eq]; exact post (pre (obs:=fun r (s : Triple × Bool) => observation r s.1 s.2) e digit_gap) emit

theorem growing_gap (d : ℕ) : Gap (fun r (s : Fin d → Digit) j => physical r (s j)) :=
  power physical physical_gap d

end ElevenTwenty.PoolSpectrum
#print axioms ElevenTwenty.PoolSpectrum.digit_gap
#print axioms ElevenTwenty.PoolSpectrum.physical_gap
#print axioms ElevenTwenty.PoolSpectrum.growing_gap
