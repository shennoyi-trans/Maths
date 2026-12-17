import certificates.InventoryTypes
import certificates.MatchingMargins
import certificates.InventoryTransport

namespace ElevenTwenty.OrbitEntropy
open Real InventoryTypes InventoryTransport PacketSliceWords MatchingMargins
open scoped Classical

noncomputable def freq (n : Symbol → ℕ) (y : Symbol) : ℝ :=
  if count n=0 then 1/16 else (n y:ℝ)/count n

private theorem cardSym : Fintype.card Symbol=16 := by
  change Fintype.card (Fin 4 → ZMod 2)=16
  simp

attribute [local irreducible] ZMod Nat.pow
set_option maxHeartbeats 800000

theorem law (n : Symbol → ℕ) : (∀ i,0≤freq n i) ∧ ∑ i,freq n i=1 := by
  constructor
  · intro i; unfold freq; split <;> positivity
  · by_cases h : count n=0
    · simp only [freq,ite_eq_left h,Finset.sum_const,Finset.card_univ,cardSym,nsmul_eq_mul]
      norm_num
    · simp only [freq,ite_eq_right h,← Finset.sum_div,← Nat.cast_sum]
      exact div_self (Nat.cast_ne_zero.mpr h)

private theorem entropy_eq (n : Symbol → ℕ) :
    (count n:ℝ)*bits (freq n)*log 2=(count n:ℝ)*log (count n)-∑ i,(n i:ℝ)*log (n i) := by
  have h2 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  by_cases z : count n=0
  · have zero (i : Symbol) : n i=0 := by
      have le := Finset.single_le_sum (f:=n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      change n i≤count n at le
      omega
    simp [z,zero]
  have non : (count n:ℝ)≠0 := Nat.cast_ne_zero.mpr z
  have scale (i : Symbol) : (count n:ℝ)*(freq n i*log (freq n i))=
      (n i:ℝ)*log (n i)-(n i:ℝ)*log (count n) := by
    by_cases empty : n i=0
    · simp only [freq,ite_eq_right z,empty,Nat.cast_zero,zero_div,zero_mul,mul_zero,sub_zero]
    · simp only [freq,ite_eq_right z,log_div (Nat.cast_ne_zero.mpr empty) non]
      field_simp
  unfold bits
  rw [mul_assoc,div_mul_cancel₀ _ h2,mul_neg,Finset.mul_sum]
  simp_rw [scale]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum]
  change -(_-(count n:ℝ)*_)=_
  ring

/-- Exact per-cell overhead in bits, including an unoccupied cell. -/
theorem cell (n : Symbol → ℕ) :
    0 ≤ (count n:ℝ)*bits (freq n)-log (orbit n)/log 2 ∧
    (count n:ℝ)*bits (freq n)-log (orbit n)/log 2 ≤ 15*log ((count n:ℝ)+1)/log 2 := by
  let N := count n
  have e := entropy_eq n
  have posD : 0<(orbit n:ℝ) := by exact_mod_cast Nat.multinomial_pos Finset.univ n
  have pp (i : Symbol) : 0 < (n i:ℝ)^n i := by
    by_cases z : n i=0
    · simp [z]
    · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero z) _
  have posP := Finset.prod_pos (s:=Finset.univ) (fun i _ => pp i)
  have posN : 0<(N:ℝ)^N := by
    by_cases z : N=0
    · simp [z]
    · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero z) _
  have lnP : log (∏ i,(n i:ℝ)^n i) = ∑ i,(n i:ℝ)*log (n i) := by
    rw [Real.log_prod (fun i _ => (pp i).ne')]
    simp only [log_pow]
  obtain ⟨lo,hi⟩ := sandwich n (0:Symbol)
  have lower := Real.log_le_log (mul_pos posD posP) lo
  have upper := Real.log_le_log posN hi
  have plus : 0<(count n:ℝ)+1 := by positivity
  simp only [cardSym,show 16-1=15 by decide,Nat.cast_add,Nat.cast_one] at upper
  rw [log_mul posD.ne' posP.ne',lnP,log_pow] at lower
  rw [log_pow,log_mul (pow_pos plus _).ne' (mul_pos posD posP).ne',
    log_pow,log_mul posD.ne' posP.ne',lnP] at upper
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · apply (le_of_mul_le_mul_right (a:=log 2) _ h2)
    rw [zero_mul,sub_mul,div_mul_cancel₀ _ h2.ne',e]
    linarith
  · apply (le_of_mul_le_mul_right (a:=log 2) _ h2)
    rw [sub_mul,div_mul_cancel₀ _ h2.ne',div_mul_cancel₀ _ h2.ne',e]
    norm_num1 at upper
    linarith

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

noncomputable def histogram (f : I → C) (v : I → Symbol) (c : C) (y : Symbol) :=
  Nat.card (Fiber (joint f v) (c,y))

omit [Fintype C] in
theorem histogram_count (f : I → C) (v : I → Symbol) (c : C) :
    count (histogram f v c)=Nat.card (Fiber f c) := by
  let e : (Σ y : Symbol,Fiber (joint f v) (c,y)) ≃ Fiber f c :=
    { toFun := fun ⟨_,i⟩ => ⟨i.val,congrArg Prod.fst i.property⟩
      invFun := fun i => ⟨v i.val,⟨i.val,Prod.ext i.property rfl⟩⟩
      left_inv := by
        rintro ⟨y,i,h⟩
        have eq := congrArg Prod.snd h
        change v i=y at eq
        subst y
        rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rwa [Nat.card_sigma] at h

theorem orbit_product (f : I → C) (v : I → Symbol) (g : J → C) (same : Same f g) :
    Nat.card (Words f v g)=∏ c,orbit (histogram f v c) := by
  classical
  have spec (c : C) : orbit (histogram f v c)*(∏ y,(histogram f v c y).factorial)=
      (Nat.card (Fiber f c)).factorial := by
    rw [mul_comm,← histogram_count f v c]
    exact Nat.multinomial_spec _ _
  have eq := InventoryTransport.inventory_count f v g same
  have prod : multiplicity (joint f v)=∏ c,∏ y,(histogram f v c y).factorial :=
    Fintype.prod_prod_type _
  rw [prod] at eq
  have positive : 0<(∏ c,∏ y,(histogram f v c y).factorial) :=
    Finset.prod_pos (fun c _ => Finset.prod_pos (fun y _ => Nat.factorial_pos _))
  apply Nat.eq_of_mul_eq_mul_right positive
  rw [eq,← Finset.prod_mul_distrib]
  simp only [spec,InventoryTransport.multiplicity]

/-- Total entropy discrepancy for the exact conditional layout orbit. -/
theorem total (f : I → C) (v : I → Symbol) (g : J → C) (same : Same f g) :
    let n := histogram f v
    let D := Nat.card (Words f v g)
    let H := ∑ c,(count (n c):ℝ)*bits (freq (n c))
    0≤H-log D/log 2 ∧
      H-log D/log 2≤15*(Fintype.card C:ℝ)*log ((Fintype.card I:ℝ)+1)/log 2 := by
  classical
  intro n D H
  have prod : D=∏ c,orbit (n c) := orbit_product f v g same
  have pos (c : C) : 0<(orbit (n c):ℝ) := by exact_mod_cast Nat.multinomial_pos _ _
  have eq : log D/log 2=∑ c,log (orbit (n c))/log 2 := by
    rw [prod,Nat.cast_prod,Real.log_prod (fun c _ => (pos c).ne'),Finset.sum_div]
  have size (c : C) : (count (n c):ℝ)≤Fintype.card I := by
    have le := Fintype.card_le_of_injective (Subtype.val : Fiber f c → I) Subtype.val_injective
    change (count (histogram f v c):ℝ)≤_
    rw [histogram_count,Nat.card_eq_fintype_card]
    exact_mod_cast le
  have hn (c : C) := cell (n c)
  rw [eq]
  change 0≤(∑ c,_)-(∑ c,_) ∧ (∑ c,_)-(∑ c,_)≤_
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun c _ => (hn c).1)
  · have row (c : C) := Real.log_le_log (show 0<(count (n c):ℝ)+1 by positivity)
        (add_le_add_left (size c) 1)
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (hn c).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (row c) (by norm_num : (0:ℝ)≤15))
        (log_nonneg (by norm_num : (1:ℝ)≤2))))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
    exact le.trans_eq (by ring)

end ElevenTwenty.OrbitEntropy
#print axioms ElevenTwenty.OrbitEntropy.law
#print axioms ElevenTwenty.OrbitEntropy.cell
#print axioms ElevenTwenty.OrbitEntropy.histogram_count
#print axioms ElevenTwenty.OrbitEntropy.orbit_product
#print axioms ElevenTwenty.OrbitEntropy.total
