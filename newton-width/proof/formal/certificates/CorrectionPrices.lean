import certificates.PacketSliceWords
import certificates.PoolVariance

namespace ElevenTwenty.CorrectionPrices
open PacketSliceWords PoolVariance Finset
open scoped Classical

def price (e : Symbol) : ℕ := if e=0 then 1024 else 1
theorem mass : (∑ e,price e)=1039 := by
  have eq (e : Symbol) : price e=1+(if e=0 then 1023 else 0) := by by_cases h : e=0 <;> simp [price,h]
  simp [eq,sum_add_distrib,Symbol,ZMod.card]

variable {I : Type} [Fintype I]
def cost (e : I → Symbol) := ∏ i,price (e i)
theorem partition [DecidableEq I] : (∑ e : I → Symbol,cost e)=1039^(Fintype.card I) := by
  unfold cost; rw [←Fintype.prod_sum]; simp [mass]

theorem realized (e : I → Symbol) :
    cost e = 1024^(Fintype.card I-(univ.filter (fun i => e i≠0)).card) := by
  classical
  simp only [cost,price,←prod_filter,prod_const]
  congr 1
  have sum := card_filter_add_card_filter_not (s:=@univ I _) (fun i => e i=0)
  rw [card_univ] at sum
  exact Nat.eq_sub_of_add_eq sum

/-- The three role weights share an arbitrary outer law. A joint witness may choose
    its errors from the observed outer tuple. Only first moments of the roles enter. -/
theorem joint {X : Type} [Fintype X] [Nonempty X] (T : X → Prop) [DecidablePred T]
    (Y : Fin 3 → X → ℝ) (B : Fin 3 → ℝ) (s : ℝ) (hs : 0<s)
    (positive : ∀ i,0<B i) (nonneg : ∀ i x,0≤Y i x)
    (means : ∀ i,mean (Y i)≤B i)
    (witness : ∀ x,T x → s^3*(∏ i,B i)≤∏ i,Y i x) :
    mean (fun x => if T x then 1 else 0)≤3/s := by
  have large (x : X) (h : T x) : ∃ i,s*B i≤Y i x := by
    by_contra! small
    have both := mul_le_mul (small 0).le (small 1).le (nonneg 1 x) (mul_pos hs (positive 0)).le
    have lt := (mul_le_mul_of_nonneg_right both (nonneg 2 x)).trans_lt
      (mul_lt_mul_of_pos_left (small 2) (mul_pos (mul_pos hs (positive 0)) (mul_pos hs (positive 1))))
    have w := witness x h
    simp only [Fin.prod_univ_three] at w
    nlinarith only [lt,w]
  let score (i : Fin 3) (x : X) := (s*B i)⁻¹*Y i x
  have atPoint (x : X) : (if T x then (1:ℝ) else 0)≤∑ i,score i x := by
    have pos (i : Fin 3) (_ : i∈univ) : 0≤score i x :=
      mul_nonneg (inv_nonneg.mpr (mul_pos hs (positive i)).le) (nonneg i x)
    by_cases h : T x
    · obtain ⟨i,hi⟩ := large x h
      rw [ite_eq_left h]
      exact (show 1≤score i x by
        unfold score; rw [←div_eq_inv_mul]; exact (one_le_div (mul_pos hs (positive i))).mpr hi).trans
        (single_le_sum pos (mem_univ i))
    · rw [ite_eq_right h]; exact sum_nonneg pos
  have est (i : Fin 3) : mean (score i) ≤ 1/s := by
    change mean (fun x => (s*B i)⁻¹*Y i x)≤_
    rw [mean_mul]
    apply (mul_le_mul_of_nonneg_left (means i) (inv_nonneg.mpr (mul_pos hs (positive i)).le)).trans_eq
    field_simp [hs.ne',(positive i).ne']
  have avg := mean_mono atPoint
  rw [mean_sum] at avg
  have add := sum_le_sum (s:=univ) (fun i _ => est i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at add
  exact avg.trans (add.trans_eq (by ring))

end ElevenTwenty.CorrectionPrices
#print axioms ElevenTwenty.CorrectionPrices.partition
#print axioms ElevenTwenty.CorrectionPrices.realized
#print axioms ElevenTwenty.CorrectionPrices.joint
