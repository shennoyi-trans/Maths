import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.StrongRows

/-- The subring of rational constants in the dyadic coefficient ring. -/
def localRat : Subring ℚ where
  carrier := {x | ∃ n d : ℤ, Odd d ∧ x*(d:ℚ)=(n:ℚ)}
  zero_mem' := ⟨0,1,by decide,by norm_num⟩
  one_mem' := ⟨1,1,by decide,by norm_num⟩
  neg_mem' := by
    rintro x ⟨n,d,hd,h⟩
    exact ⟨-n,d,hd,by push_cast; linear_combination -h⟩
  add_mem' := by
    rintro x y ⟨n,d,hd,hx⟩ ⟨m,e,he,hy⟩
    refine ⟨n*e+m*d,d*e,hd.mul he,?_⟩
    push_cast; linear_combination (e:ℚ)*hx + (d:ℚ)*hy
  mul_mem' := by
    rintro x y ⟨n,d,hd,hx⟩ ⟨m,e,he,hy⟩
    refine ⟨n*m,d*e,hd.mul he,?_⟩
    push_cast
    calc
      _ = (x*(d:ℚ))*(y*(e:ℚ)) := by ring
      _ = _ := by rw [hx,hy]

theorem odd_den (x : ℚ) (h : x.den%2=1) : x∈localRat := by
  refine ⟨x.num,x.den,?_,?_⟩
  · exact_mod_cast (Nat.odd_iff.mpr h)
  · simp

theorem odd_fraction (n d : ℤ) (hd : Odd d) : (n:ℚ)/(d:ℚ)∈localRat := by
  refine ⟨n,d,hd,?_⟩
  have hn : d≠0 := by rintro rfl; simp at hd
  exact div_mul_cancel₀ _ (by exact_mod_cast hn)

/-- R is the residue stride. J=256R, L=512R, x=2h-1 and y=2j. -/
def ratio (R h j : ℕ) : ℚ := (512*R:ℕ)/((512:ℚ)*R+h-j)
def bandMean (b : ℕ) : ℚ :=
  (∑ t ∈ Finset.range 256, (256:ℚ)/(512+(b:ℚ)-t)) - 1/2
def target (b : ℕ) : ℚ := if b<128 then 6 else 10

theorem same_class_ratio (R s b t : ℕ) (hR : R≠0) :
    ratio R (s+b*R) (s+t*R) = (512:ℚ)/(512+(b:ℚ)-t) := by
  unfold ratio
  push_cast
  rw [show (512:ℚ)*R + (s+b*R) - (s+t*R) = (512+b-t)*R by ring]
  exact mul_div_mul_right _ _ (by exact_mod_cast hR)

theorem slot_fiber (R h j : ℕ) (hR : R>0) (hj : j<256*R) :
    (j%R=h%R ∧ j≠h) ↔ ∃ t : Fin 256, t.val≠h/R ∧ j=h%R+t.val*R := by
  have bh := Nat.mod_add_div h R
  have bj := Nat.mod_add_div j R
  constructor
  · rintro ⟨hm,ne⟩
    have lt : j/R<256 := (Nat.div_lt_iff_lt_mul hR).mpr hj
    refine ⟨⟨j/R,lt⟩,?_,?_⟩
    · intro eq
      change j/R=h/R at eq
      rw [eq,hm] at bj
      omega
    · simpa [hm,Nat.mul_comm] using bj.symm
  · rintro ⟨t,ne,rfl⟩
    constructor
    · simp [Nat.add_mul_mod_self_right]
    · intro he
      apply ne
      rw [← he,Nat.add_mul_div_right _ _ hR,Nat.div_eq_of_lt (Nat.mod_lt _ hR),Nat.zero_add]

theorem strong_half_sum (R s b : ℕ) (hR : R≠0) (hb : b<256) (g : ℚ) :
    (∑ t ∈ (Finset.range 256).erase b, g*ratio R (s+b*R) (s+t*R))/2 = g*bandMean b := by
  have h := Finset.sum_erase_add (Finset.range 256) (fun t : ℕ => (256:ℚ)/(512+(b:ℚ)-t))
    (Finset.mem_range.mpr hb)
  have term (t : ℕ) : g*ratio R (s+b*R) (s+t*R) =
      2*g*((256:ℚ)/(512+(b:ℚ)-t)) := by rw [same_class_ratio _ _ _ _ hR]; ring
  simp only [term,← Finset.mul_sum]
  unfold bandMean
  rw [← h]
  ring_nf

private theorem sliding (b : ℕ) :
    bandMean (b+1)-bandMean b = (256:ℚ)/(513+b)-256/(257+b) := by
  let f := fun (k t : ℕ) => (256:ℚ)/(512+(k:ℚ)-t)
  have e (i : ℕ) : f (b+1) (i+1) = f b i := by simp [f]; ring_nf
  have left := Finset.sum_range_succ' (f (b+1)) 255
  have right := Finset.sum_range_succ (f b) 255
  change ((∑ t ∈ Finset.range 256, f (b+1) t)-1/2) - ((∑ t ∈ Finset.range 256,f b t)-1/2) = _
  rw [left,right]
  simp_rw [e]
  have h₀ : f (b+1) 0 = 256/(513+(b:ℚ)) := by unfold f; push_cast; ring_nf
  have h₁ : f b 255 = 256/(257+(b:ℚ)) := by unfold f; ring_nf
  rw [h₀,h₁]
  ring

private def jump (b : ℕ) : ℚ :=
  (256/(513+(b:ℚ))-256/(257+(b:ℚ))-(target (b+1)-target b))/16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem jumps : (List.range 255).all (fun b => (jump b).den%2==1) = true := by decide +kernel

private theorem range_list (f : ℕ → ℚ) (n : ℕ) :
    (∑ t ∈ Finset.range n, f t) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

set_option maxRecDepth 100000 in
private theorem first : (bandMean 0-target 0)/16 ∈ localRat := by
  let f (t : ℕ) := (256:ℚ)/(512+(0:ℚ)-t)
  have sumList : (∑ t ∈ Finset.range 256,f t) = ((List.range 256).map f).sum := by
    exact range_list _ _
  apply odd_den
  change (((∑ t ∈ Finset.range 256,f t)-1/2-target 0)/16).den%2=1
  rw [sumList]
  dsimp only [f]
  decide +kernel

theorem mean_residue (b : ℕ) (hb : b<256) : (bandMean b-target b)/16 ∈ localRat := by
  induction b with
  | zero => exact first
  | succ b ih =>
    have good := of_decide_eq_true (List.all_eq_true.mp jumps b (List.mem_range.mpr (by omega)))
    have h := localRat.add_mem (ih (by omega)) (odd_den (jump b) (by simpa using good))
    convert h using 1
    unfold jump
    linear_combination (1/16:ℚ)*sliding b

theorem internal_bias (g : ℚ) (hg : (g-3)/4∈localRat) (b : ℕ) (hb : b<256) :
    (g*bandMean b-2)/4∈localRat := by
  have nat_mem (n : ℕ) : (n:ℚ)∈localRat := ⟨n,1,by decide,by simp⟩
  have ht : (target b-2)/4∈localRat := by
    unfold target
    split <;> norm_num
  have hm : (bandMean b-2)/4∈localRat := by
    convert localRat.add_mem (localRat.mul_mem (nat_mem 4) (mean_residue b hb)) ht using 1
    ring
  have hm' : bandMean b∈localRat := by
    convert localRat.add_mem (nat_mem 2) (localRat.mul_mem (nat_mem 4) hm) using 1
    ring
  convert localRat.add_mem (localRat.mul_mem hg hm') (localRat.add_mem (localRat.mul_mem (nat_mem 3) hm) localRat.one_mem) using 1
  ring

/-- At an odd-denominator rational, powers of two cancel down to the odd part.
    This form applies to signed Cauchy denominators as well. -/
theorem half_quotient (e : ℕ) (n : ℤ) (h : ¬(2:ℤ)^e ∣ n) :
    (2:ℚ)^e / n / 2 ∈ localRat := by
  induction e generalizing n with
  | zero => simp at h
  | succ e ih =>
    by_cases even : 2 ∣ n
    · obtain ⟨k,rfl⟩ := even
      have hk : ¬(2:ℤ)^e ∣ k := by
        rintro ⟨b,rfl⟩
        exact h ⟨b,by ring⟩
      convert ih k hk using 1
      push_cast
      rw [pow_succ,div_mul_eq_div_div]
      ring
    · have odd : Odd n := Int.odd_iff.mpr (by omega)
      convert odd_fraction ((2:ℤ)^e) n odd using 1
      push_cast
      rw [pow_succ]
      ring

theorem weak_entry (e h j : ℕ) (ne : j%(2^e) ≠ h%(2^e)) :
    ratio (2^e) h j / 1024 ∈ localRat := by
  let r : ℤ := 2^e
  have hn : ¬r ∣ 512*r+(h:ℤ)-j := by
    intro H
    apply ne
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    convert dvd_sub H (dvd_mul_left r 512) using 1; ring
  convert half_quotient e (512*r+(h:ℤ)-j) hn using 1
  unfold ratio r
  push_cast
  ring

/-- The actual half-weights in the 255 off-matched slots. -/
def halfWeight (b : Fin 256) (i : Fin 255) : localRat :=
  let t := b.succAbove i
  let n : ℤ := 512+b.val-t.val
  have hn : ¬(2:ℤ)^8 ∣ n := by
    have ne : t.val≠b.val := fun e => Fin.succAbove_ne _ _ (Fin.ext e)
    have hb := b.isLt
    have ht := t.isLt
    dsimp [n]
    omega
  have mem := half_quotient 8 n hn
  ⟨256/(512+(b.val:ℚ)-t.val),by
    convert localRat.add_mem mem mem using 1
    dsimp [n]; push_cast; ring⟩

theorem weight_sum (b : Fin 256) :
    (∑ i : Fin 255, ((halfWeight b i : localRat):ℚ)) = bandMean b.val := by
  let f (t : ℕ) := (256:ℚ)/(512+(b.val:ℚ)-t)
  change (∑ i : Fin 255, f (b.succAbove i).val) = _
  have eq := Fin.sum_univ_succAbove (fun t : Fin 256 => f t.val) b
  rw [Fin.sum_univ_eq_sum_range] at eq
  change _ = (∑ t ∈ Finset.range 256, f t)-1/2
  rw [eq]
  have diag : f b.val=1/2 := by unfold f; rw [add_sub_cancel_right]; norm_num
  rw [diag]
  ring

theorem weight_physical (stride s : ℕ) (hr : stride≠0) (b : Fin 256) (i : Fin 255) :
    2*((halfWeight b i : localRat):ℚ) = ratio stride (s+b.val*stride)
      (s+(b.succAbove i).val*stride) := by
  rw [same_class_ratio _ _ _ _ hr]
  change 2*((256:ℚ)/_) = _
  ring

end ElevenTwenty.StrongRows
#print axioms ElevenTwenty.StrongRows.same_class_ratio
#print axioms ElevenTwenty.StrongRows.slot_fiber
#print axioms ElevenTwenty.StrongRows.strong_half_sum
#print axioms ElevenTwenty.StrongRows.mean_residue
#print axioms ElevenTwenty.StrongRows.internal_bias
#print axioms ElevenTwenty.StrongRows.weak_entry
#print axioms ElevenTwenty.StrongRows.weight_sum
#print axioms ElevenTwenty.StrongRows.weight_physical
