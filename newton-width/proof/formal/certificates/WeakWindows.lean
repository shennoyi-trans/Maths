import certificates.WeakExpansion
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.WeakWindows
open StrongRows StrongReference CauchyReference WeakFourier SignWick SignAverage

def row (k w : ℕ) (i : Fin (2^k)) := 2*(w*2^k+i.val)+1

private theorem label (k w : ℕ) (i : Fin (2^k)) :
    row k w i ≡ 2*i.val+1 [MOD 2^(k+1)] := by
  rw [show row k w i = 2^(k+1)*w+(2*i.val+1) by unfold row; ring]
  exact Nat.ModEq.modulus_mul_add

theorem distinct_label (k w : ℕ) (i l : Fin (2^k)) (ne : i≠l) :
    ¬ row k w i ≡ row k w l [MOD 2^(k+1)] := by
  intro h
  have v := (label k w i).symm.trans (h.trans (label k w l))
  have lt (p : Fin (2^k)) : 2*p.val+1<2^(k+1) := by rw [pow_succ]; omega
  change (2*i.val+1)%(2^(k+1))=(2*l.val+1)%(2^(k+1)) at v
  rw [Nat.mod_eq_of_lt (lt _),Nat.mod_eq_of_lt (lt _)] at v
  exact ne (Fin.ext (by omega))

/-- A column strongly owned by a different core in the same K-window
    has the stronger weak valuation a-log2 K. Here a=k+10+t and K=2^k. -/
theorem owned_coeff (k t w j : ℕ) (i l : Fin (2^k)) (ne : i≠l)
    (own : j ≡ row k w l [MOD 2^(k+1+t)]) :
    entry (k+1+t) (row k w i) j/(2:ℚ)^(10+t) ∈ localRat := by
  let e := k+1+t
  let h := row k w i
  have divides : (2:ℕ)^(k+1) ∣ 2^e := pow_dvd_pow _ (by dsimp [e]; omega)
  have diff : ¬j ≡ h [MOD 2^(k+1)] := fun H =>
    distinct_label k w i l ne (H.symm.trans (own.of_dvd divides))
  let D : ℤ := 512*2^e+(h:ℤ)-j
  have nd : ¬(2:ℤ)^(k+1) ∣ D := by
    intro H
    apply diff
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    have hz : (2:ℤ)^(k+1)∣2^e := by exact_mod_cast divides
    convert dvd_sub H (hz.trans (dvd_mul_left _ 512)) using 1
    unfold D; ring
  have mem := half_quotient (k+1) D nd
  change entry e h j/_ ∈ _
  rw [entry_ratio,← actual_slope,mul_div_assoc]
  apply localRat.mul_mem (3+4*CauchyReference.parameter e:localRat).property
  convert mem using 1
  unfold ratio D
  push_cast
  dsimp [e]
  rw [show (k+1+t)=k+t+1 by omega]
  simp only [pow_add,pow_one]
  field_simp
  ring

theorem root_gap (k t u : ℕ) (budget : 1024^2*(2^k)^2*u ≤ (2^(k+10+t))^2) :
    (16<u → 3≤t) ∧ (64<u → 4≤t) := by
  have small (d : ℕ) (ht : t≤d) : 1024^2*(2^k)^2*u ≤ (2^(k+10+d))^2 :=
    budget.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : k+10+t≤k+10+d)) _)
  have pos : 0<(2:ℕ)^k := by positivity
  constructor
  · intro hu
    by_contra! ht
    have H := small 2 (by omega)
    simp only [pow_add] at H
    norm_num at H
    nlinarith [Nat.mul_le_mul_left ((2^k)^2) (show 17≤u by omega),sq_pos_of_pos pos]
  · intro hu
    by_contra! ht
    have H := small 3 (by omega)
    simp only [pow_add] at H
    norm_num at H
    nlinarith [Nat.mul_le_mul_left ((2^k)^2) (show 65≤u by omega),sq_pos_of_pos pos]

/-- t independent extra bits on every owned source. A free source incurs
    only a receiver mark. An owned one can incur both marks. -/
theorem mixed_budget (free owned t marks queries : ℕ) (hm : marks≤free+2*owned)
    (hq : queries≤free+owned) :
    4*marks+queries+(5*free+(1+t)*owned) ≤ 10*free+(10+t)*owned := by
  simp only [add_mul,one_mul]
  omega

theorem receiver_owner_count {free owned v : ℕ} (dst₀ : Fin free → Fin v)
    (dst₁ source₁ : Fin owned → Fin v) :
    (Finset.univ.image dst₀ ∪ WeakCauchy.marked dst₁ source₁).card ≤ free+2*owned := by
  have hu := Finset.card_union_le (Finset.univ.image dst₀) (WeakCauchy.marked dst₁ source₁)
  have hd := Finset.card_image_le (f:=dst₀) (s:=Finset.univ)
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  have hs := WeakCauchy.marked_le dst₁ source₁
  omega

private theorem support_card {n m q : ℕ} (p : Fin m → Fin 4 → Fin n) (src : Fin q → Fin n) :
    (support p src).card ≤ 4*m+q := by
  unfold support
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add
  · apply (Finset.card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _i : Fin m, 4 := Finset.sum_le_sum fun i _ => by
        simpa using (Finset.card_image_le (s:=Finset.univ) (f:=p i))
      _ = _ := by simp [mul_comm]
  · simpa using (Finset.card_image_le (s:=Finset.univ) (f:=src))

variable {R : Type} [CommRing R]

theorem coefficient_divides (φ : localRat →+* R) (d : ℕ) (c : localRat)
    (h : (c:ℚ)/(2:ℚ)^d∈localRat) : (2:R)^d ∣ φ c := by
  let a : localRat := ⟨_,h⟩
  have e : c=(2:localRat)^d*a := by
    apply Subtype.ext
    change (c:ℚ)=(2:ℚ)^d*((c:ℚ)/2^d)
    field_simp
  exact ⟨φ a,by rw [e,map_mul,map_pow,show φ 2=2 from map_natCast φ 2]⟩

/-- The complete marked-table estimate for a fixed two-class profile. This
    is pointwise in the bias ring and permits arbitrary repeated sources. -/
theorem mixed_term {n free owned t m q : ℕ} (hm : m≤free+2*owned) (hq : q≤free+owned)
    (c₀ : Fin free → R) (c₁ : Fin owned → R) (h₀ : ∀ i, (2:R)^10∣c₀ i)
    (h₁ : ∀ i, (2:R)^(10+t)∣c₁ i)
    (p : Fin m → Fin 4 → Fin n) (F : Fin m → Row 4 → Cube n R)
    (tables : ∀ i y, Integral (F i y)) (src : Fin q → Fin n) (b : Fin q → Bit)
    (G : Cube n R) (hg : Integral G) :
    ∃ c : Cube n R, ∀ x, ((∏ i, c₀ i)*(∏ i, c₁ i)) *
        (G x * (∏ i, F i (fun j => x (p i j)) x) * ∏ j, (if x (src j)=b j then 1 else 0)) =
        (2:R)^(5*free+(1+t)*owned)*eval c x := by
  classical
  choose a ha using h₀
  choose v hv using h₁
  obtain ⟨d,hd⟩ := shared_cost p F tables src b G hg
  let s := (support p src).card
  let k := 5*free+(1+t)*owned
  let total := 10*free+(10+t)*owned
  have lim : s+k≤total := (Nat.add_le_add_right (support_card p src) _).trans
    (mixed_budget free owned t m q hm hq)
  let slack := total-(s+k)
  let u := (∏ i, a i)*(∏ i, v i)
  let scale := (2:R)^slack*u
  refine ⟨fun z => scale*d z,fun x => ?_⟩
  have sc : eval (fun z => scale*d z) x = scale*eval d x := by
    unfold eval; simp only [Finset.mul_sum,mul_assoc]
  have saved := congrFun hd x
  have powEq : (2:R)^(10*free)*(2:R)^((10+t)*owned) = (2:R)^k*2^slack*2^s := by
    simp only [← pow_add]
    congr 1
    dsimp [slack]; omega
  rw [sc,saved]
  simp_rw [ha,hv]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  change _ = (2:R)^k*((2^slack*u)*(2^s*_))
  dsimp [u]
  linear_combination ((∏ i, a i)*(∏ i, v i)*
    (G x * (∏ i, F i (fun j => x (p i j)) x) * ∏ j, (if x (src j)=b j then 1 else 0)))*powEq

end ElevenTwenty.WeakWindows
#print axioms ElevenTwenty.WeakWindows.distinct_label
#print axioms ElevenTwenty.WeakWindows.owned_coeff
#print axioms ElevenTwenty.WeakWindows.root_gap
#print axioms ElevenTwenty.WeakWindows.mixed_budget
#print axioms ElevenTwenty.WeakWindows.receiver_owner_count
#print axioms ElevenTwenty.WeakWindows.coefficient_divides
#print axioms ElevenTwenty.WeakWindows.mixed_term
