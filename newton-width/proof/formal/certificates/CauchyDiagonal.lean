import certificates.StrongRows
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ElevenTwenty.CauchyDiagonal
open Polynomial StrongRows

/-- With L=k+2 the roots are 0,1,-1,...,-L,2,...,L-1. -/
noncomputable def grid (k : ℕ) : Polynomial ℚ :=
  X*(X-1)*(∏ i ∈ Finset.range (k+2), (X+C ((i:ℚ)+1)))*
    ∏ i ∈ Finset.range k, (X-C ((i:ℚ)+2))

def rise (n : ℕ) (s : ℚ) := ∏ i ∈ Finset.range n, ((i:ℚ)+s)
def plus (n : ℕ) (x : ℚ) := ∏ i ∈ Finset.range n, (1+x/((i:ℚ)+2))
def minus (n : ℕ) (x : ℚ) := ∏ i ∈ Finset.range n, (1-x/((i:ℚ)+1))

private theorem shifted (n : ℕ) : rise n 2 = (n+1:ℚ)*rise n 1 := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    simp only [rise,Finset.prod_range_succ,Nat.cast_succ] at *
    rw [ih]
    ring

private theorem rise_pos (n : ℕ) (s : ℚ) (h : 0<s) : 0<rise n s :=
  Finset.prod_pos fun _ _ => by positivity

private theorem signs (n : ℕ) (f : ℕ → ℚ) :
    (∏ i ∈ Finset.range n, -f i) = (-1:ℚ)^n * ∏ i ∈ Finset.range n, f i := by
  simp only [show ∀ i, -f i = (-1)*f i by intro i; ring,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_range]

private theorem origin (k : ℕ) :
    (grid k).derivative.eval 0 = -(rise (k+2) 1)*((-1:ℚ)^k*rise k 2) := by
  simp only [grid,derivative_mul,eval_add,eval_mul,eval_X,eval_sub,eval_one,zero_mul,
    add_zero,zero_add,derivative_X,one_mul,zero_sub,neg_one_mul,eval_prod,eval_C]
  rw [signs]
  rfl

private theorem positive_factors (n : ℕ) (x : ℚ) :
    (∏ i ∈ Finset.range n, (1+x+((i:ℚ)+1))) = rise n 2 * plus n x := by
  rw [rise,plus,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp; ring

private theorem negative_factors (n : ℕ) (x : ℚ) :
    (∏ i ∈ Finset.range n, (1+x-((i:ℚ)+2))) = (-1:ℚ)^n * rise n 1 * minus n x := by
  rw [rise,minus,mul_assoc,← Finset.prod_mul_distrib,← signs]
  apply Finset.prod_congr rfl
  intro i _
  field_simp; ring

noncomputable def diagonal (k : ℕ) : ℚ :=
  let x : ℚ := 2*(k+2)
  (grid k).eval (1+x) / ((grid k).derivative.eval 0*x)

theorem ratio_formula (k : ℕ) :
    let x : ℚ := 2*(k+2)
    diagonal k = -((k:ℚ)+3)/((k:ℚ)+1)*(1+x)*plus (k+2) x*minus k x := by
  let x : ℚ := 2*(k+2)
  change (grid k).eval (1+x)/((grid k).derivative.eval 0*x) = _
  rw [origin]
  simp only [grid,eval_mul,eval_X,eval_one,eval_sub,eval_C,eval_add,eval_prod]
  rw [positive_factors,negative_factors,shifted (k+2),shifted k]
  have a := (rise_pos (k+2) 1 (by decide)).ne'
  have b := (rise_pos k 1 (by decide)).ne'
  have hx : x≠0 := by dsimp [x]; positivity
  have hk : (k:ℚ)+1≠0 := by positivity
  change _ = -((k:ℚ)+3)/((k:ℚ)+1)*(1+x)*plus (k+2) x*minus k x
  push_cast
  field_simp
  ring

/-- The matched coefficient, after extracting it from the source polynomial,
    scales every even-column entry in the physical row. -/
theorem row_entry (stride h j : ℕ) (hr : stride>0) :
    let k := 512*stride-2
    let x : ℚ := 2*(512*stride)
    (grid k).eval (1+x) / ((grid k).derivative.eval 0*(x+2*((h:ℚ)-j))) =
      diagonal k * ratio stride h j := by
  let k := 512*stride-2
  have hk : k+2=512*stride := by dsimp [k]; omega
  have hc : (k:ℚ)+2=512*stride := by exact_mod_cast hk
  dsimp only
  change _ = diagonal k*_
  unfold diagonal ratio
  rw [hc]
  push_cast
  have hn : (stride:ℚ)≠0 := by exact_mod_cast hr.ne'
  rw [show (2:ℚ)*(512*stride)+2*(h-j) = 2*(512*stride+h-j) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  ring

/-- Congruence with an integer, witnessed inside the odd-denominator subring. -/
private def Res (x : ℚ) (c : ℤ) := ∃ u : localRat, x=(c:ℚ)+4*(u:ℚ)

private theorem res_mul {x y : ℚ} {a b : ℤ} (hx : Res x a) (hy : Res y b) :
    Res (x*y) (a*b) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  refine ⟨(a:localRat)*v+(b:localRat)*u+4*u*v,?_⟩
  push_cast
  rw [show ((4:localRat):ℚ)=4 by rfl]
  ring

private theorem res_prod (s : Finset ℕ) (f : ℕ → ℚ) (c : ℕ → ℤ)
    (h : ∀ i∈s, Res (f i) (c i)) : Res (∏ i∈s, f i) (∏ i∈s, c i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact res_mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem offset (e d : ℕ) (hn : ¬2^e ∣ d) :
    Res (1+2*(2:ℚ)^e/(d:ℚ)) 1 ∧ Res (1-2*(2:ℚ)^e/(d:ℚ)) 1 := by
  have hd : ¬(2:ℤ)^e ∣ (d:ℤ) := by exact_mod_cast hn
  let u : localRat := ⟨_,half_quotient e d hd⟩
  constructor
  · refine ⟨u,?_⟩
    dsimp [u]; push_cast; ring
  · refine ⟨-u,?_⟩
    dsimp [u]; push_cast; ring

theorem slope_residue (e : ℕ) (he : 1≤e) :
    (diagonal (2^e-2)-3)/4 ∈ localRat := by
  let L : ℕ := 2^e
  let k := L-2
  have hL : 2≤L := Nat.le_self_pow (by omega) 2
  have hk : k+2=L := by dsimp [k]; omega
  have hc : (k:ℚ)+2=(2:ℚ)^e := by exact_mod_cast hk
  let x : ℚ := 2*(2:ℚ)^e
  have small (d : ℕ) (pos : 0<d) (lt : d<L) : ¬L∣d := fun H => (Nat.not_le_of_gt lt) (Nat.le_of_dvd pos H)
  have pro : Res (plus (k+2) x) 3 := by
    let c (i : ℕ) : ℤ := if i=k then 3 else 1
    have pc : (∏ i ∈ Finset.range (k+2), c i) = 3 := by
      simp [c,Finset.prod_ite_eq',show k<k+2 by omega]
    rw [← pc]
    apply res_prod
    intro i hi
    have lt := Finset.mem_range.mp hi
    by_cases eq : i=k
    · subst i
      have pos : (2:ℚ)^e≠0 := by positivity
      refine ⟨0,?_⟩
      norm_num [c,x,hc,pos]
    · have hn : ¬L∣i+2 := by
        by_cases less : i+2<L
        · exact small _ (by omega) less
        · have next : i+2=L+1 := by omega
          rw [next,Nat.dvd_add_right (dvd_refl L)]
          simp; omega
      simpa [x,c,eq] using (offset e (i+2) hn).1
  have neg : Res (minus k x) 1 := by
    have all := res_prod (Finset.range k) (fun i : ℕ => 1-x/((i:ℚ)+1)) (fun _ => 1) (by
      intro i hi
      have lt := Finset.mem_range.mp hi
      simpa [x] using (offset e (i+1) (small _ (by omega) (by omega))).2)
    simpa [minus] using all
  have pre : Res (-((k:ℚ)+3)/((k:ℚ)+1)) 1 := by
    have H := (offset e (k+1) (small _ (by omega) (by omega))).2
    convert H using 1
    push_cast
    rw [← hc]
    field_simp; ring
  have one := (offset e 1 (small 1 (by decide) (by omega))).1
  have result : Res (diagonal k) 3 := by
    rw [ratio_formula]
    rw [hc]
    exact res_mul (res_mul (res_mul pre (by simpa [x] using one)) pro) neg
  obtain ⟨v,hv⟩ := result
  change (diagonal k-3)/4 ∈ localRat
  rw [hv]
  convert v.property using 1
  ring

end ElevenTwenty.CauchyDiagonal
#print axioms ElevenTwenty.CauchyDiagonal.ratio_formula
#print axioms ElevenTwenty.CauchyDiagonal.row_entry
#print axioms ElevenTwenty.CauchyDiagonal.slope_residue
