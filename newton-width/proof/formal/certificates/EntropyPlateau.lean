import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.EntropyPlateau
open Real

noncomputable def rel (x y : ℝ) := x*(log x-log y)
noncomputable def bern (x y : ℝ) := rel x y + rel (1-x) (1-y)

private theorem perspective {x y : ℝ} (hy : 0<y) : rel x y = y*((x/y)*log (x/y)) := by
  by_cases h : x=0
  · simp [rel,h]
  rw [rel,log_div h hy.ne']
  field_simp

private theorem scale (a x y : ℝ) (hy : y≠0) : rel (a*x) (a*y)=a*rel x y := by
  by_cases ha : a=0
  · simp [rel,ha]
  by_cases hx : x=0
  · simp [rel,hx]
  simp only [rel,log_mul ha hx,log_mul ha hy]
  ring

private theorem contract_add {x y a : ℝ} (hx : 0≤x) (hy : 0<y) (ha : 0<a) :
    rel (x+a) (y+a) ≤ rel x y := by
  let s := y+a
  have hs : 0<s := add_pos hy ha
  have h := Real.convexOn_mul_log.2 (show x/y∈Set.Ici 0 from div_nonneg hx hy.le)
    (Set.mem_Ici.mpr (zero_le_one : (0:ℝ)≤1)) (div_nonneg hy.le hs.le) (div_nonneg ha.le hs.le)
    (show y/s+a/s=1 by dsimp [s]; field_simp)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero,mul_one] at h
  have ratio : y/s*(x/y)+a/s=(x+a)/s := by field_simp
  rw [ratio] at h
  rw [perspective (add_pos hy ha),perspective hy]
  have scaled := mul_le_mul_of_nonneg_left h hs.le
  convert scaled using 1; field_simp [s]

theorem nonneg {x y : ℝ} (hx : 0≤x) (h1 : x<1) (hy : 0<y) (hy1 : y<1) : 0≤bern x y := by
  have aux (a b : ℝ) (ha : 0≤a) (hb : 0<b) : a-b≤rel a b := by
    by_cases zero : a=0
    · simp [zero,rel,hb.le]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb (lt_of_le_of_ne ha (Ne.symm zero)))
    rw [log_div hb.ne' zero] at hlog
    have bound := mul_le_mul_of_nonneg_right hlog ha
    simp only [sub_mul,div_mul_cancel₀ _ zero,one_mul] at bound
    unfold rel
    linarith
  unfold bern
  linarith only [aux x y hx hy,aux (1-x) (1-y) (by linarith) (by linarith)]

theorem thinning {x y a : ℝ} (hx1 : x<1) (hy : 0<y) (hy1 : y<1)
    (ha : 0≤a) (ha1 : a<1) : bern (a*x) (a*y) ≤ a * bern x y := by
  by_cases zero : a=0
  · simp [zero,bern,rel]
  have ha' := lt_of_le_of_ne ha (Ne.symm zero)
  have h := contract_add (x:=a*(1-x)) (y:=a*(1-y)) (a:=1-a)
    (by positivity) (by positivity) (by linarith)
  rw [show a*(1-x)+(1-a)=1-a*x by ring,show a*(1-y)+(1-a)=1-a*y by ring,
    scale a (1-x) (1-y) (by linarith)] at h
  unfold bern
  rw [scale a x y hy.ne',mul_add]
  linarith

noncomputable def line (l n alpha slope fee t v : ℝ) :=
  ((l-1)*((1-n*t)/l)+slope*(1-(1-n*t)/l)-fee)*log 2+
  (l-1)/16*log (3/2)-n*t*log (16*v)-n*(1/16-t)*log (1-16*v)+
  alpha*((1-n*t)*log ((1-n*v)/l)+n*t*log v)

theorem tangent (l n alpha slope fee t v : ℝ) (hl : 0<l) (hn : 0≤n) (hn1 : n<16)
    (halpha : 0≤alpha) (ha1 : alpha≤1) (ht : 0≤t) (ht1 : 16*t<1) (hv : 0<v) (hv1 : 16*v<1) :
    line l n alpha slope fee t t ≤ line l n alpha slope fee t v := by
  have nt : 0<1-n*t := by linarith [mul_le_mul_of_nonneg_right hn1.le ht]
  have nv : 0<1-n*v := by linarith [mul_le_mul_of_nonneg_right hn1.le hv.le]
  have difference : line l n alpha slope fee t t-line l n alpha slope fee t v =
      alpha*bern (n*t) (n*v)-(n/16)*bern (16*t) (16*v) := by
    unfold line bern
    rw [scale n t v hv.ne']
    simp only [rel,log_div nt.ne' hl.ne',log_div nv.ne' hl.ne']
    ring
  have thin := thinning ht1 (by positivity : 0<16*v) hv1 (by positivity : 0≤n/16) (by linarith : n/16<1)
  rw [show n/16*(16*t)=n*t by ring,show n/16*(16*v)=n*v by ring] at thin
  have nn := nonneg (show 0≤16*t by positivity) ht1 (by positivity : 0<16*v) hv1
  have penalty : alpha*bern (n*t) (n*v) ≤ (n/16)*bern (16*t) (16*v) :=
    (mul_le_mul_of_nonneg_left thin halpha).trans (mul_le_of_le_one_left (by positivity) ha1)
  linarith only [difference,penalty]

theorem interpolate (l n alpha slope fee t v : ℝ) (ht : 0≤t) (ht1 : t≤1/48)
    (low : line l n alpha slope fee 0 v<0) (high : line l n alpha slope fee (1/48) v<0) :
    line l n alpha slope fee t v<0 := by
  let A := line l n alpha slope fee 0 v
  let B := line l n alpha slope fee (1/48) v
  have eq : line l n alpha slope fee t v=(1-48*t)*A+(48*t)*B := by unfold A B line; ring
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left A B) (show 0≤1-48*t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right A B) (show 0≤48*t by positivity)
  rw [eq]
  linarith only [h₁,h₂,(max_lt low high : max A B<0)]

end ElevenTwenty.EntropyPlateau
#print axioms ElevenTwenty.EntropyPlateau.thinning
#print axioms ElevenTwenty.EntropyPlateau.tangent
#print axioms ElevenTwenty.EntropyPlateau.interpolate
