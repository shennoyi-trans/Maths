import certificates.ConditionalMatching
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.MatchingLog
open ConditionalMatching

abbrev Row := ℚ × ℚ

def up (x e : ℚ) := (if e<0 then x.den else x.num.natAbs)^e.num.natAbs
def down (x e : ℚ) := (if e<0 then x.num.natAbs else x.den)^e.num.natAbs
noncomputable def score (p : Row) := (p.2:ℝ)*Real.log (p.1:ℝ)

/-- Same integer loop as ConditionalMatching.check, with explicit initial accumulators. -/
def evaluate (rows : List Row) (scale left right : ℕ) : Bool := Id.run do
  let mut l := left
  let mut r := right
  for (x,c) in rows do
    let e := c*scale
    if !(0 < x && e.den == 1) then return false
    l := l*up x e
    r := r*down x e
  return l<r

theorem positive_factors (x e : ℚ) (hx : 0<x) : 0<up x e ∧ 0<down x e := by
  have num : x.num.natAbs≠0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hx).ne'
  have den := x.den_pos
  unfold up down
  split <;> exact ⟨pow_pos (by omega) _,pow_pos (by omega) _⟩

private theorem abs_num {x : ℚ} (hx : 0<x) : (x.num.natAbs:ℝ)=(x.num:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast (Rat.num_pos.mpr hx).le)]

theorem log_factors (x e : ℚ) (hx : 0<x) (integer : e.den=1) :
    Real.log (up x e:ℝ)-Real.log (down x e:ℝ)=(e:ℝ)*Real.log (x:ℝ) := by
  have den : (x.den:ℝ)≠0 := by exact_mod_cast x.den_pos.ne'
  have num : (x.num:ℝ)≠0 := by exact_mod_cast (Rat.num_pos.mpr hx).ne'
  have logx : Real.log (x:ℝ)=Real.log (x.num:ℝ)-Real.log (x.den:ℝ) := by
    rw [Rat.cast_def,Real.log_div num den]
  have en : (e:ℝ)=(e.num:ℝ) := by rw [Rat.cast_def,integer]; simp
  by_cases h : e<0
  · have hi : (e.num:ℝ)<0 := by rw [← en]; exact_mod_cast h
    simp only [up,down,h,ite_true,Nat.cast_pow,Real.log_pow,abs_num hx,logx,en]
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg hi]
    ring
  · have hi : 0≤(e.num:ℝ) := by rw [← en]; exact_mod_cast (le_of_not_gt h)
    simp only [up,down,h,ite_false,Nat.cast_pow,Real.log_pow,abs_num hx,logx,en]
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hi]
    ring

private theorem cons (x c : ℚ) (rows : List Row) (s l r : ℕ) :
    evaluate ((x,c)::rows) s l r =
      if 0<x ∧ (c*s).den=1 then evaluate rows s (l*up x (c*s)) (r*down x (c*s)) else false := by
  by_cases h : 0<x ∧ (c*s).den=1
  · simp [evaluate,List.forIn_cons,h,not_le.mpr h.1]
  · have bad : x≤0 ∨ (c*s).den≠1 := by grind
    simp [evaluate,List.forIn_cons,h,bad]

theorem sound (rows : List Row) (s l r : ℕ) (hl : 0<l) (hr : 0<r)
    (ok : evaluate rows s l r=true) :
    (s:ℝ)*(rows.map score).sum+Real.log (l:ℝ)<Real.log (r:ℝ) := by
  induction rows generalizing l r with
  | nil =>
    have lt : l<r := by simpa [evaluate] using ok
    simpa using Real.log_lt_log (by exact_mod_cast hl : 0<(l:ℝ)) (by exact_mod_cast lt : (l:ℝ)<r)
  | cons p rows ih =>
    obtain ⟨x,c⟩ := p
    rw [cons] at ok
    split at ok
    next h =>
      obtain ⟨hu,hd⟩ := positive_factors x (c*s) h.1
      have lt := ih _ _ (Nat.mul_pos hl hu) (Nat.mul_pos hr hd) ok
      have factors := log_factors x (c*s) h.1 h.2
      simp only [Nat.cast_mul] at lt
      rw [Real.log_mul (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hu.ne'),
        Real.log_mul (Nat.cast_ne_zero.mpr hr.ne') (Nat.cast_ne_zero.mpr hd.ne')] at lt
      simp only [List.map_cons,List.sum_cons,score,mul_add]
      push_cast at factors
      linarith only [lt,factors]
    next => contradiction

theorem from_check {l a s : ℕ} {z : ℚ} {err : Bool} (h : check l a z s err=true) :
    ((terms l a z err).map score).sum<0 := by
  unfold check at h
  split at h
  next => contradiction
  next valid =>
    have hs : 0<s := by by_contra! bad; simp [show s=0 by omega] at valid
    have ok : evaluate (terms l a z err) s 1 1=true := h
    have lt := sound _ _ _ _ Nat.zero_lt_one Nat.zero_lt_one ok
    simp only [Nat.cast_one,Real.log_one,add_zero] at lt
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (by positivity) hn)) lt

end ElevenTwenty.MatchingLog
#print axioms ElevenTwenty.MatchingLog.log_factors
#print axioms ElevenTwenty.MatchingLog.sound
#print axioms ElevenTwenty.MatchingLog.from_check
