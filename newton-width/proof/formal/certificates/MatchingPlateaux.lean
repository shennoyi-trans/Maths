import certificates.MatchingCorners
import certificates.EntropyPlateau

namespace ElevenTwenty.MatchingPlateaux
open MatchingCorners MatchingLog ConditionalMatching EntropyPlateau

noncomputable def alpha (err : Bool) : ℝ := if err then 2/3 else 5/8
noncomputable def slope (err : Bool) : ℝ := if err then 1/4 else 0
noncomputable def fee (err : Bool) : ℝ := if err then 3/1000 else 1/200

theorem terms_line (l a : ℕ) (z : ℚ) (err : Bool) :
    ((terms l a z err).map score).sum =
      line l (16-l) (alpha err) (slope err) (fee err) z (a/1000000) := by
  cases err <;> simp [terms,score,line,alpha,slope,fee] <;> ring

private theorem anchor_size (i : Fin 16) (err : Bool) :
    0<anchor i err ∧ 48 * anchor i err<1000000 := by
  cases err <;> fin_cases i <;> decide

/-- Both quantitative entropy budgets over every point of all sixteen plateau segments. -/
theorem all (i : Fin 16) (err : Bool) (t : ℝ) (ht : 0≤t) (ht1 : t≤1/48) :
    let l : ℝ := (i.val+1:ℕ)
    line l (16-l) (alpha err) (slope err) (fee err) t t<0 := by
  intro l
  let a := anchor i err
  let v : ℝ := a/1000000
  have low := endpoints i false err
  have high := endpoints i true err
  rw [terms_line] at low high
  have low' : line l (16-l) (alpha err) (slope err) (fee err) 0 v<0 := by simpa [l,v,a] using low
  have high' : line l (16-l) (alpha err) (slope err) (fee err) (1/48) v<0 := by simpa [l,v,a] using high
  have hl : 0<l := by dsimp [l]; positivity
  have hn : 0≤16-l := by
    have h : i.val+1≤16 := by omega
    exact sub_nonneg.mpr (by dsimp [l]; exact_mod_cast h)
  obtain ⟨ha,hub⟩ := anchor_size i err
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hub' : 48*(a:ℝ)<1000000 := by exact_mod_cast hub
  exact lt_of_le_of_lt (tangent l (16-l) (alpha err) (slope err) (fee err) t v hl hn
    (by linarith) (by cases err <;> norm_num [alpha]) (by cases err <;> norm_num [alpha])
    ht (by linarith) (by dsimp [v]; positivity) (by dsimp [v]; linarith))
    (interpolate _ _ _ _ _ _ _ ht ht1 low' high')

end ElevenTwenty.MatchingPlateaux
#print axioms ElevenTwenty.MatchingPlateaux.terms_line
#print axioms ElevenTwenty.MatchingPlateaux.all
