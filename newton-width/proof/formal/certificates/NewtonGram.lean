import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.NewtonGram

/-- A full dyadic tile contains two equal copies of every retained
binomial row after reduction modulo two. -/
theorem choose_half_shift (e j k : ℕ) (hk : k < 2^e) :
    ((2^e+j).choose k : ZMod 2) = (j.choose k : ZMod 2) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_zero, Nat.choose_zero_succ, Nat.cast_zero]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.prime_two.dvd_choose_pow (Nat.succ_ne_zero _) (Nat.ne_of_lt hk))
  | succ j ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add,
        ih k (by omega), ih (k+1) hk]

theorem full_tile_bias (e k : ℕ) (hk : k < 2^e) :
    (∑ j ∈ Finset.range (2^e+2^e), (j.choose k : ZMod 2)) = 0 := by
  rw [Finset.sum_range_add]
  simp_rw [choose_half_shift e _ k hk]
  exact ZModModule.add_self _

theorem full_tile_gram (e k l : ℕ) (hk : k < 2^e) (hl : l < 2^e) :
    (∑ j ∈ Finset.range (2^e+2^e), (j.choose k : ZMod 2) * (j.choose l : ZMod 2)) = 0 := by
  rw [Finset.sum_range_add]
  simp_rw [choose_half_shift e _ k hk, choose_half_shift e _ l hl]
  exact ZModModule.add_self _

/-- A legal odd source slot in any packet window gives precisely the
unshifted Pascal coefficient for each retained even Newton mode. -/
theorem odd_window_entry (e w j b : ℕ) (hb : b < 2^e) :
    ((2*(w*2^e+j)+1).choose (2*b) : ZMod 2) = (j.choose b : ZMod 2) := by
  have low (t : ℕ) : ((2*t+1).choose (2*b) : ZMod 2) = (t.choose b : ZMod 2) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2*t+1) (k:=2*b)
    simpa [show (2*t+1)%2=1 by omega, show (2*b)%2=0 by omega,
      show (2*t+1)/2=t by omega, show (2*b)/2=b by omega] using h
  rw [low]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.succ_mul, show w*2^e+2^e+j=2^e+(w*2^e+j) by ac_rfl, choose_half_shift e _ b hb]
    exact ih

end ElevenTwenty.NewtonGram
#print axioms ElevenTwenty.NewtonGram.choose_half_shift
#print axioms ElevenTwenty.NewtonGram.full_tile_bias
#print axioms ElevenTwenty.NewtonGram.full_tile_gram
#print axioms ElevenTwenty.NewtonGram.odd_window_entry
