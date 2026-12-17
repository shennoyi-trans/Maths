import Mathlib.Tactic.NormNum

namespace ElevenTwenty.ConditionalMatching

set_option Elab.async false

def terms (l anchor : Nat) (z : ℚ) (error : Bool) : List (ℚ × ℚ) :=
  let L : ℚ := l
  let n := 16-L
  let t : ℚ := anchor/1000000
  let p := (1-n*t)/L
  let alpha : ℚ := if error then 2/3 else 5/8
  let cap : ℚ := if error then 3/1000 else 1/200
  let slope : ℚ := if error then 1/4 else 0
  [(2, (L-1)*(1-n*z)/L+slope*(1-(1-n*z)/L)-cap), (3/2,(L-1)/16),
   (16*t,-n*z), (1-16*t,-n*(1/16-z)),
   (p,alpha*(1-n*z)), (t,alpha*n*z)]

def check (l anchor : Nat) (z : ℚ) (scale : Nat) (error : Bool) : Bool := Id.run do
  if !(0 < scale && 1 ≤ l && l ≤ 16 && 0 < anchor && 48*anchor < 1000000) then return false
  let mut left := 1
  let mut right := 1
  for (x,c) in terms l anchor z error do
    let e := c*scale
    if !(0 < x && e.den == 1) then return false
    let k := e.num.natAbs
    let a := x.num.natAbs
    let b := x.den
    left := left * (if e < 0 then b else a)^k
    right := right * (if e < 0 then a else b)^k
  return left < right

theorem corner_0 : check 1 609 0 400 false = true := by decide +kernel

theorem corner_1 : check 1 609 (1/48) 3200 false = true := by decide +kernel

theorem corner_2 : check 2 765 0 400 false = true := by decide +kernel

theorem corner_3 : check 2 765 (1/48) 4800 false = true := by decide +kernel

theorem corner_4 : check 3 1094 0 1200 false = true := by decide +kernel

theorem corner_5 : check 3 1094 (1/48) 28800 false = true := by decide +kernel

theorem corner_6 : check 4 1498 0 400 false = true := by decide +kernel

theorem corner_7 : check 4 1498 (1/48) 800 false = true := by decide +kernel

theorem corner_8 : check 5 1952 0 400 false = true := by decide +kernel

theorem corner_9 : check 5 1952 (1/48) 9600 false = true := by decide +kernel

theorem corner_10 : check 6 2452 0 1200 false = true := by decide +kernel

theorem corner_11 : check 6 2452 (1/48) 14400 false = true := by decide +kernel

theorem corner_12 : check 7 2992 0 2800 false = true := by decide +kernel

theorem corner_13 : check 7 2992 (1/48) 22400 false = true := by decide +kernel

theorem corner_14 : check 8 3568 0 400 false = true := by decide +kernel

theorem corner_15 : check 8 3568 (1/48) 1200 false = true := by decide +kernel

theorem corner_16 : check 9 4177 0 3600 false = true := by decide +kernel

theorem corner_17 : check 9 4177 (1/48) 86400 false = true := by decide +kernel

theorem corner_18 : check 10 4819 0 400 false = true := by decide +kernel

theorem corner_19 : check 10 4819 (1/48) 1600 false = true := by decide +kernel

theorem corner_20 : check 11 5488 0 4400 false = true := by decide +kernel

theorem corner_21 : check 11 5488 (1/48) 105600 false = true := by decide +kernel

theorem corner_22 : check 12 6186 0 1200 false = true := by decide +kernel

theorem corner_23 : check 12 6186 (1/48) 7200 false = true := by decide +kernel

theorem corner_24 : check 13 6908 0 5200 false = true := by decide +kernel

theorem corner_25 : check 13 6908 (1/48) 41600 false = true := by decide +kernel

theorem corner_26 : check 14 7654 0 2800 false = true := by decide +kernel

theorem corner_27 : check 14 7654 (1/48) 33600 false = true := by decide +kernel

theorem corner_28 : check 15 8423 0 1200 false = true := by decide +kernel

theorem corner_29 : check 15 8423 (1/48) 28800 false = true := by decide +kernel

theorem corner_30 : check 16 10000 0 400 false = true := by decide +kernel

theorem corner_31 : check 16 10000 (1/48) 400 false = true := by decide +kernel

theorem corner_32 : check 1 408 0 6000 true = true := by decide +kernel

theorem corner_33 : check 1 408 (1/48) 24000 true = true := by decide +kernel

theorem corner_34 : check 2 444 0 6000 true = true := by decide +kernel

theorem corner_35 : check 2 444 (1/48) 72000 true = true := by decide +kernel

theorem corner_36 : check 3 644 0 6000 true = true := by decide +kernel

theorem corner_37 : check 3 644 (1/48) 72000 true = true := by decide +kernel

theorem corner_38 : check 4 915 0 6000 true = true := by decide +kernel

theorem corner_39 : check 4 915 (1/48) 24000 true = true := by decide +kernel

theorem corner_40 : check 5 1242 0 6000 true = true := by decide +kernel

theorem corner_41 : check 5 1242 (1/48) 72000 true = true := by decide +kernel

theorem corner_42 : check 6 1618 0 6000 true = true := by decide +kernel

theorem corner_43 : check 6 1618 (1/48) 72000 true = true := by decide +kernel

theorem corner_44 : check 7 2037 0 42000 true = true := by decide +kernel

theorem corner_45 : check 7 2037 (1/48) 168000 true = true := by decide +kernel

theorem corner_46 : check 8 2491 0 12000 true = true := by decide +kernel

theorem corner_47 : check 8 2491 (1/48) 72000 true = true := by decide +kernel

theorem corner_48 : check 9 2973 0 18000 true = true := by decide +kernel

theorem corner_49 : check 9 2973 (1/48) 216000 true = true := by decide +kernel

theorem corner_50 : check 10 3477 0 6000 true = true := by decide +kernel

theorem corner_51 : check 10 3477 (1/48) 24000 true = true := by decide +kernel

theorem corner_52 : check 11 3994 0 66000 true = true := by decide +kernel

theorem corner_53 : check 11 3994 (1/48) 792000 true = true := by decide +kernel

theorem corner_54 : check 12 4519 0 6000 true = true := by decide +kernel

theorem corner_55 : check 12 4519 (1/48) 72000 true = true := by decide +kernel

theorem corner_56 : check 13 5045 0 78000 true = true := by decide +kernel

theorem corner_57 : check 13 5045 (1/48) 312000 true = true := by decide +kernel

theorem corner_58 : check 14 5567 0 42000 true = true := by decide +kernel

theorem corner_59 : check 14 5567 (1/48) 504000 true = true := by decide +kernel

theorem corner_60 : check 15 6080 0 6000 true = true := by decide +kernel

theorem corner_61 : check 15 6080 (1/48) 72000 true = true := by decide +kernel

theorem corner_62 : check 16 6582 0 24000 true = true := by decide +kernel

theorem corner_63 : check 16 6582 (1/48) 24000 true = true := by decide +kernel

theorem budgets :
    (1/8:ℚ)*(2/3-5/8)-1/200-3/65536-1/2^40 > 1/8192 ∧
    1/(2^30*192:ℚ)-1/2^45 > 1/2^39 ∧
    (1/320:ℚ)-3/1000-3/65536-1/2^40 > 1/16384 := by norm_num

theorem small_error_budgets :
    12*(3/80+1/2048 : ℚ) < 1/2 ∧
    1+16*(3/80+1/2048 : ℚ) < 81/50 ∧
    5/8+4*(3/80+1/2048 : ℚ) < 25/32 ∧
    ((13/15:ℚ)-7/10-3/20)/3-1/2^40 > 1/256 ∧
    (1/(9*2048^2:ℚ))-1/2^45 > 1/2^26 := by norm_num

theorem small_error_logs :
    16*(80:ℕ)^80 < 2^12*79^79 ∧ (81:ℕ)^10 < 2^7*50^10 ∧
    2*(25:ℕ)^3 < 32^3 := by decide +kernel

end ElevenTwenty.ConditionalMatching

#print axioms ElevenTwenty.ConditionalMatching.corner_0
#print axioms ElevenTwenty.ConditionalMatching.corner_1
#print axioms ElevenTwenty.ConditionalMatching.corner_2
#print axioms ElevenTwenty.ConditionalMatching.corner_3
#print axioms ElevenTwenty.ConditionalMatching.corner_4
#print axioms ElevenTwenty.ConditionalMatching.corner_5
#print axioms ElevenTwenty.ConditionalMatching.corner_6
#print axioms ElevenTwenty.ConditionalMatching.corner_7
#print axioms ElevenTwenty.ConditionalMatching.corner_8
#print axioms ElevenTwenty.ConditionalMatching.corner_9
#print axioms ElevenTwenty.ConditionalMatching.corner_10
#print axioms ElevenTwenty.ConditionalMatching.corner_11
#print axioms ElevenTwenty.ConditionalMatching.corner_12
#print axioms ElevenTwenty.ConditionalMatching.corner_13
#print axioms ElevenTwenty.ConditionalMatching.corner_14
#print axioms ElevenTwenty.ConditionalMatching.corner_15
#print axioms ElevenTwenty.ConditionalMatching.corner_16
#print axioms ElevenTwenty.ConditionalMatching.corner_17
#print axioms ElevenTwenty.ConditionalMatching.corner_18
#print axioms ElevenTwenty.ConditionalMatching.corner_19
#print axioms ElevenTwenty.ConditionalMatching.corner_20
#print axioms ElevenTwenty.ConditionalMatching.corner_21
#print axioms ElevenTwenty.ConditionalMatching.corner_22
#print axioms ElevenTwenty.ConditionalMatching.corner_23
#print axioms ElevenTwenty.ConditionalMatching.corner_24
#print axioms ElevenTwenty.ConditionalMatching.corner_25
#print axioms ElevenTwenty.ConditionalMatching.corner_26
#print axioms ElevenTwenty.ConditionalMatching.corner_27
#print axioms ElevenTwenty.ConditionalMatching.corner_28
#print axioms ElevenTwenty.ConditionalMatching.corner_29
#print axioms ElevenTwenty.ConditionalMatching.corner_30
#print axioms ElevenTwenty.ConditionalMatching.corner_31
#print axioms ElevenTwenty.ConditionalMatching.corner_32
#print axioms ElevenTwenty.ConditionalMatching.corner_33
#print axioms ElevenTwenty.ConditionalMatching.corner_34
#print axioms ElevenTwenty.ConditionalMatching.corner_35
#print axioms ElevenTwenty.ConditionalMatching.corner_36
#print axioms ElevenTwenty.ConditionalMatching.corner_37
#print axioms ElevenTwenty.ConditionalMatching.corner_38
#print axioms ElevenTwenty.ConditionalMatching.corner_39
#print axioms ElevenTwenty.ConditionalMatching.corner_40
#print axioms ElevenTwenty.ConditionalMatching.corner_41
#print axioms ElevenTwenty.ConditionalMatching.corner_42
#print axioms ElevenTwenty.ConditionalMatching.corner_43
#print axioms ElevenTwenty.ConditionalMatching.corner_44
#print axioms ElevenTwenty.ConditionalMatching.corner_45
#print axioms ElevenTwenty.ConditionalMatching.corner_46
#print axioms ElevenTwenty.ConditionalMatching.corner_47
#print axioms ElevenTwenty.ConditionalMatching.corner_48
#print axioms ElevenTwenty.ConditionalMatching.corner_49
#print axioms ElevenTwenty.ConditionalMatching.corner_50
#print axioms ElevenTwenty.ConditionalMatching.corner_51
#print axioms ElevenTwenty.ConditionalMatching.corner_52
#print axioms ElevenTwenty.ConditionalMatching.corner_53
#print axioms ElevenTwenty.ConditionalMatching.corner_54
#print axioms ElevenTwenty.ConditionalMatching.corner_55
#print axioms ElevenTwenty.ConditionalMatching.corner_56
#print axioms ElevenTwenty.ConditionalMatching.corner_57
#print axioms ElevenTwenty.ConditionalMatching.corner_58
#print axioms ElevenTwenty.ConditionalMatching.corner_59
#print axioms ElevenTwenty.ConditionalMatching.corner_60
#print axioms ElevenTwenty.ConditionalMatching.corner_61
#print axioms ElevenTwenty.ConditionalMatching.corner_62
#print axioms ElevenTwenty.ConditionalMatching.corner_63
#print axioms ElevenTwenty.ConditionalMatching.budgets
#print axioms ElevenTwenty.ConditionalMatching.small_error_budgets
#print axioms ElevenTwenty.ConditionalMatching.small_error_logs
