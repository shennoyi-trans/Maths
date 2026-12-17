module
public import ElevenTwenty.PacketBudget

@[expose] public section
namespace ElevenTwenty

theorem macroMixedFraction (p : ℚ) (hl : 6/25 ≤ p) (hu : p ≤ 19/25) :
    4/15 ≤ (3/2)*p*(1-p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem macroMinorityBudgets :
    (6/25 : ℚ) < 1/4-1/512 ∧
    (1/8192 : ℚ) < 1/4050-1/32768 ∧
    (1/4096 : ℚ) < 4/135-15/512-1/32768 := by norm_num

theorem farWindowBudgets :
    (33/64 : ℚ)*(31/32) < 1/2 ∧
    (1/340 : ℚ) < (1/64)*(7/8) ∧ (1/8 : ℚ) < 1/4 := by norm_num

end ElevenTwenty
