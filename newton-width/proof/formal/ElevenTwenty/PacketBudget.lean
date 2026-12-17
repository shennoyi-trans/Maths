module
public import ElevenTwenty.ShorteningBudget

@[expose] public section
namespace ElevenTwenty

/-- Exact budgets for the conditional 64-slot and 128-slot scalar criteria. -/
theorem fixed_packet_scalar_budgets :
    (3/320 : ℚ) + 1/9216 + 1/78336 < 1/96 ∧
    (1/128 : ℚ) + 1/9216 + 1/78336 < 1/96 ∧
    (3 : ℕ)^5 < 2^8 := by norm_num

/-- Full-symbol classification and role-kernel costs for eight replicas. -/
theorem fixed_packet_eight_cost :
    (425 : ℚ)/(255*1536) + (8/3)/6144 = 7/4608 := by norm_num

/-- Small exact certificate used in the growing bulk norm obstruction. -/
theorem cap_weight_certificate : (2 : ℕ)^23 < 5^10 := by norm_num

theorem cap_44_counts :
    Nat.choose 44 3 = 13244 ∧
    1 + 44 + Nat.choose 44 2 = 991 ∧
    3 * Nat.choose 44 3 = 40 * (1 + 44 + Nat.choose 44 2) + 92 := by
  norm_num [Nat.choose]

/-- The polynomial comparison controlling the cap obstruction persists. -/
theorem cap_polynomial_margin (e : ℕ) (he : 44 ≤ e) :
    43*e^2 + 38*e + 80 < e^3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  nlinarith [Nat.zero_le (t*t*t), Nat.zero_le (t*t)]

end ElevenTwenty
