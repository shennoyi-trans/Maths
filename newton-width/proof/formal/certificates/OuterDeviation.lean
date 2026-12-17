import certificates.DyadicDeviation

namespace ElevenTwenty.OuterDeviation
open TorusAdjacency TorusRoleFibers
open scoped Classical

noncomputable def mark (p : Prop) : ℝ := if p then 1 else 0
noncomputable def chance {A : Type} (p : A → Prop) := (Nat.card {a // p a}:ℝ) / Nat.card A

theorem chance_eq {A : Type} [Fintype A] (p : A → Prop) :
    chance p = (∑ a, mark (p a)) / (Nat.card A : ℝ) := by
  classical
  unfold chance
  congr 1
  simp [mark,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num

theorem union {A J : Type} [Fintype A] [Fintype J] (p : A → Prop) (q : J → A → Prop)
    (cover : ∀ a, p a → ∃ j, q j a) : chance p ≤ ∑ j, chance (q j) := by
  classical
  simp only [chance_eq]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : p a
  · obtain ⟨j,hj⟩ := cover a hp
    have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => mark (q j a))
      (fun l _ => nonneg _) (Finset.mem_univ j)
    simpa [mark,hj,hp] using le
  · simp [mark,hp]

abbrev Bits (x y n : ℕ) := Fin n → Location x y → Bit

theorem table_union {A J : Type} [Fintype A] [Fintype J] (p : J → A → Prop) {B : ℝ}
    (tails : ∀ j,chance (p j)≤B) :
    chance (fun a => ∃ j, p j a) ≤ Fintype.card J * B := by
  apply (union _ p (fun _ h => h)).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => tails j)

/-- Only single-slice tails under independent role words are assumed.
    The conclusion concerns the joint law on the original physical cycles. -/
theorem physical (x y n k : ℕ) (hk : 0<k) (m t : ℝ) (hm : 0<m) (ht : 0≤t)
    (score : Fin 3 → ℕ → Bits x y n → ℝ)
    (single : ∀ i (r : Fin k),
      chance (fun w => (t/3)*DyadicDeviation.weight r ≤ score i r w) ≤
      Real.exp (-(((t/3)*DyadicDeviation.weight r)^2/(2*(m/(3*2^(r.val+1))))))) :
    chance (fun v : Cycles x y n => t ≤ ∑ i, ∑ r ∈ Finset.range k, score i r (readRole x y n i v)) ≤
      ∑ i : Fin 3, ∑ _ : Fin k, (2:ℝ)^(n*(orbitCount x y i-1))*Real.exp (-(49*t^2/(1728*m))) := by
  classical
  let E (j : Fin 3 × Fin k) (v : Cycles x y n) :=
    (t/3)*DyadicDeviation.weight j.2 ≤ score j.1 j.2 (readRole x y n j.1 v)
  apply (union _ E ?_).trans
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro r _
    let w := fun a : Bits x y n => mark ((t/3)*DyadicDeviation.weight r ≤ score i r a)
    have compare := RoleLaw.expectation x y n i w (fun _ => nonneg _)
    have tail := (single i r).trans (Real.exp_le_exp.mpr (neg_le_neg (DyadicDeviation.exponent r hm (t:=t))))
    rw [chance_eq] at tail ⊢
    exact compare.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  · intro v hv
    obtain ⟨i,r,hr,large⟩ := DyadicDeviation.some_slice hk (fun i r => score i r (readRole x y n i v)) ht hv
    exact ⟨(i,⟨r,hr⟩),large⟩

end ElevenTwenty.OuterDeviation
#print axioms ElevenTwenty.OuterDeviation.table_union
#print axioms ElevenTwenty.OuterDeviation.physical
