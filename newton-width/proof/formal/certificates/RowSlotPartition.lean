import certificates.PacketColumns
import certificates.CauchyReference

namespace ElevenTwenty.RowSlotPartition
open PacketColumns

variable {k t : ℕ} (h : Fin (256*R k t))
private abbrev coords := (@finProdFinEquiv 256 (R k t)).symm h
abbrev Weak := {j : Fin (256*R k t) // j.val%R k t ≠ h.val%R k t}
abbrev Classes := Fin 256 ⊕ Weak h

/-- The left summand is the entire strong residue class, and the right
    summand contains every remaining genuine local column exactly once. -/
noncomputable def slots : Classes h ≃ Fin (256*R k t) where
  toFun := Sum.elim (fun i => finProdFinEquiv (i,(coords h).2)) Subtype.val
  invFun j := if eq : j.val%R k t=h.val%R k t then .inl (finProdFinEquiv.symm j).1 else .inr ⟨j,eq⟩
  left_inv := by
    rintro (i|⟨j,ne⟩)
    · simp only [Sum.elim_inl]
      simp
    · simp [ne]
  right_inv := by
    intro j
    by_cases same : j.val%R k t=h.val%R k t
    · simp only [same,dite_eq_left,Sum.elim_inl]
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext same.symm)
    · simp [same]

theorem core : slots h (.inl (coords h).1)=h := finProdFinEquiv.apply_symm_apply h

private theorem diag (e h : ℕ) : CauchyReference.entry e h h=
    ((3+4*CauchyReference.parameter e:StrongRows.localRat):ℚ) := by
  rw [CauchyReference.entry_ratio,←CauchyReference.actual_slope]
  suffices z : StrongRows.ratio (2^e) h h=1 by rw [z,mul_one]
  unfold StrongRows.ratio
  push_cast
  rw [add_sub_cancel_right]
  exact div_self (by positivity)

theorem diagonal (k t : ℕ) (h : Fin (256*R k t)) :
    CauchyReference.entry (k+1+t) h.val (slots h (.inl (coords h).1)).val=
      ((3+4*CauchyReference.parameter (k+1+t):StrongRows.localRat):ℚ) := by rw [core,diag]

end ElevenTwenty.RowSlotPartition
#print axioms ElevenTwenty.RowSlotPartition.slots
#print axioms ElevenTwenty.RowSlotPartition.diagonal
