import certificates.BalancedTransfer

namespace ElevenTwenty.LayoutFrameTransfer
open scoped Classical

variable {L J F V U : Type} [Fintype L] [Field F] [Fintype F]
  [AddCommGroup V] [Module F V] [Finite V] [AddCommGroup U] [Module F U]
  (syndrome : L → J → V →ₗ[F] U) (allowed : L → J → Prop)

/-- The same independent frame may work for several cuts of the same layout.
    Its contribution to this fiber is one. -/
abbrev Witness (s : L) := {v : Fin 4 → V // LinearIndependent F v ∧
  ∃ j : J,allowed s j ∧ ∀ i,syndrome s j (v i)=0}

private def fromCut {s : L} {j : J} (ok : allowed s j) :
    CompatibleFrame (syndrome s j) 4 ↪ Witness syndrome allowed s where
  toFun v := ⟨v.val,v.property.1,j,ok,v.property.2⟩
  inj' _ _ eq := Subtype.ext (congrArg (fun w : Witness syndrome allowed s => w.val) eq)

variable (cap : ℕ)
abbrev Bad := {s : L // ∃ j,allowed s j ∧ Module.finrank F (syndrome s j).range ≤ cap}
abbrev Frames (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  {v : Fin 4 → V // LinearIndependent F v}

/-- Clearing denominators gives the transfer directly in counts. The frame
    law is uniform on independent frames of the fixed physical cycle space. -/
theorem bad_count (binary : Fintype.card F=2) (room : cap+4≤Module.finrank F V) :
    Nat.card (Bad syndrome allowed cap)*(315*Nat.card (Frames F V)) ≤
      1024*(∑ s : L,Nat.card (Witness syndrome allowed s))*(2^cap)^4 := by
  classical
  let B := Bad syndrome allowed cap
  let _ : Fintype B := Fintype.ofFinite _
  have each (s : B) : 315*Nat.card (Frames F V) ≤ 1024*Nat.card (Witness syndrome allowed s.val)*(2^cap)^4 := by
    obtain ⟨j,ok,small⟩ := s.property
    have dim := (syndrome s.val j).finrank_range_add_finrank_ker
    have minKer : 4≤Module.finrank F (syndrome s.val j).ker := by omega
    apply (BalancedTransfer.compatible_four_lower binary _ minKer).trans
    have inc := Nat.card_le_card_of_injective (fromCut syndrome allowed ok) (fromCut syndrome allowed ok).injective
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ inc)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) small) _)
  have counted := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each s)
  have below : (∑ s : B,Nat.card (Witness syndrome allowed s.val)) ≤ ∑ s : L,Nat.card (Witness syndrome allowed s) :=
    Finset.sum_le_sum_of_injOn (fun s : B => s.val) Subtype.val_injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  calc
    _ = ∑ _ : B,315*Nat.card (Frames F V) := by
      have hc : Nat.card (Bad syndrome allowed cap)=Fintype.card B := Nat.card_eq_fintype_card
      rw [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      congr!
    _ ≤ _ := counted
    _ = 1024*(∑ s : B,Nat.card (Witness syndrome allowed s.val))*(2^cap)^4 := by
      rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 below)

theorem one_layout (binary : Fintype.card F=2) (room : cap+4≤Module.finrank F V)
    (few : 1024*(∑ s : L,Nat.card (Witness syndrome allowed s))*(2^cap)^4 <
      Fintype.card L*(315*Nat.card (Frames F V))) :
    ∃ s : L,∀ j,allowed s j → cap<Module.finrank F (syndrome s j).range := by
  classical
  by_contra! none
  let e : Bad syndrome allowed cap ≃ L := Equiv.subtypeUnivEquiv (fun s => none s)
  have card := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α:=L)] at card
  have impossible := (bad_count syndrome allowed cap binary room).trans_lt few
  rw [card] at impossible
  exact (lt_irrefl _ impossible)

end ElevenTwenty.LayoutFrameTransfer
#print axioms ElevenTwenty.LayoutFrameTransfer.bad_count
#print axioms ElevenTwenty.LayoutFrameTransfer.one_layout
