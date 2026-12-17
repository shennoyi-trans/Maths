import certificates.FiniteSliceTail
import certificates.PacketSliceWords

namespace ElevenTwenty.PacketConcentration
open TorusAdjacency PacketSliceWords PascalSliceLaw OuterDeviation
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem chance_second {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [Nonempty R]
    (e : A ≃ R × B) (p : B → Prop) :
    chance (fun a => p (e a).2) = chance p := by
  simp only [chance_eq]
  rw [← Equiv.sum_comp e.symm (fun a => mark (p (e a).2)),Nat.card_congr e,Nat.card_prod]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card,Nat.cast_mul]
  have hr : (Fintype.card R:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=R)).ne'
  field_simp

private theorem transported {A I R U : Type} [Fintype A] [Fintype I] [Fintype R] [Fintype U]
    [Nonempty A] [Nonempty I] [Nonempty R] (e : U ≃ R × (I → A)) (f : I → A → ℝ)
    (bounds : ∀ i a, |f i a|≤1) (means : ∀ i, ∑ a, f i a=0) {t : ℝ} (ht : 0≤t) :
    chance (fun w => t ≤ ∑ i, f i ((e w).2 i)) ≤ Real.exp (-(t^2/(2*Fintype.card I))) := by
  rw [chance_second e (fun w => t ≤ ∑ i, f i (w i))]
  exact FiniteSliceTail.hoeffding f bounds means ht

variable {V P : Type}

private def place (r h : ℕ) (e : V ≃ P × Slots r h) :
    (Fin 4 → V → Bit) ≃ (P → Fin 4 → Slots r h → Bit) where
  toFun w p j a := w j (e.symm (p,a))
  invFun v j l := v (e l).1 j (e l).2
  left_inv w := by ext j l; change w j (e.symm (e l)) = _; rw [e.symm_apply_apply]
  right_inv v := by ext p j a; simp

def paired (r h : ℕ) (e : V ≃ P × Slots r h) (w : Fin 4 → V → Bit) (i : P × Fin h) : Pair :=
  (fun j => w j (e.symm (i.1,selected r h i.2)),
   fun j => (NewtonIncidenceRank.pascal (2^r*(2*h))).mulVec (fun a => w j (e.symm (i.1,a))) (selected r h i.2))

/-- The whole arithmetic slice across all packets of a single role, under
    independent physical input symbols. The table may vary at every slot. -/
theorem iid_tail [Fintype V] [Fintype P] [Nonempty P] (r h : ℕ) [NeZero h]
    (e : V ≃ P × Slots r h) (f : P × Fin h → Pair → ℝ)
    (bound : ∀ i a, |f i a|≤1) (center : ∀ i, ∑ a, f i a=0) {t : ℝ} (ht : 0≤t) :
    chance (fun w : Fin 4 → V → Bit => t≤∑ i, f i (paired r h e w i)) ≤
      Real.exp (-(t^2/(2*Fintype.card (P × Fin h)))) := by
  let eq := (place r h e).trans (allPackets P r h)
  have obs (w : Fin 4 → V → Bit) (i : P × Fin h) : (eq w).2 i=paired r h e w i :=
    observation r h (place r h e w) i.1 i.2
  simpa only [obs] using transported eq f bound center ht

end ElevenTwenty.PacketConcentration
#print axioms ElevenTwenty.PacketConcentration.iid_tail
