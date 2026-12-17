import certificates.PhysicalStock

namespace ElevenTwenty.StockObservables
noncomputable section
open MatchedAssignments StockInstallation
open scoped Classical

variable {C P X S : Type} {a b : ℕ} [Fintype C]
  (p : Placed C a b) (wire : C × Bool ≃ P)

/-- Interpret a native endpoint, including a residual one, in the original
    stock used for the column inventory. -/
noncomputable def endpoint : P ⊕ Remaining p ≃ Stock a b :=
  (complete wire (residual p)).symm.trans (allPairs p)

theorem active (z : C) (i : Bool) :
    endpoint p wire (.inl (wire (z,i)))=⟨p.key z,p.point z i⟩ := by
  change allPairs p ((complete wire (residual p)).symm (.inl (wire (z,i))))=_
  rw [show (complete wire (residual p)).symm (.inl (wire (z,i)))=(.inl z,i) from
    (complete wire (residual p)).symm_apply_apply (.inl z,i)]
  exact keeps p z i

local instance {D N Y : Type} [Fintype D] [Fintype Y] (ends : D × Bool ≃ N) :
    Fintype (Consistent ends Y) := Fintype.ofEquiv (D → Y) (assignment ends)

/-- Preservation for arbitrary observables of the entire assignment,
    allowing simultaneous reads across active and residual ports. -/
theorem raw [Fintype X] [AddCommMonoid S] (F : (P ⊕ Remaining p → X) → S) :
    (∑ x : Consistent (allPairs p) X,F (x.val ∘ endpoint p wire)) =
      ∑ y : Consistent (complete wire (residual p)) X,F y.val := by
  refine (raw_sum (allPairs p) (fun v => F (v ∘ endpoint p wire))).trans
    (Eq.trans ?_ (raw_sum (complete wire (residual p)) F).symm)
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg F
  funext j
  change s (((allPairs p).symm ((allPairs p) ((complete wire (residual p)).symm j))).1)=_
  rw [Equiv.symm_apply_apply]

/-- In the full stock sum the fixed row term reads the originally paired
    column end and the unary channels may depend on every stock variable. -/
theorem unary_raw [Fintype P] {H U : Type} [Fintype H] [Fintype U] [CommRing S]
    (fixed : (C → SignWick.Bit) → H → S)
    (bias : (P ⊕ Remaining p → SignWick.Bit) → H → U → S) :
    (∑ x : Consistent (allPairs p) SignWick.Bit,∑ h : H,∑ y : U → Bool,
      fixed (fun c => x.val ⟨p.key c,p.point c false⟩) h *
        ∏ i,WeakExpansion.channel (y i) (bias (x.val ∘ endpoint p wire) h i)) =
      UnaryCompletion.raw wire (residual p) fixed bias := by
  let observable (v : P ⊕ Remaining p → SignWick.Bit) :=
    ∑ h : H,∑ y : U → Bool,fixed (fun c => v (.inl (wire (c,false)))) h *
        ∏ i,WeakExpansion.channel (y i) (bias v h i)
  have eq := raw p wire observable
  simp only [observable,Function.comp_apply,active] at eq
  unfold UnaryCompletion.raw
  apply eq.trans
  congr!

end
end ElevenTwenty.StockObservables
#print axioms ElevenTwenty.StockObservables.active
#print axioms ElevenTwenty.StockObservables.raw
#print axioms ElevenTwenty.StockObservables.unary_raw
