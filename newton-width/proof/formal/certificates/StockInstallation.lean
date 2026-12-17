import certificates.RootPairing

namespace ElevenTwenty.StockInstallation
open ResidualPairs
open scoped Classical

/-- A partial wiring assigns each old column one full column label. Both
    ports are real stock endpoints in that fiber. -/
structure Placed (C : Type) (a b : ℕ) where
  key : C → Word (a+1)
  point : (z : C) → Bool → Pool (32*b) (key z)
  inj : Function.Injective (fun q : C × Bool =>
    (⟨key q.1,point q.1 q.2⟩ : Σ l : Word (a+1), Pool (32*b) l))
  outside : ∀ z i,(code (key z) (point z i)).1≠63
  occupied : ∀ z i,(code (key z) (point z i)).2.1.val<2

section OriginalPorts
variable {P C : Type} {a b : ℕ}
abbrev Stock (a b : ℕ) := Σ l : Word (a+1), Pool (32*b) l

private def align (x : Stock a b) {l : Word (a+1)} (h : x.1=l) : Pool (32*b) l := h ▸ x.2
private theorem align_eq (x : Stock a b) {l} (h : x.1=l) : Sigma.mk l (align x h)=x := by
  rcases x with ⟨s,y⟩; cases h; rfl

variable (wire : C × Bool ≃ P) (ports : P ↪ Stock a b)
  (same : ∀ z i,(ports (wire (z,i))).1=(ports (wire (z,false))).1)
  (out : ∀ p,(code (ports p).1 (ports p).2).1≠63)
  (lanes : ∀ p,(code (ports p).1 (ports p).2).2.1.val<2)

def ofPorts : Placed C a b where
  key z := (ports (wire (z,false))).1
  point z i := align (ports (wire (z,i))) (same z i)
  inj := by
    intro x y eq
    apply wire.injective; apply ports.injective
    exact ((align_eq _ (same x.1 x.2)).symm.trans eq).trans (align_eq _ (same y.1 y.2))
  outside z i := by
    have eq := congrArg (fun p : Stock a b => (code p.1 p.2).1) (align_eq _ (same z i))
    exact fun h => out (wire (z,i)) (eq.symm.trans h)
  occupied z i := by
    have eq := congrArg (fun p : Stock a b => (code p.1 p.2).2.1.val) (align_eq _ (same z i))
    exact eq.trans_lt (lanes (wire (z,i)))

theorem ofPorts_value (z : C) (i : Bool) :
    let layout := ofPorts wire ports same out lanes
    (⟨layout.key z,layout.point z i⟩ : Stock a b)=ports (wire (z,i)) := align_eq _ _
end OriginalPorts

variable {C : Type} {a b : ℕ} (p : Placed C a b)
abbrev At (l : Word (a+1)) := {z : C // p.key z=l}

def entry {l : Word (a+1)} (z : At p l) (i : Bool) : Pool (32*b) l := z.property ▸ p.point z.val i

theorem entry_value {l : Word (a+1)} (z : At p l) (i : Bool) :
    (⟨l,entry p z i⟩ : Σ l : Word (a+1), Pool (32*b) l)=⟨p.key z.val,p.point z.val i⟩ := by
  rcases z with ⟨z,rfl⟩
  rfl

def restrict (l : Word (a+1)) : At p l × Bool ↪ Pool (32*b) l where
  toFun q := entry p q.1 q.2
  inj' := by
    rintro ⟨z,i⟩ ⟨w,j⟩ eq
    have eq' := p.inj (a₁:=(z.val,i)) (a₂:=(w.val,j))
      (((entry_value p z i).symm.trans (congrArg (Sigma.mk l) eq)).trans (entry_value p w j))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq')) (congrArg (fun u : C × Bool => u.2) eq')

theorem outside (l) (q : At p l × Bool) : (RootPairing.coded (restrict p) l q).1≠63 := by
  rcases q with ⟨⟨z,rfl⟩,i⟩
  exact p.outside z i
theorem occupied (l) (q : At p l × Bool) : (RootPairing.coded (restrict p) l q).2.1.val<2 := by
  rcases q with ⟨⟨z,rfl⟩,i⟩
  exact p.occupied z i

variable [Fintype C]
abbrev Added := Sigma (RootPairing.Extra (restrict p) (outside p) (occupied p))
abbrev Remaining := Σ l : Word (a+1), {x : Address (Tail a b) // x ∉ Set.range (RootPairing.coded (restrict p) l)}

noncomputable def residual : Added p × Bool ≃ Remaining p :=
  RootPairing.residual (restrict p) (outside p) (occupied p)

noncomputable def allPairs : (C ⊕ Added p) × Bool ≃ Σ l : Word (a+1), Pool (32*b) l :=
  ((((Equiv.sigmaFiberEquiv p.key).symm.sumCongr (Equiv.refl _)).prodCongr (Equiv.refl Bool))).trans
    (RootPairing.pairs (restrict p) (outside p) (occupied p))

theorem keeps (z : C) (i : Bool) :
    allPairs p (.inl z,i)=⟨p.key z,p.point z i⟩ :=
  RootPairing.original (restrict p) (outside p) (occupied p) (p.key z) ⟨z,rfl⟩ i

theorem mass (f k h : ℕ) (layout : Placed C (k+h+1) (RootPairing.laneSize f k h)) :
    2*Fintype.card (C ⊕ Added layout)=35*2^(f+20*(k+h+2)-8-k) := by
  have card := Fintype.card_congr (allPairs layout)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at card
  exact card.trans (RootPairing.endpoint_mass f k h)

end ElevenTwenty.StockInstallation
#print axioms ElevenTwenty.StockInstallation.ofPorts_value
#print axioms ElevenTwenty.StockInstallation.restrict
#print axioms ElevenTwenty.StockInstallation.residual
#print axioms ElevenTwenty.StockInstallation.keeps
#print axioms ElevenTwenty.StockInstallation.mass
