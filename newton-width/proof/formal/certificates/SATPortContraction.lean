import certificates.ActualRowStates
import certificates.PhysicalChildArray

namespace ElevenTwenty.SATPortContraction
open PacketColumns MatchedAssignments CompleteNewtonModes InstalledSourceForms InstalledLocalRows
open StockRowKernel RepairedRoot CoreStockLabels CompletedWindow DirectWindow GroupedCoefficient
open OriginalPorts ActualRowStates SignWick PhysicalCoordinates
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ZMod Nat.pow

noncomputable def asPorts : RowState ≃ Consistent :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ActualRowStates.states

@[instance_reducible] private noncomputable def portsFinite : Fintype Consistent := Fintype.ofEquiv RowState asPorts
attribute [local instance] portsFinite

def clauseOK (y : Consistent) (i : SATRaw.Gate) : Prop :=
  i.val<17 → ∃ v : Slot,RepairedForms.owner v=i.val ∧ y.val v≠ClauseSockets.sign v

private theorem gate (u : SATNetwork.Local) (i : SATRaw.Gate) :
    valid u i=true ↔ clauseOK (asPorts (u.1,u.2.2)) i := by
  rw [SignedClauseRead.physical i u (fun _ => 0)]
  unfold clauseOK
  simp_rw [ActualRowStates.reads]
  rfl

variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
    {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S)
local notation "M" => Mode f k t
local notation "G" => Gadget (loc f (k+(t+8)))
local notation "realPort" => InstalledLocalRows.Core (f:=f) (k:=k) (t:=t)
noncomputable def assignments : (G → RowState) ≃ (G → Consistent) :=
  Equiv.arrowCongr (Equiv.refl _) asPorts

/-- Direct evaluation on physical clause-port bits and consistent equality-port
    bits. An Eq2 column has only one shared input in the source and row factors. -/
noncomputable def term (v : M → ℕ) (x : Col s → Bit) (y : G → Consistent) : S := by
  classical
  exact (∏ z : M,if source z=63 then (form (value s x) z)^(v z) else 1)*
    (∏ g : G,∏ i : SATRaw.Gate,if clauseOK (y g) i then (1:S) else 0)*
    Packetwise.value (fun p : realPort => name (rootRow s p))
      (fun p : ChildRowStock.Unary s => name p.val.val)
      (fun p : realPort => (y p.1).val (OriginalPorts.labels.symm p.2))
      (fun p => localPart φ (value s x) (rootRow s p))
      (fun p z => φ (StockRowKernel.incoming (rootRow s p) z))
      (fun p : ChildRowStock.Unary s => PhysicalChildArray.rowPoly s φ x p.val.val)
      (fun z : M => z.1.val) (AmbientSquarefree.targets v)

private theorem native (v : M → ℕ) (x : Col s → Bit) (h : G → RowState) :
    PhysicalChildArray.native s φ v x h=term s φ v x (assignments h) := by
  unfold PhysicalChildArray.native term
  dsimp only
  apply congrArg₂ (·*·)
  · apply congrArg (_*·)
    unfold accepted
    apply Finset.prod_congr rfl
    intro g _
    apply Finset.prod_congr rfl
    intro i _
    exact if_congr (gate _ _) rfl rfl
  · let au := state s x h
    let w := CoreStockLabels.win (f:=f) (k:=k) (t:=t) RepairedForms.codec
    let mv := move f (k+(t+8))
    have bitRead : (fun p : realPort => (obs (RepairedRank.placed s) w mv au.1 au.2 p).1)=
        fun p => ((assignments h) p.1).val (OriginalPorts.labels.symm p.2) :=
      funext (fun p => ActualRowStates.reads _ _ _)
    rw [bitRead]

private noncomputable def total {C D H : Type} [Fintype C] [Fintype D] [Fintype H]
    (F : (C ⊕ D → Bit) → H → S) : S := by
  classical
  exact ∑ r : D → Bit,∑ a : C → Bit,∑ y : H,F (Sum.elim a r) y

private theorem total_change {C D H J : Type} [Fintype C] [Fintype D] [Fintype H] [Fintype J]
    (e : H ≃ J) (F : (C ⊕ D → Bit) → H → S) (Q : (C ⊕ D → Bit) → J → S)
    (eq : ∀ x h,F x h=Q x (e h)) : total F=total Q := by
  unfold total
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [eq]
  exact e.sum_comp _

noncomputable def valueAt (v : M → ℕ) : S := total (term s φ v)

/-- Exact equality for all exponents, including positive target exponents. -/
theorem all_entries (v : M → ℕ) : PhysicalChildArray.array s φ v=valueAt s φ v := by
  exact total_change assignments _ _ (native s φ v)

end ElevenTwenty.SATPortContraction
#print axioms ElevenTwenty.SATPortContraction.all_entries
