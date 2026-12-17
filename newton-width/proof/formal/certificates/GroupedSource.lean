import certificates.ChildColumnStock
import certificates.ChildMarginal
import certificates.SourceScaling

namespace ElevenTwenty.GroupedSource
open PacketColumns MatchedAssignments RepairedRoot CoreStockLabels SourceNewtonMoment SignWick
open OrderedPhysicalMoment ChildColumnStock SourceScaling Finset
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fitRow" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))
abbrev Idle (U R : Type) :=
  (PhysicalStock.Ends (t:=t) seat w ⊕ Rest (installation s) → Bit) →
    (Gadget (loc f (k+(t+8))) → CompletedWindow.RowState) → U → R

variable {R U : Type} [CommRing R] [Fintype U] (φ : StrongRows.localRat →+* R)
  (idle : Idle s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)

noncomputable def entries : Matrix (Finset (Fin b)) (Finset (Fin b)) R :=
  fun x y => CompletedWindow.moment seat w fitRow graph φ (ChildColumnStock.residual (installation s)) idle
    (fun v => (∏ i ∈ x,newton s v (o (Fin.castAdd b i)))*(∏ j ∈ y,newton s v (o (Fin.natAdd b j))))

noncomputable def removed := Fintype.card (StockInstallation.Added (installation s))-
  Fintype.card (Kept (installation s))

/-- Values of the independently summed, discarded column bits occur once
    for every assignment on the actual distinguished group. -/
theorem full_eq {U' : Type} [Fintype U'] (big : IdleTerm s U' R) (x y : Finset (Fin b)) :
    plain s φ big o x y=(2:R)^removed s*entries s φ idle o x y := by
  unfold plain entries
  rw [CompletedWindow.moment_eq,CompletedWindow.moment_eq,←mul_assoc,←pow_add]
  unfold removed
  rw [Nat.sub_add_cancel (Fintype.card_subtype_le _)]

end ElevenTwenty.GroupedSource
#print axioms ElevenTwenty.GroupedSource.full_eq
