import certificates.CompleteNewtonModes
import certificates.GroupedCoefficient

namespace ElevenTwenty.InstalledSourceForms
open PacketColumns MatchedAssignments RepairedRoot CoreStockLabels CompleteNewtonModes GroupedCoefficient
open SignWick ChildColumnStock
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "code" => RepairedForms.codec
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) code
local notation "fits" => fit (f:=f) (k:=k) (t:=t) code
local notation "mv" => move f (k+(t+8))
local notation "wire" => wiring seat w fits mv
abbrev Col := Columns s ⊕ Kept (installation s)

/-- Read a physical bit in the child, including the residual pairing.
    Group-external endpoints carry zero when extending this group assignment. -/
noncomputable def bit (x : Col s → Bit) (j : CompleteNewtonModes.Stock f k t) : Bit :=
  if h : j.1 0=63 then x (((ChildColumnStock.installed s).symm ⟨j,h⟩).1) else 0

private theorem old (c : Columns s) (side : Bool) :
    ((ChildColumnStock.installed s) (.inl c,side)).val=OccupiedPorts.ports code seat w fits (wire (c,side)) := by
  apply (StockInstallation.keeps (installation s) c side).trans
  exact StockInstallation.ofPorts_value _ _ _ (OccupiedPorts.outside code seat w fits)
    (OccupiedPorts.lanes code seat w fits) c side

theorem read_old (x : Col s → Bit) (c : Columns s) (side : Bool) :
    bit s x (OccupiedPorts.ports code seat w fits (wire (c,side)))=x (.inl c) := by
  rw [←old]
  let p := (ChildColumnStock.installed s) (.inl c,side)
  change (if h : p.val.1 0=63 then x (((ChildColumnStock.installed s).symm ⟨p.val,h⟩).1) else 0)=_
  rw [dite_eq_left p.property]
  exact congrArg (fun z => x z.1) ((ChildColumnStock.installed s).symm_apply_apply (.inl c,side))

private theorem visible (z : ColumnMarginal.Exterior (loc f (k+(t+8))) (Free (t:=t) seat w)) :
    ColumnMarginal.columns _ _ (.inr (.inl z))=Sum.inr (RetainedFiber.visible z) := by
  rcases z with edge|g|⟨⟨g,p⟩,i⟩|free
  · rfl
  · rfl
  · congr 6
  · rfl

/-- The original integer-grid Newton form on the complete legal column
    assignment equals the installed retained observable pointwise. -/
theorem actual {S : Type} [CommRing S] (x : Col s → Bit) (v : Fin (K k) × RepairedRank.tiles f k t) :
    form (fun j => if bit s x j=1 then (1:S) else 0) (selected v)=
      SourceNewtonMoment.newton s (fun z => x (.inl (.inr z))) v := by
  rw [selected_form]
  apply Finset.sum_congr rfl
  intro j _
  let a := LeftPackets.addressEmbedding seat w fits mv (RepairedRank.tiles f k t) (RepairedRank.all_left s) (v.2,j)
  let c : Columns s := ColumnMarginal.columns _ _ (.inr (.inl a))
  have addr : wire (c,false)=.inl (v.2.val,j) :=
    (LeftPackets.first_exists seat w fits mv (v.2.val,j) (RepairedRank.all_left s _ v.2.property)).choose_spec
  have phys := read_old s x c false
  rw [addr] at phys
  change bit s x (OccupiedPorts.tile code (0,v.2.val,j))=x (.inl c) at phys
  rw [phys]
  change _*(if x (.inl c)=1 then 1 else 0)=_*(if x (.inl (.inr (RetainedFiber.visible a)))=1 then 1 else 0)
  rw [show c=.inr (RetainedFiber.visible a) from visible s a]

end ElevenTwenty.InstalledSourceForms
#print axioms ElevenTwenty.InstalledSourceForms.read_old
#print axioms ElevenTwenty.InstalledSourceForms.actual
