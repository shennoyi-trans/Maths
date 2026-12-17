import certificates.StockInstallation
import certificates.RootTransfer

namespace ElevenTwenty.PhysicalStock
open PacketColumns MatchedAssignments ColumnMarginal LeftPackets MarkedNormalization
open RootSizes RootBudget StockInstallation
open TorusAdjacency (Location)
open scoped Classical

variable {V Q S F : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S] [Field F]
  {k t f h : ℕ} (seat : Seats (Gadget V) Q k) (win : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row win s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)

abbrev Ends := Address Q k t ⊕ Idle V (Background (t:=t) seat win)
variable (ports : Ends (t:=t) seat win ↪ Stock (k+h+1) (RootPairing.laneSize f k h))
  (same : ∀ z i,(ports (wiring seat win fits matchEdge (z,i))).1=
      (ports (wiring seat win fits matchEdge (z,false))).1)
  (out : ∀ p,(ResidualPairs.code (ports p).1 (ports p).2).1≠63)
  (lanes : ∀ p,(ResidualPairs.code (ports p).1 (ports p).2).2.1.val<2)

noncomputable abbrev layout := ofPorts (wiring seat win fits matchEdge) ports same out lanes

omit [DecidableEq V] in
theorem column_end (z : Column V (Background (t:=t) seat win)) (i : Bool) :
    StockInstallation.allPairs (layout seat win fits matchEdge ports same out lanes) (.inl z,i)=
      ports (wiring seat win fits matchEdge (z,i)) :=
  (StockInstallation.keeps _ z i).trans (ofPorts_value _ _ _ _ _ z i)

variable (T : Finset Q) (pureT : ∀ q∈T,pure seat q)
  (φ : StrongRows.localRat →+* S) (res : S →+* F) (embed : SignWick.Bit →+* F)

theorem moment {s : ℕ} (pack : Fin s → T) (deg : Fin s → Fin (K k))
    (active : NewtonWindow.Formula seat win fits matchEdge T pureT φ res embed pack deg) :
    let p := layout seat win fits matchEdge ports same out lanes
    ∀ {U : Type} [Fintype U] (idle : (Ends (t:=t) seat win ⊕ Remaining p → SignWick.Bit) →
       (Gadget V → CompletedWindow.RowState) → U → S),
    CompletedWindow.Formula seat win fits matchEdge φ (residual p) idle T pureT res embed pack deg := by
  intro p U _ idle
  exact CompletedWindow.lift_moment _ _ _ _ _ (residual p) idle _ _ res embed pack deg active

section Budget
variable {a u : ℕ} (large : 20≤a) (uPos : 0<u) (hu : u≤a)
abbrev Torus (a f : ℕ) := Location (6*(a-2)) (f+13*(a-2))

include large uPos hu in
/-- The occupied stock and actual wiring yield the completed column bound
    in the Newton precision estimate, for the chosen dyadic root schedule. -/
theorem budget (p f t : ℕ) (place : Seats (Gadget (Torus a f)) Q (exponent a u)) (w : Q → ℕ)
    (tiles : Finset Q) (left : ∀ q∈tiles,pure place q)
    (cover : ∀ v r,(place (leftPort v r)).1 ∈ tiles)
    (D : Finset (Exterior (Torus a f) (Free (t:=t) place w)))
    (install : Placed (Column (Torus a f) (Background (t:=t) place w))
       (exponent a u+(a-2-exponent a u)+1)
       (RootPairing.laneSize f (exponent a u) (a-2-exponent a u)))
    (I J : Finset (tiles × Fin (K (exponent a u)))) (disjoint : Disjoint I J) :
    Fintype.card (Added install)+(Dᶜ.card+privateBits*Fintype.card (Gadget (Torus a f))+D.card)+
      (∑ i ∈ I,weight a i.2.val)+(∑ i ∈ J,weight a i.2.val) <
      precision p (RootSizes.mass a f (exponent a u)) u (2^a) a := by
  have hk := (window_length large uPos hu).1
  have exactMass := StockInstallation.mass f (exponent a u) (a-2-exponent a u) install
  have size := exactMass.trans (congrArg (fun x => RootSizes.mass x f (exponent a u))
    (show exponent a u+(a-2-exponent a u)+2=a by omega))
  convert! RootTransfer.physical_budget (C':=Added install) (p:=p) large uPos hu place w tiles left cover D
      (RootTransfer.torus_size a f) ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans size.le) I J disjoint using 1
  congr!
end Budget
end ElevenTwenty.PhysicalStock
#print axioms ElevenTwenty.PhysicalStock.column_end
#print axioms ElevenTwenty.PhysicalStock.moment
#print axioms ElevenTwenty.PhysicalStock.budget
