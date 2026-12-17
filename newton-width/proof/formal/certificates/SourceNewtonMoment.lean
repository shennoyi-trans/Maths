import certificates.OrderedPhysicalMoment
import certificates.RootBudget

namespace ElevenTwenty.SourceNewtonMoment
open PacketColumns MatchedAssignments LeftPackets CoreStockLabels RepairedRoot
open SignWick OrderedPhysicalMoment MarkedNormalization NewtonWindow Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow
variable {f k t n d : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "seat" => RepairedRank.placed s
local notation "window" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fits" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))
local notation "tiles" => RepairedRank.tiles f k t
local notation "pureRows" => RepairedRank.all_left s
variable {R U : Type} [CommRing R] [Fintype U] (φ : StrongRows.localRat →+* R)
  (idle : IdleTerm s U R) (o : Fin n ≃ Fin (K k) × RepairedRank.tiles f k t)

/-- An individual source mode evaluated on the actual column assignment. -/
noncomputable def newton (x : PhysicalCoordinates.Noninternal (loc f (k+(t+8))) (Free (t:=t) seat window) → Bit)
    (p : Fin (K k) × tiles) : R :=
  ∑ j : Fin (256*PacketColumns.R k t),(j.val.choose (2*p.1.val) : R) *
    (if x (RetainedFiber.visible (addressEmbedding seat window fits graph tiles pureRows (p.2,j)))=1 then 1 else 0)

/-- Source-side power allocation on the squarefree slice. The assignment
    sum still uses the completed layout and its genuine row channels. -/
noncomputable def weighted (a : ℕ) (idx : Fin d → Fin n) :=
  CompletedWindow.moment seat window fits graph φ (StockInstallation.residual (installation s)) idle
    (fun x => ∏ j,(2:R)^RootBudget.weight a (o (idx j)).1.val*newton s x (o (idx j)))

theorem factor (a : ℕ) (idx : Fin d → Fin n) :
    weighted s φ idle o a idx=(2:R)^(∑ j,(RootBudget.weight a (o (idx j)).1.val-1))*raw s φ idle o idx := by
  let w (j : Fin d) := RootBudget.weight a (o (idx j)).1.val
  have one (j : Fin d) : 1≤w j := by dsimp [w,RootBudget.weight]; omega
  have term (x) (j : Fin d) : (2:R)^w j*newton s x (o (idx j)) =
      2^(w j-1)*physicalMode seat window fits graph tiles pureRows x (o (idx j)).2 (o (idx j)).1 := by
    change _=2^(w j-1)*(2*newton s x (o (idx j)))
    rw [←mul_assoc,←pow_succ,show w j-1+1=w j by have := one j; omega]
  have model (x) : (∏ j,(2:R)^w j*newton s x (o (idx j)))=
      (2:R)^(∑ j,(w j-1))*∏ j,physicalMode seat window fits graph tiles pureRows x (o (idx j)).2 (o (idx j)).1 := by
    simp_rw [term]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  unfold weighted OrderedPhysicalMoment.raw
  rw [show (fun x => ∏ j,(2:R)^RootBudget.weight a (o (idx j)).1.val*newton s x (o (idx j))) =
    (fun x => (2:R)^(∑ j,(w j-1))*∏ j,physicalMode seat window fits graph tiles pureRows x (o (idx j)).2 (o (idx j)).1) from funext model,
    CompletedWindow.moment_eq,CompletedWindow.moment_eq]
  simp only [mul_assoc,←mul_sum,w]
  ring

end ElevenTwenty.SourceNewtonMoment
#print axioms ElevenTwenty.SourceNewtonMoment.factor
