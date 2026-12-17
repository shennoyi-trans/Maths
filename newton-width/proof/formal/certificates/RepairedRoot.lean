import certificates.RepairedForms
import certificates.InstalledRoot
import certificates.PhysicalStock

namespace ElevenTwenty.RepairedRoot
open RootDigits PacketRecords SlotExchange PacketColumns MatchedAssignments CoreStockLabels
open TorusAdjacency (Location)
open scoped Classical

abbrev loc (f d : ℕ) := Location (6*d) (f+13*d)
abbrev move (f d : ℕ) := TorusWindow.matching (TorusWindow.shifts (6*d) (f+13*d))

private theorem branch (f k h : ℕ) (side : Bool) (v : loc f (k+h)) (r : Fin 3) :
    srcLabel RepairedForms.codec ((side,roles (.inr (some r))),decomp f k h v)=
      full (fun i : Fin k => RootDigits.boundary (f:=f) (d:=k+h) r v (Fin.castAdd h i))
           (fun j : Fin h => RootDigits.boundary (f:=f) (d:=k+h) r v (Fin.natAdd k j)) := by
  apply congrArg₂ full
  · funext i
    exact RepairedForms.boundary side r _
  · funext j
    exact RepairedForms.boundary side r _

theorem across (f k h : ℕ) (v : loc f (k+h)) (r : Fin 3) :
    srcLabel RepairedForms.codec ((true,roles (.inr (some r))),decomp f k h (move f (k+h) r v))=
    srcLabel RepairedForms.codec ((false,roles (.inr (some r))),decomp f k h v) := by
  have eq := matching_labels (f:=f) (d:=k+h) r v
  exact (branch f k h true _ r).trans ((congrArg (fun w : Fin (k+h) → Label =>
    full (fun i : Fin k => w (Fin.castAdd h i)) (fun j : Fin h => w (Fin.natAdd k j))) eq).trans
      (branch f k h false v r).symm)

private def BoundaryEq {V : Type} {f k h : ℕ}
    (d : V ≃ RootPlacement.UpperData f h × (Fin k → Digit)) (mv : Fin 3 → Equiv.Perm V) : Prop :=
  ∀ (v : V) (r : Fin 3),
    srcLabel RepairedForms.codec ((true,roles (.inr (some r))),d (mv r v))=
    srcLabel RepairedForms.codec ((false,roles (.inr (some r))),d v)

private theorem close {V : Type} {f k t : ℕ}
    (d : V ≃ RootPlacement.UpperData f (t+8) × (Fin k → Digit))
    (mv : Fin 3 → Equiv.Perm V)
    (eq : BoundaryEq (f:=f) (k:=k) (h:=t+8) d mv) (v : V) (r : Fin 3) :
    InstalledRoot.labels (k:=k) (t:=t) (f:=f) RepairedForms.codec d
       ((true,mv r v),roles (.inr (some r)))=
    InstalledRoot.labels (k:=k) (t:=t) (f:=f) RepairedForms.codec d
       ((false,v),roles (.inr (some r))) := eq v r

private theorem endpoints (f k h : ℕ) : BoundaryEq (f:=f) (k:=k) (h:=h)
    (decomp f k h) (move f (k+h)) := across f k h

private abbrev closed (f k t : ℕ) := close (V:=loc f (k+(t+8))) (f:=f) (k:=k) (t:=t)
  (decomp f k (t+8)) (move f (k+(t+8))) (endpoints f k (t+8))

noncomputable def installation {f k t : ℕ} (shuffle : InstalledRoot.Shuffle RepairedForms.codec f k t) :=
  InstalledRoot.installation (V:=loc f (k+(t+8))) (k:=k) (t:=t) (f:=f) RepairedForms.codec
    (decomp f k (t+8)) (move f (k+(t+8))) shuffle RepairedForms.inside (closed f k t)

def Exact {C : Type} [Fintype C] (f k h : ℕ)
    (p : StockInstallation.Placed C (k+h+1) (RootPairing.laneSize f k h)) : Prop :=
  2*Fintype.card (C ⊕ StockInstallation.Added p)=35*2^(f+20*(k+h+2)-8-k)

theorem count {f k t : ℕ} (shuffle : InstalledRoot.Shuffle RepairedForms.codec f k t) :
    Exact f k (t+8) (installation shuffle) :=
  StockInstallation.mass f k (t+8) (installation shuffle)

end ElevenTwenty.RepairedRoot
#print axioms ElevenTwenty.RepairedRoot.across
#print axioms ElevenTwenty.RepairedRoot.installation
#print axioms ElevenTwenty.RepairedRoot.count
