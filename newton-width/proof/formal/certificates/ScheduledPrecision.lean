import certificates.ScheduledCrossing
import certificates.OrderedPhysicalMoment

namespace ElevenTwenty.ScheduledPrecision
open PacketColumns MatchedAssignments LeftPackets CoreStockLabels RepairedRoot
open OrderedPhysicalMoment RootSizes RootBudget Finset
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem count_le {V Q : Type} [Fintype V] [Fintype Q] {k t : ℕ}
    (place : Seats (Gadget V) Q k) (w : Q → ℕ) (extra : Type) [Fintype extra]
    (D : Finset (ColumnMarginal.Exterior V (Free (t:=t) place w))) (m : ℕ)
    (stock : 2*Fintype.card (Column V (Background (t:=t) place w) ⊕ extra)=m) :
    count place w (Fintype.card extra) D ≤ m := by
  have eq := CompletedWindow.normalization_count place w D extra
  change count place w (Fintype.card extra) D+_= _ at eq
  omega

private theorem placed_count {V Q : Type} [Fintype V] [Fintype Q] {f k t : ℕ}
    (place : Seats (Gadget V) Q k) (w : Q → ℕ)
    (p : StockInstallation.Placed (Column V (Background (t:=t) place w))
      (k+(t+8)+1) (RootPairing.laneSize f k (t+8)))
    (D : Finset (ColumnMarginal.Exterior V (Free (t:=t) place w))) :
    OrderedPhysicalMoment.count place w (Fintype.card (StockInstallation.Added p)) D ≤
      mass (k+(t+8)+2) f k :=
  count_le place w (StockInstallation.Added p) D _ (StockInstallation.mass f k (t+8) p)

theorem normal {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) :
    normalization s≤mass (k+(t+8)+2) f k :=
  placed_count (V:=loc f (k+(t+8))) (f:=f) (k:=k) (t:=t) (RepairedRank.placed s)
    (win (f:=f) (k:=k) (t:=t) RepairedForms.codec) (installation s) _

def cost {d K : ℕ} (a : ℕ) (indices : Fin d → Fin K) (x : Finset (Fin d)) :=
  ∑ i ∈ x,(weight a (indices i).val-1)

private theorem side {d b K : ℕ} (a : ℕ) (indices : Fin d → Fin K) (x : Finset (Fin d))
    (e : Fin d ↪ Fin b) : cost a indices x≤b*(a+1+4*K) := by
  have hc : x.card≤b := x.card_le_univ.trans (by simpa using Fintype.card_le_of_injective e e.injective)
  calc
    _ ≤ ∑ _i ∈ x,(a+1+4*K) := sum_le_sum (fun i _ => by
      have h := weight_le a (indices i).val; have small := (indices i).isLt; omega)
    _ = x.card*(a+1+4*K) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

/-- One finite precision works for every entry of every selected minor. -/
theorem budget {u : ℕ} (hu : 26≤u) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    ∀ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) {b d : ℕ}
      (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
      (l r : Fin d ↪ Fin b) (x y : Finset (Fin d)),
      normalization s + cost a (fun i => (o (Fin.castAdd b (l i))).1) x +
        cost a (fun i => (o (Fin.natAdd b (r i))).1) y <
          precision p (mass a f k) u (2^a) a := by
  intro a k t f s b d o l r x y
  have hw := (AdmissibleRoot.window hu).2
  change k+(t+8)=a-2 at hw
  have ha : 20≤a := by dsimp [a]; omega
  have normalizer := normal s
  rw [show k+(t+8)+2=a by omega] at normalizer
  have cap := strict_schedule (p:=p) (u:=u) ha (by omega) (by dsimp [a]; omega) normalizer
  have n := OrderedSyndrome.size s o
  have size : modes a f=b+b := by
    simpa only [InstalledSlope.Vertex,loc,TorusAdjacency.Location,Fintype.card_prod,ZMod.card,hw,modes,
      Nat.mul_assoc] using n
  change normalization s+modes a f*(a+1+4*2^k)<precision p (mass a f k) u (2^a) a at cap
  rw [size,Nat.add_mul] at cap
  exact (Nat.add_le_add_right (Nat.add_le_add_left (side a _ x l) _) _).trans_lt
    ((Nat.add_le_add_left (side a _ y r) _).trans_lt (by simpa only [Nat.add_assoc] using cap))

end ElevenTwenty.ScheduledPrecision
#print axioms ElevenTwenty.ScheduledPrecision.normal
#print axioms ElevenTwenty.ScheduledPrecision.budget
