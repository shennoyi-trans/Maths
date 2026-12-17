import certificates.PhysicalPacketCoefficient
import certificates.GroupedSource

namespace ElevenTwenty.GroupedCoefficient
open PacketColumns MatchedAssignments CoreStockLabels RepairedRoot OrderedPhysicalMoment
open CompletedWindow DirectWindow SignWick PhysicalCoordinates ChildColumnStock Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow

def powers {b : ℕ} {J : Type} (x y : Finset (Fin b)) : (Fin (b+b) ⊕ J) → ℕ :=
  Sum.elim (Fin.append (fun i => if i∈x then 1 else 0) (fun j => if j∈y then 1 else 0)) (fun _ => 0)

private theorem evalPowers {b : ℕ} {J R : Type} [Fintype J] [CommRing R]
    (x y : Finset (Fin b)) (v : Fin (b+b) → R) (extra : J → R) :
    (∏ i,(Sum.elim v extra i)^(powers x y i))=
      (∏ i ∈ x,v (Fin.castAdd b i))*(∏ j ∈ y,v (Fin.natAdd b j)) := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_add]
  simp only [powers,Sum.elim_inl,Sum.elim_inr,Fin.append_left,Fin.append_right,pow_zero,prod_const_one,mul_one]
  have bit (r : R) (h : Prop) [Decidable h] : r^(if h then 1 else 0 : ℕ)=(if h then r else 1) := by
    split <;> simp_all
  simp only [bit,Fintype.prod_ite_mem]

section Physical
variable {X Q A D E T J U : Type} [Fintype X] [DecidableEq X] [Fintype Q] [CommRing A]
    [Fintype D] [Fintype E] [Fintype T] [Fintype J] [Fintype U] {k t : ℕ}

private noncomputable def readModel (place : Seats (Gadget X) Q k) (window : Q → ℕ)
    (fitRow : ∀ z : Q × Fin (K k),row window z<256*R k t) (M : Fin 3 → Equiv.Perm X) (φ : StrongRows.localRat →+* A)
    (pair : D × Bool ≃ E)
    (idle : (PhysicalStock.Ends (t:=t) place window ⊕ E → Bit) → (Gadget X → RowState) → U → A)
    (inc : (Column X (Background (t:=t) place window) → Bit) → (Gadget X → RowState) → Gadget X × Fin 140 → T → A)
    (incU : (PhysicalStock.Ends (t:=t) place window ⊕ E → Bit) → (Gadget X → RowState) → U → T → A)
    (src : (Noninternal X (Free (t:=t) place window) → Bit) → J → A) (target : T →₀ ℕ) (pw : J → ℕ) : A :=
  PacketCoefficient.value (wiring place window fitRow M) pair
    (fun v h => accepted (S:=A) ((mixed X (Free (t:=t) place window) (v,h)).2))
    (fun v h p => let z := mixed X (Free (t:=t) place window) (v,h); (obs place window M z.1 z.2 p).1)
    (fun v h p => let z := mixed X (Free (t:=t) place window) (v,h)
      ∑ j,LocalKernelRead.physical place window fitRow M φ z.1 z.2 p j)
    inc idle incU (fun v => src (fun j => v (.inr j))) target pw
end Physical

variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "gVertex" => loc f (k+(t+8))
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fits" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))
local notation "groupPair" => ChildColumnStock.residual (installation s)
abbrev Columns := Column gVertex (Background (t:=t) seat w)
abbrev Exterior := Noninternal gVertex (Free (t:=t) seat w)
abbrev Rows := Gadget (loc f (k+(t+8))) → RowState
abbrev Ports := Gadget (loc f (k+(t+8))) × Fin 140

variable {R U T J : Type} [CommRing R] [Fintype U] [Fintype T] [Fintype J]
  (φ : StrongRows.localRat →+* R) (idle : GroupedSource.Idle s U R)
  (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
  (incoming : (Columns s → Bit) → Rows (f:=f) (k:=k) (t:=t) → Ports (f:=f) (k:=k) (t:=t) → T → R)
  (idleIn : (PhysicalStock.Ends (t:=t) (RepairedRank.placed s) (win (f:=f) (k:=k) (t:=t) RepairedForms.codec)
    ⊕ Rest (installation s) → Bit) → Rows (f:=f) (k:=k) (t:=t) → U → T → R)
  (extra : (Exterior s → Bit) → J → R)

noncomputable def tensor (target : T →₀ ℕ) (source : (Fin (b+b) ⊕ J) → ℕ) : R :=
  readModel (X:=gVertex) (Q:=CoreStockLabels.Q (f:=f) (k:=k) (t:=t) RepairedForms.codec)
    seat w fits graph φ groupPair idle incoming idleIn
    (fun a => Sum.elim (fun i => SourceNewtonMoment.newton s a (o i)) (extra a)) target source

theorem slice (x y : Finset (Fin b)) :
    tensor s φ idle o incoming idleIn extra 0 (powers x y)=GroupedSource.entries s φ idle o x y := by
  unfold tensor readModel
  rw [PhysicalPacketCoefficient.original_zero (source:=fun a =>
    Sum.elim (fun i => SourceNewtonMoment.newton s a (o i)) (extra a))]
  unfold GroupedSource.entries
  apply congrArg (moment seat w fits graph φ groupPair idle)
  funext a
  exact evalPowers x y _ _

end ElevenTwenty.GroupedCoefficient
#print axioms ElevenTwenty.GroupedCoefficient.slice
