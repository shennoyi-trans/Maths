import certificates.InstalledZeroModes
import certificates.NormalizedMixture

namespace ElevenTwenty.PhysicalCutWitness
open PacketSliceWords WeightedPascal CorrectionWitness CorrectedPacket CorrectedRole
open CorrectionPrices ModalViolations InstalledSlope SlopeWalsh RolePackets TorusRoleFibers
open CoreStockLabels ZeroModeWeight Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

variable {P : Type} [Fintype P] {n : ℕ}
def picked (b : Bool) (cut : P × Fin n → Bool) :=
  (univ.filter (fun s => cut s ≠ b)).card

theorem covers_side (b : Bool) (cut : P × Fin n → Bool) (x y : P → Word n)
    (modes : ∀ p i,mode (y p) i=if cut (p,i) then mode (x p) i else 0) :
    picked b cut≤nonzeroSide b x y+zcount x := by
  classical
  simp only [picked,nonzeroSide,zcount,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [modes]
  cases b <;> cases h : cut s <;> by_cases e : mode (x s.1) s.2=0 <;>
    simp [side,e,ZModModule.add_self]

theorem partition (cut : P × Fin n → Bool) :
    picked false cut+picked true cut=Fintype.card (P × Fin n) := by
  classical
  simp only [picked,card_filter,←sum_add_distrib]
  calc
    _ = ∑ _ : P × Fin n,1 := sum_congr rfl (fun i _ => by cases h : cut i <;> simp)
    _ = _ := by simp

variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "V" => Vertex f k t
local notation "W" => Cycles xexp yexp 4
local notation "pkts" => Packets (RepairedRank.groups f k t)
local notation "N" => Fintype.card V
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
noncomputable abbrev word (r : Fin 3) (w : W) :=
  CorrectedRole.blocks (repaired layout r) (readRole xexp yexp 4 r w)
noncomputable abbrev placedTable (F : Key k (t+8) → Symbol → Symbol) (r : Fin 3) :=
  fun p i => F (keys (f:=f) (k:=k) (t:=t) r ((repaired layout r).symm (p,i)))

/-- The sum of physical repairs used in the role moments is the original vertex
    error statistic for precisely the same pair of cycle tuples. -/
theorem corrections (F : Key k (t+8) → Symbol → Symbol) (w u : W) :
    (∑ r,((univ.filter (fun s => repair (placedTable layout F r)
      (word layout r w) (word layout r u) s≠0)).card:ℝ)) =
    errors (keys (f:=f) (k:=k) (t:=t)) F w u := by
  classical
  unfold errors
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  let e := repaired layout r
  let d (v : V) := F (keys r v) (symb w r v)+symb u r v
  change ((univ.filter (fun s => d (e.symm s)≠0)).card:ℝ)=∑ v,bad (d v)
  rw [card_filter,Nat.cast_sum,←Equiv.sum_comp e.symm (fun v => bad (d v))]
  apply sum_congr rfl; intro s _
  by_cases h : d (e.symm s)=0 <;> simp [bad,h]

theorem marked_quota (cut : ∀ r,pkts r × Fin (2^k) → Bool) (w u : W)
    (modes : ∀ r p i,mode (word layout r u p) i=
      if cut r (p,i) then mode (word layout r w p) i else 0)
    (balanced : 2*∑ r,picked false (cut r)=3*N)
    (zeros : 15*∑ r,InstalledZeroModes.zeros layout r w≤3*N) (b : Bool) :
    13*(3*N)≤30*∑ r,nonzeroSide b (word layout r w) (word layout r u) := by
  have sz (r : Fin 3) : picked false (cut r)+picked true (cut r)=N :=
    (partition (cut r)).trans (Fintype.card_congr (repaired layout r)).symm
  have sum := congrArg (fun v : Fin 3 → ℕ => ∑ r,v r) (funext sz)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hb : 2*∑ r,picked b (cut r)=3*N := by cases b <;> omega
  have h := sum_le_sum (s:=univ) (fun r _ => covers_side b (cut r) (word layout r w)
    (word layout r u) (modes r))
  rw [sum_add_distrib] at h
  change 15*∑ r,zcount (word layout r w)≤3*N at zeros
  omega

end ElevenTwenty.PhysicalCutWitness
#print axioms ElevenTwenty.PhysicalCutWitness.covers_side
#print axioms ElevenTwenty.PhysicalCutWitness.partition
#print axioms ElevenTwenty.PhysicalCutWitness.corrections
#print axioms ElevenTwenty.PhysicalCutWitness.marked_quota
