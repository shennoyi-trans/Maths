import certificates.BalancedCycleTail
import certificates.PhysicalModeMap
import certificates.FullFrameTransfer

namespace ElevenTwenty.AllMaskRank
open PhysicalModeMap BalancedCycleTail InstalledSlope PhysicalCutWitness RolePackets
open TorusRoleFibers OuterDeviation DescriptionTail Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
attribute [local instance] PhysicalHighError.layoutEnumeration
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "Layouts" => InstalledRoot.Shuffle RepairedForms.codec f k t
local notation "N" => Fintype.card (Vertex f k t)
local notation "M" => InventoryRootBudget.m f k t
local notation "pkts" => Packets (RepairedRank.groups f k t)

/-- The same complete legal placement works for all balanced packet masks. -/
theorem installed (kbig : 16≤k) :
    ∃ s : Layouts,∀ cut : ∀ r,pkts r × Fin (2^k) → Bool,2*(∑ r,picked false (cut r))=3*N →
      M≤2^38*Module.finrank (ZMod 2) (syndrome s cut).range := by
  classical
  let _ : Nonempty Layouts := ⟨fun _ => Equiv.refl _⟩
  obtain ⟨s,small⟩ := FullFrameTransfer.layout (fun (w : W) (s : Layouts) => feasible s w) _
    (BalancedCycleTail.bound (f:=f) (t:=t) kbig)
  refine ⟨s,?_⟩; intro cut bal
  let R := Module.finrank (ZMod 2) (syndrome s cut).range
  have event (w : W) (hw : ∀ i,syndrome s cut (w i)=0) : feasible s w := by
    obtain ⟨u,hu⟩ := (partial_iff s cut w).mpr hw
    exact ⟨u,cut,bal,hu⟩
  have h := (chance_mono _ _ event).trans small
  have law := FullFrameTransfer.exact (syndrome s cut)
  have numeric := exp_le_exp.mp (law.ge.trans h)
  change -(4*(R:ℝ))*log 2≤ -(log 2*(M:ℝ)/2^36) at numeric
  apply (show (M:ℝ)≤2^38*(R:ℝ) → M≤2^38*R from fun v => by exact_mod_cast v)
  have lg := log_pos (by norm_num : (1:ℝ)<2)
  apply (le_of_mul_le_mul_left · lg)
  linarith only [numeric]

end ElevenTwenty.AllMaskRank
#print axioms ElevenTwenty.AllMaskRank.installed
