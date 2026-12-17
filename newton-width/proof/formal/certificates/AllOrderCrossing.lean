import certificates.OrderedSyndrome

namespace ElevenTwenty.AllOrderCrossing
open InstalledSlope TorusAdjacency PacketColumns
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "V" => Vertex f k t
local notation "T" => RepairedRank.tiles f k t
local notation "m" => InventoryRootBudget.m f k t
local notation "Layouts" => InstalledRoot.Shuffle RepairedForms.codec f k t

private theorem mass (hk : 16≤k) : 2^44≤m := by
  have h := InventoryRootBudget.costs f k t (by unfold InventoryRootBudget.digits; omega)
  have pos : 1≤600*InventoryRootBudget.cells k t*InventoryRootBudget.widthBits f k t+
      InventoryRootBudget.densityBits f k t+10*InventoryRootBudget.widthBits f k t := by
    unfold InventoryRootBudget.widthBits; omega
  exact (by decide : 2^44≤1*2^45).trans ((Nat.mul_le_mul_right _ pos).trans h)

/-- One physical layout supplies the balanced Gaussian crossing for every
    enumeration of its retained Newton modes. -/
theorem installed (hk : 16≤k) :
    ∃ s : Layouts,∀ (b : ℕ) (o : Fin (b+b) ≃ Fin (K k) × T),
      let S := RepairedRank.S s o
      m≤2^44*((S.transpose * RepairedRank.H s * S).submatrix (Fin.castAdd b) (Fin.natAdd b)).rank := by
  obtain ⟨s,all⟩ := AllMaskRank.installed (f:=f) (t:=t) hk
  refine ⟨s,?_⟩
  intro b o
  let A := RepairedRank.S s o
  let conn := (A.submatrix id (Fin.castAdd b)).rank+(A.submatrix id (Fin.natAdd b)).rank-A.rank
  have binary : m≤2^38*conn := by
    have h := all (OrderedSyndrome.cut s o) (OrderedSyndrome.balanced s o)
    have tr := OrderedSyndrome.transfer s o
    rw [←PrefixConnectivity.rank] at tr
    exact h.trans (Nat.mul_le_mul_left _ tr)
  have sz : m=2*b := (OrderedSyndrome.size s o).trans (two_mul b).symm
  have large := mass (f:=f) (t:=t) hk
  have enough : 2*b < 2^43*conn := by omega
  rw [sz]
  exact RepairedRank.balanced_prefix s (sz ▸ large) o enough

end ElevenTwenty.AllOrderCrossing
#print axioms ElevenTwenty.AllOrderCrossing.installed
