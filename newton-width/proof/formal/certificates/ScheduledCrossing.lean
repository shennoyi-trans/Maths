import certificates.AllOrderCrossing
import certificates.AdmissibleRoot
import certificates.RootExponent
import certificates.SelectedCrossing

namespace ElevenTwenty.ScheduledCrossing
open PacketColumns InstalledSlope TorusAdjacency RootSizes
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192

private theorem has_order {k : ℕ} (hk : 0<k) (T : Type) [Fintype T] :
    ∃ b,Nonempty (Fin (b+b) ≃ Fin (K k) × T) := by
  let b := 2^(k-1)*Fintype.card T
  refine ⟨b,⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  simp only [Fintype.card_prod,Fintype.card_fin]
  have hk' : k-1+1=k := by omega
  have size : K k=2^(k-1)*2 := by change 2^k=_; rw [←pow_succ,hk']
  rw [size]; dsimp only [b]; ring

/-- On the actual root schedule the retained-mode cardinality is even. One
    layout and this same balanced length work for all its enumerations. -/
theorem installed {u : ℕ} (hu : 26≤u) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let T := RepairedRank.tiles f k t
    ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
      Nonempty (Fin (b+b) ≃ Fin (K k) × T) ∧
      ∀ o : Fin (b+b) ≃ Fin (K k) × T,
        let S := RepairedRank.S s o
        let C := (S.transpose*RepairedRank.H s*S).submatrix (Fin.castAdd b) (Fin.natAdd b)
        (mass a f k : ℝ)/((2^44*2048*(ratio:ℝ))*(u:ℝ)^((11:ℝ)/20))≤(C.rank:ℝ) ∧
          ∃ l : Fin C.rank ↪ Fin b,∃ r : Fin C.rank ↪ Fin b,(C.submatrix l r).det≠0 := by
  intro a k t f T
  obtain ⟨hk,hw⟩ := AdmissibleRoot.window hu
  change 16≤k at hk
  change k+(t+8)=a-2 at hw
  obtain ⟨s,works⟩ := AllOrderCrossing.installed (f:=f) (t:=t) hk
  obtain ⟨b,eb⟩ := has_order (by omega : 0<k) (↥T)
  refine ⟨s,b,eb,?_⟩
  intro o S C
  refine ⟨?_,SelectedCrossing.minor C⟩
  have sz : InventoryRootBudget.m f k t=modes a f := by
    simp only [InventoryRootBudget.m,Vertex,RepairedRoot.loc,Location,Fintype.card_prod,ZMod.card,hw,modes]
    ring
  apply RootExponent.exponent_bound a u f C.rank (by dsimp [a]; omega) (by omega) (by dsimp [a]; omega)
  rw [←sz]; exact works b o

end ElevenTwenty.ScheduledCrossing
#print axioms ElevenTwenty.ScheduledCrossing.installed
