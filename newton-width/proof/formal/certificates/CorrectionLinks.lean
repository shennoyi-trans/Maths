import certificates.CorrectionWitness
import certificates.CorrectionMargin

namespace ElevenTwenty.CorrectionLinks
open PacketSliceWords SlopeWalsh CorrectedPacket CorrectionWitness CorrectedMixture
open PoolVariance CorrectionMargin InstalledSlope CoreStockLabels RolePackets WeightedPascal
open Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

theorem fraction (F : G → G) (A : G →+ G) (c : G) :
    mean (fun s : G => if F s=A s+c then (0:ℝ) else 1)=(mistakes F A c).card/16 := by
  classical
  have eq (s : G) : (if F s=A s+c then (0:ℝ) else 1)=
      (if s∈mistakes F A c then 1 else 0) := by by_cases h : F s=A s+c <;> simp [mistakes,h]
  simp only [mean,eq]
  simp [G,SignWick.Row,ZMod.card]

private theorem same_product {V : Type} {P : Fin 3 → Type} [Fintype V] [∀ i,Fintype (P i)] {n : ℕ}
    (e : ∀ i,V ≃ P i × Fin n) (g : Fin 3 → V → ℝ) :
    (∏ i,∏ p,∏ j,g i ((e i).symm (p,j)))=∏ z : Fin 3 × V,g z.1 z.2 := by
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [←Fintype.prod_prod_type (fun a => g i ((e i).symm a))]
  exact Equiv.prod_comp (e i).symm (g i)

/-- Products on every legal layout use the actual global mean error of the description.
    These are the normalized single-slot constants in the two role moment bounds. -/
theorem product_budget {f k t : ℕ} (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (F : Key k (t+8) → G → G) (A : G →+ G) (c : Key k (t+8) → G)
    (h : roleMean (fun i (x : Vertex f k t) =>
      mean (fun s : G => if F (keys i x) s=A s+c (keys i x) then (0:ℝ) else 1))≤389/2560) :
    let e := repaired layout
    let d := fun i p j =>
      let key := keys (f:=f) (k:=k) (t:=t) i ((e i).symm (p,j))
      ((mistakes (F key) A (c key)).card:ℝ)/16
    let m := Fintype.card (Fin 3 × Vertex f k t)
    (∏ i,∏ p,∏ j,(9/16+d i p j))≤(1829/2560:ℝ)^m ∧
    (∏ i,∏ p,∏ j,(1+(22/7)*d i p j))≤(13239/8960:ℝ)^m := by
  intro e d m
  let err (i : Fin 3) (x : Vertex f k t) := ((mistakes (F (keys i x)) A (c (keys i x))).card:ℝ)/16
  let D := fun z : Fin 3 × Vertex f k t => err z.1 z.2
  have pos (z) : 0≤D z := by unfold D err; positivity
  have avg : mean D≤389/2560 := by
    rw [mean_prod]
    simp only [fraction] at h
    exact h
  constructor
  · rw [same_product e (fun i x => 9/16+err i x)]; exact CorrectionMargin.ordinary D pos avg
  · rw [same_product e (fun i x => 1+(22/7)*err i x)]; exact CorrectionMargin.marked D pos avg

end ElevenTwenty.CorrectionLinks
#print axioms ElevenTwenty.CorrectionLinks.fraction
#print axioms ElevenTwenty.CorrectionLinks.product_budget
