import certificates.PhysicalCutWitness

namespace ElevenTwenty.PhysicalCorrectionProduct
open PhysicalCutWitness CorrectionWitness ModalViolations InstalledSlope SlopeWalsh
open CorrectedMixture CorrectedPacket CoreStockLabels TorusRoleFibers CorrectionPrices
open PacketSliceWords WeightedPascal RolePackets Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "N" => Fintype.card (Vertex f k t)
local notation "pkts" => Packets (RepairedRank.groups f k t)
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
  (F : Key k (t+8) → Symbol → Symbol)
  (w u : Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4)

noncomputable abbrev correction (r : Fin 3) : pkts r × Fin (2^k) → Symbol :=
  repair (placedTable layout F r) (PhysicalCutWitness.word layout r w) (PhysicalCutWitness.word layout r u)

noncomputable def edits :=
  ∑ r : Fin 3,(univ.filter (fun s : pkts r × Fin (2^k) => correction layout F w u r s≠0)).card

theorem vertex_errors : (edits layout F w u:ℝ)=errors (keys (f:=f) (k:=k) (t:=t)) F w u := by
  simpa only [edits,Nat.cast_sum,correction] using corrections layout F w u

theorem price_product :
    (∏ r,(cost (correction layout F w u r):ℝ))=1024^(3*N-edits layout F w u) := by
  classical
  let a (r : Fin 3) := (univ.filter (fun s => correction layout F w u r s≠0)).card
  have size (r : Fin 3) : Fintype.card (pkts r × Fin (2^k))=N :=
    (Fintype.card_congr (repaired layout r)).symm
  have le (r : Fin 3) : a r≤N := (card_le_univ _).trans_eq (size r)
  simp only [realized,Nat.cast_pow,Nat.cast_ofNat,size]
  change (∏ r,(1024:ℝ)^(N-a r))=1024^(3*N-∑ r,a r)
  rw [prod_pow_eq_pow_sum]; congr 1
  rw [Fin.sum_univ_three,Fin.sum_univ_three]; have x := le 0; have y := le 1; have z := le 2
  omega

noncomputable abbrev score (g : Symbol → Symbol → ℕ) (r : Fin 3) : ℝ :=
  total (placedTable layout F r) g (PhysicalCutWitness.word layout r w)

theorem ordinary_product (ok : ∀ r,compatible (word layout r w) (word layout r u)) :
    (1024:ℝ)^(3*N-edits layout F w u)≤∏ r,score layout F w ordinary r := by
  rw [←price_product]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun r _ => ordinary_witness _ _ _ (ok r))

theorem marked_product (ok : ∀ r,compatible (word layout r w) (word layout r u)) (b : Bool) :
    (1024:ℝ)^(3*N-edits layout F w u)*
      4^(∑ r,nonzeroSide b (word layout r w) (word layout r u))≤∏ r,score layout F w (marked b) r := by
  rw [←price_product,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (fun r _ => marked_witness _ _ _ (ok r) b)

end ElevenTwenty.PhysicalCorrectionProduct
#print axioms ElevenTwenty.PhysicalCorrectionProduct.vertex_errors
#print axioms ElevenTwenty.PhysicalCorrectionProduct.price_product
#print axioms ElevenTwenty.PhysicalCorrectionProduct.ordinary_product
#print axioms ElevenTwenty.PhysicalCorrectionProduct.marked_product
