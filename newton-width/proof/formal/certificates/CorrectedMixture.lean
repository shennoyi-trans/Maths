import certificates.CorrectedRole
import certificates.CorrectionPrices
import certificates.InstalledSlope

namespace ElevenTwenty.CorrectedMixture
open CorrectedRole CorrectedPacket CorrectionPrices PacketSliceWords WeightedPascal
open TorusAdjacency TorusRoleFibers Finset PoolVariance
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {P : Type} [Fintype P] {n x y : ℕ}

noncomputable def total (F : P → Fin n → Symbol → Symbol) (w : Symbol → Symbol → ℕ) (a : P → Word n) : ℝ :=
  ∑ e : P × Fin n → Symbol,(cost e:ℝ)*moment (fun p i s => F p i s+e (p,i)) w a

theorem bound (e : Location x y ≃ P × Fin n) (r : Fin 3) (F : P → Fin n → Symbol → Symbol)
    (w : Symbol → Symbol → ℕ) (cap : P → Fin n → ℕ)
    (step : ∀ p i b v c,(∑ s,w (b+s) (v+(F p i s+c)))≤cap p i) :
    mean (fun a => total F w (CorrectedRole.blocks e (readRole x y 4 r a))) ≤
      (1039:ℝ)^(Fintype.card (P × Fin n))*((2:ℝ)^(4*(orbitCount x y r-1))*
        ((∏ p,∏ i,cap p i : ℕ) / (Nat.card (P → Word n):ℝ))) := by
  let B : ℝ := (2:ℝ)^(4*(orbitCount x y r-1))*((∏ p,∏ i,cap p i : ℕ)/(Nat.card (P → Word n):ℝ))
  let M (u : P × Fin n → Symbol) (a : Cycles x y 4) :=
    (moment (fun p i s => F p i s+u (p,i)) w (CorrectedRole.blocks e (readRole x y 4 r a)):ℝ)
  have cap' (u : P × Fin n → Symbol) : mean (M u)≤B := by
    have h := physical e r (fun p i s => F p i s+u (p,i)) w cap (fun p i b v => step p i b v _)
    simpa only [M,B,mean,Nat.card_eq_fintype_card] using h
  have z : (∑ u : P × Fin n → Symbol,(cost u:ℝ))=1039^Fintype.card (P × Fin n) := by
    exact_mod_cast partition (I:=P × Fin n)
  change mean (fun a => ∑ u,(cost u:ℝ)*M u a)≤_*B
  rw [mean_sum]
  simp only [mean_mul]
  calc
    _ ≤ ∑ u : P × Fin n → Symbol,(cost u:ℝ)*B := sum_le_sum
      (fun u _ => mul_le_mul_of_nonneg_left (cap' u) (Nat.cast_nonneg _))
    _ = _ := by rw [←sum_mul,z]

open CoreStockLabels InstalledSlope RolePackets in
theorem installed {f k t : ℕ} (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (r : Fin 3) (F : Key k (t+8) → Symbol → Symbol) (w : Symbol → Symbol → ℕ)
    (cap : Key k (t+8) → ℕ)
    (step : ∀ p b v c,(∑ s,w (b+s) (v+(F p s+c)))≤cap p) :
    let e := repaired layout r
    let key := fun p i => keys (f:=f) (k:=k) (t:=t) r (e.symm (p,i))
    let x := 6*(k+(t+8))
    let y := f+13*(k+(t+8))
    let P := Packets (RepairedRank.groups f k t) r
    mean (fun a => total (fun p i => F (key p i)) w (CorrectedRole.blocks e (readRole x y 4 r a))) ≤
      (1039:ℝ)^Fintype.card (P × Fin (2^k))*((2:ℝ)^(4*(orbitCount x y r-1))*
        ((∏ p,∏ i,cap (key p i) : ℕ)/(Nat.card (P → Word (2^k)):ℝ))) := by
  intro e key x y P
  exact bound (P:=P) (n:=2^k) (x:=x) (y:=y) e r (fun p i => F (key p i)) w (fun p i => cap (key p i))
    (fun p i b v c => step (key p i) b v c)

end ElevenTwenty.CorrectedMixture
#print axioms ElevenTwenty.CorrectedMixture.bound
#print axioms ElevenTwenty.CorrectedMixture.installed
