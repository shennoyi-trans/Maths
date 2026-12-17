import certificates.InstalledDescriptions
import certificates.ShuffleAveraging

namespace ElevenTwenty.InventoryRootBudget
open InstalledSlope CoreStockLabels TorusAdjacency PacketSliceWords MatchedAssignments
open MatchingOverhead OrbitEntropy MatchingMargins Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable (f k t : ℕ)
abbrev digits := k+(t+8)
abbrev widthBits := f+19*(digits k t)+9
abbrev cells := Fintype.card (Key k (t+8))
abbrev densityBits := 4*(Nat.gcd (2^(6*(digits k t))) (2^(f+13*(digits k t)))+
  2^(f+13*(digits k t))+2^(6*(digits k t)))
noncomputable def m : ℕ := 3*Fintype.card (Vertex f k t)
abbrev profileBits := 256*cells k t*widthBits f k t

theorem costs (large : 14≤digits k t) :
    (600*cells k t*widthBits f k t+densityBits f k t+10*widthBits f k t)*2^45≤m f k t := by
  have h := MatchingOverhead.bits k (t+8) f large
  have sz : Fintype.card (Vertex f k t)=2^(6*(digits k t))*2^(f+13*(digits k t)) := by
    simp only [Vertex,RepairedRoot.loc,Location,Fintype.card_prod,ZMod.card]
  unfold m; rw [sz,←Nat.mul_assoc 3]; exact h

theorem logs : log ((Fintype.card (Gadget (Vertex f k t) × Fin 140):ℝ)+1)/log 2≤widthBits f k t := by
  have sz : Fintype.card (Gadget (Vertex f k t) × Fin 140)=280*2^(6*(digits k t))*2^(f+13*(digits k t)) := by
    simp only [Gadget,Vertex,RepairedRoot.loc,Location,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ZMod.card]
    change (2*(2^(6*(digits k t))*2^(f+13*(digits k t))))*140=_; ring
  rw [sz]; simpa only [widthBits,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using slot_log (digits k t) f

theorem fee {H D : ℝ} (large : 14≤digits k t)
    (typeLoss : H-D≤15*(Fintype.card (Key k (t+8) × Symbol):ℝ)*
      log ((Fintype.card (Gadget (Vertex f k t) × Fin 140):ℝ)+1)/log 2) :
    let M : ℝ := m f k t
    2/3*(H-D)+(3*M/65536+(densityBits f k t:ℝ)/3+profileBits f k t)≤(3/65536+1/2^40)*M := by
  intro M
  let P : ℝ := cells k t
  let L : ℝ := widthBits f k t
  let g : ℝ := densityBits f k t
  have sym : Fintype.card Symbol=16 := by simp [Symbol,ZMod.card]
  rw [Fintype.card_prod,sym,Nat.cast_mul,Nat.cast_ofNat] at typeLoss
  have type' : H-D≤240*P*L := by
    have h := mul_le_mul_of_nonneg_left (logs f k t) (by positivity : 0≤15*(P*16))
    change H-D≤15*(P*16)*_/log 2 at typeLoss
    rw [mul_div_assoc] at typeLoss
    exact typeLoss.trans (h.trans_eq (by dsimp only [L]; ring))
  have root : (600*P*L+g+10*L)*2^45≤M := by
    dsimp only [P,L,g,M]; exact_mod_cast costs f k t large
  have pl : 0≤P*L := by dsimp only [P,L]; positivity
  have l : 0≤L := Nat.cast_nonneg _
  have gr : 0≤g := Nat.cast_nonneg _
  have mass : 0≤M := Nat.cast_nonneg _
  have pr : (profileBits f k t:ℝ)=256*P*L := by simp only [profileBits,Nat.cast_mul,Nat.cast_ofNat,P,L]
  rw [pr]
  change 2/3*(H-D)+(3*M/65536+g/3+256*P*L)≤_
  nlinarith only [type',root,pl,l,gr,mass]

end ElevenTwenty.InventoryRootBudget
#print axioms ElevenTwenty.InventoryRootBudget.costs
#print axioms ElevenTwenty.InventoryRootBudget.logs
#print axioms ElevenTwenty.InventoryRootBudget.fee
