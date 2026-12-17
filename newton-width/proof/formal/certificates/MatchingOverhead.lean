import certificates.RepairedEntropy
import certificates.OuterSlotSum

namespace ElevenTwenty.MatchingOverhead
open PacketSliceWords Real PoolTable
open InventoryTransport OrbitEntropy
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxHeartbeats 800000

section Types
variable {I C R : Type} [Fintype I] [Fintype C] [Fintype R]

noncomputable def profile (f : I → C) (v : I → Symbol) (cy : C × Symbol) : Fin (Fintype.card I+1) :=
  ⟨histogram f v cy.1 cy.2,by
    classical
    change Nat.card (Fiber (joint f v) (cy.1,cy.2)) < _
    rw [Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le (Fintype.card_le_of_injective _ Subtype.val_injective)⟩

omit [Fintype C] in
theorem same_profile (f : I → C) (v w : I → Symbol) :
    profile f v=profile f w ↔ Same (joint f v) (joint f w) := by
  constructor
  · intro eq cy
    exact congrArg Fin.val (congrFun eq cy)
  · intro h; funext cy; exact Fin.ext (h cy)

theorem descriptions (f : I → C) (v : R → I → Symbol) :
    (Finset.univ.image (fun r => profile f (v r))).card ≤
      (Fintype.card I+1)^(Fintype.card C*16) := by
  have card : Fintype.card Symbol=16 := by change Fintype.card (Fin 4 → ZMod 2)=16; simp
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,card] using
    Finset.card_le_univ (Finset.univ.image (fun r => profile f (v r)))
end Types

/-- The bit length also covers the padded source with 280 ports per torus location. -/
theorem slot_log (d f : ℕ) :
    log ((280*(2:ℝ)^(6*d)*2^(f+13*d))+1)/log 2≤f+19*(d:ℝ)+9 := by
  let n := f+19*d
  have eq : (2:ℝ)^(6*d)*2^(f+13*d)=2^n := by rw [← pow_add]; congr 1; dsimp [n]; omega
  have p : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
  have bound : 280*(2:ℝ)^(6*d)*2^(f+13*d)+1≤2^(n+9) := by
    rw [mul_assoc,eq,pow_add (2:ℝ) n 9,show (2:ℝ)^9=512 by norm_num]
    linarith only [p]
  have lg := log_le_log (by positivity) bound
  rw [log_pow] at lg
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  simpa only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using lg

/-- Simultaneously funds inventory descriptions, entropy discrepancy, torus fibers and
    a polynomial factor using actual complete key cardinality. -/
theorem bits (k h f : ℕ) (large : 14≤k+h) :
    let d := k+h
    let X := 2^(6*d)
    let Y := 2^(f+13*d)
    let L := f+19*d+9
    (600*Fintype.card (CoreStockLabels.Key k h)*L+4*(Nat.gcd X Y+Y+X)+10*L)*2^45≤3*X*Y := by
  intro d X Y L
  let b := 2^f*2^d
  let s := 2^(f+14*d)
  have grow : L≤29*b := by
    have o : 1≤b := Nat.one_le_iff_ne_zero.mpr (by dsimp [b]; positivity)
    have left : 2^f≤b := Nat.le_mul_of_pos_right _ (by positivity)
    have right : 2^d≤b := Nat.le_mul_of_pos_left _ (by positivity)
    dsimp [L]
    have i := Nat.lt_two_pow_self (n:=f)
    have j := Nat.lt_two_pow_self (n:=d)
    omega
  have factor : 2^(13*d)*b=s := by
    dsimp [b,s]
    rw [← pow_add,← pow_add]
    congr 1; omega
  have keyCost : Fintype.card (CoreStockLabels.Key k h)*L≤(280*29)*s := by
    rw [key_count]
    change 280*2^(13*d)*L≤_
    calc
      _ ≤ 280*2^(13*d)*(29*b) := Nat.mul_le_mul_left _ grow
      _ = _ := by rw [← factor]; ring
  have ys : Y≤s := Nat.pow_le_pow_right (by decide) (show f+13*d≤f+14*d by omega)
  have xy : X≤Y := Nat.pow_le_pow_right (by decide) (show 6*d≤f+13*d by omega)
  have gcd := Nat.gcd_le_left Y (show 0<X by dsimp [X]; positivity)
  have bs : b≤s := by rw [← factor]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have spend : 4900000*2^45≤3*2^(5*d) :=
    (by decide : 4900000*2^45≤3*2^70).trans
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)))
  have product : 2^(5*d)*s=X*Y := by
    dsimp [s,X,Y]
    rw [← pow_add,← pow_add]
    congr 1; omega
  calc
    _ ≤ (4900000*s)*2^45 := Nat.mul_le_mul_right _ (by
      rw [Nat.mul_assoc 600]
      omega)
    _ = (4900000*2^45)*s := by ring
    _ ≤ (3*2^(5*d))*s := Nat.mul_le_mul_right _ spend
    _ = 3*X*Y := by rw [Nat.mul_assoc,product,Nat.mul_assoc]

end ElevenTwenty.MatchingOverhead
#print axioms ElevenTwenty.MatchingOverhead.same_profile
#print axioms ElevenTwenty.MatchingOverhead.descriptions
#print axioms ElevenTwenty.MatchingOverhead.slot_log
#print axioms ElevenTwenty.MatchingOverhead.bits
