import certificates.ZeroModeWeight
import certificates.InstalledDescriptions
import certificates.CorrectionLinks

namespace ElevenTwenty.InstalledZeroModes
open ZeroModeWeight InstalledSlope TorusRoleFibers OuterDeviation TorusAdjacency Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

private theorem budget (f k t : ℕ) (large : 14≤k+(t+8)) :
    let d := k+(t+8)
    let x := 6*d
    let y := f+13*d
    (2+4*(Nat.gcd (2^x) (2^y)+2^x+2^y))*2^40≤Fintype.card (Vertex f k t) := by
  intro d x y
  let X := 2^x
  let Y := 2^y
  let L := f+19*d+9
  let P := Fintype.card (CoreStockLabels.Key k (t+8))
  have h := MatchingOverhead.bits k (t+8) f large
  change (600*P*L+4*(Nat.gcd X Y+Y+X)+10*L)*2^45≤3*X*Y at h
  have sz : Fintype.card (Vertex f k t)=X*Y := by
    simp only [Vertex,RepairedRoot.loc,Location,Fintype.card_prod,ZMod.card]; rfl
  rw [sz]
  change (2+4*(Nat.gcd X Y+X+Y))*2^40≤X*Y
  have a : 2+4*(Nat.gcd X Y+X+Y)≤600*P*L+4*(Nat.gcd X Y+Y+X)+10*L := by dsimp [L]; omega
  have b := Nat.mul_le_mul a (show 3*2^40≤2^45 by decide)
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0<3)
  calc
    _ = (2+4*(Nat.gcd X Y+X+Y))*(3*2^40) := by ac_rfl
    _ ≤ _ := b.trans h
    _ = _ := by ac_rfl

variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "V" => Vertex f k t
local notation "W" => Cycles xexp yexp 4

noncomputable def zeros (layout : InstalledRoot.Shuffle RepairedForms.codec f k t) (r : Fin 3) (w : W) :=
  zcount (CorrectedRole.blocks (RolePackets.repaired layout r) (readRole xexp yexp 4 r w))

/-- For every legal layout, the balanced-cut support loss has an exponentially
    small exception under the uniform law of the four full physical cycles. -/
theorem installed (layout : InstalledRoot.Shuffle RepairedForms.codec f k t) (large : 14≤k+(t+8)) :
    let N := Fintype.card V
    chance (fun w => 3*N≤15*∑ r,zeros layout r w)≤Real.exp (-(Real.log 2*(3*N)/2^16)) := by
  intro N
  let g := Nat.gcd (2^xexp) (2^yexp)+2^xexp+2^yexp
  have paid := budget f k t large
  change (2+4*g)*2^40≤N at paid
  have bounded (a b c : ℕ) (r : Fin 3) : (![a,b,c] r:ℕ)-1≤a+c+b := by
    fin_cases r <;> simp <;> omega
  have sg (r : Fin 3) : orbitCount xexp yexp r-1≤g := bounded _ _ _ r
  have h (r : Fin 3) : chance (fun w => N≤15*zeros layout r w)≤
      (2:ℝ)^(4*g)*Real.exp (-(Real.log 2*N/7680)) := by
    have u := physical (RolePackets.repaired layout r) r
    rw [←Fintype.card_congr (RolePackets.repaired layout r)] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 (sg r)))
      (Real.exp_pos _).le
  have cover (w : W) (hs : 3*N≤15*∑ r,zeros layout r w) : ∃ r,N≤15*zeros layout r w := by
    by_contra! all
    rw [Fin.sum_univ_three] at hs
    have a := all 0
    have b := all 1
    have c := all 2
    omega
  have unionBound := (union _ _ cover).trans (sum_le_sum (fun i _ => h i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at unionBound
  apply unionBound.trans
  have paid' : ((2+4*(g:ℝ))*2^40)≤N := by exact_mod_cast paid
  have cost : (3:ℝ)*2^(4*g)≤Real.exp (Real.log 2*(2+4*(g:ℝ))) := by
    rw [show Real.log 2*(2+4*(g:ℝ))=((2+4*g:ℕ):ℝ)*Real.log 2 by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num),pow_add]
    apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left paid' (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
    mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le (Nat.cast_nonneg N : (0:ℝ)≤N)]

end ElevenTwenty.InstalledZeroModes
#print axioms ElevenTwenty.InstalledZeroModes.installed
