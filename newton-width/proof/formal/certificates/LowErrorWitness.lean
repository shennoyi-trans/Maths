import certificates.CorrectionBranch

namespace ElevenTwenty.LowErrorWitness
open PhysicalCutWitness PhysicalCorrectionProduct CorrectionBranch CorrectionWitness
open CorrectedPacket InstalledSlope InstalledDescriptions CoreStockLabels TorusRoleFibers
open PacketSliceWords WeightedPascal RolePackets Finset PoolVariance OuterDeviation
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "W" => Cycles xexp yexp 4
local notation "V" => Vertex f k t
local notation "N" => Fintype.card V
local notation "D" => ∑ r,4*(orbitCount xexp yexp r-1)
local notation "pkts" => Packets (RepairedRank.groups f k t)
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
  (F : Key k (t+8) → Symbol → Symbol)

def witness (w : W) := ∃ (u : W) (cut : ∀ r,pkts r × Fin (2^k) → Bool),
  2*∑ r,picked false (cut r)=3*N ∧
  (∀ r p i,mode (word layout r u p) i=if cut r (p,i) then mode (word layout r w p) i else 0) ∧
  80*edits layout F w u≤3*N

def regular (w : W) := 15*(∑ r,InstalledZeroModes.zeros layout r w)≤3*N

private theorem density (large : 14≤k+(t+8)) : 512*D≤3*N := by
  let X := 2^xexp
  let Y := 2^yexp
  let L := f+19*(k+(t+8))+9
  let P := Fintype.card (Key k (t+8))
  have h := MatchingOverhead.bits k (t+8) f large
  change (600*P*L+4*(Nat.gcd X Y+Y+X)+10*L)*2^45≤3*X*Y at h
  have sz : N=X*Y := by
    simp only [Vertex,RepairedRoot.loc,TorusAdjacency.Location,Fintype.card_prod,ZMod.card]; rfl
  have ds (a b c : ℕ) : 4*(a-1)+4*(b-1)+4*(c-1)≤4*(a+b+c) := by omega
  have q : D≤4*(Nat.gcd X Y+Y+X) := by
    rw [Fin.sum_univ_three]; exact ds _ _ _
  rw [sz,mul_comm 512]
  calc
    _ ≤ _ := Nat.mul_le_mul (q.trans (show 4*(Nat.gcd X Y+Y+X)≤600*P*L+4*(Nat.gcd X Y+Y+X)+10*L by omega))
      (by decide : 512≤2^45)
    _ ≤ _ := h
    _ = _ := by ac_rfl

/-- Fix the legal layout and the full-key table. Its common affine approximant
    may be chosen from the table before sampling the entire physical cycle tuple. -/
theorem fixed (large : 14≤k+(t+8)) (aff : approximable (f:=f) F) :
    chance (fun w => witness layout F w ∧ regular layout w)≤
      3/Real.exp (Real.log 2*((3*N:ℕ):ℝ)/32) := by
  classical
  obtain ⟨A,c,err⟩ := aff
  obtain ⟨h,ok⟩ := exists_test A
  let m := 3*N
  let S := Real.exp (Real.log 2*(m:ℝ)/32)
  let B := budget layout F A c h
  let Y := fun (r : Fin 3) (w : W) => score layout F w (test h) r
  let T := fun w : W => witness layout F w ∧ regular layout w
  have pos (r : Fin 3) : 0<B r := positive layout F A c h r
  have nn (r : Fin 3) (w : W) : 0≤Y r w := by
    unfold Y score CorrectedMixture.total; exact sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have expBound (w : W) (hw : T w) : S^3*(∏ r,B r)≤∏ r,Y r w := by
    obtain ⟨⟨u,cut,bal,eq,et⟩,zero⟩ := hw
    have yes (r : Fin 3) : compatible (word layout r w) (word layout r u) := by
      intro p i; rw [eq]; cases cut r (p,i) <;> simp [allowed]
    let j (b : Bool) := ∑ r,nonzeroSide b (word layout r w) (word layout r u)
    have quota (b : Bool) : 13*m≤30*j b := marked_quota layout cut w u eq bal zero b
    have bnd := mul_le_mul_of_nonneg_left (combined layout F A c h err) (by positivity : 0≤S^3)
    apply bnd.trans
    cases h with
    | none =>
      have h' := CorrectionThreshold.compare false et (quota false) (density large)
      exact (by simpa only [Bool.false_eq_true,ite_false,mul_one] using h' :
        S^3*(1039^m*((2:ℝ)^D*(1829/2560)^m))≤1024^(m-edits layout F w u)).trans
        (ordinary_product layout F w u yes)
    | some b =>
      exact (CorrectionThreshold.compare true et (quota b) (density large)).trans (marked_product layout F w u yes b)
  have use := CorrectionPrices.joint T Y B S (Real.exp_pos _) pos nn (marginal layout F A c h ok) expBound
  rw [chance_eq,Nat.card_eq_fintype_card]
  change (∑ w,mark (T w))/(Fintype.card W:ℝ)≤3/S
  have same (w : W) : mark (T w)=(if T w then (1:ℝ) else 0) := by by_cases h : T w <;> simp [mark,h]
  simp_rw [same]; exact use

end ElevenTwenty.LowErrorWitness
#print axioms ElevenTwenty.LowErrorWitness.fixed
