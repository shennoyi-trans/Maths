import certificates.DescriptionTail

namespace ElevenTwenty.InstalledDescriptions
open SlopeWalsh CoreStockLabels InstalledSlope OuterDeviation DescriptionTail
open TorusAdjacency TorusRoleFibers ModalViolations
open scoped Classical
set_option maxRecDepth 8192
attribute [local irreducible] Nat.pow ZMod

private theorem budget (f k t : ℕ) (large : 14≤k+(t+8)) :
    (64*Fintype.card (Key k (t+8))+2)*2^40≤Fintype.card (Vertex f k t) := by
  let d := k+(t+8)
  let L := f+19*d+9
  let P := Fintype.card (Key k (t+8))
  let X := 2^(6*d)
  let Y := 2^(f+13*d)
  have cost := MatchingOverhead.bits k (t+8) f large
  change (600*P*L+4*(Nat.gcd X Y+Y+X)+10*L)*2^45≤3*X*Y at cost
  have sz : Fintype.card (Vertex f k t)=X*Y := by
    simp only [Vertex,RepairedRoot.loc,Location,Fintype.card_prod,ZMod.card]; rfl
  have paid : 600*P≤600*P*L := Nat.le_mul_of_pos_right _ (by dsimp [L]; omega)
  have fund : (64*P+2)*3≤600*P*L+4*(Nat.gcd X Y+Y+X)+10*L := by dsimp [L] at paid ⊢; omega
  rw [sz]; change (64*P+2)*2^40≤X*Y
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0<3)
  calc
    _ = ((64*P+2)*3)*2^40 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul fund (show 2^40≤2^45 by decide)
    _ ≤ _ := cost
    _ = _ := by ac_rfl

private theorem scale {N P : ℕ} (h : (64*P+2)*2^40≤N) :
    (2:ℝ)^(64*P)*(4*Real.exp (-(N:ℝ)/(32*2048^2)))≤Real.exp (-(Real.log 2*(3*N)/2^30)) := by
  have b : ((64*(P:ℝ)+2)*2^40)≤N := by exact_mod_cast h
  have factor : (2:ℝ)^(64*P)*4=Real.exp (Real.log 2*(64*(P:ℝ)+2)) := by
    have e : Real.log 2*(64*(P:ℝ)+2)=((64*P+2:ℕ):ℝ)*Real.log 2 := by push_cast; ring
    rw [e,Real.exp_nat_mul,Real.exp_log (by norm_num),pow_add]; norm_num
  rw [←mul_assoc,factor,←Real.exp_add,Real.exp_le_exp]
  have lg : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have pos : 0≤64*(P:ℝ)+2 := by positivity
  have nn : 0≤3*(N:ℝ) := by positivity
  nlinarith only [b,mul_le_mul_of_nonneg_right lg pos,mul_le_mul_of_nonneg_right lg nn]

private theorem numeric {x y : ℕ} (hx : 0<x) (hy : 0<y) {K : Type} [Fintype K]
    (obs : Fin 3 → Location x y → K) (h : (64*Fintype.card K+2)*2^40≤Fintype.card (Location x y)) :
    chance (fun w => ∃ F,excessive obs w F) ≤ Real.exp (-(Real.log 2*(3*Fintype.card (Location x y))/2^30)) := by
  have cnt : Fintype.card (K → G → G)=2^(64*Fintype.card K) := by
    have card : Fintype.card G=16 := by simp [G,SignWick.Row,ZMod.card]
    rw [Fintype.card_fun,Fintype.card_fun,card,show 16^16=2^64 by decide,←pow_mul]
  have b := bound hx hy obs
  rw [cnt,Nat.cast_pow,Nat.cast_ofNat] at b
  exact b.trans (scale h)

/-- The threshold holds simultaneously for all low-error descriptions on the original
    unconditioned four physical cycles, for the entire legal root. -/
theorem installed (f k t : ℕ) (large : 14≤k+(t+8)) :
    let N := Fintype.card (Vertex f k t)
    chance (fun w => ∃ F,excessive (keys (f:=f) (k:=k) (t:=t)) w F)≤
    Real.exp (-(Real.log 2*(3*N)/2^30)) :=
  numeric (x:=6*(k+(t+8))) (y:=f+13*(k+(t+8))) (by omega) (by omega)
    (keys (f:=f) (k:=k) (t:=t)) (budget f k t large)

def approximable {f k t : ℕ} (F : Key k (t+8) → G → G) :=
  ∃ (A : G →+ G) (c : Key k (t+8) → G),
    roleMean (fun i (x : Vertex f k t) =>
      PoolVariance.mean (fun s : G => if F (keys i x) s=A s+c (keys i x) then (0:ℝ) else 1))≤389/2560

/-- A single outer draw works for all descriptions and all partial cycles
    with at most m/80 corrections. -/
theorem common (f k t : ℕ) (large : 14≤k+(t+8)) :
    let N := Fintype.card (Vertex f k t)
    chance (fun w => ∃ (F : Key k (t+8) → G → G), ∃ u,
      errors (keys (f:=f) (k:=k) (t:=t)) F w u≤3*(N:ℝ)/80 ∧
        ¬approximable (f:=f) F)≤ Real.exp (-(Real.log 2*(3*N)/2^30)) := by
  intro N
  apply (chance_mono _ _ ?_).trans (installed f k t large)
  rintro w ⟨F,u,cap,no⟩
  refine ⟨F,?_,u,cap⟩
  by_contra! small
  obtain ⟨A,c,h⟩ := InstalledSlope.installed f k t F small
  apply no; exact ⟨A,c,h.trans (by linarith only [small])⟩

end ElevenTwenty.InstalledDescriptions
#print axioms ElevenTwenty.InstalledDescriptions.installed
#print axioms ElevenTwenty.InstalledDescriptions.common
