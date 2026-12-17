import certificates.LowErrorWitness

namespace ElevenTwenty.InstalledLowError
open InstalledSlope InstalledDescriptions LowErrorWitness PhysicalCorrectionProduct
open SlopeWalsh CoreStockLabels TorusRoleFibers TorusAdjacency ModalViolations
open OuterDeviation DescriptionTail Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

private theorem funds (f k t : ℕ) (large : 14≤k+(t+8)) :
    let m := 3*Fintype.card (Vertex f k t)
    let P := Fintype.card (Key k (t+8))
    64*(64*P+2)≤m ∧ 2^32≤m := by
  intro m P
  let d := k+(t+8)
  let L := f+19*d+9
  let X := 2^(6*d)
  let Y := 2^(f+13*d)
  have h := MatchingOverhead.bits k (t+8) f large
  change (600*P*L+4*(Nat.gcd X Y+Y+X)+10*L)*2^45≤3*X*Y at h
  have sz : m=3*X*Y := by dsimp only [m,Vertex,RepairedRoot.loc,Location]; rw [Fintype.card_prod,ZMod.card,ZMod.card]; exact (Nat.mul_assoc ..).symm
  have p : 600*P≤600*P*L := Nat.le_mul_of_pos_right _ (by dsimp [L]; omega)
  have b : 64*P+2≤600*P*L+4*(Nat.gcd X Y+Y+X)+10*L := by dsimp [L] at p ⊢; omega
  rw [sz]
  have upper := (Nat.mul_le_mul_right (2^45) b).trans h
  constructor
  · rw [Nat.mul_comm 64]; exact (Nat.mul_le_mul_left _ (by decide : 64≤2^45)).trans upper
  · exact (show 2^32≤2*2^45 by decide).trans ((Nat.mul_le_mul_right _ (show 2≤64*P+2 by omega)).trans upper)

private theorem cost {m P : ℕ} (fund : 64*(64*P+2)≤m) :
    (2:ℝ)^(64*P)*(3/exp (log 2*(m:ℝ)/32))≤exp (-(log 2*m/64)) := by
  have f : 64*(64*(P:ℝ)+2)≤m := by exact_mod_cast fund
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _),←exp_add]
  have pp : (2:ℝ)^(64*P)*3≤2^(64*P+2) := by rw [pow_add]; apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply pp.trans
  rw [←exp_log (by positivity : 0<(2:ℝ)^(64*P+2)),log_pow,exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right f (log_pos (by norm_num : (1:ℝ)<2)).le]

private theorem join {m : ℕ} (large : 2^32≤m) :
    exp (-(log 2*(m:ℝ)/64))+exp (-(log 2*m/2^16))+exp (-(log 2*m/2^30))≤
      exp (-(log 2*m/2^31)) := by
  let z := log 2*(m:ℝ)
  have p : 0≤z := mul_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (Nat.cast_nonneg _)
  have a : exp (-(z/64))≤exp (-(z/2^30)) := exp_le_exp.mpr (by linarith only [p])
  have b : exp (-(z/2^16))≤exp (-(z/2^30)) := exp_le_exp.mpr (by linarith only [p])
  have grow : (2:ℝ)^32≤m := by exact_mod_cast large
  have c : (3:ℝ)≤exp (z/2^31) := by
    calc
      _ ≤ exp (2*log 2) := by rw [two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left grow (log_pos (by norm_num : (1:ℝ)<2)).le])
  change exp (-(z/64))+exp (-(z/2^16))+exp (-(z/2^30))≤exp (-(z/2^31))
  calc
    _ ≤ 3*exp (-(z/2^30)) := by linarith only [a,b]
    _ ≤ _ := mul_le_mul_of_nonneg_right c (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "N" => Fintype.card (Vertex f k t)
local notation "Table" => Key k (t+8) → G → G

/-- All tables, balanced masks and partial physical tuples are chosen after sampling
    the outer four cycles. The fixed legal shuffle is arbitrary. -/
theorem installed (layout : InstalledRoot.Shuffle RepairedForms.codec f k t) (large : 14≤k+(t+8)) :
    chance (fun w => ∃ F,witness layout F w)≤exp (-(log 2*(3*N)/2^31)) := by
  classical
  let m := 3*N
  let P := Fintype.card (Key k (t+8))
  let good := fun (F : Table) (w : W) => witness layout F w ∧ regular layout w ∧ approximable (f:=f) F
  let high := fun (w : W) => ∃ F : Table, ∃ u,
    errors (keys (f:=f) (k:=k) (t:=t)) F w u≤3*(N:ℝ)/80 ∧ ¬approximable (f:=f) F
  let zero := fun w : W => 3*N≤15*∑ r,InstalledZeroModes.zeros layout r w
  let ev : Fin 3 → W → Prop := ![fun w => ∃ F,good F w,zero,high]
  have cover (w : W) (hw : ∃ F,witness layout F w) : ∃ j,ev j w := by
    obtain ⟨F,h⟩ := hw
    by_cases reg : regular layout w
    · by_cases aff : approximable (f:=f) F
      · exact ⟨0,F,h,reg,aff⟩
      · obtain ⟨u,_,_,_,small⟩ := h
        refine ⟨2,F,u,?_,aff⟩
        rw [←vertex_errors layout F w u]
        have e : 80*(edits layout F w u:ℝ)≤3*N := by exact_mod_cast small
        linarith
    · exact ⟨1,le_of_lt (lt_of_not_ge reg)⟩
  have p (F : Table) : chance (good F)≤3/exp (log 2*(m:ℝ)/32) := by
    by_cases aff : approximable (f:=f) F
    · exact (chance_mono _ _ (fun w h => ⟨h.1,h.2.1⟩)).trans (fixed layout F large aff)
    · have impossible : chance (good F)=0 := by
        rw [chance_eq]; simp [good,aff,mark]
      rw [impossible]; positivity
  have card : Fintype.card Table=2^(64*P) := by
    have a : Fintype.card G=16 := by simp [G,SignWick.Row,ZMod.card]
    rw [Fintype.card_fun,Fintype.card_fun,a,show 16^16=2^64 by decide,←pow_mul]
  have h := table_union good p
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at h
  obtain ⟨fund,big⟩ := funds f k t large
  have g := h.trans (cost fund)
  have v := InstalledDescriptions.common f k t large
  have z := InstalledZeroModes.installed layout large
  have s := union _ ev cover
  rw [Fin.sum_univ_three] at s
  change _≤chance (fun w => ∃ F,good F w)+chance zero+chance high at s
  have tail := s.trans (add_le_add (add_le_add g z) v)
  push_cast [m] at tail
  simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using tail.trans (by
    simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using join big)

end ElevenTwenty.InstalledLowError
#print axioms ElevenTwenty.InstalledLowError.installed
