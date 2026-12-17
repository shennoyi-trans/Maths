import certificates.PhysicalCorrectionProduct
import certificates.CorrectionThreshold

namespace ElevenTwenty.CorrectionBranch
open PhysicalCutWitness PhysicalCorrectionProduct CorrectedPacket InstalledSlope InstalledDescriptions
open SlopeWalsh PoolVariance CoreStockLabels TorusRoleFibers PacketSliceWords RolePackets Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

noncomputable def test : Option Bool → Symbol → Symbol → ℕ
  | none => ordinary
  | some b => marked b
noncomputable def factor : Option Bool → ℝ → ℝ
  | none => fun z => 9/16+z
  | some _ => fun z => 1+22/7*z
def accepts (A : Symbol →+ Symbol) : Option Bool → Prop
  | none => A≠0 ∧ A≠AddMonoidHom.id _
  | some b => A=if b then AddMonoidHom.id _ else 0
theorem exists_test (A : Symbol →+ Symbol) : ∃ h,accepts A h := by
  by_cases z : A=0
  · exact ⟨some false,z⟩
  by_cases i : A=AddMonoidHom.id _
  · exact ⟨some true,i⟩
  exact ⟨none,z,i⟩

variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "W" => Cycles xexp yexp 4
local notation "V" => Vertex f k t
local notation "N" => Fintype.card V
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
  (F : Key k (t+8) → Symbol → Symbol) (A : Symbol →+ Symbol) (c : Key k (t+8) → Symbol)

noncomputable def placedError (r : Fin 3) (p : Packets (RepairedRank.groups f k t) r) (j : Fin (2^k)) : ℝ :=
  let key := keys (f:=f) (k:=k) (t:=t) r ((repaired layout r).symm (p,j))
  ((mistakes (F key) A (c key)).card:ℝ)/16
noncomputable def budget (h : Option Bool) (r : Fin 3) : ℝ :=
  (1039:ℝ)^N*(2^(4*(orbitCount xexp yexp r-1))*∏ p,∏ j,factor h (placedError layout F A c r p j))

theorem positive (h : Option Bool) (r : Fin 3) : 0<budget layout F A c h r := by
  have p (a : ℝ) (ha : 0≤a) : 0<factor h a := by cases h <;> dsimp [factor] <;> positivity
  unfold budget
  apply mul_pos (by positivity)
  apply mul_pos (by positivity)
  exact prod_pos (fun _ _ => prod_pos (fun _ _ => p _ (by unfold placedError; positivity)))

theorem marginal (h : Option Bool) (ok : accepts A h) (r : Fin 3) :
    mean (fun w => score layout F w (test h) r)≤budget layout F A c h r := by
  let e := repaired layout r
  let offset := fun p j => c (keys (f:=f) (k:=k) (t:=t) r (e.symm (p,j)))
  have sz := (Fintype.card_congr e).symm
  cases h with
  | none =>
    obtain ⟨nz,ni⟩ := ok
    have v := NormalizedMixture.ordinary_role e r (placedTable layout F r) offset A nz ni
    rw [sz] at v; exact v
  | some b =>
    change A=(if b then AddMonoidHom.id _ else 0) at ok
    subst A
    have v := NormalizedMixture.marked_role e r (placedTable layout F r) offset b
    dsimp only at v
    rw [sz] at v; exact v

theorem combined (h : Option Bool)
    (err : roleMean (fun i (x : V) => mean (fun s : G =>
      if F (keys i x) s=A s+c (keys i x) then (0:ℝ) else 1))≤389/2560) :
    let m := 3*N
    let d := ∑ i,4*(orbitCount xexp yexp i-1)
    let a : ℝ := if h.isSome then 13239/8960 else 1829/2560
    (∏ r,budget layout F A c h r)≤1039^m*((2:ℝ)^d*a^m) := by
  intro m d a
  have count : Fintype.card (Fin 3 × V)=m := by simp [m]
  obtain ⟨o,b⟩ := CorrectionLinks.product_budget layout F A c err
  rw [count] at o b
  have slots : (∏ r,∏ p,∏ j,factor h (placedError layout F A c r p j))≤a^m := by
    cases h <;> first | exact o | exact b
  unfold budget
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,prod_pow_eq_pow_sum]
  rw [Nat.mul_comm N 3]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left slots (by positivity)) (by positivity)

end ElevenTwenty.CorrectionBranch
#print axioms ElevenTwenty.CorrectionBranch.exists_test
#print axioms ElevenTwenty.CorrectionBranch.positive
#print axioms ElevenTwenty.CorrectionBranch.marginal
#print axioms ElevenTwenty.CorrectionBranch.combined
