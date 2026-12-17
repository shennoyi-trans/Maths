import certificates.SquareRootWidth
import certificates.NewtonWordBound

namespace ElevenTwenty.CountingThetaWidth
open RootSizes RootBudget SourceCoefficientRing CompleteNewtonModes Finset Real
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] exponent repeatExponent mass precision ZMod Nat.pow

/-- At counting precision the product of the working precision and the taper
is at most a constant times the root edge count times the packet length. -/
private theorem precision_bound {u M p : ℕ} (hu : 0<u) (hm : u≤M) (hp : p≤M+1) :
    precision p M u (2^(2*u)) (2*u)*u ≤ 64*M*2^(2*u) := by
  let L := 2^(2*u)
  have sq : u*u≤L := by
    dsimp [L]
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have ul : u≤L := (Nat.le_mul_of_pos_right _ hu).trans sq
  have w : (2*u+1)*u≤3*L := by nlinarith only [sq,ul]
  have quot : ((3*M+u-1)/u)*u≤4*M :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have term₁ : p*u≤2*M*L := by
    have h := Nat.mul_le_mul (show p≤2*M by omega) ul
    exact h
  have term₂ := Nat.mul_le_mul_right L quot
  have term₃ := Nat.mul_le_mul_left M w
  unfold precision
  change (p+8*((3*M+u-1)/u)*L+8*M*(2*u+1))*u≤64*M*L
  nlinarith only [term₁,term₂,term₃]

private theorem upper {u a f k t M p n : ℕ}
    (hu : 0<u) (ha : a=2*u) (len : k+(t+8)+1+1=a) (hm : u≤M) (hp : p≤M+1)
    (packed : CountingSATWidth.Packed (a:=k+(t+8)+1) (b:=RootPairing.laneSize f k (t+8)) M)
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
    {R : Type} [CommRing R] (φ : StrongRows.localRat →+* R) (o : Fin n ≃ Mode f k t) :
    (CountingSATWidth.minimum s φ a 1 (precision p M u (2^a) a) o : ℝ) ≤
      (2:ℝ)^(136*(M:ℝ)/sqrt (u:ℝ)) := by
  classical
  let L := 2^a
  let P := precision p M u L a
  let T := CrossingPacket f k t × Bool
  let ord : Fin n ≃ T × Fin (256*PacketColumns.R k t) := o.trans (Equiv.prodAssoc _ _ _).symm
  let θ := sqrt (u:ℝ)/(L:ℝ)
  have hL : 0<L := Nat.two_pow_pos _
  have hs : 0<sqrt (u:ℝ) := sqrt_pos.2 (by exact_mod_cast hu)
  have hθ : 0<θ := div_pos hs (by exact_mod_cast hL)
  have bp : P*u≤64*M*L := by
    simpa only [P,L,ha] using precision_bound hu hm hp
  have bt : Fintype.card T*L≤2*M := by
    have cap := Fintype.card_subtype_le (fun q : OccupiedPacketNames.Name (f:=f) (k:=k) (t:=t) =>
      (q.1 0).val.1.1 < (q.1 0).val.1.2)
    have stock : M=Fintype.card (OccupiedPacketNames.Name (f:=f) (k:=k) (t:=t))*L :=
      packed.packets.trans (congrArg (fun e : ℕ => Fintype.card
        (OccupiedPacketNames.Name (f:=f) (k:=k) (t:=t))*2^e) len)
    change Fintype.card (CrossingPacket f k t) ≤ _ at cap
    change Fintype.card (CrossingPacket f k t × Bool)*L≤2*M
    rw [Fintype.card_prod,Fintype.card_bool]
    nlinarith only [Nat.mul_le_mul_right L cap,stock]
  unfold CountingSATWidth.minimum
  apply (NewtonWordBound.upper ord _ _ ?_ θ hθ).trans
  · rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply exp_le_exp.mpr
    have pre : (P:ℝ)*u≤64*M*(L:ℝ) := by exact_mod_cast bp
    have tiles : (Fintype.card T:ℝ)*(L:ℝ)≤2*(M:ℝ) := by exact_mod_cast bt
    have posL : (0:ℝ)<L := by exact_mod_cast hL
    have sq := Real.sq_sqrt (show 0≤(u:ℝ) by positivity)
    have first : θ*P≤64*(M:ℝ)/sqrt (u:ℝ) := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ posL hs]
      nlinarith only [pre,congrArg (fun z : ℝ => (P:ℝ)*z) sq]
    have second : (Fintype.card T:ℝ)*(2/θ)≤4*(M:ℝ)/sqrt (u:ℝ) := by
      dsimp only [θ]
      rw [div_div_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right hs]
      linarith
    have logBound : (1/2:ℝ)≤log 2 := by linarith [Real.log_two_gt_d9]
    change θ*(P:ℝ)+_≤_
    calc
      _ ≤ 64*(M:ℝ)/sqrt (u:ℝ)+4*M/sqrt (u:ℝ) := add_le_add first second
      _ = (1/2)*(136*M/sqrt (u:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right logBound (by positivity)
  · intro v hv
    apply le_trans _ (Nat.le_of_lt hv)
    unfold PhysicalArrayWidth.budget
    rw [← o.sum_comp (fun z => AmbientSquarefree.wgt a z*(LeastRecurrence.digits v ∘ o.symm) z)]
    apply sum_le_sum
    intro i _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,LeastRecurrence.digits]
    apply Nat.mul_le_mul_right
    change 1+(o i).2.2.val≤a+1+(o i).2.2.val+_
    omega

/-- Explicit uniform constants for Corollary 2. The same legal layout and
the same order-specific minimum occur on both sides at counting precision. -/
theorem counting {u : ℕ} (hu : 2^72≤u) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    RootCallRegime.Bounds u a (logBudget a) M ∧
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=4*logBudget a ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧
    Irreducible (binary g) ∧ ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t,
      LegalFamily.Inventory s M ∧
      (Fintype.card (CNFSize.Declared s)+Fintype.card (RootCNF.Clause s)=M) ∧
      CountingSATWidth.Packed (a:=k+(t+8)+1) (b:=RootPairing.laneSize f k (t+8)) M ∧
      ∀ {n : ℕ} (o : Fin n ≃ Mode f k t),
      let d : ℝ := CountingSATWidth.minimum s (AdjoinRoot.of (integral g)) a 1
          (precision (Fintype.card (CNFSize.Declared s)+1) M u (2^a) a) o
      (2:ℝ)^(3*(M:ℝ)/(35*2^85*sqrt (u:ℝ)))≤d ∧ d≤(2:ℝ)^(136*(M:ℝ)/sqrt (u:ℝ)) := by
  intro a k t f M
  obtain ⟨bounds,g,mon,degree,coeff,irr,s,stock,num,packed,lower⟩ := SquareRoot.counting hu
  refine ⟨bounds,g,mon,degree,coeff,irr,s,stock,num,packed,?_⟩
  intro n o
  have hu' : 0<u := by omega
  have hk := (window_length (a:=a) (u:=u) (by dsimp [a]; omega) hu' (by dsimp [a]; omega)).1
  change k+10≤a at hk
  have large : u≤M := by
    have b := bounds.sizeBand.1
    have step : u≤logBudget a-1 := by unfold logBudget; dsimp [a]; omega
    exact step.trans (Nat.lt_two_pow_self.le.trans b.le)
  change Fintype.card (CNFSize.Declared s)+Fintype.card (RootCNF.Clause s)=M at num
  have len : k+(t+8)+1+1=a := by dsimp only [t]; omega
  exact ⟨lower o,upper (a:=a) (k:=k) (f:=f) (t:=t) (M:=M) hu' rfl len large (by omega) packed s _ o⟩

#print axioms counting
end ElevenTwenty.CountingThetaWidth
