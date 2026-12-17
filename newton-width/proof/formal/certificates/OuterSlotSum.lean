import certificates.RepairedOuterTail
import certificates.SlicePartition
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ElevenTwenty.OuterSlotSum
open TorusAdjacency TorusRoleFibers PacketSliceWords RepairedOuterTail OuterDeviation
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def pairAt {V P : Type} {N : ℕ} (e : V ≃ P × Fin N) (w : Fin 4 → V → Bit) (p : P) (s : Fin N) : Pair :=
  (fun j => w j (e.symm (p,s)),fun j => (NewtonIncidenceRank.pascal N).mulVec (fun b => w j (e.symm (p,b))) s)

noncomputable def mean (b : Pair → ℝ) (x : Symbol) := (∑ q, b (x,q))/Fintype.card Symbol
noncomputable def value (b : Pair → ℝ) (a : Pair) := b a - mean b a.1

theorem conditions (b : Pair → ℝ) (range : ∀ a,0≤b a ∧ b a≤1) :
    (∀ a, |value b a|≤1) ∧ ∑ a, value b a=0 := by
  have pos : 0<(Fintype.card Symbol:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=Symbol))
  constructor
  · intro a
    have lo : 0≤mean b a.1 := div_nonneg (Finset.sum_nonneg (fun q _ => (range _).1)) pos.le
    have hi : mean b a.1≤1 := by
      apply (div_le_iff₀ pos).mpr
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun q _ => (range (a.1,q)).2)
    unfold value
    rw [abs_le]
    constructor <;> linarith [(range a).1,(range a).2]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro x _
    simp [value,mean,Finset.sum_sub_distrib]
    ring

private theorem castPair {V P : Type} {r h N : ℕ} (d : 2^r*(2*h)=N) (e : V ≃ P × Fin N)
    (w : Fin 4 → V → Bit) (p : P) (j : Fin h) :
    PacketConcentration.paired r h (e.trans (Equiv.prodCongr (Equiv.refl _) (finCongr d.symm))) w (p,j) =
      pairAt e w p (Fin.cast d (PascalSliceLaw.selected r h j)) := by subst N; rfl

variable {V : Type} {P : Fin 3 → Type} [∀ i,Fintype (P i)] {k : ℕ}
  (blk : (i : Fin 3) → V ≃ P i × Fin (2^k))
  (table : ∀ i, P i × Fin (2^k) → Pair → ℝ)

noncomputable def positive (i : Fin 3) (w : Fin 4 → V → Bit) :=
  ∑ p : P i, ∑ s : SlicePartition.Positive k, table i (p,s.val) (pairAt (blk i) w p s.val)

noncomputable def allSlots (i : Fin 3) (w : Fin 4 → V → Bit) :=
  ∑ p : P i, ∑ s : Fin (2^k), table i (p,s) (pairAt (blk i) w p s)

private def addZero (k : ℕ) : Unit ⊕ SlicePartition.Positive k ≃ Fin (2^k) where
  toFun := Sum.elim (fun _ => 0) Subtype.val
  invFun s := if h : 0 < s.val then .inr ⟨s,h⟩ else .inl ()
  left_inv := by
    rintro (_|s)
    · simp
    · simp [s.property]
  right_inv s := by
    by_cases h : 0 < s.val
    · simp [h]
    · simp only [h,↓reduceDIte,Sum.elim_inl]
      apply Fin.ext; change 0=s.val; omega

theorem with_zero (bound : ∀ i j a, |table i j a|≤1) (i : Fin 3) (w : Fin 4 → V → Bit) :
    allSlots blk table i w ≤ Fintype.card (P i)+positive blk table i w := by
  have mass (p : P i) : (∑ s : Fin (2^k), table i (p,s) (pairAt (blk i) w p s)) ≤
      1 + ∑ s : SlicePartition.Positive k, table i (p,s.val) (pairAt (blk i) w p s.val) := by
    let g := fun s => table i (p,s) (pairAt (blk i) w p s)
    have eq := Equiv.sum_comp (addZero k) g
    rw [Fintype.sum_sum_type] at eq
    change (∑ _ : Unit, g 0) + (∑ s : SlicePartition.Positive k, g s.val) = ∑ s,g s at eq
    simp only [Fintype.sum_unique] at eq
    change (∑ s, g s) ≤ 1+_
    rw [← eq]
    exact add_le_add ((abs_le.mp (bound i (p,0) (pairAt (blk i) w p 0))).2) (le_refl _)
  simpa [allSlots,positive,Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun p _ => mass p)

include blk in
theorem zero_count [Fintype V] :
    (∑ i,Fintype.card (P i))*2^k=3*Fintype.card V := by
  have each (i : Fin 3) : Fintype.card (P i)*2^k=Fintype.card V := by
    simpa [Fintype.card_prod] using (Fintype.card_congr (blk i)).symm
  simp [Finset.sum_mul,each]

private theorem chance_mono {A : Type} [Finite A] (p q : A → Prop) (sub : ∀ a, p a → q a) :
    chance p ≤ chance q := by
  let f : {a // p a} → {a // q a} := fun a => ⟨a.val,sub a.val a.property⟩
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (congrArg (fun z : {a // q a} => z.val) eq)
  have bound := Nat.card_le_card_of_injective f inj
  unfold chance
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

theorem regroup (i : Fin 3) (w : Fin 4 → V → Bit) :
    (∑ r ∈ Finset.range k, score blk table i r w)=positive blk table i w := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => score blk table i r w)]
  simp only [score,Fin.is_lt,dite_true,Fintype.sum_prod_type,shifted,entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let v := fun s : SlicePartition.Positive k => table i (p,s.val) (pairAt (blk i) w p s.val)
  have eq := Equiv.sum_comp (SlicePartition.order k) v
  rw [Fintype.sum_sigma] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (table i (p,_)) (castPair (PascalSliceLaw.dyadic_length r.isLt) (blk i) w p j)

/-- The overhead includes the entire table family, the number of slices and
    the three physical role density factors. Exponentials use natural logs. -/
theorem binary_margin {m H : ℝ} (hm : 0<m) (overhead : H≤Real.exp (Real.log 2*m/2^45)) :
    H*Real.exp (-(49*(m/32768)^2/(1728*m))) ≤ Real.exp (-(Real.log 2*m/2^35)) := by
  apply (mul_le_mul_of_nonneg_right overhead (Real.exp_nonneg _)).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have log_bound : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have g : (Real.log 2/2^45 + Real.log 2/2^35) ≤ 49/(1728*32768^2) := by
    linarith
  have eq : 49*(m/32768)^2/(1728*m) = (49/(1728*32768^2))*m := by field_simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right g hm.le]

theorem simultaneous {A J : Type} [Fintype A] [Fintype J] {m : ℝ} (hm : 0<m) (layers : ℕ)
    (density : Fin 3 → ℝ) (events : J → A → Prop)
    (fixed : ∀ j, chance (events j) ≤ ∑ i, ∑ _ : Fin layers,
      density i * Real.exp (-(49*(m/32768)^2/(1728*m))))
    (cost : (Fintype.card J:ℝ)*((layers:ℝ)*∑ i,density i) ≤ Real.exp (Real.log 2*m/2^45)) :
    chance (fun a => ∃ j, events j a) ≤ Real.exp (-(Real.log 2*m/2^35)) := by
  have h := table_union events fixed
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul] at h
  apply h.trans
  simpa only [mul_assoc] using binary_margin hm cost

open PacketColumns RepairedRoot RolePackets in
theorem installed {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (hk : 0<k)
    (table : ∀ i, Packets (RepairedRank.groups f k t) i × Fin (2^k) → Pair → ℝ)
    (bound : ∀ i j a, |table i j a|≤1) (center : ∀ i j, ∑ a, table i j a=0)
    {d : ℝ} (hd : 0≤d) :
    let x := 6*(k+(t+8))
    let y := f+13*(k+(t+8))
    chance (fun v : Cycles x y 4 => d ≤ ∑ i, positive (repaired s) table i (readRole x y 4 i v)) ≤
      ∑ i : Fin 3, ∑ _ : Fin k, (2:ℝ)^(4*(orbitCount x y i-1))*
        Real.exp (-(49*d^2/(1728*(3*Fintype.card (Location x y))))) := by
  simpa only [regroup] using RepairedOuterTail.installed s hk table bound center hd

/-- Include zero addresses in any model, using the same role readings on both sides. -/
theorem full_table {A : Type} [Finite A] (read : Fin 3 → A → Fin 4 → V → Bit)
    (b : ∀ i, P i × Fin (2^k) → Pair → ℝ) (range : ∀ i j a,0≤b i j a ∧ b i j a≤1) (d : ℝ) :
    let t := fun i j => value (b i j)
    chance (fun v => (∑ i : Fin 3, (Fintype.card (P i):ℝ))+d ≤ ∑ i, allSlots blk t i (read i v)) ≤
      chance (fun v => d ≤ ∑ i, positive blk t i (read i v)) := by
  intro t
  apply chance_mono
  intro v hv
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    with_zero blk t (fun i j => (conditions (b i j) (range i j)).1) i (read i v))
  rw [Finset.sum_add_distrib] at h
  exact le_of_add_le_add_left (hv.trans h)

end ElevenTwenty.OuterSlotSum
#print axioms ElevenTwenty.OuterSlotSum.with_zero
#print axioms ElevenTwenty.OuterSlotSum.zero_count
#print axioms ElevenTwenty.OuterSlotSum.full_table
#print axioms ElevenTwenty.OuterSlotSum.conditions
#print axioms ElevenTwenty.OuterSlotSum.regroup
#print axioms ElevenTwenty.OuterSlotSum.binary_margin
#print axioms ElevenTwenty.OuterSlotSum.simultaneous
#print axioms ElevenTwenty.OuterSlotSum.installed

namespace ElevenTwenty.PoolTable
open scoped Classical

/-- A fixed family of binary tables dominates even tables chosen after seeing the sample. -/
theorem extremal {J : Type} [Fintype J] (c b : J → ℝ) (range : ∀ j, 0≤b j ∧ b j≤1) :
    ∃ mask : J → Bool, (∑ j, c j * b j) ≤ ∑ j, c j * (if mask j then 1 else 0) := by
  classical
  refine ⟨fun j => decide (0<c j),Finset.sum_le_sum (fun j _ => ?_)⟩
  by_cases h : 0<c j
  · simpa [h] using mul_le_mul_of_nonneg_left (range j).2 h.le
  · simpa [h] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (range j).1

/-- Write the observed row-centered score as a linear function of the pool table. -/
theorem regroup {T C Q : Type} [Fintype T] [Fintype C] [Fintype Q] [Nonempty Q]
    [DecidableEq C] [DecidableEq Q] (cell : T → C) (out : T → Q) (b : C → Q → ℝ) :
    (∑ t, (b (cell t) (out t) - (∑ y, b (cell t) y)/(Fintype.card Q:ℝ))) =
    ∑ j : C × Q, (∑ t, if cell t=j.1 then
      ((if out t=j.2 then (1:ℝ) else 0) - 1/(Fintype.card Q:ℝ)) else 0) * b j.1 j.2 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,sub_mul,one_mul]
  simp_rw [← Finset.ite_sum_zero]
  simp [Finset.sum_sub_distrib,← Finset.mul_sum,div_eq_inv_mul]

theorem key_count (k h : ℕ) :
    Fintype.card (CoreStockLabels.Key k h)=280*2^(13*(k+h)) := by
  simp [CoreStockLabels.Key, LegalSeats.Key, LegalSeats.Tag, RootPlacement.UpperKey,
    RootDigits.Label,Fintype.card_prod]
  simp only [show (4096:ℕ)=2^12 by decide,← pow_mul,Nat.mul_add,pow_add]
  ring

theorem dominates {T C Q : Type} [Fintype T] [Fintype C] [Fintype Q] [Nonempty Q]
    [DecidableEq C] [DecidableEq Q] (cell : T → C) (out : T → Q) (b : C → Q → ℝ)
    (range : ∀ c q, 0≤b c q ∧ b c q≤1) :
    ∃ mask : C × Q → Bool,
      (∑ t, (b (cell t) (out t) - (∑ y, b (cell t) y)/(Fintype.card Q:ℝ))) ≤
        ∑ t, ((if mask (cell t,out t) then (1:ℝ) else 0) -
          (∑ y, if mask (cell t,y) then (1:ℝ) else 0)/(Fintype.card Q:ℝ)) := by
  let c := fun j : C × Q => ∑ t, if cell t=j.1 then
    ((if out t=j.2 then (1:ℝ) else 0) - 1/(Fintype.card Q:ℝ)) else 0
  obtain ⟨mask,le⟩ := extremal c (fun j => b j.1 j.2) (fun j => range j.1 j.2)
  refine ⟨mask,?_⟩
  rw [regroup cell out b,regroup cell out (fun x y => if mask (x,y) then (1:ℝ) else 0)]
  exact le

theorem overhead_bits (k h f : ℕ) (large : 10≤k+h) :
    (256*Fintype.card (CoreStockLabels.Key k h)+2*(k+h)+4*2^(f+13*(k+h)))*2^45
      ≤ 3*2^(6*(k+h))*2^(f+13*(k+h)) := by
  rw [key_count]
  let d := k+h
  let y := 2^(f+13*d)
  have key : 2^(13*d)≤y := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have dim : 2*d≤y := (Nat.le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have mass : 3*(2:ℕ)^60≤3*2^(6*d) :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  have spend : (71685:ℕ)*2^45≤3*2^(6*d) := (by decide : (71685:ℕ)*2^45≤3*2^60).trans mass
  change (256*(280*2^(13*d))+2*d+4*y)*2^45≤3*2^(6*d)*y
  calc
    _ ≤ (71685*y)*2^45 := Nat.mul_le_mul_right _ (by omega)
    _ = (71685*2^45)*y := by ring
    _ ≤ _ := Nat.mul_le_mul_right y spend

noncomputable def score {T C Q : Type} [Fintype T] [Fintype Q] (cell : T → C) (out : T → Q)
    (b : C → Q → ℝ) := ∑ t, (b (cell t) (out t) - (∑ y, b (cell t) y)/(Fintype.card Q:ℝ))

theorem adaptive_union {T C Q A : Type} [Fintype T] [Fintype C] [Fintype Q] [Fintype A]
    [Nonempty Q] [DecidableEq C] [DecidableEq Q] (cell : A → T → C) (out : A → T → Q)
    (threshold : ℝ) :
    OuterDeviation.chance (fun a => ∃ b : C → Q → ℝ, (∀ c q, 0≤b c q ∧ b c q≤1) ∧
        threshold≤score (cell a) (out a) b) ≤
      ∑ mask : C × Q → Bool, OuterDeviation.chance (fun a =>
        threshold≤score (cell a) (out a) (fun c q => if mask (c,q) then 1 else 0)) := by
  apply OuterDeviation.union
  rintro a ⟨b,range,reached⟩
  obtain ⟨mask,le⟩ := dominates (cell a) (out a) b range
  exact ⟨mask,reached.trans le⟩

end ElevenTwenty.PoolTable
#print axioms ElevenTwenty.PoolTable.extremal
#print axioms ElevenTwenty.PoolTable.regroup
#print axioms ElevenTwenty.PoolTable.key_count
#print axioms ElevenTwenty.PoolTable.dominates
#print axioms ElevenTwenty.PoolTable.overhead_bits
#print axioms ElevenTwenty.PoolTable.adaptive_union
