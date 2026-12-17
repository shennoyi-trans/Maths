import certificates.BalancedCycleTail
import certificates.PhysicalModeMap
import certificates.BalancedTransfer

namespace ElevenTwenty.UniformPlaneTail
open OuterDeviation TorusRoleFibers RoleRestriction PhysicalModeMap PhysicalCutWitness
open RolePackets InstalledSlope BalancedCycleTail
open scoped Classical

abbrev Plane (V : Type) [AddCommGroup V] [Module (ZMod 2) V] :=
  {S : Submodule (ZMod 2) V // Module.finrank (ZMod 2) S = 4}
abbrev Frame (V : Type) [AddCommGroup V] [Module (ZMod 2) V] :=
  {w : Fin 4 → V // LinearIndependent (ZMod 2) w}

section Sampling
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

def planeOf (v : Frame V) : Plane V :=
  ⟨Submodule.span (ZMod 2) (Set.range v.val), by rw [finrank_span_eq_card v.property, Fintype.card_fin]⟩

private noncomputable def bases (S : Plane V) : Fin 20160 ≃ {v : Frame V // planeOf v=S} := by
  classical
  let e : {v : Frame V // planeOf v=S} ≃
      {w : Fin 4 → V // LinearIndependent (ZMod 2) w ∧ Submodule.span (ZMod 2) (Set.range w)=S.val} :=
    { toFun := fun v => ⟨v.val.val,v.val.property,congrArg Subtype.val v.property⟩
      invFun := fun w => ⟨⟨w.val,w.property.1⟩,Subtype.ext w.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count := (Nat.card_congr e).trans (card_span_frame S.val 4 S.property)
  rw [ZMod.card] at count
  let _ : Fintype {v : Frame V // planeOf v=S} := Fintype.ofFinite _
  apply (Fintype.equivFinOfCardEq ?_).symm
  rw [←Nat.card_eq_fintype_card,count]
  decide

private noncomputable def enumerate : Plane V × Fin 20160 ≃ Frame V :=
  (Equiv.sigmaEquivProd (Plane V) (Fin 20160)).symm.trans
    ((Equiv.sigmaCongrRight bases).trans (Equiv.sigmaFiberEquiv planeOf))

private theorem span_enumerate (S : Plane V) (i : Fin 20160) :
    planeOf (enumerate (S,i))=S := (bases S i).property

/-- Uniform four-planes are sampled through their 20,160 ordered bases.
    The property can couple the entire plane with the layout. -/
theorem compare {L : Type} [Finite L] [Nonempty L]
    (room : 4 ≤ Module.finrank (ZMod 2) V)
    (p : Plane V × L → Prop) (q : (Fin 4 → V) × L → Prop)
    (transfer : ∀ (w : Frame V) l, p (planeOf w,l) → q (w.val,l)) :
    chance p ≤ (1024 / 315 : ℝ) * chance q := by
  classical
  let inject : ({x // p x} × Fin 20160) ↪ {x // q x} :=
    { toFun := fun ⟨x,i⟩ => ⟨((enumerate (x.val.1,i)).val,x.val.2),
        transfer _ _ (by simpa only [span_enumerate] using x.property)⟩
      inj' := by
        rintro ⟨⟨⟨S,l⟩,h⟩,i⟩ ⟨⟨⟨T,j⟩,h'⟩,n⟩ eq
        have e := congrArg (fun a : {x // q x} => a.val) eq
        have pair := enumerate.injective (Subtype.ext (congrArg Prod.fst e))
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
        cases (congrArg Prod.snd e : l=j)
        rfl }
  have hit := Nat.card_le_card_of_injective inject inject.injective
  rw [Nat.card_prod,Nat.card_fin] at hit
  have all := Nat.card_congr (enumerate (V:=V))
  rw [Nat.card_prod,Nat.card_fin] at all
  have framecount := card_linearIndependent (K:=ZMod 2) room
  change Nat.card (Frame V)=_ at framecount
  rw [ZMod.card] at framecount
  have den := BalancedTransfer.four_product_lower _ room
  rw [←framecount,←all] at den
  have pos : 0<Nat.card (Plane V) := by
    by_contra! h
    have zero : Nat.card (Plane V)=0 := by omega
    rw [zero] at den
    simp at den
  have layoutPos := Nat.card_pos (α:=L)
  unfold chance
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V),Nat.card_zmod]
  push_cast
  have hit' : (Nat.card {x // p x}:ℝ)*20160 ≤ Nat.card {x // q x} := by exact_mod_cast hit
  have den' : (315:ℝ)*((2:ℝ)^Module.finrank (ZMod 2) V)^4 ≤
      1024*((Nat.card (Plane V):ℝ)*20160) := by exact_mod_cast den
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have bound := (mul_le_mul_of_nonneg_left den' (Nat.cast_nonneg (Nat.card {x // p x}))).trans
    (show _ ≤ 1024*(Nat.card (Plane V):ℝ)*Nat.card {x // q x} by
      nlinarith only [mul_le_mul_of_nonneg_left hit' (show 0≤1024*(Nat.card (Plane V):ℝ) by positivity)])
  nlinarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (Nat.card L))]
end Sampling

attribute [local irreducible] Nat.pow ZMod
attribute [local instance] PhysicalHighError.layoutEnumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {f k t : ℕ}
local notation "X" => Cycle (TorusWindow.shifts (6*(k+(t+8))) (f+13*(k+(t+8))))
local notation "Layouts" => InstalledRoot.Shuffle RepairedForms.codec f k t
local notation "N" => Fintype.card (Vertex f k t)
local notation "m" => InventoryRootBudget.m f k t
local notation "pkts" => Packets (RepairedRank.groups f k t)

/-- A uniformly sampled physical four-space is compatible if a single
balanced mask annihilates the syndrome of every element of that space. -/
def compatible (z : Plane X × Layouts) : Prop :=
  ∃ cut : ∀ r,pkts r × Fin (2^k) → Bool,
    2*(∑ r,picked false (cut r))=3*N ∧ z.1.val ≤ (syndrome z.2 cut).ker

theorem bound (hk : 16≤k) :
    chance (compatible (f:=f) (k:=k) (t:=t)) ≤
      (1024 / 315 : ℝ)*Real.exp (-(Real.log 2*(m:ℝ)/2^36)) := by
  classical
  let _ : Nonempty Layouts := ⟨fun _ => Equiv.refl _⟩
  let x := 6*(k+(t+8))
  let y := f+13*(k+(t+8))
  have count := RoleLaw.cycle_count x y 1
  rw [TorusRoleFibers.Cycles,Nat.card_fun,Nat.card_fin,pow_one,
    Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod] at count
  have dim : Module.finrank (ZMod 2) X=2^x*2^y+1 := by
    apply Nat.pow_right_injective (by decide : 2≤2)
    simpa only [Nat.one_mul] using count
  have room : 4≤Module.finrank (ZMod 2) X := by
    rw [dim]
    have xx : 2^2≤2^x := Nat.pow_le_pow_right (by decide) (by dsimp [x]; omega)
    have yy : 1≤2^y := Nat.one_le_pow _ _ (by decide)
    exact (show 4≤2^x*2^y from (by simpa using Nat.mul_le_mul xx yy)).trans (Nat.le_succ _)
  apply (compare (V:=X) (L:=Layouts) room compatible (fun z => feasible z.2 z.1) ?_).trans
    (mul_le_mul_of_nonneg_left (BalancedCycleTail.bound (f:=f) (t:=t) hk) (by norm_num))
  rintro w s ⟨cut,bal,inKer⟩
  have zero (i : Fin 4) : syndrome s cut (w.val i)=0 :=
    inKer (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨u,ok⟩ := (partial_iff s cut w.val).mpr zero
  exact ⟨u,cut,bal,ok⟩

/-- The same tail covers every subevent, including the rank-eight
active-far event, without charging for its number of mask witnesses. -/
theorem subevent (hk : 16≤k) (event : Plane X × Layouts → Prop)
    (includes : ∀ z,event z → compatible z) :
    chance event ≤ Real.exp (-(Real.log 2*(m:ℝ)/2^37)) := by
  have costs := InventoryRootBudget.costs f k t (by unfold InventoryRootBudget.digits; omega)
  have positive : 1≤600*InventoryRootBudget.cells k t*InventoryRootBudget.widthBits f k t+
      InventoryRootBudget.densityBits f k t+10*InventoryRootBudget.widthBits f k t := by
    unfold InventoryRootBudget.widthBits; omega
  have mass : (2:ℝ)^38≤(m:ℝ) := by
    exact_mod_cast (show 2^38≤m from (by decide : 2^38≤1*2^45).trans
      ((Nat.mul_le_mul_right _ positive).trans costs))
  have lg := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have pay : (1024/315:ℝ)≤Real.exp (Real.log 2*(m:ℝ)/2^37) := by
    calc
      _ ≤ Real.exp (2*Real.log 2) := by
        rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left mass lg])
  apply ((DescriptionTail.chance_mono _ _ includes).trans (bound hk)).trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right pay (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

local notation "Slot" => Fin 3 × Vertex f k t
abbrev PacketMask (f k t : ℕ) := ∀ r,Packets (RepairedRank.groups f k t) r × Fin (2^k) → Bool
local notation "Mask" => PacketMask f k t

/-- Coordinates are indexed by physical edges after transforming the
whole packet. Both restrictions separate the four-space exactly when both
sides have rank four. Distances count each active coordinate once. -/
def activeFarEight (z : Plane X × Layouts) : Prop :=
  let symbol := fun (v : z.1.val) (j : Slot) => transform (repaired z.2) v.val.val j
  let active := fun j : Slot => ∃ v,symbol v j≠0
  let side := fun (cut : Mask) (j : Slot) => cut j.1 (repaired z.2 j.1 j.2)
  let balanced := fun cut : Mask => 2*(∑ r,picked false (cut r))=3*N
  4*Nat.card {j : Slot // ¬active j}<m ∧ ∃ cut : Mask,
    balanced cut ∧ z.1.val ≤ (syndrome z.2 cut).ker ∧
    (∀ b : Bool, Function.Injective (fun v : z.1.val =>
      fun j : {j : Slot // side cut j=b} => symbol v j.val)) ∧
    ∀ whole : ∀ r,pkts r → Bool, balanced (fun r p => whole r p.1) →
      m<340*Nat.card {j : Slot // active j ∧ side cut j ≠ whole j.1 (repaired z.2 j.1 j.2).1}

theorem active_far_eight (hk : 16≤k) :
    chance (activeFarEight (f:=f) (k:=k) (t:=t)) ≤
      Real.exp (-(Real.log 2*(m:ℝ)/2^37)) := by
  apply subevent hk
  rintro z ⟨_,cut,balanced,ker,_,_⟩
  exact ⟨cut,balanced,ker⟩

end ElevenTwenty.UniformPlaneTail
#print axioms ElevenTwenty.UniformPlaneTail.bound
#print axioms ElevenTwenty.UniformPlaneTail.subevent
#print axioms ElevenTwenty.UniformPlaneTail.active_far_eight
