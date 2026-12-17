import certificates.HighErrorFiber
import certificates.ProfileUnion

namespace ElevenTwenty.PhysicalHighError
open HighErrorFiber InstalledSlope CoreStockLabels RepairedMatching ModalInventory PhysicalCapacity
open TorusRoleFibers PacketSliceWords MatchedAssignments InventoryTransport PlacedMatching
open WeightedPascal OuterDeviation DescriptionTail Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "Layouts" => InstalledRoot.Shuffle RepairedForms.codec f k t
local notation "V" => Vertex f k t
local notation "sk" => sourceKey (f:=f) (k:=k) (t:=t)
local notation "phys" => sourceWord (f:=f) (k:=k) (t:=t)
local notation "seat" => RepairedRank.placed (f:=f) (k:=k) (t:=t)
local notation "M" => (InventoryRootBudget.m f k t:ℝ)
local notation "L" => (InventoryRootBudget.profileBits f k t:ℝ)

@[instance_reducible] noncomputable def layoutEnumeration (f k t : ℕ) : Fintype (InstalledRoot.Shuffle RepairedForms.codec f k t) := by
  classical
  unfold InstalledRoot.Shuffle
  let slots := Q (f:=f) (k:=k) (t:=t) RepairedForms.codec × Fin (PacketColumns.K k)
  let dst : slots → Key k (t+8) := RepairedMatching.targetKey (f:=f) (k:=k) (t:=t)
  let _ : Fintype slots := inferInstanceAs (Fintype (Q (f:=f) (k:=k) (t:=t) RepairedForms.codec × Fin (PacketColumns.K k)))
  change Fintype (∀ c,Equiv.Perm {s : slots // dst s=c})
  let enum (c : Key k (t+8)) : Fintype (Equiv.Perm {s : slots // dst s=c}) := fintypePerm
  exact @Pi.instFintype _ _ (Classical.decEq _) inferInstance enum

attribute [local instance] layoutEnumeration

def hit (v : W) (s : Layouts) := ∃ u : W,M/80≤offmass v u ∧
  PascalInventory.good (actualMode (observed s v)) (phys u ∘ (seat s).symm)

private theorem placed_iff (s : Layouts) (v : W) (b) :
    observed s v=b ↔ ∀ z,b (seat s z)=phys v z := by
  constructor
  · rintro rfl z; exact congrArg (phys v) ((seat s).symm_apply_apply z)
  · intro h; funext z
    change phys v ((seat s).symm z)=b z
    simpa only [Equiv.apply_symm_apply] using (h ((seat s).symm z)).symm

private theorem one_fiber (large : 14≤k+(t+8)) (v : W) (s₀ : Layouts) (outer : typical s₀ v) :
    let b := observed s₀ v
    (Nat.card {s : Layouts // observed s v=b ∧ hit v s}:ℝ)≤
      exp (-(M/16384)*log 2)*Nat.card {s : Layouts // observed s v=b} := by
  classical
  intro b
  let pr (u : W) : ProfileUnion.Code f k t := MatchingOverhead.profile (joint sk (phys v)) (phys u)
  let eligible (i : ProfileUnion.Code f k t) (u : W) := pr u=i ∧ M/80≤offmass v u
  let group (i : ProfileUnion.Code f k t) (s : Layouts) := observed s v=b ∧ ∃ u,eligible i u ∧
    PascalInventory.good (actualMode b) (phys u ∘ (seat s).symm)
  have cover (s : Layouts) (h : observed s v=b ∧ hit v s) : ∃ i,group i s := by
    obtain ⟨eq,u,high,h⟩ := h
    exact ⟨pr u,eq,u,⟨rfl,high⟩,eq ▸ h⟩
  have denEq : Nat.card {s : Layouts // observed s v=b}=outerCount (phys v) b seat := by
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun s => placed_iff s v b))
  apply ProfileUnion.fixed_fiber (r:=exp (-(M/16384+L)*log 2)) (Nat.cast_nonneg _) _ group cover _ (ProfileUnion.payment f k t)
  intro i
  by_cases occupied : ∃ u,eligible i u
  · obtain ⟨u,iu,hu⟩ := occupied
    let A := univ.filter (eligible i)
    have inv (j : A) : Same (joint (joint sk (phys v)) (phys j.val)) (joint (joint sk (phys v)) (phys u)) :=
      (MatchingOverhead.same_profile _ _ _).mp ((mem_filter.mp j.property).2.1.trans iu.symm)
    have h := HighErrorFiber.conditional s₀ large v u outer hu A inv
    rw [denEq]
    let P := successful (phys v) b (fun u : A => phys u.val) seat
    have includeHit (s : Layouts) (h : group i s) : P s := by
      obtain ⟨eq,a,ia,valid⟩ := h
      exact ⟨(placed_iff s v b).mp eq,⟨a,mem_filter.mpr ⟨mem_univ _,ia⟩⟩,valid⟩
    have cnt := Nat.card_le_card_of_injective (fun z : {s // group i s} =>
      (⟨z.val,includeHit z.val z.property⟩ : {s // P s})) (fun _ _ eq => Subtype.ext (congrArg (fun a : {s // P s} => a.val) eq))
    exact (show (Nat.card {s // group i s}:ℝ)≤Nat.card {s // P s} by exact_mod_cast cnt).trans h
  · have empty : IsEmpty {s // group i s} := ⟨fun z => (z.property.2.elim (fun u h => occupied ⟨u,h.1⟩))⟩
    simp; positivity

/-- The representative layout used for the empirical estimate is allowed to depend
    on the observed word. The bound averages every word with its true shuffle multiplicity. -/
theorem typical_hit (large : 14≤k+(t+8)) :
    chance (fun a : W × Layouts => typical a.2 a.1 ∧ hit a.1 a.2)≤exp (-(M/16384)*log 2) := by
  classical
  let obs := fun (v : W) (s : Layouts) => observed s v
  let accept := fun (v : W) b => ∃ s : Layouts,obs v s=b ∧ typical s v
  have h := ShuffleAveraging.fiber_law (S:=Layouts) obs accept hit _ (exp_pos (-(M/16384)*log 2)).le (by
    intro v b yes
    obtain ⟨s,rfl,h⟩ := yes
    exact one_fiber large v s h)
  apply (chance_mono _ (fun z : W × Layouts => accept z.1 (obs z.1 z.2) ∧ hit z.1 z.2) ?_).trans h
  intro z p; exact ⟨⟨z.2,rfl,p.1⟩,p.2⟩

end ElevenTwenty.PhysicalHighError
#print axioms ElevenTwenty.PhysicalHighError.typical_hit
