import certificates.EmpiricalCharge

namespace ElevenTwenty.ModalInventory
open InstalledSlope CoreStockLabels OrbitEntropy InventoryTransport InventoryTypes
open RepairedEntropy PacketSliceWords MatchingWeights MatchingMargins MatchingPlateaux
open PhysicalCapacity EmpiricalCharge AdaptiveOuter TorusRoleFibers Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "V" => Vertex f k t
local notation "N" => Fintype.card V
local notation "C" => Key k (t+8) × Symbol
local notation "sk" => RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t)
local notation "physical" => RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t)

private theorem peak (p : Symbol → ℝ) : ∃ o,∀ y,p y≤p o := by
  obtain ⟨o,_,h⟩ := univ.exists_max_image p univ_nonempty
  exact ⟨o, fun y => h y (mem_univ _)⟩

noncomputable def center (v u : W) (c : C) : Symbol :=
  if retained c then (peak (freq (hist v u c))).choose else 0
noncomputable def Gbits (v u : W) :=
  ∑ c : C,(count (hist v u c):ℝ)*cost (freq (hist v u c)) (center v u c)
noncomputable def Hbits (v u : W) := ∑ c : C,(count (hist v u c):ℝ)*bits (freq (hist v u c))
noncomputable def offmass (v u : W) :=
  ∑ c : C,(count (hist v u c):ℝ)*(1-freq (hist v u c) (center v u c))

private theorem restrict_sum (g : C → ℝ) (off : ∀ c,¬retained c → g c=0) :
    (∑ c : {c : C // retained c},g c.val)=∑ c,g c := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun c : C => retained c) g
  have z (c : {c : C // ¬retained c}) : g c.val=0 := off c.val c.property
  simpa only [z,sum_const_zero,add_zero] using h

theorem entropy_bound (v u : W) (err : Bool) :
    Gbits v u≤alpha err*Hbits v u-slope err*offmass v u+fee err*(3*N) := by
  let n := hist v u
  let o := center v u
  have h := MatchingMargins.aggregate err (fun c : {c : C // retained c} => (count (n c.val):ℝ))
    (fun c => freq (n c.val)) (fun c => o c.val) (fun _ => Nat.cast_nonneg _)
    (fun c => (law _).1) (fun c y => by
      change freq (n c.val) y≤freq (n c.val) (if retained c.val then _ else 0)
      rw [ite_eq_left c.property]; exact (peak _).choose_spec y) (fun _ => (law _).2)
  have pad (c : C) (hc : ¬retained c) : (count (n c):ℝ)*cost (freq (n c)) (o c)=0 ∧
      (count (n c):ℝ)*bits (freq (n c))=0 ∧ (count (n c):ℝ)*(1-freq (n c) (o c))=0 := by
    simpa only [o,center,ite_eq_right hc,n] using padding_cost v u c hc
  have one := restrict_sum (fun c => (count (n c):ℝ)*cost (freq (n c)) (o c)) (fun c hc => (pad c hc).1)
  have two := restrict_sum (fun c => (count (n c):ℝ)*bits (freq (n c))) (fun c hc => (pad c hc).2.1)
  have three := restrict_sum (fun c => (count (n c):ℝ)*(1-freq (n c) (o c))) (fun c hc => (pad c hc).2.2)
  have m : (∑ c : {c : C // retained c},(count (n c.val):ℝ))=3*N := by exact_mod_cast core_mass v u
  rw [one,two,three,m] at h
  exact h

theorem as_errors (v u : W) :
    offmass v u=ModalViolations.errors (keys (f:=f) (k:=k) (t:=t)) (fun p x => center v u (p,x)) v u := by
  classical
  let a := joint sk (physical v)
  let n := hist v u
  let o := center v u
  let costAt (p : _) (y : Symbol) : ℝ := if y=o p then 0 else 1
  have row (c : C) : (count (n c):ℝ)*(1-freq (n c) (o c))=∑ y,(n c y:ℝ)*costAt c y := by
    rw [mul_sub,mul_one,normalize]
    have point (y : Symbol) : (n c y:ℝ)*costAt c y=(n c y:ℝ)-(if y=o c then n c y else 0:ℝ) := by
      by_cases h : y=o c <;> simp [costAt,h]
    simp only [point,sum_sub_distrib]; simp [count,Nat.cast_sum]
  have fill := Fintype.sum_fiberwise' (joint a (physical u)) (fun cy => costAt cy.1 cy.2)
  rw [Fintype.sum_prod_type] at fill
  simp only [sum_const,card_univ,nsmul_eq_mul] at fill
  have lump : (∑ c,∑ y,(n c y:ℝ)*costAt c y)=∑ i,costAt (a i) (physical u i) := by
    change (∑ c,∑ y,(Nat.card (Fiber (joint a (physical u)) (c,y)):ℝ)*costAt c y)=_
    simp only [Nat.card_eq_fintype_card]
    exact fill
  have sparse (i) (bad : costAt (a i) (physical u i)≠0) : ∃ r,i=LeftPackets.leftPort i.1.2 r := by
    by_contra no
    have off : ¬retained (a i) := by
      rcases i with ⟨⟨s,z⟩,j⟩; rintro ⟨r,hr⟩
      change (s,j)=(false,MatchedAssignments.roles (.inr (some r))) at hr
      cases hr; exact no ⟨r,rfl⟩
    have z := outside v u i off
    simp [costAt,o,center,off,z] at bad
  unfold offmass; change (∑ c,(count (n c):ℝ)*(1-freq (n c) (o c)))=_
  simp_rw [row]
  rw [lump,PhysicalCapacity.sparse_sum _ sparse,Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro r _
  change costAt _ (CoreCycleWords.pad _ (LeftPackets.leftPort z r))=_
  simp only [CoreCycleWords.at_edge]
  have item : a (LeftPackets.leftPort z r)=(keys r z,ModalViolations.symb v r z) :=
    Prod.ext rfl (CoreCycleWords.at_edge _ _ _)
  rw [item]
  change (if ModalViolations.symb u r z=o _ then (0:ℝ) else 1)=SlopeWalsh.bad (_+ModalViolations.symb u r z)
  have eq (x y : Symbol) : x+y=0 ↔ y=x := by
    constructor
    · intro h; simpa only [←add_assoc,ZModModule.add_self,zero_add,add_zero] using congrArg (x+·) h
    · rintro rfl; exact ZModModule.add_self _
  simp only [SlopeWalsh.bad,eq,o]

end ElevenTwenty.ModalInventory
#print axioms ElevenTwenty.ModalInventory.entropy_bound
#print axioms ElevenTwenty.ModalInventory.as_errors
