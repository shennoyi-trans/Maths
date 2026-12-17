import certificates.OrbitEntropy
import certificates.RepairedMatching

namespace ElevenTwenty.RepairedEntropy
open InventoryTransport InventoryTypes OrbitEntropy PacketColumns CoreStockLabels RepairedRoot
open PacketSliceWords LeftPackets MatchedAssignments MatchingMargins MatchingWeights
open Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxHeartbeats 800000

variable {f k t : ℕ}
local notation "V" => loc f (k+(t+8))
local notation "sites" => (Gadget V × Fin 140)
local notation "keys" => (Key k (t+8) × Symbol)
local notation "sk" => RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t)
local notation "word" => RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t)
local notation "cycles" => TorusRoleFibers.Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4

def retained (c : keys) := ∃ r : Fin 3,c.1.1.1=(false,roles (.inr (some r)))

private theorem tag_at (a : sites → Symbol) (i : sites) :
    ((joint sk a) i).1.1.1=(i.1.1,i.2) := rfl

private noncomputable def selected (a : sites → Symbol) :
    (V × Fin 3) ≃ {i : sites // retained (joint sk a i)} := by
  let place (z : V × Fin 3) : {i : sites // retained (joint sk a i)} :=
    ⟨leftPort z.1 z.2,⟨z.2,rfl⟩⟩
  apply Equiv.ofBijective place
  constructor
  · intro z w h
    have eq := congrArg Subtype.val h
    apply Prod.ext (congrArg (fun i : sites => i.1.2) eq)
    have same := roles.injective (congrArg Prod.snd eq)
    simpa using same
  · rintro ⟨⟨⟨side,z⟩,port⟩,h⟩
    obtain ⟨r,hr⟩ := h
    change (side,port)=(false,roles (.inr (some r))) at hr
    cases hr
    exact ⟨(z,r),rfl⟩

private def regroup {I C : Type} (a : I → C) (keep : C → Prop) :
    (Σ c : {c // keep c},Fiber a c.val) ≃ {i : I // keep (a i)} where
  toFun s := ⟨s.2.val,s.2.property.symm ▸ s.1.property⟩
  invFun i := ⟨⟨a i.val,i.property⟩,⟨i.val,rfl⟩⟩
  left_inv := by rintro ⟨⟨c,hc⟩,i,hi⟩; change a i=c at hi; subst c; rfl
  right_inv := fun _ => rfl

/-- Charge the per-cell constants only on the three physical edges per location. -/
theorem core_mass (outer refWord : cycles) :
    (∑ c : {c : keys // retained c},count (histogram (joint sk (word outer)) (word refWord) c.val))=
      3*Fintype.card V := by
  classical
  let F := joint sk (word outer)
  have e := Nat.card_congr ((regroup F retained).trans (selected (word outer)).symm)
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_fin] at e
  simp_rw [histogram_count]
  simpa only [Nat.mul_comm 3] using e

theorem outside (outer v : cycles) (i : sites) (h : ¬retained (joint sk (word outer) i)) : word v i=0 := by
  rcases i with ⟨⟨side,z⟩,port⟩
  rw [RepairedMatching.sourceWord,CoreCycleWords.pad]
  generalize eq : roles.symm port=ix
  have ep : port=roles ix := by rw [← eq,roles.apply_symm_apply]
  cases side <;> rcases ix with ix | (_|r) <;> try rfl
  exact False.elim (h ⟨r,by rw [tag_at,ep]⟩)

/-- Every unretained complete cell supports a single physical partial symbol. -/
theorem outside_histogram (outer v : cycles) (c : keys) (hc : ¬retained c) (y : Symbol) (hy : y≠0) :
    histogram (joint sk (word outer)) (word v) c y=0 := by
  let F := joint sk (word outer)
  have no (i : Fiber (joint F (word v)) (c,y)) : False := by
    have key : F i.val=c := congrArg Prod.fst i.property
    have val : word v i.val=y := congrArg Prod.snd i.property
    exact hy (val.symm.trans (outside outer v _ (fun ht => hc (key ▸ ht))))
  let _ : IsEmpty (Fiber (joint F (word v)) (c,y)) := ⟨no⟩
  change Nat.card (Fiber (joint F (word v)) (c,y))=0
  simp

section Weights
variable {I C : Type} [Fintype I] [Fintype C]

noncomputable def empiricalTable (a : I → C) (v : I → Symbol) (o : C → Symbol) :=
  fun c => table (freq (histogram a v c)) (o c)

omit [Fintype C] in
theorem at_observed (a : I → C) (v : I → Symbol) (o : C → Symbol) (i : I) :
    0<empiricalTable a v o (a i) (v i) := by
  let n := histogram a v (a i)
  have hits : 0<n (v i) := Nat.card_pos_iff.mpr ⟨⟨⟨i,rfl⟩⟩,inferInstance⟩
  have denom : 0<count n := lt_of_lt_of_le hits
    (Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (v i)))
  have frac : 0<freq n (v i) := by
    rw [freq,ite_eq_right denom.ne']
    exact div_pos (by exact_mod_cast hits) (by exact_mod_cast denom)
  change 0<table (freq n) (o (a i)) (v i)
  unfold table
  split
  next => norm_num
  next => exact support _ frac

theorem actual_multiplier (a : I → C) (v : I → Symbol) (o : C → Symbol) :
    let w := empiricalTable a v o
    let W := PascalInventory.multiplier a v w
    0<W ∧ log W=∑ c,∑ y,(histogram a v c y:ℝ)*log (w c y) := by
  classical
  intro w W
  have positive (i : I) := at_observed a v o i
  constructor
  · exact Finset.prod_pos (fun i _ => positive i)
  · change log (∏ i,w (a i) (v i))=_
    rw [Real.log_prod (fun i _ => (positive i).ne')]
    have eq := Fintype.sum_fiberwise' (joint a v) (fun cy => log (w cy.1 cy.2))
    rw [Fintype.sum_prod_type] at eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
    refine eq.symm.trans (Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun y _ => ?_)))
    apply congrArg (fun z : ℕ => (z:ℝ)*log (w c y))
    exact Nat.card_eq_fintype_card.symm

end Weights

private theorem point_mass (n : Symbol → ℕ) (empty : ∀ y,y≠0 → n y=0) (pos : count n≠0) :
    freq n=fun y => if y=0 then 1 else 0 := by
  classical
  have eq : count n=n 0 := Finset.sum_eq_single 0 (fun i _ hi => empty i hi) (by simp)
  funext y
  by_cases hy : y=0
  · subst y
    simp only [freq,ite_eq_right pos,← eq,ite_true,div_self (show (count n:ℝ)≠0 from Nat.cast_ne_zero.mpr pos)]
  · simp only [freq,ite_eq_right pos,ite_eq_right hy,empty y hy,Nat.cast_zero,zero_div]

private theorem deterministic :
    let p : Symbol → ℝ := fun y => if y=0 then 1 else 0
    cost p 0=0 ∧ bits p=0 := by
  intro p
  have weight (y : Symbol) : table p 0 y=if y=0 then 1 else 0 := by
    by_cases eq : y=0 <;> simp [table,p,eq,nonmodal]
  have capOne (q : Symbol) : WeightedPascal.cap q 0 (table p 0)=1 := by
    by_cases eq : q=0 <;> simp [WeightedPascal.cap,weight,eq]
  have zero (y : Symbol) : p y*log (table p 0 y)=0 := by
    rw [weight]; by_cases eq : y=0 <;> simp [p,eq]
  have ent (y : Symbol) : p y*log (p y)=0 := by by_cases eq : y=0 <;> simp [p,eq]
  simp [cost,capOne,zero,bits,ent]

theorem padding_cost (outer v : cycles) (c : keys) (hc : ¬retained c) :
    let n := histogram (joint sk (word outer)) (word v) c
    let p := freq n
    (count n:ℝ)*cost p 0=0 ∧ (count n:ℝ)*bits p=0 ∧ (count n:ℝ)*(1-p 0)=0 := by
  intro n p
  by_cases z : count n=0
  · simp [z]
  · have eq := point_mass n (outside_histogram outer v c hc) z
    change p=_ at eq
    rw [eq]
    obtain ⟨cc,bb⟩ := deterministic
    simp [cc,bb]

end ElevenTwenty.RepairedEntropy
#print axioms ElevenTwenty.RepairedEntropy.core_mass
#print axioms ElevenTwenty.RepairedEntropy.outside
#print axioms ElevenTwenty.RepairedEntropy.outside_histogram
#print axioms ElevenTwenty.RepairedEntropy.at_observed
#print axioms ElevenTwenty.RepairedEntropy.actual_multiplier
#print axioms ElevenTwenty.RepairedEntropy.padding_cost
