import certificates.PhysicalCapacity

namespace ElevenTwenty.EmpiricalCharge
open InstalledSlope PhysicalCapacity AdaptiveOuter TorusRoleFibers CoreStockLabels RepairedEntropy
open PacketSliceWords CoreCycleWords InventoryTransport PascalInventory MatchingWeights WeightedPascal
open LeftPackets MatchedAssignments InventoryTypes OrbitEntropy Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "V" => Vertex f k t
local notation "C" => Key k (t+8) × Symbol
local notation "sk" => RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t)
local notation "dk" => RepairedMatching.targetKey (f:=f) (k:=k) (t:=t)
local notation "physical" => RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t)
local notation "source" => Gadget V × Fin 140
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
noncomputable abbrev hist (v u : W) := histogram (joint sk (physical v)) (physical u)

theorem normalize (n : Symbol → ℕ) (y : Symbol) : (count n:ℝ)*freq n y=(n y:ℝ) := by
  by_cases h : count n=0
  · have le : n y≤count n := single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ y)
    have z : n y=0 := by omega
    simp [h,z]
  · rw [freq,ite_eq_right h]; field_simp

private theorem supported_cells (v : W) (b : C → ℝ) (pos : ∀ c,0≤b c) :
    (∑ s : Fin 3 × V,b (cell layout v s))≤∑ i : source,b (joint sk (physical v) i) := by
  classical
  let g (i : source) := if retained (joint sk (physical v) i) then b (joint sk (physical v) i) else 0
  have sparse (i : source) (h : g i≠0) : ∃ r,i=leftPort i.1.2 r := by
    have yes : retained (joint sk (physical v) i) := by by_contra n; simp [g,n] at h
    obtain ⟨⟨s,z⟩,p⟩ := i
    obtain ⟨r,hr⟩ := yes
    change (s,p)=(false,roles (.inr (some r))) at hr; cases hr; exact ⟨r,rfl⟩
  have core (s : Fin 3 × V) : g (leftPort s.2 s.1)=b (cell layout v s) := by
    have yes : retained (joint sk (physical v) (leftPort s.2 s.1)) := ⟨s.1,rfl⟩
    simp only [g,yes,ite_true]; congr 1
    apply Prod.ext
    · rfl
    change pad (cycleRead v) (leftPort s.2 s.1)=_
    rw [at_edge]
    let e := RolePackets.repaired layout s.1
    change cycleRead v s.1 s.2=cycleRead v s.1 (e.symm (e s.2))
    rw [e.symm_apply_apply]
  rw [←sum_congr rfl (fun s _ => core s),←sparse_sum g sparse]
  exact sum_le_sum (fun i _ => by dsimp [g]; split <;> first | rfl | exact pos _)

theorem log_range {C' : Type} (o : C' → Symbol) (w : C' → Symbol → ℝ)
    (pos : ∀ c y,0≤w c y) (small : ∀ c y,y≠o c → w c y≤1/2) (c : C') (q : Symbol) :
    0≤log (cap q (o c) (w c))/log 2 ∧ log (cap q (o c) (w c))/log 2≤1 := by
  have h : 1≤cap q (o c) (w c) := by unfold cap; split <;> first | rfl | exact le_add_of_nonneg_right (pos _ _)
  have le : cap q (o c) (w c)≤2 := by
    unfold cap; split
    · norm_num
    next nq =>
      have z : o c+q≠o c := by simpa using nq
      linarith only [small c _ z]
  exact ⟨div_nonneg (log_nonneg h) (log_pos (by norm_num)).le,
    (div_le_one (log_pos (by norm_num))).mpr (log_le_log (by linarith only [h]) le)⟩

private theorem count_rows (v u : W) (g : C → ℝ) :
    (∑ i,g (joint sk (physical v) i))=∑ c,(count (hist v u c):ℝ)*g c := by
  have eq := Fintype.sum_fiberwise' (joint sk (physical v)) g
  simp only [sum_const,card_univ,nsmul_eq_mul] at eq
  simpa only [hist,histogram_count,Nat.card_eq_fintype_card] using eq.symm

/-- Compare the conditional capacity and the empirical physical multiplier
    at the same outer placement, retaining one complete shared inventory. -/
theorem estimate (v u : W) (o : C → Symbol) :
    let a := joint sk (physical v)
    let w := empiricalTable a (physical u) o
    let b := observed layout v
    let B := logCap o w
    log (capacity (joint dk b) (PlacedMatching.actualMode b) o w)/log 2-
        log (multiplier a (physical u) w)/log 2 ≤
      PoolTable.score (cell layout v) (out layout v) B+
        ∑ c,(count (hist v u c):ℝ)*MatchingMargins.cost (freq (hist v u c)) (o c) := by
  intro a w b B
  let n := hist v u
  let row := fun c => (∑ q,B c q)/(Fintype.card Symbol:ℝ)
  have pos (c y) : 0≤w c y := by
    change 0≤table (freq (n c)) (o c) y
    unfold table; split
    · norm_num
    · exact (bounds _ ((law _).1 _)).1
  have small (c y) (ne : y≠o c) : w c y≤1/2 := by
    change table _ _ _≤_; rw [table,ite_eq_right ne]; exact (bounds _ ((law _).1 _)).2
  have nonneg (c) : 0≤row c := div_nonneg (sum_nonneg (fun q _ => (log_range o w pos small c q).1)) (by positivity)
  have rows := (supported_cells layout v row nonneg).trans_eq (count_rows v u row)
  have sums := PhysicalCapacity.exact layout v o w pos
  obtain ⟨_,mass⟩ := actual_multiplier a (physical u) o
  change log (multiplier a (physical u) w)=∑ c,∑ y,(n c y:ℝ)*log (w c y) at mass
  have single (c : C) : (count (n c):ℝ)*MatchingMargins.cost (freq (n c)) (o c)=
      (count (n c):ℝ)*row c-(∑ y,(n c y:ℝ)*log (w c y))/log 2 := by
    have card : Fintype.card Symbol=16 := by simp [Symbol,ZMod.card]
    simp only [MatchingMargins.cost,row,card,Nat.cast_ofNat,B,logCap,←sum_div]
    change _=(count (n c):ℝ)*((∑ q,log (cap q (o c) (w c)))/log 2/16)-_
    change (count (n c):ℝ)*(((∑ q,log (cap q (o c) (w c)))/16-
      ∑ y,freq (n c) y*log (w c y))/log 2)=_
    have split : (count (n c):ℝ)*(∑ y,freq (n c) y*log (w c y))=∑ y,(n c y:ℝ)*log (w c y) := by
      rw [mul_sum]; simp only [←mul_assoc,normalize]
    rw [←split]; ring
  rw [sums,mass]
  change _≤(∑ s : Fin 3 × V,(B (AdaptiveOuter.cell layout v s) (out layout v s)-row (AdaptiveOuter.cell layout v s)))+
    ∑ c,(count (n c):ℝ)*MatchingMargins.cost (freq (n c)) (o c)
  simp only [single,sum_sub_distrib,←sum_div]
  linarith only [rows]

end ElevenTwenty.EmpiricalCharge
#print axioms ElevenTwenty.EmpiricalCharge.normalize
#print axioms ElevenTwenty.EmpiricalCharge.log_range
#print axioms ElevenTwenty.EmpiricalCharge.estimate
