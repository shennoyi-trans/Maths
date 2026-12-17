import certificates.PhysicalHighError
import certificates.InstalledLowError

namespace ElevenTwenty.BalancedCycleTail
open HighErrorFiber PhysicalHighError InstalledSlope PhysicalCutWitness PhysicalCorrectionProduct
open PhysicalCapacity TorusRoleFibers PacketSliceWords WeightedPascal RolePackets LeftPackets
open ModalInventory CoreStockLabels OuterDeviation Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
attribute [local instance] PhysicalHighError.layoutEnumeration
variable {f k t : ℕ}
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "Layouts" => InstalledRoot.Shuffle RepairedForms.codec f k t
local notation "N" => Fintype.card (Vertex f k t)
local notation "M" => (InventoryRootBudget.m f k t:ℝ)
local notation "pkts" => Packets (RepairedRank.groups f k t)
local notation "phys" => RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t)
local notation "seat" => RepairedRank.placed (f:=f) (k:=k) (t:=t)

def agrees (s : Layouts) (v u : W) (cut : ∀ r,pkts r × Fin (2^k) → Bool) :=
  ∀ r p i,mode (word s r u p) i=if cut r (p,i) then mode (word s r v p) i else 0

def feasible (s : Layouts) (v : W) := ∃ (u : W) (cut : ∀ r,pkts r × Fin (2^k) → Bool),
  2*(∑ r,picked false (cut r))=3*N ∧ agrees s v u cut

theorem padded (s : Layouts) (v u : W) (cut) (h : agrees s v u cut) :
    PascalInventory.good (PlacedMatching.actualMode (observed s v)) (phys u ∘ (seat s).symm) := by
  intro p i
  by_cases inside : p∈RepairedRank.tiles f k t
  · obtain ⟨r,tag⟩ := (mem_filter.mp inside).2
    let q : pkts r := ⟨p,tag⟩
    have row (w : W) : (fun j => observed s w (p,j))=word s r w q := by
      funext j; exact raw s w r q j
    change allowed (mode (fun j => observed s v (p,j)) i) (mode (fun j => observed s u (p,j)) i)
    rw [row v,row u,h]
    cases cut r (q,i) <;> simp [allowed]
  · have off (j : Fin (2^k)) : observed s u (p,j)=0 :=
      CoreCycleWords.outside (seat s) _ (CoreCycleWords.cycleRead u) (RepairedRank.coverage s) p inside j
    left; change mode (fun j => observed s u (p,j)) i=0
    simp only [off]; exact CoreCycleWords.zero_mode _

theorem split (s : Layouts) (v : W) (ok : feasible s v) :
    (∃ F,LowErrorWitness.witness s F v) ∨ hit v s := by
  obtain ⟨u,cut,balanced,e⟩ := ok
  let F := fun p x => center v u (p,x)
  by_cases few : 80*edits s F v u≤3*N
  · exact Or.inl ⟨F,u,cut,balanced,e,few⟩
  · right
    refine ⟨u,?_,padded s v u cut e⟩
    rw [as_errors,←vertex_errors s F v u]
    have h : (3:ℝ)*(N:ℝ)<80*(edits s F v u:ℝ) := by exact_mod_cast lt_of_not_ge few
    change ((3*N:ℕ):ℝ)/80≤_; push_cast; linarith

private theorem columns {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → B → Prop) (r : ℝ) (bound : ∀ b,chance (fun a => p a b)≤r) :
    chance (fun z : A × B => p z.1 z.2)≤r := by
  have row (b : B) : (∑ a,mark (p a b))≤r*Fintype.card A := by
    have h := bound b
    rw [chance_eq,Nat.card_eq_fintype_card,div_le_iff₀ (by positivity)] at h; exact h
  rw [chance_eq,Nat.card_eq_fintype_card,div_le_iff₀ (by positivity),Fintype.sum_prod_type,
    sum_comm,Fintype.card_prod,Nat.cast_mul]
  have h := sum_le_sum (s:=univ) (fun b _ => row b)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h

private theorem typical_tail (kbig : 16≤k) (s : Layouts) :
    chance (fun v => ¬typical s v)≤exp (-(log 2*M/2^35)) := by
  have cb := AdaptiveOuter.installed s kbig
  have sz : M=3*(N:ℝ) := by simp only [InventoryRootBudget.m,Nat.cast_mul,Nat.cast_ofNat]
  rw [sz]
  apply (DescriptionTail.chance_mono _ _ ?_).trans cb
  intro v h
  simp only [typical,not_forall] at h
  obtain ⟨b,range,h⟩ := h
  exact ⟨b,range,by rw [←sz]; exact (lt_of_not_ge h).le⟩

/-- A single probability event ranges over all balanced masks, without an
    independence condition on the four samples or a multiplicity cost for the cuts. -/
theorem bound (kbig : 16≤k) :
    chance (fun z : W × Layouts => feasible z.2 z.1)≤exp (-(log 2*M/2^36)) := by
  let _ : Nonempty Layouts := ⟨fun _ => Equiv.refl _⟩
  have large : 14≤k+(t+8) := by omega
  let events : Fin 3 → W × Layouts → Prop := ![fun z => ∃ F,LowErrorWitness.witness z.2 F z.1,
    fun z => ¬typical z.2 z.1, fun z => typical z.2 z.1 ∧ hit z.1 z.2]
  have cover (z : W × Layouts) (h : feasible z.2 z.1) : ∃ i,events i z := by
    rcases split _ _ h with low|high
    · exact ⟨0,low⟩
    · by_cases yes : typical z.2 z.1
      · exact ⟨2,yes,high⟩
      · exact ⟨1,yes⟩
  have sz : M=3*(N:ℝ) := by simp only [InventoryRootBudget.m,Nat.cast_mul,Nat.cast_ofNat]
  have t₀ := columns (fun v s => ∃ F,LowErrorWitness.witness s F v) _ (fun s : Layouts => InstalledLowError.installed s large)
  have t₁ := columns (fun (v : W) (s : Layouts) => ¬typical s v) _ (typical_tail (f:=f) (t:=t) kbig)
  have t₂ := typical_hit (f:=f) large
  have joined := union _ events cover
  rw [Fin.sum_univ_three] at joined
  have cap := joined.trans (add_le_add (add_le_add t₀ t₁) t₂)
  rw [←sz] at cap
  have big : (2:ℝ)^37≤M := by
    have paid := InventoryRootBudget.costs f k t large
    have enough : 1≤600*InventoryRootBudget.cells k t*InventoryRootBudget.widthBits f k t+
        InventoryRootBudget.densityBits f k t+10*InventoryRootBudget.widthBits f k t := by
      unfold InventoryRootBudget.widthBits; omega
    exact_mod_cast ((by decide : 2^37≤1*2^45).trans ((Nat.mul_le_mul_right _ enough).trans paid))
  let z := log 2*M
  have lg := (log_pos (by norm_num : (1:ℝ)<2)).le
  have p : 0≤z := mul_nonneg lg (Nat.cast_nonneg _)
  have a : exp (-(z/2^31))≤exp (-(z/2^35)) := exp_le_exp.mpr (by linarith only [p])
  have b : exp (-(M/16384)*log 2)≤exp (-(z/2^35)) := by
    apply exp_le_exp.mpr; dsimp only [z] at p ⊢; nlinarith only [p]
  have grow : (3:ℝ)≤exp (z/2^36) := by
    calc
      _ ≤ exp (2*log 2) := by rw [two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left big lg])
  apply cap.trans
  calc
    _ ≤ 3*exp (-(z/2^35)) := by linarith only [a,b]
    _ ≤ _ := mul_le_mul_of_nonneg_right grow (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; dsimp [z]; ring

end ElevenTwenty.BalancedCycleTail
#print axioms ElevenTwenty.BalancedCycleTail.padded
#print axioms ElevenTwenty.BalancedCycleTail.split
#print axioms ElevenTwenty.BalancedCycleTail.bound
