import certificates.ModalInventory
import certificates.InventoryRootBudget

namespace ElevenTwenty.HighErrorFiber
open InstalledSlope CoreStockLabels InventoryTransport InventoryTypes OrbitEntropy
open EmpiricalCharge ModalInventory RepairedEntropy WeightedPascal PhysicalCapacity
open TorusRoleFibers PacketSliceWords MatchedAssignments PascalInventory PlacedMatching
open MatchingWeights Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "sk" => RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t)
local notation "dk" => RepairedMatching.targetKey (f:=f) (k:=k) (t:=t)
local notation "phys" => RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t)
local notation "seat" => RepairedRank.placed (f:=f) (k:=k) (t:=t)
local notation "M" => (InventoryRootBudget.m f k t:ℝ)
local notation "L" => (InventoryRootBudget.profileBits f k t:ℝ)
local notation "g" => InventoryRootBudget.densityBits f k t
variable (layout : InstalledRoot.Shuffle code f k t)

def typical (v : W) := ∀ B : Key k (t+8) × Symbol → Symbol → ℝ,
  (∀ c q,0≤B c q ∧ B c q≤1) →
  PoolTable.score (AdaptiveOuter.cell layout v) (AdaptiveOuter.out layout v) B≤3*M/65536

theorem same (v : W) : Same (joint sk (phys v)) (joint dk (observed layout v)) := by
  apply same_of_transport (⟨seat layout,?_⟩ : Transport (joint sk (phys v)) (joint dk (observed layout v)))
  intro i
  apply Prod.ext
  · exact seat_in_pool (InstalledRoot.src (f:=f) (k:=k) (t:=t) code (RootDigits.decomp f k (t+8))) dk
      (InstalledRoot.perm code (RootDigits.decomp f k (t+8)) layout) i
  · exact congrArg (phys v) ((seat layout).symm_apply_apply i)

/-- Conditional bound on all physical tuples of one complete inventory together.
    The additional profile allowance is available to sum the bound over inventories. -/
theorem conditional (large : 14≤k+(t+8)) (v u : W) (outer : typical layout v)
    (high : M/80≤offmass v u) (candidates : Finset W)
    (shared : ∀ z : candidates,Same (joint (joint sk (phys v)) (phys z.val)) (joint (joint sk (phys v)) (phys u))) :
    let b := observed layout v
    let hits := Nat.card {s // successful (phys v) b (fun z : candidates => phys z.val) seat s}
    (hits:ℝ)≤exp (-(M/16384+L)*log 2)*outerCount (phys v) b seat := by
  intro b hits
  let a := joint sk (phys v)
  let o := center v u
  let w := empiricalTable a (phys u) o
  let orbit := Nat.card (Words a (phys u) (joint dk b))
  let mass := multiplier a (phys u) w
  let cap := capacity (joint dk b) (actualMode b) o w
  let den := outerCount (phys v) b seat
  have hm (c) : w c (o c)=1 := by simp [w,empiricalTable,table]
  have pos (c y) : 0≤w c y := by
    change 0≤table (freq (hist v u c)) (o c) y
    unfold table; split
    · norm_num
    · exact (bounds _ ((law _).1 _)).1
  have rest (c y) (ne : y≠o c) : w c y≤1/2 := by
    change table (freq (hist v u c)) (o c) y≤_; rw [table,ite_eq_right ne]; exact (bounds _ ((law _).1 _)).2
  have cube := RepairedMatching.inventory_bound (f:=f) (k:=k) (t:=t) v u b candidates (same layout v) shared o w hm pos rest
  have massPos : 0<mass := (actual_multiplier a (phys u) o).1
  have capPos : 0<cap := by
    apply prod_pos; intro p _; apply prod_pos; intro j _
    unfold WeightedPascal.cap; split
    · norm_num
    · exact add_pos_of_pos_of_nonneg zero_lt_one (pos _ _)
  have denPos : 0<den := RepairedMatching.reachable _ _ (same layout v)
  have orbPos : 0<orbit := by
    rw [show orbit=∏ c,InventoryTypes.orbit (hist v u c) from orbit_product a (phys u) (joint dk b) (same layout v)]
    exact prod_pos (fun _ _ => Nat.multinomial_pos _ _)
  have ent := OrbitEntropy.total a (phys u) (joint dk b) (same layout v)
  change 0≤Hbits v u-log (orbit:ℝ)/log 2 ∧ _ at ent
  let d := log (orbit:ℝ)/log 2
  have funding := InventoryRootBudget.fee f k t (D:=d) (H:=Hbits v u) large ent.2
  have mass' : 0≤M := Nat.cast_nonneg _
  have castM : M=3*(Fintype.card (Vertex f k t):ℝ) := by simp only [InventoryRootBudget.m,Nat.cast_mul,Nat.cast_ofNat]
  have ea := entropy_bound v u false
  have eb := entropy_bound v u true
  have hi := (MatchingMargins.margin M (Gbits v u) (Hbits v u) d (offmass v u)
    (3*M/65536+(g:ℝ)/3+L) mass'
    (by simp only [castM,MatchingPlateaux.alpha,MatchingPlateaux.fee,MatchingPlateaux.slope,
        Bool.false_eq_true,ite_false,zero_mul,sub_zero] at ea ⊢; linarith only [ea])
    (by simp only [castM,MatchingPlateaux.alpha,MatchingPlateaux.fee,MatchingPlateaux.slope,ite_true] at eb ⊢; linarith only [eb])
    (by linarith only [ent.1]) funding).2 high
  have bnd := EmpiricalCharge.estimate layout v u o
  have score := outer (logCap o w) (fun c q => log_range o w pos rest c q)
  change log cap/log 2-log mass/log 2≤_+Gbits v u at bnd
  have charge : log cap/log 2-log mass/log 2≤3*M/65536+Gbits v u := bnd.trans (add_le_add score (le_refl _))
  apply ShuffleAveraging.log_cubic massPos capPos (loss:=(2:ℝ)^g) (by positivity) denPos orbPos
  · simpa only [cubicBudget,Nat.cast_pow,Nat.cast_ofNat] using cube
  · rw [log_pow]
    dsimp only [d] at hi
    have normed : log cap/log 2-log mass/log 2+(g:ℝ)/3-2*(log orbit/log 2)/3≤ -(M/16384+L) := by linarith only [charge,hi]
    have res := mul_le_mul_of_nonneg_right normed (log_pos (by norm_num : (1:ℝ)<2)).le
    have nz := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    field_simp [nz] at res ⊢; linarith only [res]

end ElevenTwenty.HighErrorFiber
#print axioms ElevenTwenty.HighErrorFiber.same
#print axioms ElevenTwenty.HighErrorFiber.conditional
