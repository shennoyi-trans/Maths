import certificates.PhysicalBias
import certificates.WalshEliminate
import certificates.WalshInverse

namespace ElevenTwenty.BoundaryFourier
open PhysicalWalsh WalshSamples WalshMultiaffine PhysicalBias WalshEliminate SignWick SignAverage

def maskNat (x : Row 4) := 8*(x 0).val + 4*(x 1).val + 2*(x 2).val + (x 3).val
private theorem mask_lt : ∀ x : Row 4, maskNat x<16 := by decide +kernel
def mask (x : Row 4) : Fin 16 := ⟨maskNat x,mask_lt x⟩
private theorem mask_bit : ∀ (x : Row 4) (i : Fin 4),
    (mask x).val.testBit (3-i.val) = decide (x i=1) := by decide +kernel

def endpoint (i : Fin 4) := node (i.val+1) (nclauses (i.val+1))
def channelTerm (i : Fin 4) (row bit : Bool) : Term :=
  let c := Term.port (136+i.val)
  let x := if bit then Term.add c Term.slope else c
  if row then x else Term.sub Term.one x
def outer (m : Nat) (i : Fin 4) : Factor Term :=
  let op := if m.testBit (3-i.val) then Term.sub else Term.add
  ⟨[endpoint i],#[op (channelTerm i false false) (channelTerm i false true),
    op (channelTerm i true false) (channelTerm i true true)]⟩
def inside := (primitiveTables 0).take 39
deriving instance DecidableEq for Term

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem extracted : (List.range 16).all (fun m => decide
    (primitiveTables m = inside ++ List.ofFn (outer m))) = true := by decide +kernel

variable {R : Type} [CommRing R] [Inhabited R]
def entry (g : R) (b : Nat → R) (a : Assignment) (i : Fin 4) (bit : Bit) :=
  interpret (ringOps R) g b (channelTerm i (a (endpoint i)) (decide (bit=1)))
def insideWeight (g : R) (b : Nat → R) (a : Assignment) :=
  value (inside.map (mapped (interpret (ringOps R) g b))) a

/-- Conditional count with four specified physical boundary bits. -/
def conditional (g : R) (b : Nat → R) (x : Row 4) :=
  ∑ s : Fin order.length → Bool,
    let a := fill order s (fun _ => false)
    insideWeight g b a * ∏ i, entry g b a i (x i)

def signed (z : Bit) (x y : R) := if z=1 then x-y else x+y
private theorem character : ∀ z x : Row 4,
    chi z x = ∏ i, (if z i=1 ∧ x i=1 then (-1:ℤ) else 1) := by decide +kernel

omit [Inhabited R] in
private theorem tensor (z : Row 4) (f : Fin 4 → Bit → R) :
    (∑ x : Row 4, (∏ i, f i (x i))*(chi z x : R)) =
    ∏ i, signed (z i) (f i 0) (f i 1) := by
  classical
  let term (i : Fin 4) (v : Bit) := f i v * (if z i=1 ∧ v=1 then (-1:R) else 1)
  have e (x : Row 4) : (∏ i, f i (x i))*(chi z x:R) = ∏ i,term i (x i) := by
    rw [character,Int.cast_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : z i=1 ∧ x i=1 <;> simp [term,h]
  simp_rw [e]
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  have two : (∑ v : Bit, term i v) = term i 0 + term i 1 := Fin.sum_univ_two _
  rw [two]
  by_cases h : z i=1 <;> simp [term,h,signed,sub_eq_add_neg]

private theorem outer_read (z : Row 4) (g : R) (b : Nat → R) (a : Assignment) (i : Fin 4) :
    let f := mapped (interpret (ringOps R) g b) (outer (mask z) i)
    f.table[encode f.scope a]! = signed (z i) (entry g b a i 0) (entry g b a i 1) := by
  simp only [mapped,outer,mask_bit,decide_eq_true_eq,encode,List.foldr_cons,List.foldr_nil,
    Nat.mul_zero,Nat.add_zero,entry,signed]
  by_cases h : z i=1 <;> cases hh : a (endpoint i) <;>
    simp only [h,↓reduceIte,show (0:Bit)≠1 by decide,decide_false,decide_true] <;>
    rw [getElem!_pos _ _ (by simp),Array.getElem_map] <;> rfl

theorem split (z : Row 4) (g : R) (b : Nat → R) (a : Assignment) :
    value (physicalFactors (ringOps R) g b (mask z)) a =
      insideWeight g b a * ∏ i, signed (z i) (entry g b a i 0) (entry g b a i 1) := by
  have ex := of_decide_eq_true (List.all_eq_true.mp extracted (mask z) (List.mem_range.mpr (mask z).isLt))
  simp only [physicalFactors,ex,List.map_append,WalshEliminate.value,insideWeight,List.prod_append,List.map_ofFn,List.prod_ofFn]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact outer_read z g b a i

theorem conditional_walsh (g : R) (b : Nat → R) (z : Row 4) :
    eval (conditional g b) z = walsh (ringOps R) g b (mask z) := by
  unfold eval conditional
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (physical_sum g b (mask z)).symm
  apply Finset.sum_congr rfl
  intro s _
  let a := fill order s (fun _ => false)
  change (∑ x : Row 4, insideWeight g b a * (∏ i, entry g b a i (x i))*(chi z x:R)) = _
  simp_rw [mul_assoc,← Finset.mul_sum,tensor]
  exact (split z g b a).symm

theorem integral_cubic (hz : (0:R)=default) (reg : Function.Injective (fun t : R => 16*t))
    (z : R) (δ : Port → R) :
    ∃ t : Row 4 → R, (∀ j, (2:R) ∣ t j-(target (mask j):R)) ∧
      eval t=conditional (3+4*z) (bias (fun i => 4*δ i)) := by
  apply WalshInverse.reconstruct
  · simpa only [show (2:R)^4=16 by norm_num] using reg
  · intro j
    rw [conditional_walsh]
    simpa only [show (2:R)^4=16 by norm_num] using uniform_walsh hz (mask j) z δ

end ElevenTwenty.BoundaryFourier
#print axioms ElevenTwenty.BoundaryFourier.conditional_walsh
#print axioms ElevenTwenty.BoundaryFourier.integral_cubic
