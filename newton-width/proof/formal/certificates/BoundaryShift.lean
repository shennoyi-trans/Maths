import certificates.BoundaryFourier

namespace ElevenTwenty.BoundaryShift
open PhysicalWalsh WalshSamples WalshMultiaffine PhysicalBias WalshEliminate SignWick SignAverage BoundaryFourier

variable {R : Type} [CommRing R]
def alter (b : Nat → R) (i : Fin 4) (t : R) (p : Nat) := if p=136+i.val then b p+t else b p

private def insideTerm : Term → Bool
  | .zero | .one | .slope => true
  | .port p => decide (p<136)
  | .add x y | .sub x y | .mul x y => insideTerm x && insideTerm y
set_option maxRecDepth 100000 in
private theorem inner_scope : inside.all (fun f => f.table.toList.all insideTerm) = true := by decide +kernel

private theorem unaffected (g : R) (b : Nat → R) (i : Fin 4) (t : R) (a : Assignment)
    [Inhabited R] : insideWeight g (alter b i t) a = insideWeight g b a := by
  have term (e : Term) : insideTerm e=true →
      interpret (ringOps R) g (alter b i t) e = interpret (ringOps R) g b e := by
    induction e with
    | zero | one | slope => intro _; rfl
    | port p =>
      intro hp
      have h : p<136 := of_decide_eq_true hp
      simp [interpret,alter,show p≠136+i.val by omega]
    | add x y hx hy | sub x y hx hy | mul x y hx hy =>
      intro hv
      have h := Bool.and_eq_true_iff.mp hv
      simp only [interpret,hx h.1,hy h.2]
  unfold insideWeight
  apply congrArg (fun fs => WalshEliminate.value fs a)
  apply List.map_congr_left
  intro f hf
  have hs := List.all_eq_true.mp inner_scope f hf
  unfold mapped
  congr 1
  apply Array.ext
  · simp
  · intro j hj _
    simp only [Array.getElem_map]
    apply term
    apply List.all_eq_true.mp hs
    exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

private def msg (g : R) (b : Nat → R) (a : Assignment) (z : Row 4) (j : Fin 4) :=
  signed (z j) (entry g b a j 0) (entry g b a j 1)

private theorem port_eq (g : R) (b : Nat → R) (a : Assignment) (z : Row 4) (i : Fin 4) (t : R) :
    g*(msg g (alter b i t) a z i - msg g b a z i) =
    (if z i=1 then 0 else -2*t)*msg g b a (Function.update z i 1) i := by
  by_cases h : z i=1 <;> cases hrow : a (endpoint i) <;>
    simp [msg,signed,entry,channelTerm,h,hrow,interpret,ringOps,alter,
      show (0:Bit)≠1 by decide] <;> ring

private theorem product_eq (g : R) (b : Nat → R) (a : Assignment) (z : Row 4) (i : Fin 4) (t : R) :
    g*((∏ j, msg g (alter b i t) a z j) - ∏ j, msg g b a z j) =
    (if z i=1 then 0 else -2*t)*(∏ j, msg g b a (Function.update z i 1) j) := by
  let rest (b' : Nat → R) (z' : Row 4) := ∏ j ∈ Finset.univ.erase i, msg g b' a z' j
  have decomp (b' : Nat → R) (z' : Row 4) :
      (∏ j, msg g b' a z' j) = rest b' z' * msg g b' a z' i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have before : rest (alter b i t) z = rest b z := by
    apply Finset.prod_congr rfl
    intro j hj
    have ne := Finset.ne_of_mem_erase hj
    have index : j.val≠i.val := fun h => ne (Fin.ext h)
    cases hr : a (endpoint j) <;> simp [msg,entry,channelTerm,hr,interpret,alter,index]
  have after : rest b (Function.update z i 1) = rest b z := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [msg,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [decomp,decomp,decomp,before,after]
  linear_combination (rest b z)*(port_eq g b a z i t)

variable [Inhabited R]
theorem raw_change (g : R) (b : Nat → R) (z : Row 4) (i : Fin 4) (t : R) :
    g*(walsh (ringOps R) g (alter b i t) (mask z)-walsh (ringOps R) g b (mask z)) =
    (if z i=1 then 0 else -2*t)*walsh (ringOps R) g b (mask (Function.update z i 1)) := by
  have formula (b' : Nat → R) (z' : Row 4) :
      walsh (ringOps R) g b' (mask z') = ∑ s : Fin order.length → Bool,
      let a := fill order s (fun _ => false)
      insideWeight g b' a * ∏ j, msg g b' a z' j := by
    refine (physical_sum _ _ _).trans ?_
    apply Finset.sum_congr rfl
    intro s _
    exact BoundaryFourier.split z' g b' _
  rw [formula,formula,formula,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [unaffected]
  let a := fill order s (fun _ => false)
  linear_combination (insideWeight g b a)*(product_eq g b a z i t)

omit [Inhabited R] in
/-- The slope can be canceled modulo 32 over every commutative ring. -/
theorem cancel_slope (z x : R) (h : (32:R) ∣ (3+4*z)*x) : (32:R) ∣ x := by
  obtain ⟨k,hk⟩ := h
  let a := 1+2*z
  let u := 1-2*a+4*a^2-8*a^3+16*a^4
  refine ⟨u*k-a^5*x,?_⟩
  dsimp [u,a]
  linear_combination (1-2*(1+2*z)+4*(1+2*z)^2-8*(1+2*z)^3+16*(1+2*z)^4)*hk

private def Good (g : R) (b : Nat → R) := ∀ z : Row 4, ∃ k : R,
  walsh (ringOps R) g b (mask z) = 16*((target (mask z):R)+2*k)

private theorem step (z : R) (b : Nat → R) (h : Good (3+4*z) b) (i : Fin 4) (t : R) :
    Good (3+4*z) (alter b i t) := by
  intro v
  obtain ⟨k,hk⟩ := h v
  obtain ⟨l,hl⟩ := h (Function.update v i 1)
  have eq := raw_change (3+4*z) b v i t
  rw [hl] at eq
  obtain ⟨j,hj⟩ := cancel_slope z _ (show (32:R) ∣ _ from by
    rw [eq]
    by_cases e : v i=1
    · simp [e]
    · refine ⟨-t*((target (mask (Function.update v i 1)):R)+2*l),?_⟩
      simp only [e,↓reduceIte]; ring)
  refine ⟨k+j,?_⟩
  linear_combination hk + hj

/-- Arbitrary independent shifts of the four exposed endpoint biases,
including odd shifts, preserve the reference Fourier residues. -/
theorem exposed_shifts (hz : (0:R)=default) (reg : Function.Injective (fun t : R => 16*t))
    (z : R) (δ : Port → R) (changes : List (Fin 4 × R)) :
    let b := changes.foldl (fun c p => alter c p.1 p.2) (bias (fun i => 4*δ i))
    ∃ f : Row 4 → R, (∀ j, (2:R) ∣ f j-(target (mask j):R)) ∧
      eval f=conditional (3+4*z) b := by
  have all (c : Nat → R) (hc : Good (3+4*z) c) :
      Good (3+4*z) (changes.foldl (fun b p => alter b p.1 p.2) c) := by
    induction changes generalizing c with
    | nil => exact hc
    | cons p ps ih => exact ih _ (step _ _ hc p.1 p.2)
  apply WalshInverse.reconstruct
  · simpa only [show (2:R)^4=16 by norm_num] using reg
  · intro j
    rw [conditional_walsh]
    simpa only [show (2:R)^4=16 by norm_num] using
      all (bias (fun i => 4*δ i)) (fun v => uniform_walsh hz (mask v) z δ) j

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem internal_even_witness :
    raw 3 (fun _ => 2) 0 % 64 = 0 ∧
    raw 3 (fun p => if p=4 then 4 else 2) 0 % 64 = 48 := by decide +kernel

end ElevenTwenty.BoundaryShift
#print axioms ElevenTwenty.BoundaryShift.raw_change
#print axioms ElevenTwenty.BoundaryShift.cancel_slope
#print axioms ElevenTwenty.BoundaryShift.exposed_shifts
#print axioms ElevenTwenty.BoundaryShift.internal_even_witness
