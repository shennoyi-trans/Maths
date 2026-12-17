import certificates.LeastRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace ElevenTwenty.NewtonWordBound
open Finset Real LeastRecurrence OrderedRecurrence
open scoped Classical
noncomputable section

/-- One diagonal state for each word on which an output is prescribed. -/
theorem diagonal {R : Type} [CommSemiring R] {n P : ℕ}
    (ok : Word n P → Prop) [DecidablePred ok] (F : Word n P → R) :
    minimum ok F ≤ Fintype.card {v // ok v} := by
  classical
  let d := Fintype.card {v // ok v}
  let idx := (Fintype.equivFin {v // ok v}).symm
  let mask (i : Fin n) (z : ℕ) (j : Fin d) : R := if ((idx j).val i).val=z then 1 else 0
  let diag := Matrix.diagonalRingHom (Fin d) R
  let A : Machine R n d := ⟨fun _ j => F (idx j).val,fun i z => diag (mask i z),fun _ _ => 1⟩
  apply minimal
  refine ⟨A,fun v hv => ?_⟩
  let gates := fun i => mask i (digits v i)
  have steps : (List.ofFn (fun i => A.step i (digits v i))).prod=Matrix.diagonal (∏ i,gates i) := by
    change (List.ofFn (fun i => diag (gates i))).prod=diag (∏ i,gates i)
    calc
      _ = ((List.ofFn gates).map diag).prod := by simp [List.map_ofFn,Function.comp_def]
      _ = diag (List.ofFn gates).prod := (map_list_prod diag _).symm
      _ = _ := by rw [List.prod_ofFn]
  have gate (j : Fin d) : (∏ i,gates i) j=if idx j=⟨v,hv⟩ then 1 else 0 := by
    rw [Finset.prod_apply]
    split_ifs with h
    · simp [gates,mask,digits,h]
    · obtain ⟨i,hi⟩ : ∃ i,(idx j).val i≠v i := by
        by_contra! eq
        exact h (Subtype.ext (funext eq))
      exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right (fun eq => hi (Fin.ext eq)))
  unfold evaluate
  rw [steps,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,gate]
  change (∑ j : Fin d,F (idx j).val*(if idx j=⟨v,hv⟩ then 1 else 0)*1)=F v
  rw [←idx.symm.sum_comp]
  simp

private theorem binary_geom (q : ℝ) (r : ℕ) :
    ∑ j ∈ range (2^r), q^j = ∏ i ∈ range r, (1+q^(2^i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, prod_range_succ]
    simp_rw [pow_add, ← mul_sum]
    rw [ih]
    ring

/-- Summing the tilted cost of one binary digit across all degrees. -/
private theorem degree_sum (x : ℝ) (hx : 0<x) (N : ℕ) :
    (∑ i : Fin N, exp (-x*((i.val:ℝ)+1))) ≤ 1/x := by
  let q := exp (-x)
  have hq : q<1 := by simpa [q] using (exp_lt_exp.mpr (show -x<0 by linarith))
  have eq := geom_sum_mul_of_le_one hq.le N
  have reindex : (∑ i : Fin N, exp (-x*((i.val:ℝ)+1))) = (∑ i ∈ range N,q^i)*q := by
    rw [sum_mul, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [show -x*((i.val:ℝ)+1)=(i.val:ℝ)*(-x)+(-x) by ring, exp_add, exp_nat_mul]
  rw [reindex,le_div_iff₀ hx]
  have h : q*(1+x)≤1 := by
    have j := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
    rw [←exp_add, neg_add_cancel, exp_zero] at j
    simpa [q,add_comm] using j
  have pos : 0≤∑ i ∈ range N,q^i := sum_nonneg fun _ _ => pow_nonneg (exp_pos _).le _
  nlinarith [mul_nonneg pos (show 0≤1-q-q*x by linarith), pow_nonneg (exp_pos (-x)).le N]

private def cost (t : ℝ) (P b : ℕ) := ∑ r ∈ range P, exp (-(t*(2:ℝ)^r)*((b:ℝ)+1))

private theorem mode_factor (t : ℝ) (P b : ℕ) :
    (∑ j : Fin P, exp (-t*((b:ℝ)+1)*(j.val:ℝ))) ≤ exp (cost t P b) := by
  let q := exp (-t*((b:ℝ)+1))
  have term (i : ℕ) : exp (-t*((b:ℝ)+1)*(i:ℝ))=q^i := by
    rw [mul_comm, exp_nat_mul]
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ range (2^P),q^j := sum_le_sum_of_subset_of_nonneg
      (range_mono Nat.lt_two_pow_self.le) (fun i _ _ => pow_nonneg (exp_pos _).le i)
    _ = _ := binary_geom q P
    _ ≤ exp (cost t P b) := by
      unfold cost
      rw [exp_sum]
      apply prod_le_prod₀ (fun i _ => by dsimp [q]; positivity)
      intro i _
      have eq : q^(2^i) = exp (-(t*(2:ℝ)^i)*((b:ℝ)+1)) := by
        dsimp [q]
        rw [←exp_nat_mul]
        push_cast
        ring_nf
      rw [eq,add_comm]
      apply add_one_le_exp

private theorem tile_cost (t : ℝ) (ht : 0<t) (P N : ℕ) :
    (∑ b : Fin N,cost t P b.val) ≤ 2/t := by
  unfold cost
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range P,1/(t*(2:ℝ)^r) := sum_le_sum fun r _ => degree_sum _ (by positivity) N
    _ = (∑ r ∈ range P,(1/2:ℝ)^r)/t := by
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro r _
      simp [mul_inv_rev, inv_pow]
    _ ≤ 2/t := by
      apply div_le_div_of_nonneg_right _ ht.le
      have h := geom_sum_mul_of_le_one (by norm_num : (1/2:ℝ)≤1) P
      nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) P]

/-- Finite colored partition bound, for an arbitrary reading order and output ring. -/
theorem upper {R : Type} [CommSemiring R] {T : Type} [Fintype T] {N n P : ℕ}
    (o : Fin n ≃ T × Fin N) (ok : Word n P → Prop) [DecidablePred ok]
    (F : Word n P → R)
    (budget : ∀ v,ok v → (∑ i,(1+(o i).2.val)*(v i).val) ≤ P)
    (t : ℝ) (ht : 0<t) :
    (minimum ok F : ℝ) ≤ exp (t*P+(Fintype.card T:ℝ)*(2/t)) := by
  classical
  let deg := fun i : Fin n => (o i).2.val
  let wt := fun (v : Word n P) => ∏ i,exp (-t*((deg i:ℝ)+1)*((v i).val:ℝ))
  have discount (v : Word n P) (hv : ok v) : exp (-(t*P))≤wt v := by
    unfold wt
    rw [← exp_sum]
    apply exp_le_exp.mpr
    have bound : (∑ i : Fin n,(1+(deg i:ℝ))*((v i).val:ℝ)) ≤ P := by exact_mod_cast budget v hv
    have h := mul_le_mul_of_nonneg_left bound ht.le
    rw [mul_sum] at h
    calc
      -(t*P) ≤ -(∑ i : Fin n,t*((1+(deg i:ℝ))*((v i).val:ℝ))) := neg_le_neg h
      _ = _ := by rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
  have count : (Fintype.card {v // ok v}:ℝ)*exp (-(t*P)) ≤ ∑ v,wt v := by
    rw [Fintype.card_subtype]
    calc
      _ = ∑ v ∈ univ.filter ok,exp (-(t*P)) := by simp
      _ ≤ ∑ v ∈ univ.filter ok,wt v := sum_le_sum fun v hv => discount v (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => by dsimp [wt]; positivity)
  have partition : (∑ v,wt v) ≤ exp ((Fintype.card T:ℝ)*(2/t)) := by
    unfold wt
    rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin P) => exp (-t*((deg i:ℝ)+1)*(j.val:ℝ)))]
    calc
      _ ≤ ∏ i : Fin n, exp (cost t P (deg i)) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => mode_factor t P _)
      _ = exp (∑ i : Fin n,cost t P (deg i)) := (exp_sum _ _).symm
      _ ≤ _ := by
        apply exp_le_exp.mpr
        change (∑ i,cost t P ((o i).2.val))≤_
        rw [o.sum_comp (fun z => cost t P z.2.val),Fintype.sum_prod_type]
        simp only [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (tile_cost _ ht _ _) (by positivity)
  have final := (mul_le_mul_iff_left₀ (exp_pos (t*P))).mpr (count.trans partition)
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one,←exp_add,add_comm] at final
  exact (show (minimum ok F:ℝ)≤Fintype.card {v // ok v} by exact_mod_cast diagonal ok F).trans final

end
end ElevenTwenty.NewtonWordBound
