import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ElevenTwenty.InventoryTypes
open Real Finset
open scoped Classical

private noncomputable def factor (b k : ℕ) : ℝ := (b:ℝ)^k/k.factorial

private theorem step (b k : ℕ) :
    factor b (k+1)*((k:ℝ)+1)=factor b k*b := by
  have pos : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  simp only [factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

private theorem peak (b k : ℕ) : factor b k ≤ factor b b := by
  have pos (i : ℕ) : 0≤factor b i := by unfold factor; positivity
  rcases le_total k b with lo|hi
  · have go (i : ℕ) (lb : k ≤ i) (ub : i ≤ b) : factor b k ≤ factor b i := by
      induction i,lb using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih =>
        apply (ih (by omega)).trans
        apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)) _ (by positivity)
        rw [step]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ub) (pos i)
    exact go b lo le_rfl
  · apply antitoneOn_nat_Ici_of_succ_le (f:=factor b) (k:=b) _ (show b≤b from le_rfl) hi hi
    intro i lb
    apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)) _ (by positivity)
    rw [step]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le lb) (pos i)

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def count (n : S → ℕ) := ∑ i,n i
noncomputable def orbit (n : S → ℕ) := Nat.multinomial univ n
private noncomputable def term (n k : S → ℕ) : ℝ := orbit k * ∏ i,(n i:ℝ)^k i

omit [DecidableEq S] in
private theorem mass (n k : S → ℕ) : term n k=(count k).factorial*∏ i,factor (n i) (k i) := by
  unfold term count factor orbit
  rw [prod_div_distrib]
  have h := Nat.multinomial_spec univ k
  have h' : (∏ i,((k i).factorial:ℝ)) * (Nat.multinomial univ k:ℝ) =
      ((∑ i,k i).factorial:ℝ) := by exact_mod_cast h
  have pos : 0<(∏ i,((k i).factorial:ℝ)) := prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos _)
  field_simp
  rw [← h']
  ring

private theorem type_card (N : ℕ) (o : S) :
    (piAntidiag (univ:Finset S) N).card ≤ (N+1)^(Fintype.card S-1) := by
  classical
  let T := piAntidiag (univ:Finset S) N
  let R := (univ:Finset S).erase o
  have tot (k : ↥T) : (∑ i,k.val i)=N := (mem_piAntidiag.mp k.property).1
  let project (k : ↥T) (i : ↥R) : Fin (N+1) := ⟨k.val i,by
    have le := single_le_sum (f:=k.val) (fun j _ => Nat.zero_le _) (mem_univ (i:S))
    rw [tot k] at le
    omega⟩
  have inj : Function.Injective project := by
    intro a b eq
    have outside (i : S) (h : i∈R) : a.val i=b.val i := congrArg Fin.val (congrFun eq ⟨i,h⟩)
    have rest := sum_congr rfl outside
    have first := sum_erase_add univ a.val (mem_univ o)
    have second := sum_erase_add univ b.val (mem_univ o)
    apply Subtype.ext
    funext i
    by_cases hi : i=o
    · subst i
      change (∑ i ∈ univ.erase o,a.val i)=(∑ i ∈ univ.erase o,b.val i) at rest
      rw [tot a] at first
      rw [tot b] at second
      omega
    · exact outside i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have bound := Fintype.card_le_of_injective project inj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,R,card_erase_of_mem (mem_univ o),
    card_univ,T] using bound

/-- Two-sided method-of-types bound, including empty cells, with exactly |S|-1 overhead coordinates. -/
theorem sandwich (n : S → ℕ) (o : S) :
    orbit n*(∏ i,(n i:ℝ)^n i)≤(count n:ℝ)^count n ∧
    (count n:ℝ)^count n≤((count n+1:ℕ):ℝ)^(Fintype.card S-1) * (orbit n*∏ i,(n i:ℝ)^n i) := by
  classical
  let N := count n
  let T := piAntidiag (univ:Finset S) N
  have inSet : n∈T := mem_piAntidiag.mpr ⟨rfl,fun _ _ => mem_univ _⟩
  have allpos (k : S → ℕ) : 0≤term n k := by unfold term; positivity
  have sum : (N:ℝ)^N=∑ k ∈ T,term n k := by
    have v := sum_pow_eq_sum_piAntidiag univ (fun i => (n i:ℝ)) N
    simpa only [N,count,Nat.cast_sum,T,term,orbit] using v
  change term n n≤_ ∧ _≤_*term n n
  rw [sum]
  constructor
  · exact single_le_sum (fun k _ => allpos k) inSet
  · have bound (k : S → ℕ) (hk : k∈T) : term n k≤term n n := by
      have eq : count k=count n := (mem_piAntidiag.mp hk).1
      rw [mass,mass,eq]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun i _ => by unfold factor; positivity) (fun i _ => peak _ _)) (Nat.cast_nonneg _)
    have le := sum_le_sum bound
    simp only [sum_const,nsmul_eq_mul] at le
    exact le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast type_card N o) (allpos n))

end ElevenTwenty.InventoryTypes
#print axioms ElevenTwenty.InventoryTypes.sandwich
