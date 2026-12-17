import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace ElevenTwenty.RootBudget

def weight (a b : ℕ) := a+1+2*b+padicValNat 2 (2*b).factorial

theorem weight_le (a b : ℕ) : weight a b ≤ a+1+4*b := by
  have h := sub_one_mul_padicValNat_factorial (p:=2) (2*b)
  simp only [Nat.reduceSub,one_mul] at h
  unfold weight
  omega

/-- The actual sum of all even-mode weights on the selected packets. -/
theorem weights {P : Type} [Fintype P] (a K : ℕ) :
    (∑ i : P × Fin K,weight a i.2.val) ≤ (Fintype.card P*K)*(a+1+4*K) := by
  calc
    _ ≤ ∑ _i : P × Fin K,(a+1+4*K) := by
      apply Finset.sum_le_sum
      intro i _
      exact (weight_le a i.2.val).trans (by have := i.2.isLt; omega)
    _ = _ := by simp

def precision (p M u D a : ℕ) := p+8*((3*M+u-1)/u)*D+8*M*(a+1)

/-- The strict bound applies simultaneously to every row/column pair of a
    squarefree minor since their disjoint selections use at most all modes. -/
theorem strict {M m K u D a p Z : ℕ} (uPos : 0<u) (dPos : 0<D) (mPos : 0<M)
    (normalize : Z≤M) (tile : K≤D) (density : m*D≤M*K) (stride : K*K*u≤D*D) :
    Z+m*(a+1+4*K)<precision p M u D a := by
  have hm : m≤M := Nat.le_of_mul_le_mul_right (density.trans (Nat.mul_le_mul_left M tile)) dPos
  have bulk : m*K*u≤M*D := by
    refine Nat.le_of_mul_le_mul_right ?_ dPos
    calc
      m*K*u*D = (m*D)*(K*u) := by ring
      _ ≤ (M*K)*(K*u) := Nat.mul_le_mul_right _ density
      _ = M*(K*K*u) := by ring
      _ ≤ M*(D*D) := Nat.mul_le_mul_left _ stride
      _ = M*D*D := by ring
  let q := (3*M+u-1)/u
  have qbound : M≤q*u := by
    have h := Nat.div_add_mod (3*M+u-1) u
    have h' := Nat.mod_lt (3*M+u-1) uPos
    change M≤(3*M+u-1)/u*u
    rw [Nat.mul_comm]
    omega
  have bound : m*K≤q*D := Nat.le_of_mul_le_mul_right (calc
    m*K*u ≤ M*D := bulk
    _ ≤ (q*u)*D := Nat.mul_le_mul_right _ qbound
    _ = q*D*u := by ring) uPos
  have small := Nat.mul_le_mul_right (a+1) hm
  have pos : 0<M*(a+1) := Nat.mul_pos mPos (by omega)
  change Z+m*(a+1+4*K)<p+8*q*D+8*M*(a+1)
  rw [Nat.mul_add,show m*(4*K)=4*(m*K) by ring,show 8*q*D=8*(q*D) by ring,
    show 8*M*(a+1)=8*(M*(a+1)) by ring]
  have enough : M≤M*(a+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end ElevenTwenty.RootBudget
#print axioms ElevenTwenty.RootBudget.weights
#print axioms ElevenTwenty.RootBudget.strict
