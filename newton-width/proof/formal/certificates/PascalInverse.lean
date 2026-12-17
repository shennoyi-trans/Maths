import certificates.NewtonIncidenceRank
import Mathlib.Data.Nat.Choose.Sum

namespace ElevenTwenty.PascalInverse
open NewtonIncidenceRank SignWick Finset
open scoped Classical

private theorem count (n i j : ℕ) (hi : i<n) (hj : j<n) :
    (∑ k ∈ range n,i.choose k*k.choose j)=i.choose j*2^(i-j) := by
  let F (k : ℕ) := i.choose k*k.choose j
  have below : (∑ k ∈ range j,F k)=0 := sum_eq_zero (fun k hk => by
    simp [F,Nat.choose_eq_zero_of_lt (mem_range.mp hk)])
  have split : (∑ k ∈ range n,F k)=∑ k ∈ range (n-j),F (j+k) := by
    have h := sum_range_add F j (n-j)
    rwa [show j+(n-j)=n by omega,below,zero_add] at h
  change (∑ k ∈ range n,F k)=_
  rw [split]
  have step (k : ℕ) : F (j+k)=i.choose j*(i-j).choose k := by
    simpa only [F,Nat.add_sub_cancel_left] using Nat.choose_mul (n:=i) (s:=j) (k:=j+k) (Nat.le_add_right _ _)
  simp only [step,←mul_sum]
  by_cases ji : i<j
  · simp [Nat.choose_eq_zero_of_lt ji]
  · have h : i-j+1≤n-j := by omega
    have extend := sum_subset (range_mono h) (f:=fun k => (i-j).choose k) (fun k _ hk =>
      Nat.choose_eq_zero_of_lt (by simp only [mem_range,not_lt] at hk; omega))
    rw [←extend,Nat.sum_range_choose]

theorem involution (n : ℕ) : pascal n*pascal n=1 := by
  ext i j
  have h := congrArg (fun a : ℕ => (a:Bit)) (count n i.val j.val i.isLt j.isLt)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at h
  rw [Matrix.mul_apply]
  change (∑ k : Fin n,(i.val.choose k.val:Bit)*(k.val.choose j.val:Bit))=_
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (i.val.choose k:Bit)*(k.choose j.val:Bit)),h,
    show ((2:ℕ):Bit)=0 by decide]
  by_cases eq : i=j
  · subst j; simp
  · rw [Matrix.one_apply_ne eq]
    by_cases lt : i.val<j.val
    · simp [Nat.choose_eq_zero_of_lt lt]
    · have nz : i.val-j.val≠0 := by
        have ne : i.val≠j.val := fun h => eq (Fin.ext h)
        omega
      rw [zero_pow nz,mul_zero]

theorem twice (n : ℕ) (a : Fin n → Bit) : (pascal n).mulVec ((pascal n).mulVec a)=a := by
  rw [Matrix.mulVec_mulVec,involution,Matrix.one_mulVec]

end ElevenTwenty.PascalInverse
#print axioms ElevenTwenty.PascalInverse.involution
#print axioms ElevenTwenty.PascalInverse.twice
