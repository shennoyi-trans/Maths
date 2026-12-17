import certificates.CauchyReference
import Mathlib.Algebra.Group.ForwardDiff

namespace ElevenTwenty.CrossingNewton
open Finset Function
open scoped fwdDiff

/-- On a crossing tile the denominator is odd and drops by two per slot. -/
def den (h : ℤ) (j : ℕ) : ℚ := ((2*(h-(j:ℤ))+1 : ℤ) : ℚ)
theorem nonzero (h : ℤ) (j : ℕ) : den h j≠0 := by
  have hz : (2*(h-(j:ℤ))+1 : ℤ)≠0 := by omega
  unfold den
  exact_mod_cast hz

def product (h : ℤ) (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => product h j n*den h (j+n)

private theorem back (h : ℤ) (j n : ℕ) : product h j (n+1)=product h j n*den h (j+n) := rfl

private theorem front (h : ℤ) (j n : ℕ) : product h j (n+1)=product h (j+1) n*den h j := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [back h j (n+1),ih,back h (j+1) n,show j+(n+1)=j+1+n by omega]; ring

theorem product_ne (h : ℤ) (j n : ℕ) : product h j n≠0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (nonzero _ _)

noncomputable def kernel (A : ℚ) (h : ℤ) (j : ℕ) := A / den h j

theorem difference (A : ℚ) (h : ℤ) (b j : ℕ) :
    (fwdDiff 1)^[b] (kernel A h) j * product h j (b+1)=A*2^b*b.factorial := by
  induction b generalizing j with
  | zero => simp [product,kernel,nonzero]
  | succ b ih =>
    rw [Function.iterate_succ_apply',fwdDiff,sub_mul]
    rw [front h j (b+1),←mul_assoc,ih,←front h j (b+1)]
    rw [back h j (b+1),←mul_assoc,ih]
    simp only [den,pow_succ,Nat.factorial_succ]
    push_cast; ring

noncomputable def coefficient (A : ℚ) (h : ℤ) (b : ℕ) :=
  A*2^b*b.factorial/product h 0 (b+1)

/-- Finite expansion on the actual Boolean source bits' binomial modes. -/
theorem expand (A : ℚ) (h : ℤ) (j : ℕ) :
    kernel A h j=∑ b ∈ range (j+1),(j.choose b : ℚ)*coefficient A h b := by
  have d (b : ℕ) : (fwdDiff 1)^[b] (kernel A h) 0=coefficient A h b :=
    (eq_div_iff (product_ne _ _ _)).mpr (difference A h b 0)
  simpa only [nsmul_eq_mul,Nat.cast_ofNat,mul_one,zero_add,d,Nat.cast_id] using
    shift_eq_sum_fwdDiff_iter (1:ℕ) (kernel A h) j 0

end ElevenTwenty.CrossingNewton
#print axioms ElevenTwenty.CrossingNewton.difference
#print axioms ElevenTwenty.CrossingNewton.expand
