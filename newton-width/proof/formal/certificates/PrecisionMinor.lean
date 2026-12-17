import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ElevenTwenty.PrecisionMinor

/-- Every quotient-ring factorization of an independently row- and
column-weighted residue-nonsingular minor has inner dimension at least n.
The proof works over the given domain and lifts both factors. -/
theorem quotient_factor_lower {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (res : R →+* k) (p : R) (hp : p ≠ 0) (hres : res p = 0)
    (P n d : ℕ) (l r : Fin n → ℕ) (budget : ∀ i j, l i + r j < P)
    (U : Matrix (Fin n) (Fin n) R) (unitMinor : (U.map res).det ≠ 0)
    (B : Matrix (Fin n) (Fin d) (R ⧸ Ideal.span ({p^P} : Set R)))
    (C : Matrix (Fin d) (Fin n) (R ⧸ Ideal.span ({p^P} : Set R)))
    (fac : ∀ i j, (B*C) i j =
      Ideal.Quotient.mk _ (p^(l i + r j)*U i j)) : n ≤ d := by
  classical
  let I := Ideal.span ({p^P} : Set R)
  let q := Ideal.Quotient.mk I
  choose b hb using (fun i j => Ideal.Quotient.mk_surjective (I := I) (B i j))
  choose c hc using (fun i j => Ideal.Quotient.mk_surjective (I := I) (C i j))
  let L : Matrix (Fin n) (Fin d) R := b
  let H : Matrix (Fin d) (Fin n) R := c
  have reduce (i j : Fin n) : q ((L*H) i j) = (B*C) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j' _
    change q (b i j' * c j' j) = B i j' * C j' j
    rw [map_mul, show q (b i j') = B i j' from hb i j', show q (c j' j) = C j' j from hc j' j]
  have divs (i j : Fin n) : p^P ∣ (L*H) i j - p^(l i+r j)*U i j := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change q ((L*H) i j - p^(l i+r j)*U i j) = 0
    rw [map_sub, reduce, fac, sub_eq_zero]
  choose E hE using divs
  let V : Matrix (Fin n) (Fin n) R := fun i j =>
    U i j + p^(P-(l i+r j)) * E i j
  have redV : V.map res = U.map res := by
    ext i j
    have h : P-(l i+r j) ≠ 0 := by have := budget i j; omega
    change res (U i j + p^(P-(l i+r j))*E i j) = res (U i j)
    rw [map_add, map_mul, map_pow, hres, zero_pow h, zero_mul, add_zero]
  have detV : V.det ≠ 0 := by
    intro h
    apply unitMinor
    rw [← redV]
    change (res.mapMatrix V).det = 0
    rw [← res.map_det, h, map_zero]
  have eqn : L*H = Matrix.diagonal (fun i => p^(l i)) * V *
      Matrix.diagonal (fun j => p^(r j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have e := hE i j
    have exp_eq : p^(l i+r j) * p^(P-(l i+r j)) = p^P := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt (budget i j))]
    change (L*H) i j = p^(l i)*(U i j+p^(P-(l i+r j))*E i j)*p^(r j)
    calc
      _ = p^(l i+r j)*U i j + p^P*E i j := by linear_combination e
      _ = _ := by rw [← exp_eq, pow_add]; ring
  have detProd : (L*H).det ≠ 0 := by
    rw [eqn, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hp)) detV)
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hp))
  have rankN := Matrix.rank_of_det_ne_zero detProd
  simpa using rankN.symm.le.trans ((Matrix.rank_mul_le_left L H).trans L.rank_le_width)

end ElevenTwenty.PrecisionMinor

#print axioms ElevenTwenty.PrecisionMinor.quotient_factor_lower
