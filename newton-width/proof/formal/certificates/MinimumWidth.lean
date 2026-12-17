import certificates.PrecisionMinor

namespace ElevenTwenty.MinimumWidth

def HasWidth {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (d : ℕ) : Prop :=
  ∃ (B : Matrix (Fin m) (Fin d) R) (C : Matrix (Fin d) (Fin n) R), B*C=A

theorem width_exists {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : ∃ d, HasWidth A d :=
  ⟨m, 1, A, Matrix.one_mul A⟩

noncomputable def innerDimension {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : ℕ := by
  classical
  exact Nat.find (width_exists A)

theorem attained {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : HasWidth A (innerDimension A) := by
  classical
  exact Nat.find_spec (width_exists A)

theorem submatrix_hasWidth {R : Type*} [Semiring R] {m n r s d : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (rows : Fin r → Fin m) (cols : Fin s → Fin n)
    (h : HasWidth A d) : HasWidth (A.submatrix rows cols) d := by
  obtain ⟨B,C,rfl⟩ := h
  refine ⟨B.submatrix rows id,C.submatrix id cols,?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply]

/-- A certified residue minor of any flattening bounds its actual minimum
factorization dimension over the finite-precision coefficient ring. -/
theorem weighted_minor_le_innerDimension {R k : Type*} [CommRing R] [IsDomain R]
    [Field k] (res : R →+* k) (p : R) (hp : p ≠ 0) (hres : res p=0)
    (P m n s : ℕ) (A : Matrix (Fin m) (Fin n) (R ⧸ Ideal.span ({p^P} : Set R)))
    (rows : Fin s → Fin m) (cols : Fin s → Fin n) (l r : Fin s → ℕ)
    (budget : ∀ i j, l i+r j<P) (U : Matrix (Fin s) (Fin s) R)
    (unitMinor : (U.map res).det ≠ 0)
    (entries : ∀ i j, A (rows i) (cols j)=Ideal.Quotient.mk _ (p^(l i+r j)*U i j)) :
    s ≤ innerDimension A := by
  obtain ⟨B,C,h⟩ := submatrix_hasWidth A rows cols (attained A)
  apply ElevenTwenty.PrecisionMinor.quotient_factor_lower res p hp hres P s (innerDimension A)
    l r budget U unitMinor B C
  intro i j
  rw [h]
  exact entries i j

end ElevenTwenty.MinimumWidth
#print axioms ElevenTwenty.MinimumWidth.weighted_minor_le_innerDimension
