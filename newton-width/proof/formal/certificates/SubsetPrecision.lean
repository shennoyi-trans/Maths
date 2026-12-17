import certificates.MinimumWidth

namespace ElevenTwenty.SubsetPrecision
open MinimumWidth
open scoped Classical

noncomputable def flatten {R : Type} [CommRing R] {b : ℕ}
    (P : ℕ) (A : Matrix (Finset (Fin b)) (Finset (Fin b)) R) :=
  let e := (Fintype.equivFin (Finset (Fin b))).symm
  (A.submatrix e e).map (Ideal.Quotient.mk (Ideal.span ({(2:R)^P} : Set R)))

theorem lower {R F : Type} [CommRing R] [IsDomain R] [Field F] (res : R →+* F)
    (hp : (2:R)≠0) (hz : res 2=0) {b r : ℕ} (P : ℕ)
    (A : Matrix (Finset (Fin b)) (Finset (Fin b)) R)
    (l h : Fin r ↪ Fin b) (lc rc : Finset (Fin r) → ℕ)
    (L : Matrix (Finset (Fin r)) (Finset (Fin r)) R) (det : (L.map res).det≠0)
    (budget : ∀ x y,lc x+rc y<P)
    (entry : ∀ x y,A (x.map l) (y.map h)=(2:R)^(lc x+rc y)*L x y) :
    2^r ≤ innerDimension (flatten P A) := by
  let e := (Fintype.equivFin (Finset (Fin r))).symm
  let big := Fintype.equivFin (Finset (Fin b))
  rw [←show Fintype.card (Finset (Fin r))=2^r by simp]
  apply weighted_minor_le_innerDimension res (2:R) hp hz P _ _ _ (flatten P A)
    (fun i => big ((e i).map l)) (fun i => big ((e i).map h))
    (fun i => lc (e i)) (fun i => rc (e i))
    (fun i j => budget (e i) (e j)) (L.submatrix e e)
  · change ((L.map res).submatrix e e).det≠0
    rwa [Matrix.det_submatrix_equiv_self]
  · intro i j
    change Ideal.Quotient.mk _ (A (big.symm (big ((e i).map l))) (big.symm (big ((e j).map h))))=_
    simp only [Equiv.symm_apply_apply]
    exact congrArg (Ideal.Quotient.mk _) (entry (e i) (e j))

end ElevenTwenty.SubsetPrecision
#print axioms ElevenTwenty.SubsetPrecision.lower
