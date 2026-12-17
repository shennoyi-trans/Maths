import certificates.MinimumWidth
import Mathlib.RingTheory.Polynomial.Quotient

namespace ElevenTwenty.TruncatedWidth
open ElevenTwenty.MinimumWidth
open Polynomial

variable {R : Type*} [CommRing R]
abbrev Auxiliary (R : Type*) [CommRing R] (l : ℕ) :=
  R[X] ⧸ Ideal.span ({(X:R[X])^l} : Set R[X])

noncomputable def constAux (l : ℕ) : R →+* Auxiliary R l := (Ideal.Quotient.mk _).comp C

noncomputable def atZero (l : ℕ) (hl : l ≠ 0) : Auxiliary R l →+* R :=
  Ideal.Quotient.lift _ (evalRingHom 0) (by
    intro x hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨y,rfl⟩
    simp [hl])

abbrev FiniteAux (R : Type*) [CommRing R] (l P : ℕ) (p : R) :=
  (Auxiliary R l) ⧸ Ideal.span ({(constAux l p)^P} : Set (Auxiliary R l))

/-- V=0 on the source's doubly truncated coefficient ring, including
the reduction modulo the very same power of the precision prime. -/
noncomputable def specialize (l P : ℕ) (p : R) (hl : l ≠ 0) :
    FiniteAux R l P p →+* R ⧸ Ideal.span ({p^P} : Set R) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (atZero l hl)) (by
    intro x hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨y,rfl⟩
    rw [map_mul]
    suffices h : ((Ideal.Quotient.mk (Ideal.span ({p^P} : Set R))).comp (atZero l hl))
        ((constAux l p)^P)=0 by rw [h,zero_mul]
    change Ideal.Quotient.mk _ ((atZero l hl) ((constAux l p)^P))=0
    rw [map_pow]
    change Ideal.Quotient.mk _ ((Polynomial.eval 0 (C p))^P)=0
    rw [eval_C]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _)))

theorem mapped_minimum_le {S : Type*} [CommRing S] (f : R →+* S)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    innerDimension (A.map f) ≤ innerDimension A := by
  classical
  obtain ⟨B,C,eq⟩ := attained A
  apply Nat.find_min' (width_exists (A.map f))
  refine ⟨B.map f,C.map f,?_⟩
  exact Matrix.map_mul.symm.trans (congrArg (fun X => Matrix.map X f) eq)

set_option maxHeartbeats 2000000 in
/-- The certified weighted minor can be identified after V=0, while the
minimum representation dimension is measured over the full original ring. -/
theorem original_width [IsDomain R] {k : Type*} [Field k] (res : R →+* k)
    (p : R) (hp : p≠0) (hres : res p=0) (l P m n s : ℕ) (hl : l≠0)
    (A : Matrix (Fin m) (Fin n) (FiniteAux R l P p)) (rows : Fin s → Fin m)
    (cols : Fin s → Fin n) (left right : Fin s → ℕ) (budget : ∀ i j, left i+right j<P)
    (U : Matrix (Fin s) (Fin s) R) (unit : (U.map res).det ≠ 0)
    (entries : ∀ i j, specialize l P p hl (A (rows i) (cols j)) =
      Ideal.Quotient.mk _ (p^(left i+right j)*U i j)) : s ≤ innerDimension A := by
  let φ := specialize l P p hl
  calc
    s ≤ innerDimension (A.map φ) :=
      weighted_minor_le_innerDimension res p hp hres P m n s (A.map φ)
        rows cols left right budget U unit entries
    _ ≤ innerDimension A := mapped_minimum_le φ A

end ElevenTwenty.TruncatedWidth
#print axioms ElevenTwenty.TruncatedWidth.original_width
