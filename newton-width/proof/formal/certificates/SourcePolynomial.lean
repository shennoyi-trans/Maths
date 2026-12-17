import certificates.SourceCoefficientRing
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

namespace ElevenTwenty.SourcePolynomial
open Polynomial SourceCoefficientRing

private noncomputable def lift (g : (ZMod 2)[X]) : ℤ[X] :=
  ∑ i ∈ g.support,monomial i 1

private theorem coeff (g : (ZMod 2)[X]) (n : ℕ) :
    (lift g).coeff n=if n∈g.support then 1 else 0 := by
  classical
  simp [lift,finsetSum_coeff,coeff_monomial]

private theorem recover (g : (ZMod 2)[X]) : binary (lift g)=g := by
  ext n
  rw [binary,coeff_map,coeff]
  by_cases h : g.coeff n=0
  · simp [mem_support_iff,h]
  · have one : ∀ i : ZMod 2,i≠0 → i=1 := by decide
    simp [mem_support_iff,one _ h]

/-- The source polynomial may be chosen at every required positive degree
    with all its integer coefficients in the specified two-element alphabet. -/
theorem exists_at_degree (e : ℕ) (he : e≠0) :
    ∃ f : ℤ[X],f.Monic ∧ f.natDegree=e ∧ (∀ n,f.coeff n=0 ∨ f.coeff n=1) ∧
      Irreducible (binary f) := by
  let K := GaloisField 2 e
  obtain ⟨α,gen⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) K
  let g := minpoly (ZMod 2) α
  have mon : g.Monic := minpoly.monic (IsIntegral.of_finite _ _)
  have irr : Irreducible g := minpoly.irreducible (IsIntegral.of_finite _ _)
  have deg : g.natDegree=e := ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) α).mp gen).trans
    (GaloisField.finrank 2 he)
  have supp : (lift g).support=g.support := by ext n; simp [mem_support_iff,coeff]
  have same : (lift g).natDegree=g.natDegree := by unfold natDegree degree; rw [supp]
  have top : g.natDegree∈g.support := mem_support_iff.mpr (by rw [←leadingCoeff,mon]; exact one_ne_zero)
  refine ⟨lift g,?_,same.trans deg,?_,by rwa [recover]⟩
  · change (lift g).coeff (lift g).natDegree=1
    simp [same,coeff,top]
  · intro n
    rw [coeff]
    split <;> simp

end ElevenTwenty.SourcePolynomial
#print axioms ElevenTwenty.SourcePolynomial.exists_at_degree
