import certificates.MatchedAssignments
import certificates.WeakExpansion
import certificates.SignWick

namespace ElevenTwenty.UnaryCompletion
open MatchedAssignments SignWick
open scoped Classical

variable {C P C' P' H U S : Type} [CommRing S] [Fintype C] [Fintype C']
  [Fintype P] [Fintype P'] [Fintype U] [Fintype H]

omit [Fintype H] [Fintype P] [Fintype P'] [Fintype C] [Fintype C'] in
theorem unary (bias : U → S) :
    (∑ y : U → Bool,∏ i,WeakExpansion.channel (y i) (bias i))=1 := by
  rw [← Fintype.prod_sum (fun i (b : Bool) => WeakExpansion.channel b (bias i))]
  simp [WeakExpansion.channel]

variable (e : C × Bool ≃ P) (f : C' × Bool ≃ P')
  (fixed : (C → Bit) → H → S) (bias : (P ⊕ P' → Bit) → H → U → S)

/-- The exterior endpoints are paired by f. Each unary row can read all
    physical endpoints and all fixed row states in its channel argument. -/
noncomputable def raw : S :=
  ∑ x : Consistent (complete e f) Bit,∑ h : H,∑ y : U → Bool,
    fixed (fun c => x.val (.inl (e (c,false)))) h *
    ∏ i,WeakExpansion.channel (y i) (bias x.val h i)

theorem eliminate :
    raw e f fixed bias = (2:S)^Fintype.card C' * ∑ a : C → Bit,∑ h : H,fixed a h := by
  unfold raw
  simp_rw [← Finset.mul_sum,unary,mul_one]
  let E := (Equiv.sumArrowEquivProdArrow C C' Bit).symm.trans (assignment (X:=Bit) (complete e f))
  rw [← E.sum_comp (fun x => ∑ h : H,fixed (fun c => x.val (.inl (e (c,false)))) h)]
  have input (a : (C → Bit) × (C' → Bit)) (c : C) :
      (E a).val (.inl (e (c,false)))=a.1 c := by
    change ((Equiv.sumArrowEquivProdArrow C C' Bit).symm a)
      (((complete e f).symm (.inl (e (c,false)))).1)=_
    rw [show (complete e f).symm (.inl (e (c,false)))=(.inl c,false) from
      (complete e f).symm_apply_apply (.inl c,false)]
    rfl
  simp_rw [input]
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [ZMod.card,nsmul_eq_mul]

end ElevenTwenty.UnaryCompletion
#print axioms ElevenTwenty.UnaryCompletion.eliminate
