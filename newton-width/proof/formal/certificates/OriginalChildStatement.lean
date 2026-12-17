import certificates.PhysicalChildArray
import certificates.LeastRecurrence
import certificates.RootCNF
import certificates.RootCallRegime

namespace ElevenTwenty.OriginalChildStatement
open RootSizes RootBudget SourceCoefficientRing CompleteNewtonModes
open scoped Classical

noncomputable def ports {C : Type} [Fintype C] {a b : ℕ} (grid : StockInstallation.Placed C a b) :=
  2*Fintype.card (C ⊕ StockInstallation.Added grid)

/-- Independent statement in terms of a machine's values on feasible words.
    The residue degree is the prescribed 4 ceil(log₂ M). -/
def Statement : Prop := ∀ (u l p : ℕ),2^72≤u → 0<l → 0<p →
  let a := 2*u
  let k := exponent a u
  let t := a-k-10
  let f := repeatExponent a k
  let M := mass a f k
  let P := precision p M u (2^a) a
  RootCallRegime.Bounds u a (logBudget a) M ∧
  ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=4*logBudget a ∧
    (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧ Irreducible (binary g) ∧
  ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t,
    ports (RepairedRoot.installation s)=M ∧
    (∀ z w,SATRootIncidence.owner s z=SATRootIncidence.owner s w → z.2.1=w.2.1) ∧
    (∀ c : RootCNF.Clause s,Function.Injective (RootCNF.variableOf s c)) ∧
    (∀ z,SATRootIncidence.clause s (SATRootIncidence.owner s
      (SATRootIncidence.mate (RepairedRoot.installation s) z))= !(SATRootIncidence.clause s (SATRootIncidence.owner s z))) ∧
    ∀ {n d : ℕ} (order : Fin n ≃ Mode f k t)
      (A : OrderedRecurrence.Machine (TruncatedWidth.FiniteAux (AdjoinRoot (integral g)) l P 2) n d),
      (∀ v : LeastRecurrence.Word n P,
        (∑ z : Mode f k t,AmbientSquarefree.wgt a z * (v (order.symm z)).val)<P →
        OrderedRecurrence.evaluate A (LeastRecurrence.digits v)=
          SourceRingSlice.includeConstant l P (PhysicalChildArray.array s (AdjoinRoot.of (integral g))
            (fun z => (v (order.symm z)).val))) →
      (2:ℝ)^((M:ℝ)/(35*2^85*(u:ℝ)^((11:ℝ)/20)))≤(d:ℝ)

end ElevenTwenty.OriginalChildStatement
