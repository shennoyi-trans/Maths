import certificates.CNFSize
import certificates.PrecisionMonotone
import certificates.LegalFamily

namespace ElevenTwenty.CountingRoot
open RootSizes RootBudget SourceCoefficientRing CompleteNewtonModes
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] exponent repeatExponent ZMod Nat.pow

/-- The CNF may be used with the counting reduction's own s=nVariables+nClauses,
    auxiliary length one and input precision nVariables+1. -/
theorem installed {u : ℕ} (hu : 2^72≤u) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    RootCallRegime.Bounds u a (logBudget a) M ∧
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=4*logBudget a ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧
    Irreducible (binary g) ∧ ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t,
    LegalFamily.Inventory s M ∧
    (Fintype.card (CNFSize.Declared s)+Fintype.card (RootCNF.Clause s)=M) ∧
    ∀ {n : ℕ} (order : Fin n ≃ Mode f k t),
    (2:ℝ)^((M:ℝ)/(35*2^85*(u:ℝ)^((11:ℝ)/20)))≤
      (PhysicalArrayWidth.dimension s (AdjoinRoot.of (integral g)) a 1
        (precision (Fintype.card (CNFSize.Declared s)+1) M u (2^a) a) order : ℝ) := by
  intro a k t f M
  obtain ⟨g,mon,deg,coeff,irr,s,stock,all⟩ :=
    LegalFamily.installed u (4*logBudget a) 1 1 (by omega) (by unfold logBudget; omega) (by decide)
  have counted : OriginalChildStatement.ports (RepairedRoot.installation s)=M := by
    have eq := stock.mass_eq
    unfold mass at eq
    change _=mass a f k
    unfold mass
    exact stock.ends.trans eq
  refine ⟨RootCallRegime.schedule hu k,g,mon,deg,coeff,irr,s,stock,(CNFSize.padded s).trans counted,?_⟩
  intro n order
  have high : precision 1 M u (2^a) a ≤ precision (Fintype.card (CNFSize.Declared s)+1) M u (2^a) a := by
    unfold precision
    omega
  exact (all order).trans (Nat.cast_le.mpr (PrecisionMonotone.dimension s _ a 1 order high))

end ElevenTwenty.CountingRoot
#print axioms ElevenTwenty.CountingRoot.installed
