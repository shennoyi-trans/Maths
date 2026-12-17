import certificates.PhysicalArrayWidth
import certificates.PacketExpansion
import certificates.RootCNF
import certificates.SignedClauseRead

namespace ElevenTwenty.LegalFamily
open RootBudget RootSizes SourceCoefficientRing CompleteNewtonModes PacketColumns
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow exponent repeatExponent mass precision PhysicalArrayWidth.dimension

/-- The mass is counted from the installed Eq2 columns. Each signed clause
    uses distinct variables, and ports on a common node share its full label. -/
structure Inventory {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (m : ℕ) : Prop where
  ends : RepairedRoot.Exact f k (t+8) (RepairedRoot.installation s)
  mass_eq : mass (k+(t+8)+2) f k=m
  labels : ∀ z w,SATRootIncidence.owner s z=SATRootIncidence.owner s w → z.2.1=w.2.1
  literals : ∀ c : RootCNF.Clause s,Function.Injective (RootCNF.variableOf s c)
  sides : ∀ z,SATRootIncidence.clause s (SATRootIncidence.owner s (SATRootIncidence.mate (RepairedRoot.installation s) z))=
    !(SATRootIncidence.clause s (SATRootIncidence.owner s z))

def Claim : Prop := ∀ (u e l p : ℕ),26≤u → e≠0 → l≠0 →
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let m := mass a f k
    let P := precision p m u (2^a) a
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=e ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧ Irreducible (binary g) ∧
    ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t, Inventory s m ∧
      ∀ {n : ℕ} (order : Fin n ≃ Mode f k t),
      (2:ℝ)^((m:ℝ)/((35*(2:ℝ)^85)*(u:ℝ)^((11:ℝ)/20)))≤
        (PhysicalArrayWidth.dimension s (AdjoinRoot.of (integral g)) a l P order : ℝ)

theorem installed : Claim := by
  intro u e l p hu he hl a k t f m P
  obtain ⟨g,mon,deg,coeff,irr,s,all⟩ := PhysicalArrayWidth.installed hu he hl p
  refine ⟨g,mon,deg,coeff,irr,s,⟨RepairedRoot.count s,?_,RootCNF.shared_label s,RootCNF.distinct s,SATRootIncidence.incidence s⟩,?_⟩
  · have win := (AdmissibleRoot.window hu).2
    change k+(t+8)=a-2 at win
    have ha : 2≤a := by dsimp [a]; omega
    exact congrArg (fun z => mass z f k) (show k+(t+8)+2=a by omega)
  · intro n order
    have h := all order
    unfold SquarefreeWidth.threshold at h
    rwa [show (2:ℝ)^44*2048*(ratio:ℝ)=35*2^85 by norm_num [ratio]] at h

end ElevenTwenty.LegalFamily
#print axioms ElevenTwenty.LegalFamily.installed
