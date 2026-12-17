import certificates.CountingRoot
import certificates.SATPortContraction
import certificates.PacketLoad

namespace ElevenTwenty.CountingSATWidth
open RootSizes RootBudget SourceCoefficientRing LeastRecurrence CompleteNewtonModes
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] Nat.pow ZMod exponent repeatExponent mass precision

structure Packed {a b : ℕ} (M : ℕ) : Prop where
  packets : M=Fintype.card (AmbientPackets.Names a b)*2^(a+1)
  symbols : ∀ side i j,M=64*Fintype.card {v : StockInstallation.Stock a b // PacketLoad.symbol side i v=j}

private theorem packed {C : Type} [Fintype C] {a b : ℕ} (p : StockInstallation.Placed C a b) :
    Packed (a:=a) (b:=b) (OriginalChildStatement.ports p) := by
  have eq := Fintype.card_congr (StockInstallation.allPairs p)
  rw [Fintype.card_prod,Fintype.card_bool] at eq
  have count : OriginalChildStatement.ports p=Fintype.card (StockInstallation.Stock a b) :=
    (Nat.mul_comm _ _).trans eq
  rw [count]
  exact ⟨PacketLoad.exact_packets _ _,PacketLoad.exact_load⟩

noncomputable def minimum {R : Type} [CommRing R] {f k t n : ℕ}
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (g : StrongRows.localRat →+* R)
    (a l P : ℕ) (o : Fin n ≃ Mode f k t) :=
  LeastRecurrence.minimum (fun v : Word n P => PhysicalArrayWidth.budget a (digits v ∘ o.symm)<P)
    (fun v => SourceRingSlice.includeConstant l P (SATPortContraction.valueAt s g (digits v ∘ o.symm)))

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
      Packed (a:=k+(t+8)+1) (b:=RootPairing.laneSize f k (t+8)) M ∧
      ∀ {n : ℕ} (o : Fin n ≃ Mode f k t),
      (2:ℝ)^((M:ℝ)/(35*2^85*(u:ℝ)^((11:ℝ)/20)))≤
        (minimum s (AdjoinRoot.of (integral g)) a 1
          (precision (Fintype.card (CNFSize.Declared s)+1) M u (2^a) a) o : ℝ) := by
  intro a k t f M
  obtain ⟨bounds,g,mon,deg,c,irr,s,stock,num,all⟩ := CountingRoot.installed hu
  have count : OriginalChildStatement.ports (RepairedRoot.installation s)=M := (CNFSize.padded s).symm.trans num
  refine ⟨bounds,g,mon,deg,c,irr,s,stock,num,?_,?_⟩
  · rw [←count]
    exact packed (RepairedRoot.installation s)
  intro n o
  have h := all o
  unfold minimum
  simp_rw [←SATPortContraction.all_entries]
  exact h

end ElevenTwenty.CountingSATWidth
#print axioms ElevenTwenty.CountingSATWidth.installed
