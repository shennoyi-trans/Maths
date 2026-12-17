import certificates.GroupedCoefficient
import certificates.SourceRingSlice

namespace ElevenTwenty.PacketSliceWidth
open PacketColumns RepairedRoot CoreStockLabels RootSizes RootBudget MinimumWidth
open GroupedCoefficient SignWick OrderedPhysicalMoment SourceRingSlice SourceCoefficientRing
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow

variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
abbrev Incoming (T R : Type) := (Columns s → Bit) → Rows (f:=f) (k:=k) (t:=t) →
  Ports (f:=f) (k:=k) (t:=t) → T → R
abbrev UnaryIncoming (U T R : Type) := (PhysicalStock.Ends (t:=t) (RepairedRank.placed s)
  (win (f:=f) (k:=k) (t:=t) RepairedForms.codec) ⊕ ChildColumnStock.Rest (installation s) → Bit) →
  Rows (f:=f) (k:=k) (t:=t) → U → T → R

noncomputable def measured {R U T J : Type} [CommRing R] [Fintype U] [Fintype T] [Fintype J]
    (φ : StrongRows.localRat →+* R) (idle : GroupedSource.Idle s U R)
    (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
    (inc : Incoming s T R) (incU : UnaryIncoming s U T R) (extra : (Exterior s → Bit) → J → R)
    (l P : ℕ) : ℕ :=
  innerDimension (full (b:=b) l P (fun x y => tensor s φ idle o inc incU extra 0 (powers x y)))

theorem agrees {R U T J : Type} [CommRing R] [Fintype U] [Fintype T] [Fintype J]
    (φ : StrongRows.localRat →+* R) (idle : GroupedSource.Idle s U R)
    (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
    (inc : Incoming s T R) (incU : UnaryIncoming s U T R) (extra : (Exterior s → Bit) → J → R)
    (l P : ℕ) : measured s φ idle o inc incU extra l P=width s φ idle o l P := by
  unfold measured width
  congr 2
  exact funext (fun x => funext (fun y => slice s φ idle o inc incU extra x y))

/-- The actual SAT/Cauchy row product with all target variables set to
    exponent zero, for arbitrary auxiliary source and incoming modes. -/
theorem installed {u e l : ℕ} (hu : 26≤u) (he : e≠0) (hl : l≠0) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    let P := precision p M u (2^a) a
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=e ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧
      Irreducible (binary g) ∧
      ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
        Nonempty (Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) ∧
        ∀ (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
          {U T J : Type} [Fintype U] [Fintype T] [Fintype J] (idle : GroupedSource.Idle s U (O g))
          (inc : Incoming s T (O g)) (incU : UnaryIncoming s U T (O g)) (extra : (Exterior s → Bit) → J → O g),
          SquarefreeWidth.threshold M u ≤
            (measured (b:=b) s (AdjoinRoot.of (integral g)) idle o inc incU extra l P : ℝ) := by
  intro a k t f M P
  obtain ⟨g,mon,deg,coeff,irr,fam⟩ := SourceRingSlice.installed hu he hl p
  obtain ⟨s,b,orders,all⟩ := fam
  refine ⟨g,mon,deg,coeff,irr,s,b,orders,?_⟩
  intro o U T J _ _ _ idle inc incU extra
  rw [agrees]
  exact all o idle

end ElevenTwenty.PacketSliceWidth
#print axioms ElevenTwenty.PacketSliceWidth.installed
