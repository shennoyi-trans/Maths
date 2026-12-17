import certificates.SourcePolynomial
import certificates.GroupedSource

namespace ElevenTwenty.SourceRingSlice
open PacketColumns RootSizes RootBudget SourceCoefficientRing SquarefreeWidth SourceScaling
open MinimumWidth TruncatedWidth OrderedPhysicalMoment
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def includeConstant {R : Type} [CommRing R] (l P : ℕ) :
    R →+* FiniteAux R l P 2 := (Ideal.Quotient.mk _).comp (constAux l)

theorem readConstant {R : Type} [CommRing R] (l P : ℕ) (hl : l≠0) (x : R) :
    specialize l P 2 hl (includeConstant l P x)=Ideal.Quotient.mk _ x := by
  change Ideal.Quotient.mk _ (Polynomial.eval 0 (Polynomial.C x))=_
  rw [Polynomial.eval_C]

noncomputable def full {R : Type} [CommRing R] {b : ℕ} (l P : ℕ)
    (A : Matrix (Finset (Fin b)) (Finset (Fin b)) R) :=
  let e := (Fintype.equivFin (Finset (Fin b))).symm
  (A.submatrix e e).map (includeConstant l P)

theorem lift_width {R : Type} [CommRing R] {b : ℕ} (l P : ℕ) (hl : l≠0)
    (A : Matrix (Finset (Fin b)) (Finset (Fin b)) R) :
    innerDimension (SubsetPrecision.flatten P A) ≤ innerDimension (full l P A) := by
  have eq : (full l P A).map (specialize l P 2 hl) = SubsetPrecision.flatten P A := by
    ext i j
    exact readConstant _ _ _ _
  rw [←eq]
  exact mapped_minimum_le (specialize (R:=R) l P 2 hl) (full l P A)

noncomputable def width {R U : Type} [CommRing R] [Fintype U] {f k t b : ℕ}
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (φ : StrongRows.localRat →+* R)
    (idle : GroupedSource.Idle s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (l P : ℕ) : ℕ :=
  innerDimension (full (b:=b) l P (GroupedSource.entries (b:=b) s φ idle o))

private theorem remove_extra {R : Type} [CommRing R] {b : ℕ} (l P : ℕ) (hl : l≠0) (c : R)
    (A B : Matrix (Finset (Fin b)) (Finset (Fin b)) R) (eq : ∀ x y,A x y=c*B x y) :
    innerDimension (SubsetPrecision.flatten P A) ≤ innerDimension (full l P B) := by
  apply LE.le.trans _ (lift_width l P hl B)
  let q := Ideal.Quotient.mk (Ideal.span ({(2:R)^P} : Set R))
  apply SourceScaling.scaled _ _ (fun _ => q c) (fun _ => 1)
  intro i j
  let e := (Fintype.equivFin (Finset (Fin b))).symm
  change q (A (e i) (e j))=q c*q (B (e i) (e j))*1
  rw [mul_one,←map_mul,eq]

private theorem transfer {R U : Type} [CommRing R] [Fintype U] {f k t b : ℕ}
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (φ : StrongRows.localRat →+* R)
    (idle : GroupedSource.Idle s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
    (a l P : ℕ) (hl : l≠0) :
    dimension (b:=b) s φ (U:=Unit) (fun _ _ _ => 0) o a P ≤ width (b:=b) s φ idle o l P := by
  let big : IdleTerm s Unit R := fun _ _ _ => 0
  exact (survives (b:=b) s φ big o a P).trans (remove_extra l P hl _ _ _
    (GroupedSource.full_eq (b:=b) s φ idle o big))

def Family {R : Type} [CommRing R] (φ : StrongRows.localRat →+* R) (u l p : ℕ) : Prop :=
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    let P := precision p M u (2^a) a
    ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
        Nonempty (Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) ∧
        ∀ (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
          {U : Type} [Fintype U] (idle : GroupedSource.Idle s U R),
          threshold M u ≤ (width (b:=b) s φ idle o l P : ℝ)

attribute [local irreducible] RootSizes.mass RootSizes.exponent RootSizes.repeatExponent RootBudget.precision
  SquarefreeWidth.threshold SquarefreeWidth.dimension width ZMod Nat.pow in
theorem family {R F : Type} [CommRing R] [IsDomain R] [Field F]
    {u l : ℕ} (hu : 26≤u) (hl : l≠0) (p : ℕ) (φ : StrongRows.localRat →+* R)
    (res : R →+* F) (embed : SignWick.Bit →+* F) (hp : (2:R)≠0) (hz : res 2=0) :
    Family φ u l p := by
  unfold Family
  intro a k t f M P
  obtain ⟨s,b,orders,all⟩ := SquarefreeWidth.installed hu p
  refine ⟨s,b,orders,?_⟩
  intro o U _ idle
  let big : IdleTerm s Unit R := fun _ _ _ => 0
  have lower : threshold M u ≤ (dimension (b:=b) s φ big o a P : ℝ) :=
    all o (U:=Unit) φ res embed hp hz big
  have step : dimension (b:=b) s φ big o a P ≤ width (b:=b) s φ idle o l P :=
    transfer (b:=b) s φ idle o a l P hl
  exact lower.trans (Nat.cast_le.mpr step)

theorem installed {u e l : ℕ} (hu : 26≤u) (he : e≠0) (hl : l≠0) (p : ℕ) :
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=e ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧
      Irreducible (binary g) ∧ Family (AdjoinRoot.of (integral g)) u l p := by
  obtain ⟨g,mon,deg,coeff,irr⟩ := SourcePolynomial.exists_at_degree e he
  let _ : Fact (Irreducible (binary g)) := ⟨irr⟩
  let _ : IsDomain (O g) := domain g mon irr
  have hz : SourceCoefficientRing.reduce g 2=0 := by rw [map_ofNat]; exact (by
    have h : AdjoinRoot.of (binary g) 2=0 := by rw [show (2:ZMod 2)=0 by decide,map_zero]
    rwa [map_ofNat] at h)
  exact ⟨g,mon,deg,coeff,irr,family hu hl p _ (SourceCoefficientRing.reduce g)
    (AdjoinRoot.of (binary g)) (two_nonzero g mon irr) hz⟩

end ElevenTwenty.SourceRingSlice
#print axioms ElevenTwenty.SourceRingSlice.installed
