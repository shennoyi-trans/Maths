import certificates.ChildSquarefree
import certificates.ScheduledPrecision
import certificates.SubsetPrecision

namespace ElevenTwenty.SquarefreeWidth
open SignWick PacketColumns OrderedPhysicalMoment ScheduledGaussian
open GaussianPhysicalLift SourceNewtonMoment ChildSquarefree ScheduledPrecision
open RootSizes RootBudget MinimumWidth Finset
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem split {b r : ℕ} (l h : Fin r ↪ Fin b) (x y : Finset (Fin r))
    (v : Fin (b+b) → ℕ) :
    (∑ j,v (listing (select l h) (x.disjSum y) j))=
      (∑ i ∈ x,v (Fin.castAdd b (l i)))+(∑ j ∈ y,v (Fin.natAdd b (h j))) := by
  let q := x.disjSum y
  let w : Fin r ⊕ Fin r → ℕ := v ∘ select l h
  change (∑ j,w ((Fintype.equivFin (↥q)).symm j).val)=_
  rw [(Fintype.equivFin (↥q)).symm.sum_comp (fun i => w i.val)]
  exact (Finset.sum_coe_sort q w).trans (Finset.sum_disjSum x y w)

noncomputable def dimension {R U : Type} [CommRing R] [Fintype U] {f k t b : ℕ}
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (φ : StrongRows.localRat →+* R)
    (idle : IdleTerm s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (a P : ℕ) : ℕ :=
  innerDimension (SubsetPrecision.flatten (R:=R) (b:=b) P (entries (f:=f) (k:=k) (t:=t) (b:=b) s φ idle o a))

theorem minor {R F U : Type} [CommRing R] [IsDomain R] [Field F] [Fintype U]
    {f k t b r : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (φ : StrongRows.localRat →+* R) (res : R →+* F) (embed : Bit →+* F)
    (h2 : (2:R)≠0) (hz : res 2=0) (idle : IdleTerm s U R)
    (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (a P : ℕ) (l h : Fin r ↪ Fin b)
    (budget : ∀ x y,normalization s+cost a (fun i => (o (Fin.castAdd b (l i))).1) x+
        cost a (fun i => (o (Fin.natAdd b (h i))).1) y<P)
    (nonsingular : (GaussianFlattening.flat (((RepairedRank.S s o).transpose*RepairedRank.H s*
        RepairedRank.S s o).submatrix (select l h) (select l h))).det≠0) :
    2^r ≤ dimension (b:=b) s φ idle o a P := by
  have h16 : (16:R)≠0 := by rw [show (16:R)=2^4 by norm_num1]; exact pow_ne_zero 4 h2
  obtain ⟨L,rawEq,det⟩ := unit_lift s φ res embed idle o
    (mul_right_injective₀ h16) (select l h) nonsingular
  apply SubsetPrecision.lower res h2 hz P (entries (b:=b) s φ idle o a) l h _ _ L det budget
  intro x y
  rw [selected,factor,rawEq,split l h x y (fun i => weight a (o i).1.val-1)]
  unfold cost
  simp only [pow_add]
  ring

noncomputable def threshold (M u : ℕ) : ℝ :=
  (2:ℝ)^((M:ℝ)/((2^44*2048*(ratio:ℝ))*(u:ℝ)^((11:ℝ)/20)))

attribute [local irreducible] RootSizes.exponent RootSizes.mass RootSizes.repeatExponent
  RepairedRank.S RepairedRank.H RootBudget.precision in
set_option maxHeartbeats 8000000 in
theorem installed {u : ℕ} (hu : 26≤u) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    let P := precision p M u (2^a) a
    ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
      Nonempty (Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) ∧
      ∀ (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
        {R F U : Type} [CommRing R] [IsDomain R] [Field F] [Fintype U]
        (φ : StrongRows.localRat →+* R) (res : R →+* F) (_embed : Bit →+* F)
        (_h2 : (2:R)≠0) (_hz : res 2=0) (idle : IdleTerm s U R),
        threshold M u ≤
          (dimension (f:=f) (k:=k) (t:=t) (b:=b) s φ idle o a P:ℝ) := by
  intro a k t f M P
  obtain ⟨s,b,order,all⟩ := ScheduledGaussian.installed hu
  refine ⟨s,b,order,?_⟩
  intro o R F U _ _ _ _ φ res embed h2 hz idle
  obtain ⟨size,num,l,h,minor⟩ := all o
  let r := ( ( (RepairedRank.S s o).transpose*RepairedRank.H s*RepairedRank.S s o).submatrix
    (Fin.castAdd b) (Fin.natAdd b)).rank
  have bound := SquarefreeWidth.minor (b:=b) (r:=r) s φ res embed h2 hz idle o a P l h
    (budget hu p s o l h) minor
  calc
    _ ≤ (2:ℝ)^(r:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) size
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast bound

end ElevenTwenty.SquarefreeWidth
#print axioms ElevenTwenty.SquarefreeWidth.minor
#print axioms ElevenTwenty.SquarefreeWidth.installed
