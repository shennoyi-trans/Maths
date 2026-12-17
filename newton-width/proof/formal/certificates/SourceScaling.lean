import certificates.SquarefreeWidth
import certificates.TruncatedWidth

namespace ElevenTwenty.SourceScaling
open PacketColumns CoreStockLabels RepairedRoot SignWick SourceNewtonMoment OrderedPhysicalMoment
open Finset MinimumWidth ChildSquarefree
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {R U : Type} [CommRing R] [Fintype U] {f k t b : ℕ}
  (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (φ : StrongRows.localRat →+* R)
  (idle : IdleTerm s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fitRow" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))

/-- The source substitution before allocating any powers of two to it. -/
noncomputable def plain : Matrix (Finset (Fin b)) (Finset (Fin b)) R :=
  fun x y => CompletedWindow.moment seat w fitRow graph φ (StockInstallation.residual (installation s)) idle
    (fun v => (∏ i ∈ x,newton s v (o (Fin.castAdd b i)))*(∏ j ∈ y,newton s v (o (Fin.natAdd b j))))

noncomputable def scale (a : ℕ) (idx : Fin b → Fin (b+b)) (x : Finset (Fin b)) : R :=
  ∏ i ∈ x,(2:R)^RootBudget.weight a (o (idx i)).1.val

private theorem charges {D : Type} (S : Finset D) (c l r : R) (v z g : D → R) :
    c*(∑ i ∈ S,(l*v i*(r*z i))*g i)=l*(c*∑ i ∈ S,(v i*z i)*g i)*r := by
  have rearrange (i : D) : (l*v i*(r*z i))*g i=(l*r)*((v i*z i)*g i) := by ring
  simp_rw [rearrange]
  rw [←mul_sum]
  ring

theorem entry (a : ℕ) (x y : Finset (Fin b)) :
    entries s φ idle o a x y=scale (R:=R) o a (Fin.castAdd b) x*plain s φ idle o x y*
      scale (R:=R) o a (Fin.natAdd b) y := by
  unfold entries plain scale
  rw [CompletedWindow.moment_eq,CompletedWindow.moment_eq]
  simp only [prod_mul_distrib]
  exact charges _ _ _ _ _ _ _

theorem scaled {S : Type} [CommRing S] {n : ℕ} (A B : Matrix (Fin n) (Fin n) S)
    (lc rc : Fin n → S) (eq : ∀ i j,A i j=lc i*B i j*rc j) :
    innerDimension A ≤ innerDimension B := by
  obtain ⟨L,H,fac⟩ := attained B
  apply Nat.find_min' (width_exists A)
  refine ⟨Matrix.diagonal lc*L,H*Matrix.diagonal rc,?_⟩
  rw [Matrix.mul_assoc,←Matrix.mul_assoc L,fac,←Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,eq]

theorem survives (a P : ℕ) :
    SquarefreeWidth.dimension (b:=b) s φ idle o a P ≤
      innerDimension (SubsetPrecision.flatten P (plain s φ idle o)) := by
  let e := (Fintype.equivFin (Finset (Fin b))).symm
  let q := Ideal.Quotient.mk (Ideal.span ({(2:R)^P} : Set R))
  apply scaled _ _ (fun i => q (scale o a (Fin.castAdd b) (e i))) (fun i => q (scale o a (Fin.natAdd b) (e i)))
  intro i j
  change q (entries s φ idle o a (e i) (e j))=_
  rw [entry,map_mul,map_mul]
  rfl

end ElevenTwenty.SourceScaling
#print axioms ElevenTwenty.SourceScaling.entry
#print axioms ElevenTwenty.SourceScaling.survives
