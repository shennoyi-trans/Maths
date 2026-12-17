import certificates.ScheduledGaussian
import certificates.OrderedPhysicalMoment

namespace ElevenTwenty.GaussianPhysicalLift
open SignWick PacketColumns ScheduledGaussian OrderedPhysicalMoment
open GaussianPrincipalSubset GaussianFlattening
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192

noncomputable def listing {D : Type} {n : ℕ} (pick : D → Fin n) (q : Finset D) :
    Fin (Fintype.card (↥q)) → Fin n := fun i => pick ((Fintype.equivFin (↥q)).symm i).val

private theorem listed_det {D : Type} [DecidableEq D] {n : ℕ} (G : Matrix (Fin n) (Fin n) Bit)
    (pick : D → Fin n) (q : Finset D) :
    (G.submatrix (listing pick q) (listing pick q)).det = principal (G.submatrix pick pick) q := by
  let A := (G.submatrix pick pick).submatrix (fun x : q => x.val) (fun x : q => x.val)
  exact Matrix.det_submatrix_equiv_self (Fintype.equivFin (↥q)).symm A

variable {f k t n r : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
  {R F U : Type} [CommRing R] [Field F] [Fintype U]
  (φ : StrongRows.localRat →+* R) (res : R →+* F) (embed : Bit →+* F)
  (idle : IdleTerm s U R) (o : Fin n ≃ Fin (K k) × RepairedRank.tiles f k t)

include embed in
/-- One matrix of lifts over the initial coefficient ring accounts for every
    squarefree entry, with one common physical normalization and a unit
    determinant after reduction. -/
theorem unit_lift (reg : Function.Injective (fun z : R => 16*z))
    (pick : Both (Fin r) → Fin n) :
    let S := RepairedRank.S s o
    let G := S.transpose*RepairedRank.H s*S
    (flat (G.submatrix pick pick)).det≠0 →
      ∃ L : Matrix (Finset (Fin r)) (Finset (Fin r)) R,
        (∀ x y,raw s φ idle o (listing pick (x.disjSum y))=(2:R)^normalization s*L x y) ∧
        (L.map res).det≠0 := by
  intro S G nonzero
  have entry (x y : Finset (Fin r)) := OrderedPhysicalMoment.residue s φ idle o res embed reg
    (listing pick (x.disjSum y))
  choose L rawEq modEq using entry
  refine ⟨L,rawEq,?_⟩
  have lifts : (Matrix.map L res)=(flat (G.submatrix pick pick)).map embed := by
    ext x y
    exact (modEq x y).trans (congrArg embed (listed_det G pick (x.disjSum y)))
  rw [lifts]
  change (embed.mapMatrix (flat (G.submatrix pick pick))).det≠0
  rw [←embed.map_det]
  exact (map_ne_zero embed).mpr nonzero

end ElevenTwenty.GaussianPhysicalLift
#print axioms ElevenTwenty.GaussianPhysicalLift.unit_lift
