module
public import ElevenTwenty.CutLipschitz

@[expose] public section
namespace ElevenTwenty
open scoped symmDiff

variable {F U ι : Type*} [Field F] [AddCommGroup U] [Module F U]
  [Fintype ι] [DecidableEq ι]

noncomputable def hyperplaneReference (q : ι → U) (ell : U →ₗ[F] F) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => ell (q j) = 0)

omit [DecidableEq ι] in
theorem selected_subset_hyperplane (q : ι → U) (ell : U →ₗ[F] F)
    (I : Finset ι) (h : ∀ j ∈ I, ell (q j) = 0) :
    I ⊆ hyperplaneReference q ell := by
  intro j hj
  simpa [hyperplaneReference] using h j hj

theorem hyperplane_reference_distance (q : ι → U) (ell : U →ₗ[F] F)
    (I : Finset ι) (h : ∀ j ∈ I, ell (q j) = 0) :
    (hyperplaneReference q ell ∆ I).card = (hyperplaneReference q ell).card - I.card := by
  have hi := selected_subset_hyperplane q ell I h
  rw [symmDiff_of_ge hi, Finset.card_sdiff_of_subset hi]

variable {T : Type*} [AddCommGroup T] [Module F T] [FiniteDimensional F T]

/-- The reference may depend on q; this is a deterministic statement only. -/
theorem hyperplane_reference_rank_transfer (c : ι → T) (q : ι → U) (ell : U →ₗ[F] F)
    (I : Finset ι) (h : ∀ j ∈ I, ell (q j) = 0) :
    columnConnectivity F c (hyperplaneReference q ell) ≤
      columnConnectivity F c I + ((hyperplaneReference q ell).card - I.card) := by
  have hd := columnConnectivity_lipschitz (F := F) c (hyperplaneReference q ell) I
  rwa [hyperplane_reference_distance q ell I h] at hd

end ElevenTwenty
