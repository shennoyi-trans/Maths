module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace ElevenTwenty

variable {F R C S P V : Type*} [Field F]

/-- The common constraint state includes syndrome and the left inventory.
The right inventory is complemented against the desired total beforehand. -/
noncomputable def stateMatrix (l : R → S) (r : C → S) : Matrix R C F := by
  classical
  exact fun x y => if l x = r y then 1 else 0

theorem stateMatrix_factor [Fintype S] (l : R → S) (r : C → S) :
    stateMatrix (F := F) l r =
      stateMatrix (F := F) l id * stateMatrix (F := F) id r := by
  classical
  ext x y
  simp [stateMatrix, Matrix.mul_apply]

theorem stateMatrix_representative_minor [Fintype S] [DecidableEq S]
    (l : R → S) (r : C → S) (a : S → R) (b : S → C)
    (ha : ∀ s, l (a s) = s) (hb : ∀ s, r (b s) = s) :
    (stateMatrix (F := F) l r).submatrix a b = 1 := by
  classical
  ext s t
  simp [stateMatrix, Matrix.submatrix, ha, hb, Matrix.one_apply]

/-- After discarding zero rows and columns, every common state occurs on
both sides. The extracted matrix rank is the number of such states. -/
theorem stateMatrix_rank [Fintype R] [Fintype C] [Fintype S]
    (l : R → S) (r : C → S) (hl : Function.Surjective l)
    (hr : Function.Surjective r) :
    Matrix.rank (stateMatrix (F := F) l r) = Fintype.card S := by
  classical
  apply le_antisymm
  · rw [stateMatrix_factor l r]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · choose a ha using hl
    choose b hb using hr
    have h := Matrix.rank_submatrix_le (stateMatrix (F := F) l r) a b
    rw [stateMatrix_representative_minor l r a b ha hb, Matrix.rank_one] at h
    exact h

variable {G A : Type*} [AddCommGroup A]

/-- Exact coefficient extraction in an integer inventory lattice. -/
theorem syndrome_inventory_labels (sl sr : G) (a b h : A) :
    (sl = sr ∧ a + b = h) ↔ (sl, a) = (sr, h - b) := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hh⟩
    exact ⟨hs, (eq_sub_iff_add_eq).mpr hh⟩
  · rintro ⟨hs, hh⟩
    exact ⟨hs, (eq_sub_iff_add_eq).mp hh⟩

noncomputable def matchingLeftBoundary [Fintype P]
    (endpoint : P → V) (y : P → F) (v : V) : F := by
  classical
  exact ∑ p, if endpoint p = v then y p else 0

theorem matchingLeftBoundary_eval [Fintype P] (endpoint : P → V)
    (he : Function.Injective endpoint) (y : P → F) (p : P) :
    matchingLeftBoundary endpoint y (endpoint p) = y p := by
  classical
  simp [matchingLeftBoundary, he.eq_iff]

/-- A packet lies inside a single role matching. Once the exterior is fixed,
the left-vertex equations alone determine every physical packet value. -/
theorem matching_exterior_unique [Fintype P] (endpoint : P → V)
    (he : Function.Injective endpoint) (x y : P → F)
    (h : matchingLeftBoundary endpoint x = matchingLeftBoundary endpoint y) : x = y := by
  funext p
  have hp := congrFun h (endpoint p)
  simpa [matchingLeftBoundary_eval endpoint he] using hp

end ElevenTwenty
