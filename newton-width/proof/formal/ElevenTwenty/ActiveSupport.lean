module

public import ElevenTwenty.Projection
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace ElevenTwenty

open scoped symmDiff

variable {R U ι : Type*} [CommRing R] [Fintype ι]
  [AddCommGroup U] [Module R U]

noncomputable def activeCoordinates (W : Submodule R (ι → R)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => ∃ w ∈ W, w j ≠ 0)

@[simp] theorem mem_activeCoordinates (W : Submodule R (ι → R)) (j : ι) :
    j ∈ activeCoordinates W ↔ ∃ w ∈ W, w j ≠ 0 := by
  classical
  simp [activeCoordinates]

variable [DecidableEq ι]

/-- Retain the given cut on active coordinates and the reference cut elsewhere. -/
noncomputable def repairCut (W : Submodule R (ι → R)) (I J : Finset ι) : Finset ι :=
  (I ∩ activeCoordinates W) ∪ (J \ activeCoordinates W)

theorem repairCut_symmDiff (W : Submodule R (ι → R)) (I J : Finset ι) :
    repairCut W I J ∆ J = (I ∆ J) ∩ activeCoordinates W := by
  ext j
  simp only [repairCut, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  tauto

theorem repairCut_preserves_projection (W : Submodule R (ι → R))
    (I J : Finset ι) (w : ι → R) (hw : w ∈ W) :
    coordinateMask (repairCut W I J) w = coordinateMask I w := by
  classical
  ext j
  by_cases h : j ∈ activeCoordinates W
  · simp [repairCut, coordinateMask_apply, h]
  · have hz : w j = 0 := by
      by_contra hn
      exact h ((mem_activeCoordinates W j).mpr ⟨w, hw, hn⟩)
    simp [coordinateMask_apply, hz]

theorem repairCut_preserves_compatibility (S : (ι → R) →ₗ[R] U)
    (W : Submodule R (ι → R)) (I J : Finset ι)
    (h : ∀ w ∈ W, S (coordinateMask I w) = 0) :
    ∀ w ∈ W, S (coordinateMask (repairCut W I J) w) = 0 := by
  intro w hw
  rw [repairCut_preserves_projection W I J w hw]
  exact h w hw

/-- Active distance to a fixed reference controls an ordinary repaired distance. -/
theorem repairCut_distance (W : Submodule R (ι → R)) (I J : Finset ι) :
    (repairCut W I J ∆ J).card = ((I ∆ J) ∩ activeCoordinates W).card := by
  rw [repairCut_symmDiff]

end ElevenTwenty

#print axioms ElevenTwenty.repairCut_symmDiff
#print axioms ElevenTwenty.repairCut_preserves_projection
#print axioms ElevenTwenty.repairCut_preserves_compatibility
#print axioms ElevenTwenty.repairCut_distance
