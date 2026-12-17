module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ElevenTwenty.PascalCounterexample

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def selected : Finset (Fin 16) := {0, 1, 2, 3, 4, 5, 8, 10}
def pascal : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  fun i j => if i.val &&& j.val = i.val then 1 else 0
def mask : Fin 16 → ZMod 2 := fun i => if i ∈ selected then 1 else 0
def cross : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  fun i j => if (i ∈ selected) ↔ (j ∈ selected) then 0 else pascal i j

def leftFactor : Matrix (Fin 16) (Fin 6) (ZMod 2) :=
  ![![1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 1, 0, 1],
  ![1, 1, 0, 1, 0, 0],
  ![0, 1, 0, 1, 0, 0],
  ![1, 1, 0, 0, 1, 1],
  ![0, 1, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 1, 1, 1],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0]]

def rightFactor : Matrix (Fin 6) (Fin 16) (ZMod 2) :=
  ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]

def rowIndex : Fin 6 → Fin 16 := ![0, 1, 2, 3, 4, 8]
def colIndex : Fin 6 → Fin 16 := ![6, 7, 9, 11, 12, 13]
def minorInverse : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0, 0, 1, 1, 0, 0],
  ![1, 0, 1, 1, 0, 1],
  ![0, 0, 1, 0, 1, 1],
  ![1, 0, 1, 0, 0, 1],
  ![1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 1]]

theorem selected_card : selected.card = 8 := by decide +kernel

theorem pascal_involution : pascal * pascal = 1 := by decide +kernel

theorem cross_is_commutator :
    cross = pascal * Matrix.diagonal mask - Matrix.diagonal mask * pascal := by
  decide +kernel

theorem factor_certificate : cross = leftFactor * rightFactor := by decide +kernel

theorem inverse_certificate :
    cross.submatrix rowIndex colIndex * minorInverse = 1 := by decide +kernel

theorem cross_rank_le : cross.rank ≤ 6 := by
  rw [factor_certificate]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width leftFactor)

theorem cross_rank_ge : 6 ≤ cross.rank := by
  have h := Matrix.rank_mul_le_left (cross.submatrix rowIndex colIndex) minorInverse
  rw [inverse_certificate] at h
  have h6 : (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).rank = 6 := by simp
  rw [h6] at h
  exact h.trans (Matrix.rank_submatrix_le _ _ _)

theorem cross_rank : cross.rank = 6 := le_antisymm cross_rank_le cross_rank_ge

/-- A balanced 16-mode cut disproves the proposed distance bound. -/
theorem strict_distance_failure :
    (pascal * Matrix.diagonal mask - Matrix.diagonal mask * pascal).rank <
      min selected.card (16 - selected.card) := by
  rw [← cross_is_commutator, cross_rank, selected_card]
  decide

end ElevenTwenty.PascalCounterexample

#print axioms ElevenTwenty.PascalCounterexample.cross_rank
#print axioms ElevenTwenty.PascalCounterexample.strict_distance_failure
