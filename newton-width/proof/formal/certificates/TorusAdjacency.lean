import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.OrderOfElement

namespace ElevenTwenty.TorusAdjacency

abbrev Bit := ZMod 2
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def translation : Multiplicative G →* Matrix G G Bit where
  toFun t := (Equiv.addRight t.toAdd).permMatrix Bit
  map_one' := by
    change (Equiv.addRight (0:G)).permMatrix Bit = 1
    have eq : Equiv.addRight (0:G) = Equiv.refl G := by ext; simp
    rw [eq,Matrix.permMatrix_refl]
  map_mul' a b := by
    rw [← Matrix.permMatrix_mul]
    congr 1
    ext i
    simp [add_comm, add_left_comm]

def step (p q : G) : Matrix G G Bit :=
  1 + translation (Multiplicative.ofAdd p) + translation (Multiplicative.ofAdd q)

theorem step_power (s : ℕ) (card : Fintype.card G = 2^s) (p q : G) :
    step p q ^ (2^s) = 1 := by
  let P := translation (Multiplicative.ofAdd p)
  let Q := translation (Multiplicative.ofAdd q)
  have period (t : Multiplicative G) : translation t ^ (2^s) = 1 := by
    rw [← map_pow]
    have eq : Fintype.card (Multiplicative G) = 2^s := by simpa using card
    rw [← eq, pow_card_eq_one, map_one]
  have comm : Commute P Q := (Commute.all (Multiplicative.ofAdd p) (Multiplicative.ofAdd q)).map _
  change (1+P+Q)^(2^s)=1
  rw [add_pow_char_pow_of_commute 2 s ((Commute.one_left Q).add_left comm),
    add_pow_char_pow_of_commute 2 s (Commute.one_left P), one_pow, period _, period _]
  have cancel : (1:Matrix G G Bit) + 1 = 0 := by
    ext i j
    exact ZModModule.add_self _
  rw [cancel, zero_add]

def adjacency (p q : G) : Matrix (G ⊕ G) (G ⊕ G) Bit :=
  Matrix.fromBlocks 0 (step p q) (step p q).transpose 0

theorem adjacency_det_ne_zero (s : ℕ) (card : Fintype.card G = 2^s) (p q : G) :
    (adjacency p q).det ≠ 0 := by
  let T := step p q
  have h : (T.det)^(2^s)=1 := by rw [← Matrix.det_pow, step_power s card, Matrix.det_one]
  have ht : T.det ≠ 0 := fun z => by
    rw [z, zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at h
    exact zero_ne_one h
  let U := Matrix.fromBlocks 0 T.transpose⁻¹ T⁻¹ 0
  have prod : adjacency p q * U = 1 := by
    change Matrix.fromBlocks 0 T T.transpose 0 * Matrix.fromBlocks 0 T.transpose⁻¹ T⁻¹ 0 = 1
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr ht),
      Matrix.mul_nonsing_inv T.transpose (isUnit_iff_ne_zero.mpr (show T.transpose.det ≠ 0 by simpa using ht))]
  have hd := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one] at hd
  intro hz
  simp [hz] at hd

abbrev Location (x y : ℕ) := ZMod (2^x) × ZMod (2^y)

/-- Both cyclic dimensions may grow independently. Rows are left/right
copies of the actual torus locations, including the repetition coordinate. -/
theorem dyadic_torus_det (x y : ℕ) :
    (adjacency ((0,1) : Location x y) (1,0)).det ≠ 0 := by
  apply adjacency_det_ne_zero (x+y)
  simp [ZMod.card, pow_add]

/-- Edge (r,t) starts at left location t and ends at right location
t+shift[r]. Thus a vertex has exactly one incident origin on each role. -/
def origin (shift : Fin 3 → G) (vertex : G ⊕ G) (r : Fin 3) : G :=
  vertex.elim id (fun y => y - shift r)

def incident (shift : Fin 3 → G) (vertex : G ⊕ G) (e : Fin 3 × G) : Bit :=
  if e.2 = origin shift vertex e.1 then 1 else 0

def incidenceGram (shift : Fin 3 → G) : Matrix (G ⊕ G) (G ⊕ G) Bit :=
  fun i j => if i=j then 0 else ∑ e, incident shift i e * incident shift j e

private theorem dot_origins (shift : Fin 3 → G) (i j : G ⊕ G) :
    (∑ e, incident shift i e * incident shift j e) =
      ∑ r, if origin shift i r = origin shift j r then (1:Bit) else 0 := by
  simp [Fintype.sum_prod_type, incident, eq_comm]

private theorem step_entry (p q x y : G) :
    step p q x y = (if x=y then 1 else 0) + (if x+p=y then 1 else 0) +
      (if x+q=y then 1 else 0) := by
  simp [step, translation, Matrix.one_apply, Equiv.Perm.permMatrix, Option.mem_def]

theorem incidenceGram_eq_adjacency (p q : G) :
    incidenceGram ![0,p,q] = adjacency p q := by
  ext i j
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      by_cases h : x=y <;> simp [incidenceGram, h, dot_origins, origin, adjacency]
    | inr y =>
      simp only [incidenceGram, dot_origins, Fin.sum_univ_three]
      simp [origin, adjacency, step_entry, eq_sub_iff_add_eq, add_assoc]
  | inr x =>
    cases j with
    | inl y =>
      simp only [incidenceGram, dot_origins, Fin.sum_univ_three]
      simp [origin, adjacency, step_entry, Matrix.transpose_apply, sub_eq_iff_eq_add, add_assoc]
      simp [eq_comm]
    | inr y =>
      by_cases h : x=y <;> simp [incidenceGram, h, dot_origins, origin, adjacency]

theorem dyadic_incidence_det (x y : ℕ) :
    (incidenceGram ![(0:Location x y), (0,1), (1,0)]).det ≠ 0 := by
  rw [incidenceGram_eq_adjacency]
  exact dyadic_torus_det x y

end ElevenTwenty.TorusAdjacency
#print axioms ElevenTwenty.TorusAdjacency.dyadic_torus_det
#print axioms ElevenTwenty.TorusAdjacency.dyadic_incidence_det
