import certificates.TorusRoleFibers
import certificates.InventoryTransport

namespace ElevenTwenty.PhysicalInventory
open TorusAdjacency TorusRoleFibers InventoryTransport
open scoped Classical

variable {C : Type} [Fintype C] (x y n : ℕ)
  (cell : Fin 3 → Location x y → C)
  (refWord : Fin 3 → Location x y → Fin n → Bit)

abbrev arrangements (r : Fin 3) := Words (cell r) (refWord r) (cell r)

private noncomputable def allowed (r : Fin 3) : Finset (Fin n → Location x y → Bit) :=
  Finset.univ.filter (fun w => Same (joint (cell r) (refWord r)) (joint (cell r) (fun i j => w j i)))

private def wordEquiv (r : Fin 3) : allowed x y n cell refWord r ≃ arrangements x y n cell refWord r where
  toFun w := ⟨fun i j => w.val j i,(Finset.mem_filter.mp w.property).2⟩
  invFun w := ⟨fun j i => w.val i j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype C] in
/-- Every role uses the same joint family. Each full-label/outer-symbol
    cell keeps one shared histogram for the entire role. -/
theorem cube (A : Finset (Cycles x y n))
    (inventory : ∀ r v, v ∈ A → Same (joint (cell r) (refWord r))
      (joint (cell r) (fun i j => readRole x y n r v j i))) :
    A.card^3 ≤ 2^(n*(Nat.gcd (2^x) (2^y)+2^y+2^x)) *
      (∏ r, Nat.card (arrangements x y n cell refWord r)) := by
  classical
  have eq (r : Fin 3) : (allowed x y n cell refWord r).card =
      Nat.card (arrangements x y n cell refWord r) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr (wordEquiv x y n cell refWord r)
  have b := inventory_cube x y n A (allowed x y n cell refWord)
    (fun r v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inventory r v hv⟩)
  simpa only [eq,Fin.prod_univ_three] using b

/-- An integer-only bound with the actual factorials on its two sides. -/
theorem factorial_cube (A : Finset (Cycles x y n))
    (inventory : ∀ r v, v ∈ A → Same (joint (cell r) (refWord r))
      (joint (cell r) (fun i j => readRole x y n r v j i))) :
    A.card^3 * (∏ r, multiplicity (joint (cell r) (refWord r))) ≤
      2^(n*(Nat.gcd (2^x) (2^y)+2^y+2^x)) * (∏ r, multiplicity (cell r)) := by
  have bound := Nat.mul_le_mul_right (∏ r, multiplicity (joint (cell r) (refWord r)))
    (cube x y n cell refWord A inventory)
  rw [Nat.mul_assoc,← Finset.prod_mul_distrib] at bound
  simpa only [arrangements,inventory_count _ _ _ (fun _ => rfl)] using bound

end ElevenTwenty.PhysicalInventory
#print axioms ElevenTwenty.PhysicalInventory.cube
#print axioms ElevenTwenty.PhysicalInventory.factorial_cube
