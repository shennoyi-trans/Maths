import certificates.RoleRestriction
import ElevenTwenty.InventoryProjection

namespace ElevenTwenty.TorusRoleFibers
open TorusAdjacency RoleRestriction
open scoped Classical

def orbitCount (x y : ℕ) : Fin 3 → ℕ := ![Nat.gcd (2^x) (2^y),2^y,2^x]

private abbrev shifts := TorusWindow.shifts
private abbrev rotate (r : Fin 3) := Equiv.addRight r

private theorem orbit_card (x y : ℕ) (r : Fin 3) :
    Nat.card (Cosets (shifts x y) (rotate r)) = orbitCount x y r := by
  let t := step (shifts x y) (rotate r)
  have hc := (AddSubgroup.zmultiples t).index_mul_card
  rw [AddSubgroup.index_eq_card,Nat.card_zmultiples,Nat.card_prod,Nat.card_zmod,Nat.card_zmod] at hc
  change Nat.card (Cosets (shifts x y) (rotate r)) * addOrderOf t = 2^x * 2^y at hc
  apply Nat.mul_right_cancel (show 0 < addOrderOf t from addOrderOf_pos t)
  rw [hc]
  fin_cases r
  · change 2^x * 2^y = Nat.gcd (2^x) (2^y) * addOrderOf ((0,1)-(1,0) : Location x y)
    simp [Prod.sub_def,Prod.addOrderOf_mk,ZMod.addOrderOf_one,Nat.gcd_mul_lcm]
  · change 2^x * 2^y = 2^y * addOrderOf ((1,0)-0 : Location x y)
    simp [Prod.addOrderOf_mk,ZMod.addOrderOf_one,Nat.mul_comm]
  · change 2^x * 2^y = 2^x * addOrderOf (0-(0,1) : Location x y)
    simp [Prod.addOrderOf_mk,ZMod.addOrderOf_one]

theorem role_kernel (x y : ℕ) (r : Fin 3) :
    Nat.card (restrictRole (shifts x y) r).ker = 2^(orbitCount x y r) := by
  simpa [rotate] using (kernel_card (shifts x y) (rotate r)).trans
    (congrArg (2^·) (orbit_card x y r))

abbrev Cycles (x y n : ℕ) := Fin n → Cycle (shifts x y)

def readRole (x y n : ℕ) (r : Fin 3) : Cycles x y n →ₗ[Bit] (Fin n → Location x y → Bit) where
  toFun v j := restrictRole (shifts x y) r (v j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def replicaEquiv (x y n : ℕ) (r : Fin 3) :
    (readRole x y n r).ker ≃ (Fin n → (restrictRole (shifts x y) r).ker) where
  toFun v j := ⟨v.val j,congrFun v.property j⟩
  invFun k := ⟨fun j => (k j).val,funext (fun j => (k j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem replica_kernel (x y n : ℕ) (r : Fin 3) :
    Nat.card (readRole x y n r).ker = 2^(n*orbitCount x y r) := by
  rw [Nat.card_congr (replicaEquiv x y n r),Nat.card_fun,role_kernel,Nat.card_fin,← pow_mul,Nat.mul_comm]

/-- Translation by any realized tuple gives the same number of completions,
including tuples with short-cycle components and dependent replicas. -/
theorem realized_fiber (x y n : ℕ) (r : Fin 3) (w : Cycles x y n) :
    Nat.card {v // readRole x y n r v = readRole x y n r w} = 2^(n*orbitCount x y r) := by
  exact (Nat.card_congr ((readRole x y n r).toAddMonoidHom.fiberEquivKer w)).trans
    (replica_kernel x y n r)

/-- The same set of joint physical candidates is projected in all three roles. -/
theorem inventory_cube (x y n : ℕ) (A : Finset (Cycles x y n))
    (T : Fin 3 → Finset (Fin n → Location x y → Bit))
    (cover : ∀ r v, v ∈ A → readRole x y n r v ∈ T r) :
    A.card^3 ≤ 2^(n*(Nat.gcd (2^x) (2^y)+2^y+2^x)) *
      ((T 0).card * (T 1).card * (T 2).card) := by
  have bound (r : Fin 3) : A.card ≤ 2^(n*orbitCount x y r) * (T r).card := by
    simpa only [replica_kernel,Nat.mul_comm (T r).card] using
      subset_linear_inventory_card_le (readRole x y n r) A (T r) (cover r)
  exact binary_role_inventory_cube _ _ _ _ _ _ _ _ (bound 0) (bound 1) (bound 2)

end ElevenTwenty.TorusRoleFibers
#print axioms ElevenTwenty.TorusRoleFibers.role_kernel
#print axioms ElevenTwenty.TorusRoleFibers.replica_kernel
#print axioms ElevenTwenty.TorusRoleFibers.realized_fiber
#print axioms ElevenTwenty.TorusRoleFibers.inventory_cube
