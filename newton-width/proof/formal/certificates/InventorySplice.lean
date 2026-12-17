import certificates.CoreCycleWords
import certificates.InventoryTransport

namespace ElevenTwenty.InventorySplice
open InventoryTransport TorusRoleFibers
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] Nat.pow ZMod

variable {I C S R : Type} (f : I → C) (role : C → R) (refWord : I → S) (u : R → I → S)

/-- Select one entire candidate per role. The same key always selects the same candidate. -/
def splice (inv : ∀ r,Same (joint f refWord) (joint f (u r))) : Words f refWord f := by
  let z := fun i => u (role (f i)) i
  refine ⟨z,fun ⟨c,y⟩ => (inv (role c) (c,y)).trans (Nat.card_congr ?_)⟩
  have iff (i : I) : joint f (u (role c)) i=(c,y) ↔ joint f z i=(c,y) := by
    change (f i,u (role c) i)=(c,y) ↔ (f i,u (role (f i)) i)=(c,y)
    by_cases h : f i=c <;> simp [Prod.mk.injEq,h]
  exact Equiv.subtypeEquivRight iff

theorem splice_val (inv : ∀ r, Same (joint f refWord) (joint f (u r))) (i : I) :
    (splice f role refWord u inv).val i=u (role (f i)) i := rfl

theorem orbit_same {I J C S : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype S]
    (f : I → C) (u : I → S) (g : J → C) (h : Same f g) :
    Nat.card (Words f u f)=Nat.card (Words f u g) := by
  have positive : 0<multiplicity (joint f u) := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_right positive ((inventory_count f u f (fun _ => rfl)).trans (inventory_count f u g h).symm)

/-- A shared inventory bounds the number of physical candidates with no type-count overhead. -/
theorem cube {x y : ℕ} {A D : Type} [Fintype A] [Fintype D] (v : A ↪ Cycles x y 4)
    (out : (Fin 3 → A) → D)
    (recover : ∀ a b, out a=out b → ∀ r, readRole x y 4 r (v (a r))=readRole x y 4 r (v (b r))) :
    (Fintype.card A)^3 ≤ 2^(4*(Nat.gcd (2^x) (2^y)+2^y+2^x))*Nat.card D := by
  classical
  let loss := 2^(4*(Nat.gcd (2^x) (2^y)+2^y+2^x))
  have one (d : D) : Nat.card (Fiber out d)≤loss := by
    by_cases has : Nonempty (Fiber out d)
    · let b := Classical.choice has
      let F (r : Fin 3) := {z // readRole x y 4 r z=readRole x y 4 r (v (b.val r))}
      let e (a : Fiber out d) : ∀ r,F r := fun r =>
        ⟨v (a.val r),recover a.val b.val (a.property.trans b.property.symm) r⟩
      have inj : Function.Injective e := by
        intro a a' eq
        apply Subtype.ext
        funext r
        exact v.injective (congrArg Subtype.val (congrFun eq r))
      have le := Nat.card_le_card_of_injective e inj
      have each (r : Fin 3) : Nat.card (F r)=2^(4*(orbitCount x y r)) := realized_fiber x y 4 r (v (b.val r))
      rw [Nat.card_pi] at le
      simp only [each,Fin.prod_univ_three,← pow_add,← Nat.mul_add] at le
      exact le
    · let _ := not_nonempty_iff.mp has
      simp
  have sum_le := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => one d)
  have size := Nat.card_congr (Equiv.sigmaFiberEquiv out)
  rw [Nat.card_sigma] at size
  rw [size] at sum_le
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card] at sum_le
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    loss,Nat.cast_id,Nat.mul_comm] using sum_le

end ElevenTwenty.InventorySplice
#print axioms ElevenTwenty.InventorySplice.splice_val
#print axioms ElevenTwenty.InventorySplice.orbit_same
#print axioms ElevenTwenty.InventorySplice.cube
