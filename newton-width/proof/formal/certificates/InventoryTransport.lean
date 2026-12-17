import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

namespace ElevenTwenty.InventoryTransport
open scoped Classical

variable {I J C S : Type}

/-- A bijection from physical positions to slots with their specified colors. -/
abbrev Transport (f : I → C) (g : J → C) := {e : I ≃ J // ∀ i, g (e i)=f i}
abbrev Fiber (f : I → C) (c : C) := {i // f i=c}
def Same (f : I → C) (g : J → C) := ∀ c, Nat.card (Fiber f c)=Nat.card (Fiber g c)

def split (f : I → C) (g : J → C) :
    Transport f g ≃ (∀ c, Fiber f c ≃ Fiber g c) where
  toFun e c := e.val.subtypeEquiv (fun i => by rw [e.property i])
  invFun h := ⟨Equiv.ofFiberEquiv h,Equiv.ofFiberEquiv_map h⟩
  left_inv e := by apply Subtype.ext; ext i; rfl
  right_inv h := by
    funext c
    ext ⟨i,hi⟩
    subst c
    rfl

noncomputable def multiplicity [Fintype C] (f : I → C) := ∏ c, (Nat.card (Fiber f c)).factorial

theorem transport_count [Fintype I] [Fintype J] [Fintype C] (f : I → C) (g : J → C)
    (h : Same f g) : Nat.card (Transport f g) = multiplicity f := by
  classical
  rw [Nat.card_congr (split f g),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro c _
  have eq := h c
  simp only [Nat.card_eq_fintype_card] at eq ⊢
  exact Fintype.card_equiv (Fintype.equivOfCardEq eq)

theorem same_of_transport {f : I → C} {g : J → C} (e : Transport f g) : Same f g :=
  fun c => Nat.card_congr (split f g e c)

def joint (f : I → C) (v : I → S) (i : I) := (f i,v i)
abbrev Words (f : I → C) (v : I → S) (g : J → C) :=
  {w : J → S // Same (joint f v) (joint g w)}

def place (f : I → C) (v : I → S) (g : J → C) (e : Transport f g) : Words f v g :=
  ⟨fun j => v (e.val.symm j),same_of_transport
    (⟨e.val,fun i => Prod.ext (e.property i) (congrArg v (e.val.symm_apply_apply i))⟩ :
      Transport (joint f v) (joint g (fun j => v (e.val.symm j))))⟩

def placementFiber (f : I → C) (v : I → S) (g : J → C) (w : Words f v g) :
    Fiber (place f v g) w ≃ Transport (joint f v) (joint g w.val) where
  toFun p := ⟨p.val.val,fun i => Prod.ext (p.val.property i) (by
    have eq := congrFun (congrArg Subtype.val p.property) (p.val.val i)
    change v (p.val.val.symm (p.val.val i))=w.val (p.val.val i) at eq
    simpa [joint] using eq.symm)⟩
  invFun e := ⟨⟨e.val,fun i => congrArg Prod.fst (e.property i)⟩,by
    apply Subtype.ext
    funext j
    have eq := congrArg Prod.snd (e.property (e.val.symm j))
    simpa [place,joint] using eq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem implementation_count [Fintype I] [Fintype J] [Fintype C] [Fintype S]
    (f : I → C) (v : I → S) (g : J → C) (w : Words f v g) :
    Nat.card (Fiber (place f v g) w) = multiplicity (joint f v) :=
  (Nat.card_congr (placementFiber f v g w)).trans (transport_count _ _ w.property)

/-- Cross-multiplied multinomial count for any complete inventory, including empty cells. -/
theorem inventory_count [Fintype I] [Fintype J] [Fintype C] [Fintype S]
    (f : I → C) (v : I → S) (g : J → C) (h : Same f g) :
    Nat.card (Words f v g) * multiplicity (joint f v) = multiplicity f := by
  classical
  let _ := Fintype.ofFinite (Words f v g)
  have eq := Nat.card_congr (Equiv.sigmaFiberEquiv (place f v g))
  rw [Nat.card_sigma,transport_count f g h] at eq
  change (∑ w, Nat.card (Fiber (place f v g) w)) = multiplicity f at eq
  simp_rw [implementation_count] at eq
  simpa [Nat.card_eq_fintype_card] using eq

end ElevenTwenty.InventoryTransport
#print axioms ElevenTwenty.InventoryTransport.transport_count
#print axioms ElevenTwenty.InventoryTransport.implementation_count
#print axioms ElevenTwenty.InventoryTransport.inventory_count
