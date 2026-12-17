import certificates.InventoryTransport

namespace ElevenTwenty.ShuffleInventory
open InventoryTransport
open scoped Classical

variable {I J C S Y : Type} (p : I → C) (q : J → C) (init : ∀ c, Fiber p c ≃ Fiber q c)
abbrev Layout (q : J → C) := ∀ c, Equiv.Perm (Fiber q c)
def seat (s : Layout q) := Equiv.ofFiberEquiv (fun c => (init c).trans (s c))

private def precompose {A B : Type} (e : A ≃ B) : Equiv.Perm B ≃ (A ≃ B) where
  toFun s := e.trans s
  invFun f := e.symm.trans f
  left_inv s := by ext j; simp
  right_inv f := by ext i; simp

private def shuffled : Layout q ≃ Transport p q :=
  (Equiv.piCongrRight (fun c => precompose (init c))).trans (split p q).symm

private def refineColor (a : I → S) (b : J → S) :
    {e : Transport p q // ∀ i, b (e.val i)=a i} ≃ Transport (joint p a) (joint q b) where
  toFun e := ⟨e.val.val,fun i => Prod.ext (e.val.property i) (e.property i)⟩
  invFun e := ⟨⟨e.val,fun i => congrArg Prod.fst (e.property i)⟩,fun i => congrArg Prod.snd (e.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def colored (a : I → S) (b : J → S) :
    {s : Layout q // ∀ i, b (seat p q init s i)=a i} ≃ Transport (joint p a) (joint q b) :=
  ((shuffled p q init).subtypeEquiv (p:=fun s => ∀ i, b (seat p q init s i)=a i)
    (q:=fun e => ∀ i, b (e.val i)=a i) (fun _ => Iff.rfl)).trans (refineColor p q a b)

variable [Fintype I] [Fintype J] [Fintype C] [Fintype S]

theorem fixed (a : I → S) (b : J → S) (h : Same (joint p a) (joint q b)) :
    Nat.card {s : Layout q // ∀ i, b (seat p q init s i)=a i} = multiplicity (joint p a) :=
  (Nat.card_congr (colored p q init a b)).trans (transport_count _ _ h)

theorem conditional [Fintype Y] (a : I → S) (b : J → S) (u : I → Y)
    (w : Words (joint p a) u (joint q b)) (h : Same (joint p a) (joint q b)) :
    Nat.card {s : Layout q // ∀ i, (b (seat p q init s i),w.val (seat p q init s i))=(a i,u i)} *
      Nat.card (Words (joint p a) u (joint q b)) =
    Nat.card {s : Layout q // ∀ i,b (seat p q init s i)=a i} := by
  let e := (Equiv.prodAssoc C S Y).symm
  have reindex {D : Type} (l : D → C × (S × Y)) (c : C × (S × Y)) :
      Fiber l c ≃ Fiber (e ∘ l) (e c) :=
    (Equiv.refl _).subtypeEquiv (fun _ => e.injective.eq_iff.symm)
  let ab := fun i => (a i,u i)
  let bw := fun i => (b i,w.val i)
  have hh : Same (joint p ab) (joint q bw) := fun c =>
    (Nat.card_congr (reindex (joint p ab) c)).trans
      ((w.property (e c)).trans (Nat.card_congr (reindex (joint q bw) c)).symm)
  have hm : multiplicity (joint p ab)=multiplicity (joint (joint p a) u) := by
    apply Fintype.prod_equiv e
    intro c
    exact congrArg Nat.factorial (Nat.card_congr (reindex (joint p ab) c))
  rw [fixed p q init ab bw hh,hm,fixed p q init a b h,Nat.mul_comm]
  exact inventory_count _ _ _ h

end ElevenTwenty.ShuffleInventory
#print axioms ElevenTwenty.ShuffleInventory.fixed
#print axioms ElevenTwenty.ShuffleInventory.conditional
