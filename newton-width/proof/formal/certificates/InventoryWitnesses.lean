import certificates.ShuffleInventory
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ElevenTwenty.InventoryWitnesses
open InventoryTransport ShuffleInventory
open scoped Classical

variable {I J C S Y A : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype S] [Fintype Y] [Fintype A]
  (p : I → C) (q : J → C) (init : ∀ c, Fiber p c ≃ Fiber q c)
  (a : I → S) (b : J → S) (u : A → I → Y)

abbrev Word (i : A) := Words (joint p a) (u i) (joint q b)
abbrev Match (i : A) (w : Word p q a b u i) (s : Layout q) :=
  ∀ z, (b (seat p q init s z),w.val (seat p q init s z))=(a z,u i z)

variable (accept : ∀ i, Finset (Word p q a b u i))

/-- Distinct layouts with at least one witness. In particular two cuts may
    certify the very same accepted placement without changing this event. -/
abbrev Event := {s : Layout q // ∃ i, ∃ w ∈ accept i, Match p q init a b u i w s}

private def rebase {f₁ f₂ : I → C} {v₁ v₂ : I → Y} (g : J → C)
    (h : Same (joint f₁ v₁) (joint f₂ v₂)) : Words f₁ v₁ g ≃ Words f₂ v₂ g where
  toFun w := ⟨w.val,fun c => (h c).symm.trans (w.property c)⟩
  invFun w := ⟨w.val,fun c => (h c).trans (w.property c)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bound (h : Same (joint p a) (joint q b)) (D : ℕ)
    (one_inventory : ∀ i, Nat.card (Word p q a b u i)=D) :
    Nat.card (Event p q init a b u accept) * D ≤
      (∑ i, (accept i).card) * Nat.card {s : Layout q // ∀ z, b (seat p q init s z)=a z} := by
  classical
  let W := Σ i, (accept i)
  let F (w : W) := {s : Layout q // Match p q init a b u w.1 w.2.val s}
  let forget : (Σ w, F w) → Event p q init a b u accept :=
    fun v => ⟨v.2.val,v.1.1,v.1.2.val,v.1.2.property,v.2.property⟩
  have onto : Function.Surjective forget := by
    rintro ⟨s,i,w,mem,realizes⟩
    exact ⟨⟨⟨i,⟨w,mem⟩⟩,s,realizes⟩,rfl⟩
  have total := Nat.mul_le_mul_right D (Nat.card_le_card_of_surjective forget onto)
  have fiber (w : W) : Nat.card (F w) * D =
      Nat.card {s : Layout q // ∀ z, b (seat p q init s z)=a z} := by
    rw [← one_inventory w.1]
    exact conditional p q init a b (u w.1) w.2.val h
  have size : Fintype.card W = ∑ i, (accept i).card := by simp [W,Fintype.card_sigma]
  rw [Nat.card_sigma,Finset.sum_mul] at total
  simpa only [fiber,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size,Nat.cast_id] using total

theorem inventory_bound (h : Same (joint p a) (joint q b)) (refWord : I → Y)
    (inv : ∀ i, Same (joint (joint p a) (u i)) (joint (joint p a) refWord)) :
    Nat.card (Event p q init a b u accept) * Nat.card (Words (joint p a) refWord (joint q b)) ≤
      (∑ i, (accept i).card) * Nat.card {s : Layout q // ∀ z, b (seat p q init s z)=a z} :=
  bound p q init a b u accept h _ (fun i => Nat.card_congr (rebase (joint q b) (inv i)))

end ElevenTwenty.InventoryWitnesses
#print axioms ElevenTwenty.InventoryWitnesses.bound
#print axioms ElevenTwenty.InventoryWitnesses.inventory_bound
