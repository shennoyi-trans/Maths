import certificates.PascalSliceLaw

namespace ElevenTwenty.PacketSliceWords
open TorusAdjacency NewtonIncidenceRank PascalSliceLaw
open scoped Classical

abbrev Off (r h : ℕ) := {i : Slots r h // (∀ j, i≠selected r h j) ∧ (∀ j, i≠companion r h j)}
def exterior (r h : ℕ) (w : Slots r h → Bit) (i : Off r h) := w i.val
def read (r h : ℕ) (w : Slots r h → Bit) : Word h × Word h :=
  (fun i => w (selected r h i),fun i => (pascal (2^r*(2*h))).mulVec w (selected r h i))

noncomputable def splitWord (r h : ℕ) : (Slots r h → Bit) ≃ ((Off r h → Bit) × (Word h × Word h)) :=
  Equiv.ofBijective (fun w => (exterior r h w,read r h w)) (by
    constructor
    · intro u v eq
      let u' : SliceFiber r h v := ⟨u,fun i hs hc => congrFun (congrArg Prod.fst eq) ⟨i,hs,hc⟩⟩
      let v' : SliceFiber r h v := ⟨v,fun _ _ _ => rfl⟩
      have hh : u'=v' := (conditional_pairs r h v).injective (congrArg Prod.snd eq)
      exact congrArg Subtype.val hh
    · rintro ⟨background,pair⟩
      let base (i : Slots r h) := if h' : (∀ j,i≠selected r h j) ∧ (∀ j,i≠companion r h j)
        then background ⟨i,h'⟩ else 0
      obtain ⟨w,hw⟩ := (conditional_pairs r h base).surjective pair
      refine ⟨w.val,Prod.ext (funext (fun i => ?_)) hw⟩
      exact (w.property i.val i.property.1 i.property.2).trans (by simp [base,i.property]))

abbrev Symbol := Fin 4 → Bit
abbrev Pair := Symbol × Symbol

private def reorder (P : Type) (r h : ℕ) :
    (P → Fin 4 → ((Off r h → Bit) × (Word h × Word h))) ≃
    ((P → Fin 4 → Off r h → Bit) × (P × Fin h → Pair)) where
  toFun w := (fun p j => (w p j).1, fun pi => (fun j => (w pi.1 j).2.1 pi.2,fun j => (w pi.1 j).2.2 pi.2))
  invFun v p j := (v.1 p j,fun i => (v.2 (p,i)).1 j,fun i => (v.2 (p,i)).2 j)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def allPackets (P : Type) (r h : ℕ) :
    (P → Fin 4 → Slots r h → Bit) ≃ ((P → Fin 4 → Off r h → Bit) × (P × Fin h → Pair)) :=
  (Equiv.piCongrRight (fun _ => Equiv.piCongrRight (fun _ => splitWord r h))).trans (reorder P r h)

theorem observation {P : Type} (r h : ℕ) (w : P → Fin 4 → Slots r h → Bit) (p : P) (i : Fin h) :
    (allPackets P r h w).2 (p,i) =
      ((fun j => w p j (selected r h i)),fun j => (pascal (2^r*(2*h))).mulVec (w p j) (selected r h i)) := rfl

end ElevenTwenty.PacketSliceWords
#print axioms ElevenTwenty.PacketSliceWords.splitWord
#print axioms ElevenTwenty.PacketSliceWords.allPackets
#print axioms ElevenTwenty.PacketSliceWords.observation
