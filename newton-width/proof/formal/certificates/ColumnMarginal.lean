import certificates.MatchedAssignments
import certificates.MarkedNormalization

namespace ElevenTwenty.ColumnMarginal
open PacketColumns MatchedAssignments SharedReference MarkedNormalization StrongReference
  SignWick WalshMultiaffine

abbrev PrivateIndex := Fin 136 × Fin 255
abbrev Exterior (V Free : Type) :=
  Edge V ⊕ (Gadget V ⊕ (((Gadget V × Fin 4) × Fin 255) ⊕ Free))

/-- Split the genuine physical column IDs using the port numbering in
    primitiveTables. Internal matched columns stay ordinary sum variables. -/
def columns (V Free : Type) :
    Internal V ⊕ (Exterior V Free ⊕ (Gadget V × PrivateIndex)) ≃
      Column V ((((Gadget V × Fin 140) × Fin 255)) ⊕ Free) := by
  let E : Internal V ⊕ (Exterior V Free ⊕ (Gadget V × PrivateIndex)) ≃
      Column V (((Gadget V × (Fin 136 ⊕ Fin 4)) × Fin 255) ⊕ Free) :=
    { toFun := fun
        | .inl i => .inl i
        | .inr (.inl (.inl e)) => .inr (.inl e)
        | .inr (.inl (.inr (.inl g))) => .inr (.inr (.inl g))
        | .inr (.inl (.inr (.inr (.inl ((g,p),b))))) => .inr (.inr (.inr (.inl ((g,.inr p),b))))
        | .inr (.inl (.inr (.inr (.inr f)))) => .inr (.inr (.inr (.inr f)))
        | .inr (.inr (g,p,b)) => .inr (.inr (.inr (.inl ((g,.inl p),b))))
      invFun := fun
        | .inl i => .inl i
        | .inr (.inl e) => .inr (.inl (.inl e))
        | .inr (.inr (.inl g)) => .inr (.inl (.inr (.inl g)))
        | .inr (.inr (.inr (.inl ((g,.inr p),b)))) => .inr (.inl (.inr (.inr (.inl ((g,p),b)))))
        | .inr (.inr (.inr (.inr f))) => .inr (.inl (.inr (.inr (.inr f))))
        | .inr (.inr (.inr (.inl ((g,.inl p),b)))) => .inr (.inr (g,p,b))
      left_inv := by rintro (i|(e|g|⟨⟨g,p⟩,b⟩|f)|⟨g,p,b⟩) <;> rfl
      right_inv := by rintro (i|e|g|⟨⟨g,(p|p)⟩,b⟩|f) <;> rfl }
  let H := (((Equiv.refl (Gadget V)).prodCongr (finSumFinEquiv (m:=136) (n:=4))).prodCongr
    (Equiv.refl (Fin 255))).sumCongr (Equiv.refl Free)
  exact E.trans ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr H)))

/-- Exactly the local strong state used by the checked 49-row contraction. -/
def localIndex : (Σ p : Port, Fin (count p)) ≃ PrivateIndex where
  toFun := fun ⟨p,i⟩ =>
    have hp : p.val<136 := by have h := i.isLt; unfold count at h; split at h <;> omega
    (⟨p.val,hp⟩,⟨i.val,by simpa [count,hp] using i.isLt⟩)
  invFun := fun (p,i) =>
    ⟨⟨p.val,by have := p.isLt; omega⟩,⟨i.val,by simp [count,p.isLt]⟩⟩
  left_inv := by rintro ⟨⟨a,h⟩,⟨i,hi⟩⟩; rfl
  right_inv := by rintro ⟨⟨p,hp⟩,⟨i,hi⟩⟩; rfl

def privateState : (PrivateIndex → Bit) ≃ State where
  toFun x p i := x (localIndex ⟨p,i⟩)
  invFun x j := x (localIndex.symm j).1 (localIndex.symm j).2
  left_inv x := by funext j; simp
  right_inv x := by
    funext p i
    exact congrArg (fun (a : Σ p : Port, Fin (count p)) => x a.1 a.2)
      (localIndex.symm_apply_apply ⟨p,i⟩)

variable {V Q : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)

/-- Split each constrained endpoint assignment into its retained,
    unnormalized-core, marked-private and sealed-private coordinates.
    Both predicates may vary with the weak pattern. -/
noncomputable def split (ret : Exterior V (Free (t:=t) seat w) → Prop)
    (mark : Gadget V → Prop) :
    Consistent (wiring seat w fits matchEdge) Bit ≃
      (Internal V → Bit) ×
      (({j // ret j} → Bit) × ({j // ¬ret j} → Bit)) ×
      (({g // mark g} → State) × ({g // ¬mark g} → State)) := by
  classical
  let divide {T U : Type} (p : T → Prop) :
      (T → U) ≃ ({i // p i} → U) × ({i // ¬p i} → U) :=
    ((Equiv.sumCompl p).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)
  let owners := (Equiv.curry (Gadget V) PrivateIndex Bit).trans
    (((Equiv.refl (Gadget V)).arrowCongr privateState).trans (divide mark))
  exact (assignment _).symm |>.trans (((columns V _).symm.arrowCongr
    (Equiv.refl Bit)).trans (Equiv.sumArrowEquivProdArrow ..)) |>.trans
    ((Equiv.refl _).prodCongr ((Equiv.sumArrowEquivProdArrow ..).trans
      ((divide ret).prodCongr owners)))

theorem split_sum {S : Type} [AddCommMonoid S] {A B C D E : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    {P : Type} [Fintype P] (s : P ≃ A × (B × C) × (D × E)) (T : P → S) :
    (∑ a,T a) = ∑ core : A, ∑ ext : B, ∑ hidden : C, ∑ marked : D, ∑ sealed : E,
      T (s.symm (core,(ext,hidden),(marked,sealed))) := by
  rw [← s.symm.sum_comp T]
  simp only [Fintype.sum_prod_type]

open scoped Classical in
theorem physical_sum [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    {S : Type} [AddCommMonoid S]
    (ret : Exterior V (Free (t:=t) seat w) → Prop) (mark : Gadget V → Prop)
    (T : Consistent (wiring seat w fits matchEdge) Bit → S) :
    let s := split seat w fits matchEdge ret mark
    letI := Fintype.ofFinite (Consistent (wiring seat w fits matchEdge) Bit)
    (∑ a,T a) = ∑ core, ∑ ext, ∑ hidden, ∑ marked, ∑ sealed,
      T (s.symm (core,(ext,hidden),(marked,sealed))) := by
  dsimp only
  let _ := Fintype.ofFinite (Consistent (wiring seat w fits matchEdge) Bit)
  exact split_sum (split seat w fits matchEdge ret mark) T

end ElevenTwenty.ColumnMarginal
#print axioms ElevenTwenty.ColumnMarginal.columns
#print axioms ElevenTwenty.ColumnMarginal.localIndex
#print axioms ElevenTwenty.ColumnMarginal.privateState
#print axioms ElevenTwenty.ColumnMarginal.split
#print axioms ElevenTwenty.ColumnMarginal.split_sum
#print axioms ElevenTwenty.ColumnMarginal.physical_sum
