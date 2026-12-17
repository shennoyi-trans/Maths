import certificates.RepairedRank

namespace ElevenTwenty.ChildColumnStock
open StockInstallation MatchedAssignments PacketColumns RepairedRoot CoreStockLabels SignWick
open scoped Classical
set_option maxRecDepth 8192
variable {C : Type} [Fintype C] {a b : ℕ} (p : Placed C a b)

abbrev Kept := {v : Added p // v.1 0=63}
abbrev Ports := {v : Stock a b // v.1 0=63}
abbrev Rest := {v : Remaining p // v.1 0=63}
private def tag : C ⊕ Added p → ResidualPairs.Word (a+1) := Sum.elim p.key Sigma.fst

private theorem labels (z : C ⊕ Added p) (i : Bool) :
    (allPairs p (z,i)).1=tag p z := by
  cases z with
  | inl c => exact congrArg Sigma.fst (keeps p c i)
  | inr v => rfl

private noncomputable def restrictEnd {A B : Type} (wire : A × Bool ≃ B) (g : A → Prop) (h : B → Prop)
    (ok : ∀ x i,h (wire (x,i)) ↔ g x) : {x // g x} × Bool ≃ {y // h y} where
  toFun v := ⟨wire (v.1.val,v.2),(ok _ _).mpr v.1.property⟩
  invFun v := (⟨(wire.symm v.val).1,(ok _ (wire.symm v.val).2).mp (by simpa using v.property)⟩,
    (wire.symm v.val).2)
  left_inv := by rintro ⟨⟨v,hv⟩,i⟩; simp
  right_inv := by rintro ⟨v,hv⟩; simp

noncomputable def residual : Kept p × Bool ≃ Rest p :=
  restrictEnd (StockInstallation.residual p) _ _ (fun _ _ => Iff.rfl)

noncomputable def pairs (old : ∀ c,p.key c 0=63) : (C ⊕ Kept p) × Bool ≃ Ports (a:=a) (b:=b) :=
  let e : C ⊕ Kept p ≃ {z : C ⊕ Added p // tag p z 0=63} :=
    { toFun := Sum.elim (fun c => ⟨.inl c,old c⟩) (fun v => ⟨.inr v.val,v.property⟩)
      invFun := fun v => match v with
        | ⟨.inl c,_⟩ => .inl c
        | ⟨.inr x,h⟩ => .inr ⟨x,h⟩
      left_inv := by rintro (c|⟨c,h⟩) <;> rfl
      right_inv := by rintro ⟨(c|z),h⟩ <;> rfl }
  (e.prodCongr (Equiv.refl Bool)).trans (restrictEnd (allPairs p) _ _ (fun c i => by
    change ((allPairs p (c,i)).1 0=63) ↔ _
    rw [labels]))

private theorem concrete_key {f k t : ℕ}
    (s : InstalledRoot.Shuffle RepairedForms.codec f k t) :
    ∀ z,(installation s).key z 0=63 := by
  intro z
  let seat := RepairedRank.placed s
  let w := win (f:=f) (k:=k) (t:=t) RepairedForms.codec
  let fits := fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
  change (OccupiedPorts.ports RepairedForms.codec seat w fits
    (wiring seat w fits (move f (k+(t+8))) (z,false))).1 0=63
  cases wiring seat w fits (move f (k+(t+8))) (z,false) <;> rfl

/-- Complete and exclusive physical columns in the distinguished child. -/
noncomputable def installed {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) :=
  pairs (installation s) (concrete_key s)

end ElevenTwenty.ChildColumnStock
#print axioms ElevenTwenty.ChildColumnStock.residual
#print axioms ElevenTwenty.ChildColumnStock.installed
