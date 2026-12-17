import certificates.PhysicalCoordinates

namespace ElevenTwenty.RetainedFiber
open PacketColumns MatchedAssignments ColumnMarginal PhysicalCoordinates SignWick SharedReference
  MarkedNormalization
open scoped Classical

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F]

def visible (j : Exterior V F) : Noninternal V F := original (∅ : Finset (Gadget V)) (.inl (.inl j))

omit [Fintype V] [DecidableEq V] [Fintype F] in
private theorem visible_eq (M : Finset (Gadget V)) (j : Exterior V F) :
    visible j=original M (.inl (.inl j)) := by
  rcases j with e|g|⟨⟨g,p⟩,i⟩|f <;> rfl

variable (M : Finset (Gadget V)) (D : Finset (Exterior V F))

noncomputable def orderD : D ≃ Fin D.card := Fintype.equivFinOfCardEq (Fintype.card_coe D)

omit [DecidableEq V] in
theorem retained_index (e : D) : numbering M D (.inl e.val)=
    Fin.castAdd (Dᶜ.card+privateBits*M.card) (orderD D e) := by
  simp [numbering,Equiv.sumCompl_symm_apply_of_pos e.property,orderD]

abbrev Fiber (x : Row D.card) := {a : Noninternal V F → Bit // ∀ e : D, a (visible e.val)=x (orderD D e)}

noncomputable abbrev tailSize := Dᶜ.card+privateBits*M.card

theorem visible_read (x : Row (dim M D)) (u : {g // g ∉ M} → State) (e : D) :
    (coordinates M D).symm (x,u) (visible e.val)=x (Fin.castAdd (tailSize M D) (orderD D e)) := by
  rw [visible_eq M,common_at,retained_index]

/-- For each retained physical assignment, exactly one suffix and one tuple
    of sealed states encode each physical completion. The subtype on the
    right uses identical columns and order for every weak choice. -/
noncomputable def completions (x : Row D.card) :
    Row (tailSize M D) × ({g // g ∉ M} → State) ≃ Fiber D x where
  toFun yu := ⟨(coordinates M D).symm (Fin.append x yu.1,yu.2),fun e => by
    rw [visible_read,Fin.append_left]⟩
  invFun a := ((fun i => ((coordinates M D) a.val).1 (Fin.natAdd D.card i)),((coordinates M D) a.val).2)
  left_inv := by
    rintro ⟨y,u⟩
    simp [Fin.append_right]
  right_inv a := by
    apply Subtype.ext
    apply (coordinates M D).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    let X := ((coordinates M D) a.val).1
    let U := ((coordinates M D) a.val).2
    have front (i : Fin D.card) : x i=X (Fin.castAdd (tailSize M D) i) := by
      obtain ⟨e,rfl⟩ := (orderD D).surjective i
      have h := visible_read M D X U e
      change (coordinates M D).symm ((coordinates M D) a.val) (visible e.val)=_ at h
      rw [Equiv.symm_apply_apply] at h
      exact (a.property e).symm.trans h
    exact (congrArg (fun f => Fin.append f (fun i => X (Fin.natAdd D.card i))) (funext front)).trans
      Fin.append_castAdd_natAdd

theorem fiber_sum {S : Type} [AddCommMonoid S] (T : (Noninternal V F → Bit) → S)
    (x : Row D.card) :
    (∑ a : Fiber D x,T a.val)=∑ y : Row (tailSize M D),∑ u : {g // g ∉ M} → State,
      T ((coordinates M D).symm (Fin.append x y,u)) := by
  rw [← (completions M D x).sum_comp (fun a => T a.val),Fintype.sum_prod_type]
  rfl

end ElevenTwenty.RetainedFiber
