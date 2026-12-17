import certificates.PhysicalAssembly

namespace ElevenTwenty.ChosenColumns
open PacketColumns MatchedAssignments PhysicalAssembly StrongRows WeakExpansion

variable {V Q H S : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (dst : H → Gadget V × Fin 140) (j : H → Fin (256*R k t))

def addr (i : H) : Address Q k t := ((seat (dst i)).1,j i)

structure Partition where
  free : ℕ
  owned : ℕ
  data : Profile (Gadget V) Q (t:=t) seat w free owned
  ids : Fin free ⊕ Fin owned ≃ H
  dst₀ : ∀ i, data.dst₀ i=dst (ids (.inl i))
  dst₁ : ∀ i, data.dst₁ i=dst (ids (.inr i))
  freeAt : ∀ i, (data.freeAt i).val=addr seat dst j (ids (.inl i))
  ownedAt : ∀ i, address seat w (data.ownedAt i).1 (data.ownedAt i).2 =
    addr seat dst j (ids (.inr i))

variable (weak : ∀ i, (j i).val%R k t ≠ row w (seat (dst i))%R k t)

variable (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t)

theorem owner_address (p : Gadget V × Fin 140) (b : Fin 256) :
    seatOwner seat w fits (address (t:=t) seat w p b)=some p.1 := by
  let B := band w fits (seat p)
  cases h : finSuccEquiv' B b with
  | none =>
    have eq : B=b := finSuccEquiv'_eq_none.mp h
    rw [← eq,← inventory_core seat w fits p]
    simp [seatOwner]
  | some i =>
    have eq : b=B.succAbove i := finSuccEquiv'_eq_some.mp h
    rw [eq,← inventory_background seat w fits p i]
    simp [seatOwner]

theorem owner_free (a : Free (t:=t) seat w) : seatOwner seat w fits a.val=none := by
  change seatOwner seat w fits (inventory seat w fits (.inr (.inr a)))=none
  simp [seatOwner]

/-- Classification by source address partitions occurrences. Repeated
    addresses are retained separately, even if the receiving roles differ. -/
noncomputable def partition [Fintype H] : Partition seat w dst j := by
  classical
  let f := fun x : (Gadget V × Fin 140) × Fin 256 => address (t:=t) seat w x.1 x.2
  let free (i : H) := addr seat dst j i ∉ Set.range f
  let L := {i // free i}
  let U := {i // ¬free i}
  let lo := (Fintype.equivFin L).symm
  let hi := (Fintype.equivFin U).symm
  let ids := (lo.sumCongr hi).trans (Equiv.sumCompl free)
  have hit (i : Fin (Fintype.card U)) : addr seat dst j (hi i).val ∈ Set.range f := by
    exact Classical.not_not.mp (hi i).property
  let band (i : Fin (Fintype.card U)) := (hit i).choose
  have value (i : Fin (Fintype.card U)) : f (band i) = addr seat dst j (hi i).val :=
    (hit i).choose_spec
  let data : Profile (Gadget V) Q (t:=t) seat w (Fintype.card L) (Fintype.card U) :=
    { dst₀ := fun i => dst (lo i).val
      dst₁ := fun i => dst (hi i).val
      freeAt := fun i => ⟨_,(lo i).property⟩
      ownedAt := band
      packet₀ := fun _ => rfl
      packet₁ := fun i => (congrArg Prod.fst (value i)).symm
      weak₁ := fun i => by
        change (f (band i)).2.val%R k t≠_
        rw [value]; exact weak _ }
  exact ⟨_,_,data,ids,fun _ => rfl,fun _ => rfl,fun _ => rfl,value⟩

theorem marks_exact [DecidableEq V] (C : Partition seat w dst j) (g : Gadget V) :
    g ∈ C.data.marks ↔ Marked seat w fits (fun i => (dst i).1) (addr seat dst j) g := by
  classical
  have left (i : Fin C.free) : seatOwner seat w fits (addr seat dst j (C.ids (.inl i)))=none := by
    rw [← C.freeAt]; exact owner_free seat w fits _
  have right (i : Fin C.owned) : seatOwner seat w fits (addr seat dst j (C.ids (.inr i)))=
      some (C.data.ownedAt i).1.1 := by
    rw [← C.ownedAt]; exact owner_address seat w fits _ _
  simp only [Profile.marks,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Marked]
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩|⟨i,h⟩)
    · exact .inl ⟨_,(congrArg Prod.fst (C.dst₀ i)).symm.trans h⟩
    · exact .inl ⟨_,(congrArg Prod.fst (C.dst₁ i)).symm.trans h⟩
    · exact .inr ⟨_,(right i).trans (congrArg some h)⟩
  · rintro (⟨a,h⟩|⟨a,h⟩) <;> obtain ⟨(i|i),rfl⟩ := C.ids.surjective a
    · exact .inl ⟨i,(congrArg Prod.fst (C.dst₀ i)).trans h⟩
    · exact .inr (.inl ⟨i,(congrArg Prod.fst (C.dst₁ i)).trans h⟩)
    · rw [left] at h; contradiction
    · exact .inr (.inr ⟨i,Option.some.inj ((right i).symm.trans h)⟩)

variable [CommRing S] (φ : localRat →+* S)

noncomputable def entry (i : H) :=
  φ (WeakCauchy.coefficient (k+1+t) (row w (seat (dst i))) (j i).val (weak i))

theorem partition_product [Fintype H] (C : Partition seat w dst j) :
    (∏ i,entry seat w dst j weak φ i) =
      (∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i) := by
  classical
  rw [← C.ids.prod_comp,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have jEq := congrArg (fun a : Address Q k t => a.2.val) (C.freeAt i)
    unfold entry freeWeight
    congr 2
    · rw [C.dst₀]
    · exact jEq.symm
  · apply Finset.prod_congr rfl
    intro i _
    have jEq := congrArg (fun a : Address Q k t => a.2.val) (C.ownedAt i)
    unfold entry ownedWeight
    congr 2
    · rw [C.dst₁]
    · exact jEq.symm

variable {P J : Type} [Fintype P] [DecidableEq P] (pool : P → Finset J)
  (choice : Choices pool)

abbrev Hits := {p : P // (choice p).isSome}

def selected (i : Hits pool choice) : pool i.val := (choice i.val).get i.property

omit [DecidableEq P] in
theorem choice_product (W : P → J → S) :
    (∏ p,weight pool W p (choice p)) = ∏ i : Hits pool choice, W i.val (selected pool choice i).val := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun p => (choice p).isSome)
    (fun p => weight pool W p (choice p))]
  have active (i : Hits pool choice) : weight pool W i.val (choice i.val) =
      W i.val (selected pool choice i).val := by
    have read (v : Option (pool i.val)) (h : v.isSome) :
        weight pool W i.val v = W i.val (v.get h).val := by
      cases v with
      | none => exact False.elim (Bool.noConfusion (show false=true from h))
      | some _ => rfl
    exact read _ i.property
  simp_rw [active]
  suffices h : (∏ p : {i : P // ¬(choice i).isSome}, weight pool W p.val (choice p.val))=1 by
    rw [h,mul_one]
  apply Finset.prod_eq_one
  intro i _
  have H := i.property
  cases h : choice i.val with
  | none => rfl
  | some a => simp [h] at H

variable (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (s : Choices rows)
  (allowed : ∀ p (a : rows p), a.val.val%R k t ≠ row w (seat p)%R k t)

noncomputable def actualPartition [Fintype V] : Partition seat w
    (fun i : Hits rows s => i.val) (fun i => (selected rows s i).val) := by
  classical
  exact partition seat w _ _ (fun i => allowed i.val (selected rows s i))

open scoped Classical in
theorem physical_weight [Fintype V] [DecidableEq V] :
    let W (p : Gadget V × Fin 140) (j : Fin (256*R k t)) :=
      if h : j∈rows p then φ (WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.val
        (allowed p ⟨j,h⟩)) else 0
    let C := actualPartition seat w rows s allowed
    (∏ p,weight rows W p (s p)) =
      (∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i) := by
  dsimp only
  rw [choice_product]
  let D := fun i : Hits rows s => i.val
  let J := fun i : Hits rows s => (selected rows s i).val
  have E := partition_product (H:=Hits rows s) seat w D J
    (fun i => allowed i.val (selected rows s i)) φ (actualPartition seat w rows s allowed)
  refine Eq.trans ?_ E
  apply Finset.prod_congr rfl
  intro i _
  rw [dite_eq_left (selected rows s i).property]
  rfl

end ElevenTwenty.ChosenColumns
#print axioms ElevenTwenty.ChosenColumns.partition
#print axioms ElevenTwenty.ChosenColumns.owner_address
#print axioms ElevenTwenty.ChosenColumns.owner_free
#print axioms ElevenTwenty.ChosenColumns.marks_exact
#print axioms ElevenTwenty.ChosenColumns.partition_product
#print axioms ElevenTwenty.ChosenColumns.choice_product
#print axioms ElevenTwenty.ChosenColumns.actualPartition
#print axioms ElevenTwenty.ChosenColumns.physical_weight
