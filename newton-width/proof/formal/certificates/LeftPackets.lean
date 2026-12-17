import certificates.PhysicalResidue

namespace ElevenTwenty.LeftPackets
open PacketColumns MatchedAssignments ColumnMarginal RetainedFiber

variable {V Q : Type} {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (win : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row win s < 256*R k t)
  (M : Fin 3 → Equiv.Perm V)

def pure (q : Q) := ∀ p : Gadget V × Fin 140, (seat p).1=q →
  ∃ v : V, ∃ r : Fin 3, p=((false,v),roles (.inr (some r)))

noncomputable def firstEnd (e : Exterior V (Free (t:=t) seat win)) :=
  wiring seat win fits M (columns V _ (.inr (.inl e)),false)

private theorem graph_number (r : Fin 3) :
    finSumFinEquiv (Sum.inr r.castSucc : Fin 136 ⊕ Fin 4) = roles (.inr (some r)) := by
  fin_cases r <;> rfl

/-- Every slot of a left graph packet, including a free address or background band,
    is the first endpoint of one exterior column. -/
theorem first_exists (a : Address Q k t) (full : pure seat a.1) :
    ∃ e,firstEnd seat win fits M e = .inl a := by
  obtain ⟨p,rfl⟩ := (inventory seat win fits).surjective a
  rcases p with p | ⟨p,i⟩ | j
  · obtain ⟨v,r,rfl⟩ := full p rfl
    exact ⟨.inl (v,r),rfl⟩
  · obtain ⟨v,r,rfl⟩ := full p rfl
    refine ⟨.inr (.inr (.inl (((false,v),r.castSucc),i))),?_⟩
    change Sum.inl (inventory seat win fits (.inr (.inl (((false,v),finSumFinEquiv (.inr r.castSucc)),i)))) = _
    rw [graph_number]
  · exact ⟨.inr (.inr (.inr j)),rfl⟩

variable (T : Finset Q) (full : ∀ q ∈ T,pure seat q)

/-- All slots across all selected packets embed simultaneously, using the
    original wiring. Graph mates on the right never identify two left slots. -/
noncomputable def addressEmbedding : (T × Fin (256*R k t)) ↪ Exterior V (Free (t:=t) seat win) where
  toFun j := (first_exists seat win fits M (j.1.val,j.2) (full _ j.1.property)).choose
  inj' := by
    intro i j eq
    have h := (first_exists seat win fits M (i.1.val,i.2) (full _ i.1.property)).choose_spec.symm.trans
      ((congrArg (firstEnd seat win fits M) eq).trans
        (first_exists seat win fits M (j.1.val,j.2) (full _ j.1.property)).choose_spec)
    have pair := Sum.inl.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (congrArg (fun a : Address Q k t => a.2) pair)

theorem actual_read (j : T × Fin (256*R k t)) :
    PhysicalSource.read seat win fits M (j.1.val,j.2) =
      columns V _ (.inr (.inl (addressEmbedding seat win fits M T full j))) := by
  have h := (first_exists seat win fits M (j.1.val,j.2) (full _ j.1.property)).choose_spec
  exact (congrArg (fun z => ((wiring seat win fits M).symm z).1) h).symm.trans
    (congrArg Prod.fst ((wiring seat win fits M).symm_apply_apply _))

variable [Fintype V] [Fintype Q]
open scoped Classical in
noncomputable def retain : Finset (Exterior V (Free (t:=t) seat win)) :=
  Finset.univ.image (Sum.inl : Edge V → _) ∪ Finset.univ.map (addressEmbedding seat win fits M T full)

omit [Fintype Q] in
theorem kept (e : Edge V) : Sum.inl e ∈ retain seat win fits M T full := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)

open scoped Classical in
noncomputable def indices :
    (T × Fin (256*R k t)) ↪ Fin (retain seat win fits M T full).card :=
  let D := retain seat win fits M T full
  let E := addressEmbedding seat win fits M T full
  let f : (T × Fin (256*R k t)) ↪ D :=
    { toFun := fun j => ⟨E j,Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
      inj' := fun _ _ eq => E.injective (congrArg Subtype.val eq) }
  f.trans (orderD D).toEmbedding

def leftPort (v : V) (r : Fin 3) : Gadget V × Fin 140 := ((false,v),roles (.inr (some r)))

section RoleInventory
variable {Key : Type} (src : Gadget V × Fin 140 → Key) (dst : Q × Fin (K k) → Key)
  (perm : ∀ key,{p // src p=key} ≃ {s // dst s=key}) (project : Key → Bool × Fin 140)

omit [Fintype V] [Fintype Q] in
theorem installed_roles (tag : Q → Bool × Fin 140) (hs : ∀ p,project (src p)=(p.1.1,p.2))
    (hd : ∀ s,project (dst s)=tag s.1) (p : Gadget V × Fin 140) :
    tag (seatOfPools src dst perm p).1=(p.1.1,p.2) :=
  (hd _).symm.trans ((congrArg project (seat_in_pool src dst perm p)).trans (hs p))

variable (group : Q → Bool × Fin 140)
  (typed : ∀ p : Gadget V × Fin 140,group (seat p).1=(p.1.1,p.2))

noncomputable def graphPackets : Finset Q := Finset.univ.filter
  (fun q => ∃ r : Fin 3,group q=(false,roles (.inr (some r))))

include typed in
omit [Fintype V] in
theorem graph_pure : ∀ q ∈ graphPackets group,pure seat q := by
  intro q h p hp
  obtain ⟨r,hr⟩ := (Finset.mem_filter.mp h).2
  have pair := (typed p).symm.trans ((congrArg group hp).trans hr)
  exact ⟨p.1.2,r,Prod.ext (Prod.ext (congrArg (fun a : Bool × Fin 140 => a.1) pair) rfl)
    (congrArg (fun a : Bool × Fin 140 => a.2) pair)⟩

include typed in
omit [Fintype V] in
theorem graph_covered (v : V) (r : Fin 3) :
    (seat (leftPort v r)).1 ∈ graphPackets group :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,typed _⟩

end RoleInventory

noncomputable def coreSeats (cover : ∀ v r,(seat (leftPort v r)).1 ∈ T) :
    Edge V ≃ T × Fin (K k) := Equiv.ofBijective
  (fun e => (⟨(seat (leftPort e.1 e.2)).1,cover _ _⟩,(seat (leftPort e.1 e.2)).2)) (by
    constructor
    · intro e f h
      have eq := seat.injective (Prod.ext (congrArg (fun j : T × Fin (K k) => j.1.val) h)
        (congrArg (fun a : T × Fin (K k) => a.2) h))
      exact Prod.ext (congrArg (fun p : Gadget V × Fin 140 => p.1.2) eq)
        (Option.some.inj (Sum.inr.inj (roles.injective (congrArg Prod.snd eq))))
    · intro j
      obtain ⟨p,hp⟩ := seat.surjective (j.1.val,j.2)
      obtain ⟨v,r,h⟩ := full _ j.1.property p (congrArg Prod.fst hp)
      refine ⟨(v,r),Prod.ext (Subtype.ext ?_) ?_⟩
      · exact congrArg Prod.fst ((congrArg seat h.symm).trans hp)
      · exact congrArg (fun a : Q × Fin (K k) => a.2) ((congrArg seat h.symm).trans hp))

include full in
omit [Fintype Q] in
theorem mode_count (cover : ∀ v r,(seat (leftPort v r)).1 ∈ T) :
    T.card * K k = Fintype.card V * 3 := by
  have h := Fintype.card_congr (coreSeats seat T full cover)
  simpa using h.symm

noncomputable def coreSlot (v : V) (r : Fin 3) :=
  (inventory seat win fits (.inl (leftPort v r))).2

omit [Fintype V] [Fintype Q] in
theorem coreSlot_val (v : V) (r : Fin 3) :
    (coreSlot seat win fits v r).val = row win (seat (leftPort v r)) :=
  core_address seat win fits (leftPort v r)

open scoped Classical in
omit [Fintype Q] in
theorem graph_index (v : V) (r : Fin 3) (covered : (seat (leftPort v r)).1 ∈ T) :
    indices seat win fits M T full (⟨_,covered⟩,coreSlot seat win fits v r) =
    orderD (retain seat win fits M T full) ⟨.inl (v,r),kept seat win fits M T full _⟩ := by
  let j : T × Fin (256*R k t) := (⟨_,covered⟩,coreSlot seat win fits v r)
  apply congrArg (orderD (retain seat win fits M T full))
  apply Subtype.ext
  change addressEmbedding seat win fits M T full j=.inl (v,r)
  have h := actual_read seat win fits M T full j
  have graph := PhysicalSource.read_graph seat win fits M v r false
  exact Sum.inl.inj (Sum.inr.inj ((columns V _).injective (h.symm.trans graph)))

end ElevenTwenty.LeftPackets
#print axioms ElevenTwenty.LeftPackets.first_exists
#print axioms ElevenTwenty.LeftPackets.actual_read
#print axioms ElevenTwenty.LeftPackets.indices
#print axioms ElevenTwenty.LeftPackets.graph_index
#print axioms ElevenTwenty.LeftPackets.coreSeats
#print axioms ElevenTwenty.LeftPackets.mode_count
