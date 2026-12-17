import certificates.SATNetwork

namespace ElevenTwenty.PhysicalCoordinates
open PacketColumns MatchedAssignments ColumnMarginal PhysicalAssembly PhysicalSource
  SATNetwork SATMasked SharedReference StrongRows SignWick

variable {V F : Type}

abbrev Noninternal (V F : Type) := Edge V ⊕ Idle V (((Gadget V × Fin 140) × Fin 255) ⊕ F)
abbrev Common (V F : Type) (M : Finset (Gadget V)) :=
  Exterior V F ⊕ ({g // g ∈ M} × PrivateIndex)
abbrev Sealed (V : Type) (M : Finset (Gadget V)) := {g // g ∉ M} × PrivateIndex

variable [DecidableEq V] (M : Finset (Gadget V))

/-- Use the physical port numbers to dispatch a noninternal column. Each
    off-core bit of an unmarked internal port belongs to exactly one state. -/
def locate : Noninternal V F → Common V F M ⊕ Sealed V M
  | .inl edge => .inl (.inl (.inl edge))
  | .inr (.inl g) => .inl (.inl (.inr (.inl g)))
  | .inr (.inr (.inr f)) => .inl (.inl (.inr (.inr (.inr f))))
  | .inr (.inr (.inl ((g,p),i))) =>
    if h : p.val<136 then
      if m : g ∈ M then .inl (.inr (⟨g,m⟩,⟨p.val,h⟩,i))
      else .inr (⟨g,m⟩,⟨p.val,h⟩,i)
    else .inl (.inl (.inr (.inr (.inl ((g,⟨p.val-136,by have := p.isLt; omega⟩),i)))))

def off (g : Gadget V) (p : Fin 140) (i : Fin 255) : Noninternal V F :=
  .inr (.inr (.inl ((g,p),i)))

def original : Common V F M ⊕ Sealed V M → Noninternal V F
  | .inl (.inl (.inl e)) => .inl e
  | .inl (.inl (.inr (.inl g))) => .inr (.inl g)
  | .inl (.inl (.inr (.inr (.inl ((g,p),i))))) => off g ⟨136+p.val,by have := p.isLt; omega⟩ i
  | .inl (.inl (.inr (.inr (.inr f)))) => .inr (.inr (.inr f))
  | .inl (.inr (g,p,i)) => off g.val ⟨p.val,by have := p.isLt; omega⟩ i
  | .inr (g,p,i) => off g.val ⟨p.val,by have := p.isLt; omega⟩ i

def addresses : Noninternal V F ≃ Common V F M ⊕ Sealed V M where
  toFun := locate M
  invFun := original M
  left_inv := by
    rintro (e|g|⟨⟨g,p⟩,i⟩|f) <;> try rfl
    by_cases low : p.val<136
    · by_cases m : g ∈ M <;> simp [locate,original,off,low,m]
    · simp [locate,original,off,low,show 136+(p.val-136)=p.val by omega]
  right_inv := by
    rintro (c|⟨g,p,i⟩)
    · rcases c with e|⟨g,p,i⟩
      · rcases e with e|g|⟨⟨g,p⟩,i⟩|f <;> try rfl
        simp [original,off,locate]
      · simp [original,off,locate,p.isLt,g.property]
    · simp [original,off,locate,p.isLt,g.property]

def assignment : (Noninternal V F → Bit) ≃
    (Common V F M → Bit) × ({g // g ∉ M} → SharedReference.State) :=
  (((addresses M).arrowCongr (Equiv.refl Bit)).trans (Equiv.sumArrowEquivProdArrow ..)).trans
    ((Equiv.refl _).prodCongr ((Equiv.curry ..).trans ((Equiv.refl _).arrowCongr privateState)))

theorem common_read (x : Common V F M → Bit) (u : {g // g ∉ M} → SharedReference.State)
    (j : Common V F M) : (assignment M).symm (x,u) (original M (.inl j))=x j := by
  change Sum.elim x _ ((addresses M) ((addresses M).symm (.inl j)))=_
  rw [Equiv.apply_symm_apply]; rfl

theorem sealed_read (x : Common V F M → Bit) (u : {g // g ∉ M} → SharedReference.State)
    (g : {g // g ∉ M}) (j : PrivateIndex) :
    (assignment M).symm (x,u) (original M (.inr (g,j)))=privateState.symm (u g) j := by
  change Sum.elim x _ ((addresses M) ((addresses M).symm (.inr (g,j))))=_
  rw [Equiv.apply_symm_apply]; rfl

omit [DecidableEq V] in
theorem boundary_common (matchEdge : Fin 3 → Equiv.Perm V) (g : Gadget V) (i : Fin 4) :
    ∃ c : Common V F M, boundary (F:=((Gadget V × Fin 140) × Fin 255) ⊕ F) matchEdge g i =
      original M (.inl c) := by
  unfold boundary
  split
  · exact ⟨.inl (.inr (.inl g)),rfl⟩
  · exact ⟨.inl (.inl _),rfl⟩

omit [DecidableEq V] in
theorem marked_off (g : {g // g ∈ M}) (p : Fin 140) (i : Fin 255) :
    ∃ c : Common V F M, off g.val p i=original M (.inl c) := by
  by_cases low : p.val<136
  · exact ⟨.inr (g,⟨p.val,low⟩,i),rfl⟩
  · refine ⟨.inl (.inr (.inr (.inl ((g.val,⟨p.val-136,by have := p.isLt; omega⟩),i)))),?_⟩
    simp [original,show 136+(p.val-136)=p.val by omega]

section Numbering
open scoped Classical
variable [Fintype V] [Fintype F] (D : Finset (Exterior V F))

noncomputable abbrev dim := D.card+(Dᶜ.card+MarkedNormalization.privateBits*M.card)

/-- Retained columns occupy precisely the prefix, followed by the hidden
    exterior columns and the private bits of the marked owners. -/
noncomputable def numbering : Common V F M ≃ Fin (dim M D) := by
  classical
  let d : Exterior V F ≃ Fin D.card ⊕ Fin Dᶜ.card :=
    (Equiv.sumCompl (fun e => e ∈ D)).symm.trans
      ((Fintype.equivFinOfCardEq (Fintype.card_coe D)).sumCongr
       (Fintype.equivFinOfCardEq (show Fintype.card {e : Exterior V F // e ∉ D}=Dᶜ.card by
          rw [← Fintype.card_coe Dᶜ]; exact Fintype.card_congr (Equiv.subtypeEquivRight
            (fun e => Finset.mem_compl.symm)))))
  let m := Fintype.equivFinOfCardEq (show Fintype.card ({g // g ∈ M} × PrivateIndex)=
    MarkedNormalization.privateBits*M.card by simp [MarkedNormalization.privateBits]; omega)
  exact (d.sumCongr m).trans ((Equiv.sumAssoc ..).trans
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv))

noncomputable def coordinates : (Noninternal V F → Bit) ≃
    Row (dim M D) × ({g // g ∉ M} → State) :=
  (assignment M).trans (((numbering M D).arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem common_at (x : Row (dim M D)) (u : {g // g ∉ M} → State) (c : Common V F M) :
    (coordinates M D).symm (x,u) (original M (.inl c))=x (numbering M D c) :=
  common_read M _ u c

theorem private_at (x : Row (dim M D)) (u : {g // g ∉ M} → State)
    (g : {g // g ∉ M}) (j : PrivateIndex) :
    (coordinates M D).symm (x,u) (original M (.inr (g,j)))=privateState.symm (u g) j :=
  sealed_read M _ u g j

open scoped Classical in
theorem sum_coordinates {S : Type} [AddCommMonoid S] (T : (Noninternal V F → Bit) → S) :
    (∑ a,T a) = ∑ x : Row (dim M D), ∑ u : {g // g ∉ M} → State,
      T ((coordinates M D).symm (x,u)) := by
  rw [← (coordinates M D).symm.sum_comp T,Fintype.sum_prod_type]

end Numbering

variable {Q H : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (dst : H → Gadget V × Fin 140) (j : H → Fin (256*R k t))
  (C : ChosenColumns.Partition seat w dst j)

/-- Every exterior source factor of the actual profile reads the common
    cube. No restriction on the number of other reads of the same address. -/
theorem source_common (i : H) (s : Noninternal V (Free (t:=t) seat w))
    (outside : read seat w fits matchEdge (ChosenColumns.addr seat dst j i)=.inr s) :
    ∃ c : Common V (Free (t:=t) seat w) C.data.marks, s=original C.data.marks (.inl c) := by
  let A := addresses (F:=Free (t:=t) seat w) C.data.marks
  obtain ⟨(c|⟨g,p,b⟩),hs⟩ := A.symm.surjective s
  · exact ⟨c,hs.symm⟩
  · have own : privateOwner (read seat w fits matchEdge (ChosenColumns.addr seat dst j i))=some g.val := by
      rw [outside,← hs]
      change (if (p.val:ℕ)<136 then some g.val else none)=some g.val
      rw [ite_eq_left p.isLt]
    have marked : g.val ∈ C.data.marks := (ChosenColumns.marks_exact seat w dst j fits C g.val).2
      (.inr ⟨i,owner_sound seat w fits matchEdge _ _ own⟩)
    exact (g.property marked).elim

theorem sealed_allow (g : {g // g ∉ C.data.marks}) (e : Fin 68) (b : Bool) :
    allow (fun i => read seat w fits matchEdge (ChosenColumns.addr seat dst j i)) g.val e b=true := by
  classical
  have closed := fun h => g.property ((ChosenColumns.marks_exact seat w dst j fits C g.val).2 h)
  have noCore : ¬ ∃ i, read seat w fits matchEdge (ChosenColumns.addr seat dst j i)=.inl (g.val,e) := by
    rintro ⟨i,hit⟩
    apply (sealed_unread seat w fits matchEdge (fun i => (dst i).1) (ChosenColumns.addr seat dst j) closed i).2
    rw [hit]; rfl
  simp [allow,noCore]

section MarkedRows
open scoped Classical
open StrongReference
variable [Fintype V] [Fintype Q]
  (D : Finset (Exterior V (Free (t:=t) seat w))) {S : Type} [CommRing S]

noncomputable def markedIndex (g : {g // g ∈ M}) (p : ℕ) (i : Fin 255) : Fin (dim M D) :=
  numbering M D (marked_off (F:=Free (t:=t) seat w) M g (port p) i).choose

noncomputable def boundaryIndex (g : Gadget V) (i : Fin 4) : Fin (dim M D) :=
  numbering M D (boundary_common (F:=Free (t:=t) seat w) M matchEdge g i).choose

theorem read_boundary (x : Row (dim M D)) (u : {g // g ∉ M} → State) (g : Gadget V) (i : Fin 4) :
    (coordinates M D).symm (x,u) (boundary matchEdge g i)=
      x (boundaryIndex M seat w matchEdge D g i) := by
  rw [(boundary_common (F:=Free (t:=t) seat w) M matchEdge g i).choose_spec]
  exact common_at .. 

/-- On any member of the physical marked set its entire restricted SAT table
    uses this one cube, independently of every sealed state. -/
theorem marked_table (φ : localRat →+* S) (x : Row (dim M D)) (u : {g // g ∉ M} → State)
    (g : {g // g ∈ M}) (cut : ℕ → Bool) (ok : Fin 68 → Bool → Bool) :
    let a := (coordinates M D).symm (x,u)
    table (physicalChannel (φ (3+4*CauchyReference.parameter (k+1+t)))
      (backgroundBias seat w fits φ a g.val) cut ok) (fun i => a (boundary matchEdge g.val i)) =
      markedValue φ (k+1+t) (fun p => band w fits (seat (g.val,port p)))
        (markedIndex M seat w D g) cut ok (fun i => x (boundaryIndex M seat w matchEdge D g.val i)) x := by
  intro a
  have bg (p : ℕ) : backgroundBias seat w fits φ a g.val p =
      ∑ i, if x (markedIndex M seat w D g p i)=1 then
        φ (2*((3+4*CauchyReference.parameter (k+1+t))*halfWeight (band w fits (seat (g.val,port p))) i))
      else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have eq := (marked_off (F:=Free (t:=t) seat w) M g (port p) i).choose_spec
    have get : a (off g.val (port p) i)=x (markedIndex M seat w D g p i) := by
      rw [eq]; exact common_at ..
    simp only [off] at get
    rw [get]
  unfold markedValue
  rw [funext bg]
  exact congrArg _ (funext fun i => read_boundary M seat w matchEdge D x u g.val i)

end MarkedRows

section ExternalFactors
open scoped Classical
variable [Fintype H] [Fintype V] [Fintype Q] (D : Finset (Exterior V (Free (t:=t) seat w)))
  {S : Type} [CommRing S]

/-- External indicators, counted with the original occurrence multiplicities.
    The coordinate list may repeat. Internal reads have already been absorbed
    by the marked SAT tables. -/
theorem indicators_on_cube :
    ∃ (q : ℕ) (src : Fin q → Fin (dim C.data.marks D)), q≤C.free+C.owned ∧
    ∀ (x : Row (dim C.data.marks D)) (u : {g // g ∉ C.data.marks} → State),
      (∏ i, external (fun s => indicator (S:=S) (decide ((coordinates C.data.marks D).symm (x,u) s=1)))
        (read seat w fits matchEdge (ChosenColumns.addr seat dst j i))) =
      ∏ i, if x (src i)=1 then 1 else 0 := by
  classical
  let M := C.data.marks
  let col := fun i => read seat w fits matchEdge (ChosenColumns.addr seat dst j i)
  let ext (i : H) := ∃ c : Common V (Free (t:=t) seat w) M, col i=.inr (original M (.inl c))
  let E := (Fintype.equivFin {i // ext i}).symm
  refine ⟨_,fun i => numbering M D (E i).property.choose,?_,?_⟩
  · have h := Fintype.card_le_of_injective _ (Subtype.val_injective (p:=ext))
    have n := Fintype.card_congr C.ids
    simp only [Fintype.card_sum,Fintype.card_fin] at n
    exact h.trans n.ge
  · intro x u
    let a := (coordinates M D).symm (x,u)
    let test (i : H) := external (fun s => indicator (S:=S) (decide (a s=1))) (col i)
    change (∏ i,test i)=_
    let _ : Fintype {i // ext i} := inferInstance
    let _ : Fintype {i // ¬ext i} := inferInstance
    calc
      _ = ∏ j : {i // ext i} ⊕ {i // ¬ext i}, test (Equiv.sumCompl ext j) :=
        ((Equiv.sumCompl ext).prod_comp test).symm
      _ = _ := ?_
    rw [Fintype.prod_sum_type]
    have closed (i : {i // ¬ext i}) : test i.val=1 := by
      cases hh : col i.val with
      | inl s => simp [test,hh,external]
      | inr s =>
        obtain ⟨c,hc⟩ := source_common seat w fits matchEdge dst j C i.val s hh
        exact (i.property ⟨c,hh.trans (congrArg Sum.inr hc)⟩).elim
    change (∏ i : {i // ext i}, test i.val)*(∏ i : {i // ¬ext i}, test i.val)=_
    simp_rw [closed]
    simp only [Finset.prod_const_one,mul_one]
    rw [← E.prod_comp (fun i => test i.val)]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [Function.comp_def,test]
    apply Eq.trans (congrArg (external (fun s => indicator (S:=S) (decide (a s=1))))
      (E i).property.choose_spec)
    change indicator (S:=S) (decide (a (original M (.inl _))=1))=_
    rw [show a (original M (.inl (E i).property.choose))=x (numbering M D (E i).property.choose)
      from common_at ..]
    split <;> simp_all [indicator]

end ExternalFactors

open WeakExpansion ChosenColumns
include fits in
open scoped Classical in
theorem sealed_cut [Fintype V] (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
    (s : Choices rows) (weak : ∀ p (a : rows p), a.val.val%R k t ≠ row w (seat p)%R k t)
    (g : {g // g ∉ (actualPartition seat w rows s weak).data.marks}) (p : ℕ) :
    (s (g.val,port p)).isSome=false := by
  cases h : s (g.val,port p) with
  | none => rfl
  | some a =>
    let i : Hits rows s := ⟨(g.val,port p), by simp [h]⟩
    exact (g.property ((marks_exact seat w _ _ fits (actualPartition seat w rows s weak) g.val).2
      (.inl ⟨i,rfl⟩))).elim

end ElevenTwenty.PhysicalCoordinates
