import certificates.PhysicalCoordinates

namespace ElevenTwenty.SealedSubstitution
open PacketColumns MatchedAssignments ColumnMarginal PhysicalAssembly PhysicalSource SATNetwork
  SATMasked SharedReference StrongRows SignWick PhysicalCoordinates SATRows StrongReference
  StrongAverage WalshMultiaffine
open WeakFourier (signRing)

variable {S : Type} [CommRing S]

private theorem cell_congr {f h : ℕ → Bool → Bool → S} (s : Block) (word : ℕ)
    (eq : ∀ p ∈ ports s, pair f p=pair h p) : cell f s word=cell h s word := by
  cases s with
  | wire e l r => simp [cell,eq e (by simp [ports])]
  | clause start lits =>
    have same (i : Fin lits.length) := eq (start+i.val) (by simp [ports])
    simp [cell,same]

theorem table_congr {f h : ℕ → Bool → Bool → S} (eq : ∀ p, p<140 → f p=h p)
    (z : Row 4) : table f z=table h z := by
  unfold table
  apply Finset.sum_congr rfl
  intro state _
  dsimp only
  apply congrArg₂ (·*·)
  · apply congrArg List.prod
    apply List.map_congr_left
    intro s hs
    apply cell_congr
    intro e he
    have h68 : e<68 := by
      apply List.mem_range.mp
      rw [← internal_partition]
      exact List.mem_flatMap.mpr ⟨s,hs,he⟩
    funext y a b
    simp only [pair,eq (2*e) (by omega),eq (2*e+1) (by omega)]
  · apply Finset.prod_congr rfl
    intro i _
    rw [eq (136+i.val) (by have := i.isLt; omega)]

open scoped Classical
variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t)
  (M : Finset (Gadget V)) (D : Finset (Exterior V (Free (t:=t) seat w)))

private def extPort (p : Port) (h : ¬ p.val<136) : Fin 4 :=
  ⟨p.val-136,by have := p.isLt; omega⟩

noncomputable def exposed (g : Gadget V) (p : Port) (high : ¬p.val<136) (i : Fin 255) :
    Fin (dim M D) :=
  numbering M D (.inl (.inr (.inr (.inl ((g,extPort p high),i)))))

noncomputable def biases (φ : localRat →+* S) (g : Gadget V) (p : Port) : signRing (dim M D) S :=
  if high : ¬p.val<136 then background φ (k+1+t) (band w fits (seat (g,p)))
    (exposed seat w M D g p high) else 0

def bands (g : Gadget V) (p : Port) := band w fits (seat (g,p))

private theorem port_val (p : Port) : port p.val=p := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt p.isLt

set_option maxRecDepth 4000 in
/-- The bias of each unmarked physical port uses its own private state in
    the first 136 roles, or a sign-ring background on the four boundary roles. -/
theorem sealed_bias (φ : localRat →+* S) (x : Row (dim M D)) (u : {g // g ∉ M} → State)
    (g : {g // g ∉ M}) (p : Port) :
    backgroundBias seat w fits φ ((coordinates M D).symm (x,u)) g.val p.val =
      bias (fun j => (base (fun j => atSign x (biases seat w fits M D φ g.val j)) j-2)+
        occupation (weights φ (CauchyReference.parameter (k+1+t)) (bands seat w fits g.val) j)
          (u g j)) p.val := by
  unfold backgroundBias bias
  simp only [port_val,dite_eq_left p.isLt]
  by_cases low : p.val<136
  · simp only [base,ite_eq_left low,zero_sub,add_neg_cancel_left]
    unfold occupation
    let E : Fin (count p) ≃ Fin 255 := (Fin.castOrderIso (by simp [count,low])).toEquiv
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    have read := private_at M D x u g (localIndex ⟨p,i⟩)
    change (coordinates M D).symm (x,u) (off g.val p (E i))=privateState.symm (u g) (localIndex ⟨p,i⟩) at read
    have rhs : privateState.symm (u g) (localIndex ⟨p,i⟩)=u g p i := by
      change (privateState (privateState.symm (u g))) p i=_
      rw [Equiv.apply_symm_apply]
    rw [rhs] at read
    simp only [off] at read
    rw [read]
    have binary : ∀ b : Bit, b=0 ∨ b=1 := by decide
    have idx : E i=index p i := Fin.ext (by rfl)
    rcases binary (u g p i) with hh|hh <;> simp [hh,weights,bands,map_mul,idx,
      show φ 2=2 from map_natCast φ 2]
  · let _ : IsEmpty (Fin (count p)) := by simp [count,low]
    simp only [base,ite_eq_right low,occupation,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rw [show 2+(atSign x (biases seat w fits M D φ g.val p)-2)=
      atSign x (biases seat w fits M D φ g.val p) by ring]
    rw [biases,dite_eq_left low,background_at]
    apply Finset.sum_congr rfl
    intro i _
    let c : Common V (Free (t:=t) seat w) M := .inl (.inr (.inr (.inl ((g.val,extPort p low),i))))
    have peq : p=(⟨136+(extPort p low).val,by have := (extPort p low).isLt; omega⟩ : Fin 140) :=
      Fin.ext (show p.val=136+(p.val-136) by omega)
    have addr : off (F:=Free (t:=t) seat w) g.val p i=original M (.inl c) :=
      congrArg (fun j => off g.val j i) peq
    have read : (coordinates M D).symm (x,u) (off g.val p i)=x (exposed seat w M D g.val p low i) := by
      rw [addr]; exact common_at .. 
    simp only [off] at read
    rw [read]

/-- Evaluation at a shared sign assignment commutes with every individual
    sealed state, before summing states or multiplying different gadgets. -/
theorem private_map {T : Type} [CommRing T] [Inhabited T] [Inhabited S]
    (φ : localRat →+* S) (ψ : S →+* T) (e : ℕ) (band : Port → Fin 256)
    (v : Port → S) (u : State) (z : Row 4) :
    ψ (privateValue φ e band v u z)=privateValue (ψ.comp φ) e band (fun p => ψ (v p)) u z := by
  rw [private_rows,table_map,private_rows]
  apply congrArg (fun f => table f z)
  funext p y b
  cases y <;> cases b <;> by_cases hp : p<140 <;>
    simp [channel,bias,hp,base,occupation,weights,apply_ite,
      show ψ 2=2 from map_natCast ψ 2,show ψ 3=3 from map_natCast ψ 3,show ψ 4=4 from map_natCast ψ 4]

variable (matchEdge : Fin 3 → Equiv.Perm V)

theorem sealed_table [Inhabited S] (φ : localRat →+* S) (x : Row (dim M D))
    (u : {g // g ∉ M} → State) (g : {g // g ∉ M})
    (cut : ℕ → Bool) (ok : Fin 68 → Bool → Bool)
    (nc : ∀ p,cut p=false) (na : ∀ i b,ok i b=true) :
    let a := (coordinates M D).symm (x,u)
    let z := fun i => a (boundary matchEdge g.val i)
    table (physicalChannel (φ (3+4*CauchyReference.parameter (k+1+t)))
      (backgroundBias seat w fits φ a g.val) cut ok) z =
      privateValue φ (k+1+t) (bands seat w fits g.val)
        (fun p => atSign x (biases seat w fits M D φ g.val p)) (u g) z := by
  intro a z
  rw [private_rows]
  apply table_congr
  intro p hp
  have bg := sealed_bias seat w fits M D φ x u g ⟨p,hp⟩
  have keepAll (b : Bool) : keep ok p b=true := by simp [keep,na]
  funext y b
  dsimp only at bg
  cases y <;> cases b <;> simp [physicalChannel,keepAll,nc,WeakExpansion.channel,channel,bg,
    map_mul,add_comm,a,show φ 3=3 from map_natCast φ 3,show φ 4=4 from map_natCast φ 4]

open WeakFourier (constHom)

attribute [local irreducible] privateValue

private theorem reindex_raw {T U A B : Type} [Fintype T] [DecidableEq T] [Fintype U]
    [CommRing A] [CommRing B] {n : ℕ} (E : Fin n ≃ T) (ψ : A →+* B)
    (L : T → U → B) (R : Fin n → U → A) (map : ∀ i u,L (E i) u=ψ (R i u)) :
    (∑ u : T → U,∏ g,L g (u g))=ψ (∑ u : Fin n → U,∏ i,R i (u i)) := by
  classical
  rw [← Fintype.prod_sum L,← Fintype.prod_sum R,map_prod,← E.prod_comp (fun g => ∑ u,L g u)]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun u _ => map i u)

private theorem raw_map {T A : Type} [CommRing A] [Inhabited A] [Inhabited S]
    [Fintype T] [DecidableEq T] {n : ℕ} (E : Fin n ≃ T) (ψ : A →+* S)
    (ev : A → S) (law : ∀ a, ev a=ψ a)
    (φ : localRat →+* S) (lifted : localRat →+* A) (comp : ψ.comp lifted=φ)
    (e : ℕ) (bd : T → Port → Fin 256) (v : T → Port → A) (z : T → Row 4) :
    (∑ u : T → State, ∏ g,privateValue φ e (bd g) (fun p => ev (v g p)) (u g) (z g)) =
      ev (MarkedNormalization.raw lifted e (fun i => bd (E i)) (fun i => v (E i)) (fun i => z (E i))) := by
  simp_rw [law]
  let L (g : T) (u : State) := privateValue φ e (bd g) (fun p => ψ (v g p)) u (z g)
  let R (i : Fin n) (u : State) := privateValue lifted e (bd (E i)) (v (E i)) u (z (E i))
  have maps (i : Fin n) (u : State) : L (E i) u=ψ (R i u) := by
    have h := private_map lifted ψ e (bd (E i)) (v (E i)) u (z (E i))
    rw [comp] at h
    exact h.symm
  exact reindex_raw E ψ L R maps

attribute [local irreducible] MarkedNormalization.raw
attribute [local instance] MarkedNormalization.instInhabitedSubtypeCubeMemSubringSignRing

/-- Evaluating the sewn private-state sum is the product of the raw
    per-owner state sums, including owners with identical boundary reads. -/
theorem sum_sealed {n count : ℕ} {T : Type} [Fintype T] [DecidableEq T] [Inhabited S]
    (E : Fin count ≃ T) (φ : localRat →+* S) (e : ℕ) (bd : T → Port → Fin 256)
    (v : T → Port → signRing n S) (sp : T → Fin 4 → Fin n) (x : Row n) :
    (∑ u : T → State, ∏ g,privateValue φ e (bd g) (fun p => atSign x (v g p))
      (u g) (fun i => x (sp g i))) =
      MarkedNormalization.sealedValue φ e (fun i => bd (E i)) (fun i => v (E i)) (fun i => sp (E i)) x := by
  classical
  let ψ : signRing n S →+* S := atSign x
  have comp : ψ.comp (constHom.comp φ)=φ := RingHom.ext (fun _ => rfl)
  let ev : signRing n S → S := fun a => atSign x a
  have h := raw_map E ψ ev (fun _ => rfl) φ (constHom.comp φ) comp e bd v (fun g j => x (sp g j))
  unfold MarkedNormalization.sealedValue
  exact h

end ElevenTwenty.SealedSubstitution
