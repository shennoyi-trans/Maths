import certificates.SATRaw

namespace ElevenTwenty.SATNetwork
open MatchedAssignments PacketColumns PhysicalAssembly PhysicalSource SATRaw SATMasked
  SignWick PhysicalWalsh StrongRows

variable {V Q H S F : Type} {k t : ℕ} [CommRing S]

def indicator (b : Bool) : S := if b then 1 else 0

open scoped Classical in
noncomputable def allow (col : H → Column V F) (g : Gadget V) (e : Fin 68) (b : Bool) : Bool :=
  if ∃ i,col i=.inl (g,e) then b else true

variable [Fintype H] [DecidableEq V]

open scoped Classical in
private theorem indicator_read (g : Gadget V) (c : Fin 68 → Bool) (j : Column V F) :
    insertion g (fun e => indicator (S:=S) (c e)) j =
      (if ∃ e, j=.inl (g,e) ∧ c e=false then 0 else 1) := by
  classical
  rcases j with ⟨g',e⟩|j
  · by_cases eq : g'=g
    · subst g'; cases h : c e <;> simp [insertion,indicator,h]
    · simp [insertion,eq]
  · simp [insertion]

theorem indicators (col : H → Column V F) (g : Gadget V) (c : Fin 68 → Bool) :
    (∏ i, insertion g (fun e => indicator (S:=S) (c e)) (col i)) =
      ∏ e, (if allow col g e (c e) then (1:S) else 0) := by
  classical
  simp_rw [indicator_read]
  by_cases bad : ∃ i e, col i=.inl (g,e) ∧ c e=false
  · obtain ⟨i,e,he,hc⟩ := bad
    have l := Finset.prod_eq_zero (s:=Finset.univ)
      (f:=fun j => if ∃ e, col j=.inl (g,e) ∧ c e=false then (0:S) else 1)
      (Finset.mem_univ i) (ite_eq_left ⟨e,he,hc⟩)
    have r := Finset.prod_eq_zero (s:=Finset.univ)
      (f:=fun e => if allow col g e (c e) then (1:S) else 0)
      (Finset.mem_univ e) (by simp [allow,show ∃ j,col j=.inl (g,e) from ⟨i,he⟩,hc])
    exact l.trans r.symm
  · have left (i : H) : ¬∃ e, col i=.inl (g,e) ∧ c e=false := fun h => bad ⟨i,h⟩
    have right (e : Fin 68) : allow col g e (c e)=true := by
      cases h : c e
      · have ne : ¬∃ i,col i=.inl (g,e) := fun ⟨i,he⟩ => bad ⟨i,e,he,h⟩
        simp [allow,ne]
      · simp [allow]
    simp [left,right]

abbrev Local := (Fin order.length → Bool) × (Fin 68 → Bool) × (Fin 46 → Bool)

private theorem restrict_local (col : H → Column V F) (g : Gadget V)
    (f : ℕ → Bool → Bool → S) (z : Row 4) :
    (∑ u : Local, rawAt f z u.1 u.2.1 u.2.2 *
        ∏ i,insertion g (fun e => indicator (S:=S) (u.2.1 e)) (col i)) =
      table (restrictCore (allow col g) f) z := by
  rw [restrict_raw]
  simp only [Fintype.sum_prod_type,indicators,mul_comm]

def boundary (matchEdge : Fin 3 → Equiv.Perm V) (g : Gadget V) (i : Fin 4) : Edge V ⊕ Idle V F :=
  match finSuccEquiv' (3 : Fin 4) i with
  | none => .inr (.inl g)
  | some role => .inl ((if g.1 then (matchEdge role).symm g.2 else g.2),role)

variable [Fintype V] (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)

/-- After fixing the noninternal columns, all local SAT states across the
    whole active network can be summed with arbitrary occupied weak reads.
    The equality includes cyclic and multiply repeated internal queries. -/
theorem fixed_columns (src : H → Address Q k t)
    (x : Edge V ⊕ Idle V (Background (t:=t) seat w) → Bit)
    (f : Gadget V → ℕ → Bool → Bool → S) :
    let col := fun i => read seat w fits matchEdge (src i)
    let z (g : Gadget V) := fun i => x (boundary matchEdge g i)
    let ext := fun j => indicator (S:=S) (decide (x j=1))
    (∑ u : Gadget V → Local, (∏ g,rawAt (f g) (z g) (u g).1 (u g).2.1 (u g).2.2) *
        ∏ i,value (fun _g (a : Local) e => indicator (S:=S) (a.2.1 e)) ext u (col i)) =
      (∏ i,external ext (col i)) * ∏ g,table (restrictCore (allow col g) (f g)) (z g) := by
  intro col z ext
  have h := collect seat w fits matchEdge src (fun _g (a : Local) e => indicator (S:=S) (a.2.1 e))
    ext (fun g a => rawAt (f g) (z g) a.1 a.2.1 a.2.2)
  refine h.trans ?_
  apply congrArg ((∏ i,external ext (col i))*·)
  exact Finset.prod_congr rfl (fun g _ => restrict_local col g (f g) (z g))

def port (p : ℕ) : Fin 140 := Fin.ofNat 140 p

noncomputable def backgroundBias (φ : localRat →+* S)
    (x : Edge V ⊕ Idle V (Background (t:=t) seat w) → Bit) (g : Gadget V) (p : ℕ) :=
  let e := k+1+t
  let b := band w fits (seat (g,port p))
  ∑ i, if x (.inr (.inr (.inl ((g,port p),i))))=1 then
    φ (2*((3+4*CauchyReference.parameter e)*halfWeight b i)) else 0

omit [Fintype H] [Fintype V] [DecidableEq V] in
theorem background_coefficient (p : Gadget V × Fin 140) (i : Fin 255) :
    CauchyReference.entry (k+1+t) (row w (seat p))
      (inventory seat w fits (.inr (.inl (p,i)))).2.val =
      2*(((3+4*CauchyReference.parameter (k+1+t))*halfWeight (band w fits (seat p)) i : localRat):ℚ) := by
  rw [inventory_background,← core_address seat w fits p]
  let s := (residue (t:=t) w (seat p)).val
  let b := band w fits (seat p)
  change CauchyReference.entry (k+1+t) (s+2^(k+1+t)*b.val)
    (s+2^(k+1+t)*(b.succAbove i).val)=_
  rw [Nat.mul_comm (2^(k+1+t)) b.val,Nat.mul_comm (2^(k+1+t)) (b.succAbove i).val]
  exact CauchyReference.strong_coeff _ s b i

def receiver (γ : S) (bg : ℕ → S) (cut : ℕ → Bool) (p : ℕ) (y b : Bool) :=
  if cut p then (if y then 1 else -1) else WeakExpansion.channel y ((if b then γ else 0)+bg p)

variable (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (s : WeakExpansion.Choices rows)
  (weak : ∀ p (a : rows p), a.val.val%R k t≠row w (seat p)%R k t)

open scoped Classical in
/-- One entire fixed choice, with the actual receiver set, legal row/column
    locations, original noninternal column assignment, and strong Cauchy
    coefficients. All original local row states and internal bits are summed. -/
theorem physical_fixed (φ : localRat →+* S)
    (x : Edge V ⊕ Idle V (Background (t:=t) seat w) → Bit) :
    let C := ChosenColumns.actualPartition seat w rows s weak
    let W (p : Gadget V × Fin 140) (j : Fin (256*R k t)) :=
      if h : j∈rows p then φ (WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.val
        (weak p ⟨j,h⟩)) else 0
    let src (i : ChosenColumns.Hits rows s) : Address Q k t :=
      ((seat i.val).1,(ChosenColumns.selected rows s i).val)
    let col := fun i => read seat w fits matchEdge (src i)
    let ext := fun j => indicator (S:=S) (decide (x j=1))
    let z (g : Gadget V) := fun i => x (boundary matchEdge g i)
    let γ := φ (3+4*CauchyReference.parameter (k+1+t))
    let bg := backgroundBias seat w fits φ x
    let cut (g : Gadget V) (p : ℕ) := (s (g,port p)).isSome
    (∏ p,WeakExpansion.weight rows W p (s p)) *
      (∑ u : Gadget V → Local, (∏ g,rawAt (receiver γ (bg g) (cut g)) (z g) (u g).1 (u g).2.1 (u g).2.2) *
        ∏ i,value (fun _g (a : Local) e => indicator (S:=S) (a.2.1 e)) ext u (col i)) =
      ((∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i)) *
      ((∏ i,external ext (col i)) *
        ∏ g,table (physicalChannel γ (bg g) (cut g) (allow col g)) (z g)) := by
  intro C W src col ext z γ bg cut
  rw [ChosenColumns.physical_weight seat w φ rows s weak]
  apply congrArg (((∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i))*·)
  exact fixed_columns seat w fits matchEdge src x (fun g => receiver γ (bg g) (cut g))

end ElevenTwenty.SATNetwork
#print axioms ElevenTwenty.SATNetwork.indicators
#print axioms ElevenTwenty.SATNetwork.fixed_columns
#print axioms ElevenTwenty.SATNetwork.background_coefficient
#print axioms ElevenTwenty.SATNetwork.physical_fixed
