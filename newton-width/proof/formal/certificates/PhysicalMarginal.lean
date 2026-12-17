import certificates.SealedSubstitution
import certificates.RetainedFiber

namespace ElevenTwenty.PhysicalMarginal
open PacketColumns MatchedAssignments PhysicalSource ColumnMarginal PhysicalAssembly ChosenColumns
  SATNetwork SATMasked SATRaw SharedReference StrongRows SignWick PhysicalCoordinates
  SealedSubstitution StrongReference MarkedNormalization SignAverage
open WeakFourier (Cube)
open scoped Classical

variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S]
  {k t : ℕ} (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (s : WeakExpansion.Choices rows)
  (weak : ∀ p (a : rows p),a.val.val%R k t≠row w (seat p)%R k t)
  (φ : localRat →+* S)

/-- The left hand side of the fixed-column identity. Its local SAT states
    and every internal query are still summed using the original row indices. -/
noncomputable def physical (x : Noninternal V (Free (t:=t) seat w) → Bit) : S :=
  let W (p : Gadget V × Fin 140) (j : Fin (256*R k t)) :=
    if h : j∈rows p then φ (WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.val (weak p ⟨j,h⟩)) else 0
  let col (i : Hits rows s) := read seat w fits matchEdge (addr seat (fun a : Hits rows s => a.val)
    (fun a => (selected rows s a).val) i)
  let ext := fun j => indicator (S:=S) (decide (x j=1))
  let z (g : Gadget V) := fun i => x (boundary matchEdge g i)
  let γ := φ (3+4*CauchyReference.parameter (k+1+t))
  let bg := backgroundBias seat w fits φ x
  let cut (g : Gadget V) (p : ℕ) := (s (g,port p)).isSome
  (∏ p,WeakExpansion.weight rows W p (s p)) *
    ∑ u : Gadget V → Local,(∏ g,rawAt (receiver γ (bg g) (cut g)) (z g)
      (u g).1 (u g).2.1 (u g).2.2) *
      ∏ i,value (fun _g (a : Local) e => indicator (S:=S) (a.2.1 e)) ext u (col i)

private theorem owners {T : Type} [Fintype T] [DecidableEq T] (M : Finset T)
    (v : T → S) : (∏ g,v g)=(∏ g : {g // g ∈ M},v g.val)*(∏ g : {g // g ∉ M},v g.val) := by
  let E := Equiv.sumCompl (fun g => g ∈ M)
  calc
    _ = ∏ j : {g // g ∈ M} ⊕ {g // g ∉ M},v (E j) := (E.prod_comp v).symm
    _ = _ := Fintype.prod_sum_type ..

attribute [local irreducible] sealedValue privateValue

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
/-- For one physical choice, with every SAT row and shared core column present,
    summing all nonretained bits gives the common power and the weak surplus. -/
theorem marginal (reg : Function.Injective (fun x : S => 16*x))
    (D : Finset (Exterior V (Free (t:=t) seat w))) :
    let C := actualPartition seat w rows s weak
    let M := C.data.marks
    ∃ c : Cube D.card S, ∀ x : Row D.card,
      (∑ y : Row (Dᶜ.card+privateBits*M.card), ∑ u : {g // g ∉ M} → State,
        physical seat w fits matchEdge rows s weak φ ((coordinates M D).symm (Fin.append x y,u))) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)) * 2^(5*C.free+(1+t)*C.owned) * eval c x := by
  intro C M
  let _ : Inhabited S := ⟨0⟩
  let dst := fun i : Hits rows s => i.val
  let j := fun i : Hits rows s => (selected rows s i).val
  let col := fun i => read seat w fits matchEdge (addr seat dst j i)
  let cut (g : Gadget V) (p : ℕ) := (s (g,port p)).isSome
  let ok := allow col
  let γ := φ (3+4*CauchyReference.parameter (k+1+t))
  let weight := (∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i)
  let marked := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let closed : Fin Mᶜ.card ≃ {g // g ∉ M} :=
    (Fintype.equivFinOfCardEq (show Fintype.card {g // g ∉ M}=Mᶜ.card by
      rw [← Fintype.card_coe Mᶜ]; exact Fintype.card_congr (Equiv.subtypeEquivRight
        (fun g => Finset.mem_compl.symm)))).symm
  let bd := bands seat w fits
  let v := biases seat w fits M D φ
  let bp := boundaryIndex M seat w matchEdge D
  let sp := fun i => bp (closed i).val
  let sb := fun i => bd (closed i).val
  let sv := fun i => v (closed i).val
  let mp := fun i => bp (marked i).val
  let mb := fun i p => bd (marked i).val (port p)
  let bg := fun i => markedIndex M seat w D (marked i)
  let mc := fun i => cut (marked i).val
  let ma := fun i => ok (marked i).val
  obtain ⟨q,src,hq,indicators⟩ := indicators_on_cube (S:=S) seat w fits matchEdge dst j C D
  obtain ⟨c,hc⟩ := window_rows seat w C.data φ reg hq sb sv sp mb bg mc ma mp src (fun _ => 1)
  refine ⟨c,fun x => Eq.trans (Finset.sum_congr rfl (fun y _ => ?_)) (hc x)⟩
  let X := Fin.append x y
  let a (u : {g // g ∉ M} → State) := (coordinates M D).symm (X,u)
  let z := fun (g : Gadget V) i => X (bp g i)
  let MT (g : {g // g ∈ M}) := markedValue φ (k+1+t) (fun p => bd g.val (port p))
    (markedIndex M seat w D g) (cut g.val) (ok g.val) (z g.val) X
  let ST (g : {g // g ∉ M}) (u : State) := privateValue φ (k+1+t) (bd g.val)
    (fun p => atSign X (v g.val p)) u (z g.val)
  let indicatorProd : S := ∏ i, if X (src i)=1 then 1 else 0
  have localEq (u : {g // g ∉ M} → State) :
      physical seat w fits matchEdge rows s weak φ (a u)=
      (weight*indicatorProd*(∏ g,MT g))*(∏ g,ST g (u g)) := by
    let tab (g : Gadget V) := table (physicalChannel γ (backgroundBias seat w fits φ (a u) g)
      (cut g) (ok g)) (fun i => a u (boundary matchEdge g i))
    have fixed := physical_fixed seat w fits matchEdge rows s weak φ (a u)
    change physical seat w fits matchEdge rows s weak φ (a u) =
      weight*((∏ i,external (fun p => indicator (S:=S) (decide (a u p=1))) (col i))*∏ g,tab g) at fixed
    rw [fixed,indicators X u,owners M tab]
    have mtab (g : {g // g ∈ M}) : tab g.val=MT g :=
      marked_table M seat w fits matchEdge D φ X u g (cut g.val) (ok g.val)
    have stab (g : {g // g ∉ M}) : tab g.val=ST g (u g) := by
      have H := sealed_table seat w fits M D matchEdge φ X u g (cut g.val) (ok g.val)
        (sealed_cut seat w fits rows s weak g) (sealed_allow seat w fits matchEdge dst j C g)
      exact H.trans (congrArg _ (funext fun i => read_boundary M seat w matchEdge D X u g.val i))
    simp_rw [mtab,stab]
    dsimp only [indicatorProd]
    ring
  change (∑ u,physical seat w fits matchEdge rows s weak φ (a u))=
    weight*(sealedValue φ (k+1+t) sb sv sp X*(∏ i,MT (marked i))*indicatorProd)
  simp_rw [localEq]
  rw [← Finset.mul_sum,marked.prod_comp MT]
  have all := sum_sealed closed φ (k+1+t) (fun g => bd g.val) (fun g => v g.val) (fun g => bp g.val) X
  calc
    _ = (weight*indicatorProd*(∏ g,MT g))*sealedValue φ (k+1+t) sb sv sp X := by
      apply congrArg ((weight*indicatorProd*(∏ g,MT g))*·)
      dsimp only [ST,z,sb,sv,sp]
      exact all
    _ = _ := by ac_rfl

theorem physical_fiber (reg : Function.Injective (fun x : S => 16*x))
    (D : Finset (Exterior V (Free (t:=t) seat w))) :
    let C := actualPartition seat w rows s weak
    ∃ c : Cube D.card S, ∀ x : Row D.card,
      (∑ a : RetainedFiber.Fiber D x,physical seat w fits matchEdge rows s weak φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)) * 2^(5*C.free+(1+t)*C.owned) * eval c x := by
  intro C
  obtain ⟨c,h⟩ := marginal seat w fits matchEdge rows s weak φ reg D
  exact ⟨c,fun x => (RetainedFiber.fiber_sum C.data.marks D _ x).trans (h x)⟩

end ElevenTwenty.PhysicalMarginal
#print axioms ElevenTwenty.PhysicalMarginal.marginal
#print axioms ElevenTwenty.PhysicalMarginal.physical_fiber
