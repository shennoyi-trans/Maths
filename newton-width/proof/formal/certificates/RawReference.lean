import certificates.WeakRemainder
import certificates.CoreCharacters

namespace ElevenTwenty.RawReference
open PacketColumns MatchedAssignments ColumnMarginal PhysicalAssembly ChosenColumns PhysicalSource
  PhysicalCoordinates SealedSubstitution PhysicalMarginal SignWick SignAverage SharedReference
  StrongReference StrongRows MarkedNormalization CoreCharacters SATNetwork SATMasked RetainedFiber WalshMultiaffine
open WeakFourier (Cube signRing constHom Integral)
open scoped Classical

variable {S : Type} [CommRing S]
attribute [local instance] MarkedNormalization.instInhabitedSubtypeCubeMemSubringSignRing

theorem sealed_reference {n N : ℕ} (φ : localRat →+* S)
    (reg : Function.Injective (fun x : S => 16*x)) (e : ℕ) (b : Fin N → Port → Fin 256)
    (v : Fin N → Port → signRing n S) (p : Fin N → Fin 4 → Fin n) :
    ∃ q : signRing n S,∀ x,
      sealedValue φ e b v p x=(2:S)^(privateBits*N)*
        ((∏ i,atSign x (core (p i)))+2*q.val x) := by
  obtain ⟨f,q,law,_,point⟩ := sewn_strong φ reg e b v p
  refine ⟨q,fun x => ?_⟩
  unfold sealedValue raw
  rw [law,normalization_eq,map_mul,map_pow,map_pow,← pow_mul,map_ofNat,point]
  rw [map_add,map_mul,map_prod,show atSign x (2 : signRing n S)=2 from map_natCast (atSign x) 2]
  rfl

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (weak : ∀ p (a : rows p),a.val.val%R k t≠row w (seat p)%R k t)

noncomputable def portsAll (D : Finset (Exterior V (Free (t:=t) seat w))) (g : Gadget V) :=
  boundaryIndex ∅ seat w matchEdge D g

attribute [local irreducible] privateValue sealedValue

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem zero_columns (φ : localRat →+* S) (reg : Function.Injective (fun x : S => 16*x))
    (D : Finset (Exterior V (Free (t:=t) seat w))) :
    let M := (∅ : Finset (Gadget V))
    ∃ q : signRing (dim M D) S,∀ X,
      (∑ u : {g // g ∉ M} → State,physical seat w fits matchEdge rows (fun _ => none) weak φ
        ((coordinates M D).symm (X,u))) =
      (2:S)^(privateBits*Fintype.card (Gadget V))*
        ((∏ g,atSign X (core (portsAll seat w matchEdge D g)))+2*q.val X) := by
  intro M
  let _ : Inhabited S := ⟨0⟩
  let s : WeakExpansion.Choices rows := fun _ => none
  let _ : IsEmpty (Hits rows s) := ⟨fun i => by have h := i.property; simp [s] at h⟩
  let C := actualPartition seat w rows s weak
  let dst := fun i : Hits rows s => i.val
  let j := fun i : Hits rows s => (selected rows s i).val
  let col := fun i => read seat w fits matchEdge (addr seat dst j i)
  let E : Fin (Fintype.card (Gadget V)) ≃ {g // g ∉ M} :=
    (Fintype.equivFin (Gadget V)).symm.trans (Equiv.subtypeUnivEquiv
      (show ∀ g : Gadget V,g ∉ M from fun g => Finset.notMem_empty g)).symm
  let bd := bands seat w fits
  let v := biases seat w fits M D φ
  let bp := portsAll seat w matchEdge D
  let bs (i) := bd (E i).val
  let vs (i) := v (E i).val
  let ps (i) := bp (E i).val
  have weight : (∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i)=1 := by
    have h := physical_weight seat w φ rows s weak
    dsimp only at h
    rw [← h]
    simp [s,WeakExpansion.weight]
  obtain ⟨q,hq⟩ := sealed_reference φ reg (k+1+t) bs vs ps
  refine ⟨q,fun X => ?_⟩
  let a (u : {g // g ∉ M} → State) := (coordinates M D).symm (X,u)
  let z (g : Gadget V) := fun i => X (bp g i)
  let F (g : {g // g ∉ M}) (u : State) := privateValue φ (k+1+t) (bd g.val)
    (fun p => atSign X (v g.val p)) u (z g.val)
  have each (u : {g // g ∉ M} → State) :
      physical seat w fits matchEdge rows s weak φ (a u) = ∏ g,F g (u g) := by
    let T (g : Gadget V) := table (physicalChannel (φ (3+4*CauchyReference.parameter (k+1+t)))
      (backgroundBias seat w fits φ (a u) g) (fun _ => false) (allow col g))
        (fun i => a u (boundary matchEdge g i))
    have h := physical_fixed seat w fits matchEdge rows s weak φ (a u)
    change physical seat w fits matchEdge rows s weak φ (a u)=
      ((∏ i,freeWeight seat w C.data φ i)*(∏ i,ownedWeight seat w C.data φ i))*
      ((∏ i,external (fun j => indicator (S:=S) (decide (a u j=1))) (col i))*∏ g,T g) at h
    let sub := Equiv.subtypeUnivEquiv (show ∀ g : Gadget V,g ∉ M from fun g => Finset.notMem_empty g)
    rw [h,weight,Finset.univ_eq_empty (α:=Hits rows s),Finset.prod_empty,one_mul,one_mul,← sub.prod_comp T]
    apply Finset.prod_congr rfl
    intro g _
    have atG := sealed_table seat w fits M D matchEdge φ X u g (fun _ => false) (allow col g.val)
      (fun _ => rfl) (fun i b => by simp [allow])
    rw [show sub g=g.val from rfl]
    refine atG.trans ?_
    apply congrArg (privateValue φ (k+1+t) (bd g.val) (fun p => atSign X (v g.val p)) (u g))
    exact funext fun i => read_boundary M seat w matchEdge D X u g.val i
  have sumEq := sum_sealed E φ (k+1+t) (fun g => bd g.val) (fun g => v g.val) (fun g => bp g.val) X
  change (∑ u,physical seat w fits matchEdge rows s weak φ (a u))=_
  simp_rw [each]
  refine Eq.trans sumEq ((hq X).trans ?_)
  have prod := (Fintype.equivFin (Gadget V)).symm.prod_comp (fun g => atSign X (core (bp g) : signRing (dim M D) S))
  change (2:S)^_ * ((∏ i,atSign X (core (ps i)))+2*q.val X)=_
  exact congrArg (fun y => (2:S)^(privateBits*Fintype.card (Gadget V))*(y+2*q.val X)) prod

end ElevenTwenty.RawReference
#print axioms ElevenTwenty.RawReference.zero_columns
