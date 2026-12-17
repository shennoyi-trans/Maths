import certificates.RawReference
import certificates.EdgePairing

namespace ElevenTwenty.PhysicalResidue
open PacketColumns MatchedAssignments ColumnMarginal PhysicalCoordinates RetainedFiber SignWick
  SignAverage CoreCharacters SharedReference StrongRows PhysicalMarginal RawReference MarkedNormalization
  SATNetwork WeakRemainder
open WeakFourier (Cube signRing)
open scoped Classical

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (D : Finset (Exterior V (Free (t:=t) seat w))) (kept : ∀ e : Edge V,Sum.inl e ∈ D)

def edgeAt (g : Gadget V) (r : Fin 3) : Edge V := (if g.1 then (matchEdge r).symm g.2 else g.2,r)

/-- The fourth entry just supplies an index for a discarded port.
    All three graph entries are the actual paired edge names. -/
noncomputable def low (g : Gadget V) (i : Fin 4) : Fin D.card :=
  let j : Fin 3 := if h : i.val<3 then ⟨i.val,h⟩ else 0
  orderD D ⟨.inl (edgeAt matchEdge g j),kept _⟩

theorem retained (g : Gadget V) (j : Fin 3) :
    portsAll seat w matchEdge D g j.castSucc =
      Fin.castAdd Dᶜ.card (low seat w matchEdge D kept g j.castSucc) := by
  let M : Finset (Gadget V) := ∅
  let edge := edgeAt matchEdge g j
  let e : D := ⟨.inl edge,kept edge⟩
  have idx : finSuccEquiv' (3 : Fin 4) j.castSucc=some j :=
    finSuccEquiv'_below (show j.castSucc<(3 : Fin 4) from j.isLt)
  have actual : boundary (F:=((Gadget V × Fin 140) × Fin 255) ⊕ Free (t:=t) seat w) matchEdge g j.castSucc =
      original M (.inl (.inl e.val)) := by simp [boundary,idx,e,edge,edgeAt,original]
  let hit := boundary_common (F:=Free (t:=t) seat w) M matchEdge g j.castSucc
  have same : hit.choose = .inl e.val := Sum.inl.inj ((addresses M).symm.injective (hit.choose_spec.symm.trans actual))
  change numbering M D hit.choose=_
  rw [same,retained_index]
  apply Fin.ext
  change (orderD D e).val=(low seat w matchEdge D kept g j.castSucc).val
  simp [low,e,edge,j.isLt]

variable {S K : Type} [CommRing S] [CommRing K]
  (res : S →+* K) (embed : Bit →+* K) (φ : localRat →+* S)
  (reg : Function.Injective (fun x : S => 16*x))
  (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (weak : ∀ p (a : rows p),a.val.val%R k t≠row w (seat p)%R k t)

noncomputable def graphPorts : Fin (Fintype.card (Gadget V)) → Fin 4 → Fin D.card :=
  fun i => low seat w matchEdge D kept ((Fintype.equivFin (Gadget V)).symm i)

omit [DecidableEq V] [Fintype Q] in
theorem graph_pairing :
    ∃ edges : List (Fin D.card), ((List.ofFn (fun i => ports (graphPorts seat w matchEdge D kept i))).flatMap
      (fun p => [p.a,p.b])).Perm (edges++edges) := by
  let key (r : Fin 3) (v : V) : Fin D.card := orderD D ⟨.inl (v,r),kept _⟩
  let E := (Fintype.equivFin (Gadget V)).symm
  let P (g : Gadget V) := ports (low seat w matchEdge D kept g)
  obtain ⟨edges,h⟩ := EdgePairing.twice (key 0) (key 1) (matchEdge 0) (matchEdge 1) E
  refine ⟨edges,?_⟩
  have eq : List.ofFn (fun i => ports (graphPorts seat w matchEdge D kept i))=(List.ofFn E).map P :=
    (List.map_ofFn (f:=fun i => E i) (g:=P)).symm
  rw [eq,List.flatMap_map]
  exact h

include reg

set_option maxRecDepth 3000 in
theorem zero_fiber :
    ∃ c : Cube D.card S, (∀ x : Row D.card,
      (∑ a : Fiber D x,physical seat w fits matchEdge rows (fun _ => none) weak φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V))*eval c x) ∧
      ∀ z,res (c z)=embed (CubicGadget.product (List.ofFn (fun i =>
        ports (graphPorts seat w matchEdge D kept i))) z) := by
  let M : Finset (Gadget V) := ∅
  let E := (Fintype.equivFin (Gadget V)).symm
  let big := fun i => portsAll seat w matchEdge D (E i)
  let small := graphPorts seat w matchEdge D kept
  obtain ⟨q,hq⟩ := zero_columns seat w fits matchEdge rows weak φ reg D
  have holds (i) (j : Fin 3) : big i j.castSucc=Fin.castAdd Dᶜ.card (small i j.castSucc) :=
    retained seat w matchEdge D kept (E i) j
  obtain ⟨c,hc,hr⟩ := hidden_background res embed small big holds q.val q.property
  refine ⟨c,fun x => ?_,hr⟩
  rw [fiber_sum M D]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ => hq (Fin.append x y))) ?_
  rw [← Finset.mul_sum]
  have prod (X : Row (D.card+Dᶜ.card)) :
      (∏ g,atSign X (core (portsAll seat w matchEdge D g) : signRing (dim M D) S)) =
      ∏ i,atSign X (core (big i)) := (E.prod_comp _).symm
  have projected := (Finset.sum_congr (s₁:=Finset.univ) rfl (fun (y : Row Dᶜ.card) _ =>
    congrArg (·+2*q.val (Fin.append x y)) (prod (Fin.append x y)))).trans (hc x)
  refine (congrArg (((2:S)^(privateBits*Fintype.card (Gadget V)))*·) projected).trans ?_
  simp only [Finset.card_empty,Nat.mul_zero,Nat.add_zero,pow_add]
  ring

set_option maxRecDepth 3000 in
/-- The full active expansion on the actual packet addresses has a common
    normalized Fourier representative, with all residues equal to the paired
    cubic gadget product on the retained physical graph columns. -/
theorem full_residue :
    let pool := fullRows (t:=t) seat w
    ∃ c : Cube D.card S, (∀ x : Row D.card,
      (∑ a : Fiber D x,∑ s : WeakExpansion.Choices pool,
        physical seat w fits matchEdge pool s (fullWeak seat w) φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V))*eval c x) ∧
      ∀ z,res (c z)=embed (CubicGadget.product (List.ofFn (fun i =>
        ports (graphPorts seat w matchEdge D kept i))) z) := by
  intro pool
  obtain ⟨a,ha,ra⟩ := zero_fiber seat w fits matchEdge D kept res embed φ reg pool (fullWeak seat w)
  obtain ⟨b,hb⟩ := full_even seat w fits matchEdge φ reg D
  refine ⟨fun z => a z+2*b z,fun x => ?_,fun z => ?_⟩
  · let F (u : Fiber D x) (s : WeakExpansion.Choices pool) :=
      physical seat w fits matchEdge pool s (fullWeak seat w) φ u.val
    let zero : WeakExpansion.Choices pool := fun _ => none
    have split (u : Fiber D x) := Fintype.sum_eq_add_sum_subtype_ne (F u) zero
    change (∑ u,∑ s,F u s)=_
    simp_rw [split,Finset.sum_add_distrib]
    rw [ha x,hb x]
    have ev : eval (fun z => a z+2*b z) x=eval a x+2*eval b x := by
      simp [eval,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
    rw [ev,mul_add]
  · have two : (2:K)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg embed (show (2:Bit)=0 by decide)
    simp only [map_add,map_mul,show res 2=2 from map_natCast res 2,two,zero_mul,add_zero,ra]

open BinaryGaussian PhysicalMoment

/-- Selected-mode moment of the full physical expansion, with the original
    retained and hidden sums and all off-residue weights. -/
theorem selected {F : Type} [Field F] (r : S →+* F) (ι : Bit →+* F) {b : ℕ}
    (modes : Fin b → Affine D.card S) (A : Fin b → Row D.card)
    (bias : ∀ i,r (modes i).1=0) (entries : ∀ i j,r ((modes i).2 j)=ι (A i j))
    (good : (gram (fun i => CubicGadget.incidence (ports (graphPorts seat w matchEdge D kept i)))).det≠0)
    (tile : gram A=0) :
    let pool := fullRows (t:=t) seat w
    let B := fun i => CubicGadget.incidence (ports (graphPorts seat w matchEdge D kept i))
    let C := crossing B A
    ∃ y : S, (∑ x : Row D.card, ((List.ofFn modes).map (fun a => value a x)).prod *
      ∑ a : Fiber D x,∑ s : WeakExpansion.Choices pool,
        physical seat w fits matchEdge pool s (fullWeak seat w) φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)*y ∧
      r y=ι ((C.transpose*(gram B)⁻¹*C).det) := by
  intro pool B C
  obtain ⟨c,h,red⟩ := full_residue seat w fits matchEdge D kept r ι φ reg
  obtain ⟨edges,paired⟩ := graph_pairing seat w matchEdge D kept
  have sm := cubic_raw_and_residue r ι modes A
    (fun i => ports (graphPorts seat w matchEdge D kept i)) edges c paired red bias entries good tile
  refine ⟨_,?_,sm.2⟩
  refine Eq.trans (Finset.sum_congr rfl (fun x _ =>
    congrArg ((((List.ofFn modes).map (fun a => value a x)).prod)*·) (h x))) ?_
  let common : S := 2^(Dᶜ.card+privateBits*Fintype.card (Gadget V))
  calc
    _ = common * ∑ x, ((List.ofFn modes).map (fun a => value a x)).prod * eval c x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [common]
      ring
    _ = _ := by rw [sm.1,pow_add]; dsimp only [common]; ring

end ElevenTwenty.PhysicalResidue
#print axioms ElevenTwenty.PhysicalResidue.full_residue
#print axioms ElevenTwenty.PhysicalResidue.selected
