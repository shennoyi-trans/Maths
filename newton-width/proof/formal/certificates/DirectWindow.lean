import certificates.OriginalPorts
import certificates.PhysicalResidue

namespace ElevenTwenty.DirectWindow
open PacketColumns MatchedAssignments ColumnMarginal PhysicalSource PhysicalAssembly SATRaw SATNetwork
  OriginalPorts PhysicalMarginal ChosenColumns StrongRows SignWick PhysicalCoordinates PhysicalResidue
  CoreCharacters RetainedFiber WeakRemainder SignAverage MarkedNormalization
open WeakFourier (Cube)
open scoped Classical

variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (weak : ∀ p (a : rows p),a.val.val%R k t≠row w (seat p)%R k t)
  (φ : localRat →+* S)

noncomputable def weightAt (p : Gadget V × Fin 140) (j : Fin (256*R k t)) : S :=
  if h : j∈rows p then φ (WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.val (weak p ⟨j,h⟩)) else 0

variable (a : Noninternal V (Free (t:=t) seat w) → Bit)

noncomputable def bitAt (u : Gadget V → Local) (p : Gadget V × Fin 140) (j : Fin (256*R k t)) : S :=
  value (fun _g (v : Local) e => indicator (S:=S) (v.2.1 e)) (fun s => indicator (S:=S) (decide (a s=1)))
    u (read seat w fits matchEdge ((seat p).1,j))

noncomputable def obs (u : Gadget V → Local) (p : Gadget V × Fin 140) :=
  observed (fun i => a (boundary matchEdge p.1 i)) (u p.1) p.2

def accepted (u : Gadget V → Local) : S :=
  ∏ g,∏ i,if valid (u g) i then 1 else 0

noncomputable def strong (u : Gadget V → Local) (p : Gadget V × Fin 140) :=
  (if (obs seat w matchEdge a u p).2 then φ (3+4*CauchyReference.parameter (k+1+t)) else 0)+
    backgroundBias seat w fits φ a p.1 p.2.val

/-- Direct channel product at the original row and core assignments. Each
    weak column uses its packet name and the matching's physical read. -/
noncomputable def contraction : S :=
  ∑ u : Gadget V → Local, accepted u * ∏ p : Gadget V × Fin 140,
    WeakExpansion.channel (obs seat w matchEdge a u p).1 (strong seat w fits matchEdge φ a u p +
      ∑ j ∈ rows p,weightAt seat w rows weak φ p j * bitAt seat w fits matchEdge (S:=S) a u p j)

private theorem distribute {P J A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (pool : P → Finset J) (W : P → J → S) (X : A → P → J → S) (ref : A → P → S)
    (y : A → P → Bool) (sat : A → S) :
    let row (u : A) (p : P) (s : Option (pool p)) :=
      if s.isSome then (if y u p then (1:S) else -1) else WeakExpansion.channel (y u p) (ref u p)
    (∑ u,sat u * ∏ p,WeakExpansion.channel (y u p) (ref u p+∑ j∈pool p,W p j*X u p j)) =
      ∑ s : WeakExpansion.Choices pool,(∏ p,WeakExpansion.weight pool W p (s p))*
        ∑ u,(sat u*∏ p,row u p (s p))*(∏ p,WeakExpansion.weight pool (X u) p (s p)) := by
  classical
  intro row
  have each (u : A) (p : P) :
      WeakExpansion.channel (y u p) (ref u p+∑ j∈pool p,W p j*X u p j)=
      ∑ s : Option (pool p),WeakExpansion.weight pool W p s*row u p s*WeakExpansion.weight pool (X u) p s := by
    rw [Fintype.sum_option]
    have h := Finset.sum_attach (pool p) (fun j => W p j*X u p j)
    cases hy : y u p <;> simp [row,hy,WeakExpansion.weight,WeakExpansion.channel,h,
      Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  simp_rw [each,Fintype.prod_sum,Finset.prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => by ring))

omit [Fintype Q] in
set_option maxRecDepth 3000 in
theorem expanded :
    contraction seat w fits matchEdge rows weak φ a =
      ∑ s : WeakExpansion.Choices rows,physical seat w fits matchEdge rows s weak φ a := by
  let W := weightAt seat w rows weak φ
  let X := bitAt seat w fits matchEdge (S:=S) a
  let ref := strong seat w fits matchEdge φ a
  let y (u : Gadget V → Local) (p : Gadget V × Fin 140) := (obs seat w matchEdge a u p).1
  have eq := distribute rows W X ref y (fun u => accepted (S:=S) u)
  apply Eq.trans eq
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg ((∏ p,WeakExpansion.weight rows W p (s p))*·)
  apply Finset.sum_congr rfl
  intro u _
  have src := choice_product rows s (X u)
  rw [src]
  apply congrArg (·*(∏ i : Hits rows s,X u i.val (selected rows s i).val))
  let γ := φ (3+4*CauchyReference.parameter (k+1+t))
  let f (g : Gadget V) := receiver γ (backgroundBias seat w fits φ a g) (fun p => (s (g,port p)).isSome)
  let z (g : Gadget V) := fun i => a (boundary matchEdge g i)
  change _ = ∏ g,rawAt (f g) (z g) (u g).1 (u g).2.1 (u g).2.2
  rw [Finset.prod_congr rfl (fun (g : Gadget V) _ => OriginalPorts.factor (f g) (z g) (u g)),
    Finset.prod_mul_distrib]
  apply congrArg ((accepted (S:=S) u)*·)
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro p _
  have same : port p.val=p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  dsimp only [f,receiver]
  have flag := congrArg (fun q : Fin 140 => (s (g,q)).isSome) same
  exact congrArg (fun cut : Bool => if cut then (if y u (g,p) then (1:S) else -1)
    else WeakExpansion.channel (y u (g,p)) (ref u (g,p))) flag.symm

variable (D : Finset (Exterior V (Free (t:=t) seat w))) (kept : ∀ e : Edge V,Sum.inl e ∈ D)
  (reg : Function.Injective (fun x : S => 16*x))
include reg

theorem residue {F : Type} [CommRing F] (r : S →+* F) (ι : Bit →+* F) :
    let pool := fullRows (t:=t) seat w
    ∃ c : Cube D.card S, (∀ x,
      (∑ a : Fiber D x,contraction seat w fits matchEdge pool (fullWeak seat w) φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V))*eval c x) ∧
      ∀ z,r (c z)=ι (CubicGadget.product (List.ofFn (fun i =>
        ports (graphPorts seat w matchEdge D kept i))) z) := by
  intro pool
  obtain ⟨c,h,red⟩ := full_residue seat w fits matchEdge D kept r ι φ reg
  exact ⟨c,fun x => (Finset.sum_congr rfl (fun (a : Fiber D x) _ =>
    expanded seat w fits matchEdge pool (fullWeak seat w) φ a.val)).trans (h x),red⟩

open BinaryGaussian PhysicalMoment

theorem selected_moment {F : Type} [Field F] (r : S →+* F) (ι : Bit →+* F) {b : ℕ}
    (modes : Fin b → Affine D.card S) (A : Fin b → Row D.card)
    (bias : ∀ i,r (modes i).1=0) (entries : ∀ i j,r ((modes i).2 j)=ι (A i j))
    (good : (gram (fun i => CubicGadget.incidence (ports (graphPorts seat w matchEdge D kept i)))).det≠0)
    (tile : gram A=0) :
    let pool := fullRows (t:=t) seat w
    let B := fun i => CubicGadget.incidence (ports (graphPorts seat w matchEdge D kept i))
    let C := crossing B A
    ∃ y : S, (∑ x : Row D.card, ((List.ofFn modes).map (fun m => SignAverage.value m x)).prod *
      ∑ a : Fiber D x,contraction seat w fits matchEdge pool (fullWeak seat w) φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)*y ∧
      r y=ι ((C.transpose*(gram B)⁻¹*C).det) := by
  intro pool B C
  obtain ⟨y,hy,hd⟩ := PhysicalResidue.selected seat w fits matchEdge D kept φ reg r ι modes A bias entries good tile
  refine ⟨y,Eq.trans (Finset.sum_congr rfl (fun (x : Row D.card) _ => ?_)) hy,hd⟩
  exact congrArg ((((List.ofFn modes).map (fun m => SignAverage.value m x)).prod)*·)
    (Finset.sum_congr rfl (fun (a : Fiber D x) _ => expanded seat w fits matchEdge pool (fullWeak seat w) φ a.val))

end ElevenTwenty.DirectWindow
#print axioms ElevenTwenty.DirectWindow.expanded
#print axioms ElevenTwenty.DirectWindow.residue
#print axioms ElevenTwenty.DirectWindow.selected_moment
