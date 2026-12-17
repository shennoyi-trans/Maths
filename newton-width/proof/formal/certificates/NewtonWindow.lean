import certificates.TorusWindow
import certificates.LeftPackets
import certificates.PacketNewton

namespace ElevenTwenty.NewtonWindow
open PacketColumns MatchedAssignments ColumnMarginal PhysicalCoordinates RetainedFiber
  SignWick CoreCharacters PhysicalResidue BinaryGaussian PhysicalMoment LeftPackets
  WeakRemainder SignAverage MarkedNormalization

open scoped Classical
variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (win : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row win s < 256*R k t)
  (M : Fin 3 → Equiv.Perm V) (T : Finset Q) (full : ∀ q ∈ T,pure seat q)

private theorem length (k t : ℕ) : 256*R k t=2^(k+t+8)+2^(k+t+8) := by
  simp only [R,pow_add,pow_one]; ring

private theorem degree (b : Fin (K k)) : 2*b.val<2^(k+t+8) := by
  have less := b.isLt
  have one : 1 ≤ 2^t := Nat.two_pow_pos _
  have hi : 2^k ≤ 2^k*2^t := Nat.le_mul_of_pos_right _ one
  unfold K at less
  rw [pow_add,pow_add]
  omega

noncomputable def physicalMode (a : Noninternal V (Free (t:=t) seat win) → Bit)
    (q : T) (b : Fin (K k)) : S :=
  2 * ∑ h : Fin (256*R k t), (h.val.choose (2*b.val) : S) *
    (if a (visible (addressEmbedding seat win fits M T full (q,h)))=1 then 1 else 0)

omit [DecidableEq V] [Fintype Q] in
private theorem observable (q : T) (b : Fin (K k))
    (x : Row (retain seat win fits M T full).card) (a : Fiber (retain seat win fits M T full) x) :
    value (PacketNewton.affine (S:=S) (indices seat win fits M T full) q (2*b.val)) x =
      physicalMode seat win fits M T full a.val q b := by
  rw [PacketNewton.actual]
  unfold PacketNewton.twiceNewton physicalMode
  apply congrArg ((2:S)*·)
  apply Finset.sum_congr rfl
  intro h _
  let E := addressEmbedding seat win fits M T full
  let e : retain seat win fits M T full :=
    ⟨E (q,h),Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(q,h),Finset.mem_univ _,rfl⟩)⟩
  have eq := a.property e
  rw [show a.val (visible (E (q,h)))=x (indices seat win fits M T full (q,h)) from eq]

variable (φ : StrongRows.localRat →+* S) {F : Type} [Field F] (res : S →+* F) (embed : Bit →+* F)
  {n : ℕ} (pack : Fin n → T) (deg : Fin n → Fin (K k))

omit [DecidableEq V] in
private theorem unpartition {A : Type} [Fintype A] (D : Finset (Exterior V A))
    (f : (Noninternal V A → Bit) → S) :
    (∑ a,f a) = ∑ x : Row D.card,∑ a : Fiber D x,f a.val := by
  let restriction (a : Noninternal V A → Bit) : Row D.card :=
    fun j => a (visible ((orderD D).symm j).val)
  rw [← Fintype.sum_fiberwise restriction f]
  apply Finset.sum_congr rfl
  intro x _
  let E : {a // restriction a=x} ≃ Fiber D x := Equiv.subtypeEquivRight (fun a => by
    constructor
    · intro h e
      simpa [restriction] using congrFun h (orderD D e)
    · intro h
      funext j
      simpa [restriction] using h ((orderD D).symm j))
  exact E.sum_comp (fun a => f a.val)

noncomputable def vertexRows :=
  fun i => CubicGadget.incidence (ports (graphPorts seat win M
    (retain seat win fits M T full) (kept seat win fits M T full) i))

noncomputable def modeRows :=
  fun i => PacketNewton.binary (indices seat win fits M T full) (pack i) (2*(deg i).val)

omit [DecidableEq V] [Fintype Q] in
theorem core_entry (i : Fin n) (v : V) (r : Fin 3) (covered : (seat (leftPort v r)).1 ∈ T) :
    modeRows seat win fits M T full pack deg i (orderD (retain seat win fits M T full)
      ⟨.inl (v,r),kept seat win fits M T full _⟩) =
      if pack i=⟨(seat (leftPort v r)).1,covered⟩
        then (((seat (leftPort v r)).2.val.choose (deg i).val) : Bit) else 0 := by
  rw [← graph_index seat win fits M T full v r covered]
  unfold modeRows
  rw [PacketNewton.slot_entry,coreSlot_val]
  simp only [row,K,NewtonGram.odd_window_entry k _ _ _ (deg i).isLt]

omit [DecidableEq V] [Fintype Q] in
theorem crossing_entry (cover : ∀ v r,(seat (leftPort v r)).1 ∈ T)
    (i : Fin (Fintype.card (Gadget V))) (j : Fin n) :
    crossing (vertexRows seat win fits M T full) (modeRows seat win fits M T full pack deg) i j =
      ∑ r : Fin 3,
        let v := (edgeAt M ((Fintype.equivFin (Gadget V)).symm i) r).1
        let s := seat (leftPort v r)
        if pack j=⟨s.1,cover v r⟩ then (s.2.val.choose (deg j).val : Bit) else 0 := by
  unfold vertexRows
  rw [TorusWindow.crossing_row]
  apply Finset.sum_congr rfl
  intro r _
  exact core_entry seat win fits M T full pack deg j _ r (cover _ r)

/-- Raw doubled Newton forms of the actual packet bits against the complete
    direct channel product. Mode lists need not be disjoint or exhaustive. -/
def Formula : Prop :=
  let D := retain seat win fits M T full
  let pool := fullRows (t:=t) seat win
  let B := vertexRows seat win fits M T full
  let A := modeRows seat win fits M T full pack deg
  let C := crossing B A
  ∃ z : S, (∑ a : Noninternal V (Free (t:=t) seat win) → Bit,
    (∏ i,physicalMode seat win fits M T full a (pack i) (deg i)) *
    DirectWindow.contraction seat win fits M pool (fullWeak seat win) φ a) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)*z ∧
      res z=embed ((C.transpose*(gram B)⁻¹*C).det)

theorem of_graph_det (reg : Function.Injective (fun z : S => 16*z))
    (good : (gram (vertexRows seat win fits M T full)).det≠0) :
    Formula seat win fits M T full φ res embed pack deg := by
  let D := retain seat win fits M T full
  let idx := indices seat win fits M T full
  let A := modeRows seat win fits M T full pack deg
  let modes (i : Fin n) := PacketNewton.affine (S:=S) idx (pack i) (2*(deg i).val)
  have h := DirectWindow.selected_moment seat win fits M φ D (kept seat win fits M T full) reg
    res embed modes A (fun i => PacketNewton.bias idx res embed _ (length k t) _ _ (degree (deg i)))
    (fun i j => PacketNewton.entries idx res embed _ _ j) good
    (PacketNewton.orthogonal idx pack _ _ (length k t) (fun i => degree (deg i)))
  obtain ⟨z,raw,red⟩ := h
  refine ⟨z,Eq.trans ?_ raw,red⟩
  rw [unpartition D]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (·*_)
  rw [List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact (observable seat win fits M T full (pack i) (deg i) x a).symm

open TorusAdjacency (Location)
theorem dyadic {x y : ℕ} (place : Seats (Gadget (Location x y)) Q k) (w : Q → ℕ)
    (fit : ∀ s : Q × Fin (K k), row w s < 256*R k t)
    (tiles : Finset Q) (left : ∀ q ∈ tiles,pure place q)
    (p : Fin n → tiles) (b : Fin n → Fin (K k)) (reg : Function.Injective (fun z : S => 16*z)) :
    Formula place w fit (TorusWindow.matching (TorusWindow.shifts x y)) tiles left φ res embed p b := by
  apply of_graph_det
  · exact reg
  · exact TorusWindow.dyadic_det place w _ _

/-- Each independent complete-key pool is installed separately. The projection
    to a side and a port number selects exactly the left graph packets. -/
theorem installed {x y : ℕ} {Key : Type}
    (src : Gadget (Location x y) × Fin 140 → Key) (dst : Q × Fin (K k) → Key)
    (perm : ∀ key,{p // src p=key} ≃ {s // dst s=key})
    (project : Key → Bool × Fin 140) (tag : Q → Bool × Fin 140)
    (hs : ∀ p,project (src p)=(p.1.1,p.2)) (hd : ∀ s,project (dst s)=tag s.1)
    (w : Q → ℕ) (fit : ∀ s : Q × Fin (K k),row w s<256*R k t)
    (reg : Function.Injective (fun z : S => 16*z)) :
    let place := seatOfPools src dst perm
    let tiles := graphPackets tag
    let full := graph_pure place tag (installed_roles src dst perm project tag hs hd)
    tiles.card*K k=2^(x+y)*3 ∧ ∀ (b : ℕ) (p : Fin b → tiles) (n : Fin b → Fin (K k)),
      Formula place w fit (TorusWindow.matching (TorusWindow.shifts x y)) tiles full φ res embed p n := by
  intro place tiles allLeft
  constructor
  · have cover := graph_covered place tag (installed_roles src dst perm project tag hs hd)
    simpa [TorusAdjacency.Location,pow_add,ZMod.card] using mode_count place tiles allLeft cover
  · intro b p n
    exact dyadic φ res embed place w fit tiles allLeft p n reg

end ElevenTwenty.NewtonWindow
#print axioms ElevenTwenty.NewtonWindow.dyadic
#print axioms ElevenTwenty.NewtonWindow.core_entry
#print axioms ElevenTwenty.NewtonWindow.crossing_entry
#print axioms ElevenTwenty.NewtonWindow.installed
