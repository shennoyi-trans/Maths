import certificates.PhysicalMarginal

namespace ElevenTwenty.WeakRemainder
open PacketColumns MatchedAssignments ColumnMarginal PhysicalAssembly StrongRows PhysicalCoordinates
  ChosenColumns PhysicalMarginal SignWick MarkedNormalization RetainedFiber SignAverage
open WeakFourier (Cube)
open scoped Classical

variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q]
  {k t : ℕ} (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)
  (rows : Gadget V × Fin 140 → Finset (Fin (256*R k t)))
  (weak : ∀ p (a : rows p),a.val.val%R k t≠row w (seat p)%R k t)

abbrev NonemptyChoice := {s : WeakExpansion.Choices rows // s ≠ fun _ => none}

omit [Fintype V] [DecidableEq V] in
private theorem occurrence (s : NonemptyChoice rows) : Nonempty (Hits rows s.val) := by
  classical
  by_contra! empty
  apply s.property
  funext p
  cases h : s.val p with
  | none => rfl
  | some a => exact (empty.false ⟨p,by simp [h]⟩).elim

/-- Every weak address outside the receiving core's residue class is
    included, whether occupied by another port or free. -/
def fullRows (p : Gadget V × Fin 140) : Finset (Fin (256*R k t)) :=
  Finset.univ.filter (fun j => j.val%R k t ≠ row w (seat p)%R k t)

omit [Fintype V] [DecidableEq V] [Fintype Q] in
theorem fullWeak (p : Gadget V × Fin 140) (a : fullRows (t:=t) seat w p) :
    a.val.val%R k t ≠ row w (seat p)%R k t := (Finset.mem_filter.mp a.property).2

variable [CommRing S] (φ : localRat →+* S)

theorem even_sum (reg : Function.Injective (fun x : S => 16*x))
    (D : Finset (Exterior V (Free (t:=t) seat w))) :
    ∃ c : Cube D.card S, ∀ x : Row D.card,
      (∑ a : Fiber D x,∑ s : NonemptyChoice rows,physical seat w fits matchEdge rows s.val weak φ a.val)=
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)) * (2 * eval c x) := by
  let C (s : NonemptyChoice rows) := actualPartition seat w rows s.val weak
  let power (s : NonemptyChoice rows) := 5*(C s).free+(1+t)*(C s).owned
  let common : S := (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V))
  have pos (s : NonemptyChoice rows) : 0<power s := by
    obtain ⟨hit⟩ := occurrence rows s
    obtain ⟨(i|i),_⟩ := (C s).ids.surjective hit
    · have := i.isLt; dsimp only [power]; omega
    · have := i.isLt; dsimp only [power]; rw [Nat.add_mul,one_mul]; omega
  choose c h using fun s : NonemptyChoice rows => physical_fiber seat w fits matchEdge rows s.val weak φ reg D
  let d (s : NonemptyChoice rows) (z : Row D.card) := (2:S)^(power s-1)*c s z
  refine ⟨fun z => ∑ s,d s z,fun x => ?_⟩
  rw [Finset.sum_comm]
  simp_rw [h]
  change (∑ s,common*2^(power s)*eval (c s) x)=common*(2*eval (fun z => ∑ s,d s z) x)
  have ev : eval (fun z => ∑ s,d s z) x =
      ∑ s : NonemptyChoice rows, (2:S)^(power s-1)*eval (c s) x := by
    simp only [eval,Finset.sum_mul,Finset.mul_sum,d,mul_assoc]
    rw [Finset.sum_comm]
  rw [ev,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have factor : (2:S)^(power s)=2*2^(power s-1) := calc
    _ = 2^(1+(power s-1)) := congrArg (fun n : ℕ => (2:S)^n) (by have := pos s; omega)
    _ = _ := by rw [pow_add,pow_one]
  rw [factor]
  ring

theorem full_even (reg : Function.Injective (fun x : S => 16*x))
    (D : Finset (Exterior V (Free (t:=t) seat w))) :
    let pool := fullRows (t:=t) seat w
    ∃ c : Cube D.card S, ∀ x : Row D.card,
      (∑ a : Fiber D x, ∑ s : NonemptyChoice pool,
        physical seat w fits matchEdge pool s.val (fullWeak seat w) φ a.val) =
      (2:S)^(Dᶜ.card+privateBits*Fintype.card (Gadget V)) * (2*eval c x) :=
  even_sum seat w fits matchEdge (fullRows seat w) (fullWeak seat w) φ reg D

end ElevenTwenty.WeakRemainder
#print axioms ElevenTwenty.WeakRemainder.even_sum
#print axioms ElevenTwenty.WeakRemainder.full_even
