import certificates.UnaryCompletion
import certificates.NewtonWindow

namespace ElevenTwenty.CompletedWindow
open PacketColumns MatchedAssignments ColumnMarginal PhysicalCoordinates RetainedFiber SignWick
  SATNetwork DirectWindow MarkedNormalization WeakRemainder PhysicalMoment BinaryGaussian NewtonWindow
open scoped Classical

abbrev RowState := (Fin PhysicalWalsh.order.length → Bool) × (Fin 46 → Bool)

def mixed (V F : Type) :
    ((Internal V ⊕ Noninternal V F → Bit) × (Gadget V → RowState)) ≃
    ((Noninternal V F → Bit) × (Gadget V → Local)) where
  toFun ar := (fun e => ar.1 (.inr e),fun g =>
    ((ar.2 g).1,(fun i => decide (ar.1 (.inl (g,i))=1)),(ar.2 g).2))
  invFun au := (Sum.elim (fun (g,i) => if (au.2 g).2.1 i then 1 else 0) au.1,
    fun g => ((au.2 g).1,(au.2 g).2.2))
  left_inv := by
    rintro ⟨a,u⟩
    refine Prod.ext ?_ rfl
    funext c
    cases c with
    | inr => rfl
    | inl c =>
      change (if decide (a (.inl c)=1) then (1:Bit) else 0) = _
      have hb : ∀ b : Bit,(if decide (b=1) then (1:Bit) else 0)=b := by decide
      exact hb _
  right_inv := by
    rintro ⟨a,u⟩
    refine Prod.ext rfl ?_
    funext g
    refine Prod.ext rfl ?_
    refine Prod.ext ?_ rfl
    funext i
    change decide ((if (u g).2.1 i then (1:Bit) else 0)=1) = _
    cases (u g).2.1 i <;> decide

variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (win : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row win s<256*R k t) (M : Fin 3 → Equiv.Perm V)
  (φ : StrongRows.localRat →+* S)

noncomputable def active (a : Noninternal V (Free (t:=t) seat win) → Bit) (u : Gadget V → Local) : S :=
  accepted u * ∏ p : Gadget V × Fin 140,
    WeakExpansion.channel (obs seat win M a u p).1 (strong seat win fits M φ a u p +
      ∑ j ∈ fullRows (t:=t) seat win p,
        weightAt seat win (fullRows seat win) (fullWeak seat win) φ p j *
        bitAt seat win fits M a u p j)

variable {U C' P' : Type} [Fintype U] [Fintype C'] [Fintype P']
  (f : C' × Bool ≃ P')
  (idle : ((Address Q k t ⊕ Idle V (Background (t:=t) seat win)) ⊕ P' → Bit) →
    (Gadget V → RowState) → U → S)

noncomputable def moment (obsWeight : (Noninternal V (Free (t:=t) seat win) → Bit) → S) :=
  UnaryCompletion.raw (wiring seat win fits M) f
    (fun a rows =>
      let au := mixed V (Free (t:=t) seat win) (a,rows)
      obsWeight au.1 * active seat win fits M φ au.1 au.2) idle

theorem moment_eq (obsWeight : (Noninternal V (Free (t:=t) seat win) → Bit) → S) :
    moment seat win fits M φ f idle obsWeight = (2:S)^Fintype.card C' *
      ∑ a,obsWeight a * contraction seat win fits M (fullRows seat win) (fullWeak seat win) φ a := by
  unfold moment
  rw [UnaryCompletion.eliminate]
  apply congrArg ((2:S)^Fintype.card C' * ·)
  let calcTerm (au : (Noninternal V (Free (t:=t) seat win) → Bit) × (Gadget V → Local)) :=
    obsWeight au.1 * active seat win fits M φ au.1 au.2
  let E := mixed V (Free (t:=t) seat win)
  trans (∑ a,∑ h,calcTerm (E (a,h)))
  · apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro a _
    rfl
  refine Eq.trans (Fintype.sum_prod_type (fun ar => calcTerm (E ar))).symm ?_
  refine Eq.trans (E.sum_comp calcTerm) ?_
  refine Eq.trans (Fintype.sum_prod_type calcTerm) ?_
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.mul_sum Finset.univ (active seat win fits M φ a) (obsWeight a)).symm

open LeftPackets
variable (T : Finset Q) (full : ∀ q ∈ T,pure seat q)
  {F : Type} [Field F] (res : S →+* F) (embed : Bit →+* F)
  {n : ℕ} (pack : Fin n → T) (deg : Fin n → Fin (K k))

omit [DecidableEq V] in
theorem normalization_count (D : Finset (Exterior V (Free (t:=t) seat win))) (extra : Type) [Fintype extra] :
    Fintype.card extra+(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)+
      68*Fintype.card (Gadget V)=Fintype.card (Column V (Background (t:=t) seat win) ⊕ extra) := by
  rw [Fintype.card_sum,← Fintype.card_congr (columns V (Free (t:=t) seat win))]
  have h := Finset.card_compl_add_card D
  simp only [Fintype.card_sum,Fintype.card_prod,Internal,PrivateIndex,Fintype.card_fin] at *
  unfold privateBits
  omega

def Formula : Prop :=
  let D := retain seat win fits M T full
  let B := vertexRows seat win fits M T full
  let C := crossing B (modeRows seat win fits M T full pack deg)
  ∃ z : S,moment seat win fits M φ f idle
    (fun a => ∏ i,physicalMode seat win fits M T full a (pack i) (deg i)) =
    (2:S)^(Fintype.card C'+(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card))*z ∧
    res z=embed ((C.transpose*(gram B)⁻¹*C).det)

theorem lift_moment (h : NewtonWindow.Formula seat win fits M T full φ res embed pack deg) :
    Formula seat win fits M φ f idle T full res embed pack deg := by
  obtain ⟨z,hz,hd⟩ := h
  refine ⟨z,?_,hd⟩
  rw [moment_eq,hz,← mul_assoc,← pow_add]

open TorusAdjacency (Location)
theorem installed {x y : ℕ} {Key : Type}
    (src : Gadget (Location x y) × Fin 140 → Key) (dst : Q × Fin (K k) → Key)
    (perm : ∀ key,{p // src p=key} ≃ {s // dst s=key})
    (project : Key → Bool × Fin 140) (tag : Q → Bool × Fin 140)
    (hs : ∀ p,project (src p)=(p.1.1,p.2)) (hd : ∀ s,project (dst s)=tag s.1)
    (w : Q → ℕ) (fit : ∀ s : Q × Fin (K k),row w s<256*R k t)
    (reg : Function.Injective (fun z : S => 16*z)) :
    let place := seatOfPools src dst perm
    let tiles := graphPackets tag
    let left := graph_pure place tag (installed_roles src dst perm project tag hs hd)
    tiles.card*K k=2^(x+y)*3 ∧ ∀ (idleRows : ((Address Q k t ⊕
      Idle (Location x y) (Background (t:=t) place w)) ⊕ P' → Bit) →
      (Gadget (Location x y) → RowState) → U → S)
      (b : ℕ) (p : Fin b → tiles) (n : Fin b → Fin (K k)),
      Formula place w fit (TorusWindow.matching (TorusWindow.shifts x y)) φ f idleRows
        tiles left res embed p n := by
  intro place tiles left
  have h := NewtonWindow.installed φ res embed src dst perm project tag hs hd w fit reg
  refine ⟨h.1,?_⟩
  intro idles b p n
  exact lift_moment _ _ _ _ _ f idles _ _ res embed p n (h.2 b p n)

end ElevenTwenty.CompletedWindow
#print axioms ElevenTwenty.CompletedWindow.moment_eq
#print axioms ElevenTwenty.CompletedWindow.lift_moment
#print axioms ElevenTwenty.CompletedWindow.normalization_count
#print axioms ElevenTwenty.CompletedWindow.installed
