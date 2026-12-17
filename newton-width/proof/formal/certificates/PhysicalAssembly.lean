import certificates.PhysicalSource

namespace ElevenTwenty.PhysicalAssembly
open PacketColumns MatchedAssignments PhysicalSource

variable {V Q : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)

noncomputable def seatOwner (j : Address Q k t) : Option (Gadget V) :=
  match (inventory seat w fits).symm j with
  | .inl p => some p.1
  | .inr (.inl (p,_)) => some p.1
  | .inr (.inr _) => none

/-- The two kinds of state summed inside an unmarked gadget. -/
def privateOwner {F : Type} : Column V (((Gadget V × Fin 140) × Fin 255) ⊕ F) → Option (Gadget V)
  | .inl (g,_) => some g
  | .inr (.inr (.inr (.inl ((g,p),_)))) => if p.val<136 then some g else none
  | _ => none

private theorem core_own (p : Gadget V × Fin 140) (g : Gadget V)
    (h : privateOwner (read seat w fits matchEdge (inventory seat w fits (.inl p)))=some g) :
    p.1=g := by
  obtain ⟨tag,rfl⟩ := (corePorts matchEdge).surjective p
  rcases tag with ⟨⟨a,i⟩,b⟩ | ⟨⟨a,i⟩,b⟩ | a
  · change privateOwner (read seat w fits matchEdge
      (inventory seat w fits (.inl (a,roles (.inl (i,b)))))) = some g at h
    rw [read_internal] at h
    exact Option.some.inj h
  · cases b
    · change privateOwner (read seat w fits matchEdge
        (inventory seat w fits (.inl ((false,a),roles (.inr (some i))))))=some g at h
      have eq : read seat w fits matchEdge (inventory seat w fits
          (.inl ((false,a),roles (.inr (some i))))) = .inr (.inl (a,i)) :=
        read_graph seat w fits matchEdge a i false
      rw [eq] at h
      contradiction
    · change privateOwner (read seat w fits matchEdge
        (inventory seat w fits (.inl ((true,matchEdge i a),roles (.inr (some i))))))=some g at h
      have eq : read seat w fits matchEdge (inventory seat w fits
          (.inl ((true,matchEdge i a),roles (.inr (some i))))) = .inr (.inl (a,i)) :=
        read_graph seat w fits matchEdge a i true
      rw [eq] at h
      contradiction
  · change privateOwner (read seat w fits matchEdge
      (inventory seat w fits (.inl (a,roles (.inr none)))))=some g at h
    rw [read_fourth] at h
    contradiction

theorem owner_sound (j : Address Q k t) (g : Gadget V)
    (h : privateOwner (read seat w fits matchEdge j)=some g) : seatOwner seat w fits j=some g := by
  obtain ⟨tag,rfl⟩ := (inventory seat w fits).surjective j
  unfold seatOwner
  rw [Equiv.symm_apply_apply]
  rcases tag with p | ⟨⟨a,p⟩,i⟩ | free
  · exact congrArg some (core_own seat w fits matchEdge p g h)
  · rw [read_off] at h
    simp only [privateOwner] at h
    split at h
    · exact h
    · contradiction
  · change privateOwner (read seat w fits matchEdge free.val)=some g at h
    rw [read_free] at h
    contradiction

def Marked {H : Type} (receiver : H → Gadget V) (source : H → Address Q k t) (g : Gadget V) :=
  (∃ i, receiver i=g) ∨ ∃ i, seatOwner seat w fits (source i)=some g

theorem sealed_unread {H : Type} (receiver : H → Gadget V) (source : H → Address Q k t)
    {g : Gadget V} (closed : ¬Marked seat w fits receiver source g) (i : H) :
    receiver i≠g ∧ privateOwner (read seat w fits matchEdge (source i))≠some g :=
  ⟨fun e => closed (.inl ⟨i,e⟩),fun h => closed (.inr ⟨i,owner_sound seat w fits matchEdge _ _ h⟩)⟩

variable {S H F : Type} [CommRing S] [Fintype H] [Fintype V] [DecidableEq V]

def value {U : Gadget V → Type} (inside : ∀ g, U g → Fin 68 → S)
    (outside : Edge V ⊕ Idle V F → S) (u : ∀ g,U g) : Column V F → S
  | .inl (g,i) => inside g (u g) i
  | .inr c => outside c

def external (outside : Edge V ⊕ Idle V F → S) : Column V F → S
  | .inl _ => 1
  | .inr c => outside c

def insertion (g : Gadget V) (x : Fin 68 → S) : Column V F → S
  | .inl (g',i) => if g'=g then x i else 1
  | .inr _ => 1

/-- The Eq2 internal source is evaluated at the same core state as every
    other incidence of that column. Observation multiplicities are untouched. -/
theorem collect {U : Gadget V → Type} [∀ g,Fintype (U g)]
    (source : H → Address Q k t) (inside : ∀ g, U g → Fin 68 → S)
    (outside : Edge V ⊕ Idle V (Background (t:=t) seat w) → S)
    (satRows : ∀ g, U g → S) :
    let col := fun i => read seat w fits matchEdge (source i)
    (∑ u : ∀ g,U g, (∏ g,satRows g (u g)) * ∏ i, value inside outside u (col i)) =
      (∏ i,external outside (col i)) * ∏ g, ∑ s,
        satRows g s * ∏ i,insertion g (inside g s) (col i) := by
  classical
  intro col
  have factor (u : ∀ g,U g) (c : Column V (Background (t:=t) seat w)) :
      value inside outside u c = external outside c * ∏ g,insertion g (inside g (u g)) c := by
    rcases c with ⟨g,j⟩ | c
    · simp [value,external,insertion,Finset.prod_ite_eq]
    · simp [value,external,insertion]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [factor]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i g => insertion g (inside g (u g)) (col i))]
  ac_rfl

open MarkedNormalization SignWick SignAverage WeakFourier StrongRows WalshMultiaffine

/-- The occupied inputs name an original core port and a true band.
    The band is allowed to be the matched one. -/
structure Profile (G Q : Type) {k t : ℕ} (seat : Seats G Q k) (w : Q → ℕ) (f o : ℕ) where
  dst₀ : Fin f → G × Fin 140
  dst₁ : Fin o → G × Fin 140
  freeAt : Fin f → Free (t:=t) seat w
  ownedAt : Fin o → (G × Fin 140) × Fin 256
  packet₀ : ∀ i, (seat (dst₀ i)).1=(freeAt i).val.1
  packet₁ : ∀ i, (seat (dst₁ i)).1=(seat (ownedAt i).1).1
  weak₁ : ∀ i, (address (t:=t) seat w (ownedAt i).1 (ownedAt i).2).2.val % R k t ≠
    row w (seat (dst₁ i)) % R k t

namespace Profile
variable {G : Type} {seat' : Seats G Q k} {w' : Q → ℕ} {f o : ℕ}
  (P : Profile G Q (t:=t) seat' w' f o)

def marks [DecidableEq G] : Finset G := Finset.univ.image (fun i => (P.dst₀ i).1) ∪
  (Finset.univ.image (fun i => (P.dst₁ i).1) ∪ Finset.univ.image (fun i => (P.ownedAt i).1.1))

theorem card_marks [DecidableEq G] : P.marks.card ≤ f+2*o := by
  unfold marks
  apply (Finset.card_union_le ..).trans
  have H {n : ℕ} (g : Fin n → G) : (Finset.univ.image g).card≤n := by
    simpa using (Finset.card_image_le (s:=Finset.univ) (f:=g))
  exact (Nat.add_le_add (H _) ((Finset.card_union_le ..).trans (Nat.add_le_add (H _) (H _)))).trans
    (by omega)

end Profile

variable {f o : ℕ} (P : Profile (Gadget V) Q (t:=t) seat w f o)

omit [Fintype V] [DecidableEq V] in
private theorem freeWeak (i : Fin f) : (P.freeAt i).val.2.val % R k t ≠ row w (seat (P.dst₀ i)) % R k t :=
  ((free_iff seat w (P.freeAt i).val).mp (P.freeAt i).property) _ (P.packet₀ i)

noncomputable def freeWeight (φ : localRat →+* S) (i : Fin f) : S :=
  φ (WeakCauchy.coefficient (k+1+t) (row w (seat (P.dst₀ i))) (P.freeAt i).val.2.val
    (freeWeak seat w P i))

noncomputable def ownedWeight (φ : localRat →+* S) (i : Fin o) : S :=
  φ (WeakCauchy.coefficient (k+1+t) (row w (seat (P.dst₁ i)))
    (address (t:=t) seat w (P.ownedAt i).1 (P.ownedAt i).2).2.val (P.weak₁ i))

/-- Raw common factor with the actual coefficients, with the number of
    marked gadgets computed from the chosen port addresses. -/
theorem window_term {d extra q : ℕ} (φ : localRat →+* S)
    (reg : Function.Injective (fun x : S => 16*x)) (hq : q≤f+o)
    (band : Fin P.marksᶜ.card → Port → Fin 256)
    (v : Fin P.marksᶜ.card → Port → signRing (d+(extra+privateBits*P.marks.card)) S)
    (sp : Fin P.marksᶜ.card → Fin 4 → Fin (d+(extra+privateBits*P.marks.card)))
    (p : Fin P.marks.card → Fin 4 → Fin (d+(extra+privateBits*P.marks.card)))
    (F : Fin P.marks.card → Row 4 → Cube (d+(extra+privateBits*P.marks.card)) S)
    (tables : ∀ i y, Integral (F i y))
    (src : Fin q → Fin (d+(extra+privateBits*P.marks.card))) (b : Fin q → Bit) :
    let value (x : Row (d+(extra+privateBits*P.marks.card))) :=
      ((∏ i,freeWeight seat w P φ i)*(∏ i,ownedWeight seat w P φ i)) *
      (sealedValue φ (k+1+t) band v sp x * (∏ i,F i (fun j => x (p i j)) x) *
        ∏ i,(if x (src i)=b i then 1 else 0))
    ∃ c : Cube d S, ∀ x, (∑ y,value (Fin.append x y)) =
      (2:S)^(extra+privateBits*Fintype.card (Gadget V)) * 2^(5*f+(1+t)*o) * eval c x := by
  classical
  have h₀ (i : Fin f) : (2:S)^10 ∣ freeWeight seat w P φ i := by
    simpa only [(P.freeAt i).property,↓reduceIte,freeWeight] using
      (source_divisor seat w φ _ _ (P.packet₀ i) (freeWeak seat w P i))
  have h₁ (i : Fin o) : (2:S)^(10+t) ∣ ownedWeight seat w P φ i := by
    have hit : address (t:=t) seat w (P.ownedAt i).1 (P.ownedAt i).2 ∈
        Set.range (fun x : (Gadget V × Fin 140) × Fin 256 => address seat w x.1 x.2) :=
      ⟨P.ownedAt i,rfl⟩
    simpa only [hit,↓reduceIte,ownedWeight] using
      (source_divisor seat w φ _ _ (P.packet₁ i) (P.weak₁ i))
  simpa only [Finset.card_compl_add_card] using
    (common_factor φ reg (k+1+t) band v sp P.card_marks hq _ _ h₀ h₁ p F tables src b)

end ElevenTwenty.PhysicalAssembly
#print axioms ElevenTwenty.PhysicalAssembly.owner_sound
#print axioms ElevenTwenty.PhysicalAssembly.sealed_unread
#print axioms ElevenTwenty.PhysicalAssembly.collect
#print axioms ElevenTwenty.PhysicalAssembly.Profile.card_marks
#print axioms ElevenTwenty.PhysicalAssembly.window_term
