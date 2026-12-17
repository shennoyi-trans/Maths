import certificates.SlotExchange
import certificates.NewtonWindow

namespace ElevenTwenty.LegalSeats
open PacketColumns MatchedAssignments LeftPackets SlotExchange TorusAdjacency
open scoped Classical
abbrev Tag := Bool × Fin 140
variable {X U V L H : Type} [LinearOrder L] {k t : ℕ}
  (digits : V ≃ U × (Fin k → X × Bool))
  (row col : Tag → X → L) (swap : Tag → X → X)
  (inv : ∀ p,Function.Involutive (swap p)) (sr : ∀ p x,row p (swap p x)=col p x)
  (sc : ∀ p x,col p (swap p x)=row p x) (upper : Tag → U → H)

def sourceOrder : (Gadget V × Fin 140) ≃ Source Tag U X k where
  toFun p := ((p.1.1,p.2),digits p.1.2)
  invFun a := ((a.1.1,digits.symm a.2),a.1.2)
  left_inv := by rintro ⟨⟨b,v⟩,p⟩; simp
  right_inv := by rintro ⟨⟨b,p⟩,a⟩; simp

abbrev Packet := Copy (U:=U) (k:=k) row col
abbrev Key (L H : Type) (k : ℕ) := (Tag × H × (Fin k → L × L)) × Fin (2^k)

noncomputable def source (p : Gadget V × Fin 140) : Key L H k :=
  key row col upper (sourceOrder digits p)

def tag (q : Packet (U:=U) (k:=k) row col) : Tag := q.val.1

/-- The two key fibers are constructed from the same original torus location
    at every role, followed by that role's own reversible ordering of low digits. -/
noncomputable def initial (c : Key L H k) :
    {p // source digits row col upper p=c} ≃ {s // destKey row col upper s=c} :=
  ((sourceOrder digits).subtypeEquiv (fun _ => Iff.rfl)).trans (fibers row col swap inv sr sc upper c)

section Installed
variable {x y : ℕ} [Fintype U] [Fintype X]
  (decomp : Location x y ≃ U × (Fin k → X × Bool))
  {S F : Type} [CommRing S] [Field F] (φ : StrongRows.localRat →+* S)
  (res : S →+* F) (embed : SignWick.Bit →+* F)

theorem newton
    (shuffle : ∀ c : Key L H k,Equiv.Perm {s // destKey row col upper s=c})
    (win : Packet (U:=U) (k:=k) row col → ℕ)
    (fits : ∀ s : Packet row col × Fin (K k),PacketColumns.row win s<256*R k t)
    (reg : Function.Injective (fun z : S => 16*z)) :
    let src := source decomp row col upper
    let dst := destKey (k:=k) row col upper
    let perm := fun c => (initial decomp row col swap inv sr sc upper c).trans (shuffle c)
    let place := seatOfPools src dst perm
    let groups := tag (U:=U) (k:=k) row col
    let tiles := graphPackets groups
    let full := graph_pure place groups (installed_roles src dst perm
      (fun c : Key L H k => c.1.1) groups (fun _ => rfl) (fun _ => rfl))
    tiles.card*K k=2^(x+y)*3 ∧ ∀ (b : ℕ) (p : Fin b → tiles) (n : Fin b → Fin (K k)),
      NewtonWindow.Formula place win fits (TorusWindow.matching (TorusWindow.shifts x y)) tiles full φ res embed p n := by
  intro src dst perm place groups tiles full
  exact NewtonWindow.installed φ res embed src dst perm (fun c : Key L H k => c.1.1) groups
    (fun _ => rfl) (fun _ => rfl) win fits reg
end Installed
end ElevenTwenty.LegalSeats
#print axioms ElevenTwenty.LegalSeats.initial
#print axioms ElevenTwenty.LegalSeats.newton
