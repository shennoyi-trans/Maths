import certificates.RootDigits
import certificates.LegalSeats

namespace ElevenTwenty.RootPlacement
open RootDigits PacketColumns MatchedAssignments LeftPackets SlotExchange
open LegalSeats (Tag)
open scoped Classical

abbrev UpperData (f h : ℕ) := Fin (2^f) × (Fin h → Digit)
abbrev UpperKey (h : ℕ) := (Fin h → Label × Label) × Fin (2^h)

section CoordinateForms
variable {F : Type} [Field F] (enc : F ≃ Label)
abbrev SeedSpace (F : Type) := F × F × F
def codec : SeedSpace F ≃ Seed := Equiv.prodCongr enc (Equiv.prodCongr enc enc)
variable (R C : SeedSpace F →ₗ[F] F) (i j : SeedSpace F)
def readForm (R : SeedSpace F →ₗ[F] F) (x : Seed) := enc (R ((codec enc).symm x))
def exchangeDigit (x : Seed) := codec enc (exchange R C i j ((codec enc).symm x))

theorem exchange_spec (h : R i*C j-R j*C i≠0) :
    Function.Involutive (exchangeDigit enc R C i j) ∧ ∀ x,
      readForm enc R (exchangeDigit enc R C i j x)=readForm enc C x ∧
      readForm enc C (exchangeDigit enc R C i j x)=readForm enc R x := by
  constructor
  · intro x
    simp [exchangeDigit,involutive R C i j h _]
  · intro x
    obtain ⟨a,b⟩ := labels R C i j h ((codec enc).symm x)
    simp [exchangeDigit,readForm,a,b]
end CoordinateForms

variable (r c : Tag → Seed → Label)
noncomputable def upper {f h : ℕ} (p : Tag) (v : UpperData f h) : UpperKey h :=
  (fun i => pair r c p (v.2 i),(word h).symm fun i => orientation r c p (v.2 i))

/-- Each actual higher bit in the row address (offset 1) or column address
    (offset 2) reads exactly the corresponding low-slot or upper-window bit. -/
theorem address_bit {k : ℕ} (w : ℕ) (j : Fin (K k)) {b : ℕ} (hb : b<4) (n : ℕ) :
    (4*(w*K k+j.val)+b).testBit (n+2)=
      if n<k then j.val.testBit n else w.testBit (n-k) := by
  have outer := Nat.testBit_two_pow_mul_add (w*K k+j.val) (i:=2) (b:=b) hb (n+2)
  have inner := Nat.testBit_two_pow_mul_add w (i:=k) j.isLt n
  simpa [K, Nat.mul_comm w (2^k)] using outer.trans (by simpa [K,Nat.mul_comm w (2^k)] using inner)

theorem decoded_pair (p : Tag) (x : Digit) :
    let bit := orientation r c p x
    let labels := pair r c p x
    (if bit then labels.2 else labels.1, if bit then labels.1 else labels.2)=(r p x.1,c p x.1) := by
  rcases lt_trichotomy (r p x.1) (c p x.1) with h|h|h
  · simp [orientation,pair,h.ne,not_lt_of_gt h,min_eq_left h.le,max_eq_right h.le]
  · cases tie : x.2 <;> simp [orientation,pair,h,tie]
  · simp [orientation,pair,Ne.symm h.ne,h,min_eq_right h.le,max_eq_left h.le]

abbrev Packet (f k h : ℕ) := LegalSeats.Packet (U:=UpperData f h) (k:=k) r c
noncomputable def window {f k h : ℕ} (q : Packet r c f k h) : ℕ :=
  (upper r c q.val.1 q.val.2.1).2.val

theorem fits {f k t : ℕ} (s : Packet r c f k (t+8) × Fin (K k)) :
    row (window r c) s < 256*R k t := by
  have hw : window r c s.1 + 1 ≤ 2^(t+8) := (upper r c s.1.val.1 s.1.val.2.1).2.isLt
  have hs := s.2.isLt
  have hi : window r c s.1 * K k + s.2.val < 2^(t+8) * K k :=
    (Nat.add_lt_add_left hs _).trans_le (by
      simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right (K k) hw)
  have he : 256*R k t = 2*(2^(t+8)*K k) := by
    unfold R K
    rw [pow_add 2 (k+1) t,pow_succ,pow_add 2 t 8]
    ring
  rw [he]
  unfold row
  omega

variable (swap : Tag → Seed → Seed) (inv : ∀ p, Function.Involutive (swap p))
  (sr : ∀ p x, r p (swap p x)=c p x) (sc : ∀ p x, c p (swap p x)=r p x)

theorem newton {f k t : ℕ} {S F : Type} [CommRing S] [Field F]
    (φ : StrongRows.localRat →+* S) (res : S →+* F) (embed : SignWick.Bit →+* F)
    (shuffle : ∀ key : LegalSeats.Key Label (UpperKey (t+8)) k,
      Equiv.Perm {s : Packet r c f k (t+8) × Fin (K k) // destKey r c (upper r c) s=key})
    (reg : Function.Injective (fun z : S => 16*z)) :
    let d := k+(t+8)
    let src := LegalSeats.source (decomp f k (t+8)) r c (upper r c)
    let dst := destKey (k:=k) (U:=UpperData f (t+8)) r c (upper r c)
    let perm := fun key => (LegalSeats.initial (decomp f k (t+8)) r c swap inv sr sc (upper r c) key).trans (shuffle key)
    let place := seatOfPools src dst perm
    let groups := LegalSeats.tag (U:=UpperData f (t+8)) (k:=k) r c
    let tiles := graphPackets groups
    let full := graph_pure place groups (installed_roles src dst perm
      (fun key : LegalSeats.Key Label (UpperKey (t+8)) k => key.1.1) groups (fun _ => rfl) (fun _ => rfl))
    tiles.card*K k=2^(6*d+(f+13*d))*3 ∧ ∀ (b : ℕ) (p : Fin b → tiles) (n : Fin b → Fin (K k)),
      NewtonWindow.Formula place (window r c) (fits r c) (TorusWindow.matching (TorusWindow.shifts (6*d) (f+13*d))) tiles full φ res embed p n := by
  exact LegalSeats.newton r c swap inv sr sc (upper r c) (decomp f k (t+8)) φ res embed shuffle
    (window r c) (fits r c) reg

end ElevenTwenty.RootPlacement
#print axioms ElevenTwenty.RootPlacement.exchange_spec
#print axioms ElevenTwenty.RootPlacement.address_bit
#print axioms ElevenTwenty.RootPlacement.decoded_pair
#print axioms ElevenTwenty.RootPlacement.fits
#print axioms ElevenTwenty.RootPlacement.newton
