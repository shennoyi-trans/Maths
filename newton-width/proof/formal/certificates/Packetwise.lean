import certificates.PacketTargetConstant
import certificates.UnaryCompletion

namespace ElevenTwenty.Packetwise
open MvPolynomial
open scoped Classical
variable {R A U T Q : Type} [CommRing R] [Fintype A] [Fintype U] [Fintype T] [Fintype Q] [DecidableEq Q]

private noncomputable def summed (f : U → MvPolynomial T R) :=
  ∑ v : U → Bool,∏ i,WeakExpansion.channel (v i) (f i)

omit [Fintype T] in
private theorem summed_eq (f : U → MvPolynomial T R) : summed f=1 := UnaryCompletion.unary f

/-- Coefficient extraction is performed inside each packet, also for a
    packet with no core rows. Unary output bits belong to the same packet. -/
noncomputable def value (core : A → Q) (extra : U → Q) (y : A → Bool) (base : A → R)
    (inc : A → T → R) (idle : U → MvPolynomial T R) (mode : T → Q) (d : T →₀ ℕ) : R :=
  ∏ q : Q,
    let J := {i : U // extra i=q}
    let f := ∏ i : {i : A // core i=q},WeakExpansion.channel (y i) (PacketTargetConstant.row (base i) (inc i))
    let g := summed (fun i : J => idle i)
    (f*g).coeff (d.filter (fun z => mode z=q))

theorem zero (core : A → Q) (extra : U → Q) (y : A → Bool) (base : A → R)
    (inc : A → T → R) (idle : U → MvPolynomial T R) (mode : T → Q) :
    value core extra y base inc idle mode 0=∏ i,WeakExpansion.channel (y i) (base i) := by
  unfold value
  rw [←Fintype.prod_fiberwise core (fun i => WeakExpansion.channel (y i) (base i))]
  apply Finset.prod_congr rfl
  intro q _
  dsimp only
  rw [summed_eq,mul_one,Finsupp.filter_zero]
  exact PacketTargetConstant.packet _ _ _

end ElevenTwenty.Packetwise
#print axioms ElevenTwenty.Packetwise.zero
