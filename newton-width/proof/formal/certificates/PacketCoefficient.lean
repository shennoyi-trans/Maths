import certificates.PacketTargetConstant
import certificates.UnaryCompletion

namespace ElevenTwenty.PacketCoefficient
open MatchedAssignments SignWick MvPolynomial Finset
open scoped Classical
variable {C E D K H U V T J R : Type} [CommRing R] [Fintype C] [Fintype E]
  [Fintype D] [Fintype K] [Fintype H] [Fintype U] [Fintype V] [Fintype T] [Fintype J]
  (old : C × Bool ≃ E) (extra : D × Bool ≃ K)
  (sat : (C → Bit) → H → R) (bits : (C → Bit) → H → V → Bool)
  (localRead : (C → Bit) → H → V → R) (incoming : (C → Bit) → H → V → T → R)
  (idleRead : (E ⊕ K → Bit) → H → U → R) (idleIn : (E ⊕ K → Bit) → H → U → T → R)
  (src : (C → Bit) → J → R)

/-- Target coefficients are read from the product of the real row factors.
    Source substitution uses the independent source exponents. -/
noncomputable def value (target : T →₀ ℕ) (powers : J → ℕ) : R :=
  ∑ x : Consistent (complete old extra) Bit,∑ h : H,∑ y : U → Bool,
    let v := fun c => x.val (.inl (old (c,false)))
    let fixed := ∏ i : V,WeakExpansion.channel (bits v h i)
      (PacketTargetConstant.row (localRead v h i) (incoming v h i))
    let unary := ∏ i : U,WeakExpansion.channel (y i)
      (PacketTargetConstant.row (idleRead x.val h i) (idleIn x.val h i))
    ((∏ j,(src v j)^(powers j))*sat v h)*(fixed*unary).coeff target

theorem zero_target (powers : J → ℕ) :
    value old extra sat bits localRead incoming idleRead idleIn src 0 powers =
      UnaryCompletion.raw old extra (fun v h =>
        ((∏ j,(src v j)^(powers j))*sat v h)*
          ∏ i : V,WeakExpansion.channel (bits v h i) (localRead v h i)) idleRead := by
  unfold value UnaryCompletion.raw
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro h _
  apply sum_congr rfl; intro y _
  let v := fun c => x.val (.inl (old (c,false)))
  let a := ∏ i : V,WeakExpansion.channel (bits v h i) (PacketTargetConstant.row (localRead v h i) (incoming v h i))
  let b := ∏ i : U,WeakExpansion.channel (y i) (PacketTargetConstant.row (idleRead x.val h i) (idleIn x.val h i))
  have eq : (a*b).coeff 0=a.coeff 0*b.coeff 0 := map_mul (constantCoeff (σ:=T) (R:=R)) a b
  change ((∏ j,(src v j)^(powers j))*sat v h)*(a*b).coeff 0=
    (((∏ j,(src v j)^(powers j))*sat v h)*_)*_
  rw [eq,show a.coeff 0=_ from PacketTargetConstant.packet (bits v h) (localRead v h) (incoming v h),
    show b.coeff 0=_ from PacketTargetConstant.packet y (idleRead x.val h) (idleIn x.val h),←mul_assoc]

end ElevenTwenty.PacketCoefficient
#print axioms ElevenTwenty.PacketCoefficient.zero_target
