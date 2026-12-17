import certificates.SignAverage

namespace ElevenTwenty.WalshInverse
open ElevenTwenty.SignWick ElevenTwenty.SignAverage
variable {d : ℕ} {R : Type*} [CommRing R]

private theorem chi_product (x z y : Row d) : chi x z * chi z y = chi z (x+y) := by
  have parity : ∀ a b : Bit, sign a * sign b = sign (a+b) := by decide
  simp only [chi,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [parity]
  congr 2
  apply Finset.sum_congr rfl
  intro _ _
  exact mul_comm _ _

private theorem cancel (x y : Row d) : x+y=0 ↔ x=y := by
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    exact (show ∀ a b : Bit, a+b=0 → a=b by decide) _ _ hj
  · rintro rfl
    funext j
    exact ZModModule.add_self _

/-- Walsh transform squared in the coefficient ring, before division. -/
theorem square_transform (f : Row d → R) (x : Row d) :
    eval (eval f) x = (2:R)^d*f x := by
  classical
  unfold eval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (y : Row d) : (∑ z : Row d, f y*(chi z y:R)*(chi x z:R)) =
      f y * (if x=y then (2:R)^d else 0) := by
    simp_rw [mul_assoc, mul_comm (chi _ y : R), ← Int.cast_mul, chi_product, ← Finset.mul_sum,
      ← Int.cast_sum, char_sum,cancel]
    split <;> simp
  simp_rw [h,mul_ite,mul_zero]
  simp [mul_comm]

/-- Existential integral Fourier coefficients with a prescribed residue
recover the original function whenever multiplication by 2^d is injective. -/
theorem reconstruct (f q : Row d → R)
    (regular : Function.Injective (fun t : R => (2:R)^d*t))
    (samples : ∀ z, ∃ k : R, eval f z = (2:R)^d*(q z+2*k)) :
    ∃ t : Row d → R, (∀ z, (2:R) ∣ t z-q z) ∧ eval t=f := by
  classical
  choose k hk using samples
  let t := fun z => q z+2*k z
  refine ⟨t,fun z => ⟨k z,by simp [t]⟩,?_⟩
  funext x
  apply regular
  change (2:R)^d*eval t x = (2:R)^d*f x
  rw [← square_transform f x]
  change (2:R)^d*(∑ z, t z*(chi x z:R)) = ∑ z, eval f z*(chi x z:R)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hk z,mul_assoc]

end ElevenTwenty.WalshInverse
#print axioms ElevenTwenty.WalshInverse.square_transform
#print axioms ElevenTwenty.WalshInverse.reconstruct
