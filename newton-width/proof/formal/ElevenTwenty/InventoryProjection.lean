module
public import ElevenTwenty.AffineCollision

@[expose] public section
namespace ElevenTwenty

variable {F X Y : Type*} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- Exact disintegration over a finite inventory image, followed by the
homogeneous-kernel bound on every affine fiber. -/
theorem linear_inventory_card_le [Finite X] (L : X →ₗ[F] Y) (T : Finset Y) :
    Nat.card {x : X // L x ∈ T} ≤ T.card * Nat.card (LinearMap.ker L) := by
  classical
  let := Fintype.ofFinite X
  let e : {x : X // L x ∈ T} ≃ (Σ y : T, {x : X // L x = y.val}) := {
    toFun := fun x => ⟨⟨L x.val, x.property⟩, x.val, rfl⟩
    invFun := fun p => ⟨p.2.val, by rw [p.2.property]; exact p.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨y, hy⟩, x, hx⟩
      change L x = y at hx
      subst y
      rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    (∑ y : T, Fintype.card {x : X // L x = y.val}) ≤
        ∑ _ : T, Fintype.card (LinearMap.ker L) := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [Nat.card_eq_fintype_card] using affine_fiber_card_le L y.val
    _ = T.card * Fintype.card (LinearMap.ker L) := by simp

theorem subset_linear_inventory_card_le [Finite X]
    (L : X →ₗ[F] Y) (A : Finset X) (T : Finset Y)
    (h : ∀ x ∈ A, L x ∈ T) :
    A.card ≤ T.card * Nat.card (LinearMap.ker L) := by
  classical
  let f : A → {x : X // L x ∈ T} := fun x => ⟨x.val, h x.val x.property⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun z : {x : X // L x ∈ T} => z.val) he
  have hc := Nat.card_le_card_of_injective f hi
  have hl := linear_inventory_card_le L T
  have ha : Nat.card A = A.card := by simp [Nat.card_eq_fintype_card]
  rw [ha] at hc
  exact hc.trans hl

/-- Integer form of the full-inventory three-role estimate. -/
theorem three_role_inventory_cube (n a b c x y z : ℕ)
    (h0 : n ≤ a*x) (h1 : n ≤ b*y) (h2 : n ≤ c*z) :
    n^3 ≤ (a*b*c)*(x*y*z) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
  nlinarith

theorem binary_role_inventory_cube (n r g0 g1 g2 o0 o1 o2 : ℕ)
    (h0 : n ≤ 2^(r*g0)*o0) (h1 : n ≤ 2^(r*g1)*o1)
    (h2 : n ≤ 2^(r*g2)*o2) :
    n^3 ≤ 2^(r*(g0+g1+g2))*(o0*o1*o2) := by
  have h := three_role_inventory_cube n (2^(r*g0)) (2^(r*g1))
    (2^(r*g2)) o0 o1 o2 h0 h1 h2
  simpa only [Nat.mul_add, pow_add] using h

/-- Exact rational arithmetic behind the full-outer rank-eight threshold. -/
theorem full_orbit_threshold_constants :
    (31 : ℕ)^24 ≤ 2^119 ∧
    (119/24 : ℚ) - 4/3 - (2/3)*(87/16) = 0 ∧
    (2/3 : ℚ)*(1/64) = 1/96 := by norm_num

/-- The complete-inventory classification cost fits the small-orbit budgets. -/
theorem small_orbit_threshold_constants :
    (1/1536 : ℚ) + (2/3)/6144 + (1/64)/3 ≤ 1/128 ∧
    (1/1536 : ℚ) + (8/3)/6144 - (1/64)/3 ≤ -(1/256) ∧
    (783360 : ℕ)*32 ≤ 2^32 := by norm_num

end ElevenTwenty
