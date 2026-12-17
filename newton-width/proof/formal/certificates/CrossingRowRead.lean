import certificates.CrossingWeight

namespace ElevenTwenty.CrossingRowRead
open CauchyReference CauchyDiagonal CrossingNewton

noncomputable def read (e : ℕ) (x y₀ : ℤ) (j : ℕ) : ℚ :=
  let L : ℚ := size e
  let C := grid (size e-2)
  C.eval (1+2*L)/(C.derivative.eval 0*(1+2*L+(x:ℚ)-((y₀:ℚ)+2*j)))

private theorem length (e : ℕ) : size e=2^(e+9) := by simp [size,pow_add,mul_comm]
private theorem numerator (e : ℕ) :
    (grid (size e-2)).eval (1+2*(size e:ℚ))/(grid (size e-2)).derivative.eval 0 =
      (2:ℚ)^(e+9+1)*((3+4*parameter e:StrongRows.localRat):ℚ) := by
  rw [actual_slope,diagonal]
  have le : 2≤size e := by unfold size; have p := Nat.two_pow_pos e; omega
  have lift : ((size e-2:ℕ):ℚ)+2=(size e:ℚ) := by
    rw [Nat.cast_sub le]; norm_num
  rw [lift]
  have scalar : (2:ℚ)^(e+9+1)=2*(size e:ℚ) := by rw [length]; push_cast; ring
  rw [scalar,div_mul_eq_div_div, mul_comm (2*(size e:ℚ)),div_mul_cancel₀]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : size e≠0))

theorem expansion (e : ℕ) (x y₀ q : ℤ) (same : x-y₀=2*q) (j : ℕ) :
    let h : ℤ := (size e:ℤ)+q
    let A := (2:ℚ)^(e+9+1)*((3+4*parameter e:StrongRows.localRat):ℚ)
    read e x y₀ j=∑ b ∈ Finset.range (j+1),(j.choose b:ℚ)*coefficient A h b := by
  intro h A
  rw [←expand]
  unfold read kernel
  rw [div_mul_eq_div_div,numerator]
  congr 1
  have eq : (x:ℚ)-(y₀:ℚ)=2*(q:ℚ) := by exact_mod_cast same
  dsimp [h,den]; push_cast; linarith

theorem retained (e b : ℕ) (h : ℤ) :
    ∃ z : StrongRows.localRat,LocalParity.reduce z=1 ∧
      coefficient ((2:ℚ)^(e+9+1)*((3+4*parameter e:StrongRows.localRat):ℚ)) h (2*b)=
        (2:ℚ)^RootBudget.weight (e+9) b*z.val := by
  apply CrossingWeight.exact_weight
  simp only [map_add,map_mul,map_ofNat]
  rw [show (3:ZMod 2)=1 by decide,show (4:ZMod 2)=0 by decide,zero_mul,add_zero]

end ElevenTwenty.CrossingRowRead
#print axioms ElevenTwenty.CrossingRowRead.expansion
#print axioms ElevenTwenty.CrossingRowRead.retained
