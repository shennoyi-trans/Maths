import certificates.CrossingRowRead

namespace ElevenTwenty.FullRootKernel
open StrongRows CauchyReference CauchyDiagonal CrossingNewton

private theorem length (e : ℕ) : size e=2^(e+9) := by simp [size,pow_add,mul_comm]

private def denominator (e : ℕ) (x y : Fin (size e)) : ℤ := 1+2*(size e:ℤ)+x.val-y.val

private theorem normalized (e : ℕ) (x y : Fin (size e)) :
    CrossingRowRead.read e x.val y.val 0 =
      ((3+4*parameter e:localRat):ℚ)*((2:ℚ)^(e+10)/(denominator e x y:ℚ)) := by
  have hl : 2≤size e := by unfold size; have := Nat.two_pow_pos e; omega
  have lift : ((size e-2:ℕ):ℚ)+2=(size e:ℚ) := by rw [Nat.cast_sub hl]; norm_num
  have scale : (2:ℚ)^(e+10)=2*(size e:ℚ) := by rw [length]; push_cast; ring
  have hn : 2*(size e:ℚ)≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : size e≠0))
  unfold CrossingRowRead.read
  rw [actual_slope,diagonal,lift,scale,div_mul_eq_div_div,div_mul_eq_div_div]
  unfold denominator
  push_cast
  simp only [mul_zero,add_zero]
  rw [←mul_div_assoc,div_mul_cancel₀ _ hn]

/-- All local entries are integral at 2, including unused rows and
    packets with an equal first label. The denominator lies in (0,4L). -/
noncomputable def entry₂ (e : ℕ) (x y : Fin (size e)) : localRat :=
  ⟨CrossingRowRead.read e x.val y.val 0,by
    rw [normalized]
    apply localRat.mul_mem (3+4*parameter e:localRat).property
    let d := denominator e x y
    have hx := x.isLt
    have hy := y.isLt
    have nondiv : ¬(2:ℤ)^(e+11) ∣ d := by
      have scale : (2:ℤ)^(e+11)=4*(size e:ℤ) := by rw [length]; push_cast; ring
      rw [scale]
      have bounds : 0<d ∧ d<4*(size e:ℤ) := by dsimp [d,denominator]; omega
      exact fun h => (not_le_of_gt bounds.2) (Int.le_of_dvd bounds.1 h)
    convert half_quotient (e+11) d nondiv using 1
    change (2:ℚ)^(e+10)/(d:ℚ) = 2^(e+10+1)/(d:ℚ)/2
    rw [pow_succ]; ring⟩

theorem active (e h j : ℕ) (hp : 0<h) (x y : Fin (size e))
    (hx : x.val=2*h-1) (hy : y.val=2*j) :
    (entry₂ e x y).val=entry e h j := by
  change CrossingRowRead.read e x.val y.val 0=_
  unfold CrossingRowRead.read entry
  have hx' : (x.val:ℚ)=2*(h:ℚ)-1 := by exact_mod_cast (show (x.val:ℤ)=2*(h:ℤ)-1 by omega)
  have hy' : (y.val:ℚ)=2*(j:ℚ) := by exact_mod_cast hy
  push_cast
  rw [hx',hy']
  ring_nf

private def productZ (h : ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => productZ h j n*(2*(h-((j+n:ℕ):ℤ))+1)

private theorem product_cast (h : ℤ) (j n : ℕ) : (productZ h j n:ℚ)=product h j n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [productZ,product,den,Int.cast_mul,ih]

private theorem oddDen (h : ℤ) (j n : ℕ) : Odd (productZ h j n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact ih.mul ⟨_,rfl⟩

/-- The full coefficient list of the crossing row, at every Newton degree. -/
noncomputable def incoming (e : ℕ) (h : ℤ) (b : ℕ) : localRat :=
  (2:localRat)^(e+10)*(3+4*parameter e)*2^b*
    ⟨(b.factorial:ℚ)/(productZ h 0 (b+1):ℚ),odd_fraction b.factorial _ (oddDen ..)⟩

theorem incoming_val (e : ℕ) (h : ℤ) (b : ℕ) :
    (incoming e h b).val=coefficient ((2:ℚ)^(e+9+1)*((3+4*parameter e:localRat):ℚ)) h b := by
  change _*((b.factorial:ℚ)/(productZ h 0 (b+1):ℚ))=_
  rw [product_cast]
  unfold coefficient
  rw [mul_div_assoc]
  push_cast
  rfl

theorem crossing (e : ℕ) (x y q : ℤ) (same : x-y=2*q) (j : ℕ) :
    CrossingRowRead.read e x y j =
      ∑ b ∈ Finset.range (j+1),(j.choose b:ℚ)*(incoming e ((size e:ℤ)+q) b).val := by
  simp only [incoming_val]
  exact CrossingRowRead.expansion e x y q same j

end ElevenTwenty.FullRootKernel
#print axioms ElevenTwenty.FullRootKernel.entry₂
#print axioms ElevenTwenty.FullRootKernel.active
#print axioms ElevenTwenty.FullRootKernel.incoming_val
