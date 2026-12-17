import certificates.CrossingNewton
import certificates.LocalParity
import certificates.RootBudget

namespace ElevenTwenty.CrossingWeight
open StrongRows CrossingNewton

private theorem odd_part (n : ℕ) (hn : n≠0) :
    ∃ q : ℕ,Odd q ∧ n=2^(padicValNat 2 n)*q := by
  obtain ⟨q,eq⟩ := (pow_padicValNat_dvd (p:=2) (n:=n))
  refine ⟨q,?_,eq⟩
  have no : ¬2∣q := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=2) hn
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left (2^padicValNat 2 n) h).trans (dvd_of_eq eq.symm)
  exact Nat.odd_iff.mpr (by omega)

private def factors (h : ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => factors h j n*(2*(h-((j+n:ℕ):ℤ))+1)

private theorem odd_factors (h : ℤ) (j n : ℕ) : Odd (factors h j n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact ih.mul ⟨_,rfl⟩

private theorem cast_factors (h : ℤ) (j n : ℕ) : (factors h j n:ℚ)=product h j n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [factors,product,den,Int.cast_mul,ih]

/-- The exact crossing coefficient on even degree 2b contains the
    prescribed power, and its remaining factor reduces to one. -/
theorem exact_weight (a b : ℕ) (h : ℤ) (g : localRat) (hg : LocalParity.reduce g=1) :
    ∃ z : localRat,LocalParity.reduce z=1 ∧
      coefficient ((2:ℚ)^(a+1)*g.val) h (2*b)=(2:ℚ)^RootBudget.weight a b*z.val := by
  let n := 2*b
  obtain ⟨q,hq,eq⟩ := odd_part n.factorial (Nat.factorial_ne_zero _)
  let d := factors h 0 (n+1)
  have hd : Odd d := odd_factors _ _ _
  let u : localRat := ⟨(q:ℚ)/(d:ℚ),odd_fraction q d hd⟩
  have den_ne : (d:ℚ)≠0 := (cast_factors h 0 (n+1)).symm ▸ product_ne _ _ _
  have hu : LocalParity.reduce u=1 := by
    change LocalParity.value u=1
    rw [LocalParity.representative u q d hd (by exact div_mul_cancel₀ _ den_ne)]
    obtain ⟨v,hv⟩ := hq
    simp [hv,Nat.cast_add,Nat.cast_mul,show (2:ZMod 2)=0 by decide]
  refine ⟨g*u,by rw [map_mul,hg,hu,mul_one],?_⟩
  have fac : (n.factorial:ℚ)=2^(padicValNat 2 n.factorial)*(q:ℚ) := by exact_mod_cast eq
  change (2:ℚ)^(a+1)*g.val*2^n*n.factorial/product h 0 (n+1)=
    2^(a+1+n+padicValNat 2 n.factorial)*(g.val*((q:ℚ)/(d:ℚ)))
  rw [fac,←cast_factors,pow_add,pow_add]; ring

end ElevenTwenty.CrossingWeight
#print axioms ElevenTwenty.CrossingWeight.exact_weight
