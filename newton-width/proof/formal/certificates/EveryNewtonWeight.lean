import certificates.FullRootKernel
import certificates.AmbientSquarefree

namespace ElevenTwenty.EveryNewtonWeight
open StrongRows CrossingNewton CauchyReference

/-- The odd part of the factorial and every interpolation denominator
    are units mod two, for both even and odd Newton degrees. -/
theorem coefficient_weight (e n : ℕ) (h : ℤ) :
    ∃ z : localRat, LocalParity.reduce z=1 ∧ FullRootKernel.incoming e h n =
      (2:localRat)^(e+10+n+padicValNat 2 n.factorial)*z := by
  let b := padicValNat 2 n.factorial
  obtain ⟨q,eq⟩ := pow_padicValNat_dvd (p:=2) (n:=n.factorial)
  have odd : Odd q := by
    have no : ¬2∣q := by
      intro div
      apply pow_succ_padicValNat_not_dvd (p:=2) (Nat.factorial_ne_zero n)
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ div).trans (dvd_of_eq eq.symm)
    exact Nat.odd_iff.mpr (by omega)
  have den (j m : ℕ) : ∃ d : ℤ,Odd d ∧ (d:ℚ)=product h j m := by
    induction m with
    | zero => exact ⟨1,⟨0,rfl⟩,rfl⟩
    | succ m ih =>
      obtain ⟨d,hd,cast⟩ := ih
      refine ⟨d*(2*(h-((j+m:ℕ):ℤ))+1),hd.mul ⟨_,rfl⟩,?_⟩
      simp only [product,Int.cast_mul,cast,den]
  obtain ⟨d,hd,cast⟩ := den 0 (n+1)
  have hn : (d:ℚ)≠0 := cast ▸ product_ne _ _ _
  let unit : localRat := ⟨(q:ℚ)/d,odd_fraction q d hd⟩
  have hu : LocalParity.reduce unit=1 := by
    change LocalParity.value unit=1
    rw [LocalParity.representative unit q d hd (by exact div_mul_cancel₀ _ hn)]
    obtain ⟨i,hi⟩ := odd
    simp [hi,Nat.cast_add,Nat.cast_mul,show (2:ZMod 2)=0 by decide]
  refine ⟨(3+4*parameter e)*unit,?_,?_⟩
  · simp only [map_mul,map_add,map_ofNat,hu]
    rw [show (3:ZMod 2)=1 by decide,show (4:ZMod 2)=0 by decide,zero_mul,add_zero,mul_one]
  · apply Subtype.ext
    rw [FullRootKernel.incoming_val]
    change _=(2:ℚ)^(e+10+n+b)*(((3+4*parameter e:localRat):ℚ)*(q/d:ℚ))
    have fac : (n.factorial:ℚ)=(2:ℚ)^b*q := by exact_mod_cast eq
    unfold coefficient
    rw [fac,←cast,pow_add,pow_add]
    ring

end ElevenTwenty.EveryNewtonWeight
#print axioms ElevenTwenty.EveryNewtonWeight.coefficient_weight
