import certificates.PascalSliceLaw
import Mathlib.Data.Nat.Factorization.Basic

namespace ElevenTwenty.SlicePartition
open PascalSliceLaw

abbrev Index (k : ℕ) := Σ r : Fin k, Fin (2^(k-r.val-1))
abbrev Positive (k : ℕ) := {i : Fin (2^k) // 0 < i.val}

def address (k : ℕ) (u : Index k) : Positive k :=
  ⟨Fin.cast (dyadic_length u.1.isLt) (selected u.1.val _ u.2), by
    change 0 < 2^u.1.val * (2*u.2.val+1)
    positivity⟩

private theorem valuation (r i : ℕ) : (2^r*(2*i+1)).factorization 2=r := by
  have nd : ¬2 ∣ 2*i+1 := by omega
  rw [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd nd,Nat.add_zero]

theorem bijective (k : ℕ) : Function.Bijective (address k) := by
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ eq
    have e : 2^r.val*(2*i.val+1)=2^s.val*(2*j.val+1) :=
      congrArg (fun v : Positive k => v.val.val) eq
    have h := congrArg (fun v : ℕ => v.factorization 2) e
    change (2^r.val*(2*i.val+1)).factorization 2=(2^s.val*(2*j.val+1)).factorization 2 at h
    simp only [valuation] at h
    obtain rfl : r=s := Fin.ext h
    have hh := Nat.eq_of_mul_eq_mul_left (show 0<2^r.val by positivity) e
    obtain rfl : i=j := Fin.ext (by omega)
    rfl
  · rintro ⟨v,hv⟩
    obtain ⟨r,_,⟨i,rfl⟩,eq⟩ := Nat.exists_eq_two_pow_mul_odd hv.ne'
    have lt : 2^r*(2*i+1)<2^k := eq ▸ v.isLt
    have hr : r<k := by
      by_contra! bad
      have p := Nat.pow_le_pow_right (by decide : 0<2) bad
      have h := Nat.mul_le_mul_left (2^r) (show 1≤2*i+1 by omega)
      omega
    rw [← dyadic_length hr] at lt
    have small := Nat.lt_of_mul_lt_mul_left lt
    refine ⟨⟨⟨r,hr⟩,⟨i,by change i < 2^(k-r-1); omega⟩⟩,?_⟩
    exact Subtype.ext (Fin.ext eq.symm)

noncomputable def order (k : ℕ) : Index k ≃ Positive k := Equiv.ofBijective (address k) (bijective k)

end ElevenTwenty.SlicePartition
#print axioms ElevenTwenty.SlicePartition.bijective
