import certificates.RootSizes

namespace ElevenTwenty.RootCallRegime
open RootSizes

/-- Integer comparisons for the active root of size s=M. The degree bound
    uses an integer upper envelope for ceil(s^(9/10)). -/
structure Bounds (u a logSize M : ℕ) : Prop where
  sizeBand : 2^(logSize-1)<M ∧ M≤2^logSize
  schedule : logSize/131072=u
  taper : logSize^4≤u^5
  active : (M+Nat.sqrt logSize-1)/Nat.sqrt logSize<M
  arraySize : ((64:ℕ)^(2*a))^1000≤M
  degreeUpper : 2*((64:ℕ)^(2*a))^2*2^((9*logSize+9)/10)≤M
  packing : 2^a*(64:ℕ)^(2*a)≤M
  degreeLower : (2*2^a)^10≤M^9

theorem schedule {u : ℕ} (hu : 2^72≤u) (k : ℕ) :
    Bounds u (2*u) (logBudget (2*u)) (mass (2*u) (repeatExponent (2*u) k) k) := by
  let a := 2*u
  let n := logBudget a
  let m := mass a (repeatExponent a k) k
  have band : 2^(n-1)<m ∧ m≤2^n := schedule_band a k
  have ex (i : ℕ) (hi : i≤n-1) : 2^i≤m :=
    (Nat.pow_le_pow_right (by decide) hi).trans band.1.le
  have hn : n=65536*a+4096 := rfl
  have ha : a=2*u := rfl
  have arr : (64:ℕ)^(2*a)=2^(12*a) := by
    rw [show (64:ℕ)=2^6 by decide,←pow_mul]
    congr 1
    omega
  have ub : n≤2^18*u := by omega
  have ht : n^4≤u^5 := calc
    n^4 ≤ (2^18*u)^4 := Nat.pow_le_pow_left ub 4
    _ = 2^72*u^4 := by rw [mul_pow,←pow_mul]
    _ ≤ u*u^4 := Nat.mul_le_mul_right _ hu
    _ = u^5 := by ring
  have hs : 2≤n.sqrt := (Nat.le_sqrt).mpr (by omega)
  have hm : 2≤m := ex 1 (by omega)
  refine ⟨band,recovered_parameter u,ht,?_,?_,?_,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0<n.sqrt)).mpr
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hs
    change m+n.sqrt-1<m*n.sqrt
    rw [hb,hc]
    ring_nf
    omega
  · rw [arr,←pow_mul]
    exact ex _ (by omega)
  · rw [arr,←pow_mul]
    change 2^1*2^(12*a*2)*2^((9*n+9)/10)≤m
    rw [←pow_add,←pow_add]
    exact ex _ (by omega)
  · rw [arr,←pow_add]
    exact ex _ (by omega)
  · apply le_trans _ (Nat.pow_le_pow_left (ex (2*a+2) (by omega)) 9)
    rw [show 2*2^a=2^(a+1) by rw [pow_succ,Nat.mul_comm],←pow_mul,←pow_mul]
    -- Use the available slack in the root-size exponent.
    apply Nat.pow_le_pow_right (by decide)
    omega

end ElevenTwenty.RootCallRegime
