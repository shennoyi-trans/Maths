import certificates.RootSizes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ElevenTwenty.RootExponent
open RootSizes

private theorem convert_rank {M m D K u r : ℝ} (nonM : 0≤M) (nonm : 0≤m)
    (nonr : 0≤r) (posK : 0<K) (one : 1≤u)
    (density : m*D*(ratio : ℝ)=3*M*K)
    (outside : D<2048*K*Real.sqrt u) (rank : m≤2^44*r) :
    M/((2^44*2048*(ratio : ℝ))*u^((11:ℝ)/20))≤r := by
  have sq := Real.rpow_le_rpow_of_exponent_le one (show (1:ℝ)/2 ≤ 11/20 by norm_num)
  rw [← Real.sqrt_eq_rpow] at sq
  have upos : 0<u := by linarith
  have rat : 0<(ratio : ℝ) := by norm_num [ratio]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    M ≤ (3*M*K)/K := by rw [mul_div_cancel_right₀ _ posK.ne']; linarith
    _ = (m*D*(ratio : ℝ))/K := by rw [density]
    _ ≤ (m*(2048*K*Real.sqrt u)*(ratio : ℝ))/K := by gcongr
    _ = m*(2048*(ratio : ℝ))*Real.sqrt u := by field_simp
    _ ≤ (2^44*r)*(2048*(ratio : ℝ))*(u^((11:ℝ)/20)) := by gcongr
    _ = _ := by ring

/-- For the largest admissible dyadic tile and actual root count formulas,
    a crossing rank of m/2^44 gives the stated uniform 11/20 exponent. -/
theorem exponent_bound (a u f r : ℕ) (large : 20≤a) (uPos : 0<u) (hu : u≤a)
    (rank : modes a f≤2^44*r) :
    (mass a f (exponent a u) : ℝ)/((2^44*2048*(ratio : ℝ))*(u : ℝ)^((11:ℝ)/20))≤(r:ℝ) := by
  let k := exponent a u
  have hk : k≤a := Nat.findGreatest_le _
  have eq := exact_density (f:=f) (by omega : 2≤a) hk
  have outside := (chosen large uPos hu).2
  change ¬(1024*2^(k+1))^2*u≤(2^a)^2 at outside
  rw [pow_succ 2 k,show 1024*(2^k*2)=2048*2^k by ring] at outside
  have realOutside : ((2:ℝ)^a)^2 < (2048*(2:ℝ)^k)^2*(u:ℝ) := by exact_mod_cast lt_of_not_ge outside
  apply convert_rank (m:=(modes a f : ℝ)) (K:=(2:ℝ)^k) (D:=(2:ℝ)^a)
  · positivity
  · positivity
  · positivity
  · positivity
  · exact_mod_cast uPos
  · exact_mod_cast eq
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact realOutside
  · exact_mod_cast rank

theorem width_bound (a u f r w : ℕ) (large : 20≤a) (uPos : 0<u) (hu : u≤a)
    (rank : modes a f≤2^44*r) (minor : 2^r≤w) :
    (2:ℝ)^((mass a f (exponent a u) : ℝ)/((2^44*2048*(ratio : ℝ))*(u : ℝ)^((11:ℝ)/20)))≤w := by
  calc
    _ ≤ (2:ℝ)^(r:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (exponent_bound a u f r large uPos hu rank)
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast minor

end ElevenTwenty.RootExponent
#print axioms ElevenTwenty.RootExponent.exponent_bound
#print axioms ElevenTwenty.RootExponent.width_bound
