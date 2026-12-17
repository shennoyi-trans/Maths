import certificates.TorusRoleFibers
import Mathlib.FieldTheory.Finiteness
import Mathlib.Basic.Real.Basic

namespace ElevenTwenty.RoleLaw
open TorusAdjacency TorusRoleFibers RoleRestriction
open scoped Classical

private abbrev torusSize (x y : ℕ) := 2^x*2^y

theorem cycle_count (x y n : ℕ) :
    Nat.card (Cycles x y n) = 2^(n*(torusSize x y+1)) := by
  let B := TorusIncidenceRank.edges x y
  have full := TorusIncidenceRank.rank x y
  have dim := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank+1 = _ at full
  change B.rank + Module.finrank Bit B.mulVecLin.ker = _ at dim
  have sz : Fintype.card (Location x y)=torusSize x y := by
    simp [Location,torusSize,Fintype.card_prod,ZMod.card]
  rw [Fintype.card_sum,sz] at full
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,sz] at dim
  have ker : Module.finrank Bit B.mulVecLin.ker=torusSize x y+1 := by omega
  change Nat.card (Fin n → B.mulVecLin.ker) = _
  rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=Bit),
    Nat.card_zmod,ker,← pow_mul,Nat.mul_comm]

private theorem fiber_sum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (w : Y → ℝ) :
    (∑ x, w (f x)) = ∑ y, (Nat.card {x // f x=y}:ℝ)*w y := by
  classical
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) (fun x => w (f x)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ p : {x // f x = y}, w (f p.val)) = _
  rw [Finset.sum_congr rfl (fun (p : {x // f x=y}) _ => congrArg w p.property)]
  simp [Nat.card_eq_fintype_card]

/-- A weighted role observation is dominated by independent fair bits,
    with the exact density on the image. The function can couple all packets
    of the role. The denominators are the total numbers of raw tuples/words. -/
theorem expectation (x y n : ℕ) (r : Fin 3)
    (w : (Fin n → Location x y → Bit) → ℝ) (pos : ∀ a, 0 ≤ w a) :
    (∑ v : Cycles x y n, w (readRole x y n r v)) / Nat.card (Cycles x y n) ≤
      (2:ℝ)^(n*(orbitCount x y r-1)) *
        ((∑ a, w a) / Nat.card (Fin n → Location x y → Bit)) := by
  classical
  have b : (∑ v, w (readRole x y n r v)) ≤
      (2:ℝ)^(n*orbitCount x y r) * ∑ a, w a := by
    rw [fiber_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_right _ (pos a)
    exact_mod_cast (affine_fiber_card_le (readRole x y n r) a).trans_eq (replica_kernel x y n r)
  have card : Nat.card (Fin n → Location x y → Bit) = 2^(n*torusSize x y) := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_prod,Nat.card_zmod,Nat.card_zmod,
      Nat.card_fin,← pow_mul,Nat.mul_comm]
  have hp : 0 < orbitCount x y r := by
    fin_cases r <;> simp [orbitCount]
  have e : n*(orbitCount x y r-1)+n = n*orbitCount x y r := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  rw [cycle_count,card]
  push_cast
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  calc
    _ ≤ ((2:ℝ)^(n*orbitCount x y r) * ∑ a, w a) * 2^(n*torusSize x y) :=
      mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by rw [← e,pow_add]; ring

end ElevenTwenty.RoleLaw
#print axioms ElevenTwenty.RoleLaw.cycle_count
#print axioms ElevenTwenty.RoleLaw.expectation
