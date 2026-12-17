import certificates.WalshMultiaffine
import certificates.SignAverage
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ElevenTwenty.StrongAverage
open WalshMultiaffine PhysicalWalsh WalshTransport WalshSamples SignWick SignAverage

variable {R : Type} [CommRing R]

/-- All original assignments are counted, including configurations that give
    the same local bias. The local state spaces may have different sizes. -/
private theorem product_mean (U : Port → Type) [∀ p, Fintype (U p)]
    (D : ∀ p, U p → R) (μ : Port → R)
    (law : ∀ p, ∑ t, D p t = (Fintype.card (U p):R)*μ p)
    (s : Finset Port) :
    (∑ x : ∀ p, U p, ∏ p ∈ s, D p (x p)) =
        (∏ p, (Fintype.card (U p):R)) * ∏ p ∈ s, μ p := by
  classical
  let F (p : Port) (t : U p) := if p∈s then D p t else 1
  have marg (p : Port) : ∑ t, F p t = (Fintype.card (U p):R)*(if p∈s then μ p else 1) := by
    by_cases hp : p∈s <;> simp [F,hp,law]
  calc
    _ = ∑ x : ∀ p, U p, ∏ p, F p (x p) := by simp [F]
    _ = ∏ p, ∑ t, F p t := (Fintype.prod_sum F).symm
    _ = _ := by simp_rw [marg]; rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq]

theorem walsh_block_sum [Inhabited R] (hz : (0:R)=default) (m : Fin 16) (g : R)
    (U : Port → Type) [∀ p, Fintype (U p)] (D : ∀ p, U p → R) (μ : Port → R)
    (law : ∀ p, ∑ t, D p t = (Fintype.card (U p):R)*μ p) :
    (∑ x : ∀ p, U p, walsh (ringOps R) g (bias (fun p => D p (x p))) m) =
      (∏ p, (Fintype.card (U p):R)) * walsh (ringOps R) g (bias μ) m := by
  classical
  have mono (a : Mono) :
      (∑ x : ∀ p, U p, monomialValue g (fun p => D p (x p)) a) =
      (∏ p, (Fintype.card (U p):R)) * monomialValue g μ a := by
    unfold monomialValue
    rw [← Finset.mul_sum,product_mean U D μ law]
    ring
  simp_rw [actual_expansion hz]
  generalize expansion (expr m) = terms
  induction terms with
  | nil => simp
  | cons a terms ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add,mono,ih]

/-- A hidden physical bit contributes twice its half-weight when occupied. -/
def occupation {n : ℕ} (w : Fin n → R) (x : Row n) : R :=
  ∑ j, if x j=0 then 0 else 2*w j

theorem occupation_sum {n : ℕ} (w : Fin n → R) :
    ∑ x : Row n, occupation w x = (Fintype.card (Row n):R) * ∑ j, w j := by
  classical
  have component (j : Fin n) :
      (∑ x : Row n, (sign (x j):R)) = 0 := by
    have hj : unitBit j ≠ 0 := by
      intro h
      have e := congrFun h j
      simp [unitBit] at e
    have eq (x : Row n) : chi x (unitBit j) = sign (x j) := by simp [chi,unitBit,mul_ite]
    rw [← Int.cast_sum]
    simp_rw [← eq]
    simp [char_sum,hj]
  unfold occupation
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ident (x : Row n) : (if x j=0 then 0 else 2*w j) = w j - (sign (x j):R)*w j := by
    by_cases h : x j=0 <;> simp [sign,h]; ring
  simp_rw [ident]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,component]
  simp

/-- Exact physical raw contraction after summing disjoint private background
    blocks, allowing an arbitrary fixed increment at each port. -/
theorem occupied_walsh [Inhabited R] (hz : (0:R)=default) (m : Fin 16) (g : R)
    (n : Port → ℕ) (w : ∀ p, Fin (n p) → R) (d : Port → R) :
    (∑ x : ∀ p, Row (n p),
      walsh (ringOps R) g (bias (fun p => d p + occupation (w p) (x p))) m) =
    (∏ p, (Fintype.card (Row (n p)):R)) *
      walsh (ringOps R) g (bias (fun p => d p + ∑ j, w p j)) m := by
  apply walsh_block_sum hz m g (fun p => Row (n p)) (fun p x => d p + occupation (w p) x)
  intro p
  rw [Finset.sum_add_distrib,occupation_sum,mul_add]
  simp

end ElevenTwenty.StrongAverage
#print axioms ElevenTwenty.StrongAverage.walsh_block_sum
#print axioms ElevenTwenty.StrongAverage.occupation_sum
#print axioms ElevenTwenty.StrongAverage.occupied_walsh
