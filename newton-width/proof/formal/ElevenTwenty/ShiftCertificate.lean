module
public import ElevenTwenty.PairCone
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace ElevenTwenty

/-- Pack a finite coefficient list least-significant digit first. -/
def coefficientPack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + base * coefficientPack base cs

def coefficientDigitsLE (base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => (a == 0) && (b == 0)
  | n+1, a, b => decide (a % base ≤ b % base) &&
      coefficientDigitsLE base n (a / base) (b / base)

/-- Evaluate against any ordered list of real monomial weights. -/
def coefficientEvaluation : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, w => c * w 0 + coefficientEvaluation cs (fun i => w (i+1))

/-- Semantic interpretation of a checked digit comparison for two
coefficient lists with a common monomial order and no carries. -/
theorem coefficientCertificate_sound (base : ℕ) (hb : 0 < base)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hx : ∀ c ∈ xs, c < base) (hy : ∀ c ∈ ys, c < base)
    (hd : coefficientDigitsLE base xs.length (coefficientPack base xs)
      (coefficientPack base ys) = true)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    coefficientEvaluation xs w ≤ coefficientEvaluation ys w := by
  induction xs generalizing ys w with
  | nil =>
    cases ys <;> simp_all [coefficientEvaluation]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx0 := hx x (by simp)
      have hy0 := hy y (by simp)
      simp only [List.length_cons, coefficientPack, coefficientDigitsLE,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx0, Nat.div_eq_of_lt hy0,
        Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hd
      have htail := ih ys (by simpa using hlen)
        (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc]))
        hd.2 (fun i => w (i+1)) (fun i => hw (i+1))
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hd.1) (hw 0)) htail

/-- In the polynomial specialization each weight is the actual real monomial.
The lists must use the same exponent map, which may have zero-coefficient gaps. -/
theorem monomialCertificate_sound {ι : Type*} [Fintype ι] (base : ℕ) (hb : 0 < base)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hx : ∀ c ∈ xs, c < base) (hy : ∀ c ∈ ys, c < base)
    (hd : coefficientDigitsLE base xs.length (coefficientPack base xs)
      (coefficientPack base ys) = true)
    (exponents : ℕ → ι → ℕ) (x : ι → ℝ) (h : ∀ j, 0 ≤ x j) :
    coefficientEvaluation xs (fun i => ∏ j, x j ^ exponents i j) ≤
    coefficientEvaluation ys (fun i => ∏ j, x j ^ exponents i j) := by
  apply coefficientCertificate_sound base hb xs ys hlen hx hy hd
  intro i
  exact Finset.prod_nonneg (fun j _ => pow_nonneg (h j) _)

theorem pairedFiberBudgets :
    (31/64 : ℚ)*(4/3) - (1+7/32)/2 = 7/192 ∧
    (7/24576 : ℚ) - 1/32768 - 1/65536 > 1/8192 ∧
    (2159/1000 : ℚ)*(5/4)^2 < (3/2)^3 := by norm_num

/-- The exact finite transfer across one shared shift. -/
theorem sharedShift_transfer {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (shift : X → G) (weight : X → ℝ) (response : G → ℝ) :
    ∑ x, weight x * response (shift x) =
      ∑ s, (∑ x, if shift x = s then weight x else 0) * response s := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

end ElevenTwenty
