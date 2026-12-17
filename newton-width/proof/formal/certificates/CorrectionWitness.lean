import certificates.CorrectedMixture

namespace ElevenTwenty.CorrectionWitness
open CorrectedMixture CorrectedRole CorrectedPacket CorrectionPrices PacketSliceWords WeightedPascal
open Finset
open scoped Classical
variable {P : Type} [Fintype P] {n : ℕ}

def repair (F : P → Fin n → Symbol → Symbol) (x y : P → Word n) (s : P × Fin n) :=
  F s.1 s.2 (x s.1 s.2)+y s.1 s.2

/-- A given physical outer/partial pair determines the same correction used in the
    role partition sum. Distinct pairs need not determine different summands. -/
theorem summand (F : P → Fin n → Symbol → Symbol) (x y : P → Word n)
    (w : Symbol → Symbol → ℕ) :
    (cost (repair F x y):ℝ)*(∏ p,∏ i,w (mode (x p) i) (mode (y p) i) : ℕ)≤total F w x := by
  have recover (p : P) (j : Fin n) : F p j (x p j)+repair F x y (p,j)=y p j := by
    simp only [repair,←add_assoc,ZModModule.add_self,zero_add]
  have nonneg (e : P × Fin n → Symbol) (_ : e∈univ) :
      0≤(cost e:ℝ)*moment (fun p i s => F p i s+e (p,i)) w x :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h := single_le_sum nonneg (mem_univ (repair F x y))
  simpa only [moment,recover,total] using h

def compatible (x y : P → Word n) := ∀ p i,allowed (mode (x p) i) (mode (y p) i)
def side (b : Bool) (q y : Symbol) := if b then y+q else y
noncomputable def nonzeroSide (b : Bool) (x y : P → Word n) :=
  (univ.filter (fun pi : P × Fin n => side b (mode (x pi.1) pi.2) (mode (y pi.1) pi.2)≠0)).card

theorem ordinary_witness (F : P → Fin n → Symbol → Symbol) (x y : P → Word n) (h : compatible x y) :
    (cost (repair F x y):ℝ) ≤ total F ordinary x := by
  simpa only [ordinary,ite_eq_left (h _ _),prod_const_one,Nat.cast_one,mul_one]
    using summand F x y ordinary

theorem marked_witness (F : P → Fin n → Symbol → Symbol) (x y : P → Word n) (h : compatible x y) (b : Bool) :
    (cost (repair F x y):ℝ)*(4:ℝ)^nonzeroSide b x y ≤ total F (marked b) x := by
  have eq (q z : Symbol) (ok : allowed q z) :
      marked b q z = (if side b q z≠0 then 4 else 1) := by
    rcases ok with hz|hz <;> subst z <;> cases b <;> by_cases e : q=0 <;>
      simp [marked,side,MarkedAffine.score,e,ZModModule.add_self]
  have prod : (∏ p,∏ i,marked b (mode (x p) i) (mode (y p) i))=4^nonzeroSide b x y := by
    simp only [eq _ _ (h _ _)]
    rw [←Fintype.prod_prod_type (fun s : P × Fin n => if side b (mode (x s.1) s.2) (mode (y s.1) s.2)≠0 then 4 else (1:ℕ))]
    simp only [←prod_filter,prod_const,nonzeroSide]
  simpa only [prod,Nat.cast_pow,Nat.cast_ofNat] using summand F x y (marked b)

end ElevenTwenty.CorrectionWitness
#print axioms ElevenTwenty.CorrectionWitness.summand
#print axioms ElevenTwenty.CorrectionWitness.ordinary_witness
#print axioms ElevenTwenty.CorrectionWitness.marked_witness
