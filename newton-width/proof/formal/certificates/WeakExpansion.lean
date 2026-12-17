import certificates.WeakCauchy
import certificates.SharedReference

namespace ElevenTwenty.WeakExpansion
open StrongRows WeakCauchy

variable {R P J A : Type} [CommRing R] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq J]

/-- One physical coefficient can be chosen per receiving port. -/
abbrev Choices (pool : P → Finset J) := ∀ p, Option (pool p)

def channel (y : Bool) (v : R) : R := if y then v else 1-v
def weight (pool : P → Finset J) (W : P → J → R) (p : P) : Option (pool p) → R
  | none => 1
  | some j => W p j
def message (pool : P → Finset J) (ref : A → P → R) (y : A → P → Bool)
    (bit : A → J → R) (a : A) (p : P) : Option (pool p) → R
  | none => channel (y a p) (ref a p)
  | some j => if y a p then bit a j else -bit a j

omit [DecidableEq J] in
/-- Before summing any physical bit, a single choice at port p has source j
    with its original assignment a. The same source index can recur. -/
theorem expand (pool : P → Finset J) (W : P → J → R) (ref : A → P → R)
    (y : A → P → Bool) (bit : A → J → R) (sat : A → R) :
    (∑ a, sat a * ∏ p, channel (y a p) (ref a p + ∑ j ∈ pool p, W p j*bit a j)) =
    ∑ s : Choices pool, (∏ p, weight pool W p (s p)) *
      ∑ a, sat a * ∏ p, message pool ref y bit a p (s p) := by
  classical
  have row (a : A) (p : P) : channel (y a p) (ref a p+∑ j∈pool p, W p j*bit a j) =
      ∑ o : Option (pool p), weight pool W p o * message pool ref y bit a p o := by
    rw [Fintype.sum_option]
    have hs := Finset.sum_attach (pool p) (fun j => W p j*bit a j)
    cases hy : y a p <;> simp [weight,message,hy,channel,Finset.sum_neg_distrib,
      hs,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
  simp_rw [row]
  simp_rw [Fintype.prod_sum,Finset.prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Specialization to the source-polynomial entry at every admissible weak
    position. The finite assignment space may already impose shared ports
    and SAT truth constraints. -/
theorem physical_expansion (φ : localRat →+* R) (e : ℕ) (pool : P → Finset J)
    (row : P → ℕ) (col : J → ℕ) (weak : ∀ p j, j∈pool p → col j%2^e≠row p%2^e)
    (ref : A → P → R) (y : A → P → Bool) (bit : A → J → Bool) (sat : A → R) :
    let W (p : P) (j : J) := if h : j∈pool p then
        φ (coefficient e (row p) (col j) (weak p j h)) else 0
    let X (a : A) (j : J) : R := if bit a j then 1 else 0
    (∑ a, sat a * ∏ p, channel (y a p) (ref a p + ∑ j ∈ pool p, W p j*X a j)) =
    ∑ s : Choices pool, (∏ p, weight pool W p (s p)) *
      ∑ a, sat a * ∏ p, message pool ref y X a p (s p) := by
  apply expand

open SignWick WeakFourier SharedReference WalshMultiaffine

/-- Reassign inserted bits to their unique private owner before any private
    sum. Multiple insertions in the same state use the very same assignment.
    The external reads are held fixed and may also coincide. -/
theorem owner_sum {h v : ℕ} (U : Fin v → Type) [∀ g, Fintype (U g)]
    (own : Fin h → Option (Fin v)) (read : Fin h → ∀ g, U g → R) (outside : Fin h → R)
    (localFactor : ∀ g, U g → R) :
    (∑ a : ∀ g, U g, (∏ g, localFactor g (a g)) *
      ∏ i, (match own i with | none => outside i | some g => read i g (a g))) =
    (∏ i, if own i=none then outside i else 1) *
      ∏ g, ∑ u, localFactor g u * ∏ i, if own i=some g then read i g u else 1 := by
  classical
  let E (i : Fin h) := if own i=none then outside i else 1
  let B (i : Fin h) (g : Fin v) (u : U g) := if own i=some g then read i g u else 1
  have one (i : Fin h) (a : ∀ g, U g) :
      (match own i with | none => outside i | some g => read i g (a g)) =
       E i*∏ g, B i g (a g) := by
    cases hit : own i with
    | none => simp [E,B,hit]
    | some g => simp [E,B,hit,Finset.prod_ite_eq,eq_comm]
  change _ = (∏ i, E i)*∏ g, ∑ u, localFactor g u*∏ i, B i g u
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [one]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i g => B i g (a g))]
  ac_rfl

/-- Finite marked-gadget table after fixing its four boundary bits.
    An assignment may constrain several physical core columns together.
    Every strong term still reads its original global background coordinate. -/
theorem marked_table {n : ℕ} (φ : localRat →+* R) (e : ℕ) (band : Port → Fin 256)
    (src : Port → Fin 255 → Fin n) (cut : Port → Bool)
    (coreBit rowBit : Row 4 → A → Port → Bool) (sat : Row 4 → A → R) (z : Row 4) :
    Integral (fun x : Row n => ∑ a, sat z a * ∏ p : Port,
      if cut p then (if rowBit z a p then 1 else -1) else
        channel (rowBit z a p)
          ((if coreBit z a p then φ (3+4*CauchyReference.parameter e) else 0) +
          ∑ i, (if x (src p i)=1 then
            φ (2*((3+4*CauchyReference.parameter e)*halfWeight (band p) i)) else 0))) := by
  classical
  let g := φ (3+4*CauchyReference.parameter e)
  let factor (a : A) (p : Port) : signRing n R :=
    if cut p then (if rowBit z a p then 1 else -1) else
      channel (rowBit z a p) ((if coreBit z a p then constHom g else 0) + background φ e (band p) (src p))
  let T : signRing n R := ∑ a, constHom (sat z a)*∏ p, factor a p
  have H : Integral T.val := T.property
  convert H using 1
  funext x
  change _ = atSign x T
  simp only [T,map_sum,map_mul,map_prod]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  cases hc : cut p <;> cases hy : rowBit z a p <;> cases hb : coreBit z a p <;>
    simp [factor,hc,hy,hb,channel,map_add,map_sub,g,atSign,constHom]
  all_goals simpa [atSign] using (background_at φ e (band p) (src p) x).symm

end ElevenTwenty.WeakExpansion
#print axioms ElevenTwenty.WeakExpansion.expand
#print axioms ElevenTwenty.WeakExpansion.physical_expansion
#print axioms ElevenTwenty.WeakExpansion.owner_sum
#print axioms ElevenTwenty.WeakExpansion.marked_table
