import certificates.ResidualPairs
import Mathlib.Data.Fintype.BigOperators

namespace ElevenTwenty.RootPairing
open ResidualPairs
open scoped Classical

variable {a b : ℕ} {A : Word (a+1) → Type} [∀ c,Fintype (A c)]
  (endAt : ∀ c,A c × Bool ↪ Pool (32*b) c)

def coded (c : Word (a+1)) : A c × Bool ↪ Address (Tail a b) :=
  (endAt c).trans (code c).toEmbedding

variable (outside : ∀ c x,(coded endAt c x).1≠63)
  (occupied : ∀ c x,(coded endAt c x).2.1.val<2)

abbrev Extra (c : Word (a+1)) := ResidualPairs.Extra (coded endAt c) (outside c) (occupied c)

noncomputable def pairs : ((Sigma A ⊕ Sigma (Extra endAt outside occupied)) × Bool) ≃
    (Σ c : Word (a+1),Pool (32*b) c) :=
  ((((Equiv.sigmaSumDistrib A (Extra endAt outside occupied)).symm.prodCongr (Equiv.refl Bool)).trans
    (Equiv.sigmaProdDistrib _ _))).trans (Equiv.sigmaCongrRight (fun c =>
      (allPairs (coded endAt c) (outside c) (occupied c)).trans (code c).symm))

theorem original (c : Word (a+1)) (z : A c) (i : Bool) :
    pairs endAt outside occupied (.inl ⟨c,z⟩,i)=⟨c,endAt c (z,i)⟩ := by
  exact congrArg (Sigma.mk c) ((code c).symm_apply_apply (endAt c (z,i)))

theorem same_label (c : Word (a+1)) (q : Extra endAt outside occupied c) (i : Bool) :
    (pairs endAt outside occupied (.inr ⟨c,q⟩,i)).1=c := rfl

noncomputable def residual : Sigma (Extra endAt outside occupied) × Bool ≃
    (Σ c : Word (a+1), {x : Address (Tail a b) // x ∉ Set.range (coded endAt c)}) :=
  (Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight (fun c =>
    extraPairs (coded endAt c) (outside c) (occupied c)))

theorem twice_columns :
    2 * Fintype.card (Sigma A ⊕ Sigma (Extra endAt outside occupied)) =
      Fintype.card (Σ c : Word (a+1),Pool (32*b) c) := by
  simpa only [Fintype.card_prod,Fintype.card_bool,mul_comm 2] using
    Fintype.card_congr (pairs endAt outside occupied)

/-- Lane is the outer factor of the base-copy number. The two spare bits
    at the fixed unequal digits can carry the remaining factor four of 280. -/
def laneSize (f k h : ℕ) := 70*2^h*2^f*64^(k+h)

theorem endpoint_mass (f k h : ℕ) :
    Fintype.card (Σ c : Word ((k+h+1)+1), Pool (32*laneSize f k h) c)=
    35*2^(f+20*(k+h+2)-8-k) := by
  have eq : 32*laneSize f k h=OrderedStock.baseCount f (k+h) h := by
    unfold laneSize OrderedStock.baseCount
    ring
  rw [eq]
  simp only [Pool,Fintype.card_sigma]
  rw [Finset.sum_comm]
  exact OrderedStock.root_mass f k h

theorem completed_mass (f k h : ℕ) {C : Word (k+h+1+1) → Type} [∀ c,Fintype (C c)]
    (e : ∀ c,C c × Bool ↪ Pool (32*laneSize f k h) c)
    (o : ∀ c x,(coded e c x).1≠63) (l : ∀ c x,(coded e c x).2.1.val<2) :
    2*Fintype.card (Sigma C ⊕ Sigma (Extra e o l))=35*2^(f+20*(k+h+2)-8-k) :=
  (twice_columns e o l).trans (endpoint_mass f k h)

end ElevenTwenty.RootPairing
#print axioms ElevenTwenty.RootPairing.original
#print axioms ElevenTwenty.RootPairing.same_label
#print axioms ElevenTwenty.RootPairing.residual
#print axioms ElevenTwenty.RootPairing.completed_mass
