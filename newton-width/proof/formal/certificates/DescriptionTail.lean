import certificates.VertexDeviation
import certificates.ModalViolations
import certificates.InstalledSlope
import certificates.MatchingOverhead

namespace ElevenTwenty.DescriptionTail
open TorusAdjacency TorusRoleFibers SlopeWalsh PoolVariance OuterDeviation ModalViolations
open CoreStockLabels RepairedRoot
open scoped Classical
attribute [local irreducible] Nat.pow ZMod

variable {x y : ℕ} {K : Type} [Fintype K]
local notation "V" => Location x y
local notation "W" => Cycles x y 4

def excessive (obs : Fin 3 → V → K) (w : W) (F : K → G → G) :=
  3/80+1/2048 < errorRate obs (fun _ => F) ∧
  ∃ u : W,errors obs F w u≤3*(Fintype.card V:ℝ)/80

theorem chance_mono {A : Type} [Finite A] (p q : A → Prop) (h : ∀ a,p a→q a) : chance p≤chance q := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective (fun z : {a // p a} => (⟨z.val,h _ z.property⟩ : {a // q a}))
    (fun _ _ e => Subtype.ext (congrArg (fun z : {a // q a} => z.val) e))

theorem bound (hx : 0<x) (hy : 0<y) (obs : Fin 3 → V → K) :
    chance (fun w => ∃ F,excessive obs w F) ≤
      Fintype.card (K → G → G)*(4*Real.exp (-(Fintype.card V:ℝ)/(32*2048^2))) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  apply table_union; intro F
  let N : ℝ := Fintype.card (Location (a+1) (b+1))
  have pos : 0<N := by change 0<(Fintype.card _:ℝ); exact_mod_cast Fintype.card_pos
  have implication (w : Cycles (a+1) (b+1) 4) (h : excessive obs w F) :
      N*(1/2048)≤N*errorRate obs (fun _ => F)-
      ∑ z,bad (violation obs (fun _ => F) z (VertexDeviation.read w z)) := by
    obtain ⟨high,u,hu⟩ := h
    have c := covers obs F w u
    change (∑ z,bad (violation obs (fun _ => F) z (VertexDeviation.read w z))) ≤ _ at c
    change _ ≤ 3*N/80 at hu
    linarith only [mul_lt_mul_of_pos_left high pos,hu,c]
  exact (chance_mono _ _ implication).trans (VertexDeviation.sampled obs (fun _ => F))

end ElevenTwenty.DescriptionTail
#print axioms ElevenTwenty.DescriptionTail.bound
