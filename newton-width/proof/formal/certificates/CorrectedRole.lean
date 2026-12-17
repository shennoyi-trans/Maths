import certificates.CorrectedPacket
import certificates.RolePackets
import certificates.RoleLaw

namespace ElevenTwenty.CorrectedRole
open PacketSliceWords CorrectedPacket WeightedPascal TorusAdjacency TorusRoleFibers
open RolePackets Finset
open scoped Classical
variable {P V : Type} {n : ℕ}

def blocks (e : V ≃ P × Fin n) : (Fin 4 → V → Bit) ≃ (P → Word n) where
  toFun w p j i := w i (e.symm (p,j))
  invFun a i v := a (e v).1 (e v).2 i
  left_inv w := by funext i v; simp
  right_inv a := by funext p j i; simp

noncomputable def moment [Fintype P] (F : P → Fin n → Symbol → Symbol)
    (w : Symbol → Symbol → ℕ) (x : P → Word n) :=
  ∏ p,∏ i,w (mode (x p) i) (mode (fun j => F p j (x p j)) i)

theorem iid [Fintype P] (F : P → Fin n → Symbol → Symbol) (w : Symbol → Symbol → ℕ)
    (cap : P → Fin n → ℕ) (step : ∀ p i b v,(∑ s,w (b+s) (v+F p i s))≤cap p i) :
    (∑ x : P → Word n,moment F w x)≤∏ p,∏ i,cap p i := by
  classical
  unfold moment
  rw [←Fintype.prod_sum (fun p (a : Word n) => ∏ i,w (mode a i) (mode (fun j => F p j (a j)) i))]
  exact prod_le_prod (fun p _ => CorrectedPacket.packet n (F p) w (cap p) (step p))

/-- Compare the full corrected moment on one physical role with the product bound.
    The role may carry arbitrary small-cycle and winding components. -/
theorem physical {x y : ℕ} [Fintype P] (e : Location x y ≃ P × Fin n) (r : Fin 3)
    (F : P → Fin n → Symbol → Symbol) (w : Symbol → Symbol → ℕ)
    (cap : P → Fin n → ℕ) (step : ∀ p i b v,(∑ s,w (b+s) (v+F p i s))≤cap p i) :
    (∑ a : Cycles x y 4,(moment F w (blocks e (readRole x y 4 r a)):ℝ)) / Nat.card (Cycles x y 4) ≤
      (2:ℝ)^(4*(orbitCount x y r-1))*
        ((∏ p,∏ i,cap p i : ℕ) / (Nat.card (P → Word n):ℝ)) := by
  have density := RoleLaw.expectation x y 4 r (fun a => (moment F w (blocks e a):ℝ)) (fun _ => Nat.cast_nonneg _)
  apply density.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.card_congr (blocks e),Equiv.sum_comp (blocks e) (fun a => (moment F w a:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast iid F w cap step

end ElevenTwenty.CorrectedRole
#print axioms ElevenTwenty.CorrectedRole.iid
#print axioms ElevenTwenty.CorrectedRole.physical
