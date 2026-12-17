import certificates.CorrectionLinks

namespace ElevenTwenty.NormalizedMixture
open CorrectedMixture CorrectedRole PacketSliceWords TorusAdjacency TorusRoleFibers
open Finset PoolVariance CorrectedPacket WeightedPascal
open scoped Classical
variable {P : Type} [Fintype P] {n x y : ℕ}

private theorem card_words : Nat.card (P → Word n)=16^Fintype.card (P × Fin n) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun]
  simp only [Symbol,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,Fintype.card_prod]
  rw [show (16:ℕ)=2^4 by decide,←pow_mul]; congr 1; ring

theorem bound (e : Location x y ≃ P × Fin n) (r : Fin 3) (F : P → Fin n → Symbol → Symbol)
    (w : Symbol → Symbol → ℕ) (cap : P → Fin n → ℕ) (g : P → Fin n → ℝ)
    (step : ∀ p i b v c,(∑ s,w (b+s) (v+(F p i s+c)))≤cap p i)
    (norm : ∀ p i,(cap p i:ℝ)/16≤g p i) :
    let N := Fintype.card (P × Fin n)
    mean (fun a => total F w (CorrectedRole.blocks e (readRole x y 4 r a)))≤
      (1039:ℝ)^N*((2:ℝ)^(4*(orbitCount x y r-1))*∏ p,∏ i,g p i) := by
  intro N
  have h := CorrectedMixture.bound e r F w cap step
  rw [card_words,Nat.cast_pow,Nat.cast_ofNat] at h
  push_cast at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a (p : P) := prod_le_prod₀ (s:=univ)
    (fun (i : Fin n) _ => (by positivity : (0:ℝ)≤(cap p i:ℝ)/16)) (fun i _ => norm p i)
  have b := prod_le_prod₀ (s:=univ)
    (fun (p : P) _ => (show 0≤∏ i,(cap p i:ℝ)/16 by positivity)) (fun p _ => a p)
  simpa only [prod_div_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    ←pow_mul,Nat.mul_comm n (Fintype.card P)] using b

variable (e : Location x y ≃ P × Fin n) (r : Fin 3) (F : P → Fin n → Symbol → Symbol)
  (c : P → Fin n → Symbol)

theorem ordinary_role (A : Symbol →+ Symbol) (nz : A≠0) (ni : A≠AddMonoidHom.id _) :
    mean (fun a => total F ordinary (CorrectedRole.blocks e (readRole x y 4 r a)))≤
      (1039:ℝ)^Fintype.card (P × Fin n)*((2:ℝ)^(4*(orbitCount x y r-1))*
      ∏ p,∏ i,(9/16+((mistakes (F p i) A (c p i)).card:ℝ)/16)) := by
  apply bound e r F ordinary (fun p i => 9+(mistakes (F p i) A (c p i)).card)
  · exact fun p i b v t => ordinary_slot _ A _ t b v nz ni
  · intro p i; push_cast; linarith

theorem marked_role (comp : Bool) :
    let A : Symbol →+ Symbol := if comp then AddMonoidHom.id _ else 0
    mean (fun a => total F (marked comp) (CorrectedRole.blocks e (readRole x y 4 r a)))≤
      (1039:ℝ)^Fintype.card (P × Fin n)*((2:ℝ)^(4*(orbitCount x y r-1))*
      ∏ p,∏ i,(1+(22/7)*(((mistakes (F p i) A (c p i)).card:ℝ)/16))) := by
  intro A
  apply bound e r F (marked comp) (fun p i => (112+22*(mistakes (F p i) A (c p i)).card)/7)
  · intro p i b v t
    apply (Nat.le_div_iff_mul_le (by decide : 0<7)).mpr
    simpa only [Nat.mul_comm _ 7] using marked_slot (F p i) comp (c p i) t b v
  · intro p i
    let k := (mistakes (F p i) A (c p i)).card
    have h : (((112+22*k)/7:ℕ):ℝ)*7≤112+22*(k:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (112+22*k) 7
    change (((112+22*k)/7:ℕ):ℝ)/16≤1+(22/7)*((k:ℝ)/16)
    linarith only [h]

end ElevenTwenty.NormalizedMixture
#print axioms ElevenTwenty.NormalizedMixture.bound
#print axioms ElevenTwenty.NormalizedMixture.ordinary_role
#print axioms ElevenTwenty.NormalizedMixture.marked_role
