import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ElevenTwenty.WalshLift
open Polynomial

private noncomputable def shifted (p : Polynomial ℤ) := p.comp (X + C 3)

private theorem jet {R : Type*} [CommRing R] (p : Polynomial ℤ) (z : R) :
    let t := shifted p
    p.eval₂ (Int.castRingHom R) (3+4*z) =
      (t.coeff 0 : R) + 4*z*(t.divX.coeff 0 : R) + 16*z^2*(t.divX.divX.coeff 0 : R) +
      64*z^3*(t.divX.divX.divX.eval₂ (Int.castRingHom R) (4*z)) := by
  let t := shifted p
  let ev := eval₂RingHom (Int.castRingHom R) (4*z)
  have h (s : Polynomial ℤ) : ev s = (4*z)*ev s.divX + (s.coeff 0 : R) := by
    have h' := congrArg ev (X_mul_divX_add s)
    simpa only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_X, eval₂_C,
      Int.coe_castRingHom] using h'.symm
  have he : ev t = p.eval₂ (Int.castRingHom R) (3+4*z) := by
    simp [ev,t,shifted,eval₂_comp,add_comm]
  change _ = (t.coeff 0 : R) + _ + _ + _
  rw [← he, h t, h t.divX, h t.divX.divX]
  change _ = (t.coeff 0 : R) + 4*z*(t.divX.coeff 0 : R) + 16*z^2*(t.divX.divX.coeff 0 : R)
    + 64*z^3*ev t.divX.divX.divX
  ring

private theorem intJet (p : Polynomial ℤ) (z : ℤ) :
    let t := shifted p
    p.eval (3+4*z) = t.coeff 0 + 4*z*t.divX.coeff 0 + 16*z^2*t.divX.divX.coeff 0
      + 64*z^3*t.divX.divX.divX.eval (4*z) := by
  simpa only [Int.castRingHom_int, Polynomial.eval, Int.cast_id] using jet (R := ℤ) p z

/-- Three integer evaluations, retaining a guard bit on the two differences,
certify a polynomial congruence over every commutative coefficient ring. -/
theorem three_samples {R : Type*} [CommRing R] (p : Polynomial ℤ) (q : ℤ)
    (h0 : 32 ∣ p.eval 3 - q) (h1 : 64 ∣ p.eval 7 - p.eval (-1))
    (h2 : 64 ∣ p.eval 7 + p.eval (-1) - 2*p.eval 3) (z : R) :
    (32:R) ∣ p.eval₂ (Int.castRingHom R) (3+4*z) - (q:R) := by
  have e0 := intJet p 0
  have ep := intJet p 1
  have em := intJet p (-1)
  norm_num at e0 ep em
  let t := shifted p
  obtain ⟨u,hu⟩ : (32:ℤ) ∣ t.coeff 0 - q := by dsimp [t]; omega
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨u₂, hu₂⟩ := h2
  obtain ⟨v,hv⟩ : (32:ℤ) ∣ 4*t.divX.coeff 0 := by
    refine ⟨u₁ - t.divX.divX.divX.eval 4 - t.divX.divX.divX.eval (-4), ?_⟩
    norm_num [t]; linarith
  obtain ⟨w,hw⟩ : (32:ℤ) ∣ 16*t.divX.divX.coeff 0 := by
    refine ⟨u₂ - t.divX.divX.divX.eval 4 + t.divX.divX.divX.eval (-4), ?_⟩
    norm_num [t]; linarith
  have hu' : (t.coeff 0 : R) - (q:R) = 32*(u:R) := by exact_mod_cast congrArg (Int.castRingHom R) hu
  have hv' : 4*(t.divX.coeff 0 : R) = 32*(v:R) := by exact_mod_cast congrArg (Int.castRingHom R) hv
  have hw' : 16*(t.divX.divX.coeff 0 : R) = 32*(w:R) := by exact_mod_cast congrArg (Int.castRingHom R) hw
  refine ⟨(u:R)+z*(v:R)+z^2*(w:R)+2*z^3*(t.divX.divX.divX.eval₂ (Int.castRingHom R) (4*z)), ?_⟩
  rw [jet]
  linear_combination hu' + z*hv' + z^2*hw'

theorem two_samples {R : Type*} [CommRing R] (p : Polynomial ℤ)
    (h0 : 8 ∣ p.eval 3) (h1 : 8 ∣ p.eval 7) (z : R) :
    (8:R) ∣ p.eval₂ (Int.castRingHom R) (3+4*z) := by
  have e0 := intJet p 0
  have ep := intJet p 1
  norm_num at e0 ep
  let t := shifted p
  obtain ⟨u,hu⟩ : (8:ℤ) ∣ t.coeff 0 := by dsimp [t]; omega
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨v,hv⟩ : (8:ℤ) ∣ 4*t.divX.coeff 0 := by
    refine ⟨u₁-u-2*t.divX.divX.coeff 0-8*t.divX.divX.divX.eval 4, ?_⟩
    dsimp [t] at hu ⊢
    norm_num; linarith
  have hu' : (t.coeff 0 : R) = 8*(u:R) := by exact_mod_cast congrArg (Int.castRingHom R) hu
  have hv' : 4*(t.divX.coeff 0 : R) = 8*(v:R) := by exact_mod_cast congrArg (Int.castRingHom R) hv
  refine ⟨(u:R)+z*(v:R)+2*z^2*(t.divX.divX.coeff 0 : R)+
    8*z^3*(t.divX.divX.divX.eval₂ (Int.castRingHom R) (4*z)), ?_⟩
  rw [jet]
  linear_combination hu' + z*hv'

theorem one_sample {R : Type*} [CommRing R] (p : Polynomial ℤ)
    (h0 : 2 ∣ p.eval 3) (z : R) : (2:R) ∣ p.eval₂ (Int.castRingHom R) (3+4*z) := by
  have e0 := intJet p 0
  norm_num at e0
  obtain ⟨u,hu⟩ := h0
  let t := shifted p
  have eq : t.coeff 0 = 2*u := e0.symm.trans hu
  have eq' : (t.coeff 0 : R) = 2*(u:R) := by exact_mod_cast congrArg (Int.castRingHom R) eq
  refine ⟨(u:R)+2*z*(t.divX.coeff 0 : R)+8*z^2*(t.divX.divX.coeff 0 : R)+
    32*z^3*(t.divX.divX.divX.eval₂ (Int.castRingHom R) (4*z)),?_⟩
  rw [jet]
  linear_combination eq'

section Ports
variable {P X R : Type*} [Fintype P] [DecidableEq P] [Fintype X] [CommRing R]

/-- The outer index may include row states, internal equality bits and the
four exposed bits. Its weight includes the chosen Walsh character. -/
def contraction (w : X → R) (base direction : X → P → R) (δ : P → R) : R :=
  ∑ x, w x * ∏ i, (base x i + δ i * direction x i)

def response (w : X → R) (base direction : X → P → R) (s : Finset P) : R :=
  ∑ x, w x * (∏ i ∈ s, direction x i) * ∏ i ∈ sᶜ, base x i

theorem expand_ports (w : X → R) (base direction : X → P → R) (δ : P → R) :
    contraction w base direction δ =
      ∑ s : Finset P, (∏ i ∈ s, δ i) * response w base direction s := by
  unfold contraction response
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [add_comm (base x _)]
  rw [Fintype.prod_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib]
  ring

/-- Independent variation of all port biases with no regularity or
division hypothesis on the coefficient ring. -/
theorem stable_walsh (w : X → R) (base direction : X → P → R) (q : R)
    (h0 : (32:R) ∣ response w base direction ∅ - 16*q)
    (h1 : ∀ s, s.card = 1 → (8:R) ∣ response w base direction s)
    (h2 : ∀ s, s.card = 2 → (2:R) ∣ response w base direction s)
    (δ : P → R) :
    ∃ k : R, contraction w base direction (fun i => 4*δ i) = 16*(q+2*k) := by
  classical
  let term := fun s : Finset P => (∏ i ∈ s, 4*δ i) * response w base direction s
  have hd : ∀ s ∈ (Finset.univ : Finset (Finset P)).erase ∅, (32:R) ∣ term s := by
    intro s hs
    have hn := Finset.ne_of_mem_erase hs
    have hcard := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
    change (32:R) ∣ (∏ i ∈ s, 4*δ i) * response w base direction s
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    by_cases hs1 : s.card = 1
    · obtain ⟨c,hc⟩ := h1 s hs1
      refine ⟨(∏ i ∈ s, δ i)*c, ?_⟩
      rw [hc,hs1]; ring
    by_cases hs2 : s.card = 2
    · obtain ⟨c,hc⟩ := h2 s hs2
      refine ⟨(∏ i ∈ s, δ i)*c, ?_⟩
      rw [hc,hs2]; ring
    obtain ⟨j,hj⟩ : ∃ j, s.card = 3+j := ⟨s.card-3,by omega⟩
    refine ⟨2*4^j*(∏ i ∈ s, δ i)*response w base direction s, ?_⟩
    rw [hj,pow_add]; ring
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := Finset.dvd_sum hd
  have collect := Finset.sum_erase_add (Finset.univ : Finset (Finset P)) term
    (Finset.mem_univ (∅ : Finset P))
  rw [expand_ports]
  change ∃ k : R, ∑ s, term s = 16*(q+2*k)
  rw [← collect,hb]
  refine ⟨a+b,?_⟩
  simp only [term,Finset.prod_empty,one_mul]
  linear_combination ha

end Ports

/-- A single integer-sample contract for an actual product-of-channels
network. The configuration weight, port bases, and directions are polynomials
in the common physical slope. -/
theorem integer_certificate {X P R : Type*} [Fintype X] [Fintype P] [DecidableEq P]
    [CommRing R] (w : X → Polynomial ℤ) (b d : X → P → Polynomial ℤ) (q : ℤ)
    (h0 : 32 ∣ (response w b d ∅).eval 3 - 16*q)
    (hp : 64 ∣ (response w b d ∅).eval 7 - (response w b d ∅).eval (-1))
    (hs : 64 ∣ (response w b d ∅).eval 7 + (response w b d ∅).eval (-1) -
      2*(response w b d ∅).eval 3)
    (h1 : ∀ s : Finset P, s.card=1 → 8 ∣ (response w b d s).eval 3 ∧
      8 ∣ (response w b d s).eval 7)
    (h2 : ∀ s : Finset P, s.card=2 → 2 ∣ (response w b d s).eval 3)
    (z : R) (δ : P → R) :
    let ev := Polynomial.eval₂RingHom (Int.castRingHom R) (3+4*z)
    ∃ k : R, contraction (ev ∘ w) (fun x i => ev (b x i)) (fun x i => ev (d x i))
      (fun i => 4*δ i) = 16*((q:R)+2*k) := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom R) (3+4*z)
  have transfer (s : Finset P) :
      response (ev ∘ w) (fun x i => ev (b x i)) (fun x i => ev (d x i)) s =
      ev (response w b d s) := by simp [response]
  apply stable_walsh
  · rw [transfer]
    change (32:R) ∣ Polynomial.eval₂ (Int.castRingHom R) _ _ - 16*(q:R)
    simpa only [Int.cast_mul,Int.cast_ofNat] using three_samples _ (16*q) h0 hp hs z
  · intro s h
    rw [transfer]
    exact two_samples _ (h1 s h).1 (h1 s h).2 z
  · intro s h
    rw [transfer]
    exact one_sample _ (h2 s h) z

end ElevenTwenty.WalshLift
#print axioms ElevenTwenty.WalshLift.three_samples
#print axioms ElevenTwenty.WalshLift.two_samples
#print axioms ElevenTwenty.WalshLift.one_sample
#print axioms ElevenTwenty.WalshLift.expand_ports
#print axioms ElevenTwenty.WalshLift.stable_walsh
#print axioms ElevenTwenty.WalshLift.integer_certificate
