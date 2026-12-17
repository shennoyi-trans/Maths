import certificates.WalshMultiaffine
import certificates.WalshDifferences
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.PhysicalBias
open PhysicalWalsh WalshSamples WalshLanes WalshMultiaffine WalshLift Polynomial

def target (m : Fin 16) : ℤ := if [4,8,14].contains m.val then 1 else 0

private theorem base_tests (m : Fin 16) :
    let f := fun g => raw g (fun _ => 2) m
    (32:ℤ) ∣ f 3-16*target m ∧ (64:ℤ) ∣ f 7-f (-1) ∧
      (64:ℤ) ∣ f 7+f (-1)-2*f 3 ∧ (8:ℤ) ∣ f 3 ∧ (8:ℤ) ∣ f 7 := by
  have h := scalar_checks m
  dsimp only at h ⊢
  have val (g : ℤ) : (raw g (fun _ => 2) m) % 64 = (baseSample (g:ZMod 64).val m : ℤ) :=
    (ZMod.val_intCast _).symm.trans (congrArg Nat.cast (base_value m g))
  have a := val 3
  have b := val 7
  have c := val (-1)
  change _ = (baseSample 3 m : ℤ) at a
  change _ = (baseSample 7 m : ℤ) at b
  change _ = (baseSample 63 m : ℤ) at c
  cases ht : [4,8,14].contains m.val <;>
    simp only [target,ht,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

private abbrev Config (m : Fin 16) := Fin (expansion (expr m)).length
private noncomputable def termAt (m : Fin 16) (x : Config m) : Mono := (expansion (expr m))[x]
private noncomputable def w (m : Fin 16) (x : Config m) := (termAt m x).2
private noncomputable def b (m : Fin 16) (x : Config m) (p : Port) : Polynomial ℤ :=
  if p∈(termAt m x).1 then 0 else 1
private noncomputable def d (m : Fin 16) (x : Config m) (p : Port) : Polynomial ℤ :=
  if p∈(termAt m x).1 then 1 else 0

private theorem mono_prod {R : Type} [CommRing R] (s : Finset Port) (v : Port → R)
    (ev : Polynomial ℤ →+* R) :
    (∏ i, (ev (if i∈s then 0 else 1) + v i*ev (if i∈s then 1 else 0))) =
      ∏ i ∈ s, v i := by
  calc
    _ = ∏ i, (if i∈s then v i else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈s <;> simp [hi]
    _ = _ := Finset.prod_ite_mem_eq s v

private theorem model {R : Type} [CommRing R] [Inhabited R] (hz : (0:R)=default)
    (m : Fin 16) (g : R) (v : Port → R) :
    let ev := eval₂RingHom (Int.castRingHom R) g
    contraction (ev ∘ w m) (fun x i => ev (b m x i)) (fun x i => ev (d m x i)) v =
    walsh (ringOps R) g (bias v) m := by
  rw [actual_expansion hz]
  change (∑ x : Config m, _ ) = _
  have term (x : Config m) :
      (∏ i, ((eval₂RingHom (Int.castRingHom R) g) (b m x i) +
        v i*(eval₂RingHom (Int.castRingHom R) g) (d m x i))) =
        ∏ i ∈ (termAt m x).1, v i :=
    mono_prod (termAt m x).1 v (eval₂RingHom (Int.castRingHom R) g)
  simp_rw [term]
  change (∑ x : Config m, monomialValue g v (termAt m x)) = _
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum ((List.map_ofFn (f := termAt m) (g := monomialValue g v)).symm.trans
    (congrArg (List.map (monomialValue g v)) (List.ofFn_getElem (xs := expansion (expr m)))))

private def indicator (s : Finset Port) (i : Port) : ℤ := if i∈s then 1 else 0
private noncomputable def sample (m : Fin 16) (s : Finset Port) :=
  WalshDifferences.sample (w m) (b m) (d m) s

private theorem read_sample (m : Fin 16) (s : Finset Port) (g : ℤ) :
    (sample m s).eval g = raw g (bias (indicator s)) m := by
  have h := model (R := ℤ) rfl m g (indicator s)
  let ev := eval₂RingHom (Int.castRingHom ℤ) g
  have eq : ∀ t : Polynomial ℤ, t.eval g = ev t := by
    intro t; simp only [ev,coe_eval₂RingHom,Int.castRingHom_int,Polynomial.eval]
  calc
    _ = ev (contraction (w m) (b m) (d m) (fun i => if i∈s then 1 else 0)) := eq _
    _ = contraction (ev ∘ w m) (fun x i => ev (b m x i)) (fun x i => ev (d m x i))
        (indicator s) := by simp [contraction,indicator,apply_ite]
    _ = _ := h

private theorem bias_empty : bias (indicator ∅) = fun _ => (2:ℤ) := by
  funext n
  by_cases hn : n<140 <;> simp [bias,indicator,hn]

private theorem bias_one (j : Port) : bias (indicator {j}) = shiftOne j := by
  funext n
  by_cases hn : n<140
  · by_cases e : n=j.val <;> simp [bias,indicator,hn,shiftOne,Fin.ext_iff,e,eq_comm]
  · have ne : j.val≠n := by have := j.isLt; omega
    simp [bias,hn,shiftOne,ne]

private theorem bias_two (i j : Port) : bias (indicator {i,j}) = shiftPair i j := by
  funext n
  by_cases hn : n<140
  · by_cases h : n=i.val ∨ n=j.val <;> simp [bias,indicator,hn,shiftPair,Fin.ext_iff,h]
  · have hi := i.isLt
    have hj := j.isLt
    simp [bias,hn,shiftPair,show ¬(n=i.val ∨ n=j.val) by omega]

/-- The signed Walsh sum of the physical 49-row gadget, for arbitrary
independent port increments in an arbitrary commutative coefficient ring. -/
theorem uniform_walsh {R : Type} [CommRing R] [Inhabited R] (hz : (0:R)=default)
    (m : Fin 16) (z : R) (δ : Port → R) :
    ∃ k : R, walsh (ringOps R) (3+4*z) (bias (fun i => 4*δ i)) m =
      16*((target m:R)+2*k) := by
  have base := base_tests m
  have empty (g : ℤ) : (response (w m) (b m) (d m) ∅).eval g = raw g (fun _ => 2) m := by
    rw [WalshDifferences.zero]
    exact (read_sample m ∅ g).trans (by rw [bias_empty])
  have single (j : Port) (g : ℤ) : (sample m {j}).eval g = raw g (shiftOne j) m :=
    (read_sample m {j} g).trans (by rw [bias_one])
  have pair (i j : Port) : (sample m {i,j}).eval 3 = raw 3 (shiftPair i j) m :=
    (read_sample m {i,j} 3).trans (by rw [bias_two])
  have e8 (j : Port) (high : Bool) : (8:ℤ) ∣ raw (if high then 7 else 3) (shiftOne j) m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (singleton_sample m j high)
  rw [← model hz]
  apply integer_certificate
  · rw [empty]; exact base.1
  · rw [empty,empty]; exact base.2.1
  · rw [empty,empty,empty]; exact base.2.2.1
  · intro s hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    rw [WalshDifferences.single]
    change (8:ℤ) ∣ ((sample m {i})-(sample m ∅)).eval 3 ∧
      (8:ℤ) ∣ ((sample m {i})-(sample m ∅)).eval 7
    simp only [eval_sub,single,read_sample m ∅,bias_empty]
    exact ⟨dvd_sub (e8 i false) base.2.2.2.1,dvd_sub (e8 i true) base.2.2.2.2⟩
  · intro s hs
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    rw [WalshDifferences.mixed _ _ _ i j hij]
    change (2:ℤ) ∣ (sample m {i,j} - sample m {i} - sample m {j} + sample m ∅).eval 3
    simp only [eval_add,eval_sub,pair,single,read_sample m ∅,bias_empty]
    have two : (2:ℤ) ∣ 8 := by decide
    exact dvd_add (dvd_sub (dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (pair_sample m i j)) (two.trans (e8 i false))) (two.trans (e8 j false))) (two.trans base.2.2.2.1)

end ElevenTwenty.PhysicalBias
#print axioms ElevenTwenty.PhysicalBias.uniform_walsh
