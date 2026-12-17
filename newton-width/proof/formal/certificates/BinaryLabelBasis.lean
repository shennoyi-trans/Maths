import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Finite.Prod

namespace ElevenTwenty.BinaryLabelBasis

abbrev W := BitVec 6
abbrev Triple := W × W × W
def zero : Triple := (0,0,0)
def add (x y : Triple) : Triple := (x.1 ^^^ y.1,x.2.1 ^^^ y.2.1,x.2.2 ^^^ y.2.2)
def coord (j : ℕ) (x : Triple) : W := if j=0 then x.1 else if j=1 then x.2.1 else x.2.2
def single (j : ℕ) (x : W) : Triple := if j=0 then (x,0,0) else if j=1 then (0,x,0) else (0,0,x)

theorem coord_add (j : ℕ) (x y : Triple) : coord j (add x y)=coord j x ^^^ coord j y := by
  by_cases a : j=0 <;> by_cases b : j=1 <;> simp [add,coord,a,b]
theorem single_add (j : ℕ) (x y : W) : single j (x ^^^ y)=add (single j x) (single j y) := by
  by_cases a : j=0 <;> by_cases b : j=1 <;> simp [add,single,a,b]
theorem single_zero (j : ℕ) : single j 0=zero := by
  by_cases a : j=0 <;> by_cases b : j=1 <;> simp [zero,single,a,b]

/-- Multiply a polynomial-basis digit by X modulo X^6+X+1. -/
def xtime (c : W) := (c <<< 1) ^^^ (if c.getLsbD 5 then 3 else 0)
def powerX (c : W) : ℕ → W
  | 0 => c
  | i+1 => xtime (powerX c i)
def xorSum (cols : ℕ → W) (x : W) : ℕ → W
  | 0 => 0
  | i+1 => (if x.getLsbD i then cols i else 0) ^^^ xorSum cols x i
def mul (c x : W) := xorSum (powerX c) x 6

private theorem combine (a b : Bool) (c l r : W) :
    (if a ^^ b then c else 0) ^^^ (l ^^^ r)=
    ((if a then c else 0) ^^^ l) ^^^ ((if b then c else 0) ^^^ r) := by
  cases a <;> cases b <;> simp
  · ac_rfl
  · ac_rfl
  · calc
      l ^^^ r = (c ^^^ c) ^^^ (l ^^^ r) := by simp
      _ = _ := by ac_rfl

theorem xorSum_add (cols : ℕ → W) (x y : W) (i : ℕ) :
    xorSum cols (x ^^^ y) i=xorSum cols x i ^^^ xorSum cols y i := by
  induction i with
  | zero => simp [xorSum]
  | succ i ih => simp only [xorSum,BitVec.getLsbD_xor,ih]; apply combine

theorem mul_add (c x y : W) : mul c (x ^^^ y)=mul c x ^^^ mul c y := xorSum_add .. 

def form (c x : Triple) := (mul c.1 x.1 ^^^ mul c.2.1 x.2.1) ^^^ mul c.2.2 x.2.2
theorem form_add (c x y : Triple) : form c (add x y)=form c x ^^^ form c y := by
  simp only [form,add,mul_add]
  ac_rfl

private theorem xorSum_bit (y : W) (n j : ℕ) (hn : n≤6) :
    (xorSum (BitVec.twoPow 6) y n).getLsbD j=(decide (j<n) && y.getLsbD j) := by
  induction n with
  | zero => simp [xorSum]
  | succ i ih =>
    have lt : i<6 := by omega
    rw [xorSum,BitVec.getLsbD_xor,ih (by omega)]
    by_cases eq : j=i
    · subst j
      cases y.getLsbD i <;> simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_twoPow] <;> simp [lt]
    · have cut : (j<i+1)=(j<i) := propext (by omega)
      cases y.getLsbD i <;> simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_twoPow] <;> simp [Ne.symm eq,cut]

theorem expand (x : W) : xorSum (BitVec.twoPow 6) x 6=x :=
  BitVec.eq_of_getLsbD_eq (fun j hj => by rw [xorSum_bit x 6 j (by decide)]; simp [hj])

/-- Eighteen individually witnessed basis preimages certify a permutation
    of all 262144 triples for any additive map. -/
theorem bijective (F : Triple → Triple) (hom : ∀ x y,F (add x y)=add (F x) (F y))
    (units : ∀ j : Fin 3,∀ i : Fin 6,∃ z,F z=single j.val (BitVec.twoPow 6 i.val)) :
    Function.Bijective F := by
  have hz : F zero=zero := by
    have h := hom zero zero
    simpa [add,zero] using h
  have sums {x y : Triple} (a : ∃ u,F u=x) (b : ∃ v,F v=y) : ∃ w,F w=add x y := by
    obtain ⟨u,rfl⟩ := a; obtain ⟨v,rfl⟩ := b; exact ⟨_,hom u v⟩
  have component (j : Fin 3) (x : W) : ∃ z,F z=single j.val x := by
    have sub (n : ℕ) (hn : n≤6) : ∃ z,F z=single j.val (xorSum (BitVec.twoPow 6) x n) := by
      induction n with
      | zero => exact ⟨_,hz.trans (single_zero _).symm⟩
      | succ i ih =>
        have h := ih (by omega)
        cases hb : x.getLsbD i with
        | false => simpa [xorSum,hb] using h
        | true =>
          simpa only [xorSum,hb,ite_true,single_add] using sums (units j ⟨i,by omega⟩) h
    simpa [expand] using sub 6 (by decide)
  let _ : Finite W := Finite.of_injective (BitVec.toFin (w:=6)) (fun _ _ h => congrArg BitVec.ofFin h)
  apply (Finite.surjective_iff_bijective).mp
  rintro ⟨a,b,c⟩
  simpa [single,add] using sums (component 0 a) (sums (component 1 b) (component 2 c))

end ElevenTwenty.BinaryLabelBasis
#print axioms ElevenTwenty.BinaryLabelBasis.bijective
