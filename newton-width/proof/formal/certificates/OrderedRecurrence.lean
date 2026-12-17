import certificates.MinimumWidth
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort

namespace ElevenTwenty.OrderedRecurrence
open MinimumWidth

/-- A common state space realizes one specified reading order. -/
structure Machine (R : Type*) [Semiring R] (n d : ℕ) where
  start : Matrix (Fin 1) (Fin d) R
  step : Fin n → ℕ → Matrix (Fin d) (Fin d) R
  finish : Matrix (Fin d) (Fin 1) R

def evaluate {R : Type*} [Semiring R] {n d : ℕ} (A : Machine R n d) (x : Fin n → ℕ) : R :=
  (A.start*(List.ofFn (fun i => A.step i (x i))).prod*A.finish) 0 0

/-- Each side may choose a whole prefix or suffix word, including fixed
    zero entries at extra modes. Restriction preserves the state dimension. -/
theorem prefix_factor {R : Type*} [Semiring R] {n m s t d : ℕ} (A : Machine R (n+m) d)
    (left : Fin s → Fin n → ℕ) (right : Fin t → Fin m → ℕ) :
    HasWidth (Matrix.of (fun i j => evaluate A (Fin.append (left i) (right j)))) d := by
  let L (i : Fin s) := A.start*(List.ofFn (fun z => A.step (Fin.castAdd m z) (left i z))).prod
  let H (j : Fin t) := (List.ofFn (fun z => A.step (Fin.natAdd n z) (right j z))).prod*A.finish
  refine ⟨(fun i z => L i 0 z),(fun z j => H j z 0),?_⟩
  ext i j
  change (L i*H j) 0 0=_
  have atLeft (z : Fin n) (p : n≤n+m) : Fin.castLE p z=Fin.castAdd m z := rfl
  simp only [Matrix.of_apply,evaluate,List.ofFn_add,List.prod_append,atLeft,Fin.append_left,Fin.append_right]
  simp only [L,H,Matrix.mul_assoc]

/-- An arbitrary ordering of the whole ambient set induces the balanced
    separation of the retained positions, even with extra modes interleaved. -/
theorem balanced {n b : ℕ} (s : Finset (Fin n)) (card : s.card=b+b) :
    ∃ c : ℕ,c≤n ∧ (∀ i : Fin b, (s.orderEmbOfFin card (Fin.castAdd b i)).val<c) ∧
      (∀ i : Fin b,c≤(s.orderEmbOfFin card (Fin.natAdd b i)).val) := by
  by_cases pos : 0<b
  · let z : Fin b := ⟨0,pos⟩
    let c := (s.orderEmbOfFin card (Fin.natAdd b z)).val
    refine ⟨c,(s.orderEmbOfFin card (Fin.natAdd b z)).isLt.le,?_,?_⟩
    · intro i
      apply (s.orderEmbOfFin card).strictMono
      change i.val<b+0
      simp
    · intro i
      apply (s.orderEmbOfFin card).monotone
      change b+0≤b+i.val
      omega
  · have h : b=0 := by omega
    subst b
    exact ⟨0,Nat.zero_le _,fun i => i.elim0,fun i => i.elim0⟩

end ElevenTwenty.OrderedRecurrence
#print axioms ElevenTwenty.OrderedRecurrence.prefix_factor
#print axioms ElevenTwenty.OrderedRecurrence.balanced
