import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

namespace ElevenTwenty.OrderedStock
open scoped Classical
variable {I L : Type} [LinearOrder L] (r c : I → L)

def ordered (lo hi : L) (slot : Bool) : L × L :=
  if slot then (hi,lo) else (lo,hi)

theorem type_unique {lo hi : L} (h : lo≤hi) (b : Bool) :
    let p := ordered lo hi b
    (min p.1 p.2,max p.1 p.2)=(lo,hi) := by
  cases b <;> simp [ordered,min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h]

def bit (i : I) : Bool := decide (c i<r i)
def reads (s : I → Bool) := ∀ i,
  ordered (min (r i) (c i)) (max (r i) (c i)) (s i)=(r i,c i)

theorem reads_iff (s : I → Bool) : reads r c s ↔ ∀ i,r i≠c i → s i=bit r c i := by
  have atDigit (i : I) :
      ordered (min (r i) (c i)) (max (r i) (c i)) (s i)=(r i,c i) ↔
      (r i≠c i → s i=bit r c i) := by
    rcases lt_trichotomy (r i) (c i) with lt|eq|gt
    · cases val : s i <;> simp [ordered,bit,min_eq_left lt.le,max_eq_right lt.le,
        lt.ne,Ne.symm lt.ne,not_lt_of_gt lt]
    · cases val : s i <;> simp [ordered,eq]
    · cases val : s i <;> simp [ordered,bit,min_eq_right gt.le,max_eq_left gt.le,
        gt.ne,Ne.symm gt.ne,gt]
  exact forall_congr' atDigit

/-- Copies have one spare bit per unequal coordinate. The port number is a
    full word. Restrict it to the one prescribed ordered row/column pair. -/
abbrev Unequal := {i // r i≠c i}
abbrev Copies (n : ℕ) := Fin n × (Unequal r c → Bool)
abbrev Fiber (n : ℕ) := Copies r c n × {s // reads r c s}

def uniform (n : ℕ) : Fiber r c n ≃ Fin n × (I → Bool) where
  toFun x := (x.1.1,fun i => if h : r i≠c i then x.1.2 ⟨i,h⟩ else x.2.val i)
  invFun x := ((x.1,fun i => x.2 i.val),
    ⟨fun i => if r i≠c i then bit r c i else x.2 i,
       (reads_iff r c _).mpr (fun i h => by simp [h])⟩)
  left_inv := by
    rintro ⟨⟨v,t⟩,s,hs⟩
    refine Prod.ext (Prod.ext rfl (funext (fun i => by simp [i.property]))) (Subtype.ext ?_)
    funext i
    by_cases h : r i≠c i
    · simpa [h] using ((reads_iff r c s).mp hs i h).symm
    · simp [h]
  right_inv := by
    rintro ⟨v,t⟩
    refine Prod.ext rfl (funext (fun i => ?_))
    by_cases h : r i≠c i <;> simp [h]

noncomputable instance [Fintype I] : Fintype {s // reads r c s} := Fintype.ofFinite _

theorem uniform_load [Fintype I] (n : ℕ) :
    Fintype.card (Fiber r c n)=n*2^Fintype.card I := by
  rw [Fintype.card_congr (uniform r c n)]
  simp

theorem copies [Fintype I] (n : ℕ) :
    Fintype.card (Copies r c n)=n*2^Fintype.card (Unequal r c) := by simp [Copies]

def baseCount (f d h : ℕ) := 8*280*2^h*2^f*64^d

theorem root_reserve {d f h s : ℕ} (r c : Fin (d+2) → Fin 64)
    (unequal : Fintype.card (Unequal r c)=s+2) :
    Fintype.card (Copies r c (baseCount f d h))=32*(280*2^h*2^f*64^d*2^s) := by
  simp only [Copies,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,unequal,pow_add]
  unfold baseCount
  ring

theorem total_ends (a n : ℕ) :
    (∑ r : Fin a → Fin 64, ∑ c : Fin a → Fin 64, Fintype.card (Fiber r c n))=
      n*2^a*64^(2*a) := by
  calc
    _ = ∑ _ : Fin a → Fin 64, ∑ _ : Fin a → Fin 64, n*2^a := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro c _
      rw [Fintype.card_congr (uniform r c n)]
      simp
    _ = _ := by simp [two_mul,pow_add]; ring

theorem root_mass (f k h : ℕ) :
    let d := k+h
    let a := d+2
    (∑ r : Fin a → Fin 64, ∑ c : Fin a → Fin 64, Fintype.card (Fiber r c (baseCount f d h)))=
      35*2^(f+20*a-8-k) := by
  intro d a
  rw [total_ends]
  unfold baseCount
  have expEq : 6+h+f+6*d+a+6*(2*a)=f+20*a-8-k := by dsimp [a,d]; omega
  calc
    _ = 35*(2^6*2^h*2^f*(2^6)^d*2^a*(2^6)^(2*a)) := by norm_num; ring
    _ = _ := by rw [← pow_mul,← pow_mul]; simp only [← pow_add,expEq]

end ElevenTwenty.OrderedStock
#print axioms ElevenTwenty.OrderedStock.type_unique
#print axioms ElevenTwenty.OrderedStock.uniform
#print axioms ElevenTwenty.OrderedStock.uniform_load
#print axioms ElevenTwenty.OrderedStock.copies
#print axioms ElevenTwenty.OrderedStock.root_reserve
#print axioms ElevenTwenty.OrderedStock.root_mass
