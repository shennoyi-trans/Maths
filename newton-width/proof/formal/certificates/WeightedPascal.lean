import certificates.PacketSliceWords
import ElevenTwenty.MatchingBudget

namespace ElevenTwenty.WeightedPascal
open PacketSliceWords NewtonIncidenceRank
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Symbol

def mode {n : ℕ} (x : Word n) (i : Fin n) : Symbol :=
  fun j => (pascal n).mulVec (fun s => x s j) i

def allowed (q y : Symbol) : Prop := y=0 ∨ y=q

noncomputable def step (q y : Symbol) (v : ℝ) := if allowed q y then v else 0

noncomputable def weight {n : ℕ} (q : Word n) (w : Fin n → Symbol → ℝ) (x : Word n) :=
  ∏ i, step (q i) (mode x i) (w i (x i))

noncomputable def cap (q o : Symbol) (w : Symbol → ℝ) := if q=0 then 1 else 1+w (o+q)

private theorem twice (x : Symbol) : x+x=0 := by ext j; exact ZModModule.add_self _

private theorem recover (x y : Symbol) : x+(x+y)=y := by rw [← add_assoc,twice,zero_add]

theorem one (q base o : Symbol) (w : Symbol → ℝ) (modal : w o=1)
    (pos : ∀ y,0≤w y) (rest : ∀ y,y≠o → w y≤1/2) :
    (∑ y,step q (base+y) (w y))≤cap q o w := by
  have iff (y t : Symbol) : base+y=t ↔ y=base+t := by
    constructor
    · intro h; rw [← h,recover]
    · intro h; rw [h,recover]
  by_cases zero : q=0
  · subst q
    simp [step,allowed,iff,cap]
    by_cases h : base=o
    · simp [h,modal]
    · linarith [rest base h]
  · have ne : base≠base+q := by simpa using zero
    have split (y : Symbol) : step q (base+y) (w y) =
        (if y=base then w y else 0)+(if y=base+q then w y else 0) := by
      simp only [step,allowed,iff,add_zero]
      by_cases a : y=base <;> by_cases b : y=base+q <;> simp_all
    simp only [split,Finset.sum_add_distrib]
    simpa [cap,zero] using two_allowed_weights w o base q twice modal pos rest

private def append {n : ℕ} (x : Word n) (y : Symbol) : Word (n+1) := Fin.snoc x y

private theorem earlier {n : ℕ} (x : Word n) (y : Symbol) (i : Fin n) :
    mode (append x y) i.castSucc=mode x i := by
  ext j
  unfold mode Matrix.mulVec dotProduct pascal
  rw [Fin.sum_univ_castSucc]
  simp [append,Nat.choose_eq_zero_of_lt i.isLt]

private theorem last {n : ℕ} (x : Word n) (y : Symbol) :
    mode (append x y) (Fin.last n)=mode (append x 0) (Fin.last n)+y := by
  ext j
  unfold mode Matrix.mulVec dotProduct pascal
  simp [Fin.sum_univ_castSucc,append]

theorem packet (n : ℕ) (q o : Word n) (w : Fin n → Symbol → ℝ)
    (modal : ∀ i,w i (o i)=1) (pos : ∀ i y,0≤w i y)
    (rest : ∀ i y,y≠o i → w i y≤1/2) :
    (∑ x,weight q w x)≤∏ i,cap (q i) (o i) (w i) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    let Q : Word n := fun i => q i.castSucc
    let O : Word n := fun i => o i.castSucc
    let W : Fin n → Symbol → ℝ := fun i => w i.castSucc
    let t := Fin.last n
    have split (x : Word n) (y : Symbol) : weight q w (append x y) =
      weight Q W x * step (q t) (mode (append x 0) t+y) (w t y) := by
      rw [weight,Fin.prod_univ_castSucc]
      simp only [earlier,last x y]
      simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
      rfl
    let e := Fin.snocEquiv (n:=n) (fun _ => Symbol)
    rw [← Equiv.sum_comp e (weight q w),Fintype.sum_prod_type,Finset.sum_comm,Fin.prod_univ_castSucc]
    change (∑ x : Word n, ∑ y : Symbol, weight q w (append x y))≤_
    simp_rw [split,← Finset.mul_sum]
    have nonneg (x : Word n) : 0≤weight Q W x := by
      apply Finset.prod_nonneg
      intro i _
      unfold step
      split <;> first | apply pos | rfl
    have cp : 0≤cap (q t) (o t) (w t) := by
      unfold cap
      split <;> linarith [pos t (o t+q t)]
    calc
      _ ≤ ∑ x : Word n,weight Q W x * cap (q t) (o t) (w t) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (one _ _ _ _ (modal t) (pos t) (rest t)) (nonneg x))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (ih Q O W (fun i => modal _) (fun i => pos _) (fun i => rest _)) cp

end ElevenTwenty.WeightedPascal
#print axioms ElevenTwenty.WeightedPascal.one
#print axioms ElevenTwenty.WeightedPascal.packet
