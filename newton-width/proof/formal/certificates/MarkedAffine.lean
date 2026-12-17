import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.MarkedAffine
open scoped Classical

def score {Q : Type} [Zero Q] [DecidableEq Q] (q y : Q) : ℕ :=
  if y=0 then 1 else if y=q then 4 else 0

/-- A single prefix. On the good fresh inputs the marked output is predictable. -/
theorem slot {Q : Type} [Fintype Q] [Zero Q] [DecidableEq Q] (size : Fintype.card Q=16)
    (B : Finset Q) (b : Q) (v : Q → Q) (good : ∀ q,q∉B → v q=b) :
    7*(∑ q,score q (v q))≤112+22*B.card := by
  classical
  let F (q : Q) := score q (v q)
  have cap (q : Q) : F q≤4 := by unfold F score; split_ifs <;> decide
  have base : F 0≤1 := by
    unfold F score
    by_cases eq : v 0=0 <;> simp [eq]
  have sum_mark (k : ℕ) : (∑ q : Q,if q∈B then k else 0)=B.card*k := by
    simp
  have whole : (∑ q,F q) ≤61 := by
    have e := Finset.sum_erase_add Finset.univ F (Finset.mem_univ (0:Q))
    have le := Finset.sum_le_sum (s:=Finset.univ.erase 0) (fun q _ => cap q)
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ (0:Q)),Finset.card_univ,
      size,nsmul_eq_mul] at le
    omega
  change 7*(∑ q,F q)≤_
  by_cases zero : b=0
  · have row (q : Q) : F q≤1+(if q∈B then 3 else 0) := by
      by_cases inB : q∈B
      · simpa only [ite_eq_left inB] using cap q
      · simp [F,good q inB,zero,score,inB]
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => row q)
    simp only [Finset.sum_add_distrib,sum_mark,Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul] at le
    omega
  · have row (q : Q) : F q≤(if q∈B then 4 else 0)+(if q=b then 4 else 0) := by
      by_cases inB : q∈B
      · exact (cap q).trans (by simp [inB])
      · unfold F
        rw [good q inB,ite_eq_right inB,zero_add,score,ite_eq_right zero]
        by_cases h : q=b
        · simp [h]
        · simp [h,Ne.symm h]
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => row q)
    simp only [Finset.sum_add_distrib,sum_mark,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at le
    omega

theorem four_bits (B : Finset (Fin 4 → ZMod 2)) (b : Fin 4 → ZMod 2)
    (v : (Fin 4 → ZMod 2) → Fin 4 → ZMod 2) (good : ∀ q,q∉B → v q=b) :
    7*(∑ q,score q (v q))≤112+22*B.card :=
  slot (by simp) B b v good

abbrev Prefix (Q : Type) (n : ℕ) := ∀ i : Fin n,(Fin i.val → Q) → Q → ℕ

def history {Q : Type} {n : ℕ} (x : Fin n → Q) (i : Fin n) (j : Fin i.val) : Q :=
  x ⟨j.val,lt_trans j.isLt i.isLt⟩

def path {Q : Type} {n : ℕ} (f : Prefix Q n) (x : Fin n → Q) :=
  ∏ i,f i (history x i) (x i)

private theorem snoc {Q : Type} {n : ℕ} (f : Prefix Q (n+1)) (x : Fin n → Q) (q : Q) :
    path f (Fin.snoc x q)=path (fun i => f i.castSucc) x * f (Fin.last n) x q := by
  unfold path
  rw [Fin.prod_univ_castSucc]
  have early (i : Fin n) : history (Fin.snoc x q) i.castSucc=history x i := by
    funext j
    change Fin.snoc (α:=fun _ => Q) x q (Fin.castSucc ⟨j.val,lt_trans j.isLt i.isLt⟩)=_
    exact Fin.snoc_castSucc (α:=fun _ => Q) q x _
  have tail : history (Fin.snoc x q) (Fin.last n)=x := by
    funext j
    change Fin.snoc (α:=fun _ => Q) x q j.castSucc=x j
    rw [Fin.snoc_castSucc]
  simp_rw [early,tail,Fin.snoc_castSucc,Fin.snoc_last]

theorem paths {Q : Type} [Fintype Q] (n : ℕ) (f : Prefix Q n) (c : Fin n → ℕ)
    (step : ∀ i h,(∑ q,f i h q)≤c i) : (∑ x,path f x)≤∏ i,c i := by
  classical
  induction n with
  | zero => simp [path]
  | succ n ih =>
    let prev : Prefix Q n := fun i => f i.castSucc
    let e := Fin.snocEquiv (n:=n) (fun _ => Q)
    rw [← Equiv.sum_comp e (path f),Fintype.sum_prod_type,Finset.sum_comm,Fin.prod_univ_castSucc]
    change (∑ x : Fin n → Q,∑ q,path f (Fin.snoc x q))≤_
    simp_rw [snoc,← Finset.mul_sum]
    calc
      _ ≤ ∑ x,path prev x*c (Fin.last n) := Finset.sum_le_sum
        (fun x _ => Nat.mul_le_mul_left _ (step (Fin.last n) x))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (ih prev (fun i => c i.castSucc) (fun i => step i.castSucc))

/-- An ordered role may have a different prediction and bad-symbol set after every prefix. -/
theorem marked_paths {Q : Type} [Fintype Q] [Zero Q] [DecidableEq Q] (size : Fintype.card Q=16)
    (n : ℕ) (v : ∀ i : Fin n,(Fin i.val → Q) → Q → Q) (e : Fin n → ℕ)
    (localBound : ∀ i h,∃ B : Finset Q,∃ b,B.card≤e i ∧ ∀ q,q∉B → v i h q=b) :
    7^n*(∑ x : Fin n → Q,∏ i,score (x i) (v i (history x i) (x i)))≤∏ i,(112+22*e i) := by
  classical
  let F : Prefix Q n := fun i h q => 7*score q (v i h q)
  have bound (i : Fin n) (h : Fin i.val → Q) : (∑ q,F i h q)≤112+22*e i := by
    obtain ⟨B,b,he,good⟩ := localBound i h
    have s := slot size B b (v i h) good
    simp only [F,← Finset.mul_sum]
    omega
  have res := paths n F (fun i => 112+22*e i) bound
  simpa only [F,path,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.mul_sum] using res

/-- Count compatible paths on which the marked side has at least j nonzero modes. -/
theorem quota {Q : Type} [Fintype Q] [Zero Q] [DecidableEq Q] (size : Fintype.card Q=16)
    (n j : ℕ) (v : ∀ i : Fin n,(Fin i.val → Q) → Q → Q) (e : Fin n → ℕ)
    (localBound : ∀ i h,∃ B : Finset Q,∃ b,B.card≤e i ∧ ∀ q,q∉B → v i h q=b)
    (A : Finset (Fin n → Q))
    (ok : ∀ x∈A,∀ i,v i (history x i) (x i)=0 ∨ v i (history x i) (x i)=x i)
    (marked : ∀ x∈A,j≤(Finset.univ.filter (fun i => v i (history x i) (x i)≠0)).card) :
    7^n*(A.card*4^j)≤∏ i,(112+22*e i) := by
  classical
  let w (x : Fin n → Q) := ∏ i,score (x i) (v i (history x i) (x i))
  have low (x : Fin n → Q) (hx : x∈A) : 4^j≤w x := by
    let y (i : Fin n) := v i (history x i) (x i)
    have s (i : Fin n) : score (x i) (y i)=(if y i≠0 then 4 else 1) := by
      rcases ok x hx i with zero|eq
      · change y i=0 at zero; simp [score,zero]
      · change y i=x i at eq
        by_cases z : y i=0
        · simp [score,z]
        · simp only [score,ite_eq_right z,ite_eq_left eq,ite_eq_left z]
    change 4^j≤∏ i,score (x i) (y i)
    simp_rw [s]
    rw [← Finset.prod_filter,Finset.prod_const]
    exact Nat.pow_le_pow_right (by decide) (marked x hx)
  have subsetBound := Finset.sum_le_sum low
  simp only [Finset.sum_const,nsmul_eq_mul] at subsetBound
  have comp := Finset.sum_le_univ_sum_of_nonneg (s:=A) (fun x => Nat.zero_le (w x))
  exact (Nat.mul_le_mul_left _ (subsetBound.trans comp)).trans (marked_paths size n v e localBound)

end ElevenTwenty.MarkedAffine
#print axioms ElevenTwenty.MarkedAffine.slot
#print axioms ElevenTwenty.MarkedAffine.four_bits
#print axioms ElevenTwenty.MarkedAffine.paths
#print axioms ElevenTwenty.MarkedAffine.marked_paths
#print axioms ElevenTwenty.MarkedAffine.quota
