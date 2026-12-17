import certificates.PoolVariance
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

namespace ElevenTwenty.PoolVariance
open Finset
variable {Q K : Type} [Fintype Q] [Nonempty Q]

theorem add_const (f : Q → ℝ) (c : ℝ) : var (fun x => f x+c)=var f := by
  simp only [centered,mean_add,mean_const,add_sub_add_right_eq_sub]

def hidden [Zero Q] (r i : Fin 3) (x : Q) := if i=r then 0 else x

theorem axis [Zero Q] (r : Fin 3) : Gap (hidden (Q:=Q) r) := by
  intro F
  fin_cases r
  · simp [Fin.sum_univ_three,hidden,var_const]
    have e (x : Q) : F 0 0+F 1 x+F 2 x=(F 1 x+F 2 x)+F 0 0 := by ring
    simp only [e,add_const]; exact var_two _ _
  · simp [Fin.sum_univ_three,hidden,var_const]
    have e (x : Q) : F 0 x+F 1 0+F 2 x=(F 0 x+F 2 x)+F 1 0 := by ring
    simp only [e,add_const]; exact var_two _ _
  · simp [Fin.sum_univ_three,hidden,var_const,add_const]
    exact var_two _ _

def views (r : Fin 3) (s : Q × Q × Q) : Q × Q := ![(s.2.1,s.2.2),(s.2.2,s.1),(s.1,s.2.1)] r

attribute [local irreducible] Gap

theorem even [Zero Q] : Gap (views (Q:=Q)) := by
  let obs := fun (i : Fin 3) (s : Q × Q × Q) =>
    (hidden 0 i s.1,hidden 1 i s.2.1,hidden 2 i s.2.2)
  have h := product (u:=hidden (Q:=Q) 0)
    (v:=fun i (s : Q × Q) => (hidden 1 i s.1,hidden 2 i s.2))
    (axis (Q:=Q) 0) (product (u:=hidden (Q:=Q) 1) (v:=hidden (Q:=Q) 2) (axis 1) (axis 2))
  have eq : views (Q:=Q) = fun i s => views i (obs i s) := by
    funext i s; fin_cases i <;> rfl
  rw [eq]; exact post h views

theorem power (obs : Fin 3 → Q → K) (h : Gap obs) (d : ℕ) :
    Gap (fun i (s : Fin d → Q) j => obs i (s j)) := by
  induction d with
  | zero =>
    unfold Gap
    intro F
    have term (i : Fin 3) (s : Fin 0 → Q) : F i (fun j => obs i (s j))=F i (fun j => j.elim0) := by
      congr 1; funext j; exact j.elim0
    simp only [term,var_const,sum_const_zero,mul_zero,le_refl]
  | succ n ih =>
    let p := product (u:=obs) (v:=fun i (s : Fin n → Q) j => obs i (s j)) h ih
    let enlarge := post p (fun _ (a : K × (Fin n → K)) => Fin.cons (α:=fun _ : Fin (n+1) => K) a.1 a.2)
    have eq : (fun i (s : Fin (n+1) → Q) j => obs i (s j)) =
        fun i (s : Fin (n+1) → Q) => Fin.cons (α:=fun _ : Fin (n+1) => K) (obs i (s 0)) (fun j => obs i (s j.succ)) := by
      funext i s j; refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    rw [eq]
    exact pre (obs:=fun i (s : Q × (Fin n → Q)) =>
      Fin.cons (α:=fun _ : Fin (n+1) => K) (obs i s.1) (fun j => obs i (s.2 j)))
      (Fin.consEquiv (fun _ : Fin (n+1) => Q)).symm enlarge

end ElevenTwenty.PoolVariance
#print axioms ElevenTwenty.PoolVariance.even
#print axioms ElevenTwenty.PoolVariance.power
