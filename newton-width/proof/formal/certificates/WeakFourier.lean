import certificates.SignAverage
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Subring.Basic

namespace ElevenTwenty.WeakFourier
open SignWick SignAverage

variable {n : ℕ} {R : Type} [CommRing R]
abbrev Cube (n : ℕ) (R : Type) := Row n → R
def Integral (f : Cube n R) := ∃ c : Cube n R, eval c=f

theorem mass (j : Row n) (a : R) :
    Integral (fun x => a*(chi x j:R)) := by
  classical
  refine ⟨fun z => if z=j then a else 0,?_⟩
  funext x
  simp [eval,ite_mul]

theorem constant (a : R) : Integral (fun _ : Row n => a) := by
  simpa [chi,sign] using mass (0 : Row n) a

private theorem add {f g : Cube n R} (hf : Integral f) (hg : Integral g) :
    Integral (f+g) := by
  obtain ⟨c,rfl⟩ := hf
  obtain ⟨d,rfl⟩ := hg
  refine ⟨c+d,?_⟩
  funext x
  simp [eval,add_mul,Finset.sum_add_distrib]

theorem sum {ι : Type} (s : Finset ι) (f : ι → Cube n R)
    (h : ∀ i∈s, Integral (f i)) : Integral (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem character (x j k : Row n) : chi x (j+k)=chi x j*chi x k := by
  have law : ∀ a b : Bit, sign (a+b)=sign a*sign b := by decide
  simp only [chi,Pi.add_apply,mul_add,Finset.sum_add_distrib,law]

theorem mul {f g : Cube n R} (hf : Integral f) (hg : Integral g) :
    Integral (f*g) := by
  classical
  obtain ⟨c,rfl⟩ := hf
  obtain ⟨d,rfl⟩ := hg
  let term (j k : Row n) : Cube n R := fun x => (c j*d k)*(chi x (j+k):R)
  have h := sum Finset.univ (fun j => ∑ k, term j k) (fun j _ =>
    sum Finset.univ (term j) (fun k _ => mass _ _))
  convert h using 1
  funext x
  simp only [eval,term,Pi.mul_apply,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum,character,Int.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem prod {ι : Type} (s : Finset ι) (f : ι → Cube n R)
    (h : ∀ i∈s, Integral (f i)) : Integral (∏ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact constant 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def select (j : Fin n) (b : Bit) : Cube n R := fun x => if x j=b then 2 else 0

def signRing (n : ℕ) (R : Type) [CommRing R] : Subring (Cube n R) where
  carrier := {f | Integral f}
  zero_mem' := constant 0
  one_mem' := constant 1
  add_mem' := add
  mul_mem' := mul
  neg_mem' {f} hf := by
    change Integral (-f)
    convert mul (constant (n:=n) (-1:R)) hf using 1
    funext x
    simp

def constHom : R →+* signRing n R where
  toFun r := ⟨fun _ => r,constant r⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem sign_regular (reg : Function.Injective (fun t : R => 16*t)) :
    Function.Injective (fun t : signRing n R => 16*t) := by
  intro a b eq
  apply Subtype.ext
  funext x
  apply reg
  exact congrArg (fun f : signRing n R => f.val x) eq

theorem bit_integral (j : Fin n) (b : Bit) : Integral (select (R:=R) j b) := by
  have h := add (constant (n:=n) (1:R)) (mass (unitBit j) (sign b:R))
  convert h using 1
  funext x
  have casesBit : ∀ w : Bit, w=0 ∨ w=1 := by decide
  obtain h₁ | h₁ := casesBit b <;> obtain h₂ | h₂ := casesBit (x j) <;>
    simp [select,chi,unitBit,mul_ite,h₁,h₂,sign] <;> norm_num

/-- An arbitrary marked truth table. Each entry may itself depend integrally
    on background characters; repeated boundary coordinates are allowed. -/
theorem table (k : ℕ) (p : Fin k → Fin n) (F : Row k → Cube n R)
    (h : ∀ y, Integral (F y)) :
    Integral (fun x => (2:R)^k*F (fun i => x (p i)) x) := by
  classical
  let T (y : Row k) := (∏ i, select (R:=R) (p i) (y i))*F y
  have all := sum Finset.univ T (fun y _ =>
    mul (prod Finset.univ _ (fun i _ => bit_integral (p i) (y i))) (h y))
  convert all using 1
  funext x
  let a : Row k := fun i => x (p i)
  have val (y : Row k) : (T y) x = if y=a then (2:R)^k*F a x else 0 := by
    by_cases eq : y=a
    · subst y
      simp [T,select,a,Finset.prod_apply]
    · obtain ⟨i,hi⟩ : ∃ i, y i≠a i := Function.ne_iff.mp eq
      have hz : ∏ j, select (R:=R) (p j) (y j) x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [select,Ne.symm hi,a] at *)
      simp [T,Finset.prod_apply,hz,eq]
  simp [Finset.sum_apply,val,a]

/-- Each source indicator can be the same physical sign as another source
    or any of the four marked coordinates. -/
theorem weak_product (h t q : ℕ) (marks : t≤2*h) (bits : q≤h)
    (ports : Fin t → Fin 4 → Fin n) (F : Fin t → Row 4 → Cube n R)
    (tables : ∀ i y, Integral (F i y)) (src : Fin q → Fin n) (b : Fin q → Bit)
    (G : Cube n R) (hg : Integral G) :
    ∃ c : Cube n R, ∀ x,
      (1024:R)^h * (G x * (∏ i, F i (fun j => x (ports i j)) x) *
        ∏ j, (if x (src j)=b j then 1 else 0)) = (2:R)^h*eval c x := by
  classical
  let A (i : Fin t) : Cube n R := fun x => (2:R)^4*F i (fun j => x (ports i j)) x
  have ha := prod Finset.univ A (fun i _ => table 4 (ports i) (F i) (tables i))
  have hb := prod Finset.univ (fun j => select (R:=R) (src j) (b j))
    (fun j _ => bit_integral (src j) (b j))
  let r := 9*h-(4*t+q)
  have den : r+4*t+q+h = 10*h := by dsimp [r]; omega
  obtain ⟨c,hc⟩ := mul (mul (mul (constant (n:=n) ((2:R)^r)) hg) ha) hb
  refine ⟨c,fun x => ?_⟩
  have scalar : (2:R)^h * ((2:R)^r * (((2:R)^4)^t) * (2:R)^q) = (1024:R)^h := by
    rw [← pow_mul,show (1024:R)=(2:R)^10 by norm_num,← pow_mul]
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  have sel (j : Fin q) : select (R:=R) (src j) (b j) x =
      2*(if x (src j)=b j then 1 else 0) := by simp [select,mul_ite]
  rw [hc,← scalar]
  simp only [Pi.mul_apply,Finset.prod_apply,A,sel,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  ring

/-- The exact set of global coordinates queried by the marked tables and
    the inserted source indicators. -/
def support {t q : ℕ} (ports : Fin t → Fin 4 → Fin n) (src : Fin q → Fin n) :=
  (Finset.univ.biUnion (fun i => Finset.univ.image (ports i))) ∪ Finset.univ.image src

theorem shared_cost {t q : ℕ} (ports : Fin t → Fin 4 → Fin n)
    (F : Fin t → Row 4 → Cube n R) (tables : ∀ i y, Integral (F i y))
    (src : Fin q → Fin n) (b : Fin q → Bit) (G : Cube n R) (hg : Integral G) :
    let S := support ports src
    Integral (fun x => (2:R)^S.card * (G x * (∏ i, F i (fun j => x (ports i j)) x) *
      ∏ j, (if x (src j)=b j then 1 else 0))) := by
  classical
  let S := support ports src
  let E := Fintype.equivFin S
  let p (j : Fin (Fintype.card S)) : Fin n := E.symm j
  have pm (i j) : ports i j ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have sm (j) : src j ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let u (i j) := E ⟨ports i j,pm i j⟩
  let v (j) := E ⟨src j,sm j⟩
  let val (a : Row (Fintype.card S)) : R := ∏ j, (if a (v j)=b j then 1 else 0)
  let body (a : Row (Fintype.card S)) : Cube n R :=
    (G*(∏ i, F i (fun j => a (u i j))))*(fun _ => val a)
  have all (a) : Integral (body a) :=
    mul (mul hg (prod Finset.univ _ (fun i _ => tables i _))) (constant _)
  have H := table (Fintype.card S) p body all
  simpa [body,val,u,v,p,E,S,Finset.prod_apply] using H

/-- For the abstract marked-table interface the nine bits lost by a single
    choice are attained by two disjoint four-input delta tables and one new
    source indicator. The exact zero-mask numerator equals 1024 on 512 rows. -/
theorem nine_bits_sharp :
    (∑ x : Row 9, (1024:ℤ) *
      (if ∀ i : Fin 4, x ⟨i.val,by omega⟩=0 then 1 else 0) *
      (if ∀ i : Fin 4, x ⟨4+i.val,by omega⟩=0 then 1 else 0) *
      (if x 8=0 then 1 else 0)) = 512*2 := by
  have split (x : Row 9) (ne : x≠0) :
      ¬((∀ i : Fin 4, x ⟨i.val,by omega⟩=0) ∧
        (∀ i : Fin 4, x ⟨4+i.val,by omega⟩=0) ∧ x 8=0) := by
    rintro ⟨a,b,c⟩
    apply ne
    funext j
    by_cases h : j.val<4
    · exact a ⟨j.val,h⟩
    · by_cases h' : j.val<8
      · specialize b ⟨j.val-4,by omega⟩
        convert b using 2
        apply Fin.ext; dsimp; omega
      · have eq : j=8 := Fin.ext (by change j.val=8; omega)
        exact eq ▸ c
  trans ∑ x : Row 9, if x=0 then (1024:ℤ) else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases eq : x=0
    · subst x; simp
    · have H := split x eq
      split_ifs <;> simp_all
  · norm_num

end ElevenTwenty.WeakFourier
#print axioms ElevenTwenty.WeakFourier.bit_integral
#print axioms ElevenTwenty.WeakFourier.table
#print axioms ElevenTwenty.WeakFourier.weak_product
#print axioms ElevenTwenty.WeakFourier.shared_cost
#print axioms ElevenTwenty.WeakFourier.nine_bits_sharp
