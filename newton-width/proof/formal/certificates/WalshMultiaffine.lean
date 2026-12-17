import certificates.WalshSamples
import certificates.WalshLift
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Powerset

namespace ElevenTwenty.WalshMultiaffine
open PhysicalWalsh WalshTransport WalshSamples Polynomial

abbrev Port := Fin 140
abbrev Mono := Finset Port × Polynomial ℤ

/-- The payload of a clean gate is the union of the supports of its children.
At a product the bit masks certify that the two factors use disjoint ports. -/
structure Tag where
  mask : Nat
  clean : Bool
deriving Inhabited
def constTag : Tag := ⟨0,true⟩
def portTag (p : Nat) : Tag := ⟨if p<140 then 2^p else 0,true⟩
def tagAdd (a b : Tag) : Tag := ⟨a.mask ||| b.mask, a.clean && b.clean⟩
def tagMul (a b : Tag) : Tag :=
  ⟨a.mask ||| b.mask, a.clean && b.clean && (a.mask &&& b.mask == 0)⟩
def tagOps : Arithmetic Tag := ⟨constTag,constTag,tagAdd,tagAdd,tagMul⟩
def tag := interpret tagOps constTag portTag

def expr (m : Fin 16) := walsh syntaxOps .slope Term.port m

private theorem term_transport {R} [Inhabited R] (r : Arithmetic R) (g : R) (b : Nat → R)
    (h : r.zero=default) (m : Fin 16) :
    interpret r g b (expr m) = walsh r g b m := by
  have H : Hom syntaxOps r (interpret r g b) := ⟨h,rfl,rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩
  exact (walsh_map H Term.slope Term.port m).symm

private instance : Inhabited Tag := ⟨constTag⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem tag_checks : (List.range 16).all (fun m =>
    (walsh tagOps constTag portTag m).clean) = true := by decide +kernel

theorem actual_clean (m : Fin 16) : (tag (expr m)).clean = true := by
  have e := term_transport tagOps constTag portTag rfl m
  exact (congrArg Tag.clean e).trans (List.all_eq_true.mp tag_checks m (List.mem_range.mpr m.isLt))

noncomputable def negTerm (a : Mono) : Mono := (a.1,-a.2)
noncomputable def mulTerm (a b : Mono) : Mono := (a.1 ∪ b.1,a.2*b.2)
noncomputable def expansion : Term → List Mono
  | .zero => []
  | .one => [(∅,1)]
  | .slope => [(∅,X)]
  | .port p => if h : p<140 then [(∅,2),({⟨p,h⟩},1)] else [(∅,2)]
  | .add x y => expansion x ++ expansion y
  | .sub x y => expansion x ++ (expansion y).map negTerm
  | .mul x y => (expansion x).flatMap (fun a => (expansion y).map (mulTerm a))

private theorem supports (t : Term) (a : Mono) (ha : a ∈ expansion t) (i : Port) (hi : i ∈ a.1) :
    (tag t).mask.testBit i.val = true := by
  induction t generalizing a with
  | zero => simp [expansion] at ha
  | one | slope =>
    simp [expansion] at ha
    subst a
    simp at hi
  | port p =>
    by_cases hp : p<140
    · simp only [expansion,hp,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · simp at hi
      · simp only [Finset.mem_singleton] at hi
        subst i
        simp [tag,interpret,portTag,hp]
    · simp [expansion,hp] at ha; subst a; simp at hi
  | add x y hx hy =>
    simp only [expansion,List.mem_append] at ha
    change (tagAdd (tag x) (tag y)).mask.testBit i.val=true
    simp only [tagAdd,Nat.testBit_or,Bool.or_eq_true]
    exact ha.elim (fun h => Or.inl (hx _ h hi)) (fun h => Or.inr (hy _ h hi))
  | sub x y hx hy =>
    simp only [expansion,List.mem_append,List.mem_map] at ha
    change (tagAdd (tag x) (tag y)).mask.testBit i.val=true
    simp only [tagAdd,Nat.testBit_or,Bool.or_eq_true]
    rcases ha with h | ⟨q,hq,rfl⟩
    · exact Or.inl (hx _ h hi)
    · exact Or.inr (hy _ hq hi)
  | mul x y hx hy =>
    simp only [expansion,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨u,hu,v,hv,rfl⟩ := ha
    change (tagMul (tag x) (tag y)).mask.testBit i.val=true
    simp only [tagMul,Nat.testBit_or,Bool.or_eq_true]
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl (hx _ hu h)) (fun h => Or.inr (hy _ hv h))

variable {R : Type} [CommRing R]
def bias (d : Port → R) (i : Nat) : R := if h : i<140 then 2+d ⟨i,h⟩ else 2
noncomputable def monomialValue (g : R) (d : Port → R) (a : Mono) : R :=
  a.2.eval₂ (Int.castRingHom R) g * ∏ i ∈ a.1, d i

private theorem sum_products (xs ys : List Mono) (g : R) (d : Port → R)
    (disj : ∀ a ∈ xs, ∀ b ∈ ys, Disjoint a.1 b.1) :
    ((xs.flatMap (fun a => ys.map (mulTerm a))).map (monomialValue g d)).sum =
      (xs.map (monomialValue g d)).sum * (ys.map (monomialValue g d)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_map,add_mul,ih (fun u hu => disj u (List.mem_cons_of_mem _ hu))]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simp only [Function.comp_apply,monomialValue,mulTerm,eval₂_mul,
      Finset.prod_union (disj _ List.mem_cons_self _ hb)]
    ring

theorem evaluate_clean (t : Term) (g : R) (d : Port → R) (hc : (tag t).clean=true) :
    interpret (ringOps R) g (bias d) t = ((expansion t).map (monomialValue g d)).sum := by
  induction t with
  | zero => simp [interpret,ringOps,expansion]
  | one | slope => simp [interpret,ringOps,expansion,monomialValue]
  | port p =>
    by_cases hp : p<140 <;> simp [interpret,bias,expansion,hp,monomialValue]
  | add x y hx hy =>
    have h := Bool.and_eq_true_iff.mp hc
    rw [expansion,List.map_append,List.sum_append]
    exact congrArg₂ (·+·) (hx h.1) (hy h.2)
  | sub x y hx hy =>
    have h := Bool.and_eq_true_iff.mp hc
    rw [expansion,List.map_append,List.sum_append]
    change interpret (ringOps R) g (bias d) x - interpret (ringOps R) g (bias d) y = _
    rw [hx h.1,hy h.2,sub_eq_add_neg]
    congr 1
    generalize expansion y = ys
    induction ys with
    | nil => simp
    | cons a ys ih => simp [negTerm,monomialValue] at ih ⊢; rw [ih,add_comm]
  | mul x y hx hy =>
    have h := Bool.and_eq_true_iff.mp hc
    have hxy := Bool.and_eq_true_iff.mp h.1
    have hz : (tag x).mask &&& (tag y).mask = 0 := beq_iff_eq.mp h.2
    have disj (a) (ha : a∈expansion x) (b) (hb : b∈expansion y) : Disjoint a.1 b.1 := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have bad := congrArg (fun n : Nat => n.testBit i.val) hz
      exact Bool.noConfusion (show true=false by
        simpa only [Nat.testBit_and,supports x a ha i hi,supports y b hb i hj,
          Bool.true_and,Nat.zero_testBit] using bad)
    exact (congrArg₂ (·*·) (hx hxy.1) (hy hxy.2)).trans (sum_products _ _ g d disj).symm

theorem actual_expansion [Inhabited R] (h0 : (0:R)=default) (m : Fin 16) (g : R) (d : Port → R) :
    walsh (ringOps R) g (bias d) m = ((expansion (expr m)).map (monomialValue g d)).sum :=
  (term_transport _ _ _ h0 m).symm.trans (evaluate_clean _ _ _ (actual_clean m))

end ElevenTwenty.WalshMultiaffine
#print axioms ElevenTwenty.WalshMultiaffine.actual_clean
#print axioms ElevenTwenty.WalshMultiaffine.evaluate_clean
#print axioms ElevenTwenty.WalshMultiaffine.actual_expansion
