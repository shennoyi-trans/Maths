import certificates.OrderedStock
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic

namespace ElevenTwenty.ResidualPairs
open scoped Classical

abbrev Label := Fin 64
abbrev Word (a : ℕ) := Fin a → Label
abbrev Bits (a : ℕ) := Fin a → Bool
abbrev Pool {a : ℕ} (n : ℕ) (c : Word a) := Σ r : Word a, OrderedStock.Fiber r c n
abbrev Tail (a b : ℕ) := Word a × Fin b × Bits (a+1)
abbrev Group (T : Type) := Fin 32 × T
abbrev Address (T : Type) := Label × Group T

def code {a b : ℕ} (c : Word (a+1)) : Pool (32*b) c ≃ Address (Tail a b) :=
  (Equiv.sigmaEquivProdOfEquiv (fun r => OrderedStock.uniform r c (32*b))).trans
    { toFun := fun (r,n,bits) =>
        let t := (finProdFinEquiv (m:=32) (n:=b)).symm n
        (r 0,t.1,Fin.tail r,t.2,bits)
      invFun := fun (g,l,tail,v,bits) => (Fin.cons g tail,finProdFinEquiv (l,v),bits)
      left_inv := by
        rintro ⟨r,n,bits⟩
        simp
        exact (finProdFinEquiv (m:=32) (n:=b)).apply_symm_apply n
      right_inv := by rintro ⟨g,l,tail,v,bits⟩; simp }

theorem group_field {a b : ℕ} (c : Word (a+1)) (p : Pool (32*b) c) :
    (code c p).1=p.1 0 := rfl

variable {T A : Type}
/-- The opposite endpoint for a distinguished-group port is in lane 2.
    Its row group records the original lane, allowing all 32 lanes to use it. -/
def designated : Group T × Bool → Address T
  | (g,false) => (63,g)
  | ((l,t),true) => (⟨l.val,by have := l.isLt; omega⟩,2,t)

theorem designated_inj : Function.Injective (designated (T:=T)) := by
  rintro ⟨⟨l,t⟩,x⟩ ⟨⟨l',t'⟩,y⟩ e
  have hs := congrArg (fun p : Address T => p.1.val) e
  have ht := congrArg (fun p : Address T => p.2.2) e
  cases x <;> cases y
  · simpa [designated] using e
  · change 63=l'.val at hs; have := l'.isLt; omega
  · change l.val=63 at hs; have := l.isLt; omega
  · have hl : l=l' := Fin.ext hs
    cases hl; cases ht; rfl

variable (pre : A × Bool ↪ Address T)
  (outside : ∀ x,(pre x).1≠63) (occupied : ∀ x,(pre x).2.1.val<2)

def reserved : ((A ⊕ Group T) × Bool) ↪ Address T where
  toFun := fun x => x.1.elim (fun a => pre (a,x.2)) (fun g => designated (g,x.2))
  inj' := by
    have disj (a : A) (g : Group T) (i j : Bool) : pre (a,i)≠designated (g,j) := by
      intro eq
      cases j
      · exact outside _ (congrArg Prod.fst eq)
      · have h := congrArg (fun p : Address T => p.2.1.val) eq
        change (pre (a,i)).2.1.val=2 at h
        have := occupied (a,i); omega
    rintro ⟨a|g,i⟩ ⟨a'|g',j⟩ eq
    · exact congrArg (fun z : A × Bool => (Sum.inl z.1,z.2)) (pre.injective eq)
    · exact (disj a g' i j eq).elim
    · exact (disj a' g j i eq.symm).elim
    · exact congrArg (fun z : Group T × Bool => (Sum.inr z.1,z.2)) (designated_inj eq)

abbrev Free := {x : Address T // x ∉ Set.range (reserved pre outside occupied)}
variable [Fintype T] [Fintype A]
noncomputable instance : Fintype (Free pre outside occupied) := Fintype.ofFinite _

private noncomputable def partition : ((A ⊕ Group T) × Bool) ⊕ Free pre outside occupied ≃ Address T :=
  ((Equiv.ofInjective _ (reserved pre outside occupied).injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

noncomputable def spare : Fin (Fintype.card (Free pre outside occupied)/2) × Bool ≃
    Free pre outside occupied := by
  apply Fintype.equivOfCardEq
  have eq := Fintype.card_congr (partition pre outside occupied)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Address,Group,Fintype.card_fin] at eq ⊢
  omega

/-- The unassigned columns comprise the fixed-group pairs and arbitrary
    opposite-kind pairs on the remaining even set, all in this column label. -/
abbrev Extra := Group T ⊕ Fin (Fintype.card (Free pre outside occupied)/2)

noncomputable def allPairs : (A ⊕ Extra pre outside occupied) × Bool ≃ Address T :=
  (((Equiv.sumAssoc _ _ _).symm.prodCongr (Equiv.refl Bool)).trans (Equiv.sumProdDistrib ..)).trans
    (((Equiv.refl _).sumCongr (spare pre outside occupied)).trans (partition pre outside occupied))

theorem keeps (a : A) (i : Bool) : allPairs pre outside occupied (.inl a,i)=pre (a,i) := rfl
theorem fixed (g : Group T) (i : Bool) :
    allPairs pre outside occupied (.inr (.inl g),i)=designated (g,i) := rfl

omit [Fintype T] [Fintype A] in
theorem free_outside (x : Free pre outside occupied) : x.val.1≠63 := by
  intro h
  apply x.property
  exact ⟨(.inr x.val.2,false),Prod.ext h.symm rfl⟩

noncomputable def extraPairs : Extra pre outside occupied × Bool ≃
    {x : Address T // x ∉ Set.range pre} := by
  let e := allPairs pre outside occupied
  let f (q : Extra pre outside occupied × Bool) : {x : Address T // x ∉ Set.range pre} :=
    ⟨e (.inr q.1,q.2),by
      rintro ⟨⟨a,i⟩,h⟩
      have bad : (Sum.inl a,i)=(Sum.inr q.1,q.2) := e.injective h
      cases bad⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have eq := e.injective (congrArg Subtype.val h)
    exact Prod.ext (Sum.inr.inj (congrArg Prod.fst eq))
      (congrArg (fun z : (A ⊕ Extra pre outside occupied) × Bool => z.2) eq)
  · rintro ⟨p,hp⟩
    obtain ⟨⟨a|x,i⟩,eq⟩ := e.surjective p
    · exact (hp ⟨(a,i),eq⟩).elim
    · exact ⟨(x,i),Subtype.ext eq⟩

noncomputable def rowKind (activeKind : A → Bool) (fixedKind : Group T → Bool)
    (p : Address T) : Bool :=
  let q := (allPairs pre outside occupied).symm p
  (q.1.elim activeKind (Sum.elim fixedKind (fun _ => false))) ^^ q.2

theorem opposite (aKind : A → Bool) (gKind : Group T → Bool) (z : A ⊕ Extra pre outside occupied) :
    rowKind pre outside occupied aKind gKind (allPairs pre outside occupied (z,true))=
    !(rowKind pre outside occupied aKind gKind (allPairs pre outside occupied (z,false))) := by
  simp [rowKind]

theorem keeps_kind (aKind : A → Bool) (gKind : Group T → Bool) (g : Group T) :
    rowKind pre outside occupied aKind gKind (63,g)=gKind g := by
  rw [show (63,g)=allPairs pre outside occupied (.inr (.inl g),false) from rfl]
  simp [rowKind]

end ElevenTwenty.ResidualPairs
#print axioms ElevenTwenty.ResidualPairs.group_field
#print axioms ElevenTwenty.ResidualPairs.allPairs
#print axioms ElevenTwenty.ResidualPairs.keeps
#print axioms ElevenTwenty.ResidualPairs.fixed
#print axioms ElevenTwenty.ResidualPairs.free_outside
#print axioms ElevenTwenty.ResidualPairs.extraPairs
#print axioms ElevenTwenty.ResidualPairs.opposite
#print axioms ElevenTwenty.ResidualPairs.keeps_kind
