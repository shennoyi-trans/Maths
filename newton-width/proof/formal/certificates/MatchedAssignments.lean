import certificates.PacketColumns
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace ElevenTwenty.MatchedAssignments
open PacketColumns

abbrev Gadget (V : Type) := Bool × V
abbrev Internal (V : Type) := Gadget V × Fin 68
abbrev Edge (V : Type) := V × Fin 3
abbrev Role := (Fin 68 × Bool) ⊕ Option (Fin 3)

def roles : Role ≃ Fin 140 :=
  (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv |>.sumCongr
    (finSuccEquiv' (3 : Fin 4)).symm).trans finSumFinEquiv

theorem role_internal (i : Fin 68) (b : Bool) :
    (roles (.inl (i,b))).val = (if b then 1 else 0)+2*i.val := by cases b <;> rfl
theorem role_graph (i : Fin 3) : (roles (.inr (some i))).val = 136+i.val := by
  fin_cases i <;> rfl
theorem role_private : (roles (.inr none)).val=139 := rfl

abbrev Core (V : Type) := (Internal V × Bool) ⊕ ((Edge V × Bool) ⊕ Gadget V)

/-- Edge names are fixed at the left. Read the inverse permutation when
    locating the column from a right endpoint. -/
def corePorts {V : Type} (matchEdge : Fin 3 → Equiv.Perm V) : Core V ≃ Gadget V × Fin 140 :=
  let E : Core V ≃ Gadget V × Role :=
    { toFun := fun
        | .inl ((g,i),b) => (g,.inl (i,b))
        | .inr (.inl ((v,i),false)) => ((false,v),.inr (some i))
        | .inr (.inl ((v,i),true)) => ((true,matchEdge i v),.inr (some i))
        | .inr (.inr g) => (g,.inr none)
      invFun := fun
        | (g,.inl (i,b)) => .inl ((g,i),b)
        | ((false,v),.inr (some i)) => .inr (.inl ((v,i),false))
        | ((true,v),.inr (some i)) => .inr (.inl (((matchEdge i).symm v,i),true))
        | (g,.inr none) => .inr (.inr g)
      left_inv := by
        rintro (⟨⟨g,i⟩,b⟩|⟨⟨v,i⟩,(_|_)⟩|g) <;> simp
      right_inv := by
        rintro ⟨⟨(_|_),v⟩,(⟨i,b⟩|(_|i))⟩ <;> simp }
  E.trans ((Equiv.refl _).prodCongr roles)

abbrev Idle (V B : Type) := Gadget V ⊕ B
abbrev Column (V B : Type) := Internal V ⊕ (Edge V ⊕ Idle V B)

/-- Active mates of internal and graph columns stay in active packets.
    Only background and fourth-boundary columns have a reserved idle mate. -/
def endpoints (V B : Type) : Column V B × Bool ≃ (Core V ⊕ B) ⊕ Idle V B where
  toFun
    | (.inl e,b) => .inl (.inl (.inl (e,b)))
    | (.inr (.inl e),b) => .inl (.inl (.inr (.inl (e,b))))
    | (.inr (.inr (.inl g)),false) => .inl (.inl (.inr (.inr g)))
    | (.inr (.inr (.inr j)),false) => .inl (.inr j)
    | (.inr (.inr j),true) => .inr j
  invFun
    | .inl (.inl (.inl (e,b))) => (.inl e,b)
    | .inl (.inl (.inr (.inl (e,b)))) => (.inr (.inl e),b)
    | .inl (.inl (.inr (.inr g))) => (.inr (.inr (.inl g)),false)
    | .inl (.inr j) => (.inr (.inr (.inr j)),false)
    | .inr j => (.inr (.inr j),true)
  left_inv := by rintro ⟨(e|e|(g|j)),(_|_)⟩ <;> rfl
  right_inv := by rintro (((⟨e,b⟩|⟨e,b⟩|g)|j)|(g|j)) <;> rfl

variable {V Q : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (matchEdge : Fin 3 → Equiv.Perm V)

def seatOfPools {Key : Type} (src : Gadget V × Fin 140 → Key)
    (dst : Q × Fin (K k) → Key) (bijection : ∀ key, {p // src p=key} ≃ {a // dst a=key}) :
    Seats (Gadget V) Q k := Equiv.ofFiberEquiv bijection

theorem seat_in_pool {Key : Type} (src : Gadget V × Fin 140 → Key)
    (dst : Q × Fin (K k) → Key) (bijection : ∀ key, {p // src p=key} ≃ {a // dst a=key})
    (p : Gadget V × Fin 140) : dst (seatOfPools src dst bijection p)=src p :=
  (bijection (src p) ⟨p,rfl⟩).property

noncomputable def wiring :
    Column V (Background (t:=t) seat w) × Bool ≃
      Address Q k t ⊕ Idle V (Background (t:=t) seat w) :=
  (endpoints ..).trans (((((corePorts matchEdge).sumCongr (Equiv.refl _)).trans
    (inventory seat w fits)).sumCongr (Equiv.refl _)))

noncomputable def idleAddress : Idle V (Background (t:=t) seat w) → Address Q k t :=
  Sum.elim (fun g => inventory seat w fits (.inl (g,roles (.inr none))))
    (fun j => inventory seat w fits (.inr j))

theorem idle_injective : Function.Injective (idleAddress seat w fits) := by
  rintro (g|j) (g'|j') h <;> apply (inventory seat w fits).injective at h <;> simp_all

theorem same_slot (j : Idle V (Background (t:=t) seat w)) :
    wiring seat w fits matchEdge (.inr (.inr j),false) = .inl (idleAddress seat w fits j) ∧
    wiring seat w fits matchEdge (.inr (.inr j),true) = .inr j := by
  cases j <;> exact ⟨rfl,rfl⟩

abbrev Consistent {C P : Type} (endAt : C × Bool ≃ P) (X : Type) :=
  {a : P → X // ∀ c, a (endAt (c,false))=a (endAt (c,true))}

/-- Counts an Eq2 orbit exactly once, also for repeated observations of
    either endpoint. Applies to active wiring and to any disjoint completion. -/
def assignment {C P X : Type} (endAt : C × Bool ≃ P) : (C → X) ≃ Consistent endAt X where
  toFun a := ⟨fun p => a (endAt.symm p).1,by intro c; simp⟩
  invFun a c := a.val (endAt (c,false))
  left_inv a := by funext c; simp
  right_inv a := by
    apply Subtype.ext
    funext p
    obtain ⟨⟨c,(_|_)⟩,rfl⟩ := endAt.surjective p <;> simp [a.property]

/-- For a physical source use its address at every read. All SAT and
    channel factors can see the entire assignment in this reindexing. -/
theorem raw_sum {C P X S : Type} [AddCommMonoid S] (endAt : C × Bool ≃ P)
    [Fintype (C → X)] [Fintype (Consistent endAt X)] (f : (P → X) → S) :
    (∑ a : Consistent endAt X, f a.val) = ∑ x : C → X, f (fun p => x (endAt.symm p).1) :=
  ((assignment endAt).sum_comp (fun a => f a.val)).symm

/-- A completion supplies the pairing on the unused endpoints separately.
    The original column names remain disjoint from all newly paired columns. -/
def complete {C P D U : Type} (e : C × Bool ≃ P) (f : D × Bool ≃ U) :
    (C ⊕ D) × Bool ≃ P ⊕ U :=
  (Equiv.sumProdDistrib ..).trans (e.sumCongr f)

end ElevenTwenty.MatchedAssignments
#print axioms ElevenTwenty.MatchedAssignments.role_internal
#print axioms ElevenTwenty.MatchedAssignments.role_graph
#print axioms ElevenTwenty.MatchedAssignments.role_private
#print axioms ElevenTwenty.MatchedAssignments.corePorts
#print axioms ElevenTwenty.MatchedAssignments.endpoints
#print axioms ElevenTwenty.MatchedAssignments.wiring
#print axioms ElevenTwenty.MatchedAssignments.seat_in_pool
#print axioms ElevenTwenty.MatchedAssignments.idle_injective
#print axioms ElevenTwenty.MatchedAssignments.same_slot
#print axioms ElevenTwenty.MatchedAssignments.assignment
#print axioms ElevenTwenty.MatchedAssignments.raw_sum
#print axioms ElevenTwenty.MatchedAssignments.complete
