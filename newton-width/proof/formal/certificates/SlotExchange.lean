import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ElevenTwenty.SlotExchange

/- A nonzero two-coordinate minor suffices to exchange the two observed
    linear forms without altering the family of physical seeds. -/
section Linear
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (row col : V →ₗ[F] F) (i j : V)
  (independent : row i*col j-row j*col i≠0)

def direction :=
  ((-(col j+row j))/(row i*col j-row j*col i)) • i +
    ((col i+row i)/(row i*col j-row j*col i)) • j

include independent in
theorem direction_labels : row (direction row col i j) = -1 ∧ col (direction row col i j)=1 := by
  simp only [direction,map_add,map_smul,smul_eq_mul,div_mul_eq_mul_div,← add_div]
  constructor <;> apply (div_eq_iff independent).mpr <;> ring

def exchange (x : V) := x+(row x-col x) • direction row col i j

include independent in
theorem labels (x : V) : row (exchange row col i j x)=col x ∧ col (exchange row col i j x)=row x := by
  obtain ⟨r,c⟩ := direction_labels row col i j independent
  simp only [exchange,map_add,map_smul,smul_eq_mul,r,c]; constructor <;> ring

include independent in
theorem involutive : Function.Involutive (exchange row col i j) := by
  intro x
  obtain ⟨r,c⟩ := labels row col i j independent x
  change exchange row col i j x+
    (row (exchange row col i j x)-col (exchange row col i j x)) • direction row col i j=x
  rw [r,c]
  unfold exchange
  rw [add_assoc,← add_smul,show row x-col x+(col x-row x)=0 by ring,zero_smul,add_zero]
end Linear

noncomputable def word (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) := Equiv.ofBijective
  (fun j i => j.val.testBit i.val) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases low : i<k
    · exact congrFun h ⟨i,low⟩
    · have bound : 2^k≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le bound),Nat.testBit_lt_two_pow (b.isLt.trans_le bound)],
    by simp⟩)

variable {P U X L : Type} [LinearOrder L]
  (row col : P → X → L) (swap : P → X → X)
  (inv : ∀ p,Function.Involutive (swap p))
  (sr : ∀ p x,row p (swap p x)=col p x) (sc : ∀ p x,col p (swap p x)=row p x)

def orientation (p : P) (d : X × Bool) : Bool :=
  if row p d.1=col p d.1 then d.2 else decide (col p d.1 < row p d.1)

def pair (p : P) (d : X × Bool) :=
  (min (row p d.1) (col p d.1),max (row p d.1) (col p d.1))

def toggle (p : P) (d : X × Bool) := (swap p d.1,!d.2)

include sr sc in
private theorem orientation_swap (p : P) (d : X × Bool) :
    orientation row col p (toggle swap p d)= !(orientation row col p d) := by
  by_cases h : row p d.1=col p d.1
  · simp [orientation,toggle,sr,sc,h]
  · rcases lt_or_gt_of_ne h with h'|h' <;>
      simp [orientation,toggle,sr,sc,h,Ne.symm h,h',not_lt_of_ge h'.le]

include sr sc in
private theorem pair_swap (p : P) (d : X × Bool) : pair row col p (toggle swap p d)=pair row col p d := by
  simp [pair,toggle,sr,sc,min_comm,max_comm]

include inv in
private theorem toggle_twice (p : P) (d : X × Bool) : toggle swap p (toggle swap p d)=d := by
  simp [toggle,inv p d.1]

def setBit (p : P) (d : X × Bool) (b : Bool) :=
  if orientation row col p d=b then d else toggle swap p d

include sr sc in
private theorem bit_set (p : P) (d : X × Bool) (b : Bool) :
    orientation row col p (setBit row col swap p d b)=b := by
  unfold setBit
  split <;> rename_i h
  · exact h
  · rw [orientation_swap row col swap sr sc]
    cases eq : orientation row col p d <;> cases b <;> simp_all

include inv sr sc in
private theorem restore (p : P) (d : X × Bool) (b : Bool) :
    setBit row col swap p (setBit row col swap p d b) (orientation row col p d)=d := by
  by_cases eq : orientation row col p d=b
  · simp [setBit,eq]
  · simp only [setBit,eq,ite_false,orientation_swap row col swap sr sc,Bool.not_eq_self,ite_false]
    exact toggle_twice swap inv p d

abbrev Source (P U X : Type) (k : ℕ) := P × U × (Fin k → X × Bool)
variable {k : ℕ}

def slot (a : Source P U X k) := fun i => orientation row col a.1 (a.2.2 i)
def reseat (a : Source P U X k) (bits : Fin k → Bool) : Source P U X k :=
  (a.1,a.2.1,fun i => setBit row col swap a.1 (a.2.2 i) (bits i))

abbrev Copy := {a : Source P U X k // slot row col a=fun _ => false}

include sr sc in
private theorem slot_reseat (a : Source P U X k) (bits) : slot row col (reseat row col swap a bits)=bits :=
  funext (fun i => bit_set row col swap sr sc a.1 (a.2.2 i) (bits i))

include inv sr sc in
noncomputable def seats : Source P U X k ≃ Copy (U:=U) (k:=k) row col × Fin (2^k) where
  toFun a := (⟨reseat row col swap a (fun _ => false),slot_reseat row col swap sr sc ..⟩,(word k).symm (slot row col a))
  invFun qi := reseat row col swap qi.1.val (word k qi.2)
  left_inv a := by
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext rfl (Prod.ext rfl (funext (fun i => ?_)))
    exact restore row col swap inv sr sc _ _ _
  right_inv qi := by
    rcases qi with ⟨⟨a,zero⟩,s⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · refine Prod.ext rfl (Prod.ext rfl (funext (fun i => ?_)))
      have h := congrFun zero i
      change orientation row col a.1 (a.2.2 i)=false at h
      have back := restore row col swap inv sr sc a.1 (a.2.2 i) (word k s i)
      rw [h] at back
      exact back
    · simp [slot_reseat row col swap sr sc]

variable {K : Type} (upperKey : P → U → K)
def descriptor (a : Source P U X k) := (a.1,upperKey a.1 a.2.1,fun i => pair row col a.1 (a.2.2 i))
noncomputable def key (a : Source P U X k) := (descriptor row col upperKey a,(word k).symm (slot row col a))

include inv sr sc in
theorem keys (a : Source P U X k) :
    let dest := seats row col swap inv sr sc a
    (descriptor row col upperKey dest.1.val,dest.2)=key row col upperKey a := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext (fun i => ?_)))) rfl
  change pair row col a.1 (setBit row col swap a.1 (a.2.2 i) false)=_
  unfold setBit
  split
  · rfl
  · exact pair_swap row col swap sr sc _ _

def destKey (q : Copy (U:=U) (k:=k) row col × Fin (2^k)) :=
  (descriptor row col upperKey q.1.val,q.2)

include inv sr sc in
noncomputable def fibers (c : (P × K × (Fin k → L × L)) × Fin (2^k)) :
    {a : Source P U X k // key row col upperKey a=c} ≃
      {q // destKey row col upperKey q=c} :=
  (seats row col swap inv sr sc).subtypeEquiv (fun a => by
    change key row col upperKey a=c ↔ _=c
    rw [← keys row col swap inv sr sc upperKey a]
    rfl)

end ElevenTwenty.SlotExchange
#print axioms ElevenTwenty.SlotExchange.involutive
#print axioms ElevenTwenty.SlotExchange.seats
#print axioms ElevenTwenty.SlotExchange.keys
#print axioms ElevenTwenty.SlotExchange.fibers
