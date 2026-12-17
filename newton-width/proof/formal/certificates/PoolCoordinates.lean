import certificates.RepairedForms

namespace ElevenTwenty.PoolCoordinates
open BinaryLabelBasis RootDigits MatchedAssignments PacketRecords SlotExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem arithmetic : ∀ b : W,
    mul 0 b=0 ∧ mul 1 b=b ∧ mul 2 (mul 2 b)=mul 4 b ∧
    mul 33 (mul 2 b)=b ∧ mul 2 (mul 33 b)=b ∧
    (mul 2 b=0 ↔ b=0) ∧ (mul 8 b=0 ↔ b=0) ∧ (mul 4 b=0 ↔ b=0) := by
  decide +kernel

/-- x=c, y=a, z=2b+c in the deployed polynomial basis. -/
def axes : Triple ≃ Triple where
  toFun s := (s.2.2,s.1,mul 2 s.2.1 ^^^ s.2.2)
  invFun s := (s.2.1,mul 33 (s.2.2 ^^^ s.1),s.1)
  left_inv := by
    rintro ⟨a,b,c⟩
    simp only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,(arithmetic b).2.2.2.1]
  right_inv := by
    rintro ⟨x,y,z⟩
    simp only [(arithmetic (z ^^^ x)).2.2.2.2.1,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def tag (r : Fin 3) : LegalSeats.Tag := (false,roles (.inr (some r)))
def visible (r : Fin 3) (s : Triple) : W × W := ![(s.2.1,s.2.2),(s.2.2,s.1),(s.1,s.2.1)] r
def base (r : Fin 3) (u v : W) : W := ![u,mul 33 (u ^^^ v),u] r
def offset (r : Fin 3) (v : W) : W := ![mul 2 v,mul 8 v,mul 4 v] r

theorem actual (r : Fin 3) (s : Seed) :
    let uv := visible r (axes (RepairedForms.digits s))
    let b := base r uv.1 uv.2
    (row RepairedForms.codec (tag r) s,col RepairedForms.codec (tag r) s)=
      ((b ^^^ offset r uv.2).toFin,b.toFin) := by
  rw [RepairedForms.row_value,RepairedForms.col_value]
  generalize RepairedForms.digits s=z
  obtain ⟨a,b,c⟩ := z
  have zer (u : W) : mul 0 u=0#6 := (arithmetic u).1
  have one (u : W) := (arithmetic u).2.1
  have dbl (u : W) := (arithmetic u).2.2.1
  have inv (u : W) := (arithmetic u).2.2.2.1
  fin_cases r
  · change (((mul 1 a ^^^ mul 4 b) ^^^ mul 2 c).toFin,a.toFin)=
      ((a ^^^ mul 2 (mul 2 b ^^^ c)).toFin,a.toFin)
    simp only [one,mul_add,dbl,BitVec.xor_assoc]
  · change (((mul 0 a ^^^ mul 1 b) ^^^ mul 8 c).toFin,b.toFin)=
      ((mul 33 ((mul 2 b ^^^ c) ^^^ c) ^^^ mul 8 c).toFin,(mul 33 ((mul 2 b ^^^ c) ^^^ c)).toFin)
    rw [zer]
    simp only [one,BitVec.zero_xor,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,inv]
  · change (((mul 4 a ^^^ mul 0 b) ^^^ mul 1 c).toFin,c.toFin)=((c ^^^ mul 4 a).toFin,c.toFin)
    rw [zer]
    simp only [one,BitVec.xor_zero,BitVec.xor_comm (mul 4 a) c]

def observation (r : Fin 3) (s : Triple) (tie : Bool) :=
  let uv := visible r s
  (uv,if uv.2=0 then tie else false)

def emit (r : Fin 3) (obs : (W × W) × Bool) :=
  let b := base r obs.1.1 obs.1.2
  let hi := (b ^^^ offset r obs.1.2).toFin
  let lo := b.toFin
  ((min hi lo,max hi lo),if obs.1.2=0 then obs.2 else decide (lo<hi))

theorem full_digit (r : Fin 3) (s : Digit) :
    (pair (row RepairedForms.codec) (col RepairedForms.codec) (tag r) s,
      orientation (row RepairedForms.codec) (col RepairedForms.codec) (tag r) s)=
    emit r (observation r (axes (RepairedForms.digits s.1)) s.2) := by
  let uv := visible r (axes (RepairedForms.digits s.1))
  let b := base r uv.1 uv.2
  have e := actual r s.1
  change (_,_) = ((b ^^^ offset r uv.2).toFin,b.toFin) at e
  have rc : row RepairedForms.codec (tag r) s.1=(b ^^^ offset r uv.2).toFin := congrArg Prod.fst e
  have cc : col RepairedForms.codec (tag r) s.1=b.toFin := congrArg Prod.snd e
  have zero (v : W) : offset r v=0 ↔ v=0 := by
    fin_cases r
    · exact (arithmetic v).2.2.2.2.2.1
    · exact (arithmetic v).2.2.2.2.2.2.1
    · exact (arithmetic v).2.2.2.2.2.2.2
  have eq : (b ^^^ offset r uv.2).toFin=b.toFin ↔ uv.2=0 := by
    rw [BitVec.toFin_inj,← zero]
    constructor
    · intro h
      have k := congrArg (fun x => b ^^^ x) h
      simpa only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,show (0:W)=0#6 by decide] using k
    · intro h; simp [h]
  unfold pair orientation
  change ((min _ _,max _ _),if _ then _ else _)=
    ((min (b ^^^ offset r uv.2).toFin b.toFin,max (b ^^^ offset r uv.2).toFin b.toFin),
      if uv.2=0 then (if uv.2=0 then s.2 else false) else decide (b.toFin<(b ^^^ offset r uv.2).toFin))
  rw [rc,cc]
  by_cases h : uv.2=0
  · simp only [ite_eq_left (eq.mpr h),ite_eq_left h]
  · simp only [ite_eq_right (fun he => h (eq.mp he)),ite_eq_right h]

end ElevenTwenty.PoolCoordinates
#print axioms ElevenTwenty.PoolCoordinates.axes
#print axioms ElevenTwenty.PoolCoordinates.actual
#print axioms ElevenTwenty.PoolCoordinates.full_digit
