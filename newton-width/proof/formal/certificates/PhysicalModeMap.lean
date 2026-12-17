import certificates.PascalInverse
import certificates.PhysicalCutWitness
import ElevenTwenty.CutRank

namespace ElevenTwenty.PhysicalModeMap
open TorusAdjacency InstalledSlope PhysicalCutWitness RolePackets TorusRoleFibers RoleRestriction
open NewtonIncidenceRank WeightedPascal
open scoped Classical
set_option maxRecDepth 8192
attribute [local irreducible] Nat.pow ZMod
variable {V : Type} {P : Fin 3 → Type} {n : ℕ}
variable (e : ∀ r,V ≃ P r × Fin n)

def read (r : Fin 3) (p : P r) (a : Fin 3 × V → Bit) (j : Fin n) := a (r,(e r).symm (p,j))
def transform (a : Fin 3 × V → Bit) (s : Fin 3 × V) :=
  (pascal n).mulVec (read e s.1 ((e s.1 s.2).1) a) ((e s.1 s.2).2)
theorem packet (a : Fin 3 × V → Bit) (r : Fin 3) (p : P r) :
    read e r p (transform e a)=(pascal n).mulVec (read e r p a) := by
  funext j; simp [read,transform]

theorem inverse : Function.Involutive (transform e) := by
  intro a; funext s; rcases s with ⟨r,z⟩
  change (pascal n).mulVec (read e r ((e r z).1) (transform e a)) ((e r z).2)=_
  rw [packet,PascalInverse.twice]
  change a (r,(e r).symm (e r z))=a (r,z)
  rw [(e r).symm_apply_apply]

noncomputable def linear : (Fin 3 × V → Bit) →ₗ[Bit] (Fin 3 × V → Bit) where
  toFun := transform e
  map_add' a b := by
    funext s; change (pascal n).mulVec (read e s.1 _ a+read e s.1 _ b) _=_
    rw [Matrix.mulVec_add]; rfl
  map_smul' t a := by
    funext s; change (pascal n).mulVec (t • read e s.1 _ a) _=_
    rw [Matrix.mulVec_smul]; rfl

def mask (cut : ∀ r,P r × Fin n → Bool) : (Fin 3 × V → Bit) →ₗ[Bit] (Fin 3 × V → Bit) where
  toFun a s := if cut s.1 (e s.1 s.2) then a s else 0
  map_add' a b := by funext s; cases h : cut s.1 (e s.1 s.2) <;> simp [h]
  map_smul' t a := by funext s; cases h : cut s.1 (e s.1 s.2) <;> simp [h]

noncomputable def project (cut : ∀ r,P r × Fin n → Bool) := (linear e).comp ((mask e cut).comp (linear e))

theorem idem (cut : ∀ r,P r × Fin n → Bool) (a) : project e cut (project e cut a)=project e cut a := by
  change transform e (mask e cut (transform e (transform e (mask e cut (transform e a)))))=_
  rw [inverse e]
  apply congrArg (transform e)
  funext s; change (if cut s.1 (e s.1 s.2) then _ else 0)=_
  cases h : cut s.1 (e s.1 s.2) <;> simp [mask,h,linear]

variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "W" => Cycles xexp yexp 4
local notation "pkts" => Packets (RepairedRank.groups f k t)
variable (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
  (cut : ∀ r,Packets (RepairedRank.groups f k t) r × Fin (2^k) → Bool)
noncomputable abbrev syndrome := codeProjectionSyndrome (TorusIncidenceRank.edges xexp yexp).mulVecLin (project (repaired s) cut)

theorem mode_read (w : W) (r : Fin 3) (p : pkts r) (j : Fin (2^k)) (b : Fin 4) :
    mode (word s r w p) j b=read (repaired s) r p (transform (repaired s) (w b).val) j :=
  (congrFun (packet (repaired s) (w b).val r p) j).symm

theorem partial_iff (w : W) :
    (∃ u : W,∀ r p j,mode (word s r u p) j=if cut r (p,j) then mode (word s r w p) j else 0) ↔
    ∀ b,syndrome s cut (w b)=0 := by
  let e := repaired s
  have atSlot (b : Fin 4) (r : Fin 3) (p : pkts r) (j) :
      read e r p (mask e cut (transform e (w b).val)) j=
        if cut r (p,j) then mode (word s r w p) j b else 0 := by
    rw [mode_read]; simp only [read,mask,LinearMap.coe_mk,AddHom.coe_mk,Equiv.apply_symm_apply,e]
  constructor
  · rintro ⟨u,h⟩ b
    have img : transform e (u b).val=mask e cut (transform e (w b).val) := by
      funext z; rcases z with ⟨r,x⟩
      have val := congrFun (h r (e r x).1 (e r x).2) b
      have row := atSlot b r (e r x).1 (e r x).2
      have left := mode_read s u r (e r x).1 (e r x).2 b
      change _=transform e (u b).val (r,(e r).symm (e r x)) at left
      change mask e cut _ (r,(e r).symm (e r x))=_ at row
      rw [(e r).symm_apply_apply] at left row
      rw [←left,row]; cases h : cut r ((e r x).1,(e r x).2) <;> simpa [h] using val
    have same := congrArg (transform e) img
    rw [inverse e] at same
    change (TorusIncidenceRank.edges xexp yexp).mulVec (transform e (mask e cut (transform e (w b).val)))=0
    rw [←same]; exact (u b).property
  · intro ok
    let u : W := fun b => ⟨project e cut (w b).val,ok b⟩
    refine ⟨u,?_⟩
    intro r p j; funext b
    rw [mode_read]
    change read e r p (transform e (transform e (mask e cut (transform e (w b).val)))) j=_
    rw [inverse e,atSlot]
    cases cut r (p,j) <;> rfl

end ElevenTwenty.PhysicalModeMap
#print axioms ElevenTwenty.PhysicalModeMap.inverse
#print axioms ElevenTwenty.PhysicalModeMap.idem
#print axioms ElevenTwenty.PhysicalModeMap.partial_iff
