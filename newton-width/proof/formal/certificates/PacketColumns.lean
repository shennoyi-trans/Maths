import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace ElevenTwenty.PacketColumns

/-- Every occupied legal pool bijection can be installed separately.
    The keys may contain the full type, side, role, window and slot. -/
def install {Key : Type} {Port Copy : Key → Type}
    (place : ∀ i, Port i ≃ Copy i) : Sigma Port ≃ Sigma Copy :=
  Equiv.sigmaCongrRight place

variable {G Q : Type} {k t : ℕ}
abbrev K (k : ℕ) := 2^k
abbrev R (k t : ℕ) := 2^(k+1+t)
abbrev Address (Q : Type) (k t : ℕ) := Q × Fin (256*R k t)
abbrev Seats (G Q : Type) (k : ℕ) := (G × Fin 140) ≃ (Q × Fin (K k))

def row (w : Q → ℕ) (a : Q × Fin (K k)) := 2*(w a.1*K k+a.2.val)+1

private theorem residues (w : Q → ℕ) (q : Q) (i j : Fin (K k))
    (he : row w (q,i) % R k t = row w (q,j) % R k t) : i=j := by
  have d : 2^(k+1) ∣ R k t := pow_dvd_pow _ (by omega)
  have small := (show row w (q,i) ≡ row w (q,j) [MOD R k t] from he).of_dvd d
  have label (p : Fin (K k)) : row w (q,p) ≡ 2*p.val+1 [MOD 2^(k+1)] := by
    rw [show row w (q,p) = 2^(k+1)*w q+(2*p.val+1) by unfold row K; ring]
    exact Nat.ModEq.modulus_mul_add
  have h := (label i).symm.trans (small.trans (label j))
  have lt (p : Fin (K k)) : 2*p.val+1<2^(k+1) := by rw [pow_succ]; have := p.isLt; unfold K at this; omega
  change (2*i.val+1) % _ = (2*j.val+1) % _ at h
  rw [Nat.mod_eq_of_lt (lt i),Nat.mod_eq_of_lt (lt j)] at h
  exact Fin.ext (by omega)

def residue (w : Q → ℕ) (s : Q × Fin (K k)) : Fin (R k t) :=
  ⟨_,Nat.mod_lt (row w s) (Nat.two_pow_pos _)⟩

def band (w : Q → ℕ) (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t)
    (s : Q × Fin (K k)) : Fin 256 :=
  ⟨_,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (fits s)⟩

def address (seat : Seats G Q k) (w : Q → ℕ) (p : G × Fin 140) (b : Fin 256) :
    Address Q k t := ((seat p).1,finProdFinEquiv (b,residue w (seat p)))

theorem address_injective (seat : Seats G Q k) (w : Q → ℕ) :
    Function.Injective (fun x : (G × Fin 140) × Fin 256 => address (t:=t) seat w x.1 x.2) := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ eq
  have q := congrArg Prod.fst eq
  have h := finProdFinEquiv.injective (congrArg Prod.snd eq)
  change (seat p).1=(seat p').1 at q
  have r := congrArg (fun a : Fin 256 × Fin (R k t) => a.2.val) h
  have same : seat p=seat p' := by
    generalize es : seat p=s at q r ⊢
    generalize es' : seat p'=s' at q r ⊢
    rcases s with ⟨a,i⟩
    rcases s' with ⟨a',j⟩
    change a=a' at q
    subst a'
    exact Prod.ext rfl (residues w a i j r)
  exact Prod.ext (seat.injective same) (congrArg Prod.fst h)

theorem core_address (seat : Seats G Q k) (w : Q → ℕ) (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (p : G × Fin 140) :
    (address (t:=t) seat w p (band w fits (seat p))).2.val = row w (seat p) :=
  Nat.mod_add_div _ _

/-- A remainder address ranges over actual packet columns, outside all
    occupied stride classes. It has one idle companion at the same slot. -/
abbrev Free (seat : Seats G Q k) (w : Q → ℕ) :=
  {j : Address Q k t // j ∉ Set.range (fun x : (G × Fin 140) × Fin 256 =>
    address seat w x.1 x.2)}

abbrev Background (seat : Seats G Q k) (w : Q → ℕ) :=
  ((G × Fin 140) × Fin 255) ⊕ Free (t:=t) seat w

/-- Decode every active column, with the off-core band in the exact
    succAbove order used in the strong Cauchy coefficient formula. -/
noncomputable def inventory (seat : Seats G Q k) (w : Q → ℕ) (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) :
    ((G × Fin 140) ⊕ Background (t:=t) seat w) ≃ Address Q k t := by
  classical
  let f := fun x : (G × Fin 140) × Fin 256 => address (t:=t) seat w x.1 x.2
  let B (p : G × Fin 140) := band w fits (seat p)
  let E : ((G × Fin 140) ⊕ ((G × Fin 140) × Fin 255)) ≃ ((G × Fin 140) × Fin 256) :=
    { toFun := Sum.elim (fun p => (p,B p)) (fun (p,i) => (p,(B p).succAbove i))
      invFun := fun (p,b) => ((finSuccEquiv' (B p)) b).elim (.inl p) (fun i => .inr (p,i))
      left_inv := by rintro (p|⟨p,i⟩) <;> simp
      right_inv := by
        rintro ⟨p,b⟩
        cases h : finSuccEquiv' (B p) b with
        | none => simp [show b=B p from ((finSuccEquiv'_eq_none).mp h).symm]
        | some i => simp [show b=(B p).succAbove i from (finSuccEquiv'_eq_some).mp h] }
  exact (Equiv.sumAssoc ..).symm |>.trans ((E.trans (Equiv.ofInjective f
    (address_injective seat w))).sumCongr (Equiv.refl _)) |>.trans (Equiv.Set.sumCompl (Set.range f))

theorem inventory_core (seat : Seats G Q k) (w : Q → ℕ) (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (p : G × Fin 140) :
    inventory (t:=t) seat w fits (.inl p) = address seat w p (band w fits (seat p)) := rfl

theorem inventory_background (seat : Seats G Q k) (w : Q → ℕ) (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t) (p : G × Fin 140) (i : Fin 255) :
    inventory (t:=t) seat w fits (.inr (.inl (p,i))) =
      address seat w p ((band w fits (seat p)).succAbove i) := rfl

end ElevenTwenty.PacketColumns
#print axioms ElevenTwenty.PacketColumns.address_injective
#print axioms ElevenTwenty.PacketColumns.core_address
#print axioms ElevenTwenty.PacketColumns.inventory
#print axioms ElevenTwenty.PacketColumns.inventory_core
#print axioms ElevenTwenty.PacketColumns.inventory_background
