import certificates.TorusWindow
import Mathlib.Algebra.BigOperators.Fin

namespace ElevenTwenty.RootDigits
open TorusAdjacency (Location)
abbrev Label := Fin 64
abbrev Seed := Label × Label × Label
abbrev Digit := Seed × Bool

/-- Coordinates are least significant first in both cyclic torus factors. -/
def xDigits (d : ℕ) : ZMod (2^(6*d)) ≃ (Fin d → Label) :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    ((finCongr (by rw [pow_mul]; rfl)).trans finFunctionFinEquiv.symm)

def yDigits (f d : ℕ) :
    ZMod (2^(f+13*d)) ≃ Fin (2^f) × (Fin d → Fin 8192) :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    ((finCongr (by rw [pow_add,pow_mul]; rfl)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)))

/-- The inner integer is tie + 2*a + 128*c. -/
def unpack : Fin 8192 ≃ Label × Label × Bool :=
  (finProdFinEquiv (m:=64) (n:=128)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) ((finProdFinEquiv (m:=64) (n:=2)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)))

def digit : Label × Fin 8192 ≃ Digit where
  toFun p := let t := unpack p.2; ((t.2.1,p.1,t.1),t.2.2)
  invFun q := (q.1.2.1,unpack.symm (q.1.2.2,q.1.1,q.2))
  left_inv := by rintro ⟨b,y⟩; simp
  right_inv := by rintro ⟨⟨a,b,c⟩,t⟩; simp

def assemble (f d : ℕ) : Location (6*d) (f+13*d) ≃ Fin (2^f) × (Fin d → Digit) where
  toFun z := ((yDigits f d z.2).1,fun i => digit (xDigits d z.1 i,(yDigits f d z.2).2 i))
  invFun q := ((xDigits d).symm (fun i => (digit.symm (q.2 i)).1),
              (yDigits f d).symm (q.1,fun i => (digit.symm (q.2 i)).2))
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨rep,w⟩; simp

def split (k t : ℕ) : (Fin (k+t) → Digit) ≃ (Fin t → Digit) × (Fin k → Digit) :=
  ((finSumFinEquiv.arrowCongr (Equiv.refl Digit)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)

/-- Repetition index and upper digits are outside the independently flippable slots. -/
def decomp (f k t : ℕ) : Location (6*(k+t)) (f+13*(k+t)) ≃
    (Fin (2^f) × (Fin t → Digit)) × (Fin k → Seed × Bool) :=
  ((assemble f (k+t)).trans (Equiv.prodCongr (Equiv.refl _) (split k t))).trans
    (Equiv.prodAssoc _ _ _).symm

def boundary {f d : ℕ} (r : Fin 3) (z : Location (6*d) (f+13*d)) : Fin d → Label :=
  fun i => let s := ((assemble f d z).2 i).1; ![s.1,s.2.1,s.2.2] r

/-- All digits of the shared column agree even across a cyclic wrap. -/
theorem matching_labels {f d : ℕ} (r : Fin 3) (z : Location (6*d) (f+13*d)) :
    boundary (f:=f) (d:=d) r (z+TorusWindow.shifts _ _ r)=boundary r z := by
  fin_cases r <;> funext i <;> simp [boundary,assemble,digit,TorusWindow.shifts]

end ElevenTwenty.RootDigits
#print axioms ElevenTwenty.RootDigits.decomp
#print axioms ElevenTwenty.RootDigits.matching_labels
