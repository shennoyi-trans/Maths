import certificates.StrongRows
import Mathlib.Data.ZMod.Basic

namespace ElevenTwenty.LocalParity
open StrongRows

private theorem odd_one (d : ℤ) (hd : Odd d) : (d : ZMod 2)=1 := by
  obtain ⟨x,rfl⟩ := hd
  push_cast
  rw [show (2 : ZMod 2)=0 by decide]; simp

noncomputable def value (x : localRat) : ZMod 2 := (x.property.choose : ℤ)

theorem representative (x : localRat) (n d : ℤ) (odd : Odd d) (eq : x.val*(d:ℚ)=(n:ℚ)) :
    value x=(n:ZMod 2) := by
  let a : ℤ := x.property.choose
  obtain ⟨b,hb,rel⟩ := x.property.choose_spec
  change x.val*(b:ℚ)=(a:ℚ) at rel
  have z : a*d=n*b := by
    have q : (a:ℚ)*d=(n:ℚ)*b := by rw [←rel,←eq]; ring
    exact_mod_cast q
  have pair := congrArg (fun k : ℤ => (k:ZMod 2)) z
  simp only [Int.cast_mul,odd_one d odd,odd_one b hb,mul_one] at pair
  exact pair

/-- Reduction on the same odd-denominator subring used by the row kernel. -/
noncomputable def reduce : localRat →+* ZMod 2 where
  toFun := value
  map_zero' := by simpa using representative 0 0 1 (by decide) (by norm_num)
  map_one' := by simpa using representative 1 1 1 (by decide) (by norm_num)
  map_add' x y := by
    obtain ⟨a,b,hb,ex⟩ := x.property
    obtain ⟨c,d,hd,ey⟩ := y.property
    rw [representative x a b hb ex,representative y c d hd ey,
      representative (x+y) (a*d+c*b) (b*d) (hb.mul hd) ?_]
    · simp [odd_one _ hb,odd_one _ hd]
    · change (x.val+y.val)*((b*d:ℤ):ℚ)=((a*d+c*b:ℤ):ℚ)
      push_cast; linear_combination (d:ℚ)*ex+(b:ℚ)*ey
  map_mul' x y := by
    obtain ⟨a,b,hb,ex⟩ := x.property
    obtain ⟨c,d,hd,ey⟩ := y.property
    rw [representative x a b hb ex,representative y c d hd ey,
      representative (x*y) (a*c) (b*d) (hb.mul hd) ?_]
    · simp
    · change (x.val*y.val)*((b*d:ℤ):ℚ)=((a*c:ℤ):ℚ)
      push_cast; rw [←ex,←ey]; ring

end ElevenTwenty.LocalParity
#print axioms ElevenTwenty.LocalParity.reduce
