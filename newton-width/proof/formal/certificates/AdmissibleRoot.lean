import certificates.RootSizes

namespace ElevenTwenty.AdmissibleRoot
open RootSizes

/-- Every schedule parameter from 26 onwards reaches the 16-bit packet
    threshold and leaves the eight complete upper label digits. -/
theorem window {u : ℕ} (h : 26≤u) :
    let a := 2*u
    let k := exponent a u
    16≤k ∧ k+((a-k-10)+8)=a-2 := by
  intro a k
  have ha : 52≤a := by dsimp [a]; omega
  have hu : u≤a := by dsimp [a]; omega
  have enough : fits a u 16 := by
    have p : (1024*2^16)^2 ≤ 2^a :=
      (show (1024*2^16)^2=2^52 by decide).le.trans (Nat.pow_le_pow_right (by decide) ha)
    have q : u≤2^a := hu.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    simpa only [fits,pow_two] using Nat.mul_le_mul p q
  have room := (window_length (by omega : 20≤a) (by omega : 0<u) hu).1
  change k+10≤a at room
  exact ⟨Nat.le_findGreatest (by omega : 16≤a) enough,by omega⟩

end ElevenTwenty.AdmissibleRoot
#print axioms ElevenTwenty.AdmissibleRoot.window
