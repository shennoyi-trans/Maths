module
public import ElevenTwenty.PacketBudget

@[expose] public section
namespace ElevenTwenty.StarDigits

def sides (a b c : ℕ) : ℕ × ℕ :=
  let x := a+b+c
  let y := b+c
  let z := c
  let m := 2*x^2+y^2+z^2
  let l := 2*x^2+y^2-z^2
  let r := 2*x^2-y^2+z^2
  (1000*(4*m^18+3*m^6*(l^12+r^12)), 8*2^18*13^3*(x^3+y^3+z^3)^12)

def radix : ℕ := 2^512

def digitsLe : ℕ → ℕ → ℕ → Bool
  | 0, l, r => (l == 0) && (r == 0)
  | t+1, l, r => decide (l % radix ≤ r % radix) && digitsLe t (l >>> 512) (r >>> 512)

def rays (leaf a b c : ℕ) : ℕ × ℕ × ℕ :=
  if leaf = 0 then (4*a+2*b+2*c,2*b,2*c)
  else if leaf = 1 then (2*a+2*b,2*b,2*a+4*c)
  else (a,a+2*b,2*c)

def evaluate (leaf a b c : ℕ) : ℕ × ℕ :=
  let (u,v,w) := rays leaf a b c
  sides u v w

def leafCheck (leaf : ℕ) : Bool :=
  let (boundL,boundR) := evaluate leaf 1 1 1
  let (l,r) := evaluate leaf 1 radix (2^(512*37))
  decide (boundL < radix ∧ boundR < radix) && digitsLe 1333 l r

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem checkedLeaves : leafCheck 0 = true ∧ leafCheck 1 = true ∧ leafCheck 2 = true := by
  decide +kernel

end ElevenTwenty.StarDigits

#print axioms ElevenTwenty.StarDigits.checkedLeaves
