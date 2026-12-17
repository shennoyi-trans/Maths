module
public import ElevenTwenty.ShiftCertificate

@[expose] public section
namespace ElevenTwenty.TightStarShift

inductive Tree where
  | leaf
  | split (left right : Tree)

def fastDigits (bits : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, r => (l == 0) && (r == 0)
  | n+1, l, r => decide (l % 2^bits ≤ r % 2^bits) && fastDigits bits n (l >>> bits) (r >>> bits)

theorem fastDigits_eq (bits n l r : ℕ) : fastDigits bits n l r =
    ElevenTwenty.coefficientDigitsLE (2^bits) n l r := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih => simp [fastDigits, ElevenTwenty.coefficientDigitsLE, Nat.shiftRight_eq_div_pow, ih]

abbrev Rays := ℕ → ℕ → ℕ → ℕ × ℕ × ℕ

def sides (g : Rays) (u v w : ℕ) : ℕ × ℕ :=
  let (a,b,c) := g u v w
  let x := a+b+c
  let y := b+c
  let z := c
  let m := 2*x^2+y^2+z^2
  let l := 2*x^2+y^2-z^2
  let r := 2*x^2-y^2+z^2
  (1000*(4*m^18+3*m^6*(l^12+r^12)),8*2^18*2159*(x^3+y^3+z^3)^12)

def checkLeaf (g : Rays) : Bool :=
  let (boundL,boundR) := sides g 1 1 1
  let (l,r) := sides g 1 (2^640) (2^(37*640))
  decide (boundL < 2^640 ∧ boundR < 2^640) && fastDigits 640 1333 l r

def children (axis : ℕ) (g : Rays) : Rays × Rays :=
  match axis % 3 with
  | 0 => (fun a b c => g (2*a+b) b (2*c), fun a b c => g a (a+2*b) (2*c))
  | 1 => (fun a b c => g (2*a+c) (2*b) c, fun a b c => g a (2*b) (a+2*c))
  | _ => (fun a b c => g (2*a) (2*b+c) c, fun a b c => g (2*a) b (b+2*c))

def checkTree : Tree → ℕ → Rays → Bool
  | .leaf, _, g => checkLeaf g
  | .split l r, axis, g =>
    let (a,b) := children axis g
    checkTree l (axis+1) a && checkTree r (axis+1) b

def certificate : Tree := (Tree.split (Tree.split (Tree.split Tree.leaf (Tree.split (Tree.split Tree.leaf (Tree.split Tree.leaf (Tree.split (Tree.split Tree.leaf (Tree.split Tree.leaf (Tree.split (Tree.split Tree.leaf (Tree.split Tree.leaf Tree.leaf)) (Tree.split Tree.leaf (Tree.split Tree.leaf Tree.leaf))))) (Tree.split Tree.leaf (Tree.split Tree.leaf (Tree.split (Tree.split Tree.leaf Tree.leaf) Tree.leaf)))))) (Tree.split Tree.leaf (Tree.split Tree.leaf (Tree.split (Tree.split Tree.leaf Tree.leaf) Tree.leaf))))) Tree.leaf) Tree.leaf)

def rayAt : List Bool → ℕ → Rays → Rays
  | [], _, g => g
  | b :: bs, axis, g => rayAt bs (axis+1) (if b then (children axis g).2 else (children axis g).1)

def standard : Rays := fun a b c => (a,b,c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf000 : checkLeaf (rayAt [false, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00100 : checkLeaf (rayAt [false, false, true, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001010 : checkLeaf (rayAt [false, false, true, false, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101100 : checkLeaf (rayAt [false, false, true, false, true, true, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011010 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101101100 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011011010 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011011011 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, true, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101101110 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011011110 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011011111 : checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, true, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101110 : checkLeaf (rayAt [false, false, true, false, true, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001011110 : checkLeaf (rayAt [false, false, true, false, true, true, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101111100 : checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00101111101 : checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, false, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf0010111111 : checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00110 : checkLeaf (rayAt [false, false, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf001110 : checkLeaf (rayAt [false, false, true, true, true, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00111100 : checkLeaf (rayAt [false, false, true, true, true, true, false, false] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf00111101 : checkLeaf (rayAt [false, false, true, true, true, true, false, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf0011111 : checkLeaf (rayAt [false, false, true, true, true, true, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf01 : checkLeaf (rayAt [false, true] 0 standard) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem leaf1 : checkLeaf (rayAt [true] 0 standard) = true := by decide +kernel

theorem checked : checkTree certificate 0 standard = true := by
  simp only [certificate, checkTree, Bool.and_eq_true]
  change (((checkLeaf (rayAt [false, false, false] 0 standard) = true ∧ ((checkLeaf (rayAt [false, false, true, false, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, false, true, false] 0 standard) = true ∧ ((checkLeaf (rayAt [false, false, true, false, true, true, false, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, false, true, true, false, true, false] 0 standard) = true ∧ ((checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, true, false] 0 standard) = true ∧ checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, false, true, true] 0 standard) = true)) ∧ (checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, true, false] 0 standard) = true ∧ checkLeaf (rayAt [false, false, true, false, true, true, false, true, true, true, true, true] 0 standard) = true))))) ∧ (checkLeaf (rayAt [false, false, true, false, true, true, true, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, false, true, true, true, true, false] 0 standard) = true ∧ ((checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, false, false] 0 standard) = true ∧ checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, false, true] 0 standard) = true) ∧ checkLeaf (rayAt [false, false, true, false, true, true, true, true, true, true] 0 standard) = true)))))) ∧ (checkLeaf (rayAt [false, false, true, true, false] 0 standard) = true ∧ (checkLeaf (rayAt [false, false, true, true, true, false] 0 standard) = true ∧ ((checkLeaf (rayAt [false, false, true, true, true, true, false, false] 0 standard) = true ∧ checkLeaf (rayAt [false, false, true, true, true, true, false, true] 0 standard) = true) ∧ checkLeaf (rayAt [false, false, true, true, true, true, true] 0 standard) = true))))) ∧ checkLeaf (rayAt [false, true] 0 standard) = true) ∧ checkLeaf (rayAt [true] 0 standard) = true)
  exact ⟨⟨⟨leaf000, ⟨⟨leaf00100, ⟨leaf001010, ⟨⟨leaf00101100, ⟨leaf001011010, ⟨⟨leaf00101101100, ⟨leaf001011011010, leaf001011011011⟩⟩, ⟨leaf00101101110, ⟨leaf001011011110, leaf001011011111⟩⟩⟩⟩⟩, ⟨leaf00101110, ⟨leaf001011110, ⟨⟨leaf00101111100, leaf00101111101⟩, leaf0010111111⟩⟩⟩⟩⟩⟩, ⟨leaf00110, ⟨leaf001110, ⟨⟨leaf00111100, leaf00111101⟩, leaf0011111⟩⟩⟩⟩⟩, leaf01⟩, leaf1⟩

theorem strictBudget : (2159/1000 : ℚ)*(5/4)^2 = 2159/640 ∧ (2159/640 : ℚ) < (3/2)^3 := by norm_num

end ElevenTwenty.TightStarShift

#print axioms ElevenTwenty.TightStarShift.checked
#print axioms ElevenTwenty.TightStarShift.fastDigits_eq
