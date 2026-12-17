import certificates.PhysicalWalsh
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

namespace ElevenTwenty.WalshLanes
open PhysicalWalsh

def decode (a b c : Bool) : Fin 8 :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)
def read (j : Nat) (x : Planes) := decode (x.a.testBit j) (x.b.testBit j) (x.c.testBit j)

theorem read_plus (j : Nat) (x y : Planes) : read j (plus x y) = read j x + read j y := by
  have h : ∀ a b c d e f : Bool,
      decode (a ^^ d) ((b ^^ e) ^^ (a && d))
        (((c ^^ f) ^^ (b && e)) ^^ ((b ^^ e) && (a && d))) = decode a b c + decode d e f := by decide
  simpa only [read,plus,Nat.testBit_and,Nat.testBit_xor] using
    h (x.a.testBit j) (x.b.testBit j) (x.c.testBit j) (y.a.testBit j) (y.b.testBit j) (y.c.testBit j)

theorem read_neg (j : Nat) (x : Planes) : read j (neg x) = -read j x := by
  have h : ∀ a b c : Bool, decode a (b ^^ a) (c ^^ (a || b)) = -decode a b c := by decide
  simpa only [read,neg,Nat.testBit_or,Nat.testBit_xor] using h (x.a.testBit j) (x.b.testBit j) (x.c.testBit j)

theorem read_times (j : Nat) (x y : Planes) : read j (times x y) = read j x * read j y := by
  have h : ∀ a b c d e f : Bool, decode (a && d) ((a && e) ^^ (b && d))
      ((((c && d) ^^ (b && e)) ^^ (a && f)) ^^ ((a && e) && (b && d))) =
      decode a b c * decode d e f := by decide
  simpa only [read,times,Nat.testBit_and,Nat.testBit_xor] using
    h (x.a.testBit j) (x.b.testBit j) (x.c.testBit j) (y.a.testBit j) (y.b.testBit j) (y.c.testBit j)

private def stripes : Nat → Nat
  | 0 => 0
  | n+1 => 1 ||| (stripes n <<< 140)

private theorem stripe_bits (n k : Nat) :
    (stripes n).testBit k = decide (k < 140*n ∧ k % 140 = 0) := by
  induction n generalizing k with
  | zero => simp [stripes]
  | succ n ih =>
    rw [stripes,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    have one : (1:Nat).testBit k = decide (0=k) := by
      simpa only [Nat.pow_zero] using Nat.testBit_two_pow (n := 0) (m := k)
    rw [one]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega

set_option exponentiation.threshold 22000 in
private theorem column_mask : stripe = stripes 140 := by decide +kernel

/-- Lane 140i+j changes exactly the two prescribed ports, including the
singleton on the diagonal. -/
theorem flips_read (i j p : Fin 140) :
    (flips p).testBit (140*i.val+j.val) = decide (p=i ∨ p=j) := by
  simp only [flips,Nat.testBit_or,Nat.testBit_shiftLeft,column_mask,stripe_bits,
    Nat.testBit_two_pow_sub_one]
  have hi := i.isLt
  have hj := j.isLt
  have hp := p.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Fin.ext_iff]
  omega

theorem singly_read (j : Fin 141) (p : Fin 140) :
    read j ⟨2^p.val,lanes,0⟩ = if j.val=p.val then 3 else 2 := by
  simp only [read,lanes,Nat.testBit_two_pow_sub_one,j.isLt,decide_true,Nat.zero_testBit,
    Nat.testBit_two_pow]
  by_cases h : j.val=p.val <;> simp [h,eq_comm,decode]

theorem scalar_checks (m : Fin 16) :
    let a := baseSample 3 m
    let b := baseSample 7 m
    let c := baseSample 63 m
    a%32 = (if [4,8,14].contains m.val then 16 else 0) ∧ b=c ∧ (b+c)%64=(2*a)%64 := by
  have h := List.all_eq_true.mp all_masks m.val (List.mem_range.mpr m.isLt)
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩

deriving instance ReflBEq, LawfulBEq for Planes

theorem all_single_responses (high : Bool) (m : Fin 16) (i : Fin 141) :
    read i (singles high m) = 0 := by
  have h := List.all_eq_true.mp all_masks m.val (List.mem_range.mpr m.isLt)
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  cases high
  · rw [h.1.2]; simp [read,decode]
  · rw [h.2]; simp [read,decode]

end ElevenTwenty.WalshLanes
#print axioms ElevenTwenty.WalshLanes.read_plus
#print axioms ElevenTwenty.WalshLanes.read_neg
#print axioms ElevenTwenty.WalshLanes.read_times
#print axioms ElevenTwenty.WalshLanes.flips_read
#print axioms ElevenTwenty.WalshLanes.singly_read
#print axioms ElevenTwenty.WalshLanes.scalar_checks
#print axioms ElevenTwenty.WalshLanes.all_single_responses
