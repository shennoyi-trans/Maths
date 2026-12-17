import certificates.NewtonGram
import certificates.BinaryGaussian
import certificates.SignAverage

namespace ElevenTwenty.PacketNewton
open SignWick SignAverage BinaryGaussian

variable {P S : Type} [DecidableEq P] [CommRing S] {J d : ℕ}
  (key : (P × Fin J) ↪ Fin d)

private def coef (q : P) (n : ℕ) (j : Fin d) : S :=
  ∑ h : Fin J, if key (q,h)=j then (h.val.choose n : S) else 0

omit [DecidableEq P] in
private theorem weighted_sum (q : P) (n : ℕ) (f : Fin d → S) :
    (∑ j, coef key q n j * f j) = ∑ h : Fin J,(h.val.choose n : S)*f (key (q,h)) := by
  simp only [coef,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul,eq_comm]

private theorem at_slot (q q' : P) (n : ℕ) (h : Fin J) :
    coef (S:=S) key q n (key (q',h)) = if q=q' then (h.val.choose n : S) else 0 := by
  by_cases same : q=q' <;> simp [coef,Prod.ext_iff,same]

def binary (q : P) (n : ℕ) : Row d := coef key q n

theorem slot_entry (q q' : P) (n : ℕ) (h : Fin J) :
    binary key q n (key (q',h)) = if q=q' then (h.val.choose n : Bit) else 0 :=
  at_slot key q q' n h

def affine (q : P) (n : ℕ) : Affine d S :=
  (∑ h : Fin J,(h.val.choose n : S),fun j => -coef key q n j)

def twiceNewton (q : P) (n : ℕ) (x : Row d) : S :=
  2 * ∑ h : Fin J, (h.val.choose n : S) * (if x (key (q,h))=1 then 1 else 0)

omit [DecidableEq P] in
theorem actual (q : P) (n : ℕ) (x : Row d) :
    value (affine (S:=S) key q n) x=twiceNewton key q n x := by
  have bit (b : Bit) : (1:S)-(sign b : S) = 2*(if b=1 then 1 else 0) := by
    have cases : ∀ b : Bit,b=0 ∨ b=1 := by decide
    rcases cases b with rfl|rfl <;> simp [sign]
    ring
  simp only [value,affine,neg_mul,Finset.sum_neg_distrib]
  rw [weighted_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]
  unfold twiceNewton
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = (h.val.choose n : S)*(1-(sign (x (key (q,h))) : S)) := by ring
    _ = _ := by rw [bit]; ring

variable {F : Type} [Field F] (res : S →+* F) (embed : Bit →+* F)

omit [DecidableEq P] in
theorem entries (q : P) (n : ℕ) (j : Fin d) :
    res ((affine key q n).2 j)=embed (binary key q n j) := by
  have neg (a : Bit) : -a=a := by revert a; decide
  change res (-coef key q n j)=embed (coef key q n j)
  rw [← neg (coef (S:=Bit) key q n j),map_neg,map_neg]
  simp [coef,apply_ite]

include embed in
omit [DecidableEq P] in
theorem bias (e : ℕ) (length : J=2^e+2^e) (q : P) (n : ℕ) (short : n<2^e) :
    res ((affine key q n).1)=0 := by
  subst J
  change res (∑ h : Fin _,(h.val.choose n : S))=0
  have h := congrArg embed (NewtonGram.full_tile_bias e n short)
  rw [Fin.sum_univ_eq_sum_range (fun h => (h.choose n : S))]
  simpa using h

theorem orthogonal {b : ℕ} (p : Fin b → P) (n : Fin b → ℕ)
    (e : ℕ) (length : J=2^e+2^e) (short : ∀ i,n i<2^e) :
    gram (fun i => binary key (p i) (n i))=0 := by
  ext i j
  by_cases same : i=j
  · simp [gram,same]
  change (if i=j then 0 else ∑ h,coef key (p i) (n i) h * coef key (p j) (n j) h)=0
  simp only [same,ite_false]
  rw [weighted_sum]
  simp_rw [at_slot]
  by_cases pair : p j=p i
  · simp only [pair,ite_true]
    subst J
    rw [Fin.sum_univ_eq_sum_range (fun h => (h.choose (n i) : Bit)*(h.choose (n j) : Bit))]
    exact NewtonGram.full_tile_gram e _ _ (short i) (short j)
  · simp [pair]

end ElevenTwenty.PacketNewton
#print axioms ElevenTwenty.PacketNewton.actual
#print axioms ElevenTwenty.PacketNewton.entries
#print axioms ElevenTwenty.PacketNewton.bias
#print axioms ElevenTwenty.PacketNewton.orthogonal
