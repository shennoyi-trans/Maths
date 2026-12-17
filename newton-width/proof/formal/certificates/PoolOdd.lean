import certificates.PoolVariance

namespace ElevenTwenty.PoolOdd
open Finset
variable {Q : Type} [Fintype Q] [DecidableEq Q] [Zero Q]

/-- The coefficient saved at 0 pays for all incoming edges from the preceding role. -/
theorem edge (hq : Fintype.card Q=64) (f : Q → ℝ) (b : ℝ) :
    2*(∑ u,f u)*b ≤ 9*(∑ u,f u^2)-8*f 0^2+8*b^2 := by
  classical
  have localBound (u : Q) :
      2*f u*b ≤ 9*f u^2-(if u=0 then 8*f 0^2 else 0)+
        b^2/9+(if u=0 then 8*b^2/9 else 0) := by
    by_cases h : u=0
    · subst u; simp; nlinarith [sq_nonneg (f 0-b)]
    · simp only [ite_eq_right h]; nlinarith [sq_nonneg (9*f u-b)]
  have h := sum_le_sum (s:=univ) (fun u _ => localBound u)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_ite_eq',mem_univ,
    ite_true,sum_const,card_univ,hq,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith only [h]

theorem cross (hq : Fintype.card Q=64) (a b c : Q → ℝ) :
    2*((∑ u,a u)*b 0+(∑ u,b u)*c 0+(∑ u,c u)*a 0) ≤
    9*((∑ u,a u^2)+(∑ u,b u^2)+(∑ u,c u^2)) := by
  linarith only [edge hq a (b 0),edge hq b (c 0),edge hq c (a 0)]

abbrev Axes (Q : Type) := Q × Q × Q
def rot (s : Axes Q) : Axes Q := (s.2.1,s.2.2,s.1)
def turn : Axes Q ≃ Axes Q where
  toFun := rot
  invFun := fun s => rot (rot s)
  left_inv _ := rfl
  right_inv _ := rfl
def mark (a : Q → ℝ) (s : Axes Q) := if s.2.2=0 then a s.2.1 else 0

omit [DecidableEq Q] [Zero Q] in
private theorem cycle (f : Axes Q → ℝ) : (∑ s,f (rot s))=∑ s,f s :=
  Equiv.sum_comp turn f

private theorem diagonal (hq : Fintype.card Q=64) (a : Q → ℝ) :
    (∑ s : Axes Q,mark a s^2)=64*∑ u,a u^2 := by
  classical
  simp [Fintype.sum_prod_type,mark,ite_pow,hq]

private theorem pair (a b : Q → ℝ) :
    (∑ s : Axes Q,mark a s*mark b (rot s))=(∑ u,a u)*b 0 := by
  classical
  have slice (x : Q) : (∑ y : Q,∑ z : Q,mark a (x,y,z)*mark b (rot (x,y,z)))=
      if x=0 then (∑ y,a y)*b 0 else 0 := by
    by_cases h : x=0
    · subst x; simp [mark,rot,ite_mul,sum_mul]
    · simp [mark,rot,h]
  simp only [Fintype.sum_prod_type,slice,sum_ite_eq',mem_univ,ite_true]

/-- Sharp odd-sector bound for the shared physical orientation bit. -/
theorem marked (hq : Fintype.card Q=64) (a b c : Q → ℝ) :
    64*(∑ s : Axes Q,(mark a s+mark b (rot s)+mark c (rot (rot s)))^2) ≤
    73*∑ s : Axes Q,(mark a s^2+mark b (rot s)^2+mark c (rot (rot s))^2) := by
  have db := cycle (fun s => mark b s^2)
  have dc := (cycle (fun s => mark c (rot s)^2)).trans (cycle (fun s => mark c s^2))
  have bc := cycle (fun s => mark b s*mark c (rot s))
  have ca := (cycle (fun s => mark c (rot s)*mark a (rot (rot s)))).trans
    (cycle (fun s => mark c s*mark a (rot s)))
  have expand (x y z : ℝ) : (x+y+z)^2=x^2+y^2+z^2+2*(x*y+y*z+z*x) := by ring
  simp only [expand,sum_add_distrib,← mul_sum]
  change (∑ s : Axes Q,mark c (rot (rot s))*mark a s)=_ at ca
  simp only [db,dc,bc,ca,diagonal hq,pair]
  linarith only [cross hq a b c]

end ElevenTwenty.PoolOdd
#print axioms ElevenTwenty.PoolOdd.edge
#print axioms ElevenTwenty.PoolOdd.cross
#print axioms ElevenTwenty.PoolOdd.marked
