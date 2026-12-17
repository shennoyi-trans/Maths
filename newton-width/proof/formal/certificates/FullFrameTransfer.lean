import certificates.RoleLaw
import certificates.DescriptionTail

namespace ElevenTwenty.FullFrameTransfer
open OuterDeviation PoolVariance Finset Real
open scoped Classical
variable {V U : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) V]

/-- Includes zero and dependent samples in the original four-vector law. -/
theorem exact (a : V →ₗ[ZMod 2] U) :
    chance (fun x : Fin 4 → V => ∀ i,a (x i)=0)=
      exp (-(4*(Module.finrank (ZMod 2) a.range:ℝ))*log 2) := by
  let e : {x : Fin 4 → V // ∀ i,a (x i)=0} ≃ (Fin 4 → a.ker) :=
    {toFun := fun x i => ⟨x.val i,x.property i⟩
     invFun := fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  unfold chance
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fun,Nat.card_fin,
    Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=a.ker),Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V),Nat.card_zmod]
  let K := Module.finrank (ZMod 2) a.ker
  let R := Module.finrank (ZMod 2) a.range
  rw [←a.finrank_range_add_finrank_ker,pow_add,mul_pow]
  push_cast
  change ((2:ℝ)^K)^4/((2^R)^4*(2^K)^4)=exp (-(4*(R:ℝ))*log 2)
  have ne : ((2:ℝ)^K)^4≠0 := by positivity
  rw [div_mul_eq_div_div,div_right_comm,div_self ne,←pow_mul]
  rw [show -(4*(R:ℝ))*log 2= -(((R*4:ℕ):ℝ)*log 2) by push_cast; ring,
    exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div]

theorem layout {A S : Type} [Fintype A] [Fintype S] [Nonempty A] [Nonempty S]
    (p : A → S → Prop) (r : ℝ) (h : chance (fun z : A × S => p z.1 z.2)≤r) :
    ∃ s,chance (fun a => p a s)≤r := by
  by_contra! all
  have one (s : S) : r*(Fintype.card A:ℝ)<∑ a,mark (p a s) := by
    have small := all s
    rw [chance_eq,Nat.card_eq_fintype_card,lt_div_iff₀ (by positivity)] at small; exact small
  have total := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun s _ => one s)
  rw [chance_eq,Nat.card_eq_fintype_card,div_le_iff₀ (by positivity),Fintype.sum_prod_type,sum_comm,
    Fintype.card_prod,Nat.cast_mul] at h
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  linarith only [total,h]

end ElevenTwenty.FullFrameTransfer
#print axioms ElevenTwenty.FullFrameTransfer.exact
#print axioms ElevenTwenty.FullFrameTransfer.layout
