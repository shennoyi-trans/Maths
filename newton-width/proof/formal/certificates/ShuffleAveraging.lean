import certificates.DescriptionTail
import certificates.PascalInventory

namespace ElevenTwenty.ShuffleAveraging
open OuterDeviation PoolVariance Finset Real
open scoped Classical
variable {W S B : Type} [Fintype W] [Fintype S] [Fintype B]

/-- Keep each observed outer word at its actual representation multiplicity.
    Empty fibers contribute zero. The event can already include a union over inventories. -/
theorem fiber_law (observe : W → S → B) (good : W → B → Prop) (hit : W → S → Prop)
    (p : ℝ) (hp : 0≤p) (bound : ∀ w b,good w b →
      (Nat.card {s : S // observe w s=b ∧ hit w s}:ℝ)≤p*Nat.card {s : S // observe w s=b}) :
    chance (fun a : W × S => good a.1 (observe a.1 a.2) ∧ hit a.1 a.2)≤p := by
  classical
  by_cases empty : IsEmpty (W × S)
  · let _ := empty
    rw [chance_eq]; simpa using hp
  have space : Nonempty (W × S) := not_isEmpty_iff.mp empty
  let _ : Nonempty W := space.map Prod.fst
  let _ : Nonempty S := space.map Prod.snd
  let count (g : S → Prop) := Nat.card {s // g s}
  have raw (g : S → Prop) : (∑ s,mark (g s))=(count g:ℝ) := by
    rw [show count g=Fintype.card {s // g s} by exact Nat.card_eq_fintype_card]
    simp [mark,Fintype.card_subtype]
  have row (w : W) : (∑ s,mark (good w (observe w s) ∧ hit w s))≤p*(Fintype.card S:ℝ) := by
    have term (b : B) : (∑ s,mark (observe w s=b ∧ good w b ∧ hit w s))≤p*∑ s,mark (observe w s=b) := by
      by_cases t : good w b
      · simp only [t,true_and,raw,count]; exact bound w b t
      · simp only [t,false_and,and_false,mark,ite_false,sum_const_zero]
        apply mul_nonneg hp; apply sum_nonneg; intro i _; split <;> norm_num
    have h := sum_le_sum (s:=univ) (fun b _ => term b)
    rw [←mul_sum,sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun b s => mark (observe w s=b))] at h
    have eq (s : S) : (∑ b,mark (observe w s=b ∧ good w b ∧ hit w s))=mark (good w (observe w s) ∧ hit w s) := by
      rw [sum_eq_single (observe w s)]; · simp
      · intro j _ hj; simp [mark,Ne.symm hj]
      · simp
    have unique (s : S) : (∑ b,mark (observe w s=b))=1 := by simp [mark]
    simpa only [eq,unique,sum_const,card_univ,nsmul_eq_mul,mul_one] using h
  rw [chance_eq,Nat.card_eq_fintype_card,Fintype.sum_prod_type,div_le_iff₀ (by positivity)]
  have h := sum_le_sum (s:=univ) (fun w _ => row w)
  simpa only [Fintype.card_prod,Nat.cast_mul,sum_const,card_univ,nsmul_eq_mul,mul_left_comm] using h

/-- Take logs only in a positive-hit fiber. The zero-hit fiber satisfies the
    resulting probability estimate directly. All logarithms are natural. -/
theorem log_cubic {hits den orbit : ℕ} {mass cap loss e : ℝ}
    (mpos : 0<mass) (cpos : 0<cap) (lpos : 0<loss) (dpos : 0<den) (opos : 0<orbit)
    (cube : ((hits:ℝ)*mass)^3*(orbit:ℝ)^2≤loss*(cap*(den:ℝ))^3)
    (budget : log cap-log mass+log loss/3-2*log (orbit:ℝ)/3≤e) :
    (hits:ℝ)≤exp e*(den:ℝ) := by
  by_cases h : hits=0
  · subst hits; simp; positivity
  have a : (0:ℝ)<hits := by exact_mod_cast Nat.pos_of_ne_zero h
  have d : (0:ℝ)<den := by exact_mod_cast dpos
  have o : (0:ℝ)<orbit := by exact_mod_cast opos
  have l := log_le_log (by positivity) cube
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul a.ne' mpos.ne',
    log_mul lpos.ne' (by positivity),log_pow,log_mul cpos.ne' d.ne'] at l
  apply (log_le_log_iff a (mul_pos (exp_pos _) d)).mp
  rw [log_mul (exp_pos _).ne' d.ne',log_exp]; push_cast at l; linarith

end ElevenTwenty.ShuffleAveraging
#print axioms ElevenTwenty.ShuffleAveraging.fiber_law
#print axioms ElevenTwenty.ShuffleAveraging.log_cubic
