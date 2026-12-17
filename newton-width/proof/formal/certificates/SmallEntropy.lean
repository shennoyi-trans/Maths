import certificates.MatchingPlateaux
import Mathlib.Analysis.Convex.Jensen

namespace ElevenTwenty.SmallEntropy
open Real EntropyPlateau MatchingPlateaux
open scoped Classical
set_option maxHeartbeats 800000

noncomputable def small (a t : ℝ) := -t*log (16*t)-(1/16-t)*log (1-16*t)+a*t*log t

private theorem expanded (a t : ℝ) :
    small a t = (1-a)*negMulLog t + (1/16)*negMulLog (1-16*t)-log 16*t := by
  by_cases z : t=0
  · simp [small,z,negMulLog_def]
  simp only [small,negMulLog_def,log_mul (by norm_num : (16:ℝ)≠0) z]
  ring

/-- Averaging the small coordinates can only increase their contribution. -/
theorem equalize {I : Type} [Fintype I] (x : I → ℝ) (a t : ℝ) (ha : a≤1)
    (point : ∀ i,0≤x i ∧ x i≤1/48) (sum_eq : (∑ i,x i)=Fintype.card I*t) :
    (∑ i,small a (x i)) ≤ Fintype.card I*small a t := by
  classical
  by_cases z : Fintype.card I=0
  · let _ := Fintype.card_eq_zero_iff.mp z
    simp
  let N : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N]; exact_mod_cast Nat.pos_of_ne_zero z
  have avg (v : I → ℝ) (y : ℝ) (pos : ∀ i,0≤v i) (tot : (∑ i,v i)=N*y) :
      (∑ i,negMulLog (v i)) ≤ N*negMulLog y := by
    have unity : (∑ _ : I,N⁻¹) = 1 := by simp [N, z]
    have h := Real.concaveOn_negMulLog.le_map_sum (s:=Set.Ici 0) (t:=Finset.univ)
      (fun _ _ => inv_nonneg.mpr hN.le) unity (fun i _ => Set.mem_Ici.mpr (pos i))
    simp only [smul_eq_mul,← Finset.mul_sum,tot,inv_mul_cancel_left₀ hN.ne'] at h
    have m := mul_le_mul_of_nonneg_left h hN.le
    simpa only [mul_inv_cancel_left₀ hN.ne'] using m
  have low := avg x t (fun i => (point i).1) sum_eq
  have comp : (∑ i, (1-16*x i)) = N*(1-16*t) := by
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,sum_eq,N]
    ring
  have high := avg (fun i => 1-16*x i) (1-16*t) (fun i => by linarith [(point i).2]) comp
  simp_rw [expanded]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum,sum_eq]
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr ha),high]

noncomputable def top (l alpha slope fee p : ℝ) :=
  ((l-1)*p+slope*(1-p)-fee)*log 2+(l-1)/16*log (3/2)+alpha*l*p*log p

/-- All nonmodal coordinates outside the large plateau can vary independently. -/
theorem flat {I : Type} [Fintype I] (i : Fin 16) (err : Bool) (x : I → ℝ) (p : ℝ)
    (size : Fintype.card I+i.val+1=16) (point : ∀ j,0≤x j ∧ x j≤1/48)
    (mass : (i.val+1:ℝ)*p + ∑ j,x j=1) :
    top (i.val+1) (alpha err) (slope err) (fee err) p + ∑ j,small (alpha err) (x j)<0 := by
  let l : ℝ := i.val+1
  let n : ℝ := Fintype.card I
  let t := (∑ j,x j)/n
  have ns : n=16-l := by
    have hs : (Fintype.card I:ℝ)+i.val+1=16 := by exact_mod_cast size
    dsimp [n,l]
    linarith
  have nn : 0≤n := Nat.cast_nonneg _
  have st : (∑ j,x j)=n*t := by
    by_cases z : Fintype.card I=0
    · let _ := Fintype.card_eq_zero_iff.mp z
      simp [n,t]
    · dsimp [t,n]; field_simp
  have tpos : 0≤t := div_nonneg (Finset.sum_nonneg (fun j _ => (point j).1)) nn
  have thi : t≤1/48 := by
    by_cases z : n=0
    · simp [t,z]
    · apply (div_le_iff₀ (lt_of_le_of_ne nn (Ne.symm z))).mpr
      simpa [n,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (point j).2)
  have ps : p=(1-n*t)/l := by
    apply (eq_div_iff (by dsimp [l]; positivity)).mpr
    change l*p+_=1 at mass
    linarith only [mass,st]
  have pool := equalize x (alpha err) t (by cases err <;> norm_num [alpha]) point st
  have cert := MatchingPlateaux.all i err t tpos thi
  dsimp only at cert
  push_cast at cert
  change line l (16-l) _ _ _ t t<0 at cert
  rw [← ns] at cert
  have eq : top l (alpha err) (slope err) (fee err) p + n*small (alpha err) t =
      line l n (alpha err) (slope err) (fee err) t t := by
    unfold top small line
    rw [← ps]
    have lp : l*p=1-n*t := by change l*p+_=1 at mass; linarith only [mass,st]
    rw [← lp]
    ring
  exact (add_le_add_right pool _).trans_lt (eq.trans_lt cert)

end ElevenTwenty.SmallEntropy
#print axioms ElevenTwenty.SmallEntropy.equalize
#print axioms ElevenTwenty.SmallEntropy.flat
