import certificates.SmallEntropy
import certificates.OrderedLayers
import Mathlib.Data.Fin.Tuple.Sort

namespace ElevenTwenty.InventoryEntropy
open Real OrderedLayers SmallEntropy MatchingPlateaux
open scoped Classical
set_option maxHeartbeats 800000

noncomputable def high (a y : ℝ) := y*log 2+log (3/2)/16+a*(y*log y)
noncomputable def contribution (a b v : ℝ) := small a b + high a (b+v)-high a b

theorem join (a : ℝ) : small a (1/48)=high a (1/48) := by
  have h : log (2/3) = log 2-log 3 := log_div (by norm_num) (by norm_num)
  have k : log (3/2) = log 3-log 2 := log_div (by norm_num) (by norm_num)
  unfold small high
  norm_num only [show (16:ℝ)*(1/48)=1/3 by norm_num,show (1:ℝ)-1/3=2/3 by norm_num,
    log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (3:ℝ)≠0),log_one,h,k]
  ring

private theorem mix {n : ℕ} (w v : Fin n → ℝ) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hw : ∀ j,0≤w j) (hv : ∀ j,0≤v j) (one : ∑ j,w j=1) :
    contribution a b (∑ j,w j*v j) ≤ ∑ j,w j*contribution a b (v j) := by
  have add (d : ℝ) : (∑ j,w j*(d+v j))=d+∑ j,w j*v j := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul]
  have h := Real.convexOn_mul_log.map_sum_le (t:=Finset.univ) (fun j _ => hw j) one
    (fun j _ => Set.mem_Ici.mpr (add_nonneg hb (hv j)))
  simp only [smul_eq_mul,add] at h
  let d := small a b+log (3/2)/16-high a b
  have e (v : ℝ) : contribution a b v=d+(b+v)*log 2+a*((b+v)*log (b+v)) := by
    unfold contribution d
    rw [high]
    ring
  simp_rw [e]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul]
  have split : (∑ j,w j*((b+v j)*log 2))=(b+∑ j,w j*v j)*log 2 := by
    simp only [← mul_assoc,← Finset.sum_mul,add]
  have scale : (∑ j,w j*(a*((b+v j)*log (b+v j))))=a*∑ j,w j*((b+v j)*log (b+v j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [split,scale]
  linarith only [mul_le_mul_of_nonneg_left h ha]

noncomputable def objective (err : Bool) (b v : Fin 16 → ℝ) :=
  (∑ i,contribution (alpha err) (b i) (v i)) -
    ((b 0+v 0)*log 2+log (3/2)/16) +
    (MatchingPlateaux.slope err*(1-(b 0+v 0))-fee err)*log 2

private theorem at_vertex (err : Bool) (b x : Fin 16 → ℝ) (j : Fin 16)
    (hb : ∀ i,0≤b i ∧ b i≤1/48) (full : ∀ i≤j,b i=1/48)
    (total : (∑ i,b i)+mass x=1) :
    objective err b (vertex x j)<0 := by
  classical
  let S := Finset.Iic j
  let C := Sᶜ
  let l : ℝ := j.val+1
  let p : ℝ := 1/48+mass x/l
  have sz : Fintype.card ↥C + j.val+1=16 := by
    rw [Fintype.card_coe,show C=Sᶜ from rfl,Finset.card_compl,Fin.card_Iic]
    norm_num only [Fintype.card_fin]
    omega
  have sums (f : Fin 16 → ℝ) (d : ℝ) (h : ∀ i≤j, f i=d) :
      (∑ i,f i)=l*d+∑ i : ↥C,f i := by
    rw [← Finset.sum_add_sum_compl S f,Finset.sum_coe_sort]
    congr 1
    calc
      _ = ∑ _i ∈ S,d := Finset.sum_congr rfl (fun i hi => h i (Finset.mem_Iic.mp hi))
      _ = _ := by simp [S,l,Fin.card_Iic]
  have mass' := sums b (1/48) full
  have lp : l*p+∑ i : ↥C,b i=1 := by
    have nz : l≠0 := by dsimp [l]; positivity
    change l*(1/48+mass x/l)+_=1
    rw [mul_add,mul_div_cancel₀ _ nz]
    linarith only [mass',total]
  have cert := flat j err (fun i : ↥C => b i) p sz (fun i => hb i) lp
  have sc := sums (fun i => contribution (alpha err) (b i) (vertex x j i)) (high (alpha err) p)
    (by intro i hi; simp only [contribution,full i hi,join,vertex,ite_eq_left hi,p,l]; ring)
  have outside (i : ↥C) : contribution (alpha err) (b i) (vertex x j i)=small (alpha err) (b i) := by
    have hi : ¬(i.val≤j) := fun le => (Finset.mem_compl.mp i.property) (Finset.mem_Iic.mpr le)
    simp [contribution,vertex,hi]
  simp_rw [outside] at sc
  have first : b 0+vertex x j 0=p := by simp [full 0 (Fin.zero_le _),vertex,p,l]
  unfold objective
  rw [sc,first]
  change top l _ _ _ p + _ < 0 at cert
  unfold high top at *
  linarith only [cert]

private theorem combine (err : Bool) (b x : Fin 16 → ℝ)
    (hb : ∀ i,0≤b i ∧ b i≤1/48) (hx : ∀ i,0≤x i) (ord : Antitone x)
    (cap : ∀ i,0<x i → b i=1/48) (total : (∑ i,b i)+mass x=1) (pos : 0<mass x) :
    objective err b x<0 := by
  let w := coeff x
  have nw (j : Fin 16) : 0≤w j :=
    div_nonneg (mul_nonneg (by positivity) (jump_nonneg x ord hx j)) pos.le
  have unity : ∑ j,w j=1 := normalized x pos
  have nv (j i : Fin 16) : 0≤vertex x j i := by unfold vertex; split <;> positivity
  have ha : 0≤alpha err := by cases err <;> norm_num [alpha]
  have bound (i : Fin 16) := mix w (fun j => vertex x j i) (alpha err) (b i) ha (hb i).1 nw
    (fun j => nv j i) unity
  simp only [w,reconstruct x pos] at bound
  have sumBound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_comm] at sumBound
  simp only [← Finset.mul_sum] at sumBound
  have affine (d c : ℝ) : (∑ j,w j*(d+c*vertex x j 0))=d+c*x 0 := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,unity,one_mul]
    simp_rw [mul_left_comm (w _) c]
    rw [← Finset.mul_sum,reconstruct x pos]
  let d := -(b 0*log 2+log (3/2)/16)+(MatchingPlateaux.slope err*(1-b 0)-fee err)*log 2
  let c := -(1+MatchingPlateaux.slope err)*log 2
  have obj (v : Fin 16 → ℝ) : objective err b v=
      (∑ i,contribution (alpha err) (b i) (v i))+(d+c*v 0) := by
    unfold objective d c
    ring
  have cmp : objective err b x≤∑ j,w j*objective err b (vertex x j) := by
    simp_rw [obj,mul_add]
    rw [Finset.sum_add_distrib]
    simp_rw [← mul_add]
    rw [affine]
    exact add_le_add_left sumBound _
  have good (j : Fin 16) (hp : 0<w j) : objective err b (vertex x j)<0 := by
    have g : 0<jump x j := by
      by_contra! neg
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (show 0≤(j.val:ℝ)+1 by positivity) neg) pos.le)) hp
    have non : 0≤extVal x (j.val+1) := by unfold extVal; split; exact hx _; rfl
    unfold jump at g
    exact at_vertex err b x j hb (fun i hi => cap i (lt_of_lt_of_le (by linarith : 0<x j) (ord hi))) total
  have weighted (j : Fin 16) : w j*objective err b (vertex x j)≤0 := by
    rcases (nw j).eq_or_lt with h|h
    · simp [← h]
    · exact (mul_neg_of_pos_of_neg h (good j h)).le
  have existsPos : ∃ j,0<w j := by
    by_contra! h
    have neg := Finset.sum_nonpos (s:=Finset.univ) (fun j _ => h j)
    linarith only [unity,neg]
  obtain ⟨j,hj⟩ := existsPos
  exact cmp.trans_lt (Finset.sum_neg' (fun j _ => weighted j)
    ⟨j,Finset.mem_univ _,mul_neg_of_pos_of_neg hj (good j hj)⟩)

noncomputable def gain (a t : ℝ) := if t≤1/48 then small a t else high a t

/-- Both entropy budgets on every decreasingly ordered probability vector, including ties. -/
theorem sorted (err : Bool) (p : Fin 16 → ℝ) (hp : ∀ i,0≤p i)
    (ord : Antitone p) (total : ∑ i,p i=1) :
    (∑ i,gain (alpha err) (p i)) - (p 0*log 2+log (3/2)/16) +
      (MatchingPlateaux.slope err*(1-p 0)-fee err)*log 2<0 := by
  let b (i : Fin 16) := min (p i) (1/48)
  let x (i : Fin 16) := p i-b i
  have hb (i : Fin 16) : 0≤b i ∧ b i≤1/48 := ⟨le_min (hp i) (by norm_num),min_le_right ..⟩
  have hx (i : Fin 16) : 0≤x i := sub_nonneg.mpr (min_le_left ..)
  have ordx : Antitone x := by
    intro i j hij
    dsimp [x,b]
    have le := ord hij
    grind
  have cap (i : Fin 16) : 0<x i → b i=1/48 := by dsimp [x,b]; grind
  have merge (i : Fin 16) : b i+x i=p i := by dsimp [x]; ring
  have mass' : (∑ i,b i)+mass x=1 := by
    simp only [mass,← Finset.sum_add_distrib,merge,total]
  have ub : (∑ i,b i) ≤ 16*(1/48:ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hb i).2)
  have res := combine err b x hb hx ordx cap mass' (by linarith only [mass',ub])
  have eq (i : Fin 16) : contribution (alpha err) (b i) (x i)=gain (alpha err) (p i) := by
    unfold contribution gain
    rw [merge]
    by_cases h : p i≤1/48
    · simp only [b,ite_eq_left h,min_eq_left h,add_sub_cancel_right]
    · simp only [b,ite_eq_right h,min_eq_right (le_of_not_ge h),join]; ring
  simpa only [objective,merge,eq] using res

noncomputable def entropy (p : Fin 16 → ℝ) := -(∑ i,p i*log (p i))/log 2
noncomputable def matchingGain (p : Fin 16 → ℝ) (o : Fin 16) :=
  (∑ i ∈ Finset.univ.erase o,gain 0 (p i))/log 2

/-- Both budgets in bits, on the original alphabet, for every choice of a mode. -/
theorem simplex (err : Bool) (p : Fin 16 → ℝ) (o : Fin 16) (hp : ∀ i,0≤p i)
    (modal : ∀ i,p i≤p o) (total : ∑ i,p i=1) :
    matchingGain p o < alpha err*entropy p - MatchingPlateaux.slope err*(1-p o)+fee err := by
  let s := Tuple.sort (fun i => -p i)
  have ord : Antitone (fun i => p (s i)) := by
    intro i j h
    have le := Tuple.monotone_sort (fun i => -p i) h
    exact neg_le_neg_iff.mp le
  have maxeq : p (s 0)=p o :=
    le_antisymm (modal _) (by simpa using ord (Fin.zero_le (s.symm o)))
  have cert := sorted err (fun i => p (s i)) (fun i => hp _) ord ((Equiv.sum_comp s p).trans total)
  rw [Equiv.sum_comp s (fun i => gain (alpha err) (p i)),maxeq] at cert
  have hi : (1/48:ℝ)<p o := by
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => modal i)
    simp only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    norm_num at bound
    linarith
  have e (i : Fin 16) : gain (alpha err) (p i)=gain 0 (p i)+alpha err*(p i*log (p i)) := by
    unfold gain
    split <;> simp only [small,high] <;> ring
  have oeq : gain 0 (p o)=p o*log 2+log (3/2)/16 := by
    simp only [gain,ite_eq_right (not_le.mpr hi),high,zero_mul,add_zero]
  simp_rw [e] at cert
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ o),oeq] at cert
  unfold matchingGain entropy
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply (div_lt_iff₀ logpos).mpr
  rw [add_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ logpos.ne']
  linarith only [cert]

end ElevenTwenty.InventoryEntropy
#print axioms ElevenTwenty.InventoryEntropy.join
#print axioms ElevenTwenty.InventoryEntropy.sorted
#print axioms ElevenTwenty.InventoryEntropy.simplex
