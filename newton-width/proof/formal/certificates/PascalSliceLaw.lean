import certificates.NewtonIncidenceRank

namespace ElevenTwenty.PascalSliceLaw
open TorusAdjacency NewtonIncidenceRank
open scoped Classical

abbrev Slots (r h : ℕ) := Fin (2^r * (2*h))
abbrev Word (h : ℕ) := Fin h → Bit

def selected (r h : ℕ) (i : Fin h) : Slots r h :=
  ⟨2^r*(2*i.val+1),Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩
def companion (r h : ℕ) (i : Fin h) : Slots r h :=
  ⟨2^r*(2*i.val),Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩

theorem companion_block (r h : ℕ) :
    (pascal (2^r*(2*h))).submatrix (selected r h) (companion r h) = pascal h := by
  ext i j
  change (((2^r*(2*i.val+1)).choose (2^r*(2*j.val)) : ℕ) : Bit) = _
  have eq := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p:=2) (k:=r) (a:=2*i.val+1) (b:=2*j.val))
  apply eq.trans
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
  have low := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*i.val+1) (k:=2*j.val)
  simpa [show (2*i.val+1)%2=1 by omega,show (2*j.val)%2=0 by omega,
    show (2*i.val+1)/2=i.val by omega,show (2*j.val)/2=j.val by omega] using low

private def injectAt {h N : ℕ} (pos : Fin h → Fin N) (v : Word h) : Word N :=
  ∑ i, Pi.single (pos i) (v i)

private theorem distinct (r h : ℕ) (i j : Fin h) : selected r h i ≠ companion r h j := by
  intro e
  have hi := Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity) (congrArg Fin.val e)
  change 2*i.val+1=2*j.val at hi
  omega

private theorem read_selected (r h : ℕ) (u v : Word h) (i : Fin h) :
    (injectAt (selected r h) u + injectAt (companion r h) v) (selected r h i)=u i := by
  have inj (j : Fin h) : selected r h i = selected r h j ↔ i=j := by
    constructor
    · intro e
      have hi := Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity) (congrArg Fin.val e)
      apply Fin.ext
      change 2*i.val+1=2*j.val+1 at hi
      omega
    · exact congrArg _
  simp [injectAt,Finset.sum_apply,Pi.single_apply,inj,distinct]

private theorem read_companion (r h : ℕ) (u v : Word h) (i : Fin h) :
    (injectAt (selected r h) u + injectAt (companion r h) v) (companion r h i)=v i := by
  have inj (j : Fin h) : companion r h i = companion r h j ↔ i=j := by
    constructor
    · intro e
      have hi := Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity) (congrArg Fin.val e)
      apply Fin.ext
      change 2*i.val=2*j.val at hi
      omega
    · exact congrArg _
  have dis (j : Fin h) := Ne.symm (distinct r h j i)
  simp [injectAt,Finset.sum_apply,Pi.single_apply,inj,dis]

private theorem modes {N h : ℕ} (M : Matrix (Fin N) (Fin N) Bit)
    (s c : Fin h → Fin N) (v : Word h) :
    (fun i => M.mulVec (injectAt c v) (s i)) = (M.submatrix s c).mulVec v := by
  funext i
  unfold injectAt
  rw [Matrix.mulVec_sum]
  simp only [Finset.sum_apply,Matrix.mulVec_single]
  rfl

def packet (r h : ℕ) (base : Slots r h → Bit) (uv : Word h × Word h) :=
  base + (injectAt (selected r h) uv.1 + injectAt (companion r h) uv.2)

abbrev SliceFiber (r h : ℕ) (base : Slots r h → Bit) :=
  {w : Slots r h → Bit // ∀ i, (∀ j, i ≠ selected r h j) → (∀ j, i ≠ companion r h j) → w i=base i}

private theorem outside (r h : ℕ) (base : Slots r h → Bit) (uv : Word h × Word h)
    (i : Slots r h) (hs : ∀ j, i ≠ selected r h j) (hc : ∀ j, i ≠ companion r h j) :
    packet r h base uv i=base i := by
  simp [packet,injectAt,Finset.sum_apply,hs,hc]

private theorem at_selected (r h : ℕ) (base : Slots r h → Bit) (uv : Word h × Word h) (i : Fin h) :
    packet r h base uv (selected r h i)=base (selected r h i)+uv.1 i :=
  congrArg (base (selected r h i)+·) (read_selected r h uv.1 uv.2 i)

private theorem at_companion (r h : ℕ) (base : Slots r h → Bit) (uv : Word h × Word h) (i : Fin h) :
    packet r h base uv (companion r h i)=base (companion r h i)+uv.2 i :=
  congrArg (base (companion r h i)+·) (read_companion r h uv.1 uv.2 i)

private def coordinates (r h : ℕ) (base : Slots r h → Bit) : (Word h × Word h) ≃ SliceFiber r h base where
  toFun uv := ⟨packet r h base uv,outside r h base uv⟩
  invFun w := (fun i => w.val (selected r h i)-base (selected r h i),
               fun i => w.val (companion r h i)-base (companion r h i))
  left_inv uv := by
    apply Prod.ext <;> funext i
    · exact (congrArg (· - base (selected r h i)) (at_selected r h base uv i)).trans (add_sub_cancel_left _ _)
    · exact (congrArg (· - base (companion r h i)) (at_companion r h base uv i)).trans (add_sub_cancel_left _ _)
  right_inv w := by
    classical
    apply Subtype.ext
    funext i
    by_cases hs : ∃ j, i=selected r h j
    · obtain ⟨j,rfl⟩ := hs
      change packet r h base _ (selected r h j)=w.val (selected r h j)
      rw [at_selected]
      exact (add_comm _ _).trans (sub_add_cancel _ _)
    by_cases hc : ∃ j, i=companion r h j
    · obtain ⟨j,rfl⟩ := hc
      change packet r h base _ (companion r h j)=w.val (companion r h j)
      rw [at_companion]
      exact (add_comm _ _).trans (sub_add_cancel _ _)
    exact (outside r h base _ i (not_exists.mp hs) (not_exists.mp hc)).trans
      (w.property i (not_exists.mp hs) (not_exists.mp hc)).symm

def observe (r h : ℕ) (base : Slots r h → Bit) (uv : Word h × Word h) : Word h × Word h :=
  (fun i => packet r h base uv (selected r h i),
   fun i => (pascal (2^r*(2*h))).mulVec (packet r h base uv) (selected r h i))

/-- For every fixed background, the independent selected and companion bits
    parameterize every joint selected input/output word exactly once. -/
theorem bijective (r h : ℕ) (base : Slots r h → Bit) : Function.Bijective (observe r h base) := by
  apply Function.Injective.bijective_of_finite
  rintro ⟨u,v⟩ ⟨u',v'⟩ eq
  have first := congrArg Prod.fst eq
  have hu : u=u' := by
    funext i
    have e := congrFun first i
    change base (selected r h i)+(injectAt (selected r h) u+injectAt (companion r h) v) (selected r h i) =
      base (selected r h i)+(injectAt (selected r h) u'+injectAt (companion r h) v') (selected r h i) at e
    rwa [read_selected,read_selected,add_right_inj] at e
  subst u'
  have second := congrArg Prod.snd eq
  have hv : (pascal h).mulVec v=(pascal h).mulVec v' := by
    funext i
    have me (w : Word h) := congrFun (modes (pascal (2^r*(2*h))) (selected r h) (companion r h) w) i
    rw [companion_block] at me
    simpa only [observe,packet,Matrix.mulVec_add,Pi.add_apply,me,add_right_inj] using congrFun second i
  exact Prod.ext rfl ((Matrix.mulVec_injective_of_det_ne_zero (by rw [unit_det]; exact one_ne_zero)) hv)

theorem conditional_pairs (r h : ℕ) (base : Slots r h → Bit) :
    Function.Bijective (fun w : SliceFiber r h base =>
      ((fun i => w.val (selected r h i)),
       fun i => (pascal (2^r*(2*h))).mulVec w.val (selected r h i))) := by
  have eq : (fun w : SliceFiber r h base =>
      ((fun i => w.val (selected r h i)),fun i => (pascal (2^r*(2*h))).mulVec w.val (selected r h i))) ∘
      (coordinates r h base) = observe r h base := rfl
  rw [← Function.Bijective.of_comp_iff _ (coordinates r h base).bijective,eq]
  exact bijective r h base

theorem dyadic_length {k r : ℕ} (hr : r<k) :
    2^r * (2 * 2^(k-r-1)) = 2^k := by
  rw [← pow_succ',← pow_add]
  congr 1
  omega

theorem four_pairs (r h : ℕ) (base : Fin 4 → Slots r h → Bit) :
    Function.Bijective (fun w : (j : Fin 4) → SliceFiber r h (base j) => fun j =>
      ((fun i => (w j).val (selected r h i)),
       fun i => (pascal (2^r*(2*h))).mulVec (w j).val (selected r h i))) :=
  (Equiv.piCongrRight (fun j => Equiv.ofBijective _ (conditional_pairs r h (base j)))).bijective

end ElevenTwenty.PascalSliceLaw
#print axioms ElevenTwenty.PascalSliceLaw.companion_block
#print axioms ElevenTwenty.PascalSliceLaw.bijective
#print axioms ElevenTwenty.PascalSliceLaw.conditional_pairs
#print axioms ElevenTwenty.PascalSliceLaw.dyadic_length
#print axioms ElevenTwenty.PascalSliceLaw.four_pairs
