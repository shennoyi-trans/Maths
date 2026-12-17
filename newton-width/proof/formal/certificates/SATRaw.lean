import certificates.SATMasked

namespace ElevenTwenty.SATRaw
open SATRows SATMasked PhysicalWalsh WalshEliminate SignWick

abbrev Gate := Fin blocks.length
def block (i : Gate) := blocks[i]
abbrev width (c : Bool) : Block → ℕ
  | .clause _ lits => lits.length
  | .wire .. => if c then 1 else 0
abbrev total (c : Bool) : ℕ := if c then 68 else 46
def idNat (s : Block) (j : ℕ) :=
  match s with | .clause start _ => start+j | .wire e _ _ => e
def decode (j : ℕ) : ℕ × ℕ :=
  if j<36 then (j/3,j%3)
  else if j<46 then (12+(j-36)/2,(j-36)%2)
  else (17+(j-46),0)

abbrev Position (c : Bool) := Σ i : Gate, Fin (width c (block i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem indices : ∀ (c : Bool) (i : Gate) (j : Fin (width c (block i))),
    idNat (block i) j < total c ∧ decode (idNat (block i) j)=(i.val,j.val) := by decide +kernel

def index (c : Bool) (i : Gate) (j : Fin (width c (block i))) : Fin (total c) :=
  ⟨_,(indices c i j).1⟩

set_option maxRecDepth 50000 in
private theorem totals (c : Bool) : (∑ i : Gate,width c (block i))=total c := by
  cases c <;> decide +kernel

noncomputable def coordinates (c : Bool) : Position c ≃ Fin (total c) :=
  Equiv.ofBijective (fun x => index c x.1 x.2) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨i,j⟩ ⟨i',j'⟩ same
    have h := congrArg (fun x : Fin (total c) => decode x.val) same
    change decode (idNat (block i) j) = decode (idNat (block i') j') at h
    rw [(indices c i j).2,(indices c i' j').2] at h
    have hi : i=i' := Fin.ext (congrArg Prod.fst h)
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h)),by
    simpa only [Position,Fintype.card_sigma,Fintype.card_fin] using totals c⟩)

noncomputable def bits (c : Bool) :
    (Fin (total c) → Bool) ≃ ((i : Gate) → Fin (width c (block i)) → Bool) :=
  ((coordinates c).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun (i : Gate) (_ : Fin (width c (block i))) => Bool))

theorem bits_read (c : Bool) (x : Fin (total c) → Bool) (i : Gate) (j) :
    bits c x i j=x (index c i j) := rfl

variable {S : Type} [CommRing S]

def openCell (f : ℕ → Bool → Bool → S) (s : Block) (word : ℕ) :
    (Fin (width true s) → Bool) → (Fin (width false s) → Bool) → S :=
  match s with
  | .wire e _ _ => fun (c : Fin 1 → Bool) _ => pair f e (word.testBit 0) (word.testBit 1) (c 0)
  | .clause start lits => fun (c y : Fin lits.length → Bool) => if y=bad lits then 0 else
      ∏ i : Fin lits.length,pair f (start+i) (y i) (word.testBit i) (c i)

theorem close_cell (f : ℕ → Bool → Bool → S) (s : Block) (word : ℕ) :
    (∑ c,∑ y,openCell f s word c y)=cell f s word := by
  classical
  cases s with
  | clause start lits =>
    simp only [openCell,cell,width]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y=bad lits <;> simp [h]
  | wire e l r =>
    change (∑ c : Fin 1 → Bool,∑ _ : Fin 0 → Bool, pair f e (word.testBit 0) (word.testBit 1) (c 0))=_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_zero,one_nsmul]
    exact (Equiv.funUnique (Fin 1) Bool).sum_comp (fun b => pair f e (word.testBit 0) (word.testBit 1) b)

private theorem independent {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {U : I → Type} [∀ i,Fintype (U i)] (e : T ≃ ∀ i,U i) (v : ∀ i,U i → S) :
    (∑ x : T, ∏ i,v i (e x i))=∏ i,∑ y,v i y :=
  (e.sum_comp (fun a => ∏ i,v i (a i))).trans (Fintype.prod_sum v).symm

theorem inside_raw (f : ℕ → Bool → Bool → S) (a : Assignment) :
    (∑ core : Fin 68 → Bool, ∑ clauseBits : Fin 46 → Bool, ∏ i : Gate,
      openCell f (block i) (encode (scope (block i)) a)
        (fun j => core (index true i j)) (fun j => clauseBits (index false i j))) =
      (blocks.map fun s => cell f s (encode (scope s) a)).prod := by
  classical
  let F (i : Gate) := openCell f (block i) (encode (scope (block i)) a)
  have inn (c : Fin 68 → Bool) : (∑ y : Fin 46 → Bool, ∏ i : Gate,F i (bits true c i) (bits false y i)) =
      ∏ i,∑ y,F i (bits true c i) y :=
    independent (bits false) (fun i y => F i (bits true c i) y)
  change (∑ c : Fin 68 → Bool, ∑ y : Fin 46 → Bool, ∏ i : Gate,F i (bits true c i) (bits false y i))=_
  simp_rw [inn]
  calc
    _ = ∏ i : Gate,∑ c,∑ y,F i c y := independent (bits true) (fun i c => ∑ y,F i c y)
    _ = _ := by
      simp_rw [F,close_cell]
      rw [← List.prod_ofFn]
      apply congrArg List.prod
      exact (List.map_ofFn (f:=block) (g:=fun s => cell f s (encode (scope s) a))).symm.trans
        (congrArg _ (List.ofFn_getElem (xs:=blocks)))

theorem raw_table (f : ℕ → Bool → Bool → S) (z : Row 4) :
    table f z = ∑ states : Fin order.length → Bool, ∑ core : Fin 68 → Bool,
      ∑ clauseBits : Fin 46 → Bool,
        let a := fill order states (fun _ => false)
        (∏ i : Gate, openCell f (block i) (encode (scope (block i)) a)
          (fun j => core (index true i j)) (fun j => clauseBits (index false i j))) *
        ∏ i : Fin 4, f (136+i.val) (a (BoundaryFourier.endpoint i)) (decide (z i=1)) := by
  unfold table
  apply Finset.sum_congr rfl
  intro state _
  dsimp only
  simp_rw [← Finset.sum_mul,inside_raw]

def gateWeight (allow : Fin 68 → Bool → Bool) (edge : ℕ) (b : Bool) : S :=
  if h : edge<68 then if allow ⟨edge,h⟩ b then 1 else 0 else 1

def restrictCore (allow : Fin 68 → Bool → Bool) (f : ℕ → Bool → Bool → S)
    (p : ℕ) (y b : Bool) := if keep allow p b then f p y b else 0

private theorem pair_restriction (allow : Fin 68 → Bool → Bool) (f : ℕ → Bool → Bool → S)
    (edge : ℕ) (y z b : Bool) :
    pair (restrictCore allow f) edge y z b=gateWeight allow edge b * pair f edge y z b := by
  by_cases h : edge<68
  · let i : Fin 68 := ⟨edge,h⟩
    have H := keep_pair allow i b
    change keep allow (2*edge) b=allow i b ∧ keep allow (2*edge+1) b=true at H
    cases e : allow i b <;> simp [pair,restrictCore,H.1,H.2,e,gateWeight,h,i] at *
  · simp [pair,restrictCore,keep,gateWeight,h,show ¬2*edge<136 by omega,
      show ¬2*edge+1<136 by omega]

private theorem open_restriction (allow : Fin 68 → Bool → Bool) (f : ℕ → Bool → Bool → S)
    (s : Block) (word : ℕ) (b : Fin (width true s) → Bool) (y : Fin (width false s) → Bool) :
    openCell (restrictCore allow f) s word b y =
      (∏ j : Fin (width true s),gateWeight allow (idNat s j) (b j))*openCell f s word b y := by
  cases s with
  | clause start lits =>
    by_cases h : y=bad lits <;> simp [openCell,h,idNat,width,pair_restriction,Finset.prod_mul_distrib] at *
  | wire e l r =>
    simpa [openCell,width,idNat,Fin.prod_univ_one] using
      pair_restriction allow f e (word.testBit 0) (word.testBit 1) (b (0 : Fin 1))

private theorem all_weights (allow : Fin 68 → Bool → Bool) (b : Fin 68 → Bool) :
    (∏ i : Gate, ∏ j : Fin (width true (block i)), gateWeight (S:=S) allow
        (idNat (block i) j) (b (index true i j))) =
      ∏ e, (if allow e (b e) then (1:S) else 0) := by
  rw [← Fintype.prod_sigma']
  calc
    _ = ∏ a : Position true,(if allow (coordinates true a) (b (coordinates true a)) then (1:S) else 0) := by
      apply Finset.prod_congr rfl
      intro x _
      obtain ⟨i,j⟩ := x
      have lt : idNat (block i) j<68 := (indices true i j).1
      unfold gateWeight
      rw [dite_eq_left lt]
      rfl
    _ = _ := (coordinates true).prod_comp (fun e => if allow e (b e) then (1:S) else 0)

/-- Exact row integrand with one original bit per matched internal column.
    Each selected core indicator is pulled into the 68-bit assignment,
    before any row or internal column is summed. -/
def rawAt (f : ℕ → Bool → Bool → S) (z : Row 4) (states : Fin order.length → Bool)
    (core : Fin 68 → Bool) (clauseBits : Fin 46 → Bool) :=
  let a := fill order states (fun _ => false)
  (∏ i : Gate,openCell f (block i) (encode (scope (block i)) a)
    (fun j => core (index true i j)) (fun j => clauseBits (index false i j))) *
    ∏ i : Fin 4,f (136+i.val) (a (BoundaryFourier.endpoint i)) (decide (z i=1))

theorem restrict_raw (allow : Fin 68 → Bool → Bool) (f : ℕ → Bool → Bool → S) (z : Row 4) :
    table (restrictCore allow f) z = ∑ states,∑ core,∑ clauseBits,
      (∏ e,if allow e (core e) then (1:S) else 0)*rawAt f z states core clauseBits := by
  rw [raw_table]
  apply Finset.sum_congr rfl
  intro state _
  apply Finset.sum_congr rfl
  intro core _
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [rawAt]
  simp_rw [open_restriction]
  rw [Finset.prod_mul_distrib,all_weights,mul_assoc]
  have boundary (i : Fin 4) (v b : Bool) : restrictCore allow f (136+i.val) v b =
      f (136+i.val) v b := by simp [restrictCore,keep]
  simp_rw [boundary]

end ElevenTwenty.SATRaw
#print axioms ElevenTwenty.SATRaw.coordinates
#print axioms ElevenTwenty.SATRaw.bits_read
#print axioms ElevenTwenty.SATRaw.close_cell
#print axioms ElevenTwenty.SATRaw.inside_raw
#print axioms ElevenTwenty.SATRaw.raw_table
#print axioms ElevenTwenty.SATRaw.restrict_raw
