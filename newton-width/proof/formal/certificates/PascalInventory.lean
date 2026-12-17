import certificates.WeightedPascal
import certificates.InventoryTransport

namespace ElevenTwenty.PascalInventory
open InventoryTransport PacketSliceWords WeightedPascal
open scoped Classical

theorem product_same {D E C : Type} [Fintype D] [Fintype E] [Fintype C]
    {f : D → C} {g : E → C} (h : Same f g) (v : C → ℝ) :
    (∏ x,v (f x))=∏ y,v (g y) := by
  classical
  let b (c : C) : Fiber f c ≃ Fiber g c := Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using h c)
  let e := Equiv.ofFiberEquiv b
  have eq (i : D) : g (e i)=f i := Equiv.ofFiberEquiv_map b i
  simpa only [eq] using (Equiv.prod_comp e (fun y => v (g y)))

variable {P I C : Type} [Fintype P] [Fintype I] [Fintype C] {n : ℕ}
  (f : I → C) (u : I → Symbol) (g : P × Fin n → C)
  (q : P → Word n) (o : C → Symbol) (w : C → Symbol → ℝ)

def good (z : P × Fin n → Symbol) := ∀ p i, allowed (q p i) (mode (fun j => z (p,j)) i)

noncomputable def multiplier := ∏ i,w (f i) (u i)
noncomputable def capacity := ∏ p, ∏ i, cap (q p i) (o (g (p,i))) (w (g (p,i)))

private def pack : Words f u g ↪ (P → Word n) where
  toFun v p i := v.val (p,i)
  inj' _ _ eq := Subtype.ext (funext (fun ⟨p,i⟩ => congrFun (congrFun eq p) i))

/-- One inventory across the entire packet collection, with no independence assumption on its counts. -/
theorem count (accept : Finset (Words f u g))
    (valid : ∀ z ∈ accept, good q z.val)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y)
    (rest : ∀ c y,y≠o c → w c y≤1/2) :
    (accept.card:ℝ)*multiplier f u w≤capacity g q o w := by
  classical
  let W (p : P) (i : Fin n) := w (g (p,i))
  let wt (p : P) (z : Word n) := weight (q p) (W p) z
  let total (z : P → Word n) := ∏ p,wt p (z p)
  have nonneg (p : P) (z : Word n) : 0≤wt p z := by
    apply Finset.prod_nonneg
    intro i _
    unfold step
    split <;> first | apply pos | rfl
  have constant (z : Words f u g) (mem : z∈accept) :
      total (pack f u g z)=multiplier f u w := by
    calc
      _ = ∏ p, ∏ i,w (g (p,i)) (z.val (p,i)) := by
        apply Finset.prod_congr rfl
        intro p _
        apply Finset.prod_congr rfl
        intro i _
        exact ite_eq_left (valid z mem p i)
      _ = ∏ s : P × Fin n,w (g s) (z.val s) :=
        (Fintype.prod_prod_type (fun s : P × Fin n => w (g s) (z.val s))).symm
      _ = _ := (product_same z.property (fun a : C × Symbol => w a.1 a.2)).symm
  calc
    _ = ∑ z ∈ accept,total (pack f u g z) := by
      rw [Finset.sum_congr rfl constant]
      simp
    _ = ∑ z ∈ accept.map (pack f u g),total z := (Finset.sum_map ..).symm
    _ ≤ ∑ z,total z := Finset.sum_le_univ_sum_of_nonneg (fun z => Finset.prod_nonneg (fun p _ => nonneg p (z p)))
    _ = ∏ p, ∑ z,wt p z := (Fintype.prod_sum wt).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun z _ => nonneg p z))
      (fun p _ => packet n (q p) (fun i => o (g (p,i))) (W p)
        (fun i => modal _) (fun i => pos _) (fun i => rest _))

theorem witnesses {A : Type} [Fintype A] (candidates : A → I → Symbol)
    (accept : ∀ i,Finset (Words f (candidates i) g))
    (inv : ∀ i,Same (joint f (candidates i)) (joint f u))
    (valid : ∀ i z, z ∈ accept i → good q z.val)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y) (rest : ∀ c y,y≠o c → w c y≤1/2)
    (hits den : ℕ) (orbit : hits * Nat.card (Words f u g) ≤ (∑ i,(accept i).card)*den) :
    (hits:ℝ)*Nat.card (Words f u g)*multiplier f u w ≤
      Fintype.card A * capacity g q o w * den := by
  have budget (i : A) : ((accept i).card:ℝ)*multiplier f u w≤capacity g q o w := by
    have m : multiplier f (candidates i) w=multiplier f u w :=
      product_same (inv i) (fun j : C × Symbol => w j.1 j.2)
    rw [← m]
    exact count f (candidates i) g q o w (accept i) (valid i) modal pos rest
  have sum_le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => budget i)
  simp only [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum_le
  have ho : (hits:ℝ)*Nat.card (Words f u g) ≤ (∑ i,((accept i).card:ℝ))*den := by exact_mod_cast orbit
  have positive : 0≤multiplier f u w := Finset.prod_nonneg (fun i _ => pos _ _)
  calc
    _ ≤ ((∑ i,((accept i).card:ℝ))*den)*multiplier f u w := mul_le_mul_of_nonneg_right ho positive
    _ = ((∑ i,((accept i).card:ℝ))*multiplier f u w)*den := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sum_le (by positivity)

end ElevenTwenty.PascalInventory

namespace ElevenTwenty.PlacedMatching
open InventoryTransport PacketSliceWords WeightedPascal PascalInventory
open scoped Classical

variable {I P C A L : Type} [Fintype P]
  {n : ℕ} (f : I → C) (g : P × Fin n → C) (u : A → I → Symbol) (q : P → Word n)
  (seat : L → I ≃ P × Fin n)

noncomputable def accept (i : A) : Finset (Words f (u i) g) :=
  Finset.univ.filter (fun v => good q v.val)

def event (s : L) := (∀ z,g (seat s z)=f z) ∧ ∃ i,good q (u i ∘ (seat s).symm)

abbrev jointHits {L I J C S Y A : Type} (pool : I → C) (dst : J → C)
    (a : I → S) (b : J → S) (u : A → I → Y) (seats : L → I ≃ J)
    (words : ∀ i,Finset (Words (joint pool a) (u i) (joint dst b))) :=
  {s : L // ∃ i : A, ∃ v ∈ words i, ∀ z : I, (b (seats s z),v.val (seats s z))=(a z,u i z)}

section Conditional
variable {D E B R : Type} [Fintype D] [Fintype E] [Fintype B] [Fintype R] {m : ℕ} {S : Type}
  (pool : D → B) (dst : E × Fin m → B) (a : D → Symbol) (b : E × Fin m → Symbol)
  (u : R → D → Symbol) (refWord : D → Symbol) (seats : S → D ≃ E × Fin m)
  (words : ∀ i,Finset (Words (joint pool a) (u i) (joint dst b)))
  (o : B × Symbol → Symbol) (w : B × Symbol → Symbol → ℝ)

def actualMode (b : E × Fin m → Symbol) (p : E) := mode (fun i => b (p,i))
noncomputable def outerCount := Nat.card {s : S // ∀ i, b (seats s i)=a i}
def conclusion : Prop :=
  (Nat.card (jointHits pool dst a b u seats words):ℝ)*Nat.card (Words (joint pool a) refWord (joint dst b))*
      multiplier (joint pool a) refWord w ≤
    Fintype.card R * capacity (joint dst b) (actualMode b) o w * outerCount a b seats

theorem conditional (inv : ∀ i, Same (joint (joint pool a) (u i)) (joint (joint pool a) refWord))
    (valid : ∀ i v, v ∈ words i → good (actualMode b) v.val)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y) (rest : ∀ c y,y≠o c → w c y≤1/2)
    (orbit : Nat.card (jointHits pool dst a b u seats words)*Nat.card (Words (joint pool a) refWord (joint dst b)) ≤
      (∑ i,(words i).card)*outerCount a b seats) :
    conclusion pool dst a b u refWord seats words o w :=
  witnesses (joint pool a) refWord (joint dst b) (actualMode b) o w u words inv valid modal pos rest _ _ orbit

end Conditional

theorem accepted_iff (s : L) : event f g u q seat s ↔
    ∃ i, ∃ v ∈ accept f g u q i, ∀ z, g (seat s z)=f z ∧ v.val (seat s z)=u i z := by
  classical
  constructor
  · rintro ⟨placed,i,ok⟩
    let v := place f (u i) g (⟨seat s,placed⟩ : Transport f g)
    exact ⟨i,v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,
      fun z => ⟨placed z,congrArg (u i) ((seat s).symm_apply_apply z)⟩⟩
  · rintro ⟨i,v,mem,h⟩
    refine ⟨fun z => (h z).1,i,?_⟩
    have eq : u i ∘ (seat s).symm=v.val := funext (fun j => by
      simpa using (h ((seat s).symm j)).2.symm)
    rw [eq]
    exact (Finset.mem_filter.mp mem).2

section Actual
variable {D E B R S : Type} [Fintype D] [Fintype E] [Fintype B] [Fintype R] {m : ℕ}
  (pool : D → B) (dst : E × Fin m → B) (a : D → Symbol) (b : E × Fin m → Symbol)
  (candidates : R → D → Symbol) (refWord : D → Symbol) (seats : S → D ≃ E × Fin m)
  (o : B × Symbol → Symbol) (w : B × Symbol → Symbol → ℝ)

private noncomputable abbrev accepts := accept (joint pool a) (joint dst b) candidates (actualMode b)
def successful (s : S) := (∀ z,b (seats s z)=a z) ∧
  ∃ i,good (actualMode b) (candidates i ∘ (seats s).symm)
def probabilityBudget : Prop :=
  (Nat.card {s // successful a b candidates seats s}:ℝ)*
    Nat.card (Words (joint pool a) refWord (joint dst b))*multiplier (joint pool a) refWord w ≤
    Fintype.card R * capacity (joint dst b) (actualMode b) o w * outerCount a b seats

omit [Fintype B] in
theorem physical_event (keep : ∀ s z,dst (seats s z)=pool z)
    (bound : conclusion pool dst a b candidates refWord seats (accepts pool dst a b candidates) o w) :
    probabilityBudget pool dst a b candidates refWord seats o w := by
  classical
  let words := accepts pool dst a b candidates
  have eq (s : S) : successful a b candidates seats s ↔
      ∃ i, ∃ z ∈ words i, ∀ x,(b (seats s x),z.val (seats s x))=(a x,candidates i x) := by
    let f := joint pool a
    let g := joint dst b
    have joint_eq (z : D) : g (seats s z)=f z ↔ b (seats s z)=a z :=
      ⟨congrArg Prod.snd,fun h => Prod.ext (keep s z) h⟩
    have step := accepted_iff f g candidates (actualMode b) seats s
    unfold successful
    simp only [event,joint_eq] at step
    simpa only [Prod.mk.injEq] using step
  have size := Nat.card_congr (Equiv.subtypeEquivRight eq)
  change (Nat.card {s // successful a b candidates seats s}:ℝ)*_*_ ≤ _
  rw [size]
  exact bound

end Actual

/-- Clear the orbit denominator and eliminate the physical candidate count
    before logarithms. The integer counts may vanish. -/
theorem eliminate {a d hits den loss : ℕ} {mass cap : ℝ} (hm : 0≤mass) (hc : 0≤cap)
    (matching : (hits:ℝ)*d*mass≤a*cap*den) (cube : a^3≤loss*d) :
    ((hits:ℝ)*mass)^3*d^2≤loss*(cap*den)^3 := by
  by_cases zero : d=0
  · subst d; simp; positivity
  have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero zero
  have cubes := pow_le_pow_left₀ (show 0≤(hits:ℝ)*d*mass by positivity) matching 3
  have cc : (a:ℝ)^3≤(loss:ℝ)*d := by exact_mod_cast cube
  apply le_of_mul_le_mul_right ?_ dp
  calc
    _ = ((hits:ℝ)*d*mass)^3 := by ring
    _ ≤ ((a:ℝ)*cap*den)^3 := cubes
    _ = (a:ℝ)^3*(cap*den)^3 := by ring
    _ ≤ ((loss:ℝ)*d)*(cap*den)^3 := mul_le_mul_of_nonneg_right cc (by positivity)
    _ = _ := by ring

section Cubic
variable {D P C R S : Type} [Fintype D] [Fintype P] [Fintype R] {n : ℕ}
  (f : D → C) (g : P × Fin n → C) (a : D → Symbol) (b : P × Fin n → Symbol)
  (cand : R → D → Symbol) (refWord : D → Symbol) (seat : S → D ≃ P × Fin n)
  (o : C × Symbol → Symbol) (w : C × Symbol → Symbol → ℝ) (loss : ℕ)

def cubicBudget : Prop :=
  ((Nat.card {s // successful a b cand seat s}:ℝ)*multiplier (joint f a) refWord w)^3 *
      (Nat.card (Words (joint f a) refWord (joint g b)):ℝ)^2 ≤
    loss*(capacity (joint g b) (actualMode b) o w * outerCount a b seat)^3

theorem cubic (pos : ∀ c y,0≤w c y)
    (matching : probabilityBudget f g a b cand refWord seat o w)
    (cube : (Fintype.card R)^3 ≤ loss * Nat.card (Words (joint f a) refWord (joint g b))) :
    cubicBudget f g a b cand refWord seat o w loss := by
  apply eliminate (Finset.prod_nonneg (fun _ _ => pos _ _)) _ matching cube
  unfold capacity
  apply Finset.prod_nonneg
  intro p _
  apply Finset.prod_nonneg
  intro i _
  unfold cap
  split <;> first | exact zero_le_one | exact add_nonneg zero_le_one (pos _ _)

end Cubic

end ElevenTwenty.PlacedMatching
#print axioms ElevenTwenty.PascalInventory.product_same
#print axioms ElevenTwenty.PascalInventory.count
#print axioms ElevenTwenty.PascalInventory.witnesses
#print axioms ElevenTwenty.PlacedMatching.accepted_iff
#print axioms ElevenTwenty.PlacedMatching.conditional
#print axioms ElevenTwenty.PlacedMatching.physical_event
#print axioms ElevenTwenty.PlacedMatching.eliminate
#print axioms ElevenTwenty.PlacedMatching.cubic
