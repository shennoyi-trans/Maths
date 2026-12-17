import certificates.WeightedPascal
import certificates.AffineSlotCap
import certificates.MarkedAffine

namespace ElevenTwenty.CorrectedPacket
open WeightedPascal PacketSliceWords NewtonIncidenceRank Finset
open scoped Classical

private def extend {n : ℕ} (w : Word n) (z : Symbol) : Word (n+1) := Fin.snoc w z
private theorem past {n : ℕ} (w : Word n) (z : Symbol) (i : Fin n) :
    mode (extend w z) i.castSucc=mode w i := by
  ext h; unfold mode Matrix.mulVec dotProduct pascal
  rw [Fin.sum_univ_castSucc]; simp [extend,Nat.choose_eq_zero_of_lt i.isLt]
private theorem fresh {n : ℕ} (w : Word n) (z : Symbol) :
    mode (extend w z) (Fin.last n)=mode (extend w 0) (Fin.last n)+z := by
  ext h; unfold mode Matrix.mulVec dotProduct pascal; simp [Fin.sum_univ_castSucc,extend]

/-- Each corrected table uses the same physical input as the outer Pascal word. -/
theorem packet (n : ℕ) (F : Fin n → Symbol → Symbol) (weight : Symbol → Symbol → ℕ)
    (cap : Fin n → ℕ) (localCap : ∀ i b c,(∑ s,weight (b+s) (c+F i s))≤cap i) :
    (∑ x : Word n,∏ i,weight (mode x i) (mode (fun j => F j (x j)) i))≤∏ i,cap i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let tail := Fin.last n
    let prev (i : Fin n) := F i.castSucc
    let applyF (x : Word n) : Word n := fun i => prev i (x i)
    let before (x : Word n) := ∏ i,weight (mode x i) (mode (applyF x) i)
    let e := Fin.snocEquiv (n:=n) (fun _ => Symbol)
    have mapF (x : Word n) (s : Symbol) :
        (fun i => F i (extend x s i))=extend (applyF x) (F tail s) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [extend,tail,applyF,prev]
    have split (x : Word n) (s : Symbol) :
        (∏ i,weight (mode (extend x s) i) (mode (fun j => F j (extend x s j)) i))=
          before x * weight (mode (extend x 0) tail+s) (mode (extend (applyF x) 0) tail+F tail s) := by
      rw [mapF,Fin.prod_univ_castSucc]
      simp only [past,before,tail]
      rw [fresh x s,fresh (applyF x) (F (Fin.last n) s)]
    rw [←Equiv.sum_comp e (fun x : Word (n+1) => ∏ i,weight (mode x i) (mode (fun j => F j (x j)) i)),
      Fintype.sum_prod_type,sum_comm,Fin.prod_univ_castSucc]
    change (∑ x : Word n,∑ s,∏ i,weight (mode (extend x s) i) (mode (fun j => F j (extend x s j)) i))≤_
    simp_rw [split,←mul_sum]
    calc
      _ ≤ ∑ x,before x*cap tail := sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (localCap tail _ _))
      _ ≤ _ := by rw [←sum_mul]; exact Nat.mul_le_mul_right _ (ih prev (fun i => cap i.castSucc) (fun i => localCap _))

noncomputable def mistakes (F : Symbol → Symbol) (A : Symbol →+ Symbol) (c : Symbol) :=
  univ.filter (fun s => F s≠A s+c)

private theorem back (b q : Symbol) : b+(b+q)=q := by rw [←add_assoc,ZModModule.add_self,zero_add]

private theorem translate (B : Finset Symbol) (b : Symbol) :
    (univ.filter (fun q => b+q∈B)).card=B.card := by
  classical
  apply card_bij (fun q _ => b+q)
  · intro q hq; exact (mem_filter.mp hq).2
  · intro x _ y _ eq; exact add_left_cancel eq
  · intro y hy; exact ⟨b+y,mem_filter.mpr ⟨mem_univ _,(back b y).symm ▸ hy⟩,back b y⟩

noncomputable def ordinary (q y : Symbol) : ℕ := if allowed q y then 1 else 0
theorem ordinary_slot (F : Symbol → Symbol) (A : Symbol →+ Symbol) (c e b v : Symbol)
    (nonzero : A≠0) (nonid : A≠AddMonoidHom.id _) :
    (∑ s,ordinary (b+s) (v+(F s+e)))≤9+(mistakes F A c).card := by
  classical
  let B := mistakes F A c
  let off := v+(A b+c+e)
  let ok := univ.filter (fun q => allowed q (A q+off))
  have good (q : Symbol) (hq : b+q∉B) : v+(F (b+q)+e)=A q+off := by
    have eq : F (b+q)=A (b+q)+c := by simpa [B,mistakes] using hq
    rw [eq,map_add]; dsimp [off]; ac_rfl
  let bad := univ.filter (fun q => b+q∈B)
  have cover (q : Symbol) : ordinary q (v+(F (b+q)+e))≤
      (if q∈ok then 1 else 0)+(if q∈bad then 1 else 0) := by
    by_cases h : b+q∈B
    · simp only [ordinary,bad,mem_filter,mem_univ,true_and,h,ite_true]; split_ifs <;> decide
    · simp [ordinary,good q h,ok,bad,h]
  have reindex := Equiv.sum_comp (Equiv.addLeft b) (fun q => ordinary q (v+(F (b+q)+e)))
  change (∑ s,ordinary (b+s) (v+(F (b+(b+s))+e)))=_ at reindex
  simp only [back] at reindex
  rw [reindex]
  have count := sum_le_sum (s:=univ) (fun q _ => cover q)
  simp only [sum_add_distrib] at count
  have hcap : ok.card≤9 := by
    have eq : ok=univ.filter (fun q => A q+off=0 ∨ A q+off=q) := by
      apply Finset.ext
      intro q
      constructor
      · intro h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · intro h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    rw [eq]; exact AffineSlotCap.four_bits A nonzero nonid off
  have hbad : bad.card=B.card := translate B b
  simpa [hbad] using count.trans (show (∑ q,if q∈ok then 1 else 0)+(∑ q,if q∈bad then 1 else 0) ≤ 9+B.card by simpa [hbad] using Nat.add_le_add_right hcap B.card)

def marked (comp : Bool) (q y : Symbol) := MarkedAffine.score q (if comp then y+q else y)

theorem marked_slot (F : Symbol → Symbol) (comp : Bool) (c e b v : Symbol) :
    let A : Symbol →+ Symbol := if comp then AddMonoidHom.id _ else 0
    7*(∑ s,marked comp (b+s) (v+(F s+e)))≤112+22*(mistakes F A c).card := by
  intro A
  let B := mistakes F A c
  let bad := univ.filter (fun q => b+q∈B)
  let y (q : Symbol) := v+(F (b+q)+e)
  let out (q : Symbol) := if comp then y q+q else y q
  let anchor := if comp then v+(b+c+e) else v+(c+e)
  have good (q : Symbol) (h : q∉bad) : out q=anchor := by
    have ok : b+q∉B := by simpa [bad] using h
    have eq : F (b+q)=A (b+q)+c := by simpa [B,mistakes] using ok
    dsimp only [out,y,anchor]; rw [eq]
    cases comp
    · simp [A]
    · simp only [A,ite_true,AddMonoidHom.id_apply]
      have cancel : v+(b+q+c+e)+q = v+(b+c+e)+(q+q) := by ac_rfl
      rw [cancel,ZModModule.add_self,add_zero]
  have cap := MarkedAffine.slot (Q:=Symbol) (by simp [Symbol,ZMod.card]) bad anchor out good
  have e' := Equiv.sum_comp (Equiv.addLeft b) (fun q => marked comp q (v+(F (b+q)+e)))
  change (∑ s,marked comp (b+s) (v+(F (b+(b+s))+e)))=_ at e'
  simp only [back] at e'
  rw [e']
  have hb : bad.card=B.card := translate B b
  rw [hb] at cap
  simpa only [marked,out,y,B] using cap

theorem ordinary_packet (n : ℕ) (F : Fin n → Symbol → Symbol) (e c : Word n)
    (A : Symbol →+ Symbol) (nonzero : A≠0) (nonid : A≠AddMonoidHom.id _) :
    (∑ x : Word n,∏ i,ordinary (mode x i) (mode (fun j => F j (x j)+e j) i)) ≤
      ∏ i,(9+(mistakes (F i) A (c i)).card) :=
  CorrectedPacket.packet n (fun i x => F i x+e i) ordinary (fun i => 9+(mistakes (F i) A (c i)).card)
    (fun i b v => ordinary_slot (F i) A (c i) (e i) b v nonzero nonid)

theorem marked_packet (n : ℕ) (F : Fin n → Symbol → Symbol) (e c : Word n) (comp : Bool) :
    let A : Symbol →+ Symbol := if comp then AddMonoidHom.id _ else 0
    7^n*(∑ x : Word n,∏ i,marked comp (mode x i) (mode (fun j => F j (x j)+e j) i)) ≤
      ∏ i,(112+22*(mistakes (F i) A (c i)).card) := by
  intro A
  have step (i : Fin n) (b v : Symbol) := marked_slot (F i) comp (c i) (e i) b v
  have h := packet n (fun j x => F j x+e j) (fun q y => 7*marked comp q y) _
    (fun i b v => by rw [←mul_sum]; exact step i b v)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←mul_sum] using h

end ElevenTwenty.CorrectedPacket
#print axioms ElevenTwenty.CorrectedPacket.packet
#print axioms ElevenTwenty.CorrectedPacket.ordinary_slot
#print axioms ElevenTwenty.CorrectedPacket.marked_slot
#print axioms ElevenTwenty.CorrectedPacket.ordinary_packet
#print axioms ElevenTwenty.CorrectedPacket.marked_packet
