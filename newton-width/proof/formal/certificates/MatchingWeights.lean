import certificates.InventoryEntropy
import certificates.WeightedPascal

namespace ElevenTwenty.MatchingWeights
open Real InventoryEntropy MatchingPlateaux PacketSliceWords WeightedPascal
open scoped Classical

noncomputable def nonmodal (t : ℝ) := if t≤1/48 then 16*t/(1-16*t) else 1/2
noncomputable def table (p : Symbol → ℝ) (o y : Symbol) := if y=o then 1 else nonmodal (p y)

theorem bounds (t : ℝ) (h : 0≤t) : 0≤nonmodal t ∧ nonmodal t≤1/2 := by
  unfold nonmodal
  split
  next le =>
    have pos : 0<1-16*t := by linarith
    exact ⟨div_nonneg (by positivity) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩
  next => norm_num

theorem support (t : ℝ) (h : 0<t) : 0<nonmodal t := by
  unfold nonmodal
  split
  next le => exact div_pos (by positivity) (by linarith)
  next => norm_num

theorem charge (t : ℝ) :
    log (1+nonmodal t)/16-t*log (nonmodal t)=gain 0 t := by
  unfold nonmodal gain
  split
  next h =>
    by_cases z : t=0
    · simp [z,SmallEntropy.small]
    have pos : 0<1-16*t := by linarith
    have inv : 1+16*t/(1-16*t)=(1-16*t)⁻¹ := by field_simp; ring
    rw [inv,log_inv,log_div (mul_ne_zero (by norm_num) z) pos.ne']
    unfold SmallEntropy.small
    ring
  next =>
    rw [show (1:ℝ)+1/2=3/2 by norm_num,log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),log_one]
    unfold high
    ring

private theorem slots (p : Symbol → ℝ) (o : Symbol) :
    (∑ q, log (cap q o (table p o))) =
      ∑ y, if y=o then 0 else log (1+nonmodal (p y)) := by
  let e : Symbol ≃ Symbol := Equiv.addLeft o
  let f (y : Symbol) := if y=o then 0 else log (1+nonmodal (p y))
  have eq (q : Symbol) : log (cap q o (table p o))=f (e q) := by
    change _=f (o+q)
    by_cases z : q=0
    · simp [cap,f,z]
    · have ne : o+q≠o := by simpa using z
      simp only [cap,ite_eq_right z,table,ite_eq_right ne,f]
  simp_rw [eq]
  exact Equiv.sum_comp e f

/-- Logarithmic cost of the actual Pascal cap, including zero-frequency symbols. -/
theorem cell (err : Bool) (p : Symbol → ℝ) (o : Symbol) (hp : ∀ i,0≤p i)
    (modal : ∀ i,p i≤p o) (total : ∑ i,p i=1) :
    ((∑ q,log (cap q o (table p o)))/16 - ∑ y,p y*log (table p o y))/log 2 <
      alpha err*(-(∑ y,p y*log (p y))/log 2)-slope err*(1-p o)+fee err := by
  classical
  have card : Fintype.card Symbol=16 := by
    change Fintype.card (Fin 4 → ZMod 2)=16
    simp
  let e : Symbol ≃ Fin 16 := Fintype.equivFinOfCardEq card
  let v (i : Fin 16) := p (e.symm i)
  have mh (i : Fin 16) : v i≤v (e o) := by simpa [v] using modal (e.symm i)
  have cert := simplex err v (e o) (fun i => hp _) mh ((Equiv.sum_comp e.symm p).trans total)
  unfold matchingGain entropy at cert
  have fixsum (f : ℝ → ℝ) : (∑ i,f (v i))=∑ y,f (p y) := Equiv.sum_comp e.symm (fun y => f (p y))
  have vo : v (e o)=p o := by simp [v]
  have sub := Finset.sum_erase_add (s:=Finset.univ) (fun i => gain 0 (v i)) (Finset.mem_univ (e o))
  rw [fixsum (fun x => gain 0 x),vo] at sub
  rw [fixsum (fun x => x*log x),vo] at cert
  rw [slots,Finset.sum_div,← Finset.sum_sub_distrib]
  have cost (y : Symbol) :
      (if y=o then 0 else log (1+nonmodal (p y)))/16-p y*log (table p o y)=
        if y=o then 0 else gain 0 (p y) := by
    by_cases eq : y=o
    · simp [eq,table]
    · simp only [table,ite_eq_right eq,charge]
  simp_rw [cost]
  have erase : (∑ y,if y=o then (0:ℝ) else gain 0 (p y))=
      ∑ y ∈ Finset.univ.erase o,gain 0 (p y) := by
    let f (y : Symbol) := if y=o then (0:ℝ) else gain 0 (p y)
    have e := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ o)
    have z : f o=0 := by simp [f]
    rw [z,add_zero] at e
    exact e.symm.trans (Finset.sum_congr rfl (fun i hi =>
      show f i=gain 0 (p i) from ite_eq_right ((Finset.mem_erase.mp hi).1)))
  have so := Finset.sum_erase_add (s:=Finset.univ) (fun y => gain 0 (p y)) (Finset.mem_univ o)
  rw [erase,show (∑ y ∈ Finset.univ.erase o,gain 0 (p y))=
      ∑ i ∈ Finset.univ.erase (e o),gain 0 (v i) by linarith only [so,sub]]
  exact cert

end ElevenTwenty.MatchingWeights
#print axioms ElevenTwenty.MatchingWeights.bounds
#print axioms ElevenTwenty.MatchingWeights.support
#print axioms ElevenTwenty.MatchingWeights.charge
#print axioms ElevenTwenty.MatchingWeights.cell
