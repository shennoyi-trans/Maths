import certificates.TorusWindow
import certificates.CrossPairing
import Mathlib.Algebra.CharP.Two

namespace ElevenTwenty.TorusIncidenceRank
open TorusAdjacency
open scoped Classical

def edges (x y : ℕ) : Matrix (Location x y ⊕ Location x y) (Fin 3 × Location x y) Bit :=
  incident (TorusWindow.shifts x y)

private theorem evaluate {x y : ℕ} (w : Location x y ⊕ Location x y → Bit)
    (r : Fin 3) (z : Location x y) :
    ((edges x y).transpose.mulVec w) (r,z)=w (.inl z)+w (.inr (z+TorusWindow.shifts x y r)) := by
  change (∑ v,incident (TorusWindow.shifts x y) v (r,z)*w v)=_
  simp [Fintype.sum_sum_type,incident,origin,eq_sub_iff_add_eq,ite_mul]
  rw [Finset.sum_eq_single z]
  · simp
  · intro v _ ne
    simp [Ne.symm ne]
  · simp

private theorem cyclic {n : ℕ} [NeZero n] (g : ZMod n → Bit)
    (step : ∀ z,g (z+1)=g z) (z : ZMod n) : g z=g 0 := by
  have iter (i : ℕ) : g (i : ZMod n)=g 0 := by
    induction i with
    | zero => simp
    | succ i prev => simpa only [Nat.cast_succ] using (step (i : ZMod n)).trans prev
  simpa using iter z.val

theorem null {x y : ℕ} (w : Location x y ⊕ Location x y → Bit) :
    (edges x y).transpose.mulVec w=0 ↔ ∀ i,w i=w (.inl 0) := by
  constructor
  · intro zero
    have matchEq (r : Fin 3) (z : Location x y) : w (.inl z)=w (.inr (z+TorusWindow.shifts x y r)) := by
      have h := congrFun zero (r,z)
      rw [evaluate] at h
      exact CharTwo.add_eq_zero.mp h
    have join (z : Location x y) : w (.inl z)=w (.inr z) := by simpa [TorusWindow.shifts] using matchEq 0 z
    have left (z : Location x y) : w (.inl z)=w (.inl 0) := by
      rcases z with ⟨a,b⟩
      have sx (a' : ZMod (2^x)) : w (.inl (a'+1,b))=w (.inl (a',b)) := by
        exact (join _).trans (by simpa [TorusWindow.shifts] using (matchEq 2 (a',b)).symm)
      have sy (b' : ZMod (2^y)) : w (.inl (0,b'+1))=w (.inl (0,b')) := by
        exact (join _).trans (by simpa [TorusWindow.shifts] using (matchEq 1 (0,b')).symm)
      exact (cyclic (fun j => w (.inl (j,b))) sx a).trans (cyclic (fun j => w (.inl (0,j))) sy b)
    rintro (z|z)
    · exact left z
    · exact (join z).symm.trans (left z)
  · intro eq
    funext i
    rcases i with ⟨r,z⟩
    rw [evaluate,eq (.inl z),eq (.inr _)]
    exact CharTwo.add_self_eq_zero _

private def kernelEquiv (x y : ℕ) : (edges x y).transpose.mulVecLin.ker ≃ₗ[Bit] Bit where
  toFun w := w.val (.inl 0)
  invFun b := ⟨fun _ => b,(null _).mpr (fun _ => rfl)⟩
  left_inv w := Subtype.ext (funext (fun i => ((null _).mp w.property i).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank (x y : ℕ) :
    (edges x y).rank+1=Fintype.card (Location x y ⊕ Location x y) := by
  have dim := (edges x y).transpose.mulVecLin.finrank_range_add_finrank_ker
  have ker := (kernelEquiv x y).finrank_eq
  rw [Module.finrank_self] at ker
  rw [← Matrix.rank_transpose]
  simpa only [Matrix.rank,ker,Module.finrank_pi] using dim

end ElevenTwenty.TorusIncidenceRank
#print axioms ElevenTwenty.TorusIncidenceRank.null
#print axioms ElevenTwenty.TorusIncidenceRank.rank
