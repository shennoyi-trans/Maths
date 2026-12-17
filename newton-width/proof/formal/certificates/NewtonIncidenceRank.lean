import certificates.TorusIncidenceRank
import certificates.NewtonWindow
import Mathlib.LinearAlgebra.Matrix.Block

namespace ElevenTwenty.NewtonIncidenceRank
open PhysicalResidue PacketColumns MatchedAssignments LeftPackets SignWick NewtonWindow TorusAdjacency
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def pascal (n : ℕ) : Matrix (Fin n) (Fin n) SignWick.Bit := fun i j => i.val.choose j.val

theorem unit_det (n : ℕ) : (pascal n).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [pascal]
  · intro i j h
    change i.val<j.val at h
    simp [pascal,Nat.choose_eq_zero_of_lt h]

private def side (V : Type) : Gadget V ≃ V ⊕ V where
  toFun g := if g.1 then .inr g.2 else .inl g.2
  invFun := Sum.elim (fun v => (false,v)) (fun v => (true,v))
  left_inv := by rintro ⟨(_|_),v⟩ <;> rfl
  right_inv := by rintro (v|v) <;> rfl

private noncomputable def enumV (x y : ℕ) := (Fintype.equivFin (Gadget (Location x y))).symm.trans (side _)

variable {x y : ℕ} {Q : Type} {k t : ℕ}
variable (seat : Seats (Gadget (Location x y)) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t)
  (T : Finset Q) (full : ∀ q∈T,pure seat q)
  (cover : ∀ v r,(seat (leftPort v r)).1∈T)
  {n : ℕ} (order : Fin n ≃ Fin (K k) × T)

noncomputable def slots : (Fin 3 × (Location x y)) ≃ Fin (K k) × T :=
  (Equiv.prodComm ..).trans ((coreSeats seat T full cover).trans (Equiv.prodComm ..))

noncomputable def physical := PhysicalMoment.crossing (vertexRows seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full)
  (modeRows seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full (fun i => (order i).2) (fun i => (order i).1))

private theorem origin_actual (g : Gadget (Location x y)) (r : Fin 3) :
    (edgeAt (TorusWindow.matching (TorusWindow.shifts x y)) g r).1=origin (TorusWindow.shifts x y) (side (Location x y) g) r := by
  rcases g with ⟨(_|_),v⟩ <;> simp [edgeAt,TorusWindow.matching,side,origin,sub_eq_add_neg]

private theorem multiply_entry {G U D J : Type} [Fintype G] [DecidableEq G] [Fintype D]
    (o : U → Fin 3 → G) (ids : (Fin 3 × G) ≃ D) (B : Matrix D J SignWick.Bit) (u : U) (j : J) :
    (∑ s : D,(if (ids.symm s).2=o u (ids.symm s).1 then (1:SignWick.Bit) else 0)*B s j)=
      ∑ r : Fin 3,B (ids (r,o u r)) j := by
  rw [← ids.sum_comp (fun s => (if (ids.symm s).2=o u (ids.symm s).1 then (1:SignWick.Bit) else 0)*B s j),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp [ite_mul]

private theorem block_value (v : Location x y) (r : Fin 3) (j : Fin n) :
    Matrix.blockDiagonal (fun _ : T => pascal (K k)) (slots seat T full cover (r,v)) (order j) =
      if (order j).2=⟨(seat (leftPort v r)).1,cover v r⟩ then
        ((seat (leftPort v r)).2.val.choose (order j).1.val : SignWick.Bit) else 0 := by
  let tile : T := ⟨(seat (leftPort v r)).1,cover v r⟩
  let value : SignWick.Bit := (seat (leftPort v r)).2.val.choose (order j).1.val
  change (if tile=(order j).2 then value else 0)=(if (order j).2=tile then value else 0)
  by_cases eq : tile=(order j).2
  · simp only [eq,ite_true]
  · simp only [eq,Ne.symm eq,ite_false]

theorem factorization :
    physical seat w fits T full order =
      (((TorusIncidenceRank.edges x y).submatrix (enumV x y) (slots seat T full cover).symm *
        Matrix.blockDiagonal (fun _ : T => pascal (K k))).submatrix (Equiv.refl _) order) := by
  apply Matrix.ext
  intro i j
  apply (crossing_entry seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full
    (fun u => (order u).2) (fun u => (order u).1) cover i j).trans
  apply Eq.trans _ (multiply_entry (origin (TorusWindow.shifts x y)) (slots seat T full cover)
    (Matrix.blockDiagonal (fun _ : T => pascal (K k))) (enumV x y i) (order j)).symm
  apply Finset.sum_congr rfl
  intro r _
  rw [block_value]
  exact congrArg (fun v : Location x y => if (order j).2=⟨(seat (leftPort v r)).1,cover v r⟩
     then ((seat (leftPort v r)).2.val.choose (order j).1.val : SignWick.Bit) else 0)
     (origin_actual ((Fintype.equivFin (Gadget (Location x y))).symm i) r)

include cover in
theorem rank :
    (physical seat w fits T full order).rank+1=Fintype.card (Gadget (Location x y)) := by
  rw [factorization seat w fits T full cover order]
  rw [Matrix.rank_submatrix _ (Equiv.refl _) order,Matrix.rank_mul_eq_left_of_det_ne_zero]
  · rw [Matrix.rank_submatrix]
    exact (TorusIncidenceRank.rank x y).trans (Fintype.card_congr (side (Location x y))).symm
  · simp [Matrix.det_blockDiagonal,unit_det]

include cover in
/-- Pass from connectivity of the installed columns to the crossing
    block of the same effective matrix that occurs in the moment formula. -/
theorem effective {l r : ℕ} (left : Fin l → Fin n) (right : Fin r → Fin n) :
    let S := physical seat w fits T full order
    let H := (BinaryGaussian.gram (vertexRows seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full))⁻¹
    (S.submatrix id left).rank+(S.submatrix id right).rank-S.rank ≤
      ((S.transpose*H*S).submatrix left right).rank+1 := by
  intro S H
  apply CrossPairing.cut_connectivity_le_cross_rank_add_one S H _ (rank seat w fits T full cover order)
  have hd : (BinaryGaussian.gram (vertexRows seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full)).det ≠ 0 :=
    TorusWindow.dyadic_det seat w _ _
  have hd' := Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr hd)
  intro vanish
  change (BinaryGaussian.gram (vertexRows seat w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full))⁻¹.det=0 at vanish
  rw [vanish,zero_mul] at hd'
  exact zero_ne_one hd'

end ElevenTwenty.NewtonIncidenceRank
#print axioms ElevenTwenty.NewtonIncidenceRank.unit_det
#print axioms ElevenTwenty.NewtonIncidenceRank.factorization
#print axioms ElevenTwenty.NewtonIncidenceRank.rank
#print axioms ElevenTwenty.NewtonIncidenceRank.effective
