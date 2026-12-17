import certificates.DirectWindow
import certificates.TorusAdjacency

namespace ElevenTwenty.TorusWindow
open scoped Classical
open PacketColumns MatchedAssignments ColumnMarginal RetainedFiber SignWick PhysicalResidue
  CoreCharacters BinaryGaussian

private def side (V : Type) : Gadget V ≃ V ⊕ V where
  toFun g := if g.1 then .inr g.2 else .inl g.2
  invFun := Sum.elim (fun v => (false,v)) (fun v => (true,v))
  left_inv := by rintro ⟨(_|_),v⟩ <;> rfl
  right_inv := by rintro (v|v) <;> rfl

variable {V Q : Type} [Fintype V] [DecidableEq V] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (D : Finset (Exterior V (Free (t:=t) seat w))) (kept : ∀ e : Edge V,Sum.inl e ∈ D)

private noncomputable def edgeIndex : Edge V ↪ Fin D.card where
  toFun e := orderD D ⟨.inl e,kept e⟩
  inj' _ _ h := Sum.inl.inj (congrArg Subtype.val ((orderD D).injective h))

private theorem unit_dot {d : ℕ} (i : Fin d) (v : Row d) :
    (∑ j, unitBit i j * v j) = v i := by simp [unitBit, ite_mul]

private theorem dot_ports {d : ℕ} (p : CubicGadget.Ports d) (v : Row d) :
    (∑ j,CubicGadget.incidence p j * v j) = v p.a + v p.b + v p.c := by
  simp only [CubicGadget.incidence,CubicGadget.mask,Pi.add_apply,add_mul,Finset.sum_add_distrib,unit_dot]

omit [DecidableEq V] in
theorem crossing_row (M : Fin 3 → Equiv.Perm V) {b : ℕ} (A : Fin b → Row D.card)
    (i : Fin (Fintype.card (Gadget V))) (j : Fin b) :
    PhysicalMoment.crossing (fun l => CubicGadget.incidence (ports (graphPorts seat w M D kept l))) A i j =
    ∑ r : Fin 3, A j (orderD D ⟨.inl (edgeAt M ((Fintype.equivFin (Gadget V)).symm i) r),kept _⟩) := by
  change (∑ h,CubicGadget.incidence _ h * A j h)=_
  rw [dot_ports,Fin.sum_univ_three]
  rfl

omit [Fintype V] in
private theorem unit_at {d : ℕ} (key : Edge V ↪ Fin d) (v w : V) (i j : Fin 3) :
    unitBit (key (v,i)) (key (w,j)) = if j=i ∧ w=v then 1 else 0 := by
  simp [unitBit,Prod.ext_iff,and_comm]

variable [AddCommGroup V]
def matching (shift : Fin 3 → V) (r : Fin 3) := Equiv.addRight (shift r)

omit [Fintype V] [DecidableEq V] in
private theorem origin_eq (s : Fin 3 → V) (g : Gadget V) (r : Fin 3) :
    edgeAt (matching s) g r = (TorusAdjacency.origin s (side V g) r,r) := by
  rcases g with ⟨(_|_),v⟩ <;> simp [edgeAt,matching,TorusAdjacency.origin,side,sub_eq_add_neg]

private def localPorts {d : ℕ} (key : Edge V ↪ Fin d) (u : Fin 3 → V) : CubicGadget.Ports d :=
  ⟨key (u 0,0),key (u 1,1),key (u 2,2)⟩

omit [Fintype V] [DecidableEq V] in
private theorem ports_eq (s : Fin 3 → V) (g : Gadget V) :
    ports (low seat w (matching s) D kept g) =
      localPorts (edgeIndex seat w D kept) (TorusAdjacency.origin s (side V g)) := by
  unfold ports localPorts low
  simp only [edgeIndex]
  congr 1 <;> apply congrArg (orderD D) <;> apply Subtype.ext <;> apply congrArg Sum.inl <;> apply origin_eq

omit [AddCommGroup V] [Fintype V] in
private theorem eval_ports {d : ℕ} (key : Edge V ↪ Fin d) (u : Fin 3 → V) (r : Fin 3) (v : V) :
    CubicGadget.incidence (localPorts key u) (key (v,r)) = if v=u r then 1 else 0 := by
  fin_cases r <;> simp [CubicGadget.incidence,CubicGadget.mask,localPorts,unit_at]

omit [AddCommGroup V] [Fintype V] in
private theorem edge_dot {d : ℕ} (key : Edge V ↪ Fin d) (u v : Fin 3 → V) :
    (∑ j,CubicGadget.incidence (localPorts key u) j * CubicGadget.incidence (localPorts key v) j) =
      ∑ r,if u r=v r then (1:Bit) else 0 := by
  rw [dot_ports,Fin.sum_univ_three]
  change CubicGadget.incidence _ (key (u 0,0)) + CubicGadget.incidence _ (key (u 1,1)) +
    CubicGadget.incidence _ (key (u 2,2)) = _
  simp only [eval_ports]

noncomputable def enumerate := (Fintype.equivFin (Gadget V)).symm.trans (side V)

omit [DecidableEq V] in
private theorem edge_sum (s : Fin 3 → V) [DecidableEq V] (u v : V ⊕ V) :
    (∑ e,TorusAdjacency.incident s u e * TorusAdjacency.incident s v e) =
    ∑ r,if TorusAdjacency.origin s u r=TorusAdjacency.origin s v r then (1:Bit) else 0 := by
  simp [Fintype.sum_prod_type,TorusAdjacency.incident,eq_comm]

theorem physical_gram (s : Fin 3 → V) :
    gram (fun i => CubicGadget.incidence (ports (graphPorts seat w (matching s) D kept i))) =
    (TorusAdjacency.incidenceGram s).submatrix (enumerate (V:=V)) (enumerate (V:=V)) := by
  ext i j
  by_cases eq : i=j
  · subst j; simp [gram,TorusAdjacency.incidenceGram]
  · simp only [gram,Matrix.submatrix_apply,TorusAdjacency.incidenceGram,
      EmbeddingLike.apply_eq_iff_eq,eq,ite_false]
    unfold graphPorts
    rw [ports_eq,ports_eq,edge_dot,edge_sum]
    rfl

section Dyadic
open TorusAdjacency (Location)
open SignAverage MarkedNormalization WeakRemainder PhysicalMoment

variable {x y : ℕ} [Fintype Q] {S : Type} [CommRing S]
  (place : Seats (Gadget (Location x y)) Q k) (win : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row win s < 256*R k t)
  (ret : Finset (Exterior (Location x y) (Free (t:=t) place win)))
  (allEdges : ∀ e : Edge (Location x y),Sum.inl e ∈ ret)

def shifts (x y : ℕ) : Fin 3 → Location x y := ![0,(0,1),(1,0)]

omit [Fintype Q] in
theorem dyadic_det :
    (gram (fun i => CubicGadget.incidence
      (ports (graphPorts place win (matching (shifts x y)) ret allEdges i)))).det ≠ 0 := by
  rw [physical_gram,Matrix.det_submatrix_equiv_self]
  exact TorusAdjacency.dyadic_incidence_det x y

end Dyadic
end ElevenTwenty.TorusWindow
#print axioms ElevenTwenty.TorusWindow.physical_gram
#print axioms ElevenTwenty.TorusWindow.dyadic_det
#print axioms ElevenTwenty.TorusWindow.crossing_row
