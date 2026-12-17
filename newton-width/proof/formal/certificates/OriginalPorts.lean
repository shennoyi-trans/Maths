import certificates.PhysicalMarginal

namespace ElevenTwenty.OriginalPorts
open SignWick SATRows SATRaw SATNetwork WalshEliminate PhysicalWalsh

abbrev Slot := (Position true × Bool) ⊕ Fin 4

noncomputable def labels : Slot ≃ Fin 140 :=
  ((((SATRaw.coordinates true).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).sumCongr
    (Equiv.refl _)).trans finSumFinEquiv

def rowBit (s : Block) (word : ℕ) (y : Fin (width false s) → Bool)
    (i : Fin (width true s)) (right : Bool) : Bool :=
  match s with
  | .clause _ _ => if right then word.testBit i.val else y i
  | .wire .. => if right then word.testBit 1 else word.testBit 0

def accepts (s : Block) (y : Fin (width false s) → Bool) : Bool :=
  match s with
  | .clause _ lits => decide (y ≠ bad lits)
  | .wire .. => true

private def nodes (u : Local) : Assignment := fill order u.1 (fun _ => false)
private def word (u : Local) (i : Gate) := encode (scope (block i)) (nodes u)
private def bitsAt (u : Local) (i : Gate) (j : Fin (width false (block i))) :=
  u.2.2 (index false i j)

def valid (u : Local) (i : Gate) := accepts (block i) (bitsAt u i)

def observation (z : Row 4) (u : Local) : Slot → Bool × Bool
  | .inl (⟨i,j⟩,b) => (rowBit (block i) (word u i) (bitsAt u i) j b,u.2.1 (index true i j))
  | .inr i => (nodes u (BoundaryFourier.endpoint i),decide (z i=1))

noncomputable def observed (z : Row 4) (u : Local) (p : Fin 140) :=
  observation z u (labels.symm p)

variable {S : Type} [CommRing S]

private theorem one_gate (f : ℕ → Bool → Bool → S) (s : Block) (w : ℕ)
    (b : Fin (width true s) → Bool) (y : Fin (width false s) → Bool) :
    openCell f s w b y = (if accepts s y then 1 else 0) *
      ∏ i : Fin (width true s),∏ side : Bool,
        f (2*idNat s i.val+(if side then 1 else 0)) (rowBit s w y i side) (b i) := by
  cases s with
  | wire e l r =>
    simp [openCell,accepts,rowBit,width,idNat,pair,mul_comm]
  | clause start lits =>
    by_cases h : y=bad lits <;>
      simp [openCell,accepts,rowBit,width,idNat,pair,h,mul_comm]

/-- Pointwise on the original local states, each physical port contributes
    exactly one channel. Only the 17 clause truth indicators restrict states. -/
theorem factor (f : ℕ → Bool → Bool → S) (z : Row 4) (u : Local) :
    rawAt f z u.1 u.2.1 u.2.2 = (∏ i, if valid u i then (1:S) else 0) *
      ∏ p : Fin 140, f p.val (observed z u p).1 (observed z u p).2 := by
  rw [← labels.prod_comp (fun p => f p.val (observed z u p).1 (observed z u p).2)]
  simp only [observed,Equiv.symm_apply_apply,Fintype.prod_sum_type,Fintype.prod_prod_type]
  unfold rawAt
  simp_rw [one_gate]
  rw [Finset.prod_mul_distrib,← mul_assoc]
  apply congrArg (· * _)
  apply congrArg ((∏ i, if valid u i then (1:S) else 0)*·)
  rw [Fintype.prod_sigma (fun x : Position true => ∏ b : Bool,
    f (labels (.inl (x,b))).val (observation z u (.inl (x,b))).1 (observation z u (.inl (x,b))).2)]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro side _
  have label : (labels (.inl (⟨i,j⟩,side))).val=(if side then 1 else 0)+2*idNat (block i) j.val := by
    cases side <;> rfl
  rw [label,Nat.add_comm (2*idNat (block i) j.val)]
  rfl

end ElevenTwenty.OriginalPorts
#print axioms ElevenTwenty.OriginalPorts.factor
