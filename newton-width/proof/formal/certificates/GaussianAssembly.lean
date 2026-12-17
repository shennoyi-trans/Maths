import certificates.GaussianFlattening

namespace ElevenTwenty.GaussianAssembly
open SignWick GaussianPairDeletion GaussianFlattening Finset
open scoped Classical
variable {r : ℕ}
local notation "E" => Both (Fin r)

private def sameSide : E → E → Bool
  | .inl _,.inl _ => true
  | .inr _,.inr _ => true
  | _,_ => false

private def support (A : Matrix E E Bit) :=
  univ.filter (fun p : E × E => sameSide p.1 p.2=true ∧ A p.1 p.2≠0)

private theorem erase_pair (A : Matrix E E Bit) (a b : E) (h : (a,b)∈support A)
    (symm : ∀ i j,A i j=A j i) :
    (support (update A a b (A a b))).card<(support A).card := by
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro p hp
    have h₁ := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,h₁.1,?_⟩
    by_cases endpoints : (p.1=a ∧ p.2=b) ∨ (p.1=b ∧ p.2=a)
    · exfalso; apply h₁.2
      rcases endpoints with ⟨e,d⟩|⟨e,d⟩ <;> simp [update,e,d,symm b a,ZModModule.add_self]
    · simpa [update,endpoints] using h₁.2
  · intro equal
    rw [←equal] at h
    exact (mem_filter.mp h).2.2 (by simp [update,ZModModule.add_self])

private theorem structural (A : Matrix E E Bit) (symm : ∀ i j,A i j=A j i)
    (zero : ∀ i,A i i=0) (hc : (A.submatrix Sum.inl Sum.inr).det≠0) :
    (flat A).det≠0 := by
  classical
  by_cases empty : support A=∅
  · let C := A.submatrix Sum.inl Sum.inr
    have diag (i j : E) (h : sameSide i j=true) : A i j=0 := by
      by_contra nz
      have mem : (i,j)∈support A := mem_filter.mpr ⟨mem_univ _,h,nz⟩
      rw [empty] at mem; exact notMem_empty _ mem
    have eq : A=Matrix.fromBlocks 0 C C.transpose 0 := by
      ext (i|i) (j|j)
      · exact diag _ _ rfl
      · rfl
      · exact symm _ _
      · exact diag _ _ rfl
    exact eq ▸ GaussianFlattening.bipartite C hc
  · obtain ⟨⟨a,b⟩,hab⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨side,nz⟩ := (mem_filter.mp hab).2
    have ne : b≠a := fun eq => nz (eq ▸ zero a)
    let D := update A a b (A a b)
    have ds (i j : E) : D i j=D j i := by simp [D,update,symm i j,and_comm,or_comm]
    have dz (i : E) : D i i=0 := by
      have off : ¬((i=a ∧ i=b) ∨ (i=b ∧ i=a)) := by grind
      simp [D,update,off,zero]
    have cross : D.submatrix Sum.inl Sum.inr=A.submatrix Sum.inl Sum.inr := by
      ext i j
      have off : ¬ ((Sum.inl i=a ∧ Sum.inr j=b) ∨ (Sum.inl i=b ∧ Sum.inr j=a)) := by
        rintro (⟨e,g⟩|⟨e,g⟩) <;> subst a <;> subst b <;> contradiction
      simp [D,update,Matrix.submatrix_apply,off]
    have smaller := erase_pair A a b hab symm
    have hd := structural D ds dz (cross ▸ hc)
    cases a <;> cases b
    · exact (GaussianFlattening.left _ _ _ (fun h => ne (congrArg Sum.inl h)) _ symm (zero _)).mp hd
    · contradiction
    · contradiction
    · exact (GaussianFlattening.right _ _ _ (fun h => ne (congrArg Sum.inr h)) _ symm (zero _)).mp hd
termination_by (support A).card

/-- Nonsingularity of the full squarefree principal-determinant minor, with
    the complete original alternating same-side blocks in place. -/
theorem det_ne_zero (A : Matrix E E Bit) (symm : ∀ i j,A i j=A j i)
    (zero : ∀ i,A i i=0) (hc : (A.submatrix Sum.inl Sum.inr).det≠0) :
    (flat A).det≠0 := structural A symm zero hc

end ElevenTwenty.GaussianAssembly
#print axioms ElevenTwenty.GaussianAssembly.det_ne_zero
