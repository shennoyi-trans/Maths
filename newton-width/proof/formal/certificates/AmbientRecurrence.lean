import certificates.OrderedRecurrence

namespace ElevenTwenty.AmbientRecurrence
open OrderedRecurrence MinimumWidth
open scoped Classical

/-- Feed a squarefree word through its positions in a complete mode order.
    Every unselected position, including every auxiliary position, reads zero. -/
def word {b n : ℕ} (pos : Fin (b+b) ↪o Fin n) (x y : Finset (Fin b)) (z : Fin n) : ℕ :=
  if z ∈ x.map ((Fin.castAddEmb b).trans pos.toEmbedding) ∨
     z ∈ y.map ((Fin.natAddEmb b).trans pos.toEmbedding) then 1 else 0

private theorem factorAt {R : Type*} [Semiring R] {n d s t : ℕ} (A : Machine R n d)
    (c : ℕ) (hc : c≤n) (left : Fin s → Fin n → ℕ) (right : Fin t → Fin n → ℕ) :
    HasWidth (Matrix.of (fun i j => evaluate A (fun z => if z.val<c then left i z else right j z))) d := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hc
  subst n
  let L := fun i (z : Fin c) => left i (Fin.castAdd m z)
  let H := fun j (z : Fin m) => right j (Fin.natAdd c z)
  have eq (i : Fin s) (j : Fin t) : Fin.append (L i) (H j)=
      fun z => if z.val<c then left i z else right j z := by
    funext z
    refine Fin.addCases (fun k => ?_) (fun k => ?_) z
    · simp [L, k.isLt]
    · simp [H]
  simpa only [eq] using prefix_factor A L H

theorem restrict {R : Type*} [Semiring R] {b n d : ℕ} (A : Machine R n d)
    (pos : Fin (b+b) ↪o Fin n) (F : Matrix (Finset (Fin b)) (Finset (Fin b)) R)
    (agrees : ∀ x y,evaluate A (word pos x y)=F x y) :
    let ix := (Fintype.equivFin (Finset (Fin b))).symm
    innerDimension (F.submatrix ix ix)≤d := by
  classical
  intro ix
  let c := if h : 0<b then (pos (Fin.natAdd b ⟨0,h⟩)).val else 0
  have hc : c≤n := by unfold c; split <;> simp_all
  have left (i : Fin b) : (pos (Fin.castAdd b i)).val<c := by
    have h : 0<b := Nat.zero_lt_of_lt i.isLt
    simp only [c,dite_eq_left h]
    apply pos.strictMono
    change i.val<b+0
    simp
  have right (i : Fin b) : c≤(pos (Fin.natAdd b i)).val := by
    have h : 0<b := Nat.zero_lt_of_lt i.isLt
    simp only [c,dite_eq_left h]
    apply pos.monotone
    change b+0≤b+i.val
    omega
  let l := fun i (z : Fin n) => word pos (ix i) ∅ z
  let r := fun j (z : Fin n) => word pos ∅ (ix j) z
  have splice (i j) : (fun z : Fin n => if z.val<c then l i z else r j z)=word pos (ix i) (ix j) := by
    funext z
    by_cases h : z.val<c
    · have no : z ∉ (ix j).map ((Fin.natAddEmb b).trans pos.toEmbedding) := by
        intro mem
        obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp mem
        exact (not_lt_of_ge (right w)) h
      simp [h,l,word,no]
    · have no : z ∉ (ix i).map ((Fin.castAddEmb b).trans pos.toEmbedding) := by
        intro mem
        obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp mem
        exact h (left w)
      simp [h,r,word,no]
  have factor := factorAt A c hc l r
  have eq : Matrix.of (fun i j => evaluate A (fun z => if z.val<c then l i z else r j z))=
      F.submatrix ix ix := by
    ext i j
    exact (congrArg (evaluate A) (splice i j)).trans (agrees _ _)
  rw [eq] at factor
  exact Nat.find_min' (width_exists _) factor

end ElevenTwenty.AmbientRecurrence
#print axioms ElevenTwenty.AmbientRecurrence.restrict
