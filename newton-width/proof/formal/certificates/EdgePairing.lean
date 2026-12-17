import certificates.CoreCharacters

namespace ElevenTwenty.EdgePairing

private theorem flat_counts {A T : Type} [DecidableEq T] (z : T) (f : A → List T)
    {n : ℕ} (g : Fin n → A) :
    ((List.ofFn g).flatMap f).count z = ∑ i,(f (g i)).count z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.count_append,Fin.sum_univ_succ,ih]

/-- Each of the first two roles uses its own right-to-left inverse
    permutation. The reference edge list enumerates their left endpoints. -/
theorem twice {V T : Type} [Fintype V] (a b : V → T) (ra rb : Equiv.Perm V)
    {n : ℕ} (G : Fin n ≃ Bool × V) :
    let entry (g : Bool × V) :=
      ([a (if g.1 then ra.symm g.2 else g.2),b (if g.1 then rb.symm g.2 else g.2)] : List T)
    ∃ edges : List T, ((List.ofFn G).flatMap entry).Perm (edges++edges) := by
  classical
  intro entry
  let E := (Fintype.equivFin V).symm
  let pair (v : V) := [a v,b v]
  let edges := (List.ofFn E).flatMap pair
  refine ⟨edges,List.perm_iff_count.mpr (fun z => ?_)⟩
  let c (t : T) := [t].count z
  have two (a b : T) : [a,b].count z=c a+c b := List.count_append (l₁:=[a]) (l₂:=[b])
  have cnt : edges.count z=(∑ v,c (a v))+(∑ v,c (b v)) := by
    rw [flat_counts z pair E,E.sum_comp (fun v => (pair v).count z)]
    simp only [pair,two,Finset.sum_add_distrib]
  rw [List.count_append,cnt,flat_counts,G.sum_comp (fun g => (entry g).count z),Fintype.sum_prod_type,Fintype.sum_bool]
  dsimp only [entry]
  simp only [Bool.false_eq_true,↓reduceIte]
  simp_rw [two,Finset.sum_add_distrib]
  rw [ra.symm.sum_comp (fun v => c (a v)),rb.symm.sum_comp (fun v => c (b v))]

end ElevenTwenty.EdgePairing
