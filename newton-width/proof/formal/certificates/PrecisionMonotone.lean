import certificates.PhysicalArrayWidth

namespace ElevenTwenty.PrecisionMonotone
open OrderedRecurrence LeastRecurrence TruncatedWidth SourceRingSlice
open scoped Classical
section Map
variable {R S : Type} [Semiring R] [Semiring S]

noncomputable def mapMachine {n d : ℕ} (g : R →+* S) (A : Machine R n d) : Machine S n d :=
  ⟨A.start.map g,fun i v => (A.step i v).map g,A.finish.map g⟩

theorem evaluate_map {n d : ℕ} (g : R →+* S) (A : Machine R n d) (x : Fin n → ℕ) :
    evaluate (mapMachine g A) x=g (evaluate A x) := by
  let ops := List.ofFn (fun i => A.step i (x i))
  have eq : List.ofFn (fun i => (A.step i (x i)).map g)=(ops.map g.mapMatrix) := by
    simp [ops,List.map_ofFn,Function.comp_def,RingHom.mapMatrix_apply]
  have middle : (List.ofFn (fun i => (A.step i (x i)).map g)).prod=ops.prod.map g := by
    rw [eq,←map_list_prod]
    rfl
  change (A.start.map g*(List.ofFn (fun i => (A.step i (x i)).map g)).prod*A.finish.map g) 0 0=_
  rw [middle,←Matrix.map_mul,←Matrix.map_mul]
  rfl

end Map
variable {R : Type} [CommRing R]

noncomputable def reduce (l : ℕ) {P Q : ℕ} (h : P≤Q) :
    FiniteAux R l Q 2 →+* FiniteAux R l P 2 :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (constAux l 2) h))

/-- Raising the working precision enlarges the admissible word set; reducing
    entries and transitions retrieves every word of the smaller problem. -/
theorem dimension {f k t n P Q : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (g : StrongRows.localRat →+* R) (a l : ℕ) (o : Fin n ≃ CompleteNewtonModes.Mode f k t) (h : P≤Q) :
    PhysicalArrayWidth.dimension s g a l P o ≤ PhysicalArrayWidth.dimension s g a l Q o := by
  unfold PhysicalArrayWidth.dimension
  obtain ⟨A,reads⟩ := attained (fun v : Word n Q => PhysicalArrayWidth.budget a (digits v ∘ o.symm)<Q)
    (fun v => includeConstant l Q (PhysicalChildArray.array s g (digits v ∘ o.symm)))
  apply minimal
  let small := mapMachine (R:=FiniteAux R l Q 2) (S:=FiniteAux R l P 2) (reduce (R:=R) l h) A
  exact ⟨small,by
    intro v feasible
    let w : Word n Q := fun i => Fin.castLE h (v i)
    have allowed : PhysicalArrayWidth.budget a (digits w ∘ o.symm)<Q := feasible.trans_le h
    change evaluate (mapMachine (reduce (R:=R) l h) A) (digits w)=_
    rw [evaluate_map,reads w allowed]
    rfl⟩

end ElevenTwenty.PrecisionMonotone
#print axioms ElevenTwenty.PrecisionMonotone.dimension
