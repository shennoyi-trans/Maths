import certificates.PhysicalChildArray
import certificates.LeastRecurrence

namespace ElevenTwenty.PhysicalArrayWidth
open PacketColumns RootSizes RootBudget SourceCoefficientRing SourceRingSlice
open CompleteNewtonModes AmbientSquarefree OrderedRecurrence GroupedCoefficient
open FeasibleModes TruncatedWidth Finset MinimumWidth
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {f k t n : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "M" => Mode f k t

def budget (a : ℕ) (v : M → ℕ) := ∑ z,wgt a z*v z
theorem bounded (a : ℕ) {P : ℕ} (v : M → ℕ) (ok : budget a v<P) (z : M) : v z<P := by
  apply lt_of_le_of_lt _ ok
  have pos : 0<wgt a z := by unfold wgt; omega
  exact (Nat.le_mul_of_pos_left _ pos).trans (single_le_sum (f:=fun j => wgt a j*v j)
    (fun _ _ => Nat.zero_le _) (mem_univ z))

variable {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S)
noncomputable def dimension (a l P : ℕ) (order : Fin n ≃ M) : ℕ :=
  LeastRecurrence.minimum (fun v : LeastRecurrence.Word n P => budget a (LeastRecurrence.digits v ∘ order.symm)<P)
    (fun v => includeConstant l P (PhysicalChildArray.array s φ (LeastRecurrence.digits v ∘ order.symm)))

private theorem minimum_slice {b : ℕ} (a l P : ℕ) (order : Fin n ≃ M)
    (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (pos : Fin (b+b) ↪o Fin n)
    (align : ∀ i,order.symm (selected (o i))=pos i)
    (adm : ∀ S : Finset (Fin (b+b)),(∑ i ∈ S,weight a (o i).1.val)<P) :
    SourceRingSlice.width s φ (U:=Unit) (fun _ _ _ => 0) o l P ≤ dimension s φ a l P order := by
  let F := fun v : LeastRecurrence.Word n P => includeConstant l P
    (PhysicalChildArray.array s φ (LeastRecurrence.digits v ∘ order.symm))
  let ok := fun v : LeastRecurrence.Word n P => budget a (LeastRecurrence.digits v ∘ order.symm)<P
  obtain ⟨A,read⟩ := LeastRecurrence.attained ok F
  let raw := GroupedSource.entries (b:=b) s φ (U:=Unit) (fun _ _ _ => 0) o
  let B := raw.map (includeConstant l P)
  apply AmbientRecurrence.restrict A pos B
  intro x y
  let v := AmbientSquarefree.powers o x y
  have hv : budget a v<P := (cost o x y a).le.trans_lt (adm _)
  let input : LeastRecurrence.Word n P := fun i => ⟨v (order i),bounded a v hv _⟩
  have actual : LeastRecurrence.digits input ∘ order.symm=v := by funext z; simp [LeastRecurrence.digits,input]
  have hw : LeastRecurrence.digits input=AmbientRecurrence.word pos x y := physical_word o x y order pos align
  have accepted : ok input := by change budget a (LeastRecurrence.digits input ∘ order.symm)<P; rwa [actual]
  rw [←hw,read input accepted]
  change includeConstant l P (PhysicalChildArray.array s φ (LeastRecurrence.digits input ∘ order.symm))=_
  rw [actual,PhysicalChildArray.slice s φ o x y (fun _ _ (_ : Unit) => 0)]
  rfl

attribute [local irreducible] SquarefreeWidth.threshold RootSizes.mass RootSizes.exponent
  RootSizes.repeatExponent RootBudget.precision SourceRingSlice.width dimension in
theorem installed {u e l : ℕ} (hu : 26≤u) (he : e≠0) (hl : l≠0) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let mass₀ := mass a f k
    let P := precision p mass₀ u (2^a) a
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=e ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧ Irreducible (binary g) ∧
    ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t,
      ∀ {n : ℕ} (order : Fin n ≃ Mode f k t),SquarefreeWidth.threshold mass₀ u ≤
        (dimension s (AdjoinRoot.of (integral g)) a l P order : ℝ) := by
  intro a k t f mass₀ P
  obtain ⟨g,mon,deg,coeff,irr,s,b,orders,all⟩ := SourceRingSlice.installed hu he hl p
  refine ⟨g,mon,deg,coeff,irr,s,?_⟩
  intro n order
  let positions := (selected (f:=f) (k:=k) (t:=t)).trans order.symm.toEmbedding
  obtain ⟨o,pos,align⟩ := PacketMachine.sorted orders positions
  exact (all o (U:=Unit) (fun _ _ _ => 0)).trans (Nat.cast_le.mpr
    (minimum_slice s _ a l P order o pos align (FeasibleModes.installed hu p s o)))

end ElevenTwenty.PhysicalArrayWidth
#print axioms ElevenTwenty.PhysicalArrayWidth.installed
