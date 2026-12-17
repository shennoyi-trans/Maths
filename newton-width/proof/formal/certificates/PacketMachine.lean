import certificates.PacketSliceWidth
import certificates.AmbientRecurrence
import certificates.FeasibleModes

namespace ElevenTwenty.PacketMachine
open PacketColumns RootSizes RootBudget SourceCoefficientRing SourceRingSlice PacketSliceWidth
open OrderedRecurrence AmbientRecurrence TruncatedWidth GroupedCoefficient
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Sort the positions of the retained modes in the full input order without
    imposing any restriction on their original injection or on the gaps. -/
theorem sorted {X : Type} [Fintype X] {b n : ℕ} (size : Nonempty (Fin (b+b) ≃ X))
    (atPos : X ↪ Fin n) : ∃ (o : Fin (b+b) ≃ X) (pos : Fin (b+b) ↪o Fin n),
      ∀ i,atPos (o i)=pos i := by
  classical
  let s := Finset.univ.map atPos
  have card : s.card=b+b := by
    obtain ⟨o⟩ := size
    simpa [s] using (Fintype.card_congr o.symm)
  let mem (x : X) : atPos x ∈ s := Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
  let e : X ≃ s := Equiv.ofBijective (fun x => ⟨atPos x,mem x⟩) (by
    constructor
    · intro x y h
      exact atPos.injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp z.property
      exact ⟨x,Subtype.ext hx⟩)
  let o := (s.orderIsoOfFin card).toEquiv.trans e.symm
  refine ⟨o,s.orderEmbOfFin card,fun i => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (s.orderIsoOfFin card i))

private theorem constant_machine {R : Type} [CommRing R] {b n d : ℕ} (pos : Fin (b+b) ↪o Fin n)
    (l P : ℕ) (F : Matrix (Finset (Fin b)) (Finset (Fin b)) R) (A : Machine (FiniteAux R l P 2) n d)
    (computes : ∀ x y,evaluate A (word pos x y)=includeConstant l P (F x y)) :
    MinimumWidth.innerDimension (full l P F)≤d :=
  restrict A pos (F.map (includeConstant l P)) computes

variable {R U T J : Type} [CommRing R] [Fintype U] [Fintype T] [Fintype J]
  {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
  (φ : StrongRows.localRat →+* R) (idle : GroupedSource.Idle s U R)
  (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
  (inc : Incoming s T R) (incU : UnaryIncoming s U T R) (extra : (Exterior s → SignWick.Bit) → J → R)

theorem machine {n d : ℕ} (pos : Fin (b+b) ↪o Fin n) (l P : ℕ)
    (A : Machine (FiniteAux R l P 2) n d)
    (computes : ∀ x y,evaluate A (word pos x y)=includeConstant l P (tensor s φ idle o inc incU extra 0 (powers x y))) :
    measured s φ idle o inc incU extra l P≤d := by
  exact constant_machine pos l P (fun x y => tensor s φ idle o inc incU extra 0 (powers x y)) A computes

attribute [local irreducible] SquarefreeWidth.threshold RootSizes.mass RootSizes.exponent
  RootSizes.repeatExponent RootBudget.precision measured in
theorem installed {u e l : ℕ} (hu : 26≤u) (he : e≠0) (hl : l≠0) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    let P := precision p M u (2^a) a
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=e ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧ Irreducible (binary g) ∧
    ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
      Nonempty (Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) ∧
      ∀ {n : ℕ} (atPos : (Fin (K k) × RepairedRank.tiles f k t) ↪ Fin n),
      ∃ (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (pos : Fin (b+b) ↪o Fin n),
        (∀ i,atPos (o i)=pos i) ∧
        (∀ S : Finset (Fin (b+b)),(∑ i ∈ S,weight a (o i).1.val)<P) ∧
        ∀ {U T J : Type} [Fintype U] [Fintype T] [Fintype J] (idle : GroupedSource.Idle s U (O g))
          (inc : Incoming s T (O g)) (incU : UnaryIncoming s U T (O g)) (extra : (Exterior s → SignWick.Bit) → J → O g)
          {d : ℕ} (A : Machine (FiniteAux (O g) l P 2) n d),
          (∀ x y,evaluate A (word pos x y)=includeConstant l P
            (tensor s (AdjoinRoot.of (integral g)) idle o inc incU extra 0 (powers x y))) →
          SquarefreeWidth.threshold M u ≤ (d : ℝ) := by
  intro a k t f M P
  obtain ⟨g,mon,deg,coeff,irr,s,b,orders,all⟩ := PacketSliceWidth.installed hu he hl p
  refine ⟨g,mon,deg,coeff,irr,s,b,orders,?_⟩
  intro n atPos
  obtain ⟨o,pos,embed⟩ := sorted orders atPos
  refine ⟨o,pos,embed,FeasibleModes.installed hu p s o,?_⟩
  intro U T J _ _ _ idle inc incU extra d A computes
  exact (all o idle inc incU extra).trans (Nat.cast_le.mpr (machine s _ idle o inc incU extra pos l P A computes))

end ElevenTwenty.PacketMachine
#print axioms ElevenTwenty.PacketMachine.sorted
#print axioms ElevenTwenty.PacketMachine.installed
