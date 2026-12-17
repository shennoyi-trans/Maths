import certificates.ScheduledCrossing
import certificates.GaussianAssembly
import certificates.GaussianEffective

namespace ElevenTwenty.ScheduledGaussian
open PacketColumns RootSizes SignWick GaussianFlattening
open scoped Classical
set_option maxRecDepth 8192
attribute [local irreducible] ZMod Nat.pow

def select {b r : ℕ} (l t : Fin r ↪ Fin b) : Both (Fin r) → Fin (b+b) :=
  Sum.elim (Fin.castAdd b ∘ l) (Fin.natAdd b ∘ t)

theorem minor {b r : ℕ} (G : Matrix (Fin (b+b)) (Fin (b+b)) Bit)
    (symm : ∀ i j,G i j=G j i) (zero : ∀ i,G i i=0) (l t : Fin r ↪ Fin b)
    (h : ((G.submatrix (Fin.castAdd b) (Fin.natAdd b)).submatrix l t).det≠0) :
    (flat (G.submatrix (select l t) (select l t))).det≠0 :=
  GaussianAssembly.det_ne_zero _ (fun i j => symm (select l t i) (select l t j))
    (fun i => zero (select l t i)) h

/-- Invertibility of the full principal-determinant array on explicitly
    selected original coordinates, before lifting to the source ring. -/
theorem installed {u : ℕ} (hu : 26≤u) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let T := RepairedRank.tiles f k t
    ∃ (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (b : ℕ),
      Nonempty (Fin (b+b) ≃ Fin (K k) × T) ∧
      ∀ o : Fin (b+b) ≃ Fin (K k) × T,
        let S := RepairedRank.S s o
        let G := S.transpose*RepairedRank.H s*S
        let r := (G.submatrix (Fin.castAdd b) (Fin.natAdd b)).rank
        (mass a f k : ℝ)/((2^44*2048*(ratio:ℝ))*(u:ℝ)^((11:ℝ)/20))≤(r:ℝ) ∧
          Fintype.card (Finset (Fin r))=2^r ∧
          ∃ l t : Fin r ↪ Fin b,(flat (G.submatrix (select l t) (select l t))).det≠0 := by
  intro a k t f T
  obtain ⟨s,b,order,all⟩ := ScheduledCrossing.installed hu
  refine ⟨s,b,order,?_⟩
  intro o S G r
  obtain ⟨size,l,t',h⟩ := all o
  refine ⟨size,by simp,l,t',?_⟩
  let rows := NewtonWindow.vertexRows (RepairedRank.placed s) (CoreStockLabels.win RepairedForms.codec)
    (CoreStockLabels.fit RepairedForms.codec) (RepairedRoot.move f (k+(t+8)))
    (RepairedRank.tiles f k t) (RepairedRank.all_left s)
  obtain ⟨symmetric,diagonal⟩ := GaussianEffective.alternating rows S
  exact minor G symmetric diagonal l t' h

end ElevenTwenty.ScheduledGaussian
#print axioms ElevenTwenty.ScheduledGaussian.installed
