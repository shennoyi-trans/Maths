import certificates.SourceNewtonMoment
import certificates.GaussianPhysicalLift

namespace ElevenTwenty.ChildSquarefree
open SignWick PacketColumns LeftPackets CoreStockLabels RepairedRoot
open OrderedPhysicalMoment GaussianPhysicalLift SourceNewtonMoment ScheduledGaussian Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow
variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
  {R U : Type} [CommRing R] [Fintype U] (φ : StrongRows.localRat →+* R)
  (idle : IdleTerm s U R) (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fitRow" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))

/-- Direct squarefree slice. Each row and column selects its modes in its
    original half of the enumeration. All other source exponents are zero. -/
noncomputable def entries (a : ℕ) : Matrix (Finset (Fin b)) (Finset (Fin b)) R :=
  fun x y => CompletedWindow.moment seat w fitRow graph φ (StockInstallation.residual (installation s)) idle
    (fun v =>
      let value := fun j : Fin (b+b) =>
        (2:R)^RootBudget.weight a (o j).1.val * newton s v (o j)
      (∏ i ∈ x,value (Fin.castAdd b i))*(∏ j ∈ y,value (Fin.natAdd b j)))

private theorem collect {r : ℕ} (l h : Fin r ↪ Fin b) (x y : Finset (Fin r)) {A : Type}
    [CommMonoid A] (v : Fin (b+b) → A) :
    (∏ j,v (listing (select l h) (x.disjSum y) j))=
      (∏ i ∈ x,v (Fin.castAdd b (l i)))*(∏ j ∈ y,v (Fin.natAdd b (h j))) := by
  let q := x.disjSum y
  let w' : Fin r ⊕ Fin r → A := v ∘ select l h
  change (∏ j,w' ((Fintype.equivFin (↥q)).symm j).val)=_
  rw [(Fintype.equivFin (↥q)).symm.prod_comp (fun i => w' i.val),Finset.prod_coe_sort]
  exact Finset.prod_disjSum x y w'

theorem selected {r : ℕ} (a : ℕ) (l h : Fin r ↪ Fin b) (x y : Finset (Fin r)) :
    entries s φ idle o a (x.map l) (y.map h)=
      weighted s φ idle o a (listing (select l h) (x.disjSum y)) := by
  unfold entries weighted
  apply congrArg (CompletedWindow.moment seat w fitRow graph φ (StockInstallation.residual (installation s)) idle)
  funext v
  simp only [prod_map]
  exact (collect l h x y (fun j => (2:R)^RootBudget.weight a (o j).1.val * newton s v (o j))).symm

end ElevenTwenty.ChildSquarefree
#print axioms ElevenTwenty.ChildSquarefree.selected
