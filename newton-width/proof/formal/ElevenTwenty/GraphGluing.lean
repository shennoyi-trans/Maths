module
public import ElevenTwenty.ReplicaCount
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
namespace ElevenTwenty

variable {F U V : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def graphDomainEquiv (f : U →ₗ[F] V) : f.graph ≃ₗ[F] U where
  toFun x := x.val.1
  invFun x := ⟨(x, f x), rfl⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl x.property.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equiv_graph_projections (f : U ≃ₗ[F] V) :
    Function.Bijective (Prod.fst ∘ f.toLinearMap.graph.subtype) ∧
    Function.Bijective (Prod.snd ∘ f.toLinearMap.graph.subtype) := by
  refine ⟨(graphDomainEquiv f.toLinearMap).bijective, ?_⟩
  have he : Prod.snd ∘ f.toLinearMap.graph.subtype =
      f ∘ graphDomainEquiv f.toLinearMap := by
    funext x
    exact x.property
  rw [he]
  exact f.bijective.comp (graphDomainEquiv f.toLinearMap).bijective

theorem equiv_graph_injective :
    Function.Injective (fun f : U ≃ₗ[F] V => f.toLinearMap.graph) := by
  intro f g h
  change f.toLinearMap.graph = g.toLinearMap.graph at h
  apply LinearEquiv.ext
  intro x
  have hx : (x, f x) ∈ f.toLinearMap.graph := rfl
  rw [h] at hx
  exact hx

/-- Full-rank gluing is in bijection with all isomorphisms of the side spaces. -/
noncomputable def fullGraphEquiv :
    (U ≃ₗ[F] V) ≃ {G : Submodule F (U × V) //
      Function.Bijective (Prod.fst ∘ G.subtype) ∧
      Function.Bijective (Prod.snd ∘ G.subtype)} := by
  classical
  let f : (U ≃ₗ[F] V) → {G : Submodule F (U × V) //
      Function.Bijective (Prod.fst ∘ G.subtype) ∧
      Function.Bijective (Prod.snd ∘ G.subtype)} :=
    fun e => ⟨e.toLinearMap.graph, equiv_graph_projections e⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact equiv_graph_injective (congrArg Subtype.val h)
  · intro G
    obtain ⟨e, he⟩ := Submodule.exists_equiv_eq_graph G.property.1 G.property.2
    exact ⟨e, Subtype.ext he.symm⟩

theorem card_fullGraphs :
    Nat.card {G : Submodule F (U × V) //
      Function.Bijective (Prod.fst ∘ G.subtype) ∧
      Function.Bijective (Prod.snd ∘ G.subtype)} = Nat.card (U ≃ₗ[F] V) :=
  (Nat.card_congr (fullGraphEquiv (F := F) (U := U) (V := V))).symm

end ElevenTwenty
