import certificates.PhysicalModeMap

namespace ElevenTwenty.OrderedModeMap
open TorusAdjacency NewtonIncidenceRank InstalledSlope PhysicalModeMap RolePackets
open PacketColumns Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "V" => Vertex f k t
local notation "T" => RepairedRank.tiles f k t
local notation "B" => TorusIncidenceRank.edges (6*(k+(t+8))) (f+13*(k+(t+8)))
noncomputable abbrev ids := slots (RepairedRank.placed s) T (RepairedRank.all_left s) (RepairedRank.coverage s)

private theorem packet_access (r : Fin 3) (z : V) (j : Fin (2^k)) :
    (ids s).symm (j,(ids s (r,z)).2)=
      (r,(repaired s r).symm (((repaired s r z).1),j)) := by
  let e := repaired s r
  apply (ids s).injective
  rw [(ids s).apply_symm_apply]
  apply Prod.ext
  · change j=(e (e.symm ((e z).1,j))).2; rw [e.apply_symm_apply]
  · apply Subtype.ext
    change (e z).1.val=(e (e.symm ((e z).1,j))).1.val; rw [e.apply_symm_apply]

theorem block (dec : DecidableEq (↥T)) (a : Fin 3 × V → Bit) :
    (@Matrix.blockDiagonal _ _ (↥T) Bit dec _ (fun _ : T => pascal (K k))).mulVec (a ∘ (ids s).symm) ∘ ids s=
      transform (repaired s) a := by
  funext u; rcases u with ⟨r,z⟩
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,ite_mul,zero_mul]
  simp only [sum_ite_eq,mem_univ,ite_true,packet_access]
  rfl

variable {n : ℕ} (order : Fin n ≃ Fin (K k) × RepairedRank.tiles f k t)
noncomputable abbrev orderedSlots : (Fin 3 × V) ≃ Fin n := (ids s).trans order.symm

private theorem action {I J D E Z : Type} [Fintype J] [Fintype D] [Fintype E]
    (A : Matrix I J Bit) (K₀ : Matrix D D Bit) (rows : Z ≃ I) (places : J ≃ D) (o : E ≃ D)
    (functor : (J → Bit) → (J → Bit))
    (h : ∀ a,(K₀.mulVec (a ∘ places.symm)) ∘ places=functor a) (a : J → Bit) :
    (((A.submatrix rows places.symm)*K₀).submatrix (Equiv.refl _) o).mulVec (a ∘ (places.trans o.symm).symm)=
      A.mulVec (functor a) ∘ rows := by
  rw [Matrix.submatrix_mulVec_equiv]
  have back : (a ∘ (places.trans o.symm).symm) ∘ o.symm=a ∘ places.symm := by funext i; simp
  rw [back,←Matrix.mulVec_mulVec,Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm,Equiv.coe_refl,Function.comp_id,h]

/-- Identify the action on every input for every enumeration of the actual
    retained modes. The row enumeration is a bijection onto the torus vertices. -/
theorem installed :
    ∃ rows : Fin (Fintype.card (MatchedAssignments.Gadget V)) ≃ V ⊕ V,
    ∀ a : Fin 3 × V → Bit,
      (RepairedRank.S s order).mulVec (a ∘ (orderedSlots s order).symm)=
        (B).mulVec (transform (repaired s) a) ∘ rows := by
  unfold RepairedRank.S
  rw [factorization (cover:=RepairedRank.coverage s)]
  refine ⟨_,action _ _ _ _ _ _ ?_⟩
  apply block

end ElevenTwenty.OrderedModeMap
#print axioms ElevenTwenty.OrderedModeMap.block
#print axioms ElevenTwenty.OrderedModeMap.installed
