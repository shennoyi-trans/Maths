import certificates.OrderedModeMap
import certificates.PrefixConnectivity
import certificates.AllMaskRank

namespace ElevenTwenty.OrderedSyndrome
set_option Elab.async false
set_option maxHeartbeats 2000000
open TorusAdjacency NewtonIncidenceRank InstalledSlope PhysicalModeMap RolePackets
open PhysicalCutWitness OrderedModeMap PacketColumns Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "V" => Vertex f k t
local notation "B" => TorusIncidenceRank.edges (6*(k+(t+8))) (f+13*(k+(t+8)))
variable (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)

noncomputable def cut (s₀ : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (o₀ : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t)
    (r : Fin 3) (z : Packets (RepairedRank.groups f k t) r × Fin (2^k)) : Bool :=
  PrefixConnectivity.first (b:=b) (orderedSlots s₀ o₀ (r,(repaired s₀ r).symm z))

include s o in
theorem size : 3*Fintype.card V=b+b := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr (orderedSlots s o)

theorem balanced : 2*(∑ r,picked false (cut s o r))=3*Fintype.card V := by
  classical
  let w (i : Fin (b+b)) := if PrefixConnectivity.first i ≠ false then 1 else 0
  have one (r : Fin 3) : picked false (cut s o r)=∑ z : V,w (orderedSlots s o (r,z)) := by
    unfold picked; rw [card_filter,←(repaired s r).sum_comp]; simp [-Fin.natAdd_eq_addNat,cut,w]
  rw [size s o]
  simp_rw [one]
  rw [←Fintype.sum_prod_type (fun z : Fin 3 × V => w (orderedSlots s o z)),
    (orderedSlots s o).sum_comp,Fin.sum_univ_add]
  simp [-Fin.natAdd_eq_addNat,w,PrefixConnectivity.first,two_mul]

/-- A reindexing embeds one syndrome image in the other when each
    attainable output has a lifted witness. -/
private theorem rank_le {X Y I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
    (a : X →ₗ[Bit] (I → Bit)) (d : Y →ₗ[Bit] (J → Bit)) (ρ : J ≃ I)
    (lift : ∀ x,∃ y,d y=a x ∘ ρ) :
    Module.finrank Bit a.range≤Module.finrank Bit d.range := by
  let h : a.range →ₗ[Bit] d.range :=
    { toFun := fun v => ⟨v.val ∘ ρ,by
        obtain ⟨x,hx⟩ := v.property
        obtain ⟨y,hy⟩ := lift x
        exact ⟨y,hy.trans (congrArg (fun q => q ∘ ρ) hx)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=h)
  intro v w same
  apply Subtype.ext; funext i
  have eq := congrFun (congrArg Subtype.val same) (ρ.symm i)
  change v.val (ρ (ρ.symm i))=w.val (ρ (ρ.symm i)) at eq
  simpa using eq

theorem transfer :
    Module.finrank Bit (syndrome s (cut s o)).range ≤
    Module.finrank Bit (codeProjectionSyndrome (RepairedRank.S s o).mulVecLin PrefixConnectivity.firstProjection).range := by
  obtain ⟨ρ,action⟩ := OrderedModeMap.installed s o
  apply rank_le _ _ ρ
  intro x
  let e := repaired s
  let ord := orderedSlots s o
  let a := transform e x.val
  have closed : (RepairedRank.S s o).mulVec (a ∘ ord.symm)=0 := by
    rw [action]; change (B).mulVec (transform e (transform e x.val)) ∘ ρ=0
    rw [inverse e,show (B).mulVec x.val=0 from x.property]; rfl
  refine ⟨⟨a ∘ ord.symm,closed⟩,?_⟩
  have masked : PrefixConnectivity.firstProjection (a ∘ ord.symm) =
      mask e (cut s o) a ∘ ord.symm := by
    funext j
    let z := ord.symm j
    change (if PrefixConnectivity.first j then a z else 0)=
      (if PrefixConnectivity.first (ord (z.1,(e z.1).symm (e z.1 z.2))) then a z else 0)
    rw [(e z.1).symm_apply_apply]
    simp [-Fin.natAdd_eq_addNat,z]
  change (RepairedRank.S s o).mulVec (PrefixConnectivity.firstProjection (a ∘ ord.symm))=_
  rw [masked]; exact action _

end ElevenTwenty.OrderedSyndrome
#print axioms ElevenTwenty.OrderedSyndrome.balanced
#print axioms ElevenTwenty.OrderedSyndrome.transfer
