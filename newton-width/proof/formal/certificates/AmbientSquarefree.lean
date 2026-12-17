import certificates.PacketMachine
import certificates.CompleteNewtonModes

namespace ElevenTwenty.AmbientSquarefree
open PacketColumns CompleteNewtonModes AmbientRecurrence Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow
variable {b n f k t : ℕ}
local notation "M" => Mode f k t
variable (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (x y : Finset (Fin b))

def halves : Finset (Fin (b+b)) := (x.map (Fin.castAddEmb b)) ∪ (y.map (Fin.natAddEmb b))
noncomputable def marks : Finset M := (halves x y).map (o.toEmbedding.trans selected)
noncomputable def powers (z : M) : ℕ := if z∈marks o x y then 1 else 0
def wgt (a : ℕ) (z : M) := a+1+z.2.2.val+padicValNat 2 z.2.2.val.factorial

theorem cost (a : ℕ) : (∑ z : M,wgt a z*powers o x y z)=
    ∑ i ∈ halves x y,RootBudget.weight a (o i).1.val := by
  classical
  simp only [powers,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem,Finset.univ_inter]
  rw [marks,Finset.sum_map]
  rfl

theorem external (z : M) (h : z∈marks o x y) : source z=63 ∧ target z=0 := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact groups (o i)

theorem product {S : Type} [CommMonoid S] (val : M → S) :
    (∏ z : M,if source z=63 then (val z)^(powers o x y z) else 1)=
    (∏ i ∈ x,val (selected (o (Fin.castAdd b i))))*
      ∏ j ∈ y,val (selected (o (Fin.natAdd b j))) := by
  classical
  have each (z : M) : (if source z=63 then (val z)^(powers o x y z) else 1)=
      (if z∈marks o x y then val z else 1) := by
    by_cases h : z∈marks o x y
    · simp [powers,h,(external o x y z h).1]
    · simp [powers,h]
  rw [Finset.prod_congr rfl (fun z _ => each z),Fintype.prod_ite_mem,marks,prod_map,halves,prod_union]
  · rw [prod_map,prod_map]; rfl
  · apply disjoint_left.mpr
    rintro v hl hr
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    obtain ⟨j,_,eq⟩ := mem_map.mp hr
    have h := congrArg Fin.val eq
    change b+j.val=i.val at h
    omega

noncomputable def targets (v : M → ℕ) : M →₀ ℕ :=
  (Finsupp.equivFunOnFinite).symm (fun z => if target z=63 then v z else 0)

theorem no_target : targets (powers o x y)=0 := by
  ext z
  change (if target z=63 then powers o x y z else 0)=0
  by_cases h : z∈marks o x y
  · simp [(external o x y z h).2]
  · simp [powers,h]

theorem physical_word (order : Fin n ≃ M) (pos : Fin (b+b) ↪o Fin n)
    (align : ∀ i,order.symm (selected (o i))=pos i) :
    (fun j => powers o x y (order j))=word pos x y := by
  classical
  funext j
  have support : order j ∈ marks o x y ↔
      j∈x.map ((Fin.castAddEmb b).trans pos.toEmbedding) ∨ j∈y.map ((Fin.natAddEmb b).trans pos.toEmbedding) := by
    simp only [marks,halves,Finset.map_union,Finset.map_map,mem_union,mem_map,Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding,RelEmbedding.coe_toEmbedding,Fin.castAddEmb_apply,Fin.natAddEmb_apply]
    have eq (i : Fin (b+b)) : selected (o i)=order j ↔ pos i=j := by
      rw [←align,Equiv.symm_apply_eq]
    simp only [eq]
  simp only [powers,word,support]

end ElevenTwenty.AmbientSquarefree
#print axioms ElevenTwenty.AmbientSquarefree.cost
#print axioms ElevenTwenty.AmbientSquarefree.product
#print axioms ElevenTwenty.AmbientSquarefree.physical_word
