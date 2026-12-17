import certificates.VertexLift
import certificates.FiniteSliceTail
import certificates.PoolVariance

namespace ElevenTwenty.VertexParity
open TorusAdjacency TorusRoleFibers RoleRestriction VertexLift PoolVariance
open OuterDeviation Finset
open scoped Classical

private def bitHom (n : ℕ) := ZMod.castHom (m:=2) (n:=2^(n+1)) (by rw [pow_succ]; exact dvd_mul_left ..) Bit
def color (x y : ℕ) : Location (x+1) (y+1) →+ Bit × Bit :=
  (bitHom x).toAddMonoidHom.prodMap (bitHom y).toAddMonoidHom
abbrev Slice (x y : ℕ) (d : Bit × Bit) := Class (color x y) d

def observed (x y : ℕ) (d : Bit × Bit) : Cycles (x+1) (y+1) 4 →+
    (Slice x y d → PacketSliceWords.Pair) where
  toFun w z := (fun i => (w i).val (0,z.val),fun i => (w i).val (1,z.val))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjective (x y : ℕ) (d : Bit × Bit) : Function.Surjective (observed x y d) := by
  intro f
  let V := Location (x+1) (y+1)
  have left : color x y (0,1)=(0,1) := Prod.ext (map_zero (bitHom x)) (map_one (bitHom y))
  have right : color x y (1,0)=(1,0) := Prod.ext (map_one (bitHom x)) (map_zero (bitHom y))
  have a := prescribe (V:=V) (0,1) (1,0) (color x y) d
    (left ▸ (by decide : ((0,1):Bit × Bit)≠0)) (right ▸ (by decide : ((1,0):Bit × Bit)≠0))
    (by rw [left,right]; decide)
  choose w hw using fun i : Fin 4 => a (fun z => ((f z).1 i,(f z).2 i))
  refine ⟨w,funext (fun z => Prod.ext (funext (fun i => congrArg Prod.fst (hw i z)))
    (funext (fun i => congrArg Prod.snd (hw i z))))⟩

theorem uniform {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (p : A →+ B) (sur : Function.Surjective p) (test : B → Prop) :
    chance (fun a => test (p a))=chance test := by
  classical
  let e : A ≃ B × p.ker := ((Equiv.sigmaFiberEquiv p).symm.trans
    (Equiv.sigmaCongrRight (fun b => AddMonoidHom.fiberEquivKerOfSurjective sur b))).trans
    (Equiv.sigmaEquivProd _ _)
  simp only [chance_eq,Nat.card_eq_fintype_card]
  change mean (fun a => mark (test (p a)))=mean (fun b => mark (test b))
  calc
    _ = mean (fun z : B × p.ker => mark (test z.1)) :=
      mean_equiv e (fun z => mark (test z.1))
    _ = _ := by rw [mean_prod]; simp only [mean_const]

theorem iid_tail (x y : ℕ) (d : Bit × Bit) [Nonempty (Slice x y d)]
    (score : Slice x y d → PacketSliceWords.Pair → ℝ)
    (bound : ∀ i a,|score i a|≤1) (center : ∀ i,∑ a,score i a=0)
    {t : ℝ} (ht : 0≤t) :
    chance (fun w => t≤∑ i,score i (observed x y d w i)) ≤
      Real.exp (-(t^2/(2*Fintype.card (Slice x y d)))) := by
  rw [uniform (observed x y d) (surjective x y d) (fun b => t≤∑ i,score i (b i))]
  exact FiniteSliceTail.hoeffding score bound center ht

end ElevenTwenty.VertexParity
#print axioms ElevenTwenty.VertexParity.surjective
#print axioms ElevenTwenty.VertexParity.uniform
#print axioms ElevenTwenty.VertexParity.iid_tail
