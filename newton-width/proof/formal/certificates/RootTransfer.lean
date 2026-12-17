import certificates.CompletedWindow
import certificates.RootExponent

namespace ElevenTwenty.RootTransfer
open PacketColumns MatchedAssignments ColumnMarginal LeftPackets MarkedNormalization
open TorusAdjacency (Location)
open RootSizes RootBudget
open scoped Classical

/-- The budget charges the common physical factor once and the actual
    Newton weights of the two disjoint mode subsets of a minor entry. -/
theorem physical_budget {V Q C' : Type} [Fintype V] [Fintype Q] [Fintype C']
    {a u f p t : ℕ} (large : 20≤a) (uPos : 0<u) (hu : u≤a)
    (seat : Seats (Gadget V) Q (exponent a u)) (w : Q → ℕ) (T : Finset Q)
    (left : ∀ q∈T,pure seat q) (cover : ∀ v r,(seat (leftPort v r)).1 ∈ T)
    (D : Finset (Exterior V (Free (t:=t) seat w)))
    (vertices : Fintype.card V*3=modes a f)
    (massBound : Fintype.card (Column V (Background (t:=t) seat w) ⊕ C') ≤ mass a f (exponent a u))
    (I J : Finset (T × Fin (K (exponent a u)))) (disjoint : Disjoint I J) :
    Fintype.card C'+(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)+
      (∑ i ∈ I,weight a i.2.val)+(∑ i ∈ J,weight a i.2.val) <
      precision p (mass a f (exponent a u)) u (2^a) a := by
  let k := exponent a u
  let Z := Fintype.card C'+(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)
  have cnt : Z+68*Fintype.card (Gadget V)=_ :=
    CompletedWindow.normalization_count seat w D C'
  have raw : Z≤mass a f k := (Nat.le_add_right Z _).trans (cnt.le.trans massBound)
  have total := weights (P:=T) a (K k)
  rw [Fintype.card_coe,mode_count seat T left cover,vertices] at total
  have selected : (∑ i ∈ I,weight a i.2.val)+(∑ i ∈ J,weight a i.2.val) ≤
      modes a f*(a+1+4*K k) := by
    rw [← Finset.sum_union disjoint]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans total
  change Z+(∑ i ∈ I,weight a i.2.val)+(∑ i ∈ J,weight a i.2.val)<_
  rw [Nat.add_assoc Z]
  exact (Nat.add_le_add_left selected Z).trans_lt (strict_schedule (p:=p) large uPos hu raw)

theorem torus_size (a f : ℕ) :
    Fintype.card (Location (6*(a-2)) (f+13*(a-2)))*3=modes a f := by
  simp [Location,modes,ZMod.card]; ring

end ElevenTwenty.RootTransfer
#print axioms ElevenTwenty.RootTransfer.physical_budget
#print axioms ElevenTwenty.RootTransfer.torus_size
