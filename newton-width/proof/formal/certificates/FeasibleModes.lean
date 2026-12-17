import certificates.ScheduledPrecision

namespace ElevenTwenty.FeasibleModes
open RootSizes RootBudget PacketColumns Finset
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem cost {n K : ℕ} (a : ℕ) (idx : Fin n → Fin K) (S : Finset (Fin n)) :
    (∑ i ∈ S,weight a (idx i).val)≤n*(a+1+4*K) := by
  calc
    _ ≤ ∑ _j ∈ S,(a+1+4*K) := sum_le_sum (fun i _ => (weight_le _ _).trans (by have := (idx i).isLt; omega))
    _ = S.card*(a+1+4*K) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using S.card_le_univ)

/-- The raw source weight of every squarefree selection, before normalization,
    satisfies the strict mode-tuple admission test. -/
theorem installed {u : ℕ} (hu : 26≤u) (p : ℕ) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    ∀ (_s : InstalledRoot.Shuffle RepairedForms.codec f k t) {b : ℕ}
      (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (S : Finset (Fin (b+b))),
      (∑ i ∈ S,weight a (o i).1.val)<precision p (mass a f k) u (2^a) a := by
  intro a k t f s b o S
  have hw := (AdmissibleRoot.window hu).2
  change k+(t+8)=a-2 at hw
  have cap := strict_schedule (Z:=0) (p:=p) (u:=u) (f:=f) (a:=a)
    (by dsimp [a]; omega) (by omega) (by dsimp [a]; omega) (Nat.zero_le _)
  have size : modes a f=b+b := by
    simpa only [InstalledSlope.Vertex,RepairedRoot.loc,TorusAdjacency.Location,
      Fintype.card_prod,ZMod.card,hw,modes,Nat.mul_assoc] using OrderedSyndrome.size s o
  change 0+modes a f*(a+1+4*2^k)<_ at cap
  rw [zero_add,size] at cap
  exact (cost a (fun i => (o i).1) S).trans_lt cap

end ElevenTwenty.FeasibleModes
#print axioms ElevenTwenty.FeasibleModes.installed
