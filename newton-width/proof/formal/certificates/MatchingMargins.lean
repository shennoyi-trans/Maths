import certificates.MatchingWeights

namespace ElevenTwenty.MatchingMargins
open Real MatchingWeights MatchingPlateaux PacketSliceWords WeightedPascal

noncomputable def cost (p : Symbol → ℝ) (o : Symbol) :=
  ((∑ q,log (cap q o (table p o)))/16-∑ y,p y*log (table p o y))/log 2
noncomputable def bits (p : Symbol → ℝ) := -(∑ y,p y*log (p y))/log 2

variable {C : Type} [Fintype C]

theorem aggregate (err : Bool) (n : C → ℝ) (p : C → Symbol → ℝ) (o : C → Symbol)
    (hn : ∀ i,0≤n i) (hp : ∀ i y,0≤p i y) (modal : ∀ i y,p i y≤p i (o i))
    (total : ∀ i,∑ y,p i y=1) :
    (∑ i,n i*cost (p i) (o i)) ≤ alpha err*(∑ i,n i*bits (p i))-
      slope err*(∑ i,n i*(1-p i (o i)))+fee err*∑ i,n i := by
  have term (i : C) : n i*cost (p i) (o i)≤alpha err*(n i*bits (p i))-
      slope err*(n i*(1-p i (o i)))+fee err*n i := by
    have h := mul_le_mul_of_nonneg_left (cell err (p i) (o i) (hp i) (modal i) (total i)).le (hn i)
    change n i*cost _ _ ≤ n i*(alpha err*bits _-slope err*(1-p i (o i))+fee err) at h
    linarith only [h]
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term i)

/-- The type approximation and the remaining union and torus costs are explicit inputs in bits. -/
theorem margin (m G H D T overhead : ℝ) (hm : 0≤m)
    (ent : G≤5/8*H+m/200) (err : G≤2/3*H-T/4+3*m/1000)
    (type : D≤H)
    (budget : 2/3*(H-D)+overhead ≤ (3/65536+1/2^40)*m) :
    (m/8≤D → G-2/3*D+overhead≤-m/8192) ∧
    (m/80≤T → G-2/3*D+overhead≤-m/16384) := by
  constructor <;> intro h <;> linarith

end ElevenTwenty.MatchingMargins
#print axioms ElevenTwenty.MatchingMargins.aggregate
#print axioms ElevenTwenty.MatchingMargins.margin
