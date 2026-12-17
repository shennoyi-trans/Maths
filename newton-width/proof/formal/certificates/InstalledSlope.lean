import certificates.InstalledSpectrum
import certificates.CommonSlope

namespace ElevenTwenty.InstalledSlope
open SlopeWalsh PoolVariance CoreStockLabels RepairedRoot MatchedAssignments
set_option maxRecDepth 8192
attribute [local irreducible] Nat.pow ZMod

variable {f k t : ℕ}
abbrev Vertex (f k t : ℕ) := loc f (k+(t+8))
noncomputable def keys (i : Fin 3) (x : Vertex f k t) :=
  RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t) (LeftPackets.leftPort x i)

private theorem decode (i : Fin 3) (x : Vertex f k t) :
    RepairedMatching.keyRole (keys i x,0)=i := by
  change (match roles.symm (roles (.inr (some i))) with
    | .inr (some j) => j
    | _ => 0)=i
  simp

private theorem disagree (y a c : G) : bad ((y+a)+c)=(if y=a+c then 0 else 1) := by
  have eq : (y+a)+c=0 ↔ y=a+c := by
    rw [add_assoc]; constructor
    · intro h
      simpa only [add_assoc,ZModModule.add_self,add_zero,zero_add] using
        congrArg (fun z => z+(a+c)) h
    · intro h; rw [h,ZModModule.add_self]
  simp only [bad,eq]

/-- One additive slope and one offset per complete physical pool. -/
theorem installed (f k t : ℕ) (F : Key k (t+8) → G → G)
    (small : errorRate (keys (f:=f) (k:=k) (t:=t)) (fun _ => F)≤3/80+1/2048) :
    ∃ (A : G →+ G) (c : Key k (t+8) → G),
      roleMean (fun i (x : Vertex f k t) =>
        mean (fun s : G => if F (keys i x) s=A s+c (keys i x) then (0:ℝ) else 1)) ≤
          4*errorRate (keys (f:=f) (k:=k) (t:=t)) (fun _ => F) := by
  have gap : Gap (keys (f:=f) (k:=k) (t:=t)) := InstalledSpectrum.source_gap f k t
  obtain ⟨A,c,h⟩ := slope gap (fun _ => F) (by linarith only [small])
  refine ⟨A,fun p => c (RepairedMatching.keyRole (p,0)) p,?_⟩
  simp only [decode]
  simpa only [disagree] using h

end ElevenTwenty.InstalledSlope
#print axioms ElevenTwenty.InstalledSlope.installed
