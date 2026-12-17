import certificates.RepairedRank
import certificates.TorusRoleFibers
import certificates.WeightedPascal

namespace ElevenTwenty.CoreCycleWords
open PacketSliceWords WeightedPascal LeftPackets MatchedAssignments TorusRoleFibers PacketColumns
open scoped Classical

def pad {V : Type} (v : Fin 3 → V → Symbol) (z : Gadget V × Fin 140) : Symbol :=
  match z.1.1,roles.symm z.2 with
  | false,.inr (some r) => v r z.1.2
  | _,_ => 0

theorem at_edge {V : Type} (v : Fin 3 → V → Symbol) (z : V) (r : Fin 3) :
    pad v (leftPort z r)=v r z := by simp [pad,leftPort]

private theorem supported {V : Type} (v : Fin 3 → V → Symbol) (p : Gadget V × Fin 140)
    (nonzero : pad v p≠0) : ∃ r,p=leftPort p.1.2 r := by
  obtain ⟨⟨s,z⟩,j⟩ := p
  let ix := roles.symm j
  have e : j=roles ix := (roles.apply_symm_apply j).symm
  change pad v ((s,z),j)≠0 at nonzero
  rw [e] at nonzero ⊢
  cases s <;> rcases ix with a | (_|r) <;> simp_all [pad,leftPort]

variable {V P : Type} {k : ℕ}
  (seat : Seats (Gadget V) P k) (T : Finset P) (v : Fin 3 → V → Symbol)

def placed (p : P × Fin (K k)) := pad v (seat.symm p)

theorem outside (cover : ∀ z r,(seat (leftPort z r)).1∈T) (p : P) (hp : p∉T) (i : Fin (K k)) :
    placed seat v (p,i)=0 := by
  by_contra bad
  obtain ⟨r,e⟩ := supported v (seat.symm (p,i)) bad
  apply hp
  have h := cover (seat.symm (p,i)).1.2 r
  rwa [← e,seat.apply_symm_apply] at h

theorem zero_mode {n : ℕ} (i : Fin n) : mode (fun _ => (0:Symbol)) i=0 := by
  ext j; simp [mode,Matrix.mulVec,dotProduct]

/-- Compatibility on the retained packets is exactly compatibility on the
    padded full inventory, with no choices at the other packets. -/
theorem on_core (cover : ∀ z r,(seat (leftPort z r)).1∈T) (q : P → Word (K k)) :
    (∀ p i,allowed (q p i) (mode (fun j => placed seat v (p,j)) i)) ↔
      ∀ p∈T,∀ i,allowed (q p i) (mode (fun j => placed seat v (p,j)) i) := by
  constructor
  · exact fun h p _ => h p
  · intro h p i
    by_cases hp : p∈T
    · exact h p hp i
    · left
      have z : (fun j => placed seat v (p,j))=fun _ => 0 := funext (outside seat T v cover p hp)
      rw [z,zero_mode]

open RepairedRoot in
def cycleRead {x y : ℕ} (v : Cycles x y 4) (r : Fin 3) (z : TorusAdjacency.Location x y) : Symbol :=
  fun j => readRole x y 4 r v j z

open RepairedRoot in
theorem installed {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
    (v : Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4)
    (q : ∀ _ : CoreStockLabels.Q (f:=f) (k:=k) (t:=t) RepairedForms.codec,Word (K k)) :
    let a := placed (RepairedRank.placed s) (cycleRead v)
    (∀ p i,allowed (q p i) (mode (fun j => a (p,j)) i)) ↔
      ∀ p∈RepairedRank.tiles f k t,∀ i,allowed (q p i) (mode (fun j => a (p,j)) i) :=
  on_core (RepairedRank.placed s) (RepairedRank.tiles f k t) (cycleRead v) (RepairedRank.coverage s) q

end ElevenTwenty.CoreCycleWords
#print axioms ElevenTwenty.CoreCycleWords.at_edge
#print axioms ElevenTwenty.CoreCycleWords.outside
#print axioms ElevenTwenty.CoreCycleWords.on_core
#print axioms ElevenTwenty.CoreCycleWords.installed
