import certificates.CoreStockLabels

namespace ElevenTwenty.InstalledRoot
open RootDigits PacketRecords SlotExchange PacketColumns MatchedAssignments CoreStockLabels
open LegalSeats (Tag)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable (e : Codec)
def flip (p : Tag) (x : Seed) : Seed := (e p).symm ((col e p x,PacketRecords.row e p x),(e p x).2)
theorem flip_row (p : Tag) (x : Seed) : PacketRecords.row e p (flip e p x)=col e p x := by
  simp [PacketRecords.row,flip]
theorem flip_col (p : Tag) (x : Seed) : col e p (flip e p x)=PacketRecords.row e p x := by
  simp [col,flip]
theorem flip_inv (p : Tag) : Function.Involutive (flip e p) := by
  intro x
  simp [flip,col,PacketRecords.row]

variable {V : Type} {f k t : ℕ}
  (digits : V ≃ RootPlacement.UpperData f (t+8) × (Fin k → Digit))
  (move : Fin 3 → Equiv.Perm V)

noncomputable abbrev src := LegalSeats.source digits (PacketRecords.row e) (col e)
  (RootPlacement.upper (PacketRecords.row e) (col e))
abbrev Shuffle (f k t : ℕ) := ∀ z : Key k (t+8),Equiv.Perm
  {q : Q (f:=f) e × Fin (K k) // dest (t:=t) e q=z}
variable (shuffle : Shuffle e f k t)
noncomputable def perm (z : Key k (t+8)) :=
  (LegalSeats.initial digits (PacketRecords.row e) (col e) (flip e)
    (flip_inv e) (flip_row e) (flip_col e) (RootPlacement.upper (PacketRecords.row e) (col e)) z).trans (shuffle z)
noncomputable abbrev seat := seatOfPools (src e digits) (dest e) (perm e digits shuffle)

def labels (p : Gadget V × Fin 140) := srcLabel e (LegalSeats.sourceOrder digits p)

theorem core (p : Gadget V × Fin 140) :
    (OccupiedPorts.tile e (0,inventory (seat e digits shuffle) (win e) (fit e) (.inl p))).1=labels e digits p :=
  (installed_core e (seat e digits shuffle) p).trans ((congrArg readKey
    (seat_in_pool (src e digits) (dest e) (perm e digits shuffle) p)).trans (source e _))

variable (inside : ∀ (s : Bool) (i : Fin 68) x,
  col e (s,roles (.inl (i,true))) x=col e (s,roles (.inl (i,false))) x)
  (across : ∀ (v : V) (r : Fin 3),
    labels e digits ((true,move r v),roles (.inr (some r)))=
    labels e digits ((false,v),roles (.inr (some r))))

include inside in
theorem internal_ok (i : Internal V) :
    OccupiedPorts.same e (seat e digits shuffle) (win e) (fit e) move (.inl i) := by
  rcases i with ⟨g,i⟩
  change (OccupiedPorts.tile e (0,inventory (seat e digits shuffle) (win e) (fit e)
    (.inl (g,roles (.inl (i,true)))))).1 =
    (OccupiedPorts.tile e (0,inventory (seat e digits shuffle) (win e) (fit e) (.inl (g,roles (.inl (i,false)))))).1
  rw [core,core]
  exact congrArg₂ full (funext (fun j => inside g.1 i _)) (funext (fun j => inside g.1 i _))

include across in
theorem graph_ok (edge : Edge V) :
    OccupiedPorts.same e (seat e digits shuffle) (win e) (fit e) move (.inr (.inl edge)) := by
  rcases edge with ⟨v,r⟩
  change (OccupiedPorts.tile e (0,inventory (seat e digits shuffle) (win e) (fit e)
    (.inl ((true,move r v),roles (.inr (some r)))))).1 =
    (OccupiedPorts.tile e (0,inventory (seat e digits shuffle) (win e) (fit e)
    (.inl ((false,v),roles (.inr (some r)))))).1
  rw [core,core]
  exact across v r

noncomputable def installation := OccupiedPorts.placement e (seat e digits shuffle) (win e) (fit e)
  move (internal_ok e digits move shuffle inside) (graph_ok e digits move shuffle across)

theorem count [Fintype V] :
    let install := installation e digits move shuffle inside across
    2*Fintype.card (Column V (Background (t:=t) (seat e digits shuffle) (win e)) ⊕ StockInstallation.Added install)=
    35*2^(f+20*(k+(t+8)+2)-8-k) :=
  StockInstallation.mass f k (t+8) _

end ElevenTwenty.InstalledRoot
#print axioms ElevenTwenty.InstalledRoot.core
#print axioms ElevenTwenty.InstalledRoot.internal_ok
#print axioms ElevenTwenty.InstalledRoot.graph_ok
#print axioms ElevenTwenty.InstalledRoot.count
