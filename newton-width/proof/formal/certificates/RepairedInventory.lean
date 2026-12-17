import certificates.PhysicalInventory
import certificates.InventoryWitnesses
import certificates.RoleLaw
import certificates.PascalSliceLaw
import certificates.RepairedRoot

namespace ElevenTwenty.RepairedInventory
open InventoryTransport TorusAdjacency PacketColumns MatchedAssignments CoreStockLabels RepairedRoot
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "geom" => RootDigits.decomp f k (t+8)
local notation "vert" => loc f (k+(t+8))
local notation "src" => InstalledRoot.src (f:=f) (k:=k) (t:=t) code geom
local notation "dst" => dest (f:=f) (k:=k) (t:=t) code
local notation "lay" => InstalledRoot.seat (f:=f) (k:=k) (t:=t) code geom
local notation "layouts" => InstalledRoot.Shuffle code f k t
local notation "sites" => (Gadget vert × Fin 140)
local notation "slots" => (Q (f:=f) (k:=k) (t:=t) code × Fin (K k))

private noncomputable def initial : ∀ c, Fiber src c ≃ Fiber dst c :=
  LegalSeats.initial geom (PacketRecords.row code) (PacketRecords.col code)
    (InstalledRoot.flip code) (InstalledRoot.flip_inv code) (InstalledRoot.flip_row code)
    (InstalledRoot.flip_col code) (RootPlacement.upper (PacketRecords.row code) (PacketRecords.col code))

theorem actual_seat (s : layouts) : ShuffleInventory.seat src dst (initial (f:=f) (k:=k) (t:=t)) s=lay s := by
  unfold ShuffleInventory.seat initial InstalledRoot.seat MatchedAssignments.seatOfPools InstalledRoot.perm
  rfl

variable {S : Type} [Fintype S]

theorem fixed_symbols (a : sites → S) (b : slots → S)
    (h : Same (joint src a) (joint dst b)) :
    Nat.card {s : layouts // ∀ i,b (lay s i)=a i} = multiplicity (joint src a) := by
  simpa only [actual_seat] using ShuffleInventory.fixed src dst (initial (f:=f) (k:=k) (t:=t)) a b h

theorem conditional_weight {Y : Type} [Fintype Y] (a : sites → S) (b : slots → S)
    (u : sites → Y) (w : Words (joint src a) u (joint dst b)) (h : Same (joint src a) (joint dst b)) :
    Nat.card {s : layouts // ∀ i, (b (lay s i),w.val (lay s i))=(a i,u i)} *
      Nat.card (Words (joint src a) u (joint dst b)) =
    Nat.card {s : layouts // ∀ i, b (lay s i)=a i} := by
  simpa only [actual_seat] using ShuffleInventory.conditional src dst (initial (f:=f) (k:=k) (t:=t)) a b u w h

theorem witness_count {Y A : Type} [Fintype Y] [Fintype A]
    (a : sites → S) (b : slots → S) (u : A → sites → Y) (refWord : sites → Y)
    (accept : ∀ i, Finset (Words (joint src a) (u i) (joint dst b)))
    (h : Same (joint src a) (joint dst b))
    (inv : ∀ i, Same (joint (joint src a) (u i)) (joint (joint src a) refWord)) :
    Nat.card {s : layouts // ∃ i, ∃ w ∈ accept i, ∀ z,
      (b (lay s z),w.val (lay s z))=(a z,u i z)} * Nat.card (Words (joint src a) refWord (joint dst b)) ≤
      (∑ i, (accept i).card) * Nat.card {s : layouts // ∀ z, b (lay s z)=a z} := by
  simpa only [InventoryWitnesses.Event,InventoryWitnesses.Match,actual_seat] using
    InventoryWitnesses.inventory_bound src dst (initial (f:=f) (k:=k) (t:=t)) a b u accept h refWord inv

local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "cycles" => TorusRoleFibers.Cycles xexp yexp 4

noncomputable def cell (outer : cycles) (r : Fin 3) (z : vert) :=
  (src (LeftPackets.leftPort z r), fun j => TorusRoleFibers.readRole xexp yexp 4 r outer j z)

theorem role_test (r : Fin 3) (w : (Fin 4 → vert → Bit) → ℝ) (hw : ∀ v,0 ≤ w v) :
    (∑ v : cycles, w (TorusRoleFibers.readRole xexp yexp 4 r v)) / Nat.card cycles ≤
      (2:ℝ)^(4*(TorusRoleFibers.orbitCount xexp yexp r-1)) *
      ((∑ v, w v) / Nat.card (Fin 4 → vert → Bit)) :=
  RoleLaw.expectation xexp yexp 4 r w hw

theorem candidates (outer : cycles) (refWord : Fin 3 → vert → Fin 4 → Bit) (A : Finset cycles)
    (inv : ∀ r v, v ∈ A → Same (joint (cell outer r) (refWord r))
      (joint (cell outer r) (fun i j => TorusRoleFibers.readRole xexp yexp 4 r v j i))) :
    A.card^3 * (∏ r, multiplicity (joint (cell outer r) (refWord r))) ≤
      2^(4*(Nat.gcd (2^xexp) (2^yexp)+2^yexp+2^xexp)) *
        (∏ r, multiplicity (cell outer r)) :=
  PhysicalInventory.factorial_cube xexp yexp 4 (cell outer) refWord A inv

end ElevenTwenty.RepairedInventory
#print axioms ElevenTwenty.RepairedInventory.actual_seat
#print axioms ElevenTwenty.RepairedInventory.fixed_symbols
#print axioms ElevenTwenty.RepairedInventory.conditional_weight
#print axioms ElevenTwenty.RepairedInventory.witness_count
#print axioms ElevenTwenty.RepairedInventory.role_test
#print axioms ElevenTwenty.RepairedInventory.candidates
