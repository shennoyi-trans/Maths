import certificates.PascalInventory
import certificates.RepairedInventory
import certificates.CoreCycleWords
import certificates.InventorySplice

namespace ElevenTwenty.RepairedMatching
open InventoryTransport PacketColumns MatchedAssignments CoreStockLabels RepairedRoot
open PacketSliceWords WeightedPascal PascalInventory
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
-- Keep the symbolic torus orders intact during elaboration.
attribute [local irreducible] Nat.pow ZMod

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
local notation "cells" => (Key k (t+8) × Symbol)

noncomputable def sourceKey : sites → Key k (t+8) := src
noncomputable def targetKey : slots → Key k (t+8) := dst
local notation "sk" => sourceKey (f:=f) (k:=k) (t:=t)
local notation "dk" => targetKey (f:=f) (k:=k) (t:=t)

variable {A : Type} [Fintype A]
theorem installed
  (a : sites → Symbol) (b : slots → Symbol) (u : A → sites → Symbol) (refWord : sites → Symbol)
  (accept : ∀ i, Finset (Words (joint sk a) (u i) (joint dk b)))
    (h : Same (joint sk a) (joint dk b))
    (inv : ∀ i, Same (joint (joint sk a) (u i)) (joint (joint sk a) refWord))
    (valid : ∀ i v, v ∈ accept i → good (PlacedMatching.actualMode b) v.val)
    (o : cells → Symbol) (w : cells → Symbol → ℝ)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y)
    (rest : ∀ c y,y≠o c → w c y≤1/2) :
    PlacedMatching.conclusion sk dk a b u refWord lay accept o w :=
  PlacedMatching.conditional sk dk a b u refWord lay accept o w inv valid modal pos rest
    (RepairedInventory.witness_count (f:=f) (k:=k) (t:=t) a b u refWord accept h inv)

local notation "cycles" => TorusRoleFibers.Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))

noncomputable def sourceWord (v : cycles) : sites → Symbol :=
  CoreCycleWords.pad (CoreCycleWords.cycleRead v)

def keyRole {k h : ℕ} (c : Key k h × Symbol) : Fin 3 :=
  match roles.symm c.1.1.1.2 with
  | .inr (some r) => r
  | _ => 0

private theorem role_at (a : sites → Symbol) (z : vert) (r : Fin 3) :
    keyRole ((joint sk a) (LeftPackets.leftPort z r))=r := by
  change (match roles.symm (roles (.inr (some r))) with
    | .inr (some i) => i | _ => 0)=r
  simp

local notation "readWord" => sourceWord (f:=f) (k:=k) (t:=t)

theorem reachable (a : sites → Symbol) (b : slots → Symbol) (h : Same (joint sk a) (joint dk b)) :
    0<PlacedMatching.outerCount a b lay := by
  unfold PlacedMatching.outerCount
  rw [RepairedInventory.fixed_symbols (f:=f) (k:=k) (t:=t) a b h]
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem physical_cube (outer reference : cycles) (b : slots → Symbol) (A : Finset cycles)
    (h : Same (joint sk (readWord outer)) (joint dk b))
    (inv : ∀ i : A,Same (joint (joint sk (readWord outer)) (readWord i.val))
      (joint (joint sk (readWord outer)) (readWord reference))) :
    A.card^3 ≤ 2^(4*(Nat.gcd (2^xexp) (2^yexp)+2^yexp+2^xexp))*
      Nat.card (Words (joint sk (readWord outer)) (readWord reference) (joint dk b)) := by
  classical
  let F := joint sk (readWord outer)
  let v := readWord reference
  let D := Words F v F
  let out (a : Fin 3 → A) : D := InventorySplice.splice F keyRole v (fun r => readWord (a r).val)
    (fun r c => (inv (a r) c).symm)
  let e : A ↪ cycles := ⟨Subtype.val,Subtype.val_injective⟩
  have recover (a a' : Fin 3 → A) (eq : out a=out a') (r : Fin 3) :
      TorusRoleFibers.readRole xexp yexp 4 r (e (a r))=TorusRoleFibers.readRole xexp yexp 4 r (e (a' r)) := by
    funext j z
    have same := congrFun (congrArg Subtype.val eq) (LeftPackets.leftPort z r)
    have atPort (a : Fin 3 → A) : (out a).val (LeftPackets.leftPort z r)=CoreCycleWords.cycleRead (a r).val r z := by
      change readWord (a (keyRole ((joint sk (readWord outer)) (LeftPackets.leftPort z r)))).val _=_
      rw [role_at]
      exact CoreCycleWords.at_edge _ _ _
    rw [atPort,atPort] at same
    exact congrFun same j
  have result := InventorySplice.cube e out recover
  have orbit := InventorySplice.orbit_same F v (joint dk b) h
  change Nat.card D=_ at orbit
  rw [orbit] at result
  simpa only [Fintype.card_coe] using result

theorem physical (outer reference : cycles) (b : slots → Symbol)
    (candidates : Finset cycles)
    (h : Same (joint sk (sourceWord (f:=f) (k:=k) (t:=t) outer)) (joint dk b))
    (inv : ∀ i : candidates, Same
      (joint (joint sk (sourceWord (f:=f) (k:=k) (t:=t) outer)) (sourceWord (f:=f) (k:=k) (t:=t) i.val))
      (joint (joint sk (sourceWord (f:=f) (k:=k) (t:=t) outer)) (sourceWord (f:=f) (k:=k) (t:=t) reference)))
    (o : cells → Symbol) (w : cells → Symbol → ℝ)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y) (rest : ∀ c y,y≠o c → w c y≤1/2) :
    PlacedMatching.probabilityBudget sk dk (sourceWord (f:=f) (k:=k) (t:=t) outer) b
      (fun i : candidates => sourceWord (f:=f) (k:=k) (t:=t) i.val)
      (sourceWord (f:=f) (k:=k) (t:=t) reference) lay o w := by
  let a := sourceWord (f:=f) (k:=k) (t:=t) outer
  let u := fun i : candidates => sourceWord (f:=f) (k:=k) (t:=t) i.val
  let refWord := sourceWord (f:=f) (k:=k) (t:=t) reference
  let acc := PlacedMatching.accept (joint sk a) (joint dk b) u (PlacedMatching.actualMode b)
  apply PlacedMatching.physical_event sk dk a b u refWord lay o w
    (fun s => seat_in_pool src dst (InstalledRoot.perm code geom s))
  exact installed (f:=f) (k:=k) (t:=t) a b u refWord acc h inv
    (fun _ _ mem => (Finset.mem_filter.mp mem).2) o w modal pos rest

theorem inventory_bound (outer reference : cycles) (b : slots → Symbol) (A : Finset cycles)
    (h : Same (joint sk (readWord outer)) (joint dk b))
    (inv : ∀ i : A,Same (joint (joint sk (readWord outer)) (readWord i.val))
      (joint (joint sk (readWord outer)) (readWord reference)))
    (o : cells → Symbol) (w : cells → Symbol → ℝ)
    (modal : ∀ c,w c (o c)=1) (pos : ∀ c y,0≤w c y) (rest : ∀ c y,y≠o c → w c y≤1/2) :
    PlacedMatching.cubicBudget sk dk (readWord outer) b (fun i : A => readWord i.val)
      (readWord reference) lay o w (2^(4*(Nat.gcd (2^xexp) (2^yexp)+2^yexp+2^xexp))) :=
  PlacedMatching.cubic _ _ _ _ _ _ _ _ _ _ pos
    (physical (f:=f) (k:=k) (t:=t) outer reference b A h inv o w modal pos rest)
    (by simpa only [Fintype.card_coe] using physical_cube (f:=f) (k:=k) (t:=t) outer reference b A h inv)

end ElevenTwenty.RepairedMatching
#print axioms ElevenTwenty.RepairedMatching.installed
#print axioms ElevenTwenty.RepairedMatching.physical_cube
#print axioms ElevenTwenty.RepairedMatching.reachable
#print axioms ElevenTwenty.RepairedMatching.physical
#print axioms ElevenTwenty.RepairedMatching.inventory_bound
