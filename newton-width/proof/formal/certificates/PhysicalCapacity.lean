import certificates.AdaptiveOuter
import certificates.ShuffleAveraging
import certificates.RepairedEntropy

namespace ElevenTwenty.PhysicalCapacity
open InstalledSlope TorusRoleFibers CoreStockLabels RolePackets PacketSliceWords
open PacketColumns MatchedAssignments LeftPackets WeightedPascal CoreCycleWords
open InventoryTransport PascalInventory PlacedMatching Finset Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "geom" => RootDigits.decomp f k (t+8)
local notation "W" => Cycles (6*(k+(t+8))) (f+13*(k+(t+8))) 4
local notation "V" => Vertex f k t
local notation "Q₀" => Q (f:=f) (k:=k) (t:=t) code
local notation "C" => Key k (t+8) × Symbol
local notation "S" => Gadget V × Fin 140
local notation "D" => RepairedMatching.targetKey (f:=f) (k:=k) (t:=t)
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "seat" => RepairedRank.placed layout

noncomputable def observed (v : W) (s : Q₀ × Fin (2^k)) : Symbol :=
  RepairedMatching.sourceWord (f:=f) (k:=k) (t:=t) v ((seat).symm s)

private theorem port (r : Fin 3) (v : V) :
    seat (leftPort v r)=(((repaired layout r v).1.val),(repaired layout r v).2) := rfl

theorem raw (v : W) (r : Fin 3) (p : Packets (RepairedRank.groups f k t) r) (j : Fin (2^k)) :
    observed layout v (p.val,j)=cycleRead v r ((repaired layout r).symm (p,j)) := by
  let e := repaired layout r
  have st := port layout r (e.symm (p,j))
  change seat (leftPort (e.symm (p,j)) r)=((e (e.symm (p,j))).1.val,(e (e.symm (p,j))).2) at st
  rw [e.apply_symm_apply] at st
  unfold observed; rw [←st,(seat).symm_apply_apply]
  exact at_edge _ _ _

theorem read_at (v : W) (r : Fin 3) (z : V) :
    let a := observed layout v
    let s := seat (leftPort z r)
    (joint D a s,actualMode a s.1 s.2)=
      (AdaptiveOuter.cell layout v (r,z),AdaptiveOuter.out layout v (r,z)) := by
  intro a s
  let e := repaired layout r
  have key : D s=keys r z :=
    seat_in_pool (InstalledRoot.src (f:=f) (k:=k) (t:=t) code geom) D (InstalledRoot.perm code geom layout) _
  apply Prod.ext
  · apply Prod.ext key
    change observed layout v s=(AdaptiveOuter.observation layout v (r,z)).1
    dsimp only [s]; rw [port,raw]
    rfl
  · change mode (fun j => observed layout v (s.1,j)) s.2=(AdaptiveOuter.observation layout v (r,z)).2
    dsimp only [s]; rw [port]; simp only [raw]
    rfl

theorem sparse_sum {Z : Type} [Fintype Z] (g : Gadget Z × Fin 140 → ℝ)
    (support : ∀ i,g i≠0 → ∃ r,i=leftPort i.1.2 r) :
    (∑ i,g i)=∑ s : Fin 3 × Z,g (leftPort s.2 s.1) := by
  classical
  let e (s : Fin 3 × Z) := leftPort s.2 s.1
  have inj : Function.Injective e := by
    intro a b h
    have role := roles.injective (congrArg Prod.snd h)
    exact Prod.ext (by simpa [e,leftPort] using role) (congrArg (fun z : Gadget Z × Fin 140 => z.1.2) h)
  have le := sum_subset (subset_univ (univ.image e)) (f:=g) (fun x _ hx => by
    by_contra non; obtain ⟨r,hr⟩ := support x non; exact hx (mem_image.mpr ⟨(r,x.1.2),mem_univ _,hr.symm⟩))
  rw [←le,sum_image (fun _ _ _ _ h => inj h)]

noncomputable def logCap (o : C → Symbol) (w : C → Symbol → ℝ) (c : C) (q : Symbol) :=
  log (cap q (o c) (w c))/log 2

/-- The padded inventory capacity has exactly the log score on the three true
    ports, with the actual outer key, physical symbol and Pascal coordinate. -/
theorem exact (v : W) (o : C → Symbol) (w : C → Symbol → ℝ) (pos : ∀ c y,0≤w c y) :
    let b := observed layout v
    log (capacity (joint D b) (actualMode b) o w)/log 2=
      ∑ s : Fin 3 × V,logCap o w (AdaptiveOuter.cell layout v s) (AdaptiveOuter.out layout v s) := by
  intro b
  let g (s : Q₀ × Fin (2^k)) := logCap o w (joint D b s) (actualMode b s.1 s.2)
  have cp (s : Q₀ × Fin (2^k)) : 0<cap (actualMode b s.1 s.2) (o (joint D b s)) (w (joint D b s)) := by
    unfold cap; split
    · norm_num
    · exact add_pos_of_pos_of_nonneg zero_lt_one (pos _ _)
  have prodlog : log (capacity (joint D b) (actualMode b) o w)/log 2=∑ s,g s := by
    unfold capacity; rw [←Fintype.prod_prod_type (fun s : Q₀ × Fin (2^k) => cap (actualMode b s.1 s.2) (o (joint D b s)) (w (joint D b s)))]
    rw [Real.log_prod (fun s _ => (cp s).ne'),sum_div]; rfl
  rw [prodlog,←Equiv.sum_comp seat g]
  have support (s : S) (active : g (seat s)≠0) : ∃ r,s=leftPort s.1.2 r := by
    by_cases inside : (seat s).1∈RepairedRank.tiles f k t
    · obtain ⟨z,r,eq⟩ := RepairedRank.all_left layout _ inside s rfl
      exact ⟨r,by rw [eq]; rfl⟩
    · exfalso; apply active
      have off (j : Fin (2^k)) : b ((seat s).1,j)=0 :=
        CoreCycleWords.outside seat (RepairedRank.tiles f k t) (cycleRead v) (RepairedRank.coverage layout) _ inside j
      have q : actualMode b (seat s).1 (seat s).2=0 := by unfold actualMode; simp only [off]; exact zero_mode _
      simp only [g,logCap,q,cap,ite_true,log_one,zero_div]
  rw [sparse_sum (fun s => g (seat s)) support]
  apply sum_congr rfl; rintro ⟨r,z⟩ _
  exact congrArg (fun x : C × Symbol => logCap o w x.1 x.2) (read_at layout v r z)

end ElevenTwenty.PhysicalCapacity
#print axioms ElevenTwenty.PhysicalCapacity.raw
#print axioms ElevenTwenty.PhysicalCapacity.read_at
#print axioms ElevenTwenty.PhysicalCapacity.exact
