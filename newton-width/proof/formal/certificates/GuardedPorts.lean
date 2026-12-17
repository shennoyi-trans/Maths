import certificates.GuardedRows

namespace ElevenTwenty.GuardedPorts
open StockAddress StockInstallation ResidualPairs
open RootDigits PacketRecords PacketColumns CoreStockLabels
open scoped Classical

variable {a b : ℕ}
private def fromGuards (r c : ResidualPairs.Word a) : ResidualPairs.Word a :=
  fun i => if i.val<2 then c i else r i

private def exchange (s : Normal a b) : Normal a b :=
  (fromGuards s.1 s.2.1,fromGuards s.2.1 s.1,s.2.2)

private theorem twice (s : Normal a b) : exchange (exchange s)=s := by
  refine Prod.ext (funext (fun i => ?_)) (Prod.ext (funext (fun i => ?_)) rfl) <;>
    by_cases h : i.val<2 <;> simp [exchange,fromGuards,h]

private def swap (a b : ℕ) : Equiv.Perm (Normal a b) := ⟨exchange,exchange,twice,twice⟩

/-- Toggle the two unequal guard digits in the same typed copy. On a core
    slot this exchanges the binary addresses ending in 10 and 01. -/
noncomputable def partner (a b : ℕ) : Equiv.Perm (Stock a b) :=
  (normal a b).trans ((swap a b).trans (normal a b).symm)

theorem address (s : Stock a b) (i : Fin (a+1)) :
    ((partner a b s).1 i,(partner a b s).2.1 i) =
      if i.val<2 then (s.2.1 i,s.1 i) else (s.1 i,s.2.1 i) := by
  change (fromGuards s.1 s.2.1 i,fromGuards s.2.1 s.1 i)=_
  by_cases h : i.val<2 <;> simp [fromGuards,h]

theorem copy_code (s : Stock a b) :
    (normal a b (partner a b s)).2.2=(normal a b s).2.2 := by
  simp [partner,swap,exchange]

theorem same_type (s : Stock a b) (i : Fin (a+1)) :
    let p := partner a b s
    (min (p.2.1 i) (p.1 i),max (p.2.1 i) (p.1 i)) =
    (min (s.2.1 i) (s.1 i),max (s.2.1 i) (s.1 i)) := by
  intro p
  have eq := address s i
  by_cases h : i.val<2
  · rw [ite_eq_left h] at eq
    exact (congrArg (fun u : RootDigits.Label × RootDigits.Label => (min u.2 u.1,max u.2 u.1)) eq).trans
      (Prod.ext (min_comm ..) (max_comm ..))
  · rw [ite_eq_right h] at eq
    exact congrArg (fun u : RootDigits.Label × RootDigits.Label => (min u.2 u.1,max u.2 u.1)) eq

variable {f k t : ℕ} (e : Codec)
noncomputable def rows : (Fin 32 × PacketColumns.Address (Q (f:=f) (k:=k) (t:=t) e) k t) ↪
    State f k (t+8) :=
  (OccupiedPorts.tile e).trans (partner _ _).toEmbedding

theorem group (z : Fin 32 × PacketColumns.Address (Q (f:=f) (k:=k) (t:=t) e) k t) :
    (rows e z).2.1 0=63 := by
  exact congrArg Prod.snd (address (OccupiedPorts.tile e z) 0)

private theorem low {X : Type} {h : ℕ} (l : Fin k → X) (u : Fin h → X) (i : Fin k) :
    (StockAddress.split k h X).symm (l,u) (Fin.castAdd _ i)=l i := by
  change Sum.elim l u (finSumFinEquiv.symm (Fin.castAdd h i))=_
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

private theorem high {X : Type} {h : ℕ} (l : Fin k → X) (u : Fin h → X) (i : Fin h) :
    (StockAddress.split k h X).symm (l,u) (Fin.natAdd _ i)=u i := by
  change Sum.elim l u (finSumFinEquiv.symm (Fin.natAdd k i))=_
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem core (q : Q (f:=f) (k:=k) (t:=t) e) (z : Fin (256*R k t)) (j : Fin (K k))
    (eq : z.val=PacketColumns.row (win e) (q,j)) :
    (rows e (0,q,z)).2.1=GuardedRows.readRow (dest e (q,j)) := by
  let w := (RootPlacement.upper (PacketRecords.row e) (col e) q.val.1 q.val.2.1).2
  have eb := core_bits z w j eq
  let s := OccupiedPorts.bits k t z
  apply funext
  refine Fin.cases ?_ (fun i => ?_)
  · exact group e _
  refine Fin.cases ?_ (fun i => ?_) i
  · change (if s.1 then (0:RootDigits.Label) else 1)=0
    exact congrArg (fun b : Bool => if b then (0:RootDigits.Label) else 1) (congrArg Prod.fst eb)
  · have hi : ¬i.succ.succ.val<2 := by simp
    have pair := address (OccupiedPorts.tile e (0,q,z)) i.succ.succ
    rw [ite_eq_right hi] at pair
    apply (congrArg Prod.snd pair).trans
    let recd := records e (q,s.2)
    have row_eq : (OccupiedPorts.tile e (0,q,z)).2.1 =
        Fin.cons 0 (Fin.cons (if s.1 then 1 else 0)
          (fun m => ((StockAddress.split k (t+8) Out).symm recd.2.2.2 m).1.1)) := rfl
    simp only [row_eq,GuardedRows.readRow,full,Fin.cons_succ]
    change ((StockAddress.split k (t+8) Out).symm (recd.2.2.2.1,recd.2.2.2.2) i).1.1=_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [low,Fin.append_left]
      change (emit e q.val.1 (q.val.2.2 j) (s.2.1 j)).1.1=_
      exact congrArg (fun v : PacketRecords.Word k => (emit e q.val.1 (q.val.2.2 j) (v j)).1.1)
        (congrArg (fun v => v.2.1) eb)
    · rw [high,Fin.append_right]
      change (emit e q.val.1 (q.val.2.1.2 j) (s.2.2 j)).1.1=_
      exact congrArg (fun v : PacketRecords.Word (t+8) => (emit e q.val.1 (q.val.2.1.2 j) (v j)).1.1)
        (congrArg (fun v => v.2.2) eb)

open MatchedAssignments
variable {V : Type} (d : V ≃ RootPlacement.UpperData f (t+8) × (Fin k → Digit))
  (shuffle : InstalledRoot.Shuffle e f k t)
noncomputable def rowPort (p : Gadget V × Fin 140) :=
  rows e (0,inventory (InstalledRoot.seat (f:=f) (k:=k) (t:=t) e d shuffle) (win e) (fit e) (.inl p))

theorem distinct : Function.Injective (rowPort e d shuffle) := by
  intro x y eq
  let seat := InstalledRoot.seat (f:=f) (k:=k) (t:=t) e d shuffle
  apply Sum.inl.inj
  apply (inventory seat (win e) (fit e)).injective
  exact congrArg Prod.snd ((rows e).injective eq)

theorem actual (p : Gadget V × Fin 140) :
    (rowPort e d shuffle p).2.1=GuardedRows.original e d shuffle p := by
  let seat := InstalledRoot.seat (f:=f) (k:=k) (t:=t) e d shuffle
  exact (core e (seat p).1 _ (seat p).2 (core_address seat (win e) (fit e) p)).trans
    (GuardedRows.core (dest e (seat p))).symm

theorem shared (s r : OriginalPorts.Slot) (side : Bool) (v : V)
    (perms : InstalledRoot.Shuffle RepairedForms.codec f k t) (same : RepairedForms.owner s=RepairedForms.owner r) :
    (rowPort RepairedForms.codec d perms ((side,v),OriginalPorts.labels s)).2.1=
    (rowPort RepairedForms.codec d perms ((side,v),OriginalPorts.labels r)).2.1 := by
  rw [actual,actual]
  exact GuardedRows.by_owner d s r side v perms same

/-- The complete endpoint set partitions into the actual ports of all 49
    designated rows per gadget and the remaining singleton rows. -/
noncomputable def incidence (perms : InstalledRoot.Shuffle RepairedForms.codec f k t) :=
  (Equiv.prodCongr (Equiv.refl (Gadget V)) OriginalPorts.labels).toEmbedding.trans
    (⟨rowPort RepairedForms.codec d perms,distinct RepairedForms.codec d perms⟩ :
      Gadget V × Fin 140 ↪ State f k (t+8))

abbrev ownerId (s : OriginalPorts.Slot) := RepairedForms.owner s

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem owners_bounded : ∀ s : OriginalPorts.Slot,ownerId s<49 := by decide +kernel

def owner (s : OriginalPorts.Slot) : Fin 49 := ⟨ownerId s,owners_bounded s⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem degree : ∀ j : Fin 49,
    let n := (Finset.univ.filter (fun s : OriginalPorts.Slot => owner s=j)).card
    n=2 ∨ n=3 := by decide +kernel

noncomputable def partition (perms : InstalledRoot.Shuffle RepairedForms.codec f k t) :
    ((Gadget V × (Σ j : Fin 49,{s : OriginalPorts.Slot // owner s=j})) ⊕
     {z : State f k (t+8) // z ∉ Set.range (incidence d perms)}) ≃ State f k (t+8) :=
  (((Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaFiberEquiv owner)).trans
    (Equiv.ofInjective _ (incidence d perms).injective)).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl _)

theorem partition_core (perms : InstalledRoot.Shuffle RepairedForms.codec f k t) (g : Gadget V)
    (j : Fin 49) (s : {s : OriginalPorts.Slot // owner s=j}) :
    partition d perms (.inl (g,⟨j,s⟩))=incidence d perms (g,s.val) := rfl

end ElevenTwenty.GuardedPorts
#print axioms ElevenTwenty.GuardedPorts.partner
#print axioms ElevenTwenty.GuardedPorts.address
#print axioms ElevenTwenty.GuardedPorts.copy_code
#print axioms ElevenTwenty.GuardedPorts.same_type
#print axioms ElevenTwenty.GuardedPorts.group
#print axioms ElevenTwenty.GuardedPorts.distinct
#print axioms ElevenTwenty.GuardedPorts.actual
#print axioms ElevenTwenty.GuardedPorts.shared
#print axioms ElevenTwenty.GuardedPorts.degree
#print axioms ElevenTwenty.GuardedPorts.partition
#print axioms ElevenTwenty.GuardedPorts.partition_core
