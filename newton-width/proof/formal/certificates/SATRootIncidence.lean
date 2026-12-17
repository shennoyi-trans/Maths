import certificates.RootSATKinds

namespace ElevenTwenty.SATRootIncidence
open PacketColumns MatchedAssignments RootSATKinds StockInstallation
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow

variable {C : Type} [Fintype C] {a b : ℕ} (p : Placed C a b)
noncomputable def mate (u : All a b) :=
  let v := (allPairs p).symm u
  allPairs p (v.1,!v.2)

theorem involution : Function.Involutive (mate p) := by
  intro u
  obtain ⟨⟨v,i⟩,rfl⟩ := (allPairs p).surjective u
  simp [mate]

theorem unlike (g : All a b → Bool) (v : All a b) :
    rootKind p g (mate p v)= !(rootKind p g v) := by
  obtain ⟨⟨u,i⟩,rfl⟩ := (allPairs p).surjective v
  cases i <;> simp only [mate,Equiv.symm_apply_apply,Bool.not_false,Bool.not_true]
  · exact opposite p g u
  · rw [opposite,Bool.not_not]

theorem outside (v : All a b) (h : v.2.1 0=63) : (mate p v).2.1 0≠63 := by
  intro contra
  have op := unlike p (fun _ => true) v
  rw [prescribed _ _ _ h,prescribed _ _ _ contra] at op
  contradiction

variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "V" => RepairedRoot.loc f (k+(t+8))
local notation "stock" => StockAddress.State f k (t+8)
local notation "d" => RootDigits.decomp f k (t+8)
local notation "install" => RepairedRoot.installation s

abbrev Single := {v : stock // v ∉ Set.range (GuardedPorts.incidence d s)}
abbrev Node := (Gadget V × Fin 49) ⊕ Single s

noncomputable def owner (v : stock) : Node s :=
  if h : v ∈ Set.range (GuardedPorts.incidence d s) then .inl (h.choose.1,GuardedPorts.owner h.choose.2)
  else .inr ⟨v,h⟩

theorem core_owner (x : Gadget V × OriginalPorts.Slot) :
    owner s (GuardedPorts.incidence d s x)=.inl (x.1,GuardedPorts.owner x.2) := by
  unfold owner
  have h : GuardedPorts.incidence d s x∈Set.range (GuardedPorts.incidence d s) := ⟨x,rfl⟩
  rw [dite_eq_left h,(GuardedPorts.incidence d s).injective h.choose_spec]

noncomputable def requested (v : stock) : Bool :=
  (owner s v).elim (fun r => decide (r.2.val<17)) (fun _ => false)

noncomputable def clause : Node s → Bool :=
  Sum.elim (fun r => decide (r.2.val<17)) (fun w => rootKind install (requested s) w.val)

theorem core_group (x : Gadget V × OriginalPorts.Slot) : (GuardedPorts.incidence d s x).2.1 0=63 :=
  GuardedPorts.group RepairedForms.codec _

theorem clause_at (v : stock) : clause s (owner s v)=rootKind install (requested s) v := by
  by_cases h : v∈Set.range (GuardedPorts.incidence d s)
  · obtain ⟨x,rfl⟩ := h
    rw [prescribed _ _ _ (core_group s x)]
    unfold requested
    rw [core_owner]; rfl
  · simp [owner,h,clause]

theorem incidence (z : stock) : clause s (owner s (mate install z))= !(clause s (owner s z)) := by
  rw [clause_at,clause_at,unlike]

theorem simple_clause (z w : stock) (center : owner s z=owner s w)
    (neighbor : owner s (mate install z)=owner s (mate install w)) : z=w := by
  classical
  by_cases hz : z∈Set.range (GuardedPorts.incidence d s)
  · obtain ⟨x,rfl⟩ := hz
    have outsideCore (v : stock) (h : v.2.1 0=63) :
        mate install v∉Set.range (GuardedPorts.incidence d s) := by
      rintro ⟨x,eq⟩
      exact outside install v h (eq ▸ core_group s x)
    by_cases hw : w∈Set.range (GuardedPorts.incidence d s)
    · obtain ⟨y,rfl⟩ := hw
      rw [owner,dite_eq_right (outsideCore _ (core_group s x)),owner,dite_eq_right (outsideCore _ (core_group s y))] at neighbor
      exact (involution install).injective (congrArg Subtype.val (Sum.inr.inj neighbor))
    · rw [core_owner,owner,dite_eq_right hw] at center; contradiction
  · by_cases hw : w∈Set.range (GuardedPorts.incidence d s)
    · obtain ⟨y,rfl⟩ := hw
      rw [core_owner,owner,dite_eq_right hz] at center; contradiction
    · simp only [owner,dite_eq_right hz,dite_eq_right hw,Sum.inr.injEq,Subtype.mk.injEq] at center
      exact center

end ElevenTwenty.SATRootIncidence
#print axioms ElevenTwenty.SATRootIncidence.incidence
#print axioms ElevenTwenty.SATRootIncidence.simple_clause
