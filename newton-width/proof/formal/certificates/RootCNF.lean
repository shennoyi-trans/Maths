import certificates.ClauseSockets

namespace ElevenTwenty.RootCNF
open SATRootIncidence PacketColumns MatchedAssignments
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
attribute [local irreducible] ZMod Nat.pow
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "stock" => StockAddress.State f k (t+8)
local notation "d" => RootDigits.decomp f k (t+8)
local notation "p" => RepairedRoot.installation s

abbrev Clause := {v : Node s // clause s v=true}
abbrev Variable := {v : Node s // clause s v=false}
abbrev Literal (c : Clause s) := {v : stock // owner s v=c.val}

noncomputable def variableOf (c : Clause s) (v : Literal s c) : Variable s :=
  ⟨owner s (mate p v.val),by rw [incidence,v.property,c.property,Bool.not_true]⟩

theorem distinct (c : Clause s) : Function.Injective (variableOf s c) := by
  intro z w eq
  exact Subtype.ext (simple_clause s z.val w.val (z.property.trans w.property.symm) (congrArg Subtype.val eq))

noncomputable def sign (v : stock) : Bool :=
  if h : v∈Set.range (GuardedPorts.incidence d s) then ClauseSockets.sign h.choose.2 else false

theorem coreSign (z : MatchedAssignments.Gadget (RepairedRoot.loc f (k+(t+8))) × OriginalPorts.Slot) :
    sign s (GuardedPorts.incidence d s z)=ClauseSockets.sign z.2 := by
  have h := Set.mem_range_self z (f:=GuardedPorts.incidence d s)
  unfold sign
  rw [dite_eq_left h,(GuardedPorts.incidence d s).injective h.choose_spec]

def satisfies (a : Variable s → Bool) : Prop := ∀ c : Clause s,∃ v : Literal s c,a (variableOf s c v)≠sign s v.val

theorem shared_label (z w : stock) (h : owner s z=owner s w) : z.2.1=w.2.1 := by
  by_cases hz : z∈Set.range (GuardedPorts.incidence d s)
  · obtain ⟨⟨g,i⟩,rfl⟩ := hz
    by_cases hw : w∈Set.range (GuardedPorts.incidence d s)
    · obtain ⟨⟨g',j⟩,rfl⟩ := hw
      rw [core_owner,core_owner] at h
      have eq := Sum.inl.inj h
      have gg : g=g' := congrArg Prod.fst eq
      subst g'
      exact GuardedPorts.shared d i j g.1 g.2 s (congrArg (fun v => v.2.val) eq)
    · rw [core_owner,owner,dite_eq_right hw] at h; contradiction
  · by_cases hw : w∈Set.range (GuardedPorts.incidence d s)
    · obtain ⟨y,rfl⟩ := hw
      rw [core_owner,owner,dite_eq_right hz] at h; contradiction
    · simp only [owner,dite_eq_right hz,dite_eq_right hw,Sum.inr.injEq,Subtype.mk.injEq] at h
      rw [h]

end ElevenTwenty.RootCNF
#print axioms ElevenTwenty.RootCNF.distinct
#print axioms ElevenTwenty.RootCNF.coreSign
#print axioms ElevenTwenty.RootCNF.shared_label
