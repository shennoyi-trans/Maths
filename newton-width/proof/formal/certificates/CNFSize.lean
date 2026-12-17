import certificates.OriginalChildStatement

namespace ElevenTwenty.CNFSize
open SATRootIncidence RootCNF
open scoped Classical
set_option maxRecDepth 8192
attribute [local irreducible] Nat.pow ZMod
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)

theorem owners : Function.Surjective (owner s) := by
  intro v
  rcases v with ⟨g,j⟩|⟨w,hw⟩
  · have nonempty : 0<(Finset.univ.filter (fun p : OriginalPorts.Slot => GuardedPorts.owner p=j)).card := by
      rcases GuardedPorts.degree j with e|e <;> rw [e] <;> decide
    obtain ⟨z,hz⟩ := Finset.card_pos.mp nonempty
    obtain ⟨_,eq⟩ := Finset.mem_filter.mp hz
    exact ⟨_,(core_owner s (g,z)).trans (congrArg (fun i => Sum.inl (g,i)) eq)⟩
  · exact ⟨w,by simp [owner,hw]⟩

private noncomputable def split : Clause s ⊕ Variable s ≃ Node s :=
  ((Equiv.refl (Clause s)).sumCongr (Equiv.subtypeEquivRight (fun z => by cases clause s z <;> simp))).trans
    (Equiv.sumCompl (fun z : Node s => clause s z=true))

noncomputable def unused := OriginalChildStatement.ports (RepairedRoot.installation s)-
  (Fintype.card (Variable s)+Fintype.card (Clause s))
abbrev Declared := Variable s ⊕ Fin (unused s)

private theorem cardStock {C : Type} [Fintype C] {a b : ℕ} (p : StockInstallation.Placed C a b) :
    Fintype.card (StockInstallation.Stock a b)=OriginalChildStatement.ports p := by
  have h := Fintype.card_congr (StockInstallation.allPairs p)
  rw [Fintype.card_prod,Fintype.card_bool] at h
  exact h.symm.trans (Nat.mul_comm _ _)

/-- Adding unused declared variables gives exactly the source's parameter
    s = number of declared variables plus number of clauses = edge mass. -/
theorem padded : Fintype.card (Declared s)+Fintype.card (Clause s)=
    OriginalChildStatement.ports (RepairedRoot.installation s) := by
  have e := Fintype.card_congr (split s)
  rw [Fintype.card_sum] at e
  have h := Fintype.card_le_of_surjective _ (owners s)
  have p : Fintype.card (StockAddress.State f k (t+8))=OriginalChildStatement.ports (RepairedRoot.installation s) :=
    cardStock _
  unfold Declared
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold unused
  omega

theorem unary (p : ChildRowStock.Unary s) :
    clause s (owner s p.val.val)=false := by
  have outside : p.val.val ∉ Set.range (GuardedPorts.incidence (RootDigits.decomp f k (t+8)) s) := by
    rintro ⟨x,hx⟩
    exact p.property ⟨x,Subtype.ext hx⟩
  rw [clause_at,RootSATKinds.prescribed _ _ _ p.val.property]
  simp [requested,owner,outside]

end ElevenTwenty.CNFSize
#print axioms ElevenTwenty.CNFSize.padded
#print axioms ElevenTwenty.CNFSize.unary
