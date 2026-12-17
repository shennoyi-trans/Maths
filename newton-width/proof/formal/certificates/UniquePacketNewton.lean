import certificates.PacketExpansion

namespace ElevenTwenty.UniquePacketNewton
open StockRowKernel AmbientPackets CompleteNewtonModes PacketColumns
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192

/-- A row of the binomial interpolation matrix only reads earlier entries
and has diagonal one. Both tables are indexed on the finite physical grid. -/
def evaluate {n : ℕ} (c : Fin n → ℚ) (j : Fin n) :=
  ∑ i : Fin (j.val+1),(j.val.choose i.val:ℚ)*c ⟨i.val, by omega⟩

theorem unique {n : ℕ} : Function.Injective (evaluate (n:=n)) := by
  intro c d same
  have step (j : ℕ) : ∀ h : j<n,c ⟨j,h⟩=d ⟨j,h⟩ := by
    induction j using Nat.strong_induction_on with
    | h j prev =>
      intro hj
      have eq := congrFun same (⟨j,hj⟩ : Fin n)
      simp only [evaluate,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,
        Nat.choose_self,Nat.cast_one,one_mul] at eq
      have prior (i : Fin j) : c ⟨i.val,by omega⟩=d ⟨i.val,by omega⟩ := prev _ i.isLt _
      simpa only [prior,add_right_inj] using eq
  funext i
  exact step i.val i.isLt

variable {f k t : ℕ}
local notation "N" => 256*R k t
local notation "e" => (k+1+t)
variable (p : Stock f k t) (pkt : CrossingPacket f k t) (b : Bool)

noncomputable def samples (j : Fin N) : ℚ :=
  (FullRootKernel.entry₂ e (atRow p) (idx b j)).val

noncomputable def table (p : Stock f k t) (pkt : CrossingPacket f k t) (b : Bool) (i : Fin N) : ℚ :=
  (StockRowKernel.incoming p (pkt,b,i)).val

/-- Every complete table reconstructing the actual retained crossing row is
the one read by the SAT packet tensor, at even and odd degrees alike. -/
theorem identifies (g : p.2.1 0=63) (same : pkt.val=name p)
    (dst : (if b then (pkt.val.1 0).val.1.2 else (pkt.val.1 0).val.1.1)=63)
    (c : Fin N → ℚ) :
    evaluate c=samples p b ↔ c=table p pkt b := by
  have actual : evaluate (table p pkt b)=samples p b := by
    funext j
    exact (PacketExpansion.expansion p g pkt b same dst j).symm
  exact ⟨fun h => unique (h.trans actual.symm),fun h => h ▸ actual⟩

theorem valuation (g : p.2.1 0=63) (same : pkt.val=name p)
    (dst : (if b then (pkt.val.1 0).val.1.2 else (pkt.val.1 0).val.1.1)=63)
    (c : Fin N → ℚ) (reconstructs : evaluate c=samples p b) (i : Fin N) :
    ∃ z : StrongRows.localRat, LocalParity.reduce z=1 ∧
      c i=(2:ℚ)^(e+10+i.val+padicValNat 2 i.val.factorial)*z.val := by
  rw [(identifies p pkt b g same dst c).mp reconstructs]
  let y := (if b then 1 else 0 : ℤ)
  obtain ⟨z,unit,eq⟩ := EveryNewtonWeight.coefficient_weight e i.val
    ((CauchyReference.size e:ℤ)+(((atRow p).val:ℤ)-y)/2)
  refine ⟨z,unit,?_⟩
  unfold table StockRowKernel.incoming
  rw [ite_eq_left ⟨same,dst⟩,eq]
  rfl

end ElevenTwenty.UniquePacketNewton
#print axioms ElevenTwenty.UniquePacketNewton.identifies
#print axioms ElevenTwenty.UniquePacketNewton.valuation
