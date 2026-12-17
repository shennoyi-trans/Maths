import certificates.AmbientPackets

namespace ElevenTwenty.PacketLoad
open StockInstallation StockAddress AmbientPackets
open scoped Classical

def symbol {a b : ℕ} (row : Bool) (i : Fin (a+1)) (v : Stock a b) : Fin 64 :=
  if row then v.2.1 i else v.1 i

private def permute (a b : ℕ) (side : Bool) (p : Equiv.Perm (Fin 64)) : Equiv.Perm (Normal a b) :=
  let words := Equiv.arrowCongr (Equiv.refl (Fin (a+1))) p
  if side then Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr words (Equiv.refl _))
  else Equiv.prodCongr words (Equiv.refl _)

private noncomputable def fiber {a b : ℕ} (row : Bool) (i : Fin (a+1)) (j h : Fin 64) :
    {v : Stock a b // symbol row i v=j} ≃ {v : Stock a b // symbol row i v=h} := by
  let p := Equiv.swap j h
  let move := ((normal a b).trans (permute a b row p)).trans (normal a b).symm
  have read (z : Stock a b) : symbol row i (move z)=p (symbol row i z) := by
    have hh := (normal a b).apply_symm_apply (permute a b row p (normal a b z))
    cases row
    · exact congrArg (fun v : Normal a b => v.1 i) hh
    · exact congrArg (fun v : Normal a b => v.2.1 i) hh
  exact move.subtypeEquiv (fun z => by
    rw [read,←Equiv.swap_apply_left j h]
    exact p.injective.eq_iff.symm)

/-- Both label sides have exactly M/64 actual endpoints for every digit and symbol. -/
theorem exact_load {a b : ℕ} (row : Bool) (i : Fin (a+1)) (j : Fin 64) :
    Fintype.card (Stock a b)=64*Fintype.card {v : Stock a b // symbol row i v=j} := by
  calc
    Fintype.card (Stock a b) = Fintype.card (Σ h : Fin 64,{v : Stock a b // symbol row i v=h}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv (symbol row i))).symm
    _ = ∑ h : Fin 64,Fintype.card {v : Stock a b // symbol row i v=h} := Fintype.card_sigma
    _ = ∑ _h : Fin 64,Fintype.card {v : Stock a b // symbol row i v=j} :=
      Finset.sum_congr rfl (fun h _ => Fintype.card_congr (fiber row i h j))
    _ = _ := by simp

/-- All L slots of each packet are occupied. -/
theorem exact_packets (a b : ℕ) :
    Fintype.card (Stock a b)=Fintype.card (Names a b)*2^(a+1) := by
  have h := Fintype.card_congr (layout a b)
  simpa [ResidualPairs.Bits] using h

end ElevenTwenty.PacketLoad
#print axioms ElevenTwenty.PacketLoad.exact_load
#print axioms ElevenTwenty.PacketLoad.exact_packets
