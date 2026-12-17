import certificates.PoolSpectrum
import certificates.PoolCorrelation
import certificates.RepairedMatching

namespace ElevenTwenty.InstalledSpectrum
open PoolVariance PoolCoordinates PoolSpectrum RootDigits SlotExchange
open CoreStockLabels RepairedRoot
set_option maxRecDepth 8192
attribute [local irreducible] Nat.pow ZMod
attribute [local irreducible] Gap

abbrev Reading := (Label × Label) × Bool

noncomputable def assembleKey {k h : ℕ} (r : Fin 3)
    (p : (Unit × (Fin h → Reading)) × (Fin k → Reading)) : Key k h :=
  ((tag r,(fun j => (p.1.2 j).1,(word h).symm (fun j => (p.1.2 j).2)),
    fun j => (p.2 j).1),(word k).symm (fun j => (p.2 j).2))

/-- The full role, type, high pairs and orientation, low pairs and slot at a left vertex. -/
theorem source_gap (f k t : ℕ) :
    Gap (fun i (z : loc f (k+(t+8))) =>
      RepairedMatching.sourceKey (f:=f) (k:=k) (t:=t) (LeftPackets.leftPort z i)) := by
  have rep : Gap (fun (_ : Fin 3) (_ : Fin (2^f)) => ()) := by
    unfold Gap; intro F; simp only [var_const,Finset.sum_const_zero,mul_zero,le_refl]
  let obs (n : ℕ) := fun i (s : Fin n → Digit) j => physical i (s j)
  have high := product (u:=fun (_ : Fin 3) (_ : Fin (2^f)) => ()) (v:=obs (t+8))
    rep (growing_gap (t+8))
  have both := product (u:=fun i (s : RootPlacement.UpperData f (t+8)) => ((),obs (t+8) i s.2))
    (v:=obs k) high (growing_gap k)
  have keys := post both (assembleKey (k:=k) (h:=t+8))
  exact pre (obs:=fun i s => assembleKey i (((),obs (t+8) i s.1.2),obs k i s.2)) (decomp f k (t+8)) keys

end ElevenTwenty.InstalledSpectrum
#print axioms ElevenTwenty.InstalledSpectrum.source_gap
