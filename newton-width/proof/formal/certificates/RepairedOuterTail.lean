import certificates.PacketConcentration
import certificates.RolePackets

namespace ElevenTwenty.RepairedOuterTail
open TorusAdjacency TorusRoleFibers OuterDeviation PascalSliceLaw PacketSliceWords
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def half (k r : ℕ) := 2^(k-r-1)
instance (k r : ℕ) : NeZero (half k r) := ⟨by unfold half; positivity⟩

variable {V : Type} {P : Fin 3 → Type} {k : ℕ}
  (blocks : (i : Fin 3) → V ≃ P i × Fin (2^k))
  (test : ∀ i, P i × Fin (2^k) → Pair → ℝ)

def shifted (i : Fin 3) {r : ℕ} (hr : r<k) : V ≃ P i × Slots r (half k r) :=
  (blocks i).trans (Equiv.prodCongr (Equiv.refl _) (finCongr (dyadic_length hr).symm))

def entry (i : Fin 3) {r : ℕ} (hr : r<k) (j : P i × Fin (half k r)) :=
  test i (j.1,Fin.cast (dyadic_length hr) (selected r (half k r) j.2))

noncomputable def score [∀ i,Fintype (P i)] (i : Fin 3) (r : ℕ) (w : Fin 4 → V → Bit) : ℝ :=
  if hr : r<k then ∑ j, entry test i hr j (PacketConcentration.paired r (half k r) (shifted blocks i hr) w j)
  else 0

include blocks in
private theorem mass [Fintype V] [∀ i,Fintype (P i)] (i : Fin 3) {r : ℕ} (hr : r<k) :
    (Fintype.card (P i × Fin (half k r)) : ℝ) =
      (3*Fintype.card V)/(3*2^(r+1)) := by
  have count := Fintype.card_congr (blocks i)
  rw [Fintype.card_prod,Fintype.card_fin] at count
  have size : half k r * 2^(r+1) = 2^k := by
    rw [← dyadic_length hr,pow_succ]
    unfold half
    ring
  have ns : Fintype.card (P i × Fin (half k r))*2^(r+1)=Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,size,count]
  have scaled : (Fintype.card (P i × Fin (half k r)):ℝ)*2^(r+1)=Fintype.card V := by exact_mod_cast ns
  apply (eq_div_iff (by positivity)).mpr
  linarith only [scaled]

private theorem one_layer [Fintype V] [Nonempty V] [∀ i,Fintype (P i)]
    (bound : ∀ i s a, |test i s a|≤1) (center : ∀ i s, ∑ a, test i s a=0)
    {t : ℝ} (ht : 0≤t) :
    ∀ i (r : Fin k), chance (fun w => (t/3)*DyadicDeviation.weight r ≤ score blocks test i r w) ≤
      Real.exp (-(((t/3)*DyadicDeviation.weight r)^2/(2*((3*Fintype.card V)/(3*2^(r.val+1)))))) := by
  intro i r
  let _ : Nonempty (P i) := ⟨(blocks i (Classical.arbitrary V)).1⟩
  have single := PacketConcentration.iid_tail r (half k r) (shifted blocks i r.isLt)
    (entry test i r.isLt) (fun j => bound i _) (fun j => center i _)
    (t:=(t/3)*DyadicDeviation.weight r) (by unfold DyadicDeviation.weight; positivity)
  rw [mass blocks i r.isLt] at single
  simp only [score,r.isLt,↓reduceDIte]
  exact single

theorem physical_tail {x y : ℕ} [∀ i,Fintype (P i)]
    (blk : (i : Fin 3) → Location x y ≃ P i × Fin (2^k)) (hk : 0<k)
    (bound : ∀ i s a, |test i s a|≤1) (center : ∀ i s, ∑ a, test i s a=0)
    {t : ℝ} (ht : 0≤t) :
    chance (fun v : Cycles x y 4 => t ≤ ∑ i, ∑ r ∈ Finset.range k, score blk test i r (readRole x y 4 i v)) ≤
      ∑ i : Fin 3, ∑ _ : Fin k, (2:ℝ)^(4*(orbitCount x y i-1))*
        Real.exp (-(49*t^2/(1728*(3*Fintype.card (Location x y))))) :=
  physical x y 4 k hk (3*Fintype.card (Location x y)) t (by positivity) ht (score blk test)
    (one_layer blk test bound center ht)

open PacketColumns RepairedRoot RolePackets in
theorem installed {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (hk : 0<k)
    (table : ∀ i, Packets (RepairedRank.groups f k t) i × Fin (2^k) → Pair → ℝ)
    (bound : ∀ i j a, |table i j a|≤1) (center : ∀ i j, ∑ a, table i j a=0)
    {d : ℝ} (hd : 0≤d) :
    let x := 6*(k+(t+8))
    let y := f+13*(k+(t+8))
    chance (fun v : Cycles x y 4 => d ≤ ∑ i, ∑ r ∈ Finset.range k,
      score (repaired s) table i r (readRole x y 4 i v)) ≤
      ∑ i : Fin 3, ∑ _ : Fin k, (2:ℝ)^(4*(orbitCount x y i-1))*
        Real.exp (-(49*d^2/(1728*(3*Fintype.card (Location x y))))) :=
  physical_tail table (repaired s) hk bound center hd

end ElevenTwenty.RepairedOuterTail
#print axioms ElevenTwenty.RepairedOuterTail.physical_tail
#print axioms ElevenTwenty.RepairedOuterTail.installed
