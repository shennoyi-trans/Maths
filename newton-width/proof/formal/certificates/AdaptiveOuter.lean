import certificates.InstalledSlope
import certificates.OuterSlotSum
import certificates.DescriptionTail

namespace ElevenTwenty.AdaptiveOuter
open InstalledSlope TorusRoleFibers CoreStockLabels RolePackets OuterSlotSum PacketSliceWords
open OuterDeviation Finset
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {f k t : ℕ}
local notation "xexp" => 6*(k+(t+8))
local notation "yexp" => f+13*(k+(t+8))
local notation "W" => Cycles xexp yexp 4
local notation "V" => Vertex f k t
local notation "N" => Fintype.card V
local notation "C" => Key k (t+8) × Symbol
variable (layout : InstalledRoot.Shuffle RepairedForms.codec f k t)

noncomputable def observation (w : W) (s : Fin 3 × V) : Pair :=
  let e := repaired layout s.1
  let z := e s.2
  pairAt e (readRole xexp yexp 4 s.1 w) z.1 z.2
noncomputable def cell (w : W) (s : Fin 3 × V) : C := (keys s.1 s.2,(observation layout w s).1)
noncomputable def out (w : W) (s : Fin 3 × V) := (observation layout w s).2
noncomputable def lookup (b : C → Symbol → ℝ) (r : Fin 3)
    (s : Packets (RepairedRank.groups f k t) r × Fin (2^k)) (v : Pair) :=
  b (keys (f:=f) (k:=k) (t:=t) r ((repaired layout r).symm s),v.1) v.2

theorem regroup (b : C → Symbol → ℝ) (w : W) :
    PoolTable.score (cell layout w) (out layout w) b=
      ∑ i,allSlots (repaired layout) (fun r j => value (lookup layout b r j)) i (readRole xexp yexp 4 i w) := by
  classical
  unfold PoolTable.score
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  let e := repaired layout r
  let term (s : Packets (RepairedRank.groups f k t) r × Fin (2^k)) :=
    value (lookup layout b r s) (pairAt e (readRole xexp yexp 4 r w) s.1 s.2)
  have eq (v : V) : b (cell layout w (r,v)) (out layout w (r,v))-
       (∑ y,b (cell layout w (r,v)) y)/(Fintype.card Symbol:ℝ)=term (e v) := by
    simp only [term,value,OuterSlotSum.mean,lookup,cell,out,observation,e,Equiv.symm_apply_apply]
  simp only [eq]
  rw [Equiv.sum_comp e term,Fintype.sum_prod_type]; rfl

private theorem fixed (b : C → Symbol → ℝ) (bound : ∀ i j,0≤b i j ∧ b i j≤1) (hk : 16≤k) :
    let m : ℝ := 3*N
    chance (fun w => 3*m/65536≤PoolTable.score (cell layout w) (out layout w) b) ≤
      ∑ r : Fin 3,∑ _ : Fin k,(2:ℝ)^(4*(orbitCount xexp yexp r-1))*Real.exp (-(49*(m/32768)^2/(1728*m))) := by
  intro m
  let tab := lookup layout b
  let cent := fun i j => value (tab i j)
  let read := fun i (w : W) => readRole xexp yexp 4 i w
  have range (i j a) : 0≤tab i j a ∧ tab i j a≤1 := bound _ _
  have cap := full_table (repaired layout) read tab range (m/32768)
  have positiveBound := OuterSlotSum.installed layout (by omega : 0<k) cent
    (fun i j => (conditions _ (range i j)).1) (fun i j => (conditions _ (range i j)).2)
    (show 0≤m/32768 by dsimp [m]; positivity)
  apply (DescriptionTail.chance_mono _ _ ?_).trans (cap.trans positiveBound)
  intro w hw
  rw [regroup] at hw
  have zero := zero_count (repaired layout)
  let n := ∑ i,Fintype.card (Packets (RepairedRank.groups f k t) i)
  change n*2^k=3*N at zero
  have fund : (n:ℝ)*65536≤m := by
    dsimp only [m]
    exact_mod_cast (Nat.mul_le_mul_left n ((by decide : 65536≤2^16).trans (Nat.pow_le_pow_right (by decide) hk))).trans_eq zero
  have sz : (∑ i,(Fintype.card (Packets (RepairedRank.groups f k t) i):ℝ))=(n:ℝ) := by simp only [n,Nat.cast_sum]
  rw [sz]
  exact le_trans (by linarith only [fund] : (n:ℝ)+m/32768≤3*m/65536) hw

private theorem boardcost (hk : 16≤k) :
    let m : ℝ := 3*N
    let J := C × Symbol → Bool
    (Fintype.card J:ℝ)*((k:ℝ)*∑ r : Fin 3,(2:ℝ)^(4*(orbitCount xexp yexp r-1)))≤Real.exp (Real.log 2*m/2^45) := by
  intro m J
  let d := k+(t+8)
  let X := 2^xexp
  let Y := 2^yexp
  let P := Fintype.card (Key k (t+8))
  have sz : N=X*Y := by simp only [Vertex,RepairedRoot.loc,TorusAdjacency.Location,Fintype.card_prod,ZMod.card]; rfl
  have xy : X≤Y := Nat.pow_le_pow_right (by decide) (by omega)
  have g (r : Fin 3) : orbitCount xexp yexp r-1≤Y := by
    have b (a b c : ℕ) (h₀ : a≤b) (h₁ : c≤b) (i : Fin 3) : (![a,b,c] i:ℕ)-1≤b := by
      fin_cases i <;> simp <;> omega
    exact b _ _ _ ((Nat.gcd_le_left _ (show 0<X by dsimp [X]; positivity)).trans xy) xy r
  have layers : 3*k≤2^(2*d) := by
    have a : k≤2^d := (show k≤d by dsimp [d]; omega).trans (Nat.lt_two_pow_self.le)
    have b : 3≤2^d := (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
    rw [two_mul,pow_add]; exact Nat.mul_le_mul b a
  have h := PoolTable.overhead_bits k (t+8) f (by omega)
  change (256*P+2*d+4*Y)*2^45≤3*X*Y at h
  have jc : Fintype.card J=2^(256*P) := by
    have card : Fintype.card Symbol=16 := by simp [Symbol,ZMod.card]
    change Fintype.card ((Key k (t+8) × Symbol) × Symbol → Bool)=_
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_prod,card]
    change 2^(P*16*16)=2^(256*P); congr 1; ring
  have role (i : Fin 3) : (2:ℝ)^(4*(orbitCount xexp yexp i-1))≤2^(4*Y) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (g i))
  have all := sum_le_sum (s:=univ) (fun i _ => role i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at all
  have layers' : (3:ℝ)*k≤2^(2*d) := by exact_mod_cast layers
  have hb : (((256*P+2*d+4*Y:ℕ):ℝ)*2^45)≤m := by
    have hn : (256*P+2*d+4*Y)*2^45≤3*N := by rw [sz,←Nat.mul_assoc 3]; exact h
    dsimp only [m]; exact_mod_cast hn
  rw [jc,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 2^(256*P)*((k:ℝ)*(3*2^(4*Y))) := by gcongr
    _ = 2^(256*P)*((3*(k:ℝ))*2^(4*Y)) := by ring
    _ ≤ 2^(256*P)*(2^(2*d)*2^(4*Y)) := by gcongr
    _ = (2:ℝ)^(256*P+2*d+4*Y) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      rw [←Real.exp_log (by positivity : 0<(2:ℝ)^(256*P+2*d+4*Y)),Real.log_pow,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right hb (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

/-- The score reads the complete installed key, the outer physical symbol,
    and its actual Pascal image. The table can be selected after all cycles. -/
theorem installed (hk : 16≤k) :
    let m : ℝ := 3*N
    chance (fun w => ∃ b : C → Symbol → ℝ,(∀ i j,0≤b i j ∧ b i j≤1) ∧
      3*m/65536≤PoolTable.score (cell layout w) (out layout w) b)≤Real.exp (-(Real.log 2*m/2^35)) := by
  intro m
  let mask := fun (a : C × Symbol → Bool) (i : C) (j : Symbol) => if a (i,j) then (1:ℝ) else 0
  let ev := fun a w => 3*m/65536≤PoolTable.score (cell layout w) (out layout w) (mask a)
  have cover (w : W) (hw : ∃ b : C → Symbol → ℝ,(∀ i j,0≤b i j ∧ b i j≤1) ∧
        3*m/65536≤PoolTable.score (cell layout w) (out layout w) b) : ∃ a,ev a w := by
    obtain ⟨b,range,h⟩ := hw
    obtain ⟨a,le⟩ := PoolTable.dominates (cell layout w) (out layout w) b range
    exact ⟨a,h.trans le⟩
  apply (DescriptionTail.chance_mono _ _ cover).trans
  apply OuterSlotSum.simultaneous (m:=m) (by dsimp [m]; positivity) k
    (fun r => (2:ℝ)^(4*(orbitCount xexp yexp r-1))) ev _ (boardcost hk)
  intro a
  exact fixed layout _ (fun _ _ => by unfold mask; split <;> norm_num) hk

end ElevenTwenty.AdaptiveOuter
#print axioms ElevenTwenty.AdaptiveOuter.regroup
#print axioms ElevenTwenty.AdaptiveOuter.installed
