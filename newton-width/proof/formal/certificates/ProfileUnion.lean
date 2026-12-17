import certificates.InventoryRootBudget

namespace ElevenTwenty.ProfileUnion
open Finset InventoryRootBudget InstalledSlope CoreStockLabels MatchedAssignments
open PacketSliceWords Real
open scoped Classical
attribute [local irreducible] Nat.pow ZMod
set_option maxRecDepth 8192
variable {X J : Type} [Finite X] [Fintype J]

theorem card_union (p : X → Prop) (q : J → X → Prop) (cover : ∀ x,p x → ∃ j,q j x) :
    Nat.card {x // p x}≤∑ j,Nat.card {x // q j x} := by
  classical
  let choose (x : {x // p x}) := (cover x.val x.property).choose
  let place (x : {x // p x}) : Σ j,{x // q j x} :=
    ⟨choose x,⟨x.val,(cover x.val x.property).choose_spec⟩⟩
  have inject : Function.Injective place := fun _ _ h =>
    Subtype.ext (congrArg (fun s : Σ j,{x // q j x} => s.2.val) h)
  simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective place inject

theorem fixed_fiber {d p r : ℝ} (hd : 0≤d) (hit : X → Prop) (group : J → X → Prop)
    (cover : ∀ x,hit x → ∃ j,group j x)
    (each : ∀ j,(Nat.card {x // group j x}:ℝ)≤r*d)
    (fee : Fintype.card J*r≤p) :
    (Nat.card {x // hit x}:ℝ)≤p*d := by
  have h : (Nat.card {x // hit x}:ℝ)≤∑ j,(Nat.card {x // group j x}:ℝ) := by
    exact_mod_cast card_union hit group cover
  apply h.trans
  have s := sum_le_sum (s:=univ) (fun j _ => each j)
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_assoc] at s
  exact s.trans (mul_le_mul_of_nonneg_right fee hd)

variable (f k t : ℕ)
abbrev Code := (Key k (t+8) × Symbol) × Symbol → Fin (Fintype.card (Gadget (Vertex f k t) × Fin 140)+1)
theorem payment :
    (Fintype.card (Code f k t):ℝ)*exp (-((m f k t:ℝ)/16384+profileBits f k t)*log 2)≤
      exp (-((m f k t:ℝ)/16384)*log 2) := by
  let P := cells k t
  let n := Fintype.card (Gadget (Vertex f k t) × Fin 140)
  have sym : Fintype.card Symbol=16 := by simp [Symbol,ZMod.card]
  have bits : Fintype.card ((Key k (t+8) × Symbol) × Symbol)=256*P := by
    rw [Fintype.card_prod,Fintype.card_prod,sym]; change P*16*16=_; ring
  have code : Fintype.card (Code f k t)=(n+1)^(256*P) := by unfold Code; rw [Fintype.card_fun,Fintype.card_fin,bits]
  have paid := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (logs f k t)
  change log ((n:ℝ)+1)≤_*log 2 at paid
  have fee : ((n:ℝ)+1)^(256*P)≤exp ((profileBits f k t:ℝ)*log 2) := by
    rw [←exp_log (by positivity : 0<((n:ℝ)+1)^(256*P)),log_pow,exp_le_exp]
    simp only [profileBits,Nat.cast_mul,Nat.cast_ofNat,P]
    nlinarith only [mul_le_mul_of_nonneg_left paid (by positivity : 0≤256*(cells k t:ℝ))]
  rw [code,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right fee (exp_pos _).le).trans
  rw [←exp_add]; apply le_of_eq; congr 1; ring

end ElevenTwenty.ProfileUnion
#print axioms ElevenTwenty.ProfileUnion.card_union
#print axioms ElevenTwenty.ProfileUnion.fixed_fiber
#print axioms ElevenTwenty.ProfileUnion.payment
