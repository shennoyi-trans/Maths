import certificates.WalshTransport
import certificates.WalshLanes
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin

namespace ElevenTwenty.WalshSamples
open PhysicalWalsh WalshTransport WalshLanes
set_option exponentiation.threshold 22000

def ringOps (R : Type) [CommRing R] : Arithmetic R := ⟨0,1,(· + ·),(· - ·),(· * ·)⟩
def raw (g : ℤ) (b : Nat → ℤ) (m : Fin 16) := walsh (ringOps ℤ) g b m
def shiftOne (j p : Nat) : ℤ := if j=p then 3 else 2
def shiftPair (i j p : Nat) : ℤ := if p=i ∨ p=j then 3 else 2

private theorem castHom (k : Nat) :
    Hom (ringOps ℤ) (ringOps (ZMod k)) (Int.castRingHom (ZMod k)) where
  deflt := by cases k <;> rfl
  one := by simp [ringOps]
  zero := by simp [ringOps]
  add := by intro x y; simp [ringOps]
  sub := by intro x y; simp [ringOps]
  mul := by intro x y; simp [ringOps]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem valHom : Hom (ringOps (ZMod 64)) mod64 (fun x : ZMod 64 => x.val) where
  deflt := rfl
  one := rfl
  zero := rfl
  add := by decide +kernel
  sub := by decide +kernel
  mul := by decide +kernel

theorem base_value (m : Fin 16) (g : ℤ) :
    (raw g (fun _ => 2) m : ZMod 64).val = baseSample (g : ZMod 64).val m := by
  have hc := walsh_map (castHom 64) g (fun _ => 2) m
  have hv := walsh_map valHom (g : ZMod 64) (fun _ => (2:ZMod 64)) m
  change walsh (ringOps (ZMod 64)) _ (fun _ => 2) m = _ at hc
  exact (congrArg ZMod.val hc.symm).trans hv.symm

private def lane8 (i : Fin 141) (x : Planes) : ZMod 8 := WalshLanes.read i x

private theorem readHom (i : Fin 141) :
    Hom mod8 (ringOps (ZMod 8)) (lane8 i) where
  deflt := by change WalshLanes.read i ⟨0,0,0⟩ = 0; simp [WalshLanes.read,decode]
  one := by change WalshLanes.read i ⟨lanes,0,0⟩ = 1; simp only [WalshLanes.read,lanes,Nat.testBit_two_pow_sub_one,i.isLt,decide_true,Nat.zero_testBit]; rfl
  zero := by change WalshLanes.read i ⟨0,0,0⟩ = 0; simp [WalshLanes.read,decode]
  add := read_plus i
  mul := read_times i
  sub := by
    intro x y
    change read i (plus x (neg y)) = read i x - read i y
    rw [read_plus,read_neg]
    exact (show ∀ a b : Fin 8, a + -b = a-b by decide) _ _

theorem singleton_sample (m : Fin 16) (j : Fin 140) (high : Bool) :
    (raw (if high then 7 else 3) (shiftOne j) m : ZMod 8) = 0 := by
  let i : Fin 141 := ⟨j.val,by omega⟩
  let g : Planes := ⟨lanes,lanes,if high then lanes else 0⟩
  let b (p : Nat) : Planes := ⟨2^p,lanes,0⟩
  let actual : ℤ := if high then 7 else 3
  have hg : lane8 i g = Int.castRingHom (ZMod 8) actual := by
    cases high <;> simp only [lane8,WalshLanes.read,g,lanes,Nat.testBit_two_pow_sub_one,i.isLt,
      decide_true,Bool.false_eq_true,↓reduceIte,Nat.zero_testBit] <;> rfl
  have hb : lane8 i ∘ b =
      (Int.castRingHom (ZMod 8)) ∘ shiftOne j := by
    funext p
    simp only [Function.comp_apply,lane8,WalshLanes.read,b,lanes,Nat.testBit_two_pow_sub_one,i.isLt,
      decide_true,Nat.zero_testBit,Nat.testBit_two_pow,shiftOne]
    by_cases h : p=j.val <;> simp [i,h,eq_comm,decode] <;> rfl
  have e := congrArg₂ (fun a c => walsh (ringOps (ZMod 8)) a c m) hg hb
  exact (walsh_map (castHom 8) actual (shiftOne j) m).symm.trans
    (e.symm.trans ((walsh_map (readHom i) g b m).trans (all_single_responses high m i)))

private def bit (j word : Nat) : ZMod 2 := if word.testBit j then 1 else 0
private theorem bitHom (l : Nat) (hl : l<140*140) : Hom mod2 (ringOps (ZMod 2)) (bit l) where
  deflt := by change (if (0:Nat).testBit l then (1:ZMod 2) else 0)=0; simp
  zero := by simp [bit,mod2,ringOps]
  one := by
    change (if square.testBit l then (1:ZMod 2) else 0)=1
    simp only [square,Nat.testBit_two_pow_sub_one,hl,decide_true,↓reduceIte]
  add := by
    intro x y
    simp only [bit,mod2,ringOps,Nat.testBit_xor]
    cases x.testBit l <;> cases y.testBit l <;> decide
  sub := by
    intro x y
    simp only [bit,mod2,ringOps,Nat.testBit_xor]
    cases x.testBit l <;> cases y.testBit l <;> decide
  mul := by
    intro x y
    simp only [bit,mod2,ringOps,Nat.testBit_and]
    cases x.testBit l <;> cases y.testBit l <;> decide

private def pairBias (i j : Fin 140) (p : Nat) : ℤ :=
  if p<140 then shiftPair i j p else if (flips p).testBit (140*i.val+j.val) then 3 else 2

deriving instance DecidableEq for Factor
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem mask_factors : (List.range 16).all (fun m => decide
    (physicalFactors mod2 square flips m = physicalFactors mod2 square flips 0)) = true := by decide +kernel

private theorem same_inputs {R} [Inhabited R] (r : Arithmetic R) (g : R) (b : Nat → R)
    (m n : Nat) (h : physicalFactors r g b m=physicalFactors r g b n) :
    walsh r g b m=walsh r g b n := by unfold walsh; rw [h]

private theorem pair_aux (m : Fin 16) (i j : Fin 140) :
    (raw 3 (pairBias i j) m : ZMod 2) = 0 := by
  let l := 140*i.val+j.val
  have hl : l<140*140 := by dsimp [l]; omega
  have hg : bit l square = ((3:ℤ):ZMod 2) := by
    simp only [bit,square,Nat.testBit_two_pow_sub_one,hl,decide_true,↓reduceIte]; decide
  have hb : bit l ∘ flips = Int.castRingHom (ZMod 2) ∘ pairBias i j := by
    funext p
    by_cases h : p<140
    · let q : Fin 140 := ⟨p,h⟩
      have e := flips_read i j q
      change (flips p).testBit l = decide (q=i ∨ q=j) at e
      simp only [Function.comp_apply,bit,e,pairBias,h,↓reduceIte,shiftPair,Fin.ext_iff]
      by_cases k : p=i.val ∨ p=j.val <;> simp [k,q] <;> decide
    · cases k : (flips p).testBit l <;> simp [bit,pairBias,h,l] at k ⊢ <;> simp [k] <;> decide
  have ht := walsh_map (bitHom l hl) square flips m
  have e := congrArg₂ (fun a c => walsh (ringOps (ZMod 2)) a c m) hg hb
  have hm : walsh mod2 square flips m = 0 := by
    have eq := of_decide_eq_true (List.all_eq_true.mp mask_factors m (List.mem_range.mpr m.isLt))
    exact (same_inputs mod2 square flips m 0 eq).trans pair_table
  rw [hm] at ht
  exact (walsh_map (castHom 2) 3 (pairBias i j) m).symm.trans (e.symm.trans
    (ht.trans (by simp [bit])))

private def valid : Term → Bool
  | .zero | .one | .slope => true
  | .port i => decide (i<140)
  | .add x y | .sub x y | .mul x y => valid x && valid y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem all_ports : (List.range 16).all (fun m =>
    (primitiveTables m).all (fun t => t.table.toList.all valid)) = true := by decide +kernel

private theorem physical_congr {R} (r : Arithmetic R) (g : R) (b c : Nat → R)
    (h : ∀ p, p<140 → b p=c p) (m : Fin 16) : physicalFactors r g b m = physicalFactors r g c m := by
  have e (t : Term) : valid t=true → interpret r g b t=interpret r g c t := by
    induction t with
    | zero | one | slope => intro _; rfl
    | port p => exact fun hp => h p (of_decide_eq_true hp)
    | add x y hx hy | sub x y hx hy | mul x y hx hy =>
      intro hv
      have both := Bool.and_eq_true_iff.mp hv
      simp only [interpret,hx both.1,hy both.2]
  apply List.map_congr_left
  intro t ht
  have vt := List.all_eq_true.mp (List.all_eq_true.mp all_ports m (List.mem_range.mpr m.isLt)) t ht
  unfold mapped
  congr 1
  apply Array.ext
  · simp
  · intro i hi _
    simp only [Array.getElem_map]
    apply e
    apply List.all_eq_true.mp vt
    exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

theorem pair_sample (m : Fin 16) (i j : Fin 140) :
    (raw 3 (shiftPair i j) m : ZMod 2) = 0 := by
  have hc := physical_congr (ringOps ℤ) 3 (shiftPair i j) (pairBias i j)
    (fun p hp => by simp [pairBias,hp]) m
  have same : raw 3 (shiftPair i j) m = raw 3 (pairBias i j) m := by
    unfold raw walsh
    rw [hc]
  rw [same]
  exact pair_aux m i j

end ElevenTwenty.WalshSamples
#print axioms ElevenTwenty.WalshSamples.singleton_sample
#print axioms ElevenTwenty.WalshSamples.pair_sample
#print axioms ElevenTwenty.WalshSamples.base_value
#print axioms ElevenTwenty.WalshSamples.all_ports
