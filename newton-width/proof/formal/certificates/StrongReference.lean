import certificates.StrongRows
import certificates.StrongAverage
import certificates.BoundaryShift

namespace ElevenTwenty.StrongReference
open StrongRows StrongAverage BoundaryFourier WalshMultiaffine WalshSamples
  PhysicalWalsh PhysicalBias SignWick SignAverage BoundaryShift

variable {R : Type} [CommRing R] [Inhabited R]

private theorem conditional_sum (hz : (0:R)=default)
    (reg : Function.Injective (fun t : R => 16*t)) (g : R)
    (n : Port → ℕ) (w : ∀ p, Fin (n p) → R) (d : Port → R) (y : Row 4) :
    (∑ x : ∀ p, Row (n p),
      conditional g (bias (fun p => d p + occupation (w p) (x p))) y) =
    (∏ p, (Fintype.card (Row (n p)):R)) *
      conditional g (bias (fun p => d p + ∑ j, w p j)) y := by
  let C := ∏ p, (Fintype.card (Row (n p)):R)
  let F (x : ∀ p, Row (n p)) := conditional g (bias (fun p => d p + occupation (w p) (x p)))
  let G := conditional g (bias (fun p => d p + ∑ j, w p j))
  have transform (z : Row 4) : (∑ x, eval (F x) z) = C*eval G z := by
    simp only [F,G,conditional_walsh]
    exact occupied_walsh hz (mask z) g n w d
  have sq (f : Row 4 → R) : eval (eval f) y = 16*f y := by
    simpa only [show (2:R)^4=16 by norm_num] using WalshInverse.square_transform f y
  apply reg
  change 16*(∑ x, F x y) = 16*(C*G y)
  rw [Finset.mul_sum,mul_left_comm 16 C]
  simp_rw [← sq]
  change (∑ x, ∑ z, eval (F x) z * (chi y z:R)) = C*∑ z, eval G z * (chi y z:R)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul,transform,mul_assoc]

def count (p : Port) : ℕ := if p.val<136 then 255 else 0
def index (p : Port) (i : Fin (count p)) : Fin 255 := ⟨i.val,by
  have h := i.isLt
  unfold count at h
  split at h <;> omega⟩

def weights (φ : localRat →+* R) (z : localRat) (b : Port → Fin 256)
    (p : Port) (i : Fin (count p)) : R :=
  φ ((3+4*z)*halfWeight (b p) (index p i))

omit [Inhabited R] in
private theorem mean (φ : localRat →+* R) (z : localRat) (b : Port → Fin 256)
    (p : Port) (hp : p.val<136) :
    ∃ δ : R, ∑ i, weights φ z b p i = 2+4*δ := by
  let q := (3+4*z)*∑ i, halfWeight (b p) i
  have eq : (q:ℚ) = (3+4*(z:ℚ))*bandMean (b p).val := by
    change (3+4*(z:ℚ))*(↑(∑ i, halfWeight (b p) i):ℚ) = _
    simp [weight_sum]
  have mem : ((q:ℚ)-2)/4∈localRat := by
    rw [eq]
    apply internal_bias _ _ _ (b p).isLt
    convert z.property using 1
    ring
  let δ : localRat := ⟨_,mem⟩
  have e : q=2+4*δ := by apply Subtype.ext; change (q:ℚ)=2+4*(((q:ℚ)-2)/4); ring
  refine ⟨φ δ,?_⟩
  have hcount : count p=255 := by simp [count,hp]
  let E := Fin.castOrderIso hcount
  have eidx (i : Fin (count p)) : index p i=E i := rfl
  simp only [weights,eidx]
  refine (Equiv.sum_comp E.toEquiv (fun i => φ ((3+4*z)*halfWeight (b p) i))).trans ?_
  simpa [q,Finset.mul_sum,show φ 2=2 from map_natCast φ 2,show φ 4=4 from map_natCast φ 4]
    using congrArg φ e

def base (v : Port → R) (p : Port) : R := if p.val<136 then 0 else v p

/-- One shared core bit per internal column is retained by the conditional
    gadget. Its private background uses exactly 255 original bits per internal
    port and zero per exposed port. Exposed values may share coefficients. -/
theorem strong_reference (hz : (0:R)=default)
    (reg : Function.Injective (fun t : R => 16*t))
    (φ : localRat →+* R) (z : localRat) (b : Port → Fin 256) (v : Port → R) :
    ∃ f : Row 4 → R, (∀ j, (2:R) ∣ f j-(target (mask j):R)) ∧
      ∀ y, (∑ x : ∀ p, Row (count p), conditional (3+4*φ z)
        (bias (fun p => (base v p-2) + occupation (weights φ z b p) (x p))) y) =
        (∏ p, (Fintype.card (Row (count p)):R))*eval f y := by
  classical
  let w := weights φ z b
  let D (p : Port) := (base v p-2) + ∑ i, w p i
  have has (p : Port) : ∃ δ : R, p.val<136 → D p=4*δ := by
    by_cases hp : p.val<136
    · obtain ⟨δ,hδ⟩ := mean φ z b p hp
      refine ⟨δ,fun _ => ?_⟩
      simp only [D,w,base,hp,↓reduceIte,hδ]; ring
    · exact ⟨0,fun h => (hp h).elim⟩
  choose δ hδ using has
  let c := bias (fun p => 4*δ p)
  let t (i : Fin 4) := bias D (136+i.val)-c (136+i.val)
  let changes : List (Fin 4 × R) := [(0,t 0),(1,t 1),(2,t 2),(3,t 3)]
  have after : changes.foldl (fun a k => alter a k.1 k.2) c = bias D := by
    funext k
    simp only [changes,List.foldl_cons,List.foldl_nil,alter,Fin.val_zero,Fin.val_one,
      Nat.add_zero]
    by_cases h : k<136
    · have hk : k<140 := by omega
      simp [show k≠136 by omega,show k≠137 by omega,show k≠138 by omega,
        show k≠139 by omega,c,bias,hk,hδ ⟨k,hk⟩ h]
    · by_cases hk : k<140
      · obtain rfl | rfl | rfl | rfl : k=136 ∨ k=137 ∨ k=138 ∨ k=139 := by omega
        all_goals simp [t]
      · simp [show k≠136 by omega,show k≠137 by omega,show k≠138 by omega,
          show k≠139 by omega,c,bias,hk]
  obtain ⟨f,hf,he⟩ := exposed_shifts hz reg (φ z) δ changes
  change eval f = conditional _ (changes.foldl _ c) at he
  rw [after] at he
  refine ⟨f,hf,fun y => ?_⟩
  rw [conditional_sum hz reg]
  exact congrArg (fun F : Row 4 → R => (∏ p, (Fintype.card (Row (count p)):R))*F y) he.symm

end ElevenTwenty.StrongReference
#print axioms ElevenTwenty.StrongReference.strong_reference
