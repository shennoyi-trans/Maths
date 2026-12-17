import certificates.CauchyReference
import certificates.WeakFourier

namespace ElevenTwenty.SharedReference
open SignWick SignAverage WeakFourier StrongRows StrongReference StrongAverage
  WalshMultiaffine BoundaryFourier PhysicalBias

variable {n : ℕ} {R : Type} [CommRing R]
local instance : Inhabited (signRing n R) := ⟨0⟩

def atSign (x : Row n) : signRing n R →+* R where
  toFun f := f.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def liftMask (p : Fin 4 → Fin n) (z : Row 4) : Row n :=
  fun i => ∑ j, if i=p j then z j else 0

theorem pull_character (p : Fin 4 → Fin n) (z : Row 4) (x : Row n) :
    chi x (liftMask p z) = chi (fun i => x (p i)) z := by
  unfold chi liftMask
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

def char (p : Fin 4 → Fin n) (z : Row 4) : signRing n R :=
  ⟨fun x => (chi x (liftMask p z):R),by
    change Integral _
    simpa using mass (liftMask p z) (1:R)⟩

def pulled (p : Fin 4 → Fin n) (f : Row 4 → signRing n R) :=
  ∑ z, f z*char p z
def core (p : Fin 4 → Fin n) : signRing n R := pulled p (fun z => (target (mask z):signRing n R))

private theorem pulled_at (p : Fin 4 → Fin n) (f : Row 4 → signRing n R) (x : Row n) :
    atSign x (eval f (fun i => x (p i))) = atSign x (pulled p f) := by
  simp only [pulled,eval,map_sum,map_mul,map_intCast]
  apply Finset.sum_congr rfl
  intro z _
  change _ = _ * (chi x (liftMask p z):R)
  rw [pull_character]

private theorem pulled_residue (p : Fin 4 → Fin n) (f : Row 4 → signRing n R)
    (h : ∀ z, (2:signRing n R) ∣ f z-PhysicalBias.target (mask z)) :
    ∃ q : signRing n R, pulled p f = core p + 2*q := by
  choose k hk using h
  refine ⟨pulled p k,?_⟩
  unfold core pulled
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  linear_combination char p z*hk z

abbrev State := (p : Port) → Row (count p)
def normalization (S : Type) [CommRing S] : S := ∏ p : Port, (2:S)^(count p)
noncomputable def privateValue {S : Type} [CommRing S] [Inhabited S]
    (ψ : localRat →+* S) (e : ℕ) (b : Port → Fin 256) (v : Port → S) (a : State) (y : Row 4) :=
  let z := CauchyReference.parameter e
  conditional (3+4*ψ z) (bias fun i => (base v i-2)+occupation (weights ψ z b i) (a i)) y

private theorem private_value_sum {S : Type} [CommRing S] [Inhabited S] (hz : (0:S)=default)
    (reg : Function.Injective (fun t : S => 16*t)) (ψ : localRat →+* S) (e : ℕ)
    (b : Port → Fin 256) (v : Port → S) :
    ∃ f : Row 4 → S, (∀ j, (2:S) ∣ f j-PhysicalBias.target (mask j)) ∧
      ∀ y, (∑ a, privateValue ψ e b v a y) = normalization S*eval f y := by
  simpa only [privateValue,normalization,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using CauchyReference.fourier S hz reg ψ e b v

/-- Every exposed true background bit is a coordinate of the same global
    cube. Repeated indices evaluate at the identical original assignment. -/
noncomputable def background (φ : localRat →+* R) (e : ℕ) (b : Fin 256)
    (j : Fin 255 → Fin n) : signRing n R :=
  ∑ i, constHom (φ ((3+4*CauchyReference.parameter e)*halfWeight b i)) *
    ⟨select (j i) 1,bit_integral (j i) 1⟩

theorem background_at (φ : localRat →+* R) (e : ℕ) (b : Fin 256)
    (j : Fin 255 → Fin n) (x : Row n) :
    atSign x (background φ e b j) =
    ∑ i, if x (j i)=1 then φ (2*((3+4*CauchyReference.parameter e)*halfWeight b i)) else 0 := by
  unfold background
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change φ _*(if x (j i)=1 then 2 else 0) = _
  split <;> simp [map_mul,show φ 2=2 from map_natCast φ 2,mul_comm]

private theorem product_lift {m : ℕ} (f g : Fin m → signRing n R) :
    ∃ q, (∏ i, (f i+2*g i)) = (∏ i, f i)+2*q := by
  have all (s : Finset (Fin m)) : ∃ q, (∏ i∈s, (f i+2*g i)) = (∏ i∈s, f i)+2*q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert a s hn ih =>
      obtain ⟨q,hq⟩ := ih
      rw [Finset.prod_insert hn,Finset.prod_insert hn,hq]
      exact ⟨f a*q+g a*((∏ i∈s, f i)+2*q),by ring⟩
  exact all _

def RawLaw {S : Type} [CommRing S] [Inhabited S] {m : ℕ} (ψ : localRat →+* S) (e : ℕ)
    (b : Fin m → Port → Fin 256) (v : Fin m → Port → S) (f : Fin m → Row 4 → S) : Prop :=
  ∀ y : Fin m → Row 4, (∑ a : Fin m → State, ∏ i,
    privateValue ψ e (b i) (v i) (a i) (y i)) = (normalization S)^m * ∏ i, eval (f i) (y i)

private theorem raw_network {S : Type} [CommRing S] [Inhabited S] (hz : (0:S)=default)
    (reg : Function.Injective (fun t : S => 16*t)) {m : ℕ} (ψ : localRat →+* S) (e : ℕ)
    (b : Fin m → Port → Fin 256) (v : Fin m → Port → S) :
    ∃ f : Fin m → Row 4 → S, (∀ i j, (2:S) ∣ f i j-PhysicalBias.target (mask j)) ∧
      RawLaw ψ e b v f := by
  classical
  choose f hf hr using (fun i => private_value_sum hz reg ψ e (b i) (v i))
  refine ⟨f,hf,fun y => ?_⟩
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : State) => privateValue ψ e (b i) (v i) a (y i))]
  simp_rw [hr]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Disjoint private fibres are counted with their original multiplicities.
    The four-bit boundary of each gadget can read repeated global coordinates. -/
theorem sewn_strong {m : ℕ} (φ : localRat →+* R) (reg : Function.Injective (fun x : R => 16*x))
    (e : ℕ) (b : Fin m → Port → Fin 256) (v : Fin m → Port → signRing n R)
    (p : Fin m → Fin 4 → Fin n) :
    ∃ (f : Fin m → Row 4 → signRing n R) (q : signRing n R),
      RawLaw (constHom.comp φ) e b v f ∧
      (∏ i, pulled (p i) (f i)) = (∏ i, core (p i))+2*q ∧
      ∀ x : Row n, atSign x (∏ i, eval (f i) (fun j => x (p i j))) =
        atSign x ((∏ i, core (p i))+2*q) := by
  obtain ⟨f,hf,hr⟩ := raw_network rfl (sign_regular reg) (constHom.comp φ) e b v
  choose d hd using (fun i => pulled_residue (p i) (f i) (hf i))
  obtain ⟨q,hq⟩ := product_lift (fun i => core (p i)) d
  have eq : (∏ i, pulled (p i) (f i)) = (∏ i, core (p i))+2*q := by simp_rw [hd]; exact hq
  refine ⟨f,q,hr,eq,fun x => ?_⟩
  rw [← eq,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun i _ => pulled_at _ _ _)

end ElevenTwenty.SharedReference
#print axioms ElevenTwenty.SharedReference.pull_character
#print axioms ElevenTwenty.SharedReference.background_at
#print axioms ElevenTwenty.SharedReference.sewn_strong
