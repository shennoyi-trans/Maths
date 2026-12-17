import certificates.WeakWindows

namespace ElevenTwenty.MarkedNormalization
open SharedReference WeakWindows StrongRows StrongReference WeakFourier SignWick SignAverage
  WalshMultiaffine

abbrev privateBits : ℕ := 136*255

private theorem count_sum : (∑ p : Port, count p)=privateBits := by
  change (∑ p : Fin (136+4), count p)=privateBits
  rw [Fin.sum_univ_add]
  simp [count,privateBits]

theorem normalization_eq (S : Type) [CommRing S] : normalization S=(2:S)^privateBits := by
  unfold normalization
  rw [Finset.prod_pow_eq_pow_sum]
  rw [count_sum]

variable {n : ℕ} {R : Type} [CommRing R]
local instance : Inhabited (signRing n R) := ⟨0⟩

/-- Raw contraction of the sealed gadgets, still in the common sign ring.
    No factor is divided out. -/
noncomputable def raw {S : Type} [CommRing S] [Inhabited S] {sealed : ℕ}
    (ψ : localRat →+* S) (e : ℕ) (band : Fin sealed → Port → Fin 256)
    (v : Fin sealed → Port → S) (y : Fin sealed → Row 4) : S :=
  ∑ a : Fin sealed → State, ∏ i, privateValue ψ e (band i) (v i) (a i) (y i)

private theorem raw_eval {S : Type} [CommRing S] [Inhabited S] {sealed : ℕ}
    (ψ : localRat →+* S) (e : ℕ) (band : Fin sealed → Port → Fin 256)
    (v : Fin sealed → Port → S) (f : Fin sealed → Row 4 → S)
    (law : RawLaw ψ e band v f) (y : Fin sealed → Row 4) (atX : S →+* R) :
    atX (raw ψ e band v y) = (2:R)^(privateBits*sealed)*atX (∏ i,eval (f i) (y i)) := by
  unfold raw
  rw [law y,normalization_eq,map_mul,map_pow,map_pow,← pow_mul,map_ofNat]

noncomputable def sealedValue {sealed : ℕ} (φ : localRat →+* R) (e : ℕ)
    (band : Fin sealed → Port → Fin 256) (v : Fin sealed → Port → signRing n R)
    (p : Fin sealed → Fin 4 → Fin n) (x : Row n) : R :=
  atSign x (raw (constHom.comp φ) e band v (fun i j => x (p i j)))

theorem sealed_integral {sealed : ℕ} (φ : localRat →+* R)
    (reg : Function.Injective (fun x : R => 16*x)) (e : ℕ)
    (band : Fin sealed → Port → Fin 256) (v : Fin sealed → Port → signRing n R)
    (p : Fin sealed → Fin 4 → Fin n) :
    ∃ G : signRing n R, ∀ x, sealedValue φ e band v p x=(2:R)^(privateBits*sealed)*G.val x := by
  obtain ⟨f,q,law,_,vals⟩ := sewn_strong φ reg e band v p
  refine ⟨(∏ i,core (p i))+2*q,fun x => ?_⟩
  exact (raw_eval _ _ _ _ f law _ (atSign x)).trans (congrArg ((2:R)^(privateBits*sealed)*·) (vals x))

/-- Compare different sets of marked gadgets. The hidden signs consist
    of the fixed extra hidden columns and the 136*255 private strong
    sources of every marked gadget. All other private strong sources
    are summed inside sealedValue. Core contractions carry no bit cost. -/
theorem common_factor {d extra sealed marked free owned t queries : ℕ}
    (φ : localRat →+* R) (reg : Function.Injective (fun x : R => 16*x))
    (e : ℕ) (band : Fin sealed → Port → Fin 256)
    (v : Fin sealed → Port → signRing (d+(extra+privateBits*marked)) R)
    (sp : Fin sealed → Fin 4 → Fin (d+(extra+privateBits*marked)))
    (hm : marked≤free+2*owned) (hq : queries≤free+owned)
    (c₀ : Fin free → R) (c₁ : Fin owned → R) (h₀ : ∀ i, (2:R)^10 ∣ c₀ i)
    (h₁ : ∀ i, (2:R)^(10+t) ∣ c₁ i)
    (p : Fin marked → Fin 4 → Fin (d+(extra+privateBits*marked)))
    (F : Fin marked → Row 4 → Cube (d+(extra+privateBits*marked)) R)
    (tables : ∀ i y, Integral (F i y))
    (src : Fin queries → Fin (d+(extra+privateBits*marked))) (b : Fin queries → Bit) :
    let value (x : Row (d+(extra+privateBits*marked))) :=
      ((∏ i,c₀ i)*(∏ i,c₁ i)) * (sealedValue φ e band v sp x *
        (∏ i,F i (fun j => x (p i j)) x) * ∏ i,(if x (src i)=b i then 1 else 0))
    ∃ c : Cube d R, ∀ x,
      (∑ y, value (Fin.append x y)) =
      (2:R)^(extra+privateBits*(sealed+marked)) * 2^(5*free+(1+t)*owned) * eval c x := by
  dsimp only
  obtain ⟨G,rawG⟩ := sealed_integral φ reg e band v sp
  obtain ⟨D,hD⟩ := mixed_term hm hq c₀ c₁ h₀ h₁ p F tables src b G.val G.property
  refine ⟨fun z => D (Fin.append z 0),fun x => ?_⟩
  let h := extra+privateBits*marked
  let gain := 5*free+(1+t)*owned
  have atY (y : Row h) := hD (Fin.append x y)
  simp_rw [rawG]
  calc
    _ = ∑ y : Row h, (2:R)^(privateBits*sealed)*((2:R)^gain*eval D (Fin.append x y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← atY y]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum,WeakCauchy.private_sum]
      simp only [Nat.mul_add,pow_add,h,gain]
      ring

end ElevenTwenty.MarkedNormalization
#print axioms ElevenTwenty.MarkedNormalization.normalization_eq
#print axioms ElevenTwenty.MarkedNormalization.sealed_integral
#print axioms ElevenTwenty.MarkedNormalization.common_factor
