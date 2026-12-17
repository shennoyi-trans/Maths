import certificates.CauchyDiagonal
import certificates.StrongReference

namespace ElevenTwenty.CauchyReference
open StrongRows CauchyDiagonal StrongReference StrongAverage WalshMultiaffine
  SignWick SignAverage BoundaryFourier PhysicalBias

def size (e : ℕ) := 512*2^e
noncomputable def parameter (e : ℕ) : localRat :=
  ⟨(diagonal (size e-2)-3)/4,by
    have h : size e=2^(e+9) := by simp [size,pow_add,mul_comm]
    rw [h]
    exact slope_residue _ (by omega)⟩
theorem actual_slope (e : ℕ) : ((3+4*parameter e:localRat):ℚ) = diagonal (size e-2) := by
  change 3+4*((diagonal (size e-2)-3)/4) = _
  ring

/-- W evaluated at the true odd row slot 2h-1 and even column slot 2j.
    The displayed denominator uses T-(y-x) after integer simplification. -/
noncomputable def entry (e h j : ℕ) : ℚ :=
  let L : ℚ := size e
  let C := grid (size e-2)
  C.eval (1+2*L)/(C.derivative.eval 0*(2*L+2*((h:ℚ)-j)))

theorem entry_ratio (e h j : ℕ) : entry e h j = diagonal (size e-2)*ratio (2^e) h j := by
  simpa [entry,size] using row_entry (2^e) h j (by positivity)

theorem strong_coeff (e s : ℕ) (b : Fin 256) (i : Fin 255) :
    entry e (s+b.val*2^e) (s+(b.succAbove i).val*2^e) =
    2*(((3+4*parameter e)*halfWeight b i:localRat):ℚ) := by
  rw [entry_ratio,← actual_slope,← weight_physical _ _ (by positivity) b i]
  change _ = 2*((↑(3+4*parameter e:localRat):ℚ)*(halfWeight b i:ℚ))
  ring

theorem weak_coeff (e h j : ℕ) (ne : j%(2^e)≠h%(2^e)) : entry e h j/1024 ∈ localRat := by
  rw [entry_ratio,← actual_slope,mul_div_assoc]
  exact localRat.mul_mem (3+4*parameter e:localRat).property (weak_entry e h j ne)

/-- Distinct core rows in a legal window of width at most stride have
    disjoint strong fibres, even when the window crosses a stride boundary. -/
theorem window_disjoint (r start width h k : ℕ) (lo : start≤h) (hi : h<start+width)
    (lo' : start≤k) (hi' : k<start+width) (fits : width≤r) (ne : h≠k) :
    h%r≠k%r := by
  intro eq
  by_cases lt : h<k
  · have d := (Nat.modEq_iff_dvd' lt.le).mp eq
    have u := Nat.le_of_dvd (show 0<k-h by omega) d
    omega
  · have d := (Nat.modEq_iff_dvd' (by omega : k≤h)).mp eq.symm
    have u := Nat.le_of_dvd (show 0<h-k by omega) d
    omega

/-- Exact strong-background theorem for arbitrary legal row bands. -/
theorem fourier (R : Type) [CommRing R] [Inhabited R] (hz : (0:R)=default)
    (reg : Function.Injective (fun t : R => 16*t)) (φ : localRat →+* R)
    (e : ℕ) (b : Port → Fin 256) (v : Port → R) :
    ∃ f : Row 4 → R, (∀ j, (2:R) ∣ f j-(target (mask j):R)) ∧
      ∀ y, (∑ x : ∀ p, Row (count p), conditional (3+4*φ (parameter e))
        (bias (fun p => (base v p-2) + occupation (weights φ (parameter e) b p) (x p))) y) =
        (∏ p, (Fintype.card (Row (count p)):R))*eval f y :=
  strong_reference hz reg φ (parameter e) b v

end ElevenTwenty.CauchyReference
#print axioms ElevenTwenty.CauchyReference.actual_slope
#print axioms ElevenTwenty.CauchyReference.entry_ratio
#print axioms ElevenTwenty.CauchyReference.strong_coeff
#print axioms ElevenTwenty.CauchyReference.weak_coeff
#print axioms ElevenTwenty.CauchyReference.window_disjoint
#print axioms ElevenTwenty.CauchyReference.fourier
