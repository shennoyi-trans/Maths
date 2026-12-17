import certificates.CauchyReference
import certificates.WeakFourier

namespace ElevenTwenty.WeakCauchy
open StrongRows CauchyReference SignWick SignAverage WeakFourier

variable {R : Type} [CommRing R]

/-- Each weak choice marks its receiving gadget and at most one source owner.
    For a source with no gadget owner one may repeat the receiving label. -/
def marked {h v : ℕ} (dst owner : Fin h → Fin v) :=
  Finset.univ.image dst ∪ Finset.univ.image owner
theorem marked_le {h v : ℕ} (dst owner : Fin h → Fin v) :
    (marked dst owner).card ≤ 2*h := by
  unfold marked
  have hd := Finset.card_image_le (f:=dst) (s:=Finset.univ)
  have hs := Finset.card_image_le (f:=owner) (s:=Finset.univ)
  have hu := Finset.card_union_le (Finset.univ.image dst) (Finset.univ.image owner)
  simp only [Finset.card_univ,Fintype.card_fin] at hd hs
  omega

noncomputable def coefficient (e h j : ℕ) (ne : j%(2^e)≠h%(2^e)) : localRat :=
  ⟨entry e h j,by
    have mem := localRat.mul_mem (show (1024:ℚ)∈localRat by norm_num) (weak_coeff e h j ne)
    convert mem using 1; ring⟩

theorem weak_term {n h v q : ℕ} (φ : localRat →+* R) (e : ℕ)
    (row col : Fin h → ℕ) (ne : ∀ i, col i%(2^e)≠row i%(2^e))
    (dst owner : Fin h → Fin v) (bits : q≤h)
    (ports : Fin v → Fin 4 → Fin n) (F : Fin v → Row 4 → Cube n R)
    (tables : ∀ i∈marked dst owner, ∀ y, Integral (F i y))
    (src : Fin q → Fin n) (b : Fin q → Bit) (G : Cube n R) (hg : Integral G) :
    ∃ c : Cube n R, ∀ x,
      (∏ i, φ (coefficient e (row i) (col i) (ne i))) *
        (G x * (∏ i ∈ marked dst owner, F i (fun j => x (ports i j)) x) *
          ∏ j, (if x (src j)=b j then 1 else 0)) = (2:R)^h*eval c x := by
  classical
  let S := marked dst owner
  let E := (Fintype.equivFin S).symm
  have size : Fintype.card S≤2*h := by simpa [S] using marked_le dst owner
  obtain ⟨c,hc⟩ := weak_product h (Fintype.card S) q size bits
    (fun i => ports (E i)) (fun i => F (E i)) (fun i => tables _ (E i).property) src b G hg
  let units (i : Fin h) : localRat := ⟨_,weak_coeff e (row i) (col i) (ne i)⟩
  have fact (i : Fin h) : φ (coefficient e (row i) (col i) (ne i)) = 1024*φ (units i) := by
    rw [← show φ 1024=1024 from map_natCast φ 1024,← map_mul]
    apply congrArg φ
    apply Subtype.ext
    change entry e (row i) (col i) = (1024:ℚ)*(entry e (row i) (col i)/1024)
    ring
  let u := ∏ i, φ (units i)
  refine ⟨fun z => u*c z,fun x => ?_⟩
  have sc : eval (fun z => u*c z) x = u*eval c x := by
    unfold eval; simp only [Finset.mul_sum,mul_assoc]
  have enumerated := E.prod_comp (fun i : S => F i (fun j => x (ports i j)) x)
  have reindex := enumerated.trans (Finset.prod_coe_sort S (fun i => F i (fun j => x (ports i j)) x))
  have hh := hc x
  rw [reindex] at hh
  rw [sc]
  simp_rw [fact]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change ((1024:R)^h*u)*_ = _
  linear_combination u*hh

private theorem chi_append {d k : ℕ} (x a : Row d) (y b : Row k) :
    chi (Fin.append x y) (Fin.append a b) = chi x a * chi y b := by
  have law : ∀ v w : Bit, sign (v+w)=sign v*sign w := by decide
  unfold chi
  rw [Fin.sum_univ_add]
  simp [law]

/-- Summing over shared hidden bits retains precisely the zero hidden
    frequency. The bit-count factor appears integrally, before any division. -/
theorem private_sum {d k : ℕ} (c : Cube (d+k) R) (x : Row d) :
    (∑ y : Row k, eval c (Fin.append x y)) =
      (2:R)^k * eval (fun z => c (Fin.append z 0)) x := by
  classical
  let E := Fin.appendEquiv (α:=Bit) d k
  have part (y : Row k) : eval c (Fin.append x y) =
      ∑ a : Row d, ∑ b : Row k, (c (Fin.append a b)*(chi x a:R))*(chi y b:R) := by
    unfold eval
    rw [← E.sum_comp, Fintype.sum_prod_type]
    change (∑ a : Row d, ∑ b : Row k, c (Fin.append a b)*(chi (Fin.append x y) (Fin.append a b):R)) = _
    simp only [chi_append,Int.cast_mul,mul_assoc]
  simp_rw [part]
  rw [Finset.sum_comm,eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← Int.cast_sum,char_sum]
  simp [apply_ite,mul_comm]

end ElevenTwenty.WeakCauchy
#print axioms ElevenTwenty.WeakCauchy.marked_le
#print axioms ElevenTwenty.WeakCauchy.weak_term
#print axioms ElevenTwenty.WeakCauchy.private_sum
