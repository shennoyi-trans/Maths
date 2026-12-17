import certificates.BinaryGaussian
import certificates.SignAverage
import certificates.CubicGadget

namespace ElevenTwenty.PhysicalMoment
open ElevenTwenty.SignWick ElevenTwenty.BinaryGaussian ElevenTwenty.SignAverage

variable {v b d : ℕ}

private def vertexFirst : Fin v ⊕ Fin b ≃ Fin (b+v) :=
  (Equiv.sumComm (Fin v) (Fin b)).trans finSumFinEquiv

def crossing (B : Fin v → Row d) (A : Fin b → Row d) : Matrix (Fin v) (Fin b) Bit :=
  Matrix.of B * (Matrix.of A).transpose

private theorem separate (i : Fin v) (j : Fin b) : Fin.natAdd b i ≠ Fin.castAdd v j := by
  intro h
  have q := congrArg Fin.val h
  simp at q
  omega

private theorem physical_blocks (A : Fin b → Row d) (B : Fin v → Row d) :
    (gram (Fin.append A B)).submatrix vertexFirst vertexFirst =
      Matrix.fromBlocks (gram B) (crossing B A) (crossing B A).transpose (gram A) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [vertexFirst, gram, Matrix.submatrix_apply]
    | inr j =>
      simp [vertexFirst, gram, Matrix.submatrix_apply, crossing, Matrix.mul_apply, separate]
  | inr i =>
    cases j with
    | inl j =>
      simp [vertexFirst, gram, Matrix.submatrix_apply, crossing, Matrix.mul_apply,
        (separate j i).symm]
    | inr j =>
      simp [vertexFirst, gram, Matrix.submatrix_apply]

/-- The input file's reconstructed Fourier background can live over an odd-
denominator ring. All modes see the same physical sign coordinates as all
vertex rows. The output is a raw unnormalized sum and the residue of its
specified normalization simultaneously, without division in the quotient. -/
theorem raw_coefficient_and_effective_det {R : Type*} [CommRing R] (res : R →+* Bit)
    (modes : Fin b → Affine d R) (B : Fin v → Row d) (f : Row d → R)
    (background : ∀ z, res (f z) = coeff (List.ofFn B) z)
    (bias : ∀ i, res (modes i).1 = 0) (hH : (gram B).det ≠ 0) :
    let A := fun i => reduced res (modes i)
    let C := crossing B A
    let t := expand (List.ofFn modes) f 0
    (∑ x, ((List.ofFn modes).map (fun a => value a x)).prod * eval f x) = (2:R)^d*t ∧
      res t = (gram A + C.transpose * (gram B)⁻¹ * C).det := by
  dsimp only
  refine ⟨raw_sum _ _, ?_⟩
  rw [reduction res (List.ofFn modes) f (List.ofFn B) background (by simpa using bias),
    List.map_ofFn, ← List.ofFn_fin_append]
  exact moment_schur _ vertexFirst _ _ _ hH (physical_blocks _ B)

/-- Version for the shared cubic ports and the actual residue-field direction.
All listed nonmatching edges occur twice; row indices of A can be any
subset of the selected modes, including the empty set. -/
theorem cubic_raw_and_residue {R k : Type*} [CommRing R] [Field k] (res : R →+* k)
    (embed : Bit →+* k) (modes : Fin b → Affine d R) (A : Fin b → Row d)
    (ports : Fin v → CubicGadget.Ports d) (edges : List (Fin d)) (f : Row d → R)
    (paired : ((List.ofFn ports).flatMap (fun p => [p.a,p.b])).Perm (edges++edges))
    (background : ∀ z, res (f z) = embed (CubicGadget.product (List.ofFn ports) z))
    (bias : ∀ i, res (modes i).1=0) (entries : ∀ i j, res ((modes i).2 j)=embed (A i j))
    (hH : (gram (fun i => CubicGadget.incidence (ports i))).det ≠ 0)
    (fullTile : gram A = 0) :
    let B := fun i => CubicGadget.incidence (ports i)
    let C := crossing B A
    let t := expand (List.ofFn modes) f 0
    (∑ x, ((List.ofFn modes).map (fun a => value a x)).prod * eval f x) = (2:R)^d*t ∧
      res t = embed ((C.transpose * (gram B)⁻¹ * C).det) := by
  dsimp only
  refine ⟨raw_sum _ _, ?_⟩
  have bg (z : Row d) := (background z).trans (congrArg embed
    (CubicGadget.paired_product (List.ofFn ports) edges paired z))
  have h := reduction_in_extension res embed modes A bias entries (List.ofFn id) f _ bg 0
  simp only [List.map_ofFn, Function.comp_id] at h
  rw [h, ← List.ofFn_fin_append]
  have schur := moment_schur _ vertexFirst _ _ _ hH (physical_blocks A (fun i =>
    CubicGadget.incidence (ports i)))
  change embed (coeff (List.ofFn (Fin.append A (fun i => CubicGadget.incidence (ports i)))) 0) = _
  rw [schur, fullTile, zero_add]

end ElevenTwenty.PhysicalMoment
#print axioms ElevenTwenty.PhysicalMoment.raw_coefficient_and_effective_det
#print axioms ElevenTwenty.PhysicalMoment.cubic_raw_and_residue
