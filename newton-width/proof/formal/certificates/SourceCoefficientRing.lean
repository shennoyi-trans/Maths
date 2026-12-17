import certificates.LocalParity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Field.ZMod

namespace ElevenTwenty.SourceCoefficientRing
open Polynomial StrongRows

noncomputable abbrev integral (f : ℤ[X]) := f.map (Int.castRingHom localRat)
noncomputable abbrev binary (f : ℤ[X]) := f.map (Int.castRingHom (ZMod 2))
abbrev O (f : ℤ[X]) := AdjoinRoot (integral f)
abbrev residueField (f : ℤ[X]) := AdjoinRoot (binary f)

theorem domain (f : ℤ[X]) (mon : f.Monic) (irr : Irreducible (binary f)) : IsDomain (O f) := by
  have hi := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) f mon irr
  have rat := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp hi
  let inc := localRat.subtype
  have image : (integral f).map inc=f.map (Int.castRingHom ℚ) := by
    unfold integral
    rw [Polynomial.map_map]
    rfl
  have primeQ : Prime ((integral f).map inc) := image ▸ rat.prime
  have divides := fun (q : localRat[X]) =>
    Polynomial.map_dvd_map inc Subtype.val_injective (y:=q) (mon.map (Int.castRingHom localRat))
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨(mon.map _).ne_zero,fun h => primeQ.not_isUnit (h.map (Polynomial.mapRingHom inc)),?_⟩
  intro b c h
  have mapped := (divides (b*c)).mpr h
  rw [Polynomial.map_mul] at mapped
  exact (primeQ.dvd_or_dvd mapped).imp (divides b).mp (divides c).mp

noncomputable def reduce (f : ℤ[X]) : O f →+* residueField f :=
  AdjoinRoot.map LocalParity.reduce (integral f) (binary f) (by
    unfold integral binary
    rw [Polynomial.map_map]
    rw [show LocalParity.reduce.comp (Int.castRingHom localRat) = Int.castRingHom (ZMod 2) by
      apply Subsingleton.elim])

theorem two_nonzero (f : ℤ[X]) (mon : f.Monic) (irr : Irreducible (binary f)) :
    (2:O f)≠0 := by
  have d := Polynomial.degree_pos_of_irreducible irr
  have pos : (integral f).degree≠0 := by
    rw [Monic.degree_map mon,←Monic.degree_map mon (Int.castRingHom (ZMod 2))]
    exact d.ne'
  have inj := AdjoinRoot.of.injective_of_degree_ne_zero pos
  exact fun h => (by norm_num : (2:localRat)≠0) (inj (by rw [map_ofNat,map_zero]; exact h))

end ElevenTwenty.SourceCoefficientRing
#print axioms ElevenTwenty.SourceCoefficientRing.domain
#print axioms ElevenTwenty.SourceCoefficientRing.reduce
#print axioms ElevenTwenty.SourceCoefficientRing.two_nonzero
