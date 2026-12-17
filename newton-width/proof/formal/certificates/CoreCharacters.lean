import certificates.SharedReference
import certificates.CubicGadget
import certificates.WeakCauchy
import certificates.PhysicalMoment

namespace ElevenTwenty.CoreCharacters
open SignWick SignAverage WeakFourier SharedReference

private theorem local_masks : ∀ y : Row 4,
    (∑ z, PhysicalBias.target (BoundaryFourier.mask z)*chi y z) =
      sign (y 0)+sign (y 1)+sign (y 0+y 1+y 2) := by decide +kernel

variable {d : ℕ} {R F : Type} [CommRing R] [CommRing F]

def ports (p : Fin 4 → Fin d) : CubicGadget.Ports d := ⟨p 0,p 1,p 2⟩

theorem core_at (p : Fin 4 → Fin d) (x : Row d) :
    atSign x (core p : signRing d R)=
      (sign (x (p 0)):R)+sign (x (p 1))+sign (x (p 0)+x (p 1)+x (p 2)) := by
  let y := fun j : Fin 4 => x (p j)
  have val : atSign x (core p : signRing d R) =
      ∑ z, (PhysicalBias.target (BoundaryFourier.mask z):R)*(chi y z:R) := by
    simp only [core,pulled,map_sum,map_mul,map_intCast]
    apply Finset.sum_congr rfl
    intro z _
    change _ * (chi x (liftMask p z):R)=_
    rw [pull_character]
  rw [val]
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_add,y] using
    congrArg (fun a : ℤ => (a:R)) (local_masks y)

private theorem shifted (f : Cube d R) (u x : Row d) :
    eval (fun z => f (z+u)) x = (chi x u:R)*eval f x := by
  let e := Equiv.addRight u
  rw [eval,← Equiv.sum_comp e (fun z => f (z+u)*(chi x z:R))]
  have cancel (z : Row d) : z+u+u=z := by ext i; simp [add_assoc,ZModModule.add_self]
  have law : ∀ a b : Bit,sign (a+b)=sign a*sign b := by decide
  have phase (z : Row d) : chi x (z+u)=chi x z*chi x u := by
    simp [chi,Pi.add_apply,mul_add,Finset.sum_add_distrib,law]
  unfold eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change f (z+u+u)*(chi x (z+u):R)=_
  rw [cancel,phase,Int.cast_mul]
  ring

def liftProduct : List (CubicGadget.Ports d) → Cube d R
  | [], z => if z=0 then 1 else 0
  | p::ps, z => liftProduct ps (z+unitBit p.a)+liftProduct ps (z+unitBit p.b)+
      liftProduct ps (z+CubicGadget.incidence p)

private theorem step (p : Fin 4 → Fin d) (f : Cube d R) (x : Row d) :
    eval (fun z => f (z+unitBit (p 0))+f (z+unitBit (p 1))+f (z+CubicGadget.incidence (ports p))) x =
      atSign x (core p : signRing d R)*eval f x := by
  have expand (a b : Cube d R) : eval (fun z => a z+b z) x=eval a x+eval b x := by
    simp [eval,add_mul,Finset.sum_add_distrib]
  have one (i : Fin d) : chi x (unitBit i)=sign (x i) := by simp [chi,unitBit,mul_ite]
  have tri : chi x (CubicGadget.incidence (ports p)) = sign (x (p 0)+x (p 1)+x (p 2)) := by
    simp [chi,CubicGadget.incidence,CubicGadget.mask,ports,Pi.add_apply,mul_add,
      Finset.sum_add_distrib,unitBit,mul_ite]
  rw [expand,expand,shifted,shifted,shifted,one,one,tri,core_at]
  ring

theorem product_eval (ps : List (Fin 4 → Fin d)) (x : Row d) :
    eval (liftProduct (R:=R) (ps.map ports)) x =
      (ps.map (fun p => atSign x (core p : signRing d R))).prod := by
  induction ps with
  | nil =>
    change (∑ z : Row d,(if z=0 then (1:R) else 0)*(chi x z:R))=1
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [chi,sign]
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,liftProduct]
    exact (step p (liftProduct (ps.map ports)) x).trans (congrArg (_*·) ih)

theorem product_residue (res : R →+* F) (embed : Bit →+* F) (ps : List (CubicGadget.Ports d)) (z : Row d) :
    res (liftProduct ps z)=embed (CubicGadget.product ps z) := by
  induction ps generalizing z with
  | nil => by_cases h : z=0 <;> simp [liftProduct,CubicGadget.product,h]
  | cons p ps ih => simp [liftProduct,CubicGadget.product,CubicGadget.cubic,ih]

/-- A post-projection even error is required to be Fourier-integral.
    The conclusion supplies both the raw evaluation and the coefficientwise
    cubic residue needed for the selected Gaussian moment. -/
theorem even_background (res : R →+* F) (embed : Bit →+* F)
    (ps : List (Fin 4 → Fin d)) (error : Cube d R) (he : Integral error) :
    ∃ c : Cube d R, (∀ x,eval c x=(ps.map (fun p => atSign x (core p : signRing d R))).prod+
      2*error x) ∧ ∀ z,res (c z)=embed (CubicGadget.product (ps.map ports) z) := by
  obtain ⟨a,rfl⟩ := he
  refine ⟨fun z => liftProduct (ps.map ports) z+2*a z,fun x => ?_,fun z => ?_⟩
  · rw [← product_eval]
    simp [eval,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  · have two : (2:F)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg embed (show (2:Bit)=0 by decide)
    simp only [map_add,map_mul,show res 2=2 from map_natCast res 2,two,zero_mul,add_zero,
      product_residue res embed]

/-- Projection through all hidden exterior signs preserves the three graph
    masks. The fourth port may be any hidden or repeated coordinate. -/
theorem hidden_background {m h : ℕ} (res : R →+* F) (embed : Bit →+* F)
    (p : Fin m → Fin 4 → Fin d) (large : Fin m → Fin 4 → Fin (d+h))
    (retained : ∀ i (j : Fin 3), large i j.castSucc=Fin.castAdd h (p i j.castSucc))
    (err : Cube (d+h) R) (he : Integral err) :
    ∃ c : Cube d R, (∀ x : Row d, (∑ y : Row h, ((∏ i,atSign (Fin.append x y) (core (large i) : signRing (d+h) R))
      +2*err (Fin.append x y)))=(2:R)^h*eval c x) ∧
      ∀ z,res (c z)=embed (CubicGadget.product (List.ofFn (fun i => ports (p i))) z) := by
  classical
  obtain ⟨a,rfl⟩ := he
  let low := fun z : Row d => a (Fin.append z 0)
  obtain ⟨c,ec,rc⟩ := even_background res embed (List.ofFn p) (eval low) ⟨low,rfl⟩
  refine ⟨c,fun x => ?_,?_⟩
  · have same (i : Fin m) (y : Row h) : atSign (Fin.append x y) (core (large i) : signRing (d+h) R) =
        atSign x (core (p i) : signRing d R) := by
      rw [core_at,core_at]
      have read (j : Fin 3) : Fin.append x y (large i j.castSucc)=x (p i j.castSucc) := by
        rw [retained,Fin.append_left]
      rw [show Fin.append x y (large i 0)=x (p i 0) from read 0,
        show Fin.append x y (large i 1)=x (p i 1) from read 1,
        show Fin.append x y (large i 2)=x (p i 2) from read 2]
    simp_rw [same]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,WeakCauchy.private_sum,ec]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,List.map_ofFn,List.prod_ofFn,Function.comp_def]
    dsimp only [low]
    ring
  · simpa only [List.map_ofFn,Function.comp_def] using rc

open SignAverage PhysicalMoment BinaryGaussian

/-- The background input to the selected Gaussian determinant can be given
    as the visible character product plus an integral even correction. -/
theorem selected_moment {d b v : ℕ} {K : Type} [Field K] (res : R →+* K) (embed : Bit →+* K)
    (p : Fin v → Fin 4 → Fin d) (err : Cube d R) (he : Integral err)
    (modes : Fin b → Affine d R) (A : Fin b → Row d) (edges : List (Fin d))
    (paired : ((List.ofFn (fun i => ports (p i))).flatMap (fun u => [u.a,u.b])).Perm (edges++edges))
    (bias : ∀ i,res (modes i).1=0) (entries : ∀ i j,res ((modes i).2 j)=embed (A i j))
    (good : (gram (fun i => CubicGadget.incidence (ports (p i)))).det≠0) (tile : gram A=0) :
    let B := fun i => CubicGadget.incidence (ports (p i))
    let C := crossing B A
    ∃ s : R, (∑ x,((List.ofFn modes).map (fun a => value a x)).prod *
       ((∏ i,atSign x (core (p i) : signRing d R))+2*err x)) = (2:R)^d*s ∧
      res s=embed ((C.transpose*(gram B)⁻¹*C).det) := by
  obtain ⟨c,ec,red⟩ := even_background res embed (List.ofFn p) err he
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at ec red
  have hm := cubic_raw_and_residue res embed modes A (fun i => ports (p i)) edges c paired red bias entries good tile
  refine ⟨_,?_,hm.2⟩
  simp_rw [← ec]
  exact hm.1

end ElevenTwenty.CoreCharacters
#print axioms ElevenTwenty.CoreCharacters.core_at
#print axioms ElevenTwenty.CoreCharacters.product_eval
#print axioms ElevenTwenty.CoreCharacters.product_residue
#print axioms ElevenTwenty.CoreCharacters.even_background
#print axioms ElevenTwenty.CoreCharacters.hidden_background
#print axioms ElevenTwenty.CoreCharacters.selected_moment
