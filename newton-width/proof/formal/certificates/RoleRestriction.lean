import certificates.TorusIncidenceRank
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index

namespace ElevenTwenty.RoleRestriction
open TorusAdjacency
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (s : Fin 3 → G) (π : Equiv.Perm (Fin 3))

abbrev Cycle := (show Matrix (G ⊕ G) (Fin 3 × G) Bit from incident s).mulVecLin.ker
def restrictRole (r : Fin 3) : Cycle s →ₗ[Bit] (G → Bit) where
  toFun w z := w.val (r,z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def step := s (π 1)-s (π 2)
abbrev Cosets := G ⧸ AddSubgroup.zmultiples (step s π)
abbrev proj := QuotientAddGroup.mk' (AddSubgroup.zmultiples (step s π))

private theorem row_sum (w : Fin 3 × G → Bit) (v : G ⊕ G) :
    (show Matrix (G ⊕ G) (Fin 3 × G) Bit from incident s).mulVec w v=
      w (π 0,origin s v (π 0))+w (π 1,origin s v (π 1))+w (π 2,origin s v (π 2)) := by
  change (∑ e,incident s v e*w e)=_
  rw [Fintype.sum_prod_type]
  simp only [incident,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Equiv.sum_comp π (fun r => w (r,origin s v r)),Fin.sum_univ_three]

private theorem remaining (u : (restrictRole s (π 0)).ker) (v : G ⊕ G) :
    u.val.val (π 1,origin s v (π 1))=u.val.val (π 2,origin s v (π 2)) := by
  have eq := congrFun u.val.property v
  change (show Matrix (G ⊕ G) (Fin 3 × G) Bit from incident s).mulVec u.val.val v=0 at eq
  have off : u.val.val (π 0,origin s v (π 0))=0 := congrFun u.property _
  rw [row_sum s π,off,zero_add] at eq
  exact CharTwo.add_eq_zero.mp eq

def sample (u : (restrictRole s (π 0)).ker) (z : G) := u.val.val (π 1,z)

private theorem periodic (u : (restrictRole s (π 0)).ker) : Function.Periodic (sample s π u) (step s π) := by
  intro z
  have l := remaining s π u (.inl (z+step s π))
  have r := remaining s π u (.inr (z+s (π 1)))
  simp only [origin,Sum.elim_inl,id_eq] at l
  simp only [origin,Sum.elim_inr,add_sub_cancel_right] at r
  exact l.trans ((congrArg (fun a => u.val.val (π 2,a)) (by unfold step; abel :
    z+step s π=z+s (π 1)-s (π 2))).trans r.symm)

private theorem same_coset (u : (restrictRole s (π 0)).ker) {a b : G}
    (h : proj s π a=proj s π b) : sample s π u a=sample s π u b := by
  obtain ⟨g,⟨i,rfl⟩,rfl⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp h
  exact ((periodic s π u).zsmul i a).symm

private def place (v : Cosets s π → Bit) (e : Fin 3 × G) : Bit :=
  if e.1=π 0 then 0 else v (proj s π e.2)

omit [Fintype G] [DecidableEq G] in
private theorem shifts (v : G ⊕ G) :
    proj s π (origin s v (π 1))=proj s π (origin s v (π 2)) := by
  cases v with
  | inl z => rfl
  | inr z =>
    apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    refine ⟨step s π,⟨1,one_zsmul _⟩,?_⟩
    change z-s (π 1)+(s (π 1)-s (π 2))=z-s (π 2)
    abel

private def fill (v : Cosets s π → Bit) : (restrictRole s (π 0)).ker :=
  ⟨⟨place s π v,by
      funext z
      change (show Matrix (G ⊕ G) (Fin 3 × G) Bit from incident s).mulVec _ z=0
      rw [row_sum s π]
      simp [place,shifts s π z,CharTwo.add_self_eq_zero]⟩,by
      funext z
      change place s π v (π 0,z)=0
      simp [place]⟩

/-- A zero restriction leaves precisely one free bit on each alternating
    two-role orbit, including singleton orbits. -/
noncomputable def kernelEquiv : (Cosets s π → Bit) ≃ (restrictRole s (π 0)).ker where
  toFun := fill s π
  invFun u c := sample s π u c.out
  left_inv v := by
    funext c
    change place s π v (π 1,c.out)=_
    simp [place,proj,Quotient.out_eq]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    rcases e with ⟨r,z⟩
    obtain ⟨i,rfl⟩ := π.surjective r
    have eq : sample s π u (proj s π z).out=sample s π u z :=
      same_coset s π u (Quotient.out_eq _)
    fin_cases i
    · have hz : u.val.val (π 0,z)=0 := congrFun u.property z
      simpa [fill,place] using hz.symm
    · simpa [fill,place,sample] using eq
    · exact (by simpa [fill,place,sample] using eq : (fill s π (fun c => sample s π u c.out)).val.val
        (π 2,z)=u.val.val (π 1,z)).trans (remaining s π u (.inl z))

theorem kernel_card : Nat.card (restrictRole s (π 0)).ker=2^(Nat.card (Cosets s π)) := by
  rw [← Nat.card_congr (kernelEquiv s π),Nat.card_fun,Nat.card_zmod]

end ElevenTwenty.RoleRestriction
#print axioms ElevenTwenty.RoleRestriction.kernelEquiv
#print axioms ElevenTwenty.RoleRestriction.kernel_card
