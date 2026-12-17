import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace ElevenTwenty.AffineSlotCap
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fiber (f : G →+ G) (c : G) : Finset G := Finset.univ.filter (fun x => f x=c)

private theorem at_fiber {f : G →+ G} {c : G} (u : fiber f c) : f u.val=c := by
  simpa [fiber] using u.property

private theorem mem_fiber (f : G →+ G) (c x : G) : x ∈ fiber f c ↔ f x=c := by simp [fiber]

private theorem half {N : ℕ} (size : Fintype.card G=2*N) (f : G →+ G) (nonzero : f≠0) (c : G) :
    (fiber f c).card≤N := by
  obtain ⟨t,ht⟩ : ∃ t, f t≠0 := by
    by_contra! h
    apply nonzero
    ext t
    exact h t
  let g : Bool × fiber f c → G := fun p => if p.1 then p.2.val+t else p.2.val
  have cross (a b : fiber f c) : a.val+t≠b.val := by
    intro eq
    have e := congrArg f eq
    rw [map_add,at_fiber a,at_fiber b] at e
    exact ht (add_eq_left.mp e)
  have inj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    cases i <;> cases j
    · exact Prod.ext rfl (Subtype.ext eq)
    · exact False.elim (cross b a eq.symm)
    · exact False.elim (cross a b eq)
    · exact Prod.ext rfl (Subtype.ext (add_right_cancel eq))
  have bound := Fintype.card_le_of_injective g inj
  simp [Fintype.card_prod,size] at bound
  omega

theorem bound {N : ℕ} (size : Fintype.card G=2*N) (f : G →+ G)
    (nonzero : f≠0) (nonid : f≠AddMonoidHom.id G) (c : G) :
    ((fiber f c) ∪ (fiber (f-AddMonoidHom.id G) c)).card≤N+1 := by
  classical
  let U := fiber f c
  let V := fiber (f-AddMonoidHom.id G) c
  have hu : U.card≤N := half size f nonzero c
  have hv : V.card≤N := half size _ (sub_ne_zero.mpr nonid) c
  let diff : U × V → G := fun p => p.1.val-p.2.val
  have recover (p : U × V) : f (diff p)= -p.2.val := by
    have b : f p.2.val-p.2.val=c := at_fiber p.2
    change f (p.1.val-p.2.val)=_
    rw [map_sub,at_fiber p.1,sub_eq_iff_eq_add.mp b]
    abel
  have inj : Function.Injective diff := by
    intro p q eq
    have sy : p.2.val=q.2.val := neg_injective ((recover p).symm.trans ((congrArg f eq).trans (recover q)))
    change p.1.val-p.2.val=q.1.val-q.2.val at eq
    rw [sy] at eq
    exact Prod.ext (Subtype.ext (sub_left_inj.mp eq)) (Subtype.ext sy)
  have prod_le : U.card*V.card≤2*N := by simpa [Fintype.card_prod,size] using Fintype.card_le_of_injective diff inj
  have total := Finset.card_union_add_card_inter U V
  change (U∪V).card≤N+1
  by_cases low : U.card+V.card≤N+1
  · omega
  obtain ⟨a,ha⟩ : ∃ a,U.card=a+2 := ⟨U.card-2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b,V.card=b+2 := ⟨V.card-2,by omega⟩
  have prod_ge : 2*(U.card+V.card)-4≤U.card*V.card := by
    rw [ha,hb,show 2*(a+2+(b+2))-4=2*a+2*b+4 by omega]
    nlinarith [Nat.zero_le (a*b)]
  have prod_eq : U.card*V.card=2*N := by omega
  have onto : Function.Surjective diff := ((Fintype.bijective_iff_injective_and_card diff).mpr
    ⟨inj,by simpa [Fintype.card_prod,size] using prod_eq⟩).2
  obtain ⟨p,eq⟩ := onto 0
  have same : p.1.val=p.2.val := sub_eq_zero.mp eq
  have positive : 0<(U∩V).card := Finset.card_pos.mpr
    ⟨p.1.val,Finset.mem_inter.mpr ⟨p.1.property,same.symm ▸ p.2.property⟩⟩
  omega

theorem four_bits (f : (Fin 4 → ZMod 2) →+ (Fin 4 → ZMod 2)) (nonzero : f≠0)
    (nonid : f≠AddMonoidHom.id _) (offset : Fin 4 → ZMod 2) :
    (Finset.univ.filter (fun q => f q+offset=0 ∨ f q+offset=q)).card≤9 := by
  classical
  have eq : Finset.univ.filter (fun q => f q+offset=0 ∨ f q+offset=q) =
      fiber f (-offset) ∪ fiber (f-AddMonoidHom.id _) (-offset) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,mem_fiber]
    change (f q+offset=0 ∨ f q+offset=q) ↔ (f q = -offset ∨ f q-q = -offset)
    constructor
    · rintro (h|h)
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
      · exact Or.inr (by rw [eq_sub_iff_add_eq.mpr h]; abel)
    · rintro (h|h)
      · exact Or.inl (by simp [h])
      · exact Or.inr (by rw [sub_eq_iff_eq_add.mp h]; abel)
  rw [eq]
  exact bound (N:=8) (by simp [ZMod.card]) f nonzero nonid _

end ElevenTwenty.AffineSlotCap
#print axioms ElevenTwenty.AffineSlotCap.bound
#print axioms ElevenTwenty.AffineSlotCap.four_bits
