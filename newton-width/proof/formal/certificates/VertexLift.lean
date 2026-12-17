import certificates.TorusRoleFibers
import certificates.PacketSliceWords

namespace ElevenTwenty.VertexLift
open TorusAdjacency RoleRestriction Finset
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

def shifts (u v : V) : Fin 3 → V := ![0,u,v]
def flow (u v : V) (a : V → Bit) (e : Fin 3 × V) : Bit :=
  ![a (e.2-u)+a (e.2-v),a e.2+a (e.2-v),a e.2+a (e.2-u)] e.1

private theorem row (s : Fin 3 → V) (w : Fin 3 × V → Bit) (z : V ⊕ V) :
    (show Matrix _ _ Bit from incident s).mulVec w z =
      w (0,origin s z 0)+w (1,origin s z 1)+w (2,origin s z 2) := by
  change (∑ e,incident s z e*w e)=_
  rw [Fintype.sum_prod_type]
  simp only [incident,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,Fin.sum_univ_three]

def face (u v : V) (a : V → Bit) : Cycle (shifts u v) :=
  ⟨flow u v a,by
    funext z
    change (show Matrix _ _ Bit from incident (shifts u v)).mulVec (flow u v a) z=0
    rw [row]
    have cancel (a b c : Bit) : a+b+(c+b)+(c+a)=0 := by
      have eq : a+b+(c+b)+(c+a)=(a+a)+(b+b)+(c+c) := by ac_rfl
      simp only [eq,ZModModule.add_self]
    cases z with
    | inl z => exact cancel _ _ _
    | inr z =>
      change a ((z-0)-u)+a ((z-0)-v)+(a (z-u)+a ((z-u)-v))+(a (z-v)+a ((z-v)-u))=0
      rw [sub_zero,sub_right_comm z v u]
      have rearrange (x y z : Bit) : x+y+(x+z)+(y+z)=x+y+(z+y)+(z+x) := by ac_rfl
      rw [rearrange,cancel]⟩

theorem left_zero (s : Fin 3 → V) (w : Cycle s) (z : V) :
    w.val (0,z)+w.val (1,z)+w.val (2,z)=0 := by
  have eq := congrFun w.property (Sum.inl z)
  change (show Matrix _ _ Bit from incident s).mulVec w.val (Sum.inl z)=0 at eq
  rw [row] at eq
  exact eq

variable {D : Type} [AddCommGroup D] [DecidableEq D]
abbrev Class (p : V →+ D) (d : D) := {z : V // p z=d}

/-- On any one color the first two edge bits can be prescribed freely.
    The preimage is a physical cycle satisfying both sides of the graph. -/
theorem prescribe (u v : V) (p : V →+ D) (d : D) (hu : p u≠0) (hv : p v≠0) (hd : p u≠p v)
    (b : Class p d → Bit × Bit) :
    ∃ w : Cycle (shifts u v), ∀ z : Class p d,
      (w.val (0,z.val),w.val (1,z.val))=b z := by
  classical
  let a (z : V) : Bit :=
    if hx : p (z+u)=d then (b ⟨z+u,hx⟩).1+(b ⟨z+u,hx⟩).2
    else if hy : p (z+v)=d then (b ⟨z+v,hy⟩).2 else 0
  refine ⟨face u v a,?_⟩
  rintro ⟨z,hz⟩
  have x : p (z+u)≠d := by simpa [map_add,hz] using hu
  have y : p (z+v)≠d := by simpa [map_add,hz] using hv
  have sep : p ((z-v)+u)≠d := by
    rw [map_add,map_sub,hz]; intro eq; apply hd
    have e : d+(p u-p v)=d+0 := calc
      _ = d-p v+p u := by abel
      _ = _ := eq.trans (add_zero d).symm
    exact sub_eq_zero.mp (add_left_cancel e)
  have mid : a z=0 := by simp only [a,x,y,dite_false]
  have first : a (z-u)=(b ⟨z,hz⟩).1+(b ⟨z,hz⟩).2 := by simp [a,hz]
  have second : a (z-v)=(b ⟨z,hz⟩).2 := by simp only [a,sep,dite_false,sub_add_cancel,hz,dite_true]
  change (a (z-u)+a (z-v),a z+a (z-v))=_
  rw [first,second,mid,zero_add,add_assoc,ZModModule.add_self,add_zero]

end ElevenTwenty.VertexLift
#print axioms ElevenTwenty.VertexLift.face
#print axioms ElevenTwenty.VertexLift.prescribe
#print axioms ElevenTwenty.VertexLift.left_zero
