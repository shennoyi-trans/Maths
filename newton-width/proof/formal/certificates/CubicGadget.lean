import certificates.SignWick

namespace ElevenTwenty.CubicGadget
open ElevenTwenty.SignWick

structure Ports (d : ℕ) where
  a : Fin d
  b : Fin d
  c : Fin d

variable {d : ℕ}
def mask (p : Ports d) := unitBit p.a + unitBit p.b
def incidence (p : Ports d) := mask p + unitBit p.c

/-- Multiplication by the actual four-port gadget's surviving cubic
polynomial after its private fourth bit has been averaged. -/
def cubic (p : Ports d) (f : Row d → Bit) (z : Row d) :=
  f (z+unitBit p.a) + f (z+unitBit p.b) + f (z+incidence p)

private theorem unit_cancel (j : Fin d) : unitBit j + unitBit j = 0 := by
  funext k
  exact ZModModule.add_self _

private theorem insert_vertex (p : Ports d) (f : Row d → Bit) (z : Row d) :
    insertForm (incidence p) f z =
      f (z+unitBit p.a) + f (z+unitBit p.b) + f (z+unitBit p.c) := by
  unfold insertForm incidence mask
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, unitBit, ite_mul]

def product : List (Ports d) → Row d → Bit
  | [], z => if z = 0 then 1 else 0
  | p :: ps, z => cubic p (product ps) z

theorem product_shift (ps : List (Ports d)) (z : Row d) :
    product ps z = coeff (ps.map incidence) (z + (ps.map mask).sum) := by
  induction ps generalizing z with
  | nil => simp [product,coeff]
  | cons p ps ih =>
    simp only [product,cubic,ih,List.map_cons,List.sum_cons,coeff,insert_vertex]
    let s := (ps.map mask).sum
    have xa : z + (mask p + s) + unitBit p.a = z + unitBit p.b + s := by
      unfold mask
      calc
        _ = z + unitBit p.b + s + (unitBit p.a + unitBit p.a) := by ac_rfl
        _ = _ := by rw [unit_cancel, add_zero]
    have xb : z + (mask p + s) + unitBit p.b = z + unitBit p.a + s := by
      unfold mask
      calc
        _ = z + unitBit p.a + s + (unitBit p.b + unitBit p.b) := by ac_rfl
        _ = _ := by rw [unit_cancel, add_zero]
    have xc : z + (mask p + s) + unitBit p.c = z + incidence p + s := by
      unfold incidence
      ac_rfl
    rw [xa,xb,xc]
    dsimp only [s]
    ac_rfl

/-- The two nonmatching ports at each vertex are paired across gadgets;
both occurrences refer to the same physical sign. -/
theorem paired_product (ps : List (Ports d)) (edges : List (Fin d))
    (paired : (ps.flatMap (fun p => [p.a,p.b])).Perm (edges++edges)) (z : Row d) :
    product ps z = coeff (ps.map incidence) z := by
  have h := (paired.map unitBit).sum_eq
  have sides : ((ps.flatMap (fun p => [p.a,p.b])).map unitBit).sum = (ps.map mask).sum := by
    clear paired h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,add_zero,ih,mask]
  rw [sides, List.map_append, List.sum_append] at h
  have zero : (ps.map mask).sum = 0 := by
    rw [h]
    funext k
    exact ZModModule.add_self _
  rw [product_shift,zero,add_zero]

end ElevenTwenty.CubicGadget
#print axioms ElevenTwenty.CubicGadget.paired_product
