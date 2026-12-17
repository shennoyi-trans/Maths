import certificates.UnaryCompletion

namespace ElevenTwenty.ChildMarginal
open SignWick UnaryCompletion
open scoped Classical

variable {A C E N B K H U U' R : Type} [CommRing R] [Fintype A] [Fintype C] [Fintype E]
  [Fintype N] [Fintype B] [Fintype K] [Fintype H] [Fintype U] [Fintype U']

/-- Compare two *independently enumerated* endpoint inventories by summing
    their genuine unary and residual states. The larger one is a scalar
    multiple over every coefficient ring, including in finite precision. -/
theorem restrict_stock (old : C × Bool ≃ A) (all : E × Bool ≃ N) (kept : B × Bool ≃ K)
    (less : Fintype.card B≤Fintype.card E) (obs : (C → Bit) → H → R)
    (big : (A ⊕ N → Bit) → H → U → R) (small : (A ⊕ K → Bit) → H → U' → R) :
    raw old all obs big=(2:R)^(Fintype.card E-Fintype.card B)*raw old kept obs small := by
  rw [eliminate,eliminate,←mul_assoc,←pow_add,Nat.sub_add_cancel less]

end ElevenTwenty.ChildMarginal
#print axioms ElevenTwenty.ChildMarginal.restrict_stock
