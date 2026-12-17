import ElevenTwenty

namespace ElevenTwenty.PhysicalVertices

/-- A physical parity equation on a sum-free alphabet forces either
an empty vertex or two edges of the same color. -/
theorem sumFree_vertex {G : Type*} [AddCommGroup G]
    (twice : ∀ a : G, a+a=0) (S : Set G)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S)
    {x y z : G} (hx : x=0 ∨ x∈S) (hy : y=0 ∨ y∈S) (hz : z=0 ∨ z∈S)
    (vertex : x+y+z=0) :
    (x=0 ∧ y=z) ∨ (y=0 ∧ x=z) ∨ (z=0 ∧ x=y) := by
  have solve {a b c : G} (h : a+b+c=0) : a+b=c := calc
    a+b = (a+b+c)+c := by rw [add_assoc (a+b), twice c, add_zero]
    _ = c := by rw [h, zero_add]
  have h := solve vertex
  rcases hx with hx | hx
  · exact Or.inl ⟨hx, by simpa [hx] using h⟩
  rcases hy with hy | hy
  · exact Or.inr (Or.inl ⟨hy, by simpa [hy] using h⟩)
  rcases hz with hz | hz
  · have hh : x+z+y=0 := by rw [add_right_comm x z y]; exact vertex
    exact Or.inr (Or.inr ⟨hz, by simpa [hz] using solve hh⟩)
  exact False.elim (hs x hx y hy (by simpa only [h] using hz))

/-- An explicit exponent saving after accounting for defects. -/
theorem defect_cost :
    (18+24 : ℚ)/65536 < 1/1024 ∧
    (1/128 : ℚ)+1/1536+1/32768 < 1/112 ∧
    (31:ℕ)^24 < 2^119 := by norm_num

/-- Integer form of the affine-inventory budget at exception rate 1/64. -/
theorem affine_tail_integer :
    (20:ℕ)^15360 * 7^240 * 64^15360 < 2^68849 * 63^15120 := by decide +kernel

theorem variable_packet_budget :
    (1/256 : ℚ)-25/32768-2/(3*1024)-1/1024 > 1/1024 := by norm_num

end ElevenTwenty.PhysicalVertices

#print axioms ElevenTwenty.PhysicalVertices.sumFree_vertex
#print axioms ElevenTwenty.PhysicalVertices.defect_cost
#print axioms ElevenTwenty.PhysicalVertices.affine_tail_integer
#print axioms ElevenTwenty.PhysicalVertices.variable_packet_budget
