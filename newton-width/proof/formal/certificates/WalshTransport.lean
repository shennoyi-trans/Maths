import certificates.PhysicalWalsh
import Mathlib.Tactic.FinCases

namespace ElevenTwenty.WalshTransport
open PhysicalWalsh

structure Hom {α β : Type} [Inhabited α] [Inhabited β] (r : Arithmetic α) (s : Arithmetic β)
    (f : α → β) : Prop where
  deflt : f default = default
  one : f r.one = s.one
  zero : f r.zero = s.zero
  add : ∀ x y, f (r.add x y) = s.add (f x) (f y)
  sub : ∀ x y, f (r.sub x y) = s.sub (f x) (f y)
  mul : ∀ x y, f (r.mul x y) = s.mul (f x) (f y)

private theorem lookup {α β} [Inhabited α] [Inhabited β] (f : α → β)
    (hd : f default = default) (t : Array α) (j : Nat) : (t.map f)[j]! = f t[j]! := by
  by_cases h : j<t.size
  · rw [getElem!_pos t j h,getElem!_pos _ j (by simpa using h),Array.getElem_map]
  · rw [getElem!_neg t j h,getElem!_neg _ j (by simpa using h),hd]

private theorem product {α β} [Inhabited α] [Inhabited β] {r : Arithmetic α} {s : Arithmetic β}
    {f : α → β} (h : Hom r s f) (fs : List (Factor α)) (index : List Nat → Nat) :
    (fs.map (mapped f)).foldl (fun a (t : Factor β) => s.mul a t.table[index t.scope]!) s.one =
    f (fs.foldl (fun a (t : Factor α) => r.mul a t.table[index t.scope]!) r.one) := by
  rw [List.foldl_map,← h.one]
  apply List.foldl_hom
  intro a t
  simp only [mapped,lookup f h.deflt,h.mul]

theorem contract_map {α β} [Inhabited α] [Inhabited β] {r : Arithmetic α} {s : Arithmetic β}
    {f : α → β} (h : Hom r s f) (fs : List (Factor α)) (v : Nat) :
    contract s (fs.map (mapped f)) v = (contract r fs v).map (mapped f) := by
  let used := fs.filter (fun t => t.scope.contains v)
  let rest := fs.filter (fun t => !(t.scope.contains v))
  have part : (fs.map (mapped f)).partition (fun t => t.scope.contains v) =
      (used.map (mapped f),rest.map (mapped f)) := by
    simp [used,rest,List.partition_eq_filter_filter,List.filter_map,mapped,Function.comp_def]
    exact ⟨rfl,rfl⟩
  have part' : fs.partition (fun t => t.scope.contains v) = (used,rest) := List.partition_eq_filter_filter
  have sc : (used.map (mapped f)).flatMap Factor.scope = used.flatMap Factor.scope := by
    simp [List.flatMap_map,mapped]
  simp only [contract,part,part',sc,List.map_append,List.map_cons,List.map_nil,mapped,
    List.map_toArray,List.map_map]
  congr 1
  congr 2
  apply congrArg List.toArray
  apply List.map_congr_left
  intro x _
  dsimp only [Function.comp_apply]
  rw [h.add]
  let large := v :: (used.flatMap Factor.scope).eraseDups.erase v
  congr 1
  · exact product h used (fun scope => project large scope (2*x))
  · exact product h used (fun scope => project large scope (2*x+1))

private theorem inter_hom {α β} [Inhabited α] [Inhabited β] {r : Arithmetic α} {s : Arithmetic β}
    {f : α → β} (h : Hom r s f) (g : α) (b : Nat → α) (t : Term) :
    f (interpret r g b t) = interpret s (f g) (f ∘ b) t := by
  induction t with
  | zero => exact h.zero
  | one => exact h.one
  | port | slope => rfl
  | add x y hx hy => exact (h.add _ _).trans (congrArg₂ s.add hx hy)
  | sub x y hx hy => exact (h.sub _ _).trans (congrArg₂ s.sub hx hy)
  | mul x y hx hy => exact (h.mul _ _).trans (congrArg₂ s.mul hx hy)

theorem walsh_map {α β} [Inhabited α] [Inhabited β] {r : Arithmetic α} {s : Arithmetic β}
    {f : α → β} (h : Hom r s f) (g : α) (b : Nat → α) (m : Fin 16) :
    walsh s (f g) (f ∘ b) m = f (walsh r g b m) := by
  have inp : physicalFactors s (f g) (f ∘ b) m = (physicalFactors r g b m).map (mapped f) := by
    simp only [physicalFactors,List.map_map]
    apply List.map_congr_left
    intro x _
    simp [Function.comp_def,mapped,Array.map_map,inter_hom h]
  unfold walsh
  rw [inp,List.foldl_hom (List.map (mapped f)) (fun fs v => contract_map h fs v)]
  exact product h _ (fun _ => 0)

end ElevenTwenty.WalshTransport
#print axioms ElevenTwenty.WalshTransport.contract_map
#print axioms ElevenTwenty.WalshTransport.walsh_map
