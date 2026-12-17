import certificates.PhysicalWalsh
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace ElevenTwenty.WalshEliminate
open PhysicalWalsh

abbrev Assignment := Nat → Bool
def encode (xs : List Nat) (a : Assignment) :=
  xs.foldr (fun v n => (a v).toNat + 2*n) 0
def update (a : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun j => if j=v then b else a j

private theorem bounded (xs : List Nat) (a : Assignment) : encode xs a < 2^xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons i xs ih =>
    simp only [encode,List.foldr_cons,List.length_cons,pow_succ] at *
    cases a i <;> simp <;> omega

private theorem read_cons (b : Bool) (x : Nat) (j : Nat) :
    (b.toNat+2*x).testBit (j+1) = x.testBit j := by
  rw [Nat.testBit_add_one]
  congr 1
  cases b <;> simp; omega

private theorem read_head (b : Bool) (x : Nat) : (b.toNat+2*x).testBit 0=b := by
  cases b <;> simp [Nat.testBit_eq_decide_div_mod_eq]

private theorem read_encode (xs : List Nat) (a : Assignment) (i : Nat) (h : i∈xs) :
    (encode xs a).testBit (xs.idxOf i) = a i := by
  induction xs with
  | nil => simp at h
  | cons v xs ih =>
    by_cases e : v=i
    · subst i
      simpa only [encode,List.foldr_cons,List.idxOf_cons_self] using read_head (a v) (encode xs a)
    · have hh : i∈xs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp only [encode,List.foldr_cons,List.idxOf_cons,beq_iff_eq,e,↓reduceIte]
      exact (read_cons _ _ _).trans (ih hh)

private theorem zip_sum (xs : List Nat) (a : Assignment) (k : Nat) :
    ((xs.zipIdx k).map (fun (i,j) => if a i then 2^j else 0)).sum = 2^k*encode xs a := by
  induction xs generalizing k with
  | nil => simp [encode]
  | cons i xs ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,ih,encode,List.foldr_cons,pow_succ]
    cases a i <;> simp <;> ring

private theorem project_eq (large small : List Nat) (bits : Nat) :
    project large small bits = encode small (fun v => bits.testBit (large.idxOf v)) := by
  simpa only [project,pow_zero,one_mul] using zip_sum small (fun v => bits.testBit (large.idxOf v)) 0

private theorem encode_congr {a b : Assignment} (xs : List Nat) (h : ∀ i ∈ xs, a i=b i) :
    encode xs a = encode xs b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (a i).toNat+2*encode xs a = (b i).toNat+2*encode xs b
    rw [h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

variable {R : Type} [CommRing R] [Inhabited R]
def ops (R : Type) [CommRing R] : Arithmetic R := ⟨0,1,(·+·),(·-·),(·*·)⟩
def value (fs : List (Factor R)) (a : Assignment) :=
  (fs.map (fun f => f.table[encode f.scope a]!)).prod

private theorem separate (fs : List (Factor R)) (v : Nat) (a : Assignment) :
    value fs a = value (fs.filter (fun t => t.scope.contains v)) a *
      value (fs.filter (fun t => !(t.scope.contains v))) a := by
  induction fs with
  | nil => simp [value]
  | cons t ts ih =>
    cases h : t.scope.contains v <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true,
        value,List.map_cons,List.prod_cons] at * <;> rw [ih] <;> ring

/-- One bucket equals the sum of its two possible physical vertex states
in every outside assignment and coefficient ring. -/
theorem contract_value (fs : List (Factor R)) (v : Nat) (a : Assignment) :
    value (contract (ops R) fs v) a = value fs (update a v false) + value fs (update a v true) := by
  let used := fs.filter (fun t => t.scope.contains v)
  let rest := fs.filter (fun t => !(t.scope.contains v))
  let tail := (used.flatMap Factor.scope).eraseDups.erase v
  let key := encode tail a
  have idx (t : Factor R) (ht : t ∈ used) (b : Bool) :
      project (v::tail) t.scope (2*key+b.toNat) = encode t.scope (update a v b) := by
    rw [project_eq]
    apply encode_congr
    intro i hi
    by_cases hv : i=v
    · subst i
      simp only [List.idxOf_cons_self,update,↓reduceIte]
      rw [Nat.add_comm,read_head]
    · have hh : i∈tail := List.mem_erase_of_ne hv |>.mpr (by
        simp only [List.mem_eraseDups,List.mem_flatMap]
        exact ⟨t,ht,hi⟩)
      simp only [List.idxOf_cons,beq_iff_eq,hv,Ne.symm hv,↓reduceIte,update]
      rw [Nat.add_comm,read_cons]
      exact read_encode _ _ _ hh
  have prod (b : Bool) : used.foldl (fun x (t : Factor R) =>
      x*t.table[project (v::tail) t.scope (2*key+b.toNat)]!) 1 = value used (update a v b) := by
    have e := List.map_congr_left (fun t ht => congrArg (fun n => t.table[n]!) (idx t ht b))
    unfold value
    rw [← e,List.prod_eq_foldl,List.foldl_map]
  have rest_eq (b : Bool) : value rest (update a v b) = value rest a := by
    unfold value
    apply congrArg List.prod
    apply List.map_congr_left
    intro t ht
    have hn : v∉t.scope := by simpa [rest] using (List.mem_filter.mp ht).2
    apply congrArg (fun n => t.table[n]!)
    apply encode_congr
    intro j hj
    simp [update,show j≠v by rintro rfl; exact hn hj]
  have part : fs.partition (fun t => t.scope.contains v) = (used,rest) := List.partition_eq_filter_filter
  have key_lt := bounded tail a
  have step : value (contract (ops R) fs v) a = value rest a *
      (value used (update a v false)+value used (update a v true)) := by
    simp only [contract,part,value,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
    congr 1
    change (((List.range (2^tail.length)).map _).toArray[encode tail a]!) = _
    rw [getElem!_pos _ _ (by simpa using key_lt)]
    simp only [List.getElem_toArray,List.getElem_map,List.getElem_range,ops]
    exact congrArg₂ (·+·) (by simpa [key,tail,value] using prod false)
      (by simpa [key,tail,value] using prod true)
  rw [step,separate fs v (update a v false),separate fs v (update a v true)]
  change _ = value used _ * value rest _ + value used _ * value rest _
  rw [rest_eq,rest_eq]
  ring

def fill : (vs : List Nat) → (Fin vs.length → Bool) → Assignment → Assignment
  | [], _, a => a
  | v::vs, bits, a => update (fill vs (fun j => bits j.succ) a) v (bits 0)

theorem fill_at (vs : List Nat) (bits : Fin vs.length → Bool) (a : Assignment)
    (v : Nat) (hv : v∈vs) :
    fill vs bits a v = bits ⟨vs.idxOf v, List.idxOf_lt_length_of_mem hv⟩ := by
  induction vs with
  | nil => simp at hv
  | cons i vs ih =>
    by_cases h : i=v
    · subst i; simp [fill,update]
    · have ht := (List.mem_cons.mp hv).resolve_left (Ne.symm h)
      simp only [fill,update,Ne.symm h,↓reduceIte]
      rw [ih _ ht]
      congr 1
      apply Fin.ext
      simp [h]

theorem fold_sum (vs : List Nat) (fs : List (Factor R)) (a : Assignment) :
    value (vs.foldl (contract (ops R)) fs) a =
      ∑ bits : Fin vs.length → Bool, value fs (fill vs bits a) := by
  classical
  induction vs generalizing fs with
  | nil => simp [fill]
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    simp_rw [contract_value,Finset.sum_add_distrib]
    let e := Fin.consEquiv (fun _ : Fin (vs.length+1) => Bool)
    refine Eq.trans ?_ (e.sum_comp (fun bits => value fs (fill (v::vs) bits a)))
    rw [Fintype.sum_prod_type]
    simp [e,Fin.consEquiv,fill,add_comm]

/-- The executable 32-bucket contraction is the full sum over all
Boolean states of the split equality rows. -/
theorem physical_sum (g : R) (b : Nat → R) (m : Nat) :
    walsh (ops R) g b m = ∑ bits : Fin order.length → Bool,
      value (physicalFactors (ops R) g b m) (fill order bits (fun _ => false)) := by
  rw [← fold_sum]
  have hz (xs : List Nat) : encode xs (fun _ => false) = 0 := by
    induction xs <;> simp_all [encode]
  unfold value walsh
  simp only [hz,List.prod_eq_foldl,List.foldl_map,ops]

end ElevenTwenty.WalshEliminate
#print axioms ElevenTwenty.WalshEliminate.contract_value
#print axioms ElevenTwenty.WalshEliminate.fill_at
#print axioms ElevenTwenty.WalshEliminate.fold_sum
#print axioms ElevenTwenty.WalshEliminate.physical_sum
