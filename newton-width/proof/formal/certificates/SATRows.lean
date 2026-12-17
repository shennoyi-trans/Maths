import certificates.BoundaryFourier

namespace ElevenTwenty.SATRows
open PhysicalWalsh WalshSamples WalshEliminate BoundaryFourier SignWick

inductive Block where
  | clause (start : ℕ) (lits : List ℤ)
  | wire (edge left right : ℕ)

def blocks : List Block :=
  (clauses.zipIdx.map fun (lits,i) => Block.clause ((clauses.take i).flatten.length) lits) ++
  (trees.zipIdx.map fun ((left,right),i) => Block.wire (clauses.flatten.length+i) left right)

def scope : Block → List ℕ
  | .clause start lits => List.ofFn fun i : Fin lits.length => occurrenceNode (start+i)
  | .wire _ l r => [l,r]

def ports : Block → List ℕ
  | .clause start lits => List.ofFn fun i : Fin lits.length => start+i
  | .wire e _ _ => [e]

theorem internal_partition : blocks.flatMap ports=List.range 68 := by decide +kernel

def channelTree (p : ℕ) (row core : Bool) : Term :=
  let v := if core then Term.add (Term.port p) Term.slope else Term.port p
  if row then v else Term.sub Term.one v

def joined (e : ℕ) (row node : Bool) : Term :=
  let atBit := fun b => Term.mul (channelTree (2*e) row b) (channelTree (2*e+1) node b)
  .add (atBit false) (atBit true)

def bad (lits : List ℤ) (i : Fin lits.length) := decide (lits[i]<0)

def syntaxCell (s : Block) (word : ℕ) : Term :=
  match s with
  | .wire e _ _ => joined e (word.testBit 0) (word.testBit 1)
  | .clause start lits =>
    let term (i : Fin lits.length) (y : Bool) := joined (start+i) y (word.testBit i)
    .sub ((List.ofFn (fun i => Term.add (term i false) (term i true))).foldl Term.mul Term.one)
      ((List.ofFn (fun i => term i (bad lits i))).foldl Term.mul Term.one)

def factor (s : Block) : Factor Term :=
  ⟨scope s, ((List.range (2^(scope s).length)).map (syntaxCell s)).toArray⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem actual_cells : blocks.map factor=inside := by decide +kernel

variable {S : Type} [CommRing S]

def channel (g : S) (bias : ℕ → S) (p : ℕ) (y b : Bool) : S :=
  let v := if b then bias p+g else bias p
  if y then v else 1-v

def pair (f : ℕ → Bool → Bool → S) (e : ℕ) (y z b : Bool) :=
  f (2*e) y b * f (2*e+1) z b

/-- Raw clause truth and shared core bits. Each literal uses its own
    matched bit at both channel endpoints. The unique unsatisfied row
    assignment is read from the signed literal list. -/
def cell (f : ℕ → Bool → Bool → S) (s : Block) (word : ℕ) : S :=
  match s with
  | .wire e _ _ => ∑ b, pair f e (word.testBit 0) (word.testBit 1) b
  | .clause start lits => ∑ y : Fin lits.length → Bool, if y=bad lits then 0 else
      ∑ b : Fin lits.length → Bool, ∏ i : Fin lits.length, pair f (start+i) (y i) (word.testBit i) (b i)

private theorem fold_eval (g : S) (bias : ℕ → S) (xs : List Term) (z : Term) :
    interpret (ringOps S) g bias (xs.foldl Term.mul z) =
      interpret (ringOps S) g bias z * (xs.map (interpret (ringOps S) g bias)).prod := by
  induction xs generalizing z with
  | nil => simp
  | cons h xs ih => simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih]; exact mul_assoc .. 

private theorem join_eval (g : S) (bias : ℕ → S) (e : ℕ) (y z : Bool) :
    interpret (ringOps S) g bias (joined e y z) = ∑ b,pair (channel g bias) e y z b := by
  cases y <;> cases z <;> simp [joined,channelTree,interpret,ringOps,pair,channel,add_comm]

theorem clause_sum {n : ℕ} (failed : Fin n → Bool) (f : Fin n → Bool → Bool → S) :
    (∑ y : Fin n → Bool, if y=failed then 0 else ∑ b : Fin n → Bool, ∏ i,f i (y i) (b i)) =
      (∏ i, ((∑ b,f i false b)+(∑ b,f i true b))) - ∏ i, ∑ b,f i (failed i) b := by
  classical
  let J (i : Fin n) (y : Bool) := ∑ b,f i y b
  have separate (y : Fin n → Bool) : (∑ b : Fin n → Bool, ∏ i,f i (y i) (b i))=∏ i,J i (y i) :=
    (Fintype.prod_sum _).symm
  simp_rw [separate]
  let F (y : Fin n → Bool) := ∏ i,J i (y i)
  have remove (y : Fin n → Bool) : (if y=failed then 0 else F y)= F y-(if y=failed then F y else 0) := by
    split <;> simp
  change (∑ y,if y=failed then 0 else F y)=_
  simp_rw [remove]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  congr 1
  change (∑ y : Fin n → Bool, ∏ i,J i (y i))=_
  rw [← Fintype.prod_sum]
  simp [J,add_comm]

theorem cell_eval (g : S) (bias : ℕ → S) (s : Block) (word : ℕ) :
    interpret (ringOps S) g bias (syntaxCell s word)=cell (channel g bias) s word := by
  cases s with
  | wire e l r => exact join_eval g bias e (word.testBit 0) (word.testBit 1)
  | clause start lits =>
    change interpret (ringOps S) g bias _ - interpret (ringOps S) g bias _ = _
    rw [fold_eval,fold_eval]
    simp only [List.map_ofFn,List.prod_ofFn]
    change 1*(∏ i : Fin lits.length, (interpret (ringOps S) g bias (joined (start+i) false (word.testBit i))+
      interpret (ringOps S) g bias (joined (start+i) true (word.testBit i)))) -
      1*(∏ i : Fin lits.length, interpret (ringOps S) g bias (joined (start+i) (bad lits i) (word.testBit i))) = _
    simp_rw [one_mul,join_eval]
    exact (clause_sum (bad lits) (fun i y b => pair (channel g bias) (start+i) y (word.testBit i) b)).symm

private theorem fits (a : Assignment) (xs : List ℕ) : encode xs a<2^xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons i xs ih =>
    change (a i).toNat+2*encode xs a<2^(xs.length+1)
    rw [pow_succ]
    cases a i <;> simp <;> omega

private theorem boundary_eval (g : S) (bias : ℕ → S) (i : Fin 4) (y b : Bool) :
    interpret (ringOps S) g bias (channelTerm i y b) = channel g bias (136+i.val) y b := by
  cases y <;> cases b <;> rfl

variable [Inhabited S]

theorem inside_rows (g : S) (bias : ℕ → S) (a : Assignment) :
    insideWeight g bias a = (blocks.map fun s => cell (channel g bias) s (encode (scope s) a)).prod := by
  unfold insideWeight value
  rw [← actual_cells]
  simp only [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  simp [Function.comp_def,mapped,factor,getElem!_pos, fits a,cell_eval]

theorem conditional_rows (g : S) (bias : ℕ → S) (x : Row 4) :
    conditional g bias x = ∑ states : Fin order.length → Bool,
      let a := fill order states (fun _ => false)
      (blocks.map (fun s => cell (channel g bias) s (encode (scope s) a))).prod *
      ∏ i : Fin 4, channel g bias (136+i.val) (a (endpoint i)) (decide (x i=1)) := by
  unfold conditional
  apply Finset.sum_congr rfl
  intro states _
  dsimp only
  simp only [inside_rows,entry,boundary_eval]

end ElevenTwenty.SATRows
#print axioms ElevenTwenty.SATRows.internal_partition
#print axioms ElevenTwenty.SATRows.actual_cells
#print axioms ElevenTwenty.SATRows.clause_sum
#print axioms ElevenTwenty.SATRows.cell_eval
#print axioms ElevenTwenty.SATRows.inside_rows
#print axioms ElevenTwenty.SATRows.conditional_rows
