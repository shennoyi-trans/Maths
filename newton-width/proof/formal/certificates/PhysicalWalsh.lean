import certificates.GadgetCutParity

namespace ElevenTwenty.PhysicalWalsh

/-- Signs and variable order of the physical parity/choice gadget. -/
abbrev clauses := GadgetCutParity.clauses

def nclauses (v : Nat) := clauses.flatten.countP (fun l => l.natAbs == v)
def chainLength (v : Nat) := max 1 (nclauses v + (if v ≤ 4 then 1 else 0) - 2)
def start (v : Nat) := ((List.range (v-1)).map (fun i => chainLength (i+1))).sum
def node (v pos : Nat) := start v + min (chainLength v - 1) (pos-1)
def trees : List (Nat × Nat) := (List.range 10).flatMap fun i =>
  (List.range (chainLength (i+1)-1)).map fun k => (start (i+1)+k,start (i+1)+k+1)
def occurrenceNode (i : Nat) :=
  let v := (clauses.flatten[i]!).natAbs
  node v ((clauses.flatten.take i).countP (fun l => l.natAbs == v))

def order : List Nat := [29,30,28,31,27,0,2,3,5,8,11,12,1,4,13,14,15,6,16,18,7,
  17,19,20,21,9,22,24,10,23,25,26]

structure Arithmetic (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

structure Factor (α : Type) where
  scope : List Nat
  table : Array α

def project (large small : List Nat) (bits : Nat) :=
  (small.zipIdx.map (fun (v,j) => if bits.testBit (large.idxOf v) then 2^j else 0)).sum

def contract {α} [Inhabited α] (r : Arithmetic α) (fs : List (Factor α)) (v : Nat) : List (Factor α) :=
  let (used,rest) := fs.partition (fun f => f.scope.contains v)
  let tail := ((used.flatMap Factor.scope).eraseDups).erase v
  let large := v::tail
  let term := fun x => used.foldl (fun a (f : Factor α) => r.mul a f.table[project large f.scope x]!) r.one
  let table := (List.range (2^tail.length)).map (fun x => r.add (term (2*x)) (term (2*x+1)))
  rest ++ [⟨tail,table.toArray⟩]

inductive Term where
  | zero | one | slope | port (i : Nat)
  | add (x y : Term) | sub (x y : Term) | mul (x y : Term)
deriving Inhabited
def syntaxOps : Arithmetic Term := ⟨.zero,.one,.add,.sub,.mul⟩
def interpret {α} (r : Arithmetic α) (g : α) (b : Nat → α) : Term → α
  | .zero => r.zero
  | .one => r.one
  | .slope => g
  | .port i => b i
  | .add x y => r.add (interpret r g b x) (interpret r g b y)
  | .sub x y => r.sub (interpret r g b x) (interpret r g b y)
  | .mul x y => r.mul (interpret r g b x) (interpret r g b y)

def mapped {α β} (f : α → β) (t : Factor α) : Factor β := ⟨t.scope,t.table.map f⟩

/-- Each table entry is the unevaluated integer expression at its original
ports. Only the fixed local factors are reified. -/
def primitiveTables (mask : Nat) : List (Factor Term) := Id.run do
  let r := syntaxOps
  let bias := Term.port
  let chan := fun p y bit =>
    let x := if bit == 0 then bias p else r.add (bias p) Term.slope
    if y == 0 then r.sub r.one x else x
  let join := fun edge y z => r.add (r.mul (chan (2*edge) y 0) (chan (2*edge+1) z 0))
    (r.mul (chan (2*edge) y 1) (chan (2*edge+1) z 1))
  let mut fs := []
  let mut offset := 0
  for cl in clauses do
    let ix := cl.zipIdx
    let scope := ix.map (fun (_,j) => occurrenceNode (offset+j))
    let entry := fun word =>
      let total := ix.foldl (fun a (_,j) =>
        let b := (word / 2^j) % 2
        r.mul a (r.add (join (offset+j) 0 b) (join (offset+j) 1 b))) r.one
      let bad := ix.foldl (fun a (lit,j) => r.mul a
        (join (offset+j) (if lit < 0 then 1 else 0) ((word / 2^j) % 2))) r.one
      r.sub total bad
    fs := fs ++ [⟨scope,((List.range (2^cl.length)).map entry).toArray⟩]
    offset := offset+cl.length
  for ((x,y),j) in trees.zipIdx do
    fs := fs ++ [⟨[x,y],((List.range 4).map (fun w => join (offset+j) (w%2) (w/2))).toArray⟩]
  for i in List.range 4 do
    let v := i+1
    let p := 2*(offset+trees.length)+i
    let op := if mask.testBit (3-i) then r.sub else r.add
    fs := fs ++ [⟨[node v (nclauses v)],((List.range 2).map (fun y => op (chan p y 0) (chan p y 1))).toArray⟩]
  return fs

def physicalFactors {α} (r : Arithmetic α) (g : α) (b : Nat → α) (m : Nat) :=
  (primitiveTables m).map (mapped (interpret r g b))

def walsh {α} [Inhabited α] (r : Arithmetic α) (slope : α) (bias : Nat → α) (mask : Nat) :=
  let fs := order.foldl (contract r) (physicalFactors r slope bias mask)
  fs.foldl (fun x f => r.mul x f.table[0]!) r.one

def mod64 : Arithmetic Nat :=
  ⟨0,1,fun a b => (a+b)%64,fun a b => (a+64-b)%64,fun a b => (a*b)%64⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem inventory : clauses.length = 17 ∧ clauses.flatten.length = 46 ∧ start 11 = 32 ∧
    trees.length = 22 ∧ order.length = 32 ∧
    (List.range 32).all (fun i => order.count i == 1) = true := by decide +kernel

def baseSample (g mask : Nat) := walsh mod64 g (fun _ => 2) mask

structure Planes where
  a : Nat
  b : Nat
  c : Nat
deriving BEq, DecidableEq, Inhabited

def lanes := 2^141-1
def plus (x y : Planes) : Planes :=
  let t := x.a &&& y.a
  let b := x.b ^^^ y.b
  ⟨x.a ^^^ y.a, b ^^^ t, x.c ^^^ y.c ^^^ (x.b &&& y.b) ^^^ (b &&& t)⟩
def neg (x : Planes) : Planes := ⟨x.a,x.b ^^^ x.a,x.c ^^^ (x.a ||| x.b)⟩
def times (x y : Planes) : Planes :=
  let l := x.a &&& y.b
  let r := x.b &&& y.a
  ⟨x.a &&& y.a,l ^^^ r,(x.c &&& y.a) ^^^ (x.b &&& y.b) ^^^ (x.a &&& y.c) ^^^ (l &&& r)⟩
def mod8 : Arithmetic Planes := ⟨⟨0,0,0⟩,⟨lanes,0,0⟩,plus,fun x y => plus x (neg y),times⟩

def singles (high : Bool) (mask : Nat) :=
  walsh mod8 ⟨lanes,lanes,if high then lanes else 0⟩ (fun p => ⟨2^p,lanes,0⟩) mask

def checks (mask : Nat) : Bool :=
  let a := baseSample 3 mask
  let b := baseSample 7 mask
  let c := baseSample 63 mask
  let target := if [4,8,14].contains mask then 16 else 0
  a%32 == target && b == c && (b+c)%64 == (2*a)%64 &&
    singles false mask == ⟨0,0,0⟩ && singles true mask == ⟨0,0,0⟩

private theorem check0 : checks 0 = true := by decide +kernel
private theorem check1 : checks 1 = true := by decide +kernel
private theorem check2 : checks 2 = true := by decide +kernel
private theorem check3 : checks 3 = true := by decide +kernel
private theorem check4 : checks 4 = true := by decide +kernel
private theorem check5 : checks 5 = true := by decide +kernel
private theorem check6 : checks 6 = true := by decide +kernel
private theorem check7 : checks 7 = true := by decide +kernel
private theorem check8 : checks 8 = true := by decide +kernel
private theorem check9 : checks 9 = true := by decide +kernel
private theorem check10 : checks 10 = true := by decide +kernel
private theorem check11 : checks 11 = true := by decide +kernel
private theorem check12 : checks 12 = true := by decide +kernel
private theorem check13 : checks 13 = true := by decide +kernel
private theorem check14 : checks 14 = true := by decide +kernel
private theorem check15 : checks 15 = true := by decide +kernel

theorem all_masks : (List.range 16).all checks = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all checks = true
  simp only [List.all_cons,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,Bool.and_self]

def square := 2^(140*140)-1
def stripe := square / (2^140-1)
def flips (p : Nat) := ((2^140-1) <<< (140*p)) ||| (stripe <<< p)
def mod2 : Arithmetic Nat := ⟨0,square,(· ^^^ ·),(· ^^^ ·),(· &&& ·)⟩

set_option exponentiation.threshold 22000 in
theorem pair_table : walsh mod2 square flips 0 = 0 := by decide +kernel
end ElevenTwenty.PhysicalWalsh
#print axioms ElevenTwenty.PhysicalWalsh.inventory
#print axioms ElevenTwenty.PhysicalWalsh.all_masks
#print axioms ElevenTwenty.PhysicalWalsh.pair_table
