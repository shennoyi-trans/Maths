import certificates.SATRows
import certificates.ChosenColumns

namespace ElevenTwenty.SATMasked
open SATRows PhysicalWalsh WalshEliminate StrongRows WeakFourier SignWick SharedReference
  WalshMultiaffine StrongReference StrongAverage

variable {A B : Type} [CommRing A] [CommRing B]

def table (f : ℕ → Bool → Bool → A) (x : Row 4) : A :=
  ∑ states : Fin order.length → Bool,
    let a := fill order states (fun _ => false)
    (blocks.map (fun s => cell f s (encode (scope s) a))).prod *
    ∏ i : Fin 4, f (136+i.val) (a (BoundaryFourier.endpoint i)) (decide (x i=1))

private theorem cell_map (φ : A →+* B) (f : ℕ → Bool → Bool → A) (s : Block) (w : ℕ) :
    φ (cell f s w) = cell (fun p y b => φ (f p y b)) s w := by
  cases s <;> simp [cell,pair,apply_ite]

theorem table_map (φ : A →+* B) (f : ℕ → Bool → Bool → A) (x : Row 4) :
    φ (table f x) = table (fun p y b => φ (f p y b)) x := by
  unfold table
  simp only [map_sum,map_mul,map_prod,map_list_prod,List.map_map,Function.comp_def,cell_map]

/-- An unmarked gadget uses the same literal rows, matched bits and unary
    endpoints as the normalized strong-reference theorem. -/
theorem private_rows [Inhabited A] (φ : localRat →+* A) (e : ℕ) (band : Port → Fin 256)
    (v : Port → A) (u : State) (z : Row 4) :
    privateValue φ e band v u z =
      table (channel (3+4*φ (CauchyReference.parameter e)) (bias (fun p => (base v p-2)+
        occupation (weights φ (CauchyReference.parameter e) band p) (u p)))) z :=
  SATRows.conditional_rows .. 

/-- Querying an internal core column restricts its one core bit. Put
    the restriction on its even endpoint. All occurrences of that column
    in the block sum already use the identical bit. -/
def keep (allow : Fin 68 → Bool → Bool) (p : ℕ) (b : Bool) : Bool :=
  if h : p<136 ∧ p%2=0 then allow ⟨p/2,by omega⟩ b else true

theorem keep_pair (allow : Fin 68 → Bool → Bool) (i : Fin 68) (b : Bool) :
    keep allow (2*i.val) b=allow i b ∧ keep allow (2*i.val+1) b=true := by
  have lt := i.isLt
  simp [keep,show 2*i.val<136 by omega,show (2*i.val+1)%2=1 by omega]

variable {n : ℕ}

def physicalChannel (g : A) (bg : ℕ → A) (cut : ℕ → Bool)
    (allow : Fin 68 → Bool → Bool) (p : ℕ) (row bit : Bool) : A :=
  if keep allow p bit then
    (if cut p then (if row then 1 else -1) else
      WeakExpansion.channel row ((if bit then g else 0)+bg p)) else 0

private theorem integral_of_at (T : signRing n A) (F : Cube n A)
    (h : ∀ x, atSign x T=F x) : Integral F :=
  (congrArg Integral (show T.val=F from funext h)).mp T.property

private theorem channel_map (φ : A →+* B) (g : A) (bg : ℕ → A) (cut : ℕ → Bool)
    (allow : Fin 68 → Bool → Bool) (p : ℕ) (y b : Bool) :
    φ (physicalChannel g bg cut allow p y b) =
      physicalChannel (φ g) (fun i => φ (bg i)) cut allow p y b := by
  cases hh : keep allow p b <;> cases hc : cut p <;> cases y <;> cases b <;>
    simp [physicalChannel,WeakExpansion.channel,hh,hc] at *

/-- A marked table with explicit SAT truth, the actual row entries at every
    strong background, cut receiver signs, and tests on matched core bits. -/
theorem marked_rows (φ : localRat →+* A) (e : ℕ) (band : ℕ → Fin 256)
    (src : ℕ → Fin 255 → Fin n) (cut : ℕ → Bool) (allow : Fin 68 → Bool → Bool) (z : Row 4) :
    Integral (fun x : Row n =>
      table (physicalChannel (φ (3+4*CauchyReference.parameter e))
        (fun p => ∑ i, if x (src p i)=1 then
          φ (2*((3+4*CauchyReference.parameter e)*halfWeight (band p) i)) else 0)
        cut allow) z) := by
  let g := φ (3+4*CauchyReference.parameter e)
  let bg := fun p => background φ e (band p) (src p)
  let T : signRing n A := table (physicalChannel (constHom g) bg cut allow) z
  let B (x : Row n) (p : ℕ) := ∑ i, if x (src p i)=1 then
    φ (2*((3+4*CauchyReference.parameter e)*halfWeight (band p) i)) else 0
  have eq (x : Row n) : atSign x T = table (physicalChannel g (B x) cut allow) z := by
    rw [show T=table (physicalChannel (constHom g) bg cut allow) z from rfl,table_map]
    apply congrArg (fun f => table f z)
    funext p y b
    rw [channel_map]
    have h : (fun p => atSign x (bg p))=B x := funext fun p => background_at .. 
    rw [h]
    rfl
  exact integral_of_at T (fun x => table (physicalChannel g (B x) cut allow) z) eq

/-- Sum out the unused unary rows for each fixed assignment to the physical
    columns. Their channel parameters may all depend on the same columns. -/
theorem idle_rows {I : Type} [Fintype I] [DecidableEq I] (v : I → A) :
    (∑ y : I → Bool, ∏ i,WeakExpansion.channel (y i) (v i))=1 := by
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => WeakExpansion.channel b (v i))]
  simp [WeakExpansion.channel]

open PacketColumns MatchedAssignments PhysicalAssembly MarkedNormalization SignAverage
variable {V Q : Type} [Fintype V] [DecidableEq V] {k t f o d extra q : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (P : Profile (Gadget V) Q (t:=t) seat w f o)

noncomputable def markedValue (φ : localRat →+* A) (e : ℕ)
    (band : ℕ → Fin 256) (src : ℕ → Fin 255 → Fin n) (cut : ℕ → Bool)
    (allow : Fin 68 → Bool → Bool) (z : Row 4) (x : Row n) : A :=
  table (physicalChannel (φ (3+4*CauchyReference.parameter e)) (fun p => ∑ i,
    if x (src p i)=1 then φ (2*((3+4*CauchyReference.parameter e)*halfWeight (band p) i)) else 0)
    cut allow) z

/-- Post-regrouping identity specialized to the literal SAT clause tables,
    the selected physical weights, and the actual number of marked gadgets. -/
theorem window_rows (φ : localRat →+* A) (reg : Function.Injective (fun x : A => 16*x))
    (hq : q≤f+o) (bands : Fin P.marksᶜ.card → Port → Fin 256)
    (v : Fin P.marksᶜ.card → Port → signRing (d+(extra+privateBits*P.marks.card)) A)
    (sp : Fin P.marksᶜ.card → Fin 4 → Fin (d+(extra+privateBits*P.marks.card)))
    (band : Fin P.marks.card → ℕ → Fin 256)
    (bg : Fin P.marks.card → ℕ → Fin 255 → Fin (d+(extra+privateBits*P.marks.card)))
    (cut : Fin P.marks.card → ℕ → Bool) (allow : Fin P.marks.card → Fin 68 → Bool → Bool)
    (p : Fin P.marks.card → Fin 4 → Fin (d+(extra+privateBits*P.marks.card)))
    (src : Fin q → Fin (d+(extra+privateBits*P.marks.card))) (b : Fin q → Bit) :
    let F i := markedValue φ (k+1+t) (band i) (bg i) (cut i) (allow i)
    let value (x : Row (d+(extra+privateBits*P.marks.card))) :=
      ((∏ i,freeWeight seat w P φ i)*(∏ i,ownedWeight seat w P φ i)) *
      (sealedValue φ (k+1+t) bands v sp x * (∏ i,F i (fun j => x (p i j)) x) *
        ∏ i,(if x (src i)=b i then 1 else 0))
    ∃ c : Cube d A, ∀ x, (∑ y,value (Fin.append x y)) =
      (2:A)^(extra+privateBits*Fintype.card (Gadget V)) * 2^(5*f+(1+t)*o) * eval c x :=
  window_term seat w P φ reg hq bands v sp p _ (fun i z => marked_rows φ (k+1+t)
    (band i) (bg i) (cut i) (allow i) z) src b

end ElevenTwenty.SATMasked
#print axioms ElevenTwenty.SATMasked.table_map
#print axioms ElevenTwenty.SATMasked.private_rows
#print axioms ElevenTwenty.SATMasked.keep_pair
#print axioms ElevenTwenty.SATMasked.marked_rows
#print axioms ElevenTwenty.SATMasked.idle_rows
#print axioms ElevenTwenty.SATMasked.window_rows
