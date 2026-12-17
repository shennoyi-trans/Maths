import certificates.InstalledLocalRows
import certificates.AmbientSquarefree
import certificates.ChildRowStock
import certificates.Packetwise

namespace ElevenTwenty.PhysicalChildArray
open PacketColumns MatchedAssignments CompleteNewtonModes InstalledSourceForms InstalledLocalRows
open StockRowKernel PhysicalCoordinates RepairedRoot CoreStockLabels CompletedWindow DirectWindow
open SignWick GroupedCoefficient MvPolynomial Finset
open scoped Classical
attribute [local irreducible] ZMod Nat.pow
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
variable {f k t b : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "M" => Mode f k t
local notation "rowState" => Urows (f:=f) (k:=k) (t:=t)
local notation "realPort" => InstalledLocalRows.Core (f:=f) (k:=k) (t:=t)
local notation "code" => RepairedForms.codec
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) code
local notation "fits" => fit (f:=f) (k:=k) (t:=t) code
local notation "mv" => move f (k+(t+8))

variable {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S)

private noncomputable def sumBits {C D H : Type} [Fintype C] [Fintype D] [Fintype H]
    (G : (C ⊕ D → Bit) → H → S) : S := by
  classical
  exact ∑ r : D → Bit,∑ a : C → Bit,∑ h,G (Sum.elim a r) h

private theorem sumBits_eq {C D H A B U : Type} [Fintype C] [Fintype D] [Fintype H] [Fintype A] [Fintype B] [Fintype U]
    (e : C × Bool ≃ A) (q : D × Bool ≃ B) (G : (C ⊕ D → Bit) → H → S) (fixed : (C → Bit) → H → S)
    (idle : (A ⊕ B → Bit) → H → U → S) (agree : ∀ a r h,G (Sum.elim a r) h=fixed a h) :
    sumBits G=UnaryCompletion.raw e q fixed idle := by
  classical
  unfold sumBits
  rw [UnaryCompletion.eliminate]
  simp only [agree,sum_const,card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

noncomputable def rowPoly (x : Col s → Bit) (r : Stock f k t) : MvPolynomial M S :=
  PacketTargetConstant.row (localPart φ (value s x) r) (fun z => φ (StockRowKernel.incoming r z))

noncomputable def native (v : M → ℕ) (x : Col s → Bit) (h : rowState) : S :=
  let au := state s x h
  let src := ∏ z : M,if source z=63 then (form (value s x) z)^(v z) else 1
  let packet := Packetwise.value (fun p : realPort => name (rootRow s p))
    (fun p : ChildRowStock.Unary s => name p.val.val) (fun p : realPort => (obs seat w mv au.1 au.2 p).1)
    (fun p => localPart φ (value s x) (rootRow s p))
    (fun p z => φ (StockRowKernel.incoming (rootRow s p) z))
    (fun p : ChildRowStock.Unary s => rowPoly s φ x p.val.val)
    (fun z : M => z.1.val) (AmbientSquarefree.targets v)
  src*(accepted (S:=S) au.2)*packet

/-- Full group-63 child array: every Newton degree and both crossing directions,
    with all physical Eq2 assignments, core row states, and unary outputs. -/
noncomputable def array (v : M → ℕ) : S :=
  sumBits (native s φ v)

variable (o : Fin (b+b) ≃ Fin (K k) × RepairedRank.tiles f k t) (x y : Finset (Fin b))

private theorem native_slice (a : Col s → Bit) (h : rowState) :
    native s φ (AmbientSquarefree.powers o x y) a h =
      let v := (state s a h).1
      ((∏ i ∈ x,SourceNewtonMoment.newton s v (o (Fin.castAdd b i)))*
        ∏ i ∈ y,SourceNewtonMoment.newton s v (o (Fin.natAdd b i)))*
        active seat w fits mv φ v (state s a h).2 := by
  unfold native
  dsimp only
  rw [AmbientSquarefree.product,AmbientSquarefree.no_target,Packetwise.zero]
  have src (z : Fin (K k) × RepairedRank.tiles f k t) :
      form (value (S:=S) s a) (selected z)=SourceNewtonMoment.newton s (state s a h).1 z :=
    InstalledSourceForms.actual s a z
  simp_rw [src]
  simp_rw [InstalledLocalRows.local_read s φ a h,LocalKernelRead.sum_row]
  exact mul_assoc _ _ _

private theorem groupedSum {V Q C' P' : Type} [Fintype V] [DecidableEq V] [Fintype Q] [Fintype C'] [Fintype P']
    {k t : ℕ} (place : Seats (Gadget V) Q k) (win : Q → ℕ)
    (fitRow : ∀ j : Q × Fin (K k),PacketColumns.row win j<256*R k t) (mv₀ : Fin 3 → Equiv.Perm V)
    (pair : C' × Bool ≃ P') (idle : (PhysicalStock.Ends (t:=t) place win ⊕ P' → Bit) → (Gadget V → RowState) → Unit → S)
    (G : (Column V (Background (t:=t) place win) ⊕ C' → Bit) → (Gadget V → RowState) → S)
    (obs₀ : (Noninternal V (Free (t:=t) place win) → Bit) → S)
    (ev : ∀ a r h,G (Sum.elim a r) h =
       let au := mixed V (Free (t:=t) place win) (a,h)
       obs₀ au.1*active place win fitRow mv₀ φ au.1 au.2) :
    sumBits G=moment place win fitRow mv₀ φ pair idle obs₀ := by
  exact sumBits_eq (wiring place win fitRow mv₀) pair G _ idle ev

attribute [local irreducible] sumBits moment native active Fintype.elems Finset.univ instFintypeProd in
theorem slice (idle : GroupedSource.Idle s Unit S) :
    array s φ (AmbientSquarefree.powers o x y)=GroupedSource.entries s φ idle o x y := by
  unfold array GroupedSource.entries
  have bridge := groupedSum (V:=loc f (k+(t+8))) (Q:=CoreStockLabels.Q (f:=f) (k:=k) (t:=t) code)
    (C':=ChildColumnStock.Kept (installation s)) (P':=ChildColumnStock.Rest (installation s))
    (S:=S) (k:=k) (t:=t) φ seat w fits mv (ChildColumnStock.residual (installation s)) idle
    (native s φ (AmbientSquarefree.powers o x y)) (fun v =>
      (∏ i ∈ x,SourceNewtonMoment.newton s v (o (Fin.castAdd b i)))*
      ∏ j ∈ y,SourceNewtonMoment.newton s v (o (Fin.natAdd b j)))
    (fun a r h => native_slice s φ o x y (Sum.elim a r) h)
  convert! bridge using 1
  congr!

end ElevenTwenty.PhysicalChildArray
#print axioms ElevenTwenty.PhysicalChildArray.slice
