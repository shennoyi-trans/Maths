import certificates.RepairedRank

namespace ElevenTwenty.OrderedPhysicalMoment
open PacketColumns MatchedAssignments LeftPackets CoreStockLabels RepairedRoot
open SignWick PhysicalMoment MarkedNormalization NewtonWindow
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] ZMod Nat.pow

private theorem restrict {v n b d : ℕ} (B : Fin v → Row d) (A : Fin n → Row d)
    (H : Matrix (Fin v) (Fin v) Bit) (idx : Fin b → Fin n) :
    let C := crossing B A
    let D := crossing B (A ∘ idx)
    D.transpose*H*D=(C.transpose*H*C).submatrix idx idx := by
  intro C D
  ext i j
  simp only [C,D,crossing,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.of_apply,Function.comp_apply]

noncomputable def count {V Q : Type} [Fintype V] [Fintype Q] {k t : ℕ}
    (place : Seats (Gadget V) Q k) (w : Q → ℕ) (extra : ℕ)
    (D : Finset (ColumnMarginal.Exterior V (Free (t:=t) place w))) : ℕ :=
  extra+(Dᶜ.card+privateBits*Fintype.card (Gadget V)+D.card)

variable {f k t n : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "V" => loc f (k+(t+8))
local notation "seat" => RepairedRank.placed s
local notation "window" => win (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "fits" => fit (f:=f) (k:=k) (t:=t) RepairedForms.codec
local notation "graph" => move f (k+(t+8))
local notation "tiles" => RepairedRank.tiles f k t
local notation "pureRows" => RepairedRank.all_left s
variable {R F U : Type} [CommRing R] [Field F] [Fintype U]
variable (φ : StrongRows.localRat →+* R)
abbrev IdleTerm (s₀ : InstalledRoot.Shuffle RepairedForms.codec f k t) (U R : Type) :=
  (PhysicalStock.Ends (t:=t) (RepairedRank.placed s₀) (win (f:=f) (k:=k) (t:=t) RepairedForms.codec)
    ⊕ StockInstallation.Remaining (installation s₀) → Bit) →
    (Gadget (loc f (k+(t+8))) → CompletedWindow.RowState) → U → R

variable (idle : IdleTerm s U R) (o : Fin n ≃ Fin (K k) × RepairedRank.tiles f k t)
noncomputable def normalization :=
  count seat window (Fintype.card (StockInstallation.Added (installation s)))
    (retain seat window fits graph tiles pureRows)

noncomputable def raw {b : ℕ} (idx : Fin b → Fin n) :=
  CompletedWindow.moment seat window fits graph φ (StockInstallation.residual (installation s)) idle
    (fun x => ∏ h, physicalMode seat window fits graph tiles pureRows x (o (idx h)).2 (o (idx h)).1)

/-- The list may meet any number of packets. Its normalized residue is
    the original principal minor of this same ordered effective matrix. -/
theorem residue (res : R →+* F) (embed : Bit →+* F) (reg : Function.Injective (fun z : R => 16*z))
    {b : ℕ} (idx : Fin b → Fin n) :
    let S := RepairedRank.S s o
    ∃ z : R,raw s φ idle o idx=(2:R)^(normalization s)*z ∧
      res z=embed (((S.transpose*RepairedRank.H s*S).submatrix idx idx).det) := by
  intro S
  obtain ⟨full,all⟩ := (RepairedMoments.delivered s φ res embed reg).2.2.2.2
  obtain ⟨z,e,d⟩ := all idle b (fun j => (o (idx j)).2) (fun j => (o (idx j)).1)
  refine ⟨z,e,d.trans (congrArg embed (congrArg Matrix.det ?_))⟩
  exact restrict (vertexRows seat window fits graph tiles pureRows)
    (modeRows seat window fits graph tiles pureRows (fun j => (o j).2) (fun j => (o j).1))
    (RepairedRank.H s) idx

end ElevenTwenty.OrderedPhysicalMoment
#print axioms ElevenTwenty.OrderedPhysicalMoment.residue
