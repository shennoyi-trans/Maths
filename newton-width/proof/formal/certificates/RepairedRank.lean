import certificates.RepairedMoments
import certificates.NewtonIncidenceRank
import certificates.LayoutFrameTransfer

namespace ElevenTwenty.RepairedRank
open PacketColumns MatchedAssignments LeftPackets CoreStockLabels RepairedRoot
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "geom" => RootDigits.decomp f k (t+8)
local notation "verts" => loc f (k+(t+8))
variable (shuffle : InstalledRoot.Shuffle code f k t)

noncomputable abbrev placed := InstalledRoot.seat (f:=f) (k:=k) (t:=t) code geom shuffle
noncomputable abbrev groups (f k t : ℕ) := LegalSeats.tag (U:=RootPlacement.UpperData f (t+8)) (k:=k)
  (PacketRecords.row code) (PacketRecords.col code)
noncomputable abbrev tiles (f k t : ℕ) := graphPackets (groups f k t)

private theorem roles_ok (p : Gadget verts × Fin 140) :
    groups f k t ((placed shuffle) p).1=(p.1.1,p.2) :=
  installed_roles (InstalledRoot.src (f:=f) (k:=k) (t:=t) code geom) (dest (f:=f) (k:=k) (t:=t) code)
    (InstalledRoot.perm (f:=f) (k:=k) (t:=t) code geom shuffle) (fun z : Key k (t+8) => z.1.1)
    (groups f k t) (fun _ => rfl) (fun _ => rfl) p

theorem all_left : ∀ q ∈ tiles f k t,pure (placed shuffle) q :=
  graph_pure (placed shuffle) (groups f k t) (roles_ok shuffle)
theorem coverage (v : verts) (r : Fin 3) : ((placed shuffle) (leftPort v r)).1 ∈ tiles f k t :=
  graph_covered (placed shuffle) (groups f k t) (roles_ok shuffle) v r

variable {n : ℕ} (order : Fin n ≃ Fin (K k) × tiles f k t)
noncomputable def S := NewtonIncidenceRank.physical (x:=6*(k+(t+8))) (y:=f+13*(k+(t+8)))
  (placed shuffle) (win (f:=f) (k:=k) (t:=t) code) (fit (f:=f) (k:=k) (t:=t) code)
  (tiles f k t) (all_left shuffle) order
noncomputable def H := (BinaryGaussian.gram
  (NewtonWindow.vertexRows (placed shuffle) (win code) (fit code) (move f (k+(t+8))) (tiles f k t)
    (all_left shuffle)))⁻¹

theorem rank : (S shuffle order).rank+1=Fintype.card (Gadget verts) :=
  NewtonIncidenceRank.rank (x:=6*(k+(t+8))) (y:=f+13*(k+(t+8))) (placed shuffle)
    (win code) (fit code) (tiles f k t) (all_left shuffle)
    (coverage shuffle) order

def CutBound {v n l r : ℕ} (A : Matrix (Fin v) (Fin n) SignWick.Bit)
    (B : Matrix (Fin v) (Fin v) SignWick.Bit) (left : Fin l → Fin n) (right : Fin r → Fin n) : Prop :=
    (A.submatrix id left).rank+(A.submatrix id right).rank-A.rank ≤
      ((A.transpose*B*A).submatrix left right).rank+1

private theorem named_cut {x y : ℕ} {Q : Type} {k t n l r : ℕ}
    (place : Seats (Gadget (TorusAdjacency.Location x y)) Q k) (w : Q → ℕ)
    (fits : ∀ s : Q × Fin (K k),row w s<256*R k t)
    (T : Finset Q) (full : ∀ q∈T,pure place q) (cover : ∀ v r,(place (leftPort v r)).1∈T)
    (indices : Fin n ≃ Fin (K k) × T) (left : Fin l → Fin n) (right : Fin r → Fin n) :
    CutBound (NewtonIncidenceRank.physical place w fits T full indices)
      (BinaryGaussian.gram (NewtonWindow.vertexRows place w fits (TorusWindow.matching (TorusWindow.shifts x y)) T full))⁻¹
      left right := NewtonIncidenceRank.effective place w fits T full cover indices left right

theorem cut {l r : ℕ} (left : Fin l → Fin n) (right : Fin r → Fin n) :
    CutBound (S shuffle order) (H shuffle) left right :=
  named_cut (x:=6*(k+(t+8))) (y:=f+13*(k+(t+8))) (k:=k) (t:=t)
    (placed shuffle) (win code) (fit code) (tiles f k t) (all_left shuffle) (coverage shuffle) order left right

def PrefixBound {v b : ℕ} (A : Matrix (Fin v) (Fin (b+b)) SignWick.Bit)
    (B : Matrix (Fin v) (Fin v) SignWick.Bit) : Prop :=
    let l := fun i : Fin b => Fin.castAdd b i
    let r := fun i : Fin b => Fin.natAdd b i
    2*b < 2^43*((A.submatrix id l).rank+(A.submatrix id r).rank-A.rank) →
      2*b ≤ 2^44*((A.transpose*B*A).submatrix l r).rank

private theorem from_cut {v b : ℕ} (A : Matrix (Fin v) (Fin (b+b)) SignWick.Bit)
    (B : Matrix (Fin v) (Fin v) SignWick.Bit) (large : 2^44≤2*b)
    (cross : CutBound A B (fun i : Fin b => Fin.castAdd b i) (fun i : Fin b => Fin.natAdd b i)) :
    PrefixBound A B := by
  unfold CutBound at cross
  dsimp [PrefixBound]
  intro high
  omega

/-- Turn a connectivity witness at the ordered balanced prefix into the
    required physical Gaussian crossing witness, with the explicit loss. -/
theorem balanced_prefix {b : ℕ} (large : 2^44 ≤ 2*b)
    (modes : Fin (b+b) ≃ Fin (K k) × tiles f k t) :
    PrefixBound (S shuffle modes) (H shuffle) :=
  from_cut _ _ large (cut shuffle modes _ _)

end ElevenTwenty.RepairedRank
#print axioms ElevenTwenty.RepairedRank.coverage
#print axioms ElevenTwenty.RepairedRank.rank
#print axioms ElevenTwenty.RepairedRank.cut
#print axioms ElevenTwenty.RepairedRank.balanced_prefix
