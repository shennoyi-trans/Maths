import certificates.RepairedRank

namespace ElevenTwenty.RolePackets
open PacketColumns MatchedAssignments LeftPackets
open scoped Classical

variable {V Q : Type} {k : ℕ} (seat : Seats (Gadget V) Q k) (tag : Q → Bool × Fin 140)
  (typed : ∀ p : Gadget V × Fin 140, tag (seat p).1=(p.1.1,p.2))

abbrev Packets (r : Fin 3) := {q : Q // tag q=(false,roles (.inr (some r)))}

def blocks (r : Fin 3) : V ≃ Packets tag r × Fin (K k) where
  toFun v := (⟨(seat (leftPort v r)).1,typed _⟩,(seat (leftPort v r)).2)
  invFun q := (seat.symm (q.1.val,q.2)).1.2
  left_inv v := by change (seat.symm (seat (leftPort v r))).1.2=v; simp [leftPort]
  right_inv q := by
    let p := seat.symm (q.1.val,q.2)
    have hp : seat p=(q.1.val,q.2) := seat.apply_symm_apply _
    have labels := (typed p).symm.trans ((congrArg (fun a : Q × Fin (K k) => tag a.1) hp).trans q.1.property)
    have identity : leftPort p.1.2 r=p := Prod.ext (Prod.ext (congrArg Prod.fst labels).symm rfl)
      (congrArg Prod.snd labels).symm
    have he := (congrArg seat identity).trans hp
    exact Prod.ext (Subtype.ext (congrArg (fun a : Q × Fin (K k) => a.1) he))
      (congrArg (fun a : Q × Fin (K k) => a.2) he)

include seat typed in
theorem packet_mass [Fintype V] [Fintype Q] (r : Fin 3) :
    Fintype.card (Packets tag r)*K k=Fintype.card V := by
  simpa [Fintype.card_prod] using (Fintype.card_congr (blocks seat tag typed r)).symm

open CoreStockLabels RepairedRoot in
noncomputable def repaired {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t) (r : Fin 3) :
    loc f (k+(t+8)) ≃ Packets (RepairedRank.groups f k t) r × Fin (K k) :=
  blocks (RepairedRank.placed s) (RepairedRank.groups f k t)
    (installed_roles (InstalledRoot.src (f:=f) (k:=k) (t:=t) RepairedForms.codec (RootDigits.decomp f k (t+8)))
      (dest (f:=f) (k:=k) (t:=t) RepairedForms.codec)
      (InstalledRoot.perm RepairedForms.codec (RootDigits.decomp f k (t+8)) s)
      (fun z : Key k (t+8) => z.1.1) (RepairedRank.groups f k t) (fun _ => rfl) (fun _ => rfl)) r

end ElevenTwenty.RolePackets
#print axioms ElevenTwenty.RolePackets.blocks
#print axioms ElevenTwenty.RolePackets.packet_mass
#print axioms ElevenTwenty.RolePackets.repaired
