import certificates.ChildRowStock
import certificates.RepairedRank

namespace ElevenTwenty.RootSATKinds
open StockInstallation ResidualPairs
open scoped Classical
variable {C : Type} [Fintype C] {a b : ℕ} (p : Placed C a b)
abbrev All (a b : ℕ) := StockInstallation.Stock a b

/-- At the distinguished group, the clause/equality choices may be
    specified separately at every row endpoint. All other rows are unary. -/
noncomputable def rootKind (prescribedAt : All a b → Bool) (s : All a b) :=
  let c := s.1
  rowKind (RootPairing.coded (StockInstallation.restrict p) c)
    (StockInstallation.outside p c) (StockInstallation.occupied p c) (fun _ => false)
    (fun z => prescribedAt ⟨c,(code c).symm (63,z)⟩) (code c s.2)

theorem prescribed (g : All a b → Bool) (s : All a b) (hin : s.2.1 0=63) :
    rootKind p g s=g s := by
  rcases s with ⟨c,port⟩
  let z := code c port
  have hg : z.1=63 := hin
  have pair : (63,z.2)=z := Prod.ext hg.symm rfl
  unfold rootKind
  change rowKind _ _ _ _ _ z=_
  rw [←pair,keeps_kind,pair,Equiv.symm_apply_apply]

theorem opposite (g : All a b → Bool) (c : C ⊕ Added p) :
    rootKind p g (StockInstallation.allPairs p (c,true))= !(rootKind p g (StockInstallation.allPairs p (c,false))) := by
  let base := StockInstallation.restrict p
  let prove (l : Word (a+1)) (j : At p l ⊕ RootPairing.Extra base (StockInstallation.outside p)
      (StockInstallation.occupied p) l) :=
    ResidualPairs.opposite (RootPairing.coded base l) (StockInstallation.outside p l) (StockInstallation.occupied p l)
      (fun _ => false) (fun v => g ⟨l,(code l).symm (63,v)⟩) j
  cases c with
  | inl z =>
    let l := p.key z
    let j : At p l := ⟨z,rfl⟩
    rw [StockInstallation.keeps,StockInstallation.keeps]
    exact prove l (.inl j)
  | inr s =>
    obtain ⟨l,j⟩ := s
    let e := ResidualPairs.allPairs (RootPairing.coded base l) (StockInstallation.outside p l) (StockInstallation.occupied p l)
    change rootKind p g ⟨l,(code l).symm (e (.inr j,true))⟩= !(rootKind p g ⟨l,(code l).symm (e (.inr j,false))⟩)
    simp only [rootKind,Equiv.apply_symm_apply]
    exact prove l (.inr j)

end ElevenTwenty.RootSATKinds
#print axioms ElevenTwenty.RootSATKinds.prescribed
#print axioms ElevenTwenty.RootSATKinds.opposite
