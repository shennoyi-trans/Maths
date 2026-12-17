import certificates.AllOrderSAT
import certificates.CountingSATWidth
import Lean

namespace ElevenTwenty.SquareRoot
open RootSizes

noncomputable def scale (u : ℝ) := Real.sqrt u / 3

/-- Keep the factor three in the exact density identity and the original square root. -/
theorem rank_bound (a u f r : ℕ) (large : 20≤a) (positive : 0<u) (taper : u≤a)
    (rank : modes a f≤2^44*r) :
    (mass a f (exponent a u) : ℝ)/((2^44*2048*(ratio : ℝ))*scale (u:ℝ))≤(r:ℝ) := by
  let k := exponent a u
  have density := exact_density (f:=f) (by omega : 2≤a) (Nat.findGreatest_le _ : k≤a)
  have outside := (chosen large positive taper).2
  change ¬(1024*2^(k+1))^2*u≤(2^a)^2 at outside
  rw [pow_succ 2 k,show 1024*(2^k*2)=2048*2^k by ring] at outside
  have square : ((2:ℝ)^a)^2 < (2048*(2:ℝ)^k)^2*(u:ℝ) := by exact_mod_cast lt_of_not_ge outside
  have dyadic : (2:ℝ)^a < (2048*(2:ℝ)^k)*Real.sqrt u := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  have balance : (modes a f:ℝ)*(2:ℝ)^a*(ratio:ℝ)=3*(mass a f k:ℝ)*(2:ℝ)^k := by
    exact_mod_cast density
  have rank' : (modes a f:ℝ)≤(2:ℝ)^44*(r:ℝ) := by exact_mod_cast rank
  have raw : 3*(mass a f k:ℝ)*(2:ℝ)^k ≤
      ((2:ℝ)^44*r)*((2048*(2:ℝ)^k)*Real.sqrt u)*(ratio:ℝ) := by
    rw [←balance]
    gcongr
  have pos : 0 < Real.sqrt (u:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast positive)
  unfold scale
  have rat : 0<(ratio:ℝ) := by norm_num [ratio]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^k*3))
  convert raw using 1 <;> ring

end ElevenTwenty.SquareRoot

/- The downstream argument uses the crossing exponent only as a lower bound.
   Reuse its checked proof terms with the strengthened scalar bound. Every new
   declaration has a new name, type and independently kernel-checked body. -/
namespace ElevenTwenty.SquareRoot.Transport
open Lean Elab Command

private def sourceNames : Array Name := #[
  `ElevenTwenty.ScheduledCrossing.installed, `ElevenTwenty.ScheduledGaussian.installed,
  `ElevenTwenty.SquarefreeWidth.threshold, `ElevenTwenty.SquarefreeWidth.installed,
  `ElevenTwenty.SourceRingSlice.Family, `ElevenTwenty.SourceRingSlice.family,
  `ElevenTwenty.SourceRingSlice.installed, `ElevenTwenty.PhysicalArrayWidth.installed,
  `ElevenTwenty.LegalFamily.Claim, `ElevenTwenty.LegalFamily.installed,
  `ElevenTwenty.OriginalChildStatement.Statement, `ElevenTwenty.AllOrderSAT.lower_bound,
  `ElevenTwenty.CountingRoot.installed, `ElevenTwenty.CountingSATWidth.installed]

private def newName (n : Name) := n.replacePrefix `ElevenTwenty `ElevenTwenty.SquareRoot

private def realNumeral (e : Expr) (n : Nat) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == mkConst ``Real &&
    (e.getArg! 1).rawNatLit? == some n

private def isOldScale (t : Expr) : Bool := Id.run do
  unless t.isAppOfArity ``HPow.hPow 6 do return false
  let p := t.appArg!
  return p.isAppOfArity ``HDiv.hDiv 6 && realNumeral (p.getArg! 4) 11 && realNumeral (p.getArg! 5) 20

private def rewriteBound (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    if let .const n us := t then
      if n == `ElevenTwenty.RootExponent.exponent_bound then
        return some (.const `ElevenTwenty.SquareRoot.rank_bound us)
      if sourceNames.contains n then return some (.const (newName n) us)
    if isOldScale t then
      return some (mkApp (mkConst ``ElevenTwenty.SquareRoot.scale) t.appFn!.appArg!)
    return none

elab "#transportSqrtWidth" : command => do
  let edit := rewriteBound
  for n in sourceNames do
    let some ci := (← getEnv).setExporting false |>.checked.get.find? n
      | throwError "Missing source declaration {n}"
    let next := newName n
    match ci with
    | .thmInfo d =>
      liftCoreM <| addDecl (.thmDecl {d with name := next, type := edit d.type, value := edit d.value, all := [next]})
    | .defnInfo d =>
      liftCoreM <| addDecl (.defnDecl {d with name := next, type := edit d.type, value := edit d.value, all := [next]})
    | _ => throwError "Unexpected declaration kind for {n}"

#transportSqrtWidth
end ElevenTwenty.SquareRoot.Transport

namespace ElevenTwenty.SquareRoot
open RootSizes RootBudget SourceCoefficientRing CompleteNewtonModes
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] exponent repeatExponent mass precision ZMod Nat.pow

/-- A single completely stocked physical layout at the counting precision,
    quantified independently of the code that transports proof terms. -/
theorem counting {u : ℕ} (hu : 2^72≤u) :
    let a := 2*u
    let k := exponent a u
    let t := a-k-10
    let f := repeatExponent a k
    let M := mass a f k
    RootCallRegime.Bounds u a (logBudget a) M ∧
    ∃ g : Polynomial ℤ,g.Monic ∧ g.natDegree=4*logBudget a ∧ (∀ i,g.coeff i=0 ∨ g.coeff i=1) ∧
    Irreducible (binary g) ∧ ∃ s : InstalledRoot.Shuffle RepairedForms.codec f k t,
      ElevenTwenty.LegalFamily.Inventory s M ∧
      (Fintype.card (CNFSize.Declared s)+Fintype.card (RootCNF.Clause s)=M) ∧
      ElevenTwenty.CountingSATWidth.Packed (a:=k+(t+8)+1) (b:=RootPairing.laneSize f k (t+8)) M ∧
      ∀ {n : ℕ} (o : Fin n ≃ Mode f k t),
      (2:ℝ)^(3*(M:ℝ)/(35*2^85*Real.sqrt (u:ℝ)))≤
        (ElevenTwenty.CountingSATWidth.minimum s (AdjoinRoot.of (integral g)) a 1
          (precision (Fintype.card (CNFSize.Declared s)+1) M u (2^a) a) o : ℝ) := by
  intro a k t f M
  obtain ⟨bounds,g,mon,deg,c,irr,s,stock,num,packed,all⟩ := ElevenTwenty.SquareRoot.CountingSATWidth.installed hu
  refine ⟨bounds,g,mon,deg,c,irr,s,stock,num,packed,?_⟩
  intro n o
  have h := all o
  change (2:ℝ)^((M:ℝ)/(35*2^85*scale u))≤_ at h
  convert h using 2
  unfold scale
  ring

#print axioms counting
#print axioms ElevenTwenty.SquareRoot.AllOrderSAT.lower_bound
end ElevenTwenty.SquareRoot
