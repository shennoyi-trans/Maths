module
public import ElevenTwenty.PacketBudget

@[expose] public section
namespace ElevenTwenty

/-- Weight (2,1,1,0) in the basis of the two supported nonzero symbols. -/
def starWeight (i : ℕ) : ℕ := if i = 0 then 2 else if i = 3 then 0 else 1

def starDigits (v : ℕ) := [v % 4, (v / 4) % 4, v / 16]

def starGapCount (ss : List ℕ) (a b : ℕ) : ℕ :=
  (ss.count 0).choose a * (ss.length - ss.count 3 - a).choose b

def starCenterValue (v : ℕ) := starGapCount (starDigits v ++ starDigits v) 1 2

def starInputWeight (z : ℕ) := ((starDigits z).map starWeight).prod

def starHamming (v : ℕ) :=
  v%2 + (v/2)%2 + (v/4)%2 + (v/8)%2 + (v/16)%2 + (v/32)%2

/-- Sum of all free-center weights for one Hamming shell of the six-bit walk. -/
def starShell (k : ℕ) : ℕ :=
  (((List.range 64).filter (fun v => starHamming v == k)).map (fun v =>
    ((List.range 64).map (fun z => starInputWeight z * starCenterValue (z ^^^ v))).sum)).sum

/-- One stay of weight ten or a flip in any of the six bit directions. -/
def starWalk : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | t+1, k => 10*starWalk t k + k*starWalk t (k-1) + (6-k)*starWalk t (k+1)

def starNormCoeff (a b : ℕ) := ((List.range 4).map (fun i =>
  ((List.range 4).map (fun j => starGapCount [i,i,i,j,j,j] a b)).sum)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem starCoefficient_data :
    (List.range 7).map starShell = [1920,8256,14016,11712,4800,768,0] ∧
    (List.range 7).map (starWalk 6) = [2046256,942560,385712,134400,37200,7200,720] ∧
    starNormCoeff 3 1 = 72 ∧ starNormCoeff 1 2 = 186 := by decide +kernel

/-- The coefficient test compares the two sides after common scale removal. -/
theorem starCoefficient_sign :
    (27 : ℕ)*90396 < 8*384011 ∧
    (48^6 * (2046256*1920 + 942560*8256 + 385712*14016 + 134400*11712 +
      37200*4800 + 7200*768) : ℕ)*90396 = (8^7 * 72^6 * 186)*384011 := by norm_num

end ElevenTwenty
