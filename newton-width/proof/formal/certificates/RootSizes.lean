import certificates.RootBudget
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ElevenTwenty.RootSizes

def fits (a u k : ℕ) : Prop := (1024*2^k)^2*u ≤ (2^a)^2
instance (a u k : ℕ) : Decidable (fits a u k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

def exponent (a u : ℕ) := Nat.findGreatest (fits a u) a

private theorem zero_fits {a u : ℕ} (large : 20≤a) (hu : u≤a) : fits a u 0 := by
  have big : 1024^2≤2^a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr large
  have au : a≤2^a := Nat.le_of_lt (Nat.lt_two_pow_self)
  simpa [fits,pow_two] using Nat.mul_le_mul big (hu.trans au)

theorem chosen {a u : ℕ} (large : 20≤a) (uPos : 0<u) (hu : u≤a) :
    fits a u (exponent a u) ∧ ¬fits a u (exponent a u+1) := by
  let k := exponent a u
  have lower : fits a u k := by
    by_cases eq : k=0
    · simpa [eq] using zero_fits large hu
    · exact Nat.findGreatest_of_ne_zero (P:=fits a u) (n:=a) rfl eq
  have bound : k≤a := Nat.findGreatest_le _
  have strict : k<a := by
    by_contra! h
    have eq : k=a := by omega
    rw [eq] at lower
    unfold fits at lower
    have pos := Nat.two_pow_pos a
    have base := Nat.le_mul_of_pos_right ((1024*2^a)^2) uPos
    nlinarith
  exact ⟨lower,Nat.findGreatest_is_greatest (k:=k+1) (by omega : k<k+1) (by omega)⟩

def modes (a f : ℕ) := 3*2^(6*(a-2))*2^(f+13*(a-2))
def mass (a f k : ℕ) := 35*2^(f+20*a-8-k)
def ratio : ℕ := 35*2^30

def repeatExponent (a k : ℕ) := 65516*a+4098+k
def logBudget (a : ℕ) := 65536*a+4096

theorem schedule_band (a k : ℕ) :
    2^(logBudget a-1)<mass a (repeatExponent a k) k ∧
    mass a (repeatExponent a k) k≤2^(logBudget a) := by
  have e : repeatExponent a k+20*a-8-k=65536*a+4090 := by unfold repeatExponent; omega
  have lower : logBudget a-1=(65536*a+4090)+5 := by unfold logBudget; omega
  have upper : logBudget a=(65536*a+4090)+6 := by unfold logBudget; omega
  let z := 2^(65536*a+4090)
  have hm : mass a (repeatExponent a k) k=z*35 := by rw [mass,e,Nat.mul_comm]
  have hl : 2^(logBudget a-1)=z*32 := by
    simp only [lower,pow_add (2:ℕ) (65536*a+4090) 5,show (2:ℕ)^5=32 by decide,z]
  have hh : 2^(logBudget a)=z*64 := by
    simp only [upper,pow_add (2:ℕ) (65536*a+4090) 6,show (2:ℕ)^6=64 by decide,z]
  rw [hm,hl,hh]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _),
    Nat.mul_le_mul_left _ (by decide)⟩

theorem recovered_parameter (u : ℕ) : logBudget (2*u)/131072=u := by
  unfold logBudget
  omega

theorem window_length {a u : ℕ} (large : 20≤a) (uPos : 0<u) (hu : u≤a) :
    let k := exponent a u
    k+10≤a ∧ 256*2^(k+1+(a-k-10))=2^(a-1) := by
  intro k
  have bound := (chosen large uPos hu).1
  change (1024*2^k)^2*u ≤ (2^a)^2 at bound
  have power : 2^(k+10)≤2^a := by
    rw [pow_add]
    rw [show (2:ℕ)^10=1024 by decide]
    have sq := (Nat.le_mul_of_pos_right ((1024*2^k)^2) uPos).trans bound
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    simpa only [Nat.mul_comm 1024] using sq
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp power
  refine ⟨hk,?_⟩
  change 2^8*2^(k+1+(a-k-10))=_
  rw [← pow_add,show 8+(k+1+(a-k-10))=a-1 by omega]

theorem exact_density {a f k : ℕ} (large : 2≤a) (hk : k≤a) :
    modes a f * 2^a * ratio = 3*mass a f k*2^k := by
  have he : 6*(a-2)+(f+13*(a-2))+a+30=f+20*a-8-k+k := by omega
  unfold modes mass ratio
  calc
    _ = 3*35*(2^(6*(a-2))*2^(f+13*(a-2))*2^a*2^30) := by ring
    _ = 3*35*(2^(f+20*a-8-k)*2^k) := by simp only [← pow_add,he]
    _ = _ := by ring

private theorem ratio_le (x y : ℕ) (h : x*ratio=3*y) : x≤y := by
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0<3)
  exact (Nat.mul_le_mul_left x (by decide : 3≤ratio)).trans (h.trans (Nat.mul_comm 3 y)).le

theorem strict_schedule {a u f p Z : ℕ} (large : 20≤a) (uPos : 0<u) (hu : u≤a)
    (normal : Z≤mass a f (exponent a u)) :
    let k := exponent a u
    Z+modes a f*(a+1+4*2^k) < RootBudget.precision p (mass a f k) u (2^a) a := by
  intro k
  have hk : k≤a := Nat.findGreatest_le _
  have eq := exact_density (f:=f) (by omega : 2≤a) hk
  have dense : modes a f*2^a≤mass a f k*2^k := by
    rw [Nat.mul_assoc 3] at eq
    exact ratio_le _ _ eq
  have bound := (chosen large uPos hu).1
  change (1024*2^k)^2*u≤(2^a)^2 at bound
  apply RootBudget.strict uPos (Nat.two_pow_pos _) (by unfold mass; positivity) normal
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr hk) dense
  calc
    2^k*2^k*u ≤ (1024*2^k)^2*u := Nat.mul_le_mul_right u (by nlinarith)
    _ ≤ 2^a*2^a := by simpa only [pow_two] using bound

end ElevenTwenty.RootSizes
#print axioms ElevenTwenty.RootSizes.chosen
#print axioms ElevenTwenty.RootSizes.exact_density
#print axioms ElevenTwenty.RootSizes.strict_schedule
#print axioms ElevenTwenty.RootSizes.schedule_band
#print axioms ElevenTwenty.RootSizes.recovered_parameter
#print axioms ElevenTwenty.RootSizes.window_length
