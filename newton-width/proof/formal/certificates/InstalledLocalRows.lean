import certificates.StockRowKernel

namespace ElevenTwenty.InstalledLocalRows
open CompleteNewtonModes GroupedCoefficient InstalledSourceForms StockRowKernel
open PacketColumns MatchedAssignments RepairedRoot CoreStockLabels CompletedWindow SignWick
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ZMod Nat.pow
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "code" => RepairedForms.codec
local notation "seat" => RepairedRank.placed s
local notation "w" => win (f:=f) (k:=k) (t:=t) code
local notation "fits" => fit (f:=f) (k:=k) (t:=t) code
local notation "mv" => move f (k+(t+8))
local notation "wire" => wiring seat w fits mv
abbrev Urows := Rows (f:=f) (k:=k) (t:=t)
abbrev Core := Ports (f:=f) (k:=k) (t:=t)

noncomputable def rootRow (p : Core (f:=f) (k:=k) (t:=t)) :=
  GuardedPorts.rowPort code (RootDigits.decomp f k (t+8)) s p

noncomputable def state (x : Col s → Bit) (h : Urows (f:=f) (k:=k) (t:=t)) :=
  mixed (loc f (k+(t+8))) (Free (t:=t) seat w) (fun c => x (.inl c),h)

noncomputable def value {S : Type} [CommRing S] (x : Col s → Bit) (j : Stock f k t) : S :=
  if bit s x j=1 then 1 else 0

variable {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S)

theorem tileBit (x : Col s → Bit) (h : Urows (f:=f) (k:=k) (t:=t))
    (j : Address (Q (f:=f) code) k t) :
    value (S:=S) s x (OccupiedPorts.tile code (0,j))=
      CoreColumnRead.valAt seat w fits mv (state s x h).1 (state s x h).2 j := by
  let endAt := (wire).symm (.inl j)
  have eq := read_old s x endAt.1 endAt.2
  have port : wire (endAt.1,endAt.2)=.inl j := (wire).apply_symm_apply _
  rw [port] at eq
  unfold value
  rw [show bit s x (OccupiedPorts.tile code (0,j))=x (.inl endAt.1) from eq]
  change _=PhysicalAssembly.value _ _ _ endAt.1
  cases hc : endAt.1 with
  | inl c => simp [PhysicalAssembly.value,state,mixed,SATNetwork.indicator]
  | inr c => by_cases one : x (.inl (.inr c))=1 <;> simp [PhysicalAssembly.value,state,mixed,SATNetwork.indicator,one]

theorem local_read (x : Col s → Bit) (h : Urows (f:=f) (k:=k) (t:=t)) (p : Core (f:=f) (k:=k) (t:=t)) :
    localPart φ (value s x) (rootRow s p)=
      ∑ j,LocalKernelRead.physical seat w fits mv φ (state s x h).1 (state s x h).2 p j := by
  let j := (inventory seat w fits (.inl p)).2
  let q := (seat p).1
  have addr : j.val=PacketColumns.row w (seat p) := core_address seat w fits p
  have odd : j.val%2=1 := by rw [addr]; simp [PacketColumns.row]
  obtain ⟨sum,n⟩ := StockRowKernel.core φ (value s x) 0 q j odd
  change localPart φ (value s x) (rootRow s p)=_ at sum
  rw [sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tileBit s x h (q,i)]
  unfold LocalKernelRead.physical
  congr 2
  apply Subtype.ext
  rw [LocalKernelRead.rational,Equiv.apply_symm_apply]
  apply FullRootKernel.active
  · unfold PacketColumns.row; omega
  · rw [←addr]; exact n
  · simp [idx]

end ElevenTwenty.InstalledLocalRows
#print axioms ElevenTwenty.InstalledLocalRows.local_read
