import certificates.PacketRecords
import certificates.StockInstallation

namespace ElevenTwenty.StockAddress
open RootDigits PacketRecords
open LegalSeats (Tag)
open scoped Classical

def split (k h : ℕ) (X : Type) : (Fin (k+h) → X) ≃ (Fin k → X) × (Fin h → X) :=
  (finSumFinEquiv.arrowCongr (Equiv.refl X)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)

def tagParts : Tag ≃ Fin 70 × Bool × Bool :=
  ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans (finProdFinEquiv (m:=2) (n:=140))).trans
    ((finProdFinEquiv (m:=70) (n:=4)).symm.trans (Equiv.prodCongr (Equiv.refl _)
      ((finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv))))

noncomputable def base (f k h : ℕ) :
    (Fin 70 × Word h × Fin (2^f) × (Fin (k+h) → Label)) ≃ Fin (RootPairing.laneSize f k h) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (SlotExchange.word h).symm
    ((Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans (finProdFinEquiv.trans (finCongr (by simp [RootPairing.laneSize,Nat.mul_assoc])))

variable {f k h : ℕ}
abbrev Body (f k h : ℕ) := Tag × Fin (2^f) × Word h × (Fin (k+h) → Out)
def joinRec : Record f k h ≃ Body f k h :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (split k h Out).symm))

abbrev State (f k h : ℕ) := StockInstallation.Stock (k+h+1) (RootPairing.laneSize f k h)
abbrev Normal (a b : ℕ) := ResidualPairs.Word (a+1) × ResidualPairs.Word (a+1) ×
  (Fin 32 × Fin b) × ResidualPairs.Bits (a+1)

def normal (a b : ℕ) : StockInstallation.Stock a b ≃ Normal a b :=
  (Equiv.sigmaEquivProdOfEquiv (fun c =>
    (Equiv.sigmaEquivProdOfEquiv (fun r => OrderedStock.uniform r c (32*b))).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))))

/-- The original even column endpoint has first row digit zero. Its
    second row digit is the low bit of the source address. -/
noncomputable def pack (p : Fin 32 × Bool × Body f k h) : Normal (k+h+1) (RootPairing.laneSize f k h) :=
  let z := p.2.2
  let t := tagParts z.1
  let ds := z.2.2.2
  (Fin.cons 63 (Fin.cons (if p.2.1 then 0 else 1) (fun i => (ds i).1.2)),
   Fin.cons 0 (Fin.cons (if p.2.1 then 1 else 0) (fun i => (ds i).1.1)),
   (p.1,base f k h (t.1,z.2.2.1,z.2.1,fun i => (ds i).2.1)),
   Fin.cons t.2.1 (Fin.cons t.2.2 (fun i => (ds i).2.2)))

noncomputable def unpack (s : Normal (k+h+1) (RootPairing.laneSize f k h)) :
    Fin 32 × Bool × Body f k h :=
  let r := s.2.1
  let t := s.2.2.2
  let v := (base f k h).symm s.2.2.1.2
  (s.2.2.1.1, decide (r (Fin.succ 0)=1),
   tagParts.symm (v.1,t 0,t (Fin.succ 0)),v.2.2.1,v.2.1,
   fun i => ((r i.succ.succ,s.1 i.succ.succ),v.2.2.2 i,t i.succ.succ))

theorem unpack_pack (p : Fin 32 × Bool × Body f k h) : unpack (pack p)=p := by
  rcases p with ⟨lane,b,tag,rep,w,ds⟩
  cases b <;> simp [pack,unpack,Fin.cons_succ]

noncomputable def place : (Fin 32 × Bool × Record f k h) ↪ State f k h :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) joinRec)).toEmbedding.trans
    ⟨pack,Function.LeftInverse.injective unpack_pack⟩).trans (normal _ _).symm.toEmbedding

theorem lane (p : Fin 32 × Bool × Record f k h) :
    (ResidualPairs.code (place p).1 (place p).2).2.1=p.1 := by
  exact congrArg (fun s : Normal (k+h+1) (RootPairing.laneSize f k h) => s.2.2.1.1)
    ((normal _ _).apply_symm_apply (pack (p.1,p.2.1,joinRec p.2.2)))

theorem row_group (p : Fin 32 × Bool × Record f k h) : (place p).2.1 0=0 := rfl

end ElevenTwenty.StockAddress
#print axioms ElevenTwenty.StockAddress.unpack_pack
#print axioms ElevenTwenty.StockAddress.place
#print axioms ElevenTwenty.StockAddress.lane
#print axioms ElevenTwenty.StockAddress.row_group
