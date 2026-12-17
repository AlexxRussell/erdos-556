module

@[expose] public section

/-! Executable checks for `OddMidWitness`. Graph soundness is proved in `OddArcWitness`. -/

namespace OddMidWitness

/-- One cyclic arc along `C_ℓ` from `u` to `v` (in direction `fwd`), followed by either
a direct chord (`via = none`) or a 2-edge jump through exterior vertex `e` (`via = some e`)
to the start `u'` of the next segment. -/
structure ArcSeg where
  u : Nat
  v : Nat
  fwd : Bool
  via : Option Nat
  deriving DecidableEq, Repr

@[inline] def ArcSeg.arcStart (seg : ArcSeg) : Nat :=
  if seg.fwd then seg.u else seg.v

@[inline] def ArcSeg.arcLen (ℓ : Nat) (seg : ArcSeg) : Nat :=
  if seg.fwd then (seg.v + ℓ - seg.u) % ℓ else (seg.u + ℓ - seg.v) % ℓ

@[inline] def ArcSeg.segLen (ℓ : Nat) (seg : ArcSeg) : Nat :=
  seg.arcLen ℓ + match seg.via with | none => 1 | some _ => 2

@[inline] def intervalsDisjoint (ℓ s₁ L₁ s₂ L₂ : Nat) : Bool :=
  decide (L₁ < (s₂ + ℓ - s₁) % ℓ) && decide (L₂ < (s₁ + ℓ - s₂) % ℓ)

def allPairsCheck {α : Type _} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => p x y) && allPairsCheck p xs

def segsBoundsOk (ℓ s : Nat) (segs : List ArcSeg) : Bool :=
  segs.all fun seg =>
    decide (seg.u < ℓ) && decide (seg.v < ℓ) &&
    match seg.via with
    | none => true
    | some e => decide (e < s)

def segsArcsDisjoint (ℓ : Nat) (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b => intervalsDisjoint ℓ a.arcStart (a.arcLen ℓ) b.arcStart (b.arcLen ℓ)) segs

def segsViasNodup (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b =>
    match a.via, b.via with
    | some e₁, some e₂ => decide (e₁ ≠ e₂)
    | _, _ => true) segs

def jumpOk (edgeOk extOk : Nat → Nat → Bool) (seg nextSeg : ArcSeg) : Bool :=
  match seg.via with
  | none => edgeOk seg.v nextSeg.u
  | some e => extOk e seg.v && extOk e nextSeg.u

def allJumpsOkAux (edgeOk extOk : Nat → Nat → Bool) (first : ArcSeg) : List ArcSeg → Bool
  | [] => true
  | [last] => jumpOk edgeOk extOk last first
  | a :: b :: rest => jumpOk edgeOk extOk a b && allJumpsOkAux edgeOk extOk first (b :: rest)

def allJumpsOk (edgeOk extOk : Nat → Nat → Bool) : List ArcSeg → Bool
  | [] => false
  | first :: rest => allJumpsOkAux edgeOk extOk first (first :: rest)

def totalArcLen (ℓ : Nat) (segs : List ArcSeg) : Nat :=
  segs.foldl (fun acc seg => acc + seg.segLen ℓ) 0

/-- Pure-`Bool` kernel verifier for an `ArcSeg` odd-cycle witness. -/
def arcCheckList (ℓ s : Nat) (edgeOk extOk : Nat → Nat → Bool) (lo hi : Nat) (segs : List ArcSeg) : Bool :=
  !segs.isEmpty &&
  segsBoundsOk ℓ s segs &&
  segsArcsDisjoint ℓ segs &&
  segsViasNodup segs &&
  allJumpsOk edgeOk extOk segs &&
  let L := totalArcLen ℓ segs
  decide (lo ≤ L) && decide (L ≤ hi) && decide (L % 2 = 1)

/-- Unpack directly in traversal order. The two and three segment cases
account for most witnesses and need no list reversal or counter recursion. -/
def readArc (w : Nat) : ArcSeg :=
  let via := Nat.land (Nat.shiftRight w 13) 7
  ⟨Nat.land w 63, Nat.land (Nat.shiftRight w 6) 63,
    Nat.beq (Nat.land (Nat.shiftRight w 12) 1) 1,
    if via == 0 then none else some (via - 1)⟩

def readArcsAux : Nat → Nat → List ArcSeg
  | 0, _ => []
  | n+1, w => readArc w :: readArcsAux n (Nat.shiftRight w 16)

def readArcs (w : Nat) : List ArcSeg :=
  let n := Nat.land w 7
  let a := readArc (Nat.shiftRight w 3)
  let b := readArc (Nat.shiftRight w 19)
  if n == 3 then [a, b, readArc (Nat.shiftRight w 35)]
  else if n == 2 then [a, b]
  else readArcsAux n (Nat.shiftRight w 3)

def validSeg (ℓ s : Nat) (a : ArcSeg) : Bool :=
  Nat.blt a.u ℓ && Nat.blt a.v ℓ &&
    match a.via with
    | none => true
    | some e => Nat.blt e s

def disjointSegs (ℓ : Nat) (a b : ArcSeg) : Bool :=
  intervalsDisjoint ℓ a.arcStart (a.arcLen ℓ) b.arcStart (b.arcLen ℓ) &&
    match a.via, b.via with
    | some i, some j => decide (i ≠ j)
    | _, _ => true

def validLength (lo hi n : Nat) : Bool :=
  Nat.ble lo n && Nat.ble n hi && decide (n % 2 = 1)

/-- Fuse bounds, disjointness, jumps and length on short cycles. -/
def arcCheck (ℓ s : Nat) (edgeOk extOk : Nat → Nat → Bool) (lo hi : Nat)
    (segs : List ArcSeg) : Bool :=
  match segs with
  | [a, b] =>
    validSeg ℓ s a && validSeg ℓ s b && disjointSegs ℓ a b &&
    jumpOk edgeOk extOk a b && jumpOk edgeOk extOk b a &&
    validLength lo hi (a.segLen ℓ + b.segLen ℓ)
  | [a, b, c] =>
    validSeg ℓ s a && validSeg ℓ s b && validSeg ℓ s c &&
    disjointSegs ℓ a b && disjointSegs ℓ a c && disjointSegs ℓ b c &&
    jumpOk edgeOk extOk a b && jumpOk edgeOk extOk b c && jumpOk edgeOk extOk c a &&
    validLength lo hi (a.segLen ℓ + b.segLen ℓ + c.segLen ℓ)
  | xs => arcCheckList ℓ s edgeOk extOk lo hi xs

/-! Common operations on vertex masks. The successor equations let
soundness proofs use one bit at a time, even when the evaluator stops early. -/

namespace Mask

def popAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, m, acc =>
    if m == 0 then acc
    else popAux n (Nat.shiftRight m 1) (Nat.add acc (Nat.land m 1))

theorem popAux_succ (n m acc : Nat) :
    popAux (n+1) m acc = popAux n (m >>> 1) (acc + (m &&& 1)) := by
  rw [popAux]
  split
  · rename_i h
    have hm := beq_iff_eq.mp h
    subst m
    cases n <;> simp [popAux]
  · rfl

def revMaskAux (ℓ m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := if !(Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 0) then
      Nat.lor acc (Nat.shiftLeft 1 (Nat.sub (ℓ - 1) i)) else acc
    revMaskAux ℓ m i acc'

theorem revMaskAux_succ (ℓ m i acc : Nat) :
    revMaskAux ℓ m (i+1) acc =
      revMaskAux ℓ m i (if m.testBit i then acc ||| (1 <<< (ℓ - 1 - i)) else acc) := by
  rw [revMaskAux]
  rfl

end Mask

end OddMidWitness
