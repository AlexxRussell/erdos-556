module

public import Erdos556Lib.OddMidChordFastCore

@[expose] public section

/-! Executable checks for `OddMidCond7`. Graph soundness is proved in `OddCond7Cert`. -/

open OddMidWitness OddMidWitness.Mask OddMidChord OddMidChordFast

namespace OddMidCond7

/-! ## 1. Bitmask, Popcount & Dihedral Canonicalization Helpers -/

def popCount (ℓ m : Nat) : Nat := popAux ℓ m 0

@[inline] def bitDiff (a c : Nat) : Nat := a - (a &&& c)

@[inline] def rotLeft1 (ℓ m : Nat) : Nat :=
  ((m <<< 1) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - 1))

def rotLeft (ℓ m : Nat) : Nat → Nat
  | 0 => m
  | t + 1 => rotLeft ℓ (rotLeft1 ℓ m) t

@[inline] def rotLeftFast (ℓ m t : Nat) : Nat :=
  if t == 0 then m else ((m <<< t) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - t))

def revMask (ℓ m : Nat) : Nat := revMaskAux ℓ m ℓ 0

def checkRotGe (ℓ m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, cur => decide (m ≤ cur) && checkRotGe ℓ m n (rotLeft1 ℓ cur)

def isCanonMask (ℓ m : Nat) : Bool :=
  checkRotGe ℓ m ℓ m && checkRotGe ℓ m ℓ (revMask ℓ m)

/-! ## 2. Shift-Invariant Cache Checkers (`S_ext`, `F_pure`, `F_ext`) -/

@[inline] def ext2 (a b : Nat) (_ : Nat) (v : Nat) : Bool := (v == a) || (v == b)

/-- Verify a packed `ArcSeg` odd-cycle witness using chords `active` + 1 exterior vertex at `{0, d}`. -/
def checkExtChordWit (k ℓ d : Nat) (active : List Nat) (w : Nat) : Bool :=
  arcCheck ℓ 1 (chordEdgeOk ℓ active) (ext2 0 d) (2 * k + 1) (2 * k + 1) (unpackArcs w)

def checkSExtOne (k ℓ d : Nat) (wits : List (Nat × Nat)) : Bool :=
  wits.all fun p => checkExtChordWit k ℓ d [p.1] p.2

def checkFPureOne (k ℓ t : Nat) (wits : List (Nat × Nat)) : Bool :=
  wits.all fun p => checkChordWit k ℓ [chordId ℓ t 0, p.1] p.2

def checkFExtOne (k ℓ d : Nat) (entries : List (Nat × List (Nat × Nat))) : Bool :=
  entries.all fun e =>
    decide (e.1 < 512) &&
    e.2.all fun p => checkExtChordWit k ℓ d [e.1, p.1] p.2

/-! ## 3. Per-Mask Pure-Bitmask Clique-Cover & `CondEnum` Tree Verifier -/

inductive CondPairProof where
  | pure
  | ext (a d : Nat)

inductive CondGroup where
  | singleExt (a d : Nat) (cs : List Nat)
  | general (entries : List (Nat × List CondPairProof))

/-- Pair evidence is a sequence of ten-bit fields. Zero denotes a pure
chord pair. Other fields give a five-bit start and five-bit distance. -/
def pairFields : Nat → Nat → List CondPairProof
  | 0, _ => []
  | n+1, w =>
    let p := if Nat.beq (Nat.land w 1023) 0 then CondPairProof.pure
      else .ext (Nat.land w 31) (Nat.land (Nat.shiftRight w 5) 31)
    p :: pairFields n (Nat.shiftRight w 10)

def groupFields : Nat → Nat → Nat → List (Nat × List CondPairProof)
  | 0, _, _ => []
  | n+1, j, w =>
    (Nat.land w 511, pairFields j (Nat.shiftRight w 9)) ::
      groupFields n (j+1) (Nat.shiftRight w (9+10*j))

/-- The first five bits count entries. Entry j contains a nine-bit chord
identifier and j proofs against the preceding members, in order. -/
def unpackGroup (w : Nat) : CondGroup :=
  .general (groupFields (Nat.land w 31) 0 (Nat.shiftRight w 5))

def condGroupMembers : CondGroup → List Nat
  | .singleExt _ _ cs => cs
  | .general entries => entries.map Prod.fst

def condGroupsMask : List CondGroup → Nat
  | [] => 0
  | g :: gs => bitMask (condGroupMembers g) ||| condGroupsMask gs

def checkSingleExtAux (ℓ : Nat) (tr : CTrie) (a : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | prevSh, c :: rest =>
    let sc := shiftCid ℓ c a
    prevSh.all (fun sp => (ctrieGet tr sp).testBit sc) &&
    checkSingleExtAux ℓ tr a (sc :: prevSh) rest

def checkGeneralCondAux (ℓ : Nat) (fPureMasks : List Nat) (fExtTries : List CTrie) (M : Nat) :
    List Nat → List (Nat × List CondPairProof) → Bool
  | _, [] => true
  | prev, (c, pfs) :: rest =>
    checkZip (fun p pf =>
      match pf with
      | .pure => (fPureMasks.getD (p / ℓ) 0).testBit (shiftCid ℓ c (p % ℓ))
      | .ext a d =>
        decide (a < ℓ) && decide (d < ℓ) &&
        M.testBit a && M.testBit ((a + d) % ℓ) &&
        (ctrieGet (fExtTries.getD d .empty) (shiftCid ℓ p a)).testBit (shiftCid ℓ c a))
      prev pfs &&
    checkGeneralCondAux ℓ fPureMasks fExtTries M (prev ++ [c]) rest

def checkCondGroup (ℓ : Nat) (fPureMasks : List Nat) (fExtTries : List CTrie) (M : Nat) : CondGroup → Bool
  | .singleExt a d cs =>
    decide (a < ℓ) && decide (d < ℓ) &&
    M.testBit a && M.testBit ((a + d) % ℓ) &&
    checkSingleExtAux ℓ (fExtTries.getD d .empty) a [] cs
  | .general entries =>
    checkGeneralCondAux ℓ fPureMasks fExtTries M [] entries

/-- The first `a` positions in each of `rows` consecutive ℓ-bit chord rows. -/
def rowPrefix (ℓ a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((1 <<< a) - 1) ||| (rowPrefix ℓ a n <<< ℓ)

/-- Rotate all chord rows in parallel. Only the first `a` bits of each row
wrap around from the right shift. -/
def rotateRows (ℓ rows a mask : Nat) : Nat :=
  let wrap := rowPrefix ℓ a rows
  bitDiff (mask <<< a) wrap ||| ((mask >>> (ℓ - a)) &&& wrap)

def blockedMask (ℓ rows : Nat) (sExtMasks : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, d) :: rest =>
    rotateRows ℓ rows a (sExtMasks.getD d 0) ||| blockedMask ℓ rows sExtMasks rest

def checkAllCovered (ℓ rows : Nat) (sExtMasks : List Nat) (gMask : Nat) (pairs : List (Nat × Nat)) : Bool :=
  -- A left shift may also set bits just beyond the final chord row.
  let full := (1 <<< (rows * ℓ)) - 1
  ((gMask ||| blockedMask ℓ rows sExtMasks pairs) &&& full) == full

inductive CondEnum where
  | impossible
  | skipNonCanon (refl : Bool) (t : Nat)
  | leaf (gMaskLit : Nat) (pairs : List (Nat × Nat)) (groups : List CondGroup)
  | split (v : Nat) (yes no : CondEnum)

@[inline] def gap4Forb (ℓ v : Nat) : Nat :=
  (1 <<< v) ||| (1 <<< ((v + 4) % ℓ)) ||| (1 <<< ((v + ℓ - 4) % ℓ))

def checkCondEnum (k H r : Nat) (sExtMasks fPureMasks : List Nat) (fExtTries : List CTrie)
    (chosen cpop avail : Nat) : CondEnum → Bool
  | .impossible =>
    let ℓ := 2 * k + 3
    decide (cpop + popCount ℓ avail < r)
  | .skipNonCanon refl t =>
    let ℓ := 2 * k + 3
    let sup := if cpop == r then chosen else chosen ||| avail
    let base := if refl then revMask ℓ sup else sup
    decide (t < ℓ) && decide (rotLeftFast ℓ base t < chosen)
  | .leaf gMaskLit pairs groups =>
    let ℓ := 2 * k + 3
    (cpop == r) &&
    decide (groups.length ≤ H) &&
    pairs.all (fun ad =>
      decide (ad.1 < ℓ) && decide (ad.2 < ℓ) &&
      chosen.testBit ad.1 && chosen.testBit ((ad.1 + ad.2) % ℓ)) &&
    (condGroupsMask groups == gMaskLit) &&
    checkAllCovered ℓ (k - 1) sExtMasks gMaskLit pairs &&
    groups.all (fun g => checkCondGroup ℓ fPureMasks fExtTries chosen g)
  | .split v yes no =>
    let ℓ := 2 * k + 3
    decide (v < ℓ) && avail.testBit v &&
    checkCondEnum k H r sExtMasks fPureMasks fExtTries chosen cpop (avail - (1 <<< v)) no &&
    if cpop == r then true
    else
      checkCondEnum k H r sExtMasks fPureMasks fExtTries
        (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (gap4Forb ℓ v)) yes

end OddMidCond7
