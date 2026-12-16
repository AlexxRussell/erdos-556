module

public import Erdos556Lib.OddArcWitnessCore

@[expose] public section

/-! Executable checks for `OddMidAttachV3`. Graph soundness is proved in `OddAttachCertV3`. -/

open OddMidWitness

namespace OddMidAttachV3

/-! ## 1. Bitmask & Witness Primitives -/

/-- Unpack a compact `Nat`-encoded `List ArcSeg` (low 3 bits = count, 16 bits per segment). -/
def unpackArcsAux : Nat → Nat → List ArcSeg → List ArcSeg
  | 0, _, acc => acc.reverse
  | n + 1, w, acc =>
    let u := w &&& 63
    let v := (w >>> 6) &&& 63
    let fwd := ((w >>> 12) &&& 1) == 1
    let viaRaw := (w >>> 13) &&& 7
    let via := if viaRaw == 0 then none else some (viaRaw - 1)
    unpackArcsAux n (w >>> 16) (⟨u, v, fwd, via⟩ :: acc)

def unpackArcs (w : Nat) : List ArcSeg :=
  unpackArcsAux (w &&& 7) (w >>> 3) []

/-- Popcount of the lowest `ℓ` bits of `m`. -/
def popAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, m, acc => popAux n (m >>> 1) (acc + (m &&& 1))

def popCount (ℓ m : Nat) : Nat := popAux ℓ m 0

/-- Clear all bits of `c` from `a`: `a - (a &&& c)` (exact on `Nat`, no `~~~`). -/
@[inline] def bitDiff (a c : Nat) : Nat := a - (a &&& c)

/-! ## 2. Dihedral Canonicalization on `Fin ℓ` -/

/-- Rotate bitmask `m` (on `ℓ` bits) left by `1`: bit `i` moves to `(i + 1) % ℓ`. -/
@[inline] def rotLeft1 (ℓ m : Nat) : Nat :=
  ((m <<< 1) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - 1))

def rotLeft (ℓ m : Nat) : Nat → Nat
  | 0 => m
  | t + 1 => rotLeft ℓ (rotLeft1 ℓ m) t

def revMaskAux (ℓ m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := if m.testBit i then acc ||| (1 <<< (ℓ - 1 - i)) else acc
    revMaskAux ℓ m i acc'

def revMask (ℓ m : Nat) : Nat := revMaskAux ℓ m ℓ 0

def checkRotGe (ℓ m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, cur => decide (m ≤ cur) && checkRotGe ℓ m n (rotLeft1 ℓ cur)

/-- `m` is lex-min (smallest `Nat` value) among all `2 * ℓ` dihedral images of `m`. -/
def isCanonMask (ℓ m : Nat) : Bool :=
  checkRotGe ℓ m ℓ m && checkRotGe ℓ m ℓ (revMask ℓ m)

/-- O(1) bit-shift rotation of an `ℓ`-bit mask left by `t` (`0 ≤ t < ℓ`). -/
@[inline] def rotLeftFast (ℓ m t : Nat) : Nat :=
  if t == 0 then m else ((m <<< t) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - t))

/-! ## 3. Depth-6 Binary Lookup Trie for Forbidden Masks (`ℓ ≤ 64`) -/

/-- Simple lookup array backed by a balanced depth-6 binary tree (exact 6-step kernel lookup). -/
inductive Trie where
  | leaf (v : Nat)
  | node (l r : Trie)

def Trie.zero : Nat → Trie
  | 0 => .leaf 0
  | d + 1 => let z := Trie.zero d; .node z z

def Trie.beq : Trie → Trie → Bool
  | .leaf a, .leaf b => a == b
  | .node l1 r1, .node l2 r2 => l1.beq l2 && r1.beq r2
  | _, _ => false

def Trie.get : Nat → Trie → Nat → Nat
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    if idx.testBit d then Trie.get d r idx else Trie.get d l idx
  | _, _, _ => 0

def Trie.orAt : Nat → Trie → Nat → Nat → Trie
  | 0, .leaf v, _, mask => .leaf (v ||| mask)
  | d + 1, .node l r, idx, mask =>
    if idx.testBit d then .node l (Trie.orAt d r idx mask)
    else .node (Trie.orAt d l idx mask) r
  | _, t, _, _ => t

def Trie.wf : Nat → Trie → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Trie.wf d l ∧ Trie.wf d r
  | _, _ => False

@[inline] def forbGet (t : Trie) (i : Nat) : Nat := Trie.get 6 t i

@[inline] def forbAddEdge (t : Trie) (i j : Nat) : Trie :=
  Trie.orAt 6 (Trie.orAt 6 t i (1 <<< j)) j (1 <<< i)

def Trie.orWith : Nat → (Nat → Nat) → Nat → Trie → Trie
  | 0, f, base, .leaf v => .leaf (v ||| f base)
  | d + 1, f, base, .node l r =>
    .node (Trie.orWith d f base l) (Trie.orWith d f (base + 2 ^ d) r)
  | _, _, _, t => t

/-! Bitwise `m = 1` analytic pair & chord mask builders -/

@[inline] def analyticPairMaskStep (ℓ A baseArc g1 g2 i : Nat) : Nat :=
  let rotLA := rotLeftFast ℓ A g1
  let rotRA := rotLeftFast ℓ A (ℓ - g1)
  let P := A &&& rotRA
  let m1 := if (P &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ)) != 0 then 1 <<< ((i + g2) % ℓ) else 0
  let m2 := if (P &&& rotLeftFast ℓ baseArc i) != 0 then 1 <<< ((i + ℓ - g2) % ℓ) else 0
  let m3 := if A.testBit ((i + ℓ - g2) % ℓ) then rotLA &&& rotLeftFast ℓ baseArc ((i + g1) % ℓ) else 0
  let m4 := if A.testBit ((i + g2) % ℓ) then rotRA &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ) else 0
  m1 ||| m2 ||| m3 ||| m4

def analyticPairMaskM1 (ℓ A i : Nat) : Nat :=
  if i < ℓ then
    let baseArc := (1 <<< (ℓ - 5)) - 1
    let m := analyticPairMaskStep ℓ A baseArc 1 5 i |||
             analyticPairMaskStep ℓ A baseArc 2 4 i |||
             analyticPairMaskStep ℓ A baseArc 3 3 i |||
             analyticPairMaskStep ℓ A baseArc 4 2 i |||
             analyticPairMaskStep ℓ A baseArc 5 1 i
    bitDiff m (1 <<< i)
  else 0

def analyticPairsTrieM1 (ℓ A : Nat) (t : Trie) : Trie :=
  Trie.orWith 6 (analyticPairMaskM1 ℓ A) 0 t

@[inline] def analyticChordMaskStep (ℓ A baseArc g1 g2 i : Nat) : Nat :=
  let rotLA := rotLeftFast ℓ A g1
  let rotRA := rotLeftFast ℓ A (ℓ - g1)
  let P := A &&& rotRA
  let m1 := if decide (2 ≤ g2) && ((P &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ)) != 0) then 1 <<< ((i + g2) % ℓ) else 0
  let m2 := if decide (2 ≤ g2) && ((P &&& rotLeftFast ℓ baseArc i) != 0) then 1 <<< ((i + ℓ - g2) % ℓ) else 0
  let m3 := if A.testBit ((i + ℓ - g2) % ℓ) then rotLA &&& rotLeftFast ℓ baseArc ((i + g1) % ℓ) else 0
  let m4 := if A.testBit ((i + g2) % ℓ) then rotRA &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ) else 0
  m1 ||| m2 ||| m3 ||| m4

@[inline] def nonChordMask (ℓ i : Nat) : Nat :=
  (1 <<< i) ||| (1 <<< ((i + 1) % ℓ)) ||| (1 <<< ((i + ℓ - 1) % ℓ))

def analyticChordMaskOneM1 (ℓ A i : Nat) : Nat :=
  if i < ℓ then
    let baseArc := (1 <<< (ℓ - 4)) - 1
    let m := analyticChordMaskStep ℓ A baseArc 1 4 i |||
             analyticChordMaskStep ℓ A baseArc 2 3 i |||
             analyticChordMaskStep ℓ A baseArc 3 2 i |||
             analyticChordMaskStep ℓ A baseArc 4 1 i
    bitDiff m (nonChordMask ℓ i)
  else 0

def analyticChordMaskAllM1 (ℓ : Nat) (pinned : List Nat) (i : Nat) : Nat :=
  if i < ℓ then
    let g3 := (1 <<< ((i + 3) % ℓ)) ||| (1 <<< ((i + ℓ - 3) % ℓ))
    bitDiff (pinned.foldl (fun acc A => acc ||| analyticChordMaskOneM1 ℓ A i) g3) (nonChordMask ℓ i)
  else 0

def analyticChordsTrieM1 (ℓ : Nat) (pinned : List Nat) : Trie :=
  Trie.orWith 6 (analyticChordMaskAllM1 ℓ pinned) 0 (Trie.zero 6)

/-! ## 4. Base Cycle Forbidden Graph `forb0` & Witness Checking -/

@[inline] def rimEdge (ℓ a b : Nat) : Bool :=
  (a + 1) % ℓ == b || (b + 1) % ℓ == a

@[inline] def rimPlusChord (ℓ i j a b : Nat) : Bool :=
  rimEdge ℓ a b || (a == i && b == j) || (a == j && b == i)

/-- Build `forb0` containing all step-2 even gaps `2*c` (`2 ≤ c ≤ m + 1`). -/
def addEvenGapsFor (ℓ m i : Nat) : Nat → Trie → Trie
  | 0, t => t
  | c + 1, t =>
    let t' := if 2 ≤ c + 1 then forbAddEdge t i ((i + 2 * (c + 1)) % ℓ) else t
    addEvenGapsFor ℓ m i c t'

def buildForb0Aux (ℓ m : Nat) : Nat → Trie → Trie
  | 0, t => t
  | i + 1, t => buildForb0Aux ℓ m i (addEvenGapsFor ℓ m i (m + 1) t)

def buildForb0 (ℓ m : Nat) : Trie := buildForb0Aux ℓ m ℓ (Trie.zero 6)

/-- Check and insert a list of `(i, j, packedArcWit)` pair witnesses into `forb`. -/
def extWithPinnedZ (pinned : List Nat) (s i j : Nat) (e a : Nat) : Bool :=
  if e < s then (pinned.getD e 0).testBit a else (a == i || a == j)

def checkPairWits (k ℓ : Nat) (pinned : List Nat) (t : Trie) : List (Nat × Nat × Nat) → Option Trie
  | [] => some t
  | (i, j, wit) :: rest =>
    let s := pinned.length
    if decide (i < ℓ) && decide (j < ℓ) &&
       arcCheck ℓ (s + 1) (rimEdge ℓ) (extWithPinnedZ pinned s i j) (2 * k + 1) (ℓ - 2) (unpackArcs wit) then
      checkPairWits k ℓ pinned (forbAddEdge t i j) rest
    else none

/-- Check chord witnesses for weighted degree deficit: returns trie of certified-absent non-cycle chords. -/
def extPinned (pinned : List Nat) (e a : Nat) : Bool :=
  (pinned.getD e 0).testBit a

def checkChordWits (k ℓ : Nat) (pinned : List Nat) (t : Trie) : List (Nat × Nat × Nat) → Option Trie
  | [] => some t
  | (i, j, wit) :: rest =>
    if decide (i + 1 < j) && decide (j < ℓ) && decide (!(i == 0 && j == ℓ - 1)) &&
       arcCheck ℓ pinned.length (rimPlusChord ℓ i j) (extPinned pinned) (2 * k + 1) (ℓ - 2) (unpackArcs wit) then
      checkChordWits k ℓ pinned (forbAddEdge t i j) rest
    else none

/-! ## 5. `MaskCapCert`: Weighted Forbidden-Clique Cover + Split -/

inductive MaskCapCert where
  | triv
  | cover (cliques : List (Nat × Nat))
  | split (v : Nat) (yes no : MaskCapCert)

def isForbCliqueAux (ℓ : Nat) (forb : Trie) (K : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let ok_i := if K.testBit i then
      let hiK := K >>> (i + 1)
      (hiK &&& (forbGet forb i >>> (i + 1))) == hiK
    else true
    ok_i && isForbCliqueAux ℓ forb K i

def isForbClique (ℓ : Nat) (forb : Trie) (K : Nat) : Bool :=
  (K >>> ℓ == 0) && isForbCliqueAux ℓ forb K ℓ

def coverWeightAt (cliques : List (Nat × Nat)) (i : Nat) : Nat :=
  cliques.foldl (fun acc p => if p.2.testBit i then acc + p.1 else acc) 0

def totalCoverWeight (cliques : List (Nat × Nat)) : Nat :=
  cliques.foldl (fun acc p => acc + p.1) 0

def allVertsCoveredAux (avail S_mask den num : Nat) (cliques : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let ok_i := if avail.testBit i then
      decide (den + (if S_mask.testBit i then num else 0) ≤ coverWeightAt cliques i)
    else true
    ok_i && allVertsCoveredAux avail S_mask den num cliques i

def checkMaskCap (ℓ : Nat) (forb : Trie) (S_mask den num : Nat) :
    Nat → Nat → Nat → MaskCapCert → Bool
  | avail, cap, target, .triv =>
    decide (min cap (popCount ℓ avail) * den + min cap (popCount ℓ (avail &&& S_mask)) * num ≤ target)
  | avail, _, target, .cover cliques =>
    cliques.all (fun p => isForbClique ℓ forb p.2) &&
    allVertsCoveredAux avail S_mask den num cliques ℓ &&
    decide (totalCoverWeight cliques ≤ target)
  | avail, cap, target, .split v yes no =>
    decide (v < ℓ) && avail.testBit v &&
    checkMaskCap ℓ forb S_mask den num (avail - (1 <<< v)) cap target no &&
    if cap == 0 then true
    else
      let wv := den + (if S_mask.testBit v then num else 0)
      decide (wv ≤ target) &&
      checkMaskCap ℓ forb S_mask den num (bitDiff avail (forbGet forb v ||| (1 <<< v))) (cap - 1) (target - wv) yes

/-! ## 6. Recursive Attachment Pinning Tree (`AttachNode` & `AttachEnum`) -/

@[inline] def withinBound (p b mn mx s rest constant scale : Nat) : Bool :=
  decide ((mn - s) * rest + constant ≤ scale * (p * mn + b)) &&
  decide ((mx - s) * rest + constant ≤ scale * (p * mx + b))

@[inline] def withinWtBound (p b mn mx s w sum need den num : Nat) : Bool :=
  decide ((mn - s) * w + sum * den ≤ den * (p * mn + b) + need * num) &&
  decide ((mx - s) * w + sum * den ≤ den * (p * mx + b) + need * num)

/-- Compute `∑_{i ∈ S_mask} (inc[i] + pinnedDeg pinned i)` where `inc[i] = (ℓ - 3) - popCount ℓ (badChords.get i)`. -/
def pinnedDegAt (pinned : List Nat) (i : Nat) : Nat :=
  pinned.foldl (fun acc m => if m.testBit i then acc + 1 else acc) 0

def sumNonRemDegAux (ℓ S_mask : Nat) (badChords : Trie) (pinned : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let add := if S_mask.testBit i then ((ℓ - 3) - popCount ℓ (forbGet badChords i)) + pinnedDegAt pinned i else 0
    sumNonRemDegAux ℓ S_mask badChords pinned i (acc + add)

def sumNonRemDeg (ℓ S_mask : Nat) (badChords : Trie) (pinned : List Nat) : Nat :=
  sumNonRemDegAux ℓ S_mask badChords pinned ℓ 0

mutual
  inductive AttachNode where
    | leafUnw (top : Nat) (forbLit : Option Trie) (pairWits : List (Nat × Nat × Nat)) (capCert : MaskCapCert)
    | leafWt (S_mask den num w need : Nat) (forbLit badChLit : Option Trie)
        (pairWits chordWits : List (Nat × Nat × Nat)) (capCert : MaskCapCert)
    | branch (forbLit : Option Trie) (pairWits : List (Nat × Nat × Nat)) (enumTree : AttachEnum)

  inductive AttachEnum where
    | done (top : Nat) (capCert : MaskCapCert)
    | skipNonCanon (refl : Bool) (t : Nat)
    | skipTie
    | pin (child : AttachNode)
    | split (v : Nat) (yes no : AttachEnum)
end

@[inline] def matchForb (opt : Option Trie) (computed : Trie) : Option Trie :=
  match opt with
  | none => some computed
  | some lit => if computed.beq lit then some lit else none

mutual
  def checkAttachNode (k m p b mn mx : Nat) (forb : Trie)
      (pinned : List Nat) (sum cap : Nat) : AttachNode → Bool
    | .leafUnw top forbLit pairWits capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      withinBound p b mn mx s top sum 1 &&
      match checkPairWits k ℓ pinned forb pairWits with
      | none => false
      | some forb' =>
        match matchForb forbLit forb' with
        | none => false
        | some fl => checkMaskCap ℓ fl 0 1 0 ((1 <<< ℓ) - 1) cap top capCert
    | .leafWt S_mask den num w need forbLit badChLit pairWits chordWits capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      let badCh0 := if m == 1 then analyticChordsTrieM1 ℓ pinned else Trie.zero 6
      decide (0 < den) &&
      withinWtBound p b mn mx s w sum need den num &&
      match checkPairWits k ℓ pinned forb pairWits, checkChordWits k ℓ pinned badCh0 chordWits with
      | some forb', some badCh' =>
        match matchForb forbLit forb', matchForb badChLit badCh' with
        | some fl, some bcl =>
          decide (need + sumNonRemDeg ℓ S_mask bcl pinned ≤ popCount ℓ S_mask * (k - 1)) &&
          checkMaskCap ℓ fl S_mask den num ((1 <<< ℓ) - 1) cap w capCert
        | _, _ => false
      | _, _ => false
    | .branch forbLit pairWits enumTree =>
      let ℓ := 2 * k + 1 + 2 * m
      decide (pinned.length < mn) &&
      match checkPairWits k ℓ pinned forb pairWits with
      | none => false
      | some forb' =>
        match matchForb forbLit forb' with
        | none => false
        | some fl =>
          checkAttachEnum k m p b mn mx fl pinned sum cap 0 0 ((1 <<< ℓ) - 1) enumTree

  def checkAttachEnum (k m p b mn mx : Nat) (forb : Trie)
      (pinned : List Nat) (sum cap chosen cpop avail : Nat) : AttachEnum → Bool
    | .done top capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      withinBound p b mn mx s top sum 1 &&
      decide (cpop ≤ top) &&
      checkMaskCap ℓ forb 0 1 0 avail (cap - cpop) (top - cpop) capCert
    | .skipNonCanon refl t =>
      let ℓ := 2 * k + 1 + 2 * m
      let sup := chosen ||| avail
      let base := if refl then revMask ℓ sup else sup
      (pinned.length == 0) && decide (t < ℓ) && decide (rotLeftFast ℓ base t < chosen)
    | .skipTie =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      decide (2 ≤ s) && (avail == 0) &&
      let prev := pinned.getD (s - 1) 0
      (cpop == popCount ℓ prev) && decide (chosen < prev)
    | .pin child =>
      let ℓ := 2 * k + 1 + 2 * m
      let forb1 := if m == 1 then analyticPairsTrieM1 ℓ chosen forb else forb
      (avail == 0) && decide (cpop ≤ cap) &&
      checkAttachNode k m p b mn mx forb1 (pinned ++ [chosen]) (sum + cpop) cpop child
    | .split v yes no =>
      let ℓ := 2 * k + 1 + 2 * m
      decide (v < ℓ) && avail.testBit v &&
      checkAttachEnum k m p b mn mx forb pinned sum cap chosen cpop (avail - (1 <<< v)) no &&
      if cpop == cap then true
      else
        checkAttachEnum k m p b mn mx forb pinned sum cap
          (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb v ||| (1 <<< v))) yes
end

end OddMidAttachV3
