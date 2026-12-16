module

public import Erdos556Lib.OddArcWitnessCore

@[expose] public section

/-! Executable checks for `OddMidChord`. Graph soundness is proved in `OddMidChordCert`. -/

open OddMidWitness

namespace OddMidChord

/-! ## 2. Packed `ArcSeg` Unpacker and Chord-ID Encoding -/

/-- Unpack a compact `Nat`-encoded `List ArcSeg` (low 3 bits = count, 16 bits per segment:
`u:6, v:6, fwd:1, via:3`; chord certificates use `via = 0` i.e. `none`). -/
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

/-- Encode an even chord starting at `u < ℓ` of even length `2 * t` (`1 ≤ t ≤ k - 1`)
as `cid = (t - 1) * ℓ + u`. -/
@[inline] def chordId (ℓ t u : Nat) : Nat := (t - 1) * ℓ + u
@[inline] def cidStart (ℓ cid : Nat) : Nat := cid % ℓ
@[inline] def cidLen (ℓ cid : Nat) : Nat := 2 * (cid / ℓ + 1)
@[inline] def cidEnd (ℓ cid : Nat) : Nat := (cid % ℓ + 2 * (cid / ℓ + 1)) % ℓ

/-- Check if undirected pair `(a, b)` matches any chord ID in `active`. -/
def chordEdgeOk (ℓ : Nat) (active : List Nat) (a b : Nat) : Bool :=
  active.any fun cid =>
    let u := cidStart ℓ cid
    let v := cidEnd ℓ cid
    (a == u && b == v) || (a == v && b == u)

/-- Verify a packed `ArcSeg` odd-cycle witness using ONLY rim edges + chords in `active`. -/
def checkChordWit (k ℓ : Nat) (active : List Nat) (w : Nat) : Bool :=
  arcCheck ℓ 0 (chordEdgeOk ℓ active) (fun _ _ => false) (2 * k + 1) (ℓ - 2) (unpackArcs w)

/-- Bitmask of a list of chord IDs (`Nat` bitset for O(1) membership filtering). -/
def bitMask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| bitMask xs

/-! ## 3. Extension-Exclusion Tree (`ExtTree`) with Incompatible-Group Leaves -/

/-- A single pairwise-incompatible group of candidates:
`[(c_0, []), (c_1, [w_{1,0}]), (c_2, [w_{2,0}, w_{2,1}]), ...]` where `w_{i, j}` witnesses
that `c_i` and `c_j` cannot coexist with `active`. -/
abbrev IncompatGroup := List (Nat × List Nat)

/-- Extension-exclusion proof tree at a fixed `active` chord set. -/
inductive ExtTree where
  /-- Remove individually blocked chords `(cid, w)` from `cands` and continue with `rest`. -/
  | filter (blocked : List (Nat × Nat)) (rest : ExtTree)
  /-- Leaf: partition remaining `cands` into pairwise-incompatible `groups` with
  `active.length + groups.length ≤ H`. -/
  | colorLeaf (groups : List IncompatGroup)
  /-- Branch on `cid`: `yes` adds `cid` to `active`, `no` drops `cid` from `cands`. -/
  | branch (cid : Nat) (yes no : ExtTree)

/-- Verify pairwise incompatibility of `group` against `active`, accumulating seen members
in `prev` (order matching each member's witness list!). -/
def checkGroupAux (k ℓ : Nat) (active : List Nat) : List Nat → IncompatGroup → Bool
  | _, [] => true
  | prev, (c, ws) :: rest =>
    ws.length == prev.length &&
    (List.zipWith (fun p w => checkChordWit k ℓ (c :: p :: active) w) prev ws).all id &&
    checkGroupAux k ℓ active (prev ++ [c]) rest

def groupMembers (g : IncompatGroup) : List Nat := g.map Prod.fst

def groupsMask : List IncompatGroup → Nat
  | [] => 0
  | g :: gs => bitMask (groupMembers g) ||| groupsMask gs

def checkExtTree (k ℓ H : Nat) (active cands : List Nat) : ExtTree → Bool
  | .filter blocked rest =>
    blocked.all (fun p => checkChordWit k ℓ (p.1 :: active) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    checkExtTree k ℓ H active (cands.filter fun c => !mask.testBit c) rest
  | .colorLeaf groups =>
    decide (active.length + groups.length ≤ H) &&
    groups.all (fun g => checkGroupAux k ℓ active [] g) &&
    let mask := groupsMask groups
    cands.all (fun c => mask.testBit c)
  | .branch cid yes no =>
    let rem := cands.filter (· != cid)
    checkExtTree k ℓ H (cid :: active) rem yes &&
    checkExtTree k ℓ H active rem no

/-! ## 4. Dihedral Canonicalization & Anchor-Prefix Tree (`AnchorTree`) -/

/-- Insert `x` into a sorted `List Nat` (used to canonically sort a `q`-element dihedral orbit). -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

/-- Lexicographical strict `<` on `List Nat`. -/
def listLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else listLt xs ys

/-- Dihedral image of start positions `xs ⊆ [0, ℓ)` for chord class `2*t`:
- `refl = false`: rotation by `-e`, mapping `a ↦ (a + ℓ - e) % ℓ`
- `refl = true`: reflection + shift, mapping `a ↦ (e + ℓ - a) % ℓ` -/
def dihedralMap (ℓ : Nat) (refl : Bool) (e : Nat) (xs : List Nat) : List Nat :=
  sortNat (xs.map fun a => if refl then (e + ℓ - a) % ℓ else (a + ℓ - e) % ℓ)

/-- Anchor-prefix search tree for fixed chord class `t` (`2*t`-chords). -/
inductive AnchorTree where
  /-- Current prefix `sel` alone creates a forbidden odd cycle witnessed by `w`. -/
  | pruned (w : Nat)
  /-- Remove individually-blocked start positions `(u, w)` from `rem` and continue. -/
  | aFilter (blocked : List (Nat × Nat)) (rest : AnchorTree)
  /-- `sel.length == q`, and dihedral transform `(refl, e)` maps `sel` strictly below `sortNat sel`. -/
  | nonCanon (refl : Bool) (e : Nat)
  /-- `sel.length == q`, and `ext` proves total even chords `≤ H`. -/
  | exclude (ext : ExtTree)
  /-- Branch on head `u` of `rem`: `take` includes `u` in anchor `A`, `skip` excludes `u`. -/
  | split (take skip : AnchorTree)
  /-- Not enough remaining positions: `sel.length + rem.length < q`. -/
  | impossible

def allChords (k ℓ : Nat) : List Nat := List.range ((k - 1) * ℓ)

def checkAnchorTree (k ℓ H q t : Nat) (sel rem : List Nat) : AnchorTree → Bool
  | .pruned w =>
    checkChordWit k ℓ (sel.map (chordId ℓ t)) w
  | .aFilter blocked rest =>
    let act := sel.map (chordId ℓ t)
    blocked.all (fun p => checkChordWit k ℓ (chordId ℓ t p.1 :: act) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    checkAnchorTree k ℓ H q t sel (rem.filter fun u => !mask.testBit u) rest
  | .nonCanon refl e =>
    decide (sel.length = q) && decide (e < ℓ) &&
    listLt (dihedralMap ℓ refl e sel) (sortNat sel)
  | .exclude ext =>
    decide (sel.length = q) &&
    let act := sel.map (chordId ℓ t)
    let mask := bitMask act
    checkExtTree k ℓ H act ((allChords k ℓ).filter fun c => !mask.testBit c) ext
  | .split take skip =>
    match rem with
    | [] => false
    | u :: rem' =>
      checkAnchorTree k ℓ H q t (u :: sel) rem' take &&
      checkAnchorTree k ℓ H q t sel rem' skip
  | .impossible =>
    decide (sel.length + rem.length < q)

/-- Full threshold-chord certificate for `(k, m, H, q, omitFour)`:
one `AnchorTree` for each chord class `t ∈ [tMin, k - 1]` (`tMin = if omitFour then 3 else 2`),
starting from `sel = [0]` and `rem = [1, 2, ..., ℓ - 1]`. -/
def checkThresholdCert (k m H q : Nat) (omitFour : Bool) (trees : List AnchorTree) : Bool :=
  let ℓ := 2 * k + 1 + 2 * m
  let tMin := if omitFour then 3 else 2
  let quotaOk :=
    if omitFour then decide (2 + 2 * ℓ / (m + 3) + (q - 1) * (k - 3) ≤ H)
    else decide (2 + (q - 1) * (k - 2) ≤ H)
  let rem0 := (List.range (ℓ - 1)).map (· + 1)
  decide (1 ≤ q) && quotaOk &&
  decide (trees.length = k - tMin) &&
  (List.zipWith (fun idx tr => checkAnchorTree k ℓ H q (tMin + idx) [0] rem0 tr)
    (List.range trees.length) trees).all id

end OddMidChord
