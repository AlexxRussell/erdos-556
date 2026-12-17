module

public import Erdos556Lib.OddMidChordCertCore

@[expose] public section

/-! Executable checks for `OddMidChordFast`. Graph soundness is proved in `OddMidChordFast`. -/

open OddMidChord

namespace OddMidChordFast

/-! ## 1. Cyclic Chord Shift and Packed Bitmask Table (`CTrie`) -/

/-- Shift encoded chord ID `cid = (t - 1) * ℓ + u` by `-s (mod ℓ)`. -/
@[inline] def shiftCid (ℓ cid s : Nat) : Nat :=
  (cid / ℓ) * ℓ + (cid % ℓ + ℓ - s) % ℓ

/-- Row-major adjacency table for the 512 possible chord IDs. Each row
is masked before insertion so it cannot contribute to another row. -/
structure CTrie where
  bits : Nat

def CTrie.empty : CTrie := ⟨0⟩

theorem CTrie.of_bits {a b : CTrie} (h : a.bits = b.bits) : a = b := by
  cases a; cases b; exact congrArg CTrie.mk h

def rowBits : Nat := (1 <<< 512) - 1

def ctrieGet (tr : CTrie) (idx : Nat) : Nat :=
  Nat.land rowBits (Nat.shiftRight tr.bits (Nat.mul 512 idx))

def tableBits : List (Nat × List (Nat × Nat)) → Nat
  | [] => 0
  | (key, entries) :: rest =>
    ((bitMask (entries.map Prod.fst) &&& rowBits) <<< (512 * key)) ||| tableBits rest

def buildCTrie (entries : List (Nat × List (Nat × Nat))) : CTrie :=
  ⟨tableBits entries⟩

/-! ## 2. Shift-Cached Verifier Definitions -/

/-- Verify the translation-invariant `S0` (2-chord) and `F0` (3-chord) caches ONCE for chord class `t`. -/
def checkCache (k ℓ t : Nat) (s0Wits : List (Nat × Nat)) (f0Entries : List (Nat × List (Nat × Nat))) : Bool :=
  let c0 := chordId ℓ t 0
  s0Wits.all (fun p => checkChordWit k ℓ [c0, p.1] p.2) &&
  f0Entries.all (fun e =>
    decide (e.1 < 512) &&
    e.2.all (fun p => checkChordWit k ℓ [c0, e.1, p.1] p.2))

inductive PairProof where
  /-- Pair `(c, p)` blocked by `F0` relative to anchor start `a ∈ anchors` (`O(1)` table lookup). -/
  | f0 (a : Nat)
  /-- Explicit fallback packed `ArcSeg` witness for `c :: p :: active`. -/
  | wit (w : Nat)

inductive FastGroup where
  /-- All pairs in `cs` blocked by `F0` relative to a single anchor `a ∈ anchors` (zero witnesses stored!). -/
  | singleAnchor (a : Nat) (cs : List Nat)
  /-- General pairwise-incompatible group using `PairProof.f0` and/or fallback `PairProof.wit`. -/
  | general (entries : List (Nat × List PairProof))

def fastGroupMembers : FastGroup → List Nat
  | .singleAnchor _ cs => cs
  | .general entries => entries.map Prod.fst

def fastGroupsMask : List FastGroup → Nat
  | [] => 0
  | g :: gs => bitMask (fastGroupMembers g) ||| fastGroupsMask gs

def checkSingleAnchorAux (ℓ : Nat) (f0Trie : CTrie) (a : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | prevSh, c :: rest =>
    let sc := shiftCid ℓ c a
    prevSh.all (fun sp => (ctrieGet f0Trie sp).testBit sc) &&
    checkSingleAnchorAux ℓ f0Trie a (sc :: prevSh) rest

/-- Check corresponding entries and simultaneous termination in one pass. -/
def checkZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && checkZip f xs ys
  | _, _ => false

theorem checkZip_spec {α β : Type} (f : α → β → Bool) (xs : List α) (ys : List β) :
    checkZip f xs ys = true ↔
      ys.length = xs.length ∧ (List.zipWith f xs ys).all id = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [checkZip]
  | cons x xs ih =>
    cases ys <;> simp [checkZip, ih, and_left_comm]

def checkGeneralGroupAux (k ℓ : Nat) (f0Trie : CTrie) (anchors active : List Nat) :
    List Nat → List (Nat × List PairProof) → Bool
  | _, [] => true
  | prev, (c, pfs) :: rest =>
    checkZip (fun p pf =>
      match pf with
      | .f0 a => anchors.contains a && (ctrieGet f0Trie (shiftCid ℓ p a)).testBit (shiftCid ℓ c a)
      | .wit w => checkChordWit k ℓ (c :: p :: active) w) prev pfs &&
    checkGeneralGroupAux k ℓ f0Trie anchors active (prev ++ [c]) rest

def checkFastGroup (k ℓ : Nat) (f0Trie : CTrie) (anchors active : List Nat) : FastGroup → Bool
  | .singleAnchor a cs =>
    anchors.contains a && checkSingleAnchorAux ℓ f0Trie a [] cs
  | .general entries =>
    checkGeneralGroupAux k ℓ f0Trie anchors active [] entries

/-- Check whether `c` is automatically blocked by `s0Mask` or `f0Trie` against `anchors` and `active`. -/
def isAutoBlocked (ℓ : Nat) (s0Mask : Nat) (f0Trie : CTrie) (anchors active : List Nat) (c : Nat) : Bool :=
  anchors.any fun a =>
    let sc := shiftCid ℓ c a
    s0Mask.testBit sc ||
    active.any fun c1 => (ctrieGet f0Trie (shiftCid ℓ c1 a)).testBit sc

inductive FastExtTree where
  /-- Automatically strip every `c ∈ cands` blocked by `S0` or `F0`, materializing `candsLit` as a literal! -/
  | autoFilter (candsLit : List Nat) (rest : FastExtTree)
  /-- Strip remaining individually-blocked chords `(cid, w)` (4+-chord fallback), materializing `candsLit`! -/
  | filter (blocked : List (Nat × Nat)) (candsLit : List Nat) (rest : FastExtTree)
  /-- Leaf: partition remaining `cands` into pairwise-incompatible `groups` with `active.length + groups.length ≤ H`. -/
  | colorLeaf (groups : List FastGroup)
  /-- Branch on `cid`, materializing `remLit = cands.filter (· != cid)` so neither child duplicates a thunk! -/
  | branch (cid : Nat) (remLit : List Nat) (yes no : FastExtTree)

def checkFastExtTree (k ℓ H : Nat) (s0Mask : Nat) (f0Trie : CTrie)
    (anchors active cands : List Nat) : FastExtTree → Bool
  | .autoFilter candsLit rest =>
    ((cands.filter fun c => !isAutoBlocked ℓ s0Mask f0Trie anchors active c) == candsLit) &&
    checkFastExtTree k ℓ H s0Mask f0Trie anchors active candsLit rest
  | .filter blocked candsLit rest =>
    blocked.all (fun p => checkChordWit k ℓ (p.1 :: active) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    ((cands.filter fun c => !mask.testBit c) == candsLit) &&
    checkFastExtTree k ℓ H s0Mask f0Trie anchors active candsLit rest
  | .colorLeaf groups =>
    decide (active.length + groups.length ≤ H) &&
    groups.all (fun g => checkFastGroup k ℓ f0Trie anchors active g) &&
    let cMask := bitMask cands
    (cMask &&& fastGroupsMask groups) == cMask
  | .branch cid remLit yes no =>
    ((cands.filter (· != cid)) == remLit) &&
    checkFastExtTree k ℓ H s0Mask f0Trie anchors (cid :: active) remLit yes &&
    checkFastExtTree k ℓ H s0Mask f0Trie anchors active remLit no

inductive FastAnchorTree where
  /-- Automatically strip every `u ∈ rem` blocked by `S0`/`F0`, materializing `remLit` as a literal! -/
  | autoFilter (remLit : List Nat) (rest : FastAnchorTree)
  /-- Strip remaining blocked anchor positions `(u, w)` (4+-chord fallback), materializing `remLit`! -/
  | aFilter (blocked : List (Nat × Nat)) (remLit : List Nat) (rest : FastAnchorTree)
  /-- `sel.length == q` and `(refl, e)` maps `sel` strictly below `sortNat sel`. -/
  | nonCanon (refl : Bool) (e : Nat)
  /-- `sel.length == q` and `ext` bounds total even chords `≤ H`, materializing `actLit = sel.map (chordId ℓ t)`. -/
  | exclude (actLit : List Nat) (ext : FastExtTree)
  /-- Branch on head `u` of `rem`: `take` includes `u`, `skip` excludes `u`. -/
  | split (take skip : FastAnchorTree)
  /-- `sel.length + rem.length < q`. -/
  | impossible

def checkFastAnchorTree (k ℓ H q t : Nat) (s0Mask : Nat) (f0Trie : CTrie)
    (sel rem : List Nat) : FastAnchorTree → Bool
  | .autoFilter remLit rest =>
    let act := sel.map (chordId ℓ t)
    ((rem.filter fun u => !isAutoBlocked ℓ s0Mask f0Trie sel act (chordId ℓ t u)) == remLit) &&
    checkFastAnchorTree k ℓ H q t s0Mask f0Trie sel remLit rest
  | .aFilter blocked remLit rest =>
    let act := sel.map (chordId ℓ t)
    blocked.all (fun p => checkChordWit k ℓ (chordId ℓ t p.1 :: act) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    ((rem.filter fun u => !mask.testBit u) == remLit) &&
    checkFastAnchorTree k ℓ H q t s0Mask f0Trie sel remLit rest
  | .nonCanon refl e =>
    decide (sel.length = q) && decide (e < ℓ) &&
    listLt (dihedralMap ℓ refl e sel) (sortNat sel)
  | .exclude actLit ext =>
    decide (sel.length = q) &&
    (sel.map (chordId ℓ t) == actLit) &&
    let mask := bitMask actLit
    checkFastExtTree k ℓ H s0Mask f0Trie sel actLit ((allChords k ℓ).filter fun c => !mask.testBit c) ext
  | .split take skip =>
    match rem with
    | [] => false
    | u :: rem' =>
      checkFastAnchorTree k ℓ H q t s0Mask f0Trie (u :: sel) rem' take &&
      checkFastAnchorTree k ℓ H q t s0Mask f0Trie sel rem' skip
  | .impossible =>
    decide (sel.length + rem.length < q)

structure FastClassCert where
  s0Wits : List (Nat × Nat)
  f0Entries : List (Nat × List (Nat × Nat))
  tree : FastAnchorTree

def checkFastClassCert (k ℓ H q t : Nat) (cert : FastClassCert) : Bool :=
  checkCache k ℓ t cert.s0Wits cert.f0Entries &&
  let s0Mask := bitMask (cert.s0Wits.map Prod.fst)
  let f0Trie := buildCTrie cert.f0Entries
  let rem0 := (List.range (ℓ - 1)).map (· + 1)
  checkFastAnchorTree k ℓ H q t s0Mask f0Trie [0] rem0 cert.tree

def checkFastThresholdCert (k m H q : Nat) (omitFour : Bool) (certs : List FastClassCert) : Bool :=
  let ℓ := 2 * k + 1 + 2 * m
  let tMin := if omitFour then 3 else 2
  let quotaOk :=
    if omitFour then decide (2 + 2 * ℓ / (m + 3) + (q - 1) * (k - 3) ≤ H)
    else decide (2 + (q - 1) * (k - 2) ≤ H)
  decide (1 ≤ q) && quotaOk &&
  decide (certs.length = k - tMin) &&
  (List.zipWith (fun idx cert => checkFastClassCert k ℓ H q (tMin + idx) cert)
    (List.range certs.length) certs).all id

/-- Materialize `s0Mask`, `f0Trie`, and `rem0` ONCE as literal normal forms so `checkFastAnchorTree`
never re-evaluates `buildCTrie` or `List.range` under call-by-name kernel reduction! -/
theorem checkFastClassCert_of_parts {k ℓ H q t : Nat} {cert : FastClassCert}
    {s0MaskLit : Nat} {f0TrieLit : CTrie} {rem0Lit : List Nat}
    (hcache : checkCache k ℓ t cert.s0Wits cert.f0Entries = true)
    (hs0 : bitMask (cert.s0Wits.map Prod.fst) = s0MaskLit)
    (hf0 : buildCTrie cert.f0Entries = f0TrieLit)
    (hrem0 : (List.range (ℓ - 1)).map (· + 1) = rem0Lit)
    (htree : checkFastAnchorTree k ℓ H q t s0MaskLit f0TrieLit [0] rem0Lit cert.tree = true) :
    checkFastClassCert k ℓ H q t cert = true := by
  unfold checkFastClassCert
  dsimp only
  rw [hcache, hs0, hf0, hrem0, htree]
  rfl

/-- Combine independently-verified per-class certificates in `O(k)` kernel time with zero re-evaluation. -/
theorem checkFastThresholdCert_of_all {k m H q : Nat} {omitFour : Bool} {certs : List FastClassCert}
    (hhead : (decide (1 ≤ q) &&
      (if omitFour then decide (2 + 2 * (2 * k + 1 + 2 * m) / (m + 3) + (q - 1) * (k - 3) ≤ H)
       else decide (2 + (q - 1) * (k - 2) ≤ H)) &&
      decide (certs.length = k - (if omitFour then 3 else 2))) = true)
    (hall : ∀ i (hi : i < certs.length),
      checkFastClassCert k (2 * k + 1 + 2 * m) H q ((if omitFour then 3 else 2) + i) certs[i] = true) :
    checkFastThresholdCert k m H q omitFour certs = true := by
  unfold checkFastThresholdCert
  rw [Bool.and_eq_true]
  refine ⟨hhead, List.all_eq_true.mpr ?_⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [List.length_zipWith, List.length_range, Nat.min_self] at hi
  simp only [List.getElem_zipWith, List.getElem_range, id_eq]
  exact hall i hi

end OddMidChordFast
