module

public import Erdos556Lib.OddCond7CertCore

@[expose] public section

/-! Executable checks for `OddMidChordV2`. Graph soundness is proved in `OddMidChordV2`. -/

open OddMidChord OddMidChordFast
open OddMidCond7 (rotateRows rowPrefix)

namespace OddMidChordV2

/-- Arguments below ℓ² identify the two selected starts of a cache lookup.
Larger arguments are packed cycle witnesses. -/
def checkDeletion (k ℓ t s0 : Nat) (tr : CTrie) (sel : List Nat) (u w : Nat) : Bool :=
  if w < ℓ * ℓ then
    let a := w / ℓ
    let b := w % ℓ
    let c := shiftCid ℓ (chordId ℓ t u) a
    sel.contains a && (s0.testBit c ||
      (sel.contains b && (ctrieGet tr (shiftCid ℓ (chordId ℓ t b) a)).testBit c))
  else checkChordWit k ℓ (chordId ℓ t u :: sel.map (chordId ℓ t)) w

def rowMask (ℓ s0 : Nat) (tr : CTrie) (a : Nat) : List Nat → Nat
  | [] => s0
  | c :: cs => ctrieGet tr (shiftCid ℓ c a) ||| rowMask ℓ s0 tr a cs

def excluded (ℓ rows s0 : Nat) (tr : CTrie) (active : List Nat) : List Nat → Nat
  | [] => 0
  | a :: rest =>
    rotateRows ℓ rows a (rowMask ℓ s0 tr a active) ||| excluded ℓ rows s0 tr active rest

def checkExt (k ℓ H : Nat) (tr : CTrie) (anchors active : List Nat) :
    Nat → FastExtTree → Bool
  | seen, .filter blocked _ rest =>
    blocked.all (fun p => checkChordWit k ℓ (p.1 :: active) p.2) &&
    checkExt k ℓ H tr anchors active (seen ||| bitMask (blocked.map Prod.fst)) rest
  | seen, .colorLeaf groups =>
    decide (active.length + groups.length ≤ H) &&
    groups.all (fun g => checkFastGroup k ℓ tr anchors active g) &&
    let full := (1 <<< ((k - 1) * ℓ)) - 1
    ((seen ||| fastGroupsMask groups) &&& full) == full
  | _, _ => false

def checkTree (k ℓ H q t : Nat) (s0Mask : Nat) (f0Trie : CTrie)
    (sel rem : List Nat) : FastAnchorTree → Bool
  | .autoFilter _ _ => false
  | .aFilter blocked remLit rest =>
    blocked.all (fun p => checkDeletion k ℓ t s0Mask f0Trie sel p.1 p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    ((rem.filter fun u => !mask.testBit u) == remLit) &&
    checkTree k ℓ H q t s0Mask f0Trie sel remLit rest
  | .nonCanon refl e =>
    decide (sel.length = q) && decide (e < ℓ) &&
    listLt (dihedralMap ℓ refl e sel) (sortNat sel)
  | .exclude actLit ext =>
    decide (sel.length = q) &&
    (sel.map (chordId ℓ t) == actLit) &&
    checkExt k ℓ H f0Trie sel actLit
      (bitMask actLit ||| excluded ℓ (k - 1) s0Mask f0Trie actLit sel) ext
  | .split take skip =>
    match rem with
    | [] => false
    | u :: rem' =>
      checkTree k ℓ H q t s0Mask f0Trie (u :: sel) rem' take &&
      checkTree k ℓ H q t s0Mask f0Trie sel rem' skip
  | .impossible =>
    decide (sel.length + rem.length < q)

def checkClass (k ℓ H q t : Nat) (cert : FastClassCert) : Bool :=
  checkCache k ℓ t cert.s0Wits cert.f0Entries &&
  let s0Mask := bitMask (cert.s0Wits.map Prod.fst)
  let f0Trie := buildCTrie cert.f0Entries
  let rem0 := (List.range (ℓ - 1)).map (· + 1)
  checkTree k ℓ H q t s0Mask f0Trie [0] rem0 cert.tree

def checkAll (k m H q : Nat) (omitFour : Bool) (certs : List FastClassCert) : Bool :=
  let ℓ := 2 * k + 1 + 2 * m
  let tMin := if omitFour then 3 else 2
  let quotaOk :=
    if omitFour then decide (2 + 2 * ℓ / (m + 3) + (q - 1) * (k - 3) ≤ H)
    else decide (2 + (q - 1) * (k - 2) ≤ H)
  decide (1 ≤ q) && quotaOk &&
  decide (certs.length = k - tMin) &&
  (List.zipWith (fun idx cert => checkClass k ℓ H q (tMin + idx) cert)
    (List.range certs.length) certs).all id

/-- Verify cache entries in batches. Only the first batch needs the two-chord witnesses. -/
theorem joinCache {k ℓ t : Nat} {s : List (Nat × Nat)} {xs ys : List (Nat × List (Nat × Nat))}
    (hx : checkCache k ℓ t s xs = true) (hy : checkCache k ℓ t [] ys = true) :
    checkCache k ℓ t s (xs ++ ys) = true := by
  simp only [checkCache, List.all_append, Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx.1, hx.2, hy.2⟩

/-- Materialize `s0Mask`, `f0Trie`, and `rem0` ONCE as literal normal forms so `checkTree`
never re-evaluates `buildCTrie` or `List.range` under call-by-name kernel reduction! -/
theorem checkClass_of_parts {k ℓ H q t : Nat} {cert : FastClassCert}
    {s0MaskLit : Nat} {f0TrieLit : CTrie} {rem0Lit : List Nat}
    (hcache : checkCache k ℓ t cert.s0Wits cert.f0Entries = true)
    (hs0 : bitMask (cert.s0Wits.map Prod.fst) = s0MaskLit)
    (hf0 : buildCTrie cert.f0Entries = f0TrieLit)
    (hrem0 : (List.range (ℓ - 1)).map (· + 1) = rem0Lit)
    (htree : checkTree k ℓ H q t s0MaskLit f0TrieLit [0] rem0Lit cert.tree = true) :
    checkClass k ℓ H q t cert = true := by
  unfold checkClass
  dsimp only
  rw [hcache, hs0, hf0, hrem0, htree]
  rfl

/-- Factor a binary split without reducing the checks of its children. -/
theorem joinSplit {k ℓ H q t s0 : Nat} {tr : CTrie} {sel rem : List Nat} {u : Nat}
    {yes no : FastAnchorTree}
    (hy : checkTree k ℓ H q t s0 tr (u :: sel) rem yes = true)
    (hn : checkTree k ℓ H q t s0 tr sel rem no = true) :
    checkTree k ℓ H q t s0 tr sel (u :: rem) (.split yes no) = true := by
  simp only [checkTree, hy, hn, Bool.and_self]

theorem joinFilter {k ℓ H q t s0 : Nat} {tr : CTrie} {sel rem lit : List Nat}
    {rest : FastAnchorTree} {bs : List (Nat × Nat)}
    (h : (bs.all (fun p => checkDeletion k ℓ t s0 tr sel p.1 p.2) &&
      ((rem.filter fun u => !(bitMask (bs.map Prod.fst)).testBit u) == lit)) = true)
    (hr : checkTree k ℓ H q t s0 tr sel lit rest = true) :
    checkTree k ℓ H q t s0 tr sel rem (.aFilter bs lit rest) = true := by
  simp only [checkTree, Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2,hr⟩

end OddMidChordV2
