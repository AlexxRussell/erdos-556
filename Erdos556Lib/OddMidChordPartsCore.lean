module

public import Erdos556Lib.OddMidChordFastCore

public section

/-! Compose kernel checks of disjoint subtrees without reducing the children again. -/

open OddMidChord

namespace OddMidChordFast

variable {k ℓ H q t s0 : Nat} {tr : CTrie} {sel rem lit : List Nat}

theorem joinAnchorSplit {u : Nat} {yes no : FastAnchorTree}
    (hy : checkFastAnchorTree k ℓ H q t s0 tr (u :: sel) rem yes = true)
    (hn : checkFastAnchorTree k ℓ H q t s0 tr sel rem no = true) :
    checkFastAnchorTree k ℓ H q t s0 tr sel (u :: rem) (.split yes no) = true := by
  simp only [checkFastAnchorTree, hy, hn, Bool.and_self]

theorem joinAnchorAuto {rest : FastAnchorTree}
    (hr : checkFastAnchorTree k ℓ H q t s0 tr sel lit rest = true)
    (h : ((rem.filter fun u => !isAutoBlocked ℓ s0 tr sel (sel.map (chordId ℓ t))
      (chordId ℓ t u)) == lit) = true) :
    checkFastAnchorTree k ℓ H q t s0 tr sel rem (.autoFilter lit rest) = true := by
  simp only [checkFastAnchorTree, Bool.and_eq_true]
  exact ⟨h, hr⟩

theorem joinAnchorFilter {bs : List (Nat × Nat)} {rest : FastAnchorTree}
    (hr : checkFastAnchorTree k ℓ H q t s0 tr sel lit rest = true)
    (h : bs.all (fun p => checkChordWit k ℓ (chordId ℓ t p.1 :: sel.map (chordId ℓ t)) p.2) = true)
    (heq : ((rem.filter fun u => !(bitMask (bs.map Prod.fst)).testBit u) == lit) = true) :
    checkFastAnchorTree k ℓ H q t s0 tr sel rem (.aFilter bs lit rest) = true := by
  simp only [checkFastAnchorTree, Bool.and_eq_true]
  exact ⟨h, heq, hr⟩

end OddMidChordFast
