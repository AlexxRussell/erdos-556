module

public import Erdos556Lib.OddCond7CertCore

public section

namespace OddMidCond7

/-- Reassemble independently checked mask subtrees without rechecking their leaves. -/
theorem joinCondSplit {k H r v chosen cpop avail : Nat} {yes no : CondEnum}
    {sExtMasks fPureMasks : List Nat} {fExtTries : List OddMidChordFast.CTrie}
    (hno : checkCondEnum k H r sExtMasks fPureMasks fExtTries
      chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkCondEnum k H r sExtMasks fPureMasks fExtTries (chosen ||| (1 <<< v))
      (cpop + 1) (bitDiff avail (gap4Forb (2 * k + 3) v)) yes = true)
    (hv : (decide (v < 2 * k + 3) && avail.testBit v) = true) :
    checkCondEnum k H r sExtMasks fPureMasks fExtTries chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkCondEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

end OddMidCond7
