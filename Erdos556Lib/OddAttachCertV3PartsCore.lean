module

public import Erdos556Lib.OddAttachCertV3Core

public section

namespace OddMidAttachV3

/-- Compose independent branches of an attachment check, including below a pin. -/
theorem joinAttachSplit {k m p b mn mx v total cap chosen cpop avail : Nat}
    {forb : Trie} {pinned : List Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum k m p b mn mx forb pinned total cap
      chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum k m p b mn mx forb pinned total cap
      (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 2 * k + 1 + 2 * m) && avail.testBit v) = true) :
    checkAttachEnum k m p b mn mx forb pinned total cap chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

end OddMidAttachV3
