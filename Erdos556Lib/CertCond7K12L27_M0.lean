module

public import Erdos556Lib.OddCond7CertCore
public import Erdos556Lib.CertCond7K12L27_Trie
import Erdos556Lib.CertCond7K13L29_M0

public section

open OddMidCond7

namespace CertCond7K12L27
set_option maxRecDepth 2000000
set_option maxHeartbeats 24000000

noncomputable def sub_0 : CondEnum :=
  (.split 24 (.skipNonCanon false 5) (.split 23 (.skipNonCanon false 24) (.skipNonCanon false 2)))

theorem sub_0_ok : checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries 33554432 1 31457275 sub_0 = true := by decide +kernel

end CertCond7K12L27
