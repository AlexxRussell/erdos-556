module

public import Erdos556Lib.OddCond7CertCore
public import Erdos556Lib.CertCond7K13L29_Trie
import Erdos556Lib.CertCond7K12L27_Cache

public section

open OddMidCond7

namespace CertCond7K13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 24000000

noncomputable def sub_0 : CondEnum :=
  (.split 26 (.skipNonCanon false 5) (.split 25 (.skipNonCanon false 26) (.skipNonCanon false 2)))

theorem sub_0_ok : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries 134217728 1 125829115 sub_0 = true := by decide +kernel

end CertCond7K13L29
