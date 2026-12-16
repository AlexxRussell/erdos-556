import OddCond7Cert
import CertCond7K13L29_Trie

open OddMidCond7

namespace CertCond7K13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 24000000

noncomputable def sub_0 : CondEnum :=
  (.split 26 (.skipNonCanon false 5) (.split 25 (.skipNonCanon false 26) (.skipNonCanon false 2)))

theorem sub_0_ok : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries 134217728 1 125829115 sub_0 = true := by decide +kernel

end CertCond7K13L29
