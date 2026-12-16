module

public import Erdos556Lib.OddCond7CertCore
public import Erdos556Lib.CertCond7K12L27_Trie
import Erdos556Lib.CertAttachK13L29_C96

public section

open OddMidCond7

namespace CertCond7K12L27
set_option maxRecDepth 2000000
set_option maxHeartbeats 24000000

noncomputable def sub_1 : CondEnum :=
  (.split 23 (.skipNonCanon false 25) (.split 22 (.split 21 (.split 19 (.split 16 (.split 14 (.split 13 (.skipNonCanon false 8) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 6)) (.split 19 (.split 17 (.split 16 (.split 14 (.split 11 (.skipNonCanon false 13) (.skipNonCanon false 13)) (.skipNonCanon false 11)) (.split 14 (.split 12 (.split 11 (.skipNonCanon false 16) (.split 9 (.skipNonCanon false 5) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.split 21 (.split 19 (.split 18 (.split 16 (.split 13 (.split 11 (.skipNonCanon false 16) (.split 10 (.skipNonCanon false 11) (.skipNonCanon false 11))) (.skipNonCanon false 11)) (.skipNonCanon false 9)) (.split 16 (.split 14 (.split 13 (.split 11 (.skipNonCanon false 16) (.skipNonCanon false 14)) (.split 11 (.split 9 (.skipNonCanon false 18) (.split 8 (.skipNonCanon false 13) (.skipNonCanon false 13))) (.skipNonCanon false 13))) (.split 13 (.split 11 (.split 10 (.skipNonCanon false 17) (.split 8 (.skipNonCanon false 8) (.skipNonCanon false 8))) (.skipNonCanon false 8)) (.skipNonCanon false 8))) (.skipNonCanon false 8))) (.split 18 (.split 16 (.split 15 (.split 13 (.split 10 (.skipNonCanon false 14) (.skipNonCanon false 14)) (.skipNonCanon false 12)) (.split 13 (.split 11 (.split 10 (.skipNonCanon false 17) (.split 8 (.skipNonCanon false 16) (.skipNonCanon false 16))) (.split 10 (.split 8 (.skipNonCanon false 19) (.split 7 (.skipNonCanon false 11) (.skipNonCanon false 11))) (.skipNonCanon false 11))) (.skipNonCanon false 11))) (.split 15 (.split 13 (.split 12 (.split 10 (.skipNonCanon false 17) (.skipNonCanon false 15)) (.split 10 (.split 8 (.skipNonCanon false 19) (.split 7 (.skipNonCanon false 14) (.skipNonCanon false 14))) (.skipNonCanon false 14))) (.split 12 (.split 10 (.split 9 (.skipNonCanon false 18) (.split 7 (.skipNonCanon false 17) (.skipNonCanon false 17))) (.split 9 (.split 7 (.skipNonCanon false 20) (.split 6 (.skipNonCanon false 3) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))))

theorem sub_1_ok : checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries 16777216 1 15728637 sub_1 = true := by decide +kernel

end CertCond7K12L27
