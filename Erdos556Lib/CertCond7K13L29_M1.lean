module

public import Erdos556Lib.OddCond7CertCore
public import Erdos556Lib.CertCond7K13L29_Trie
import Erdos556Lib.CertAttachK10L27_Data

public section

open OddMidCond7

namespace CertCond7K13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 24000000

noncomputable def sub_1 : CondEnum :=
  (.split 25 (.skipNonCanon false 27) (.split 24 (.split 23 (.split 21 (.split 18 (.split 16 (.split 15 (.skipNonCanon false 8) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 6)) (.split 21 (.split 19 (.split 18 (.split 16 (.split 13 (.skipNonCanon false 13) (.skipNonCanon false 13)) (.skipNonCanon false 11)) (.split 16 (.split 14 (.split 13 (.skipNonCanon false 16) (.split 11 (.skipNonCanon false 5) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.split 23 (.split 21 (.split 20 (.split 18 (.split 15 (.split 13 (.skipNonCanon false 16) (.split 12 (.skipNonCanon false 11) (.skipNonCanon false 11))) (.skipNonCanon false 11)) (.skipNonCanon false 9)) (.split 18 (.split 16 (.split 15 (.split 13 (.skipNonCanon false 16) (.skipNonCanon false 14)) (.split 13 (.split 11 (.skipNonCanon false 18) (.split 10 (.skipNonCanon false 13) (.skipNonCanon false 13))) (.skipNonCanon false 13))) (.split 15 (.split 13 (.split 12 (.skipNonCanon false 17) (.split 10 (.skipNonCanon false 8) (.skipNonCanon false 8))) (.skipNonCanon false 8)) (.skipNonCanon false 8))) (.skipNonCanon false 8))) (.split 20 (.split 18 (.split 17 (.split 15 (.split 12 (.skipNonCanon false 14) (.skipNonCanon false 14)) (.skipNonCanon false 12)) (.split 15 (.split 13 (.split 12 (.skipNonCanon false 17) (.split 10 (.skipNonCanon false 16) (.skipNonCanon false 16))) (.split 12 (.split 10 (.skipNonCanon false 19) (.split 9 (.skipNonCanon false 11) (.skipNonCanon false 11))) (.skipNonCanon false 11))) (.skipNonCanon false 11))) (.split 17 (.split 15 (.split 14 (.split 12 (.skipNonCanon false 17) (.skipNonCanon false 15)) (.split 12 (.split 10 (.skipNonCanon false 19) (.split 9 (.skipNonCanon false 14) (.skipNonCanon false 14))) (.skipNonCanon false 14))) (.split 14 (.split 12 (.split 11 (.skipNonCanon false 18) (.split 9 (.skipNonCanon false 17) (.skipNonCanon false 17))) (.split 11 (.split 9 (.skipNonCanon false 20) (.split 8 (.skipNonCanon false 3) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))))

theorem sub_1_ok : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries 67108864 1 62914557 sub_1 = true := by decide +kernel

end CertCond7K13L29
