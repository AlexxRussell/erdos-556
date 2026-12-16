module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK9L21_C11

public section

open OddMidAttachFast

namespace CertAttachK8L19
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

noncomputable def sub_0 : AttachEnum :=
  (.split 16 (.skipNonCanon false 5) (.split 15 (.skipNonCanon false 16) (.skipNonCanon false 2)))

theorem sub_0_ok : checkAttachEnum 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 131072 1 122875 sub_0 = true := by decide +kernel

end CertAttachK8L19
