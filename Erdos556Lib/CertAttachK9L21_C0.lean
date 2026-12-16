module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK8L19_C0

public section

open OddMidAttachFast

namespace CertAttachK9L21
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

noncomputable def sub_0 : AttachEnum :=
  (.split 18 (.skipNonCanon false 5) (.split 17 (.skipNonCanon false 18) (.skipNonCanon false 2)))

theorem sub_0_ok : checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 524288 1 491515 sub_0 = true := by decide +kernel

end CertAttachK9L21
