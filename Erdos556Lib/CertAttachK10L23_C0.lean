module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK12L27_C0

public section

open OddMidAttachV3

namespace CertAttachK10L23
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 524304) (.leaf 1048608)) (.node (.leaf 2097216) (.leaf 4194432))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 32769))) (.node (.node (.leaf 65538) (.leaf 131076)) (.node (.leaf 262152) (.leaf 0)))) z3)) z5)

private theorem forb0Lit_eq : buildForb0 23 1 = forb0Lit := by rfl

noncomputable def sub_0 : AttachEnum :=
  (.split 20 (.skipNonCanon false 5) (.split 19 (.skipNonCanon false 20) (.skipNonCanon false 2)))

private theorem sub_0_ok_lit : checkAttachEnum 10 1 6 12 15 58 forb0Lit [] 0 23 2097152 1 1966075 sub_0 = true := by decide +kernel

theorem sub_0_ok : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 2097152 1 1966075 sub_0 = true := by rw [forb0Lit_eq]; exact sub_0_ok_lit

end CertAttachK10L23
