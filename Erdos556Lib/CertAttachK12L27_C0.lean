module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C93

public section

open OddMidAttachV3

namespace CertAttachK12L27
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 8388624) (.leaf 16777248)) (.node (.leaf 33554496) (.leaf 67108992))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 8421376))) (.node (.node (.leaf 16842752) (.leaf 33685504)) (.node (.leaf 67371008) (.leaf 524289)))) (.node (.node (.node (.leaf 1048578) (.leaf 2097156)) (.node (.leaf 4194312) (.leaf 0))) z2))) z5)

private theorem forb0Lit_eq : buildForb0 27 1 = forb0Lit := by rfl

noncomputable def sub_0 : AttachEnum :=
  (.split 24 (.skipNonCanon false 5) (.split 23 (.skipNonCanon false 24) (.skipNonCanon false 2)))

private theorem sub_0_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 33554432 1 31457275 sub_0 = true := by decide +kernel

theorem sub_0_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 33554432 1 31457275 sub_0 = true := by rw [forb0Lit_eq]; exact sub_0_ok_lit

end CertAttachK12L27
