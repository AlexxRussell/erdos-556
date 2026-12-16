module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C61

public section

open OddMidAttachV3

namespace CertAttachK13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 33554448) (.leaf 67108896)) (.node (.leaf 134217792) (.leaf 268435584))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 8421376))) (.node (.node (.leaf 16842752) (.leaf 33685504)) (.node (.leaf 67371008) (.leaf 134742016)))) (.node (.node (.node (.leaf 269484032) (.leaf 2097153)) (.node (.leaf 4194306) (.leaf 8388612))) (.node (.node (.leaf 16777224) (.leaf 0)) z1)))) z5)

private theorem forb0Lit_eq : buildForb0 29 1 = forb0Lit := by rfl

noncomputable def sub_51 : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.skipNonCanon true 10) (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 7 (some (.node (.node (.node (.node (.node (.node (.leaf 318890046) (.leaf 125890813)) (.node (.leaf 533625283) (.leaf 468680067))) (.node (.node (.leaf 503299843) (.leaf 520085251)) (.node (.leaf 528215814) (.leaf 255459086)))) (.node (.node (.node (.leaf 125891324) (.leaf 62940656)) (.node (.leaf 65063672) (.leaf 32609532))) (.node (.node (.leaf 16460222) (.leaf 276714463)) (.node (.leaf 406628335) (.leaf 471420403))))) (.node (.node (.node (.node (.leaf 506632441) (.leaf 526725244)) (.node (.leaf 264921148) (.leaf 127201532))) (.node (.node (.leaf 53082352) (.leaf 106134776)) (.node (.leaf 212221564) (.leaf 424419134)))) (.node (.node (.node (.leaf 312348639) (.leaf 88016879)) (.node (.leaf 175079926) (.leaf 348635388))) (.node (.node (.leaf 159637629) (.leaf 0)) z1)))) z5)) [] (.cover [(1,268533777),(1,12584480),(1,201719812),(1,3152000),(1,24840),(1,50331714),(1,524288)]))) (.skipNonCanon false 28)) (.skipNonCanon true 10)) (.skipNonCanon true 10))) (.skipNonCanon false 11)) (.skipNonCanon false 11)) (.skipNonCanon false 11))

private theorem sub_51_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 1835008 3 1023 sub_51 = true := by decide +kernel

theorem sub_51_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 1835008 3 1023 sub_51 = true := by rw [forb0Lit_eq]; exact sub_51_ok_lit

end CertAttachK13L29
