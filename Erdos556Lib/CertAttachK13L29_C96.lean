module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK11L29_Data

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

noncomputable def sub_96 : AttachEnum :=
  (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 7 (some (.node (.node (.node (.node (.node (.node (.leaf 386384378) (.leaf 251912701)) (.node (.leaf 528609786) (.leaf 534642631))) (.node (.node (.leaf 536870791) (.leaf 536870663)) (.node (.leaf 536870415) (.leaf 536870431)))) (.node (.node (.node (.leaf 527957567) (.leaf 520353272)) (.node (.leaf 260172792) (.leaf 130143736))) (.node (.node (.leaf 132361212) (.leaf 66541566)) (.node (.leaf 301903871) (.leaf 419258367))))) (.node (.node (.node (.node (.leaf 477806591) (.leaf 511013875)) (.node (.leaf 535486969) (.leaf 534102264))) (.node (.node (.leaf 262922744) (.leaf 123204080)) (.node (.leaf 246413816) (.leaf 492633340)))) (.node (.node (.node (.leaf 448561151) (.leaf 360595455)) (.node (.leaf 184492031) (.leaf 366970878))) (.node (.node (.leaf 193971197) (.leaf 0)) z1)))) z5)) [] (.cover [(1,147747),(1,25168968),(1,202965136),(1,40116224),(1,36868),(1,268435968)]))) (.skipNonCanon false 28)) (.skipNonCanon true 12)) (.skipNonCanon true 12)) (.skipNonCanon true 12))

private theorem sub_96_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 3673856 7 15 sub_96 = true := by decide +kernel

theorem sub_96_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 3673856 7 15 sub_96 = true := by rw [forb0Lit_eq]; exact sub_96_ok_lit

end CertAttachK13L29
