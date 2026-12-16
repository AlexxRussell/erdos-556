module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK10L23_C1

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

noncomputable def sub_93 : AttachEnum :=
  (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 7 (some (.node (.node (.node (.node (.node (.node (.leaf 385998974) (.leaf 260108533)) (.node (.leaf 533658595) (.leaf 468188609))) (.node (.node (.leaf 503316355) (.leaf 520093447)) (.node (.leaf 528482063) (.leaf 507239710)))) (.node (.node (.node (.leaf 260174588) (.leaf 130082164)) (.node (.leaf 65071864) (.leaf 66180348))) (.node (.node (.leaf 33270270) (.leaf 285169535)) (.node (.leaf 410955775) (.leaf 473784319))))) (.node (.node (.node (.node (.leaf 507165177) (.leaf 527790332)) (.node (.leaf 267051132) (.leaf 131461364))) (.node (.node (.leaf 61602032) (.leaf 123206904)) (.node (.leaf 246316668) (.leaf 492584766)))) (.node (.node (.node (.leaf 448667487) (.leaf 360648687)) (.node (.leaf 183469047) (.leaf 365412862))) (.node (.node (.leaf 193192189) (.leaf 0)) z1)))) z5)) [] (.cover [(1,100663335),(1,12592656),(1,3250304),(1,802880),(1,419561480),(1,256)]))) (.skipNonCanon false 28)) (.skipNonCanon true 21)) (.skipNonCanon true 21)))

private theorem sub_93_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 1836672 6 23 sub_93 = true := by decide +kernel

theorem sub_93_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 1836672 6 23 sub_93 = true := by rw [forb0Lit_eq]; exact sub_93_ok_lit

end CertAttachK13L29
