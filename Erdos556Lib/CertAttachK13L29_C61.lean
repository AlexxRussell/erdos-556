module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertChordK10L25_T5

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

noncomputable def sub_61 : AttachEnum :=
  (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (.pin (.leafUnw 7 (some (.node (.node (.node (.node (.node (.node (.leaf 387420146) (.leaf 252430309)) (.node (.leaf 528860138) (.leaf 524543444))) (.node (.node (.leaf 530839529) (.leaf 332791639)) (.node (.leaf 503316159) (.leaf 520093023)))) (.node (.node (.node (.leaf 526383807) (.leaf 531101047)) (.node (.leaf 525597435) (.leaf 218355169))) (.node (.node (.leaf 126070768) (.leaf 130504696)) (.node (.leaf 335458302) (.leaf 167600127))))) (.node (.node (.node (.node (.leaf 351977471) (.leaf 443908059)) (.node (.leaf 501933029) (.leaf 466993602))) (.node (.node (.leaf 262915553) (.leaf 123192016)) (.node (.leaf 246408680) (.leaf 492696308)))) (.node (.node (.node (.leaf 448593791) (.leaf 360347583)) (.node (.leaf 183844831) (.leaf 366907358))) (.node (.node (.leaf 193939453) (.leaf 0)) z1)))) z5)) [] (.cover [(1,101473),(1,6701184),(1,50856194),(1,402653196),(1,75510288),(1,1048576)]))) (.skipNonCanon false 27)) (.skipNonCanon true 22)) (.split 2 (.split 0 (.pin (.leafUnw 7 (some (.node (.node (.node (.node (.node (.node (.leaf 387354610) (.leaf 252430309)) (.node (.leaf 512082890) (.leaf 524543444))) (.node (.node (.leaf 396489705) (.leaf 290783059)) (.node (.leaf 499121855) (.leaf 517995871)))) (.node (.node (.node (.leaf 525335231) (.leaf 531101047)) (.node (.leaf 257161963) (.leaf 84137441))) (.node (.node (.leaf 126070768) (.leaf 130504696)) (.node (.leaf 335458302) (.leaf 167600127))))) (.node (.node (.node (.node (.leaf 351977438) (.leaf 175472587)) (.node (.leaf 367715301) (.leaf 198558146))) (.node (.node (.leaf 128697569) (.leaf 123191888)) (.node (.leaf 246408616) (.leaf 492696276)))) (.node (.node (.node (.leaf 448593787) (.leaf 360347551)) (.node (.leaf 183844831) (.leaf 365594574))) (.node (.node (.leaf 193283069) (.leaf 0)) z1)))) z5)) [] (.cover [(1,16813153),(1,36847616),(1,134742402),(1,277086724),(1,67186704),(1,4194312)]))) (.skipNonCanon false 27)) (.skipNonCanon true 22))))

private theorem sub_61_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 2628640 6 29 sub_61 = true := by decide +kernel

theorem sub_61_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 2628640 6 29 sub_61 = true := by rw [forb0Lit_eq]; exact sub_61_ok_lit

end CertAttachK13L29
