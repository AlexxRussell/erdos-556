module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK8L19_C1

public section

open OddMidAttachFast

namespace CertAttachK7L17
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 8208) (.leaf 16416)) (.node (.leaf 32832) (.leaf 65664))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 513)) (.node (.leaf 1026) (.leaf 2052))))) (.node (.node (.node (.node (.leaf 4104) (.leaf 0)) z1) z2) z3)) z5)

private theorem forb0Lit_eq : buildForb0 17 1 = forb0Lit := by rfl

noncomputable def sub_0 : AttachEnum :=
  (.split 14 (.skipNonCanon false 5) (.split 13 (.skipNonCanon false 14) (.skipNonCanon false 2)))

private theorem sub_0_ok_lit : checkAttachEnum 7 1 4 16 10 40 forb0Lit [] 0 17 32768 1 30715 sub_0 = true := by decide +kernel

theorem sub_0_ok : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 32768 1 30715 sub_0 = true := by rw [forb0Lit_eq]; exact sub_0_ok_lit

end CertAttachK7L17
