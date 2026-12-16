module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK9L21_C1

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

noncomputable def sub_10 : AttachEnum :=
  (.split 4 (.skipNonCanon false 16) (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 4 (some (.node (.node (.node (.node (.node (.node (.leaf 12306) (.leaf 20529)) (.node (.leaf 33088) (.leaf 67712))) (.node (.node (.leaf 4355) (.leaf 26114)) (.node (.leaf 34052) (.leaf 67592)))) (.node (.node (.node (.leaf 36948) (.leaf 25632)) (.node (.leaf 25184) (.leaf 98440))) (.node (.node (.leaf 65811) (.leaf 17953)) (.node (.leaf 9762) (.leaf 2372))))) (.node (.node (.node (.node (.leaf 6280) (.leaf 0)) z1) z2) z3)) z5)) [(0,1,8624606722),(0,12,11145417218),(1,4,10872754698),(1,12,11141185546),(2,8,11009593874),(3,11,8959659546),(4,12,8992691234),(5,10,8925545002),(5,13,11177361450),(5,14,11210916394),(6,8,8858996274),(6,15,11246043186),(7,16,11279598650),(8,15,11246044226),(9,10,8926596682),(9,14,9059762762),(10,13,9029915730),(11,16,9126871642),(13,14,9060814442)] (.cover [(1,26144),(1,4115),(1,67720),(1,33092)]))) (.skipNonCanon false 16)) (.skipNonCanon true 11)) (.skipNonCanon true 11)))

private theorem sub_10_ok_lit : checkAttachEnum 7 1 4 16 10 40 forb0Lit [] 0 17 1664 3 23 sub_10 = true := by decide +kernel

theorem sub_10_ok : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 1664 3 23 sub_10 = true := by rw [forb0Lit_eq]; exact sub_10_ok_lit

end CertAttachK7L17
