module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C34

public section

open OddMidAttachV3

namespace CertAttachK13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨4682441205085483958053274175779568502719430806832888600906919990825812101593244901865433377885908352644475025670017856326153994564118655538357677508294627308573929117473158354180359189803206171866852234899318074582114322471438229751770189643167375715197099295533643394180232093639183758330740699959938702259206399185030605163395718204408002026259709372203635844336157669168599501832346180636850826953799207486842979538401159042954033989479772083189208805718560689215424764125187297418553411423127948292431034947947710523306794469865115359312347152⟩

private theorem forb0Lit_eq : buildForb0 29 1 = forb0Lit := by rfl

noncomputable def sub_64 : AttachEnum :=
  (.split 11 (.split 10 (.split 9 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 16725761647790634803432148084311211321065559)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 766248501953835766403416626679588957010109943494213735)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 9 (.split 6 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17840639885814864877133618556238972075284430935)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 6 (.skipNonCanon true 20) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 24132315773656025213994914811777676734951340761940071)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))))) (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 89203184197248365604624009921539463027294295)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730767544257749240685578100280854370381269565527)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 7 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12263636949981210247415191673028873209168477028455)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))))) (.split 9 (.split 7 (.split 6 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1070457749675492252839932424183485900177735767)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 6 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730856747237380288683689343290273174363506278487)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 7 (.split 6 (.skipNonCanon true 20) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 574697908138556622759983257953086229479173830905888871)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 6 (.skipNonCanon true 20) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6178247342311541949798787914122961244286769306124943463)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon false 17)))))))))

private theorem sub_64_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 921600 4 3839 sub_64 = true := by decide +kernel

theorem sub_64_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 921600 4 3839 sub_64 = true := by rw [forb0Lit_eq]; exact sub_64_ok_lit

end CertAttachK13L29
