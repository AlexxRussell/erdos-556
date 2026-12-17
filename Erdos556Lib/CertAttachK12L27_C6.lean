module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertChordK11L25_T4

public section

open OddMidAttachV3

namespace CertAttachK12L27
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨3440119411518087515747380929483087044950299272708886194458564112445317127821814663776751371426502461487929914770949471747288335090591729086061142568017666570187369115890283744624011794457014613269047266779613554351423445104013862480568695394145347566958952440682093435082442525872289778437208666756544185101621321462544873255342323583104258591296094962008887140879641917918314911001556737812099698361342809042974631052860583038467054893750925017597475576915031916816357329160712905224318368817672600208539664⟩

private theorem forb0Lit_eq : buildForb0 27 1 = forb0Lit := by rfl

set_option Elab.async false

private theorem joinPieces {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet forb0Lit v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_6Y : AttachEnum :=
  (.split 11 (.split 10 (.split 8 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1329228669301784345750734901903097927)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22638456850002677343447350589918806087)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1370767044752763650077733827305865287)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 713623910488616420247835912707422803248283735)) (.skipNonCanon false 17)) (.skipNonCanon false 17)) (.skipNonCanon false 17)))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 41539388763611656841455717320949831)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1329228753520392789153114728957476935)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 681078771987331290138656190125643923527)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4)))))) (.split 10 (.split 8 (.split 7 (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 341611594961603579890855268943049064519)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1329228669301784640894980356809687111)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22638456850159233235931145865326493767)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 7 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1020854889275300125833048685677483917383)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1704372196636457846876240539694465095)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 3)))))) (.split 8 (.split 7 (.split 6 (.skipNonCanon true 20) (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5708991792667861330944357079294225686557818967)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 386815731426630389218005810755455352903)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 533186580047026248566463346959445393479)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2152022081983068115393689350364554065520820311)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))))) (.split 7 (.split 6 (.skipNonCanon true 20) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 715017709390322773024578275120737897625944151)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 11150508515588192632858470097064625416241239)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.skipNonCanon true 6))))))

private theorem sub_6Y_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 860160 4 3583 sub_6Y = true := by decide +kernel

private noncomputable def sub_6NY : AttachEnum :=
  (.split 10 (.split 9 (.split 8 (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033189712574696017281217400225863482671191)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 366089033189712574697255825720095313006379073623)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123890925484784768135947090060488109000671255789671)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033551594977005946015033509398857896689751)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383124250615576461937329766000961594389565716749615207)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon false 18))))) (.split 8 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033210980221956427743994590539415227990103)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123902343466313440265146000442718873098294536962151)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6444915894731224515268434912445305882702512215)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 3)))))) (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 182104276666075069260606127396192714823)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033189712574037713651375718131500025118807)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6422615659292906893369823212915924531598590039)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123890931038874210095288964584910641173223767212135)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5575559814038427540007736741115088680976471)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 376793456220737832069862972762496646713513607255)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383124250615576462020406515157234027852627030979903591)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon false 18)))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 12004631659393398857331357706889658439)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033551262588877368624571730108732702457943)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 366089033551305425419560680538502629771591024727)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383124262009884875092923100259782571175248733435592807)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5708991283369741286210272486809496838547374167)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4)))))))

private theorem sub_6NY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 854016 4 1919 sub_6NY = true := by decide +kernel

private noncomputable def sub_6NNYYY_part1 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 548419925922272872788977268183344648685628096599)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))

private theorem sub_6NNYYY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853888 7 7 sub_6NNYYY_part1 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part3 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6422614978726895497566993191146378120493269079)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6422615298407637794160739755447950677687795799)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_6NNYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853768 7 7 sub_6NNYYY_part3 = true := by decide +kernel

private def sub_6NNYYY_part7_trie : Trie := ⟨12146425446121145534832526118468345560378880627050514742987033846410292859904615554678061405022568823897294247939622298790110842675729669099882570596416955618150579352824801316153863810927790821863455341628809810304128120558797726051038389849377073592080005196211886003726460100738962655858836670131042748785940518699258942257291834940377970629319752756174079437238136587016398334443129234616246958128420534788696492299392610696222274040603637938118266244340978740408796072266239105703955155067692490501978232⟩

private noncomputable def sub_6NNYYY_part10 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 8 1 66612 sub_6NNYYY_part10 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 16 1 16777316 sub_6NNYYY_part12 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 32 1 8388800 sub_6NNYYY_part14 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 64 1 4194688 sub_6NNYYY_part16 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 128 1 2359553 sub_6NNYYY_part18 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 2048 1 33567748 sub_6NNYYY_part20 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 8192 1 8441856 sub_6NNYYY_part22 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 4096 1 16794626 sub_6NNYYY_part24 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 16384 1 4292608 sub_6NNYYY_part26 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 32768 1 2424832 sub_6NNYYY_part28 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 8388608 1 56623104 sub_6NNYYY_part30 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 16777216 1 104857600 sub_6NNYYY_part32 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 4194304 1 3211264 sub_6NNYYY_part34 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 2097152 1 1835265 sub_6NNYYY_part36 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part38 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 33554432 1 67896833 sub_6NNYYY_part38 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part40 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874322724715458037535377618009411260065955440291846947919575295785557027934286867632757340898584161975907781441914940551142546243408955255)) (pinCover (nat_lit 311871094985523921754036765407736890825098003162714949858682080677283223150834308894148471935611004151278429253175480315116549912525658031626853564492041981456574631307689135950163084616240660369697289083452721271))) (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874323079622594255496009360569040920584073940514066887186940309355323189536702198994644952560308093317695925521461410819708731703329621879)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350579954843496619099610620004453059821441546764143984875309309101697084947685860609553567925864615461274012609493059175217621774398967304022270661751792368148092039399016311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21630376918632173754461821604325355841224410372288702200415417371441314226697020741863786642563006918112612353956029375048957646206176492155337286947062351223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874322724715458037535377618009411260066084074194310587868195035855086289421816523569275399574638933901362367621456954119646208763387512695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57663042364987854093625237961562755672075583588892498577969340162488291771657591730114187621490195719299875322626018569534184543638007368004730716012691622413212880108386322039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874322724715458037535377618009411260065955440291846947919575295785557027934286867632757340898584161975907781402300859294010377584075933559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874322724715458037535377618009411260065955440291846947919575295785557027934286867632757340898584161975907781441914940551142546243408955255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 1048576 1 68027139 sub_6NNYYY_part40 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part42 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978459449381165866573886081626904455040643823219859352449473333878949293162385984540145309784760639488695026573940689271)) (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497620695366322216343235624877092013929405167288912361381046360116608252716473616062223470510323647236041226229076586736018994797552019790412209793123208082827098546892780407159))) (.split 19 (pinCover (nat_lit 21635383595227723987046503650295338124830043762370893484301448490403187467538717874042101551909110257638684117416890433567200305783442954007895594892451186039)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115318582835892009254842231983852037580980956500644170286648794592810448163584555690220569263439503458267400605288605947527881768905288739467967671965384691491363326016733714698740817858233698167)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978449447370437668048549476580002864598134254506612676477143679451633856852094887441310572673672368014297414344914307447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978459449381165866573886081626904455040643823219859352449473333878949293162385984540145309784760639488695026573940689271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311932737203134545705073108655599922620950138467477912496081127161327470306185596798478457987618390999259880454481818487975718277382569284828365206139791107535113562126315051721178265448553912072295721524328990839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978459449381165866573886081626904455040643823219859352449473333878949293162385984540145309784760639488695026573940689271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913385022101209446507994297831708496242564260039370255149269902764840497606668594517070709874657952861646812550898290385808122011921450034711035100860385861108059344606980318987953658819315575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 67108864 1 919299 sub_6NNYYY_part42 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part46 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015)) (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015)))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (pinCover (nat_lit 115773331797745242360133875930407838337530829629937497237193327613097487493526298653603891858837975838503097166824564021749980161505835553244001501261119957377166938558571071213788327859641321335))) (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624578160159032331763577537857681635146984066451399450129544797491726389917698957435240646543916328458227808568565892471)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055)) (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055))) (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194430459012277810042937191230954590733361829916647070892697132132444825248586353888985462344116143479)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919)) (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919))) (.split 19 (pinCover (nat_lit 21667281137219881772993739883080637280335139072718091175323425008127481374412378994153633587353929486061785060049067039286480293720184296919019722168759027063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194019805083145960151832299068803690641646550320352063102934029530619865250528137040103888880273524087)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807537909562033066975816585694873482591989746093462871352547386934592332305209034103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527)) (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455185079638554306763824746221506470816608869694928670323492565340023432501778036360567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847685646584225113819112438272743785777620474734836183335843179881764481782347369350519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173564660879594496334269733328539775557368930314374529652453856191062919064126839)) (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173564660879594496334269733328539775557368930314374529652453856191062919064126839))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173564660879594496334269733328539775557368930314374529652453856191062919064126839)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222590234979687344312360115316050699694482509314527058594881360233501721396399864960421109963705877879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496768562763202434262925262215132650234544900417459267967970153961152513335146396404828920471491409134679216526726333815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470135177579031468099622628615095040039208605129267628979106240897202697691220443094567071504944661879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_6NNYYY_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 7 3 984832 sub_6NNYYY_part46 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part47 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243365624954651430490507346850375307918537365179577516285835666284970483134752235551474367004466171571511574815285773687)) (pinCover (nat_lit 21667227957409185522782679760909983241243365624954651430490507346850375307918537365179577516285835666284970483134752235551474367004466171571511574815285773687))) (.split 19 (pinCover (nat_lit 21667227957409185522782656348487086085082691344825280526291715529575710834523376625649998806423512555582209533590867092196876912633080813479751050957497107831)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524254505741203922009650567549834671313407379545465668475487332992491219071074107925882429961183324381343356582201491917139259401122192885111)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243345924252166683845951860500178752500666259523713161777421379863946846640711330027808724836662744924144710710593652087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241242399020760471872075109555836521192258870799927455424090026098970055421554986219663205375690905692755507946052538926455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243365624954651430490507346850375307918537365179577516285835666284970483134752235551474367004466171571511574815285773687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243365624954651430490507346850375307918537365179577516285835666284970483134752235551474367004466171571511574815285773687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYY_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 3 2 984832 sub_6NNYYY_part47 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part45 : AttachEnum :=
  (.split 2 sub_6NNYYY_part46 sub_6NNYYY_part47)

private theorem sub_6NNYYY_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 3 2 984836 sub_6NNYYY_part45 = true := by
  unfold sub_6NNYYY_part45
  exact joinAttachSplit sub_6NNYYY_part47_ok_lit sub_6NNYYY_part46_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part48 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015)) (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173564660879594496334269733328539775557368930314374529652453856191062919064126839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668857365915180451927355895908616868691510402376893961738928772486811589435525462404829604033011623148332877324154084275154186586492491770605523995326481783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYY_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 1 1 984836 sub_6NNYYY_part48 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part44 : AttachEnum :=
  (.split 1 sub_6NNYYY_part45 sub_6NNYYY_part48)

private theorem sub_6NNYYY_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 1 1 984838 sub_6NNYYY_part44 = true := by
  unfold sub_6NNYYY_part44
  exact joinAttachSplit sub_6NNYYY_part48_ok_lit sub_6NNYYY_part45_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part49 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660718685991978964561564819850067409808181025380657649856224444358905545258062794786167)) (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660718685991978964561564819850067409808181025380657649856224444358905545258062794786167))) (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660718685991978964561564819850067409808181025380657649856224444358905545258062794786167)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185248878616832098883323519738829929221791151760885190436092495536764773238174893674622593045411578315116182053015229812563772948160487921616247)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965416412525694880766669981021023079841056765986730674343488084177387779225482937765158743681655603717334625215890973054337687595618715895159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185247406745425077843503211124230194210343785558740213182120099256633175310692862080080747176896594800534421634414172457695492409301738185622903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660597295326790945755783007211537566038651333468876942863623248583962188923451022050679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378412045968214960549724575803552689691652743499345622280637345134181774261527083108899177531636691567991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215665469173512683077554555196061054661190203606175561979098230280469227468852699496138650574898222560224077485710703305951698996618659191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822016432445993723270113743895331013024994242553427993775339320200021361324140826418496104540141210959240205492796609636822504384935096288631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYY_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 984838 sub_6NNYYY_part49 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part43 : AttachEnum :=
  (.split 0 sub_6NNYYY_part44 sub_6NNYYY_part49)

private theorem sub_6NNYYY_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 984839 sub_6NNYYY_part43 = true := by
  unfold sub_6NNYYY_part43
  exact joinAttachSplit sub_6NNYYY_part49_ok_lit sub_6NNYYY_part44_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part41 : AttachEnum :=
  (.split 26 sub_6NNYYY_part42 sub_6NNYYY_part43)

private theorem sub_6NNYYY_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 68093703 sub_6NNYYY_part41 = true := by
  unfold sub_6NNYYY_part41
  exact joinAttachSplit sub_6NNYYY_part43_ok_lit sub_6NNYYY_part42_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part39 : AttachEnum :=
  (.split 20 sub_6NNYYY_part40 sub_6NNYYY_part41)

private theorem sub_6NNYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 69142279 sub_6NNYYY_part39 = true := by
  unfold sub_6NNYYY_part39
  exact joinAttachSplit sub_6NNYYY_part41_ok_lit sub_6NNYYY_part40_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part37 : AttachEnum :=
  (.split 25 sub_6NNYYY_part38 sub_6NNYYY_part39)

private theorem sub_6NNYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 102696711 sub_6NNYYY_part37 = true := by
  unfold sub_6NNYYY_part37
  exact joinAttachSplit sub_6NNYYY_part39_ok_lit sub_6NNYYY_part38_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part35 : AttachEnum :=
  (.split 21 sub_6NNYYY_part36 sub_6NNYYY_part37)

private theorem sub_6NNYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 104793863 sub_6NNYYY_part35 = true := by
  unfold sub_6NNYYY_part35
  exact joinAttachSplit sub_6NNYYY_part37_ok_lit sub_6NNYYY_part36_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part33 : AttachEnum :=
  (.split 22 sub_6NNYYY_part34 sub_6NNYYY_part35)

private theorem sub_6NNYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 108988167 sub_6NNYYY_part33 = true := by
  unfold sub_6NNYYY_part33
  exact joinAttachSplit sub_6NNYYY_part35_ok_lit sub_6NNYYY_part34_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part31 : AttachEnum :=
  (.split 24 sub_6NNYYY_part32 sub_6NNYYY_part33)

private theorem sub_6NNYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 125765383 sub_6NNYYY_part31 = true := by
  unfold sub_6NNYYY_part31
  exact joinAttachSplit sub_6NNYYY_part33_ok_lit sub_6NNYYY_part32_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part29 : AttachEnum :=
  (.split 23 sub_6NNYYY_part30 sub_6NNYYY_part31)

private theorem sub_6NNYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134153991 sub_6NNYYY_part29 = true := by
  unfold sub_6NNYYY_part29
  exact joinAttachSplit sub_6NNYYY_part31_ok_lit sub_6NNYYY_part30_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part27 : AttachEnum :=
  (.split 15 sub_6NNYYY_part28 sub_6NNYYY_part29)

private theorem sub_6NNYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134186759 sub_6NNYYY_part27 = true := by
  unfold sub_6NNYYY_part27
  exact joinAttachSplit sub_6NNYYY_part29_ok_lit sub_6NNYYY_part28_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part25 : AttachEnum :=
  (.split 14 sub_6NNYYY_part26 sub_6NNYYY_part27)

private theorem sub_6NNYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134203143 sub_6NNYYY_part25 = true := by
  unfold sub_6NNYYY_part25
  exact joinAttachSplit sub_6NNYYY_part27_ok_lit sub_6NNYYY_part26_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part23 : AttachEnum :=
  (.split 12 sub_6NNYYY_part24 sub_6NNYYY_part25)

private theorem sub_6NNYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134207239 sub_6NNYYY_part23 = true := by
  unfold sub_6NNYYY_part23
  exact joinAttachSplit sub_6NNYYY_part25_ok_lit sub_6NNYYY_part24_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part21 : AttachEnum :=
  (.split 13 sub_6NNYYY_part22 sub_6NNYYY_part23)

private theorem sub_6NNYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134215431 sub_6NNYYY_part21 = true := by
  unfold sub_6NNYYY_part21
  exact joinAttachSplit sub_6NNYYY_part23_ok_lit sub_6NNYYY_part22_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part19 : AttachEnum :=
  (.split 11 sub_6NNYYY_part20 sub_6NNYYY_part21)

private theorem sub_6NNYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217479 sub_6NNYYY_part19 = true := by
  unfold sub_6NNYYY_part19
  exact joinAttachSplit sub_6NNYYY_part21_ok_lit sub_6NNYYY_part20_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part17 : AttachEnum :=
  (.split 7 sub_6NNYYY_part18 sub_6NNYYY_part19)

private theorem sub_6NNYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217607 sub_6NNYYY_part17 = true := by
  unfold sub_6NNYYY_part17
  exact joinAttachSplit sub_6NNYYY_part19_ok_lit sub_6NNYYY_part18_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part15 : AttachEnum :=
  (.split 6 sub_6NNYYY_part16 sub_6NNYYY_part17)

private theorem sub_6NNYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217671 sub_6NNYYY_part15 = true := by
  unfold sub_6NNYYY_part15
  exact joinAttachSplit sub_6NNYYY_part17_ok_lit sub_6NNYYY_part16_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part13 : AttachEnum :=
  (.split 5 sub_6NNYYY_part14 sub_6NNYYY_part15)

private theorem sub_6NNYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217703 sub_6NNYYY_part13 = true := by
  unfold sub_6NNYYY_part13
  exact joinAttachSplit sub_6NNYYY_part15_ok_lit sub_6NNYYY_part14_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part11 : AttachEnum :=
  (.split 4 sub_6NNYYY_part12 sub_6NNYYY_part13)

private theorem sub_6NNYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217719 sub_6NNYYY_part11 = true := by
  unfold sub_6NNYYY_part11
  exact joinAttachSplit sub_6NNYYY_part13_ok_lit sub_6NNYYY_part12_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part9 : AttachEnum :=
  (.split 3 sub_6NNYYY_part10 sub_6NNYYY_part11)

private theorem sub_6NNYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217727 sub_6NNYYY_part9 = true := by
  unfold sub_6NNYYY_part9
  exact joinAttachSplit sub_6NNYYY_part11_ok_lit sub_6NNYYY_part10_ok_lit (by rfl)

private theorem sub_6NNYYY_part7_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYY_part7_trie [853767] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853767 9 0 (.pin (.branch (some sub_6NNYYY_part7_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_6NNYYY_part7 : AttachEnum :=
  (.pin (.branch (some sub_6NNYYY_part7_trie) [] sub_6NNYYY_part9))

private theorem sub_6NNYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853767 9 0 sub_6NNYYY_part7 = true := sub_6NNYYY_part7_branch sub_6NNYYY_part9 sub_6NNYYY_part9_ok_lit

private noncomputable def sub_6NNYYY_part50 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_6NNYYY_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853766 8 0 sub_6NNYYY_part50 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part6 : AttachEnum :=
  (.split 0 sub_6NNYYY_part7 sub_6NNYYY_part50)

private theorem sub_6NNYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853766 8 1 sub_6NNYYY_part6 = true := by
  unfold sub_6NNYYY_part6
  exact joinAttachSplit sub_6NNYYY_part50_ok_lit sub_6NNYYY_part7_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part51 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYYY_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853764 7 1 sub_6NNYYY_part51 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part5 : AttachEnum :=
  (.split 1 sub_6NNYYY_part6 sub_6NNYYY_part51)

private theorem sub_6NNYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853764 7 3 sub_6NNYYY_part5 = true := by
  unfold sub_6NNYYY_part5
  exact joinAttachSplit sub_6NNYYY_part51_ok_lit sub_6NNYYY_part6_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part52 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYYY_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853760 6 3 sub_6NNYYY_part52 = true := by decide +kernel

private noncomputable def sub_6NNYYY_part4 : AttachEnum :=
  (.split 2 sub_6NNYYY_part5 sub_6NNYYY_part52)

private theorem sub_6NNYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853760 6 7 sub_6NNYYY_part4 = true := by
  unfold sub_6NNYYY_part4
  exact joinAttachSplit sub_6NNYYY_part52_ok_lit sub_6NNYYY_part5_ok_lit (by rfl)

private noncomputable def sub_6NNYYY_part2 : AttachEnum :=
  (.split 3 sub_6NNYYY_part3 sub_6NNYYY_part4)

private theorem sub_6NNYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853760 6 15 sub_6NNYYY_part2 = true := by
  unfold sub_6NNYYY_part2
  exact joinAttachSplit sub_6NNYYY_part4_ok_lit sub_6NNYYY_part3_ok_lit (by rfl)

private noncomputable def sub_6NNYYY : AttachEnum :=
  (.split 7 sub_6NNYYY_part1 sub_6NNYYY_part2)

private theorem sub_6NNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853760 6 143 sub_6NNYYY = true := by
  unfold sub_6NNYYY
  exact joinAttachSplit sub_6NNYYY_part2_ok_lit sub_6NNYYY_part1_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part1 : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3448114978367626291041961988295181570438298108842475623)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))

private theorem sub_6NNYYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853632 6 23 sub_6NNYYN_part1 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part3 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_6NNYYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853520 6 14 sub_6NNYYN_part3 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part5 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 4095494243435600945978242926396861597653773605703971623999796545004203621199994009538182158280971490088983895525349720951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 884609449702644965555649117029380793575830195677323241241543040996789019490548515191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 11032049029578830471825256548846739538793468040294117272634269675579441375250398054281365054298393949397735341862848399495992164326144279671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 9490061385789479988761948268520078355815426530983685357493273064317358980787556097042191121982400422778292360321404630980813279611383252087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 884609449702644965555649117029380793575830195677323241241543040996789019490548515191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024454555766049430790304005205249881333919790172249991384847274247302675866564967882335219361531530449841918749321495154063799015004540421847129111935911543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_6NNYYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853512 6 7 sub_6NNYYN_part5 = true := by decide +kernel

private def sub_6NNYYN_part9_trie : Trie := ⟨12146425446121145534832525407069681926874166629651492033236161950376358169956039860608312880008193029309613530741773336053146366488508893724098305037475260699240465742535087979197028696647675109757608960319025369085034029059421598226248370518309471025473653907080010982600970231959029316138449232291286592558223817783588044313788809149307339718967661299255409346474542165166538172571094349750826732952160142159611358157860648700693633898084834362634584120966695175165755619922072566548960903605412947061438584⟩

private noncomputable def sub_6NNYYN_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 8192 1 8443904 sub_6NNYYN_part12 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 16384 1 4296704 sub_6NNYYN_part14 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 32768 1 2425344 sub_6NNYYN_part16 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 32 1 25166040 sub_6NNYYN_part18 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 64 1 12583312 sub_6NNYYN_part20 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 8388608 1 56623104 sub_6NNYYN_part22 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 16777216 1 104861712 sub_6NNYYN_part24 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 16 1 33621004 sub_6NNYYN_part26 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 4096 1 265222 sub_6NNYYN_part28 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 2048 1 34079756 sub_6NNYYN_part30 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 4194304 1 3212416 sub_6NNYYN_part32 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 128 1 2360065 sub_6NNYYN_part34 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 2097152 1 1835777 sub_6NNYYN_part36 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part38 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 33554432 1 67896833 sub_6NNYYN_part38 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 21669807479651311549369644197866538019231097705675139103656500184736143126660236608896707157809728985768000380880140594314047506515283938525867117889511949687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_6NNYYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 8 1 460294 sub_6NNYYN_part40 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part43 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 21675673485127435871592408196486172015300710979515380191216079716053341660702118601911034535689818535680558217391217352828977766630797964938158258600008549751)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891487507155196753638031903533921450658204986767670399526207019619400049547889062703632403416020078201849325895448770116072633182569191531881337006192327044171639))) (.split 19 (pinCover (nat_lit 115202469790486636901614396048090891491062730064901033957803517823563396781619312387304848839098014492334255850659519774941474350322542118836409555261565021999605149718377882045372732537253726071)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961107209016522623037791132949841287039237960401370517822632934040015839769614692363136937905419967477518034070212370876434797148434699311315884673169827814811003811370436215))) (.split 19 (pinCover (nat_lit 115202469790486636892925016066464733972679377741340258277545388906954649665637495632468958781826069683603763290435290993203054544844549538563757637012239816223918222285643612247694510128079374199)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636892673788518074081745622945650934027937427105593099866530324942452835862342013552213162206699725338354549926184174767632427908268413284592520382271004200762948450765684029327223)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21559913926878831786924942227468569357967477062799562836495869914240102473790013807287863077774688302048815853152853502774915209344003238431212446362640123255))) (.split 19 (pinCover (nat_lit 21667176390318764354215687483477716578816369288715900046294626772043590661457187237253091392940405043576181008429268182873199121264735549819156574898251433335)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354192400868426928520205362911833359046917595392273321558663724230413938528698437085737029642782197327645695108087535443359551831488852985207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636892921392970193999872358461957742308497745839752165262948543738414646460906258748215973022509919793057835946891554740300513484229125209553847721609582829292466980176894949918583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667176390318764354215710895900613734978010173039450508908816380332109250513911679625298122270704459914940132032657505341234635375390029042001770353232250231))) (.split 19 (pinCover (nat_lit 21667176390318764354215687483477716578817335892910079604710024563057444777116853802505213485136214610891096069731950924677270207821869291794880085259742938487)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354192400868426928520205362911833359046918014590020226789709751593141733582940410573844120099988420298373238368205816379585779947605305918839)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636892925016066464733972679377741340258277545388906954649665637495632468958781826069683603763290313900328015035739062736900033913867482547904443211229684447837304338175516306638711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215710895900613734977043568845270950493418589318255134732351964915077551971080568579264838480414041648071231813439776979699677911307060599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 114917908991128591316362291675146505880248671339381404960345995712069037292395326467856070369885480570250034573264092761307913440973690526369467230274916449519439332298411146999832387531970774903))) (.split 19 (pinCover (nat_lit 114917908991128591316362291675146505880248671339381404960345995712069037292395168705917198087302697031124633607622881016258100053931367686522829137052979790766014724396414049193067439119118960503)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 264982657080649367453357817628169378200579070285932260368374471500399616778179275874787447423704881751532458818170396604024843278295048019950700776095292770961426802088638777781847870167627554514405399963896973431)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917908991128591316362291675146505876817163689909099827479110976696200945729501942676935717912334485313921049942811733033540929015811847204644566103730530661104252345169231925452594882932705143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612522852789535382844662012622263888914489539706703266192322524795554625831474124533364356874314275753122129782398330906371281372662645607749909608509238311013658860375661227543135188807751379847669851268680988606198448481010452855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917908991128591316362156048371863856106325158513650694432728385212678576567589459881027575349928141526063693726118434245768306496285698140429237991467970350628707523864833944083267294678026103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667123210508068104004627361307062539724595840952460301461709110766484594965242745869541249144477962120449543994691542363362262974726066786729470379223483767))) (.split 19 (pinCover (nat_lit 21667123210508068104004603948884165383563921560823089397262917293491820121568184868749456612009988113096605481971068235783595740177632066379887903686989514103)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667123210508068105476407914873900256231342147989090730130955132655844073999224923836353909130898461299107540862587679458431825038499223458707343730772346231)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884901326494466803799352900628397974153806435926301875239209151011968857814783707327951588474315878941228051779905162732113772642195916042471961106051821749213723831571953684121463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772492115318742419225988221932637403093797792297407554401647015500127496705271660948021417194061801542520496670000830353623139311804586191899338667688903338081498885499878135714810548592904055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822016432445993723270113743895331013024994242553427993775217929534833342518359013779966260770611519047459498500195413861879148050323323553143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917908991128591316362291675146505880248671339381404960345995712069037292395484229794942652468264109375435538905304506357726828016013366216105323496853108272863940200408244806597335944822589303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_6NNYYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 5 2 984834 sub_6NNYYN_part43 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part44 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202469790486636900623412480123242289971138907762433468032339155380358352864235003785044685628373699950360997831532187279047138613911051347426187187995061613437085522430294641771332891023837047))) (.split 19 (pinCover (nat_lit 115202469790486636900497813123615174177324586400243778903392383709970859324655091566871690550044520478063156185184265910899550389540368459121663971543061287998425364451232176306389368151225730935)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 311859537089317762065032418377160474950413554023231095188712196089809317996346067623120674336911324868417622260024923680865878759175523792098777018464731191972236986383698890044635393249173686965322085240149182583)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265638809610545377437162331298908533698853883834590161097980196273945251264306259346070183908927898173185402902371693866609108210031305520406259785292920951841602002243740180303678492673224529495171651720428193911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636900623412480123242289965945572967780953570846249267736016792617910854030306102608299404367314028666329388110117638074445514948195044102534069831230704349992820006885550688634743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265638809610545377437162331298908533698853883834590161094480026890272965683450623426694740331205751206681637074586927015828215048468160913542607547901691178626497265843540860814512271364938516548874636990423828599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114922364567529901071928616874805578082802261171366045108856288298244448244955386580309126883800950068733311438709737645625108655644317420653253239574629920694895649983990766049460269619130468215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265638157627963328672772082783394311957442074555511950259413246239980068346586863370058269248122183138093294857708694088940180190865793487829919195481108369548621001358083105767760474316403005029720156937961670775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 4 1 984834 sub_6NNYYN_part44 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part42 : AttachEnum :=
  (.split 0 sub_6NNYYN_part43 sub_6NNYYN_part44)

private theorem sub_6NNYYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 4 1 984835 sub_6NNYYN_part42 = true := by
  unfold sub_6NNYYN_part42
  exact joinAttachSplit sub_6NNYYN_part44_ok_lit sub_6NNYYN_part43_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part46 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667176390318764354215710895900613734978010173039450508908816380332109250513911679625298122270704459914940132032657505341234635375390029042001770353232250231))) (.split 19 (pinCover (nat_lit 21667176390318764354215687483477716578817335892910079604710024563057444777116853802505213485136214610891096070009034198761468112578296028635160203660998280567)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215710895900613734978010173039450508628993534549993079570761632595350038679500932521886683480478008675817809353470235701423314225383671159)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215710895900613734977043568845270950493418589318255134854245114373176030074894892600025070452891489452965644061829550225998141590485402999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215710895900613734978010173039450508908816380332109250513911679625298122270704459914940132032657505341234635375390029042001770353232250231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203061529731020083389001448232769047305809686317727919455925462574964394956996512231268667137954360227168291825792425473870241816952993574000661795679709278817470349429362939179833245033367415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668858184275319420164087368131567464510471121760399865075786027913090241307476050528747387331015929036626132930464423889657565382388420144670940468683539831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636900623412480123242289971138907762433468032339155380358352864232827533894326666248345224064999396242489474259928473767265500164937691298704654911121542963205024309453076537870199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 65536 1 919299 sub_6NNYYN_part46 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part49 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 115202469790486636892921392970193999872358461957742308497748023162961987467375462053753620443614370481045282344824442369552241982369285627882842307018434726767785333194574062677716014016771458935)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 135252849332155418889388946229889671441301767113892921221814485420497266039802043138377645815660505324479722038981193993507424980898474280915073861379476205191740339018558185186674770228291372919))) (.split 26 (pinCover (nat_lit 116913385022101209446507994297831708496242452966257141088752960765343204261140837125485500375551513666593820044883568011878418110700618962546736241829215444908764305825535588342461914119392003959)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 311871837108783607441191906552576008378489173370705278332314726853060112986127400694069781888545816645259647351728616858211316280179084652361019114007206700838536714866178173955500857671381960575134894148472604791))) (.split 26 (pinCover (nat_lit 265638809610545377457198677383942625413470462737709642204006600686030386579581257191134210081208805935223720316498208829458805784123509366353426907220984879816048150373004545768964948127895982430964079416931715191)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 50629909926760137898319493330035744711554833129327602366958197002944409285062949917716566939134271063039593088447840835053361217155482663846169700936543880802242284012770100855)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 719127495367920579104617933202714074813537352182928538400501946251692606600176553777047904612334701505313147680359918899393487307207004630346350121808055078833859539671979615839791912871505752911097007954185785734923885067510548855))) (.split 26 (pinCover (nat_lit 115202469790486636893589958050103045206730497329935919524350477192950528045522723576103115896715567977103594460744832102738916810040452487699576776890088962516971023161819066180873700978738792311)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252849332155418890305117648928640361307713816229165200928699261439854551623572179463268027665906229684724442626256893005609943632742093340315090440892691069094175265952073051360251345319954295)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656573232311005066136817381327558117019710966639641775678340926063482578809444870646010658352264753739674620406351272221953404778665118089657352175266533081281146848531383927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115211455999460259821396998972708895207757224364208582064807416867233382693982702353494880021990218205532265748318256562563669509330644997908429899536014286156681048366696557458131303585266861943))) (.split 26 (pinCover (nat_lit 116913385022101209446507994297831708496242452966257141088752937702276688564202825150225588474576382505618438548310548614050870903028640555826267640280961665993527712886279824126630685099686954871)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656433890542101111339821783701753717089871516806016279443369731882840339187124953520453879095774328729557496300787979328292204731178676676736245926116780402785358020907042423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891819154539736525204559041682750349262856803129710089888986681256808797198241745108764093349284822719685038595094399264602201547775211168007543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433890542101111339821783701753717089871516806016278800349574216261942619077205166936494810006212008411661508763943899457537622642298817425325490566246685942681970534450807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 719127495367920579101349611321145634726689597925328416430795879818579866147510287088957442105200611206309498004021306191218140035350868102469819603522592365153999551267754276120982446216068534759659246941061296697026210761144863095))) (.split 26 (pinCover (nat_lit 116913385022101209446507994297831708496242452966257141088752960765343204261140837125485500375551513666593820044883568011878418110700618962546736241829215444908764305825535588342461914119392003959)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465370172865911177136995381329939112452623092859007218655652665614494748437539796465885753066286719821305011396183842210758192621824693699959)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465393431705094052258517273803438442163883467859293007038946858174757518380014710768877277784494735966377719771162615053767760670152071513463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656573232311005066136817381327558117019710966639641775678340926063482578809444870646010658352264753739674620406351272221953404778665118089657352175266533081281146848531383927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817660164986710291575017845979610117922635261530496608762859977054215008327632752656686141117023334808328099216222185396985189946397945955703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 611008407392284884321018844287304204878006074064820575270309274319780132392443611435792522401309906581898966333580540384570988901355632061474578871621612641241500465811354533445088019830902698109595209239775018547058981020630059383))) (.split 26 (pinCover (nat_lit 311933479326394231391943701926856225283759917438082281129581677031377443835933949726457504434205218047633561426272528898578350506270911990352288117890802547099441723984832813916245100249289376453694465180508883063)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955536350734389006934065477416626238696101124665086913372693304570572952071668071124318772333305383123104353246467701241769728968682146147123867543819233927001162226164939732092791)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955528440037580082710548834885068586703421623096592685203770165869807806142198561754112400914841530056148753424296656338577557091521215535344020181429703597068516036648418448836471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719127495367920579143606060977791598628045249134958946253666911427319411277866785323394445719682999432408880060343774638191193409155471951708475517029106403656193624274709185259654660660277748174937798159521893697329899691911481719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955536350734389006934068903905477428265095412348469846669603956443971752862328352897246815055432768978143236584886823975088817426319315479261159070289359908477876263433987553429367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933479326394231412474729507646867794222297813236646874138815359716332395837394508213184542125275609429182037194310919353428090267783027121965372960741702709890974339023967533407559030715564210015025543598639223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_6NNYYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 3 2 69076736 sub_6NNYYN_part49 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part50 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 311871837108783607441192189304948760370118611742295654121543654861937299729313805255967824660803397349399727755858486224028269782546054279089049134276858954021196694041561274968694916703534464750079942811899725943))) (.split 26 (pinCover (nat_lit 116922326972541988943268300245251298882884981697262892121118091043522835366183725771206824020858901294927671271586484598141970070266560025678800728768139631198042140552269211220677958183773341559)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465370172865911177136995381329939112452623092859007218655652665614494748437539796465885753066286719821305011396183842210758192621824693699959)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465393431705094052258517273803438442163883467859293007038946858174757518380014710768877277784494735966377719771162615053767760670152071513463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656573232311005066136817381327558117019710966639641775678340926063482578809444870646010658352264753739674620406351272221953404778665118089657352175266533081281146848531383927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817660164986710291575017845979610117922635132896594145122911592607742066641669915788433473978262907871106964981004802464221969284026581845367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465370172865911177136995381329939112452623092859007218655652665614494748437539796465885753066286719821305011396183842210758192621824693699959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955536350734389006934065477416626238696101124665086913372693304570572952071668071124318772333305383123104353246467701241769728968682146147123867543819233927001162226164939732092791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 1 1 69076736 sub_6NNYYN_part50 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part48 : AttachEnum :=
  (.split 1 sub_6NNYYN_part49 sub_6NNYYN_part50)

private theorem sub_6NNYYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 1 1 69076738 sub_6NNYYN_part48 = true := by
  unfold sub_6NNYYN_part48
  exact joinAttachSplit sub_6NNYYN_part50_ok_lit sub_6NNYYN_part49_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part51 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49837442008279518648284077128202895612022152783648564026808948713660337189679695825521908628364189066383572429258740013067940915422558404900198937460552216218985470399435834999))) (.split 26 (pinCover (nat_lit 265638809610545377455488145038625793891448659051979019344507739535130158619186307266514070785451066147717335005938656396721906490922554879067852206246314214405748762628109546163841973961156780492345707517378103415)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465370172865911177136995381329939112452623092859007218655652665614494748437539796465885753066286719821305011396183842210758192621824693699959)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815274385972249396828179662848134090393090849357414739498597519601537898393736054881601497034032926329162997356453227086002630151083662713099289401735834407995255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656573232311005066136817381327558117019710966639641775678340926063482578809444870646010658352264753739674620406351272221953404778665118089657352175266533081281146848531383927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817660164986710291575017845979610117922635132896594145122911592607742066641669915788433473978262907871106964981044416545479101452685914867063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656573232311005069562352705983828657015222197650750272047272804997728176632426364701670606123247453647911511491896046939143193043248371454189577314422787477449265457145251447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955536350734389006934065477416626238696101124665086913372693304570572952071668071124318772333305383123104353246467701241769728968682146147123867543819233927001162226164939732092791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25438233651610671465370172865911177136995381329939112452623092859007218655652665614494748437539796465885753066286719821305011396183842210758192621824693699959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 69076738 sub_6NNYYN_part51 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part47 : AttachEnum :=
  (.split 0 sub_6NNYYN_part48 sub_6NNYYN_part51)

private theorem sub_6NNYYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 69076739 sub_6NNYYN_part47 = true := by
  unfold sub_6NNYYN_part47
  exact joinAttachSplit sub_6NNYYN_part51_ok_lit sub_6NNYYN_part48_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part45 : AttachEnum :=
  (.split 16 sub_6NNYYN_part46 sub_6NNYYN_part47)

private theorem sub_6NNYYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 69142275 sub_6NNYYN_part45 = true := by
  unfold sub_6NNYYN_part45
  exact joinAttachSplit sub_6NNYYN_part47_ok_lit sub_6NNYYN_part46_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part41 : AttachEnum :=
  (.split 2 sub_6NNYYN_part42 sub_6NNYYN_part45)

private theorem sub_6NNYYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 69142279 sub_6NNYYN_part41 = true := by
  unfold sub_6NNYYN_part41
  exact joinAttachSplit sub_6NNYYN_part45_ok_lit sub_6NNYYN_part42_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part39 : AttachEnum :=
  (.split 3 sub_6NNYYN_part40 sub_6NNYYN_part41)

private theorem sub_6NNYYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 69142287 sub_6NNYYN_part39 = true := by
  unfold sub_6NNYYN_part39
  exact joinAttachSplit sub_6NNYYN_part41_ok_lit sub_6NNYYN_part40_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part37 : AttachEnum :=
  (.split 25 sub_6NNYYN_part38 sub_6NNYYN_part39)

private theorem sub_6NNYYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 102696719 sub_6NNYYN_part37 = true := by
  unfold sub_6NNYYN_part37
  exact joinAttachSplit sub_6NNYYN_part39_ok_lit sub_6NNYYN_part38_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part35 : AttachEnum :=
  (.split 21 sub_6NNYYN_part36 sub_6NNYYN_part37)

private theorem sub_6NNYYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 104793871 sub_6NNYYN_part35 = true := by
  unfold sub_6NNYYN_part35
  exact joinAttachSplit sub_6NNYYN_part37_ok_lit sub_6NNYYN_part36_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part33 : AttachEnum :=
  (.split 7 sub_6NNYYN_part34 sub_6NNYYN_part35)

private theorem sub_6NNYYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 104793999 sub_6NNYYN_part33 = true := by
  unfold sub_6NNYYN_part33
  exact joinAttachSplit sub_6NNYYN_part35_ok_lit sub_6NNYYN_part34_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part31 : AttachEnum :=
  (.split 22 sub_6NNYYN_part32 sub_6NNYYN_part33)

private theorem sub_6NNYYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 108988303 sub_6NNYYN_part31 = true := by
  unfold sub_6NNYYN_part31
  exact joinAttachSplit sub_6NNYYN_part33_ok_lit sub_6NNYYN_part32_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part29 : AttachEnum :=
  (.split 11 sub_6NNYYN_part30 sub_6NNYYN_part31)

private theorem sub_6NNYYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 108990351 sub_6NNYYN_part29 = true := by
  unfold sub_6NNYYN_part29
  exact joinAttachSplit sub_6NNYYN_part31_ok_lit sub_6NNYYN_part30_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part27 : AttachEnum :=
  (.split 12 sub_6NNYYN_part28 sub_6NNYYN_part29)

private theorem sub_6NNYYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 108994447 sub_6NNYYN_part27 = true := by
  unfold sub_6NNYYN_part27
  exact joinAttachSplit sub_6NNYYN_part29_ok_lit sub_6NNYYN_part28_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part25 : AttachEnum :=
  (.split 4 sub_6NNYYN_part26 sub_6NNYYN_part27)

private theorem sub_6NNYYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 108994463 sub_6NNYYN_part25 = true := by
  unfold sub_6NNYYN_part25
  exact joinAttachSplit sub_6NNYYN_part27_ok_lit sub_6NNYYN_part26_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part23 : AttachEnum :=
  (.split 24 sub_6NNYYN_part24 sub_6NNYYN_part25)

private theorem sub_6NNYYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 125771679 sub_6NNYYN_part23 = true := by
  unfold sub_6NNYYN_part23
  exact joinAttachSplit sub_6NNYYN_part25_ok_lit sub_6NNYYN_part24_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part21 : AttachEnum :=
  (.split 23 sub_6NNYYN_part22 sub_6NNYYN_part23)

private theorem sub_6NNYYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134160287 sub_6NNYYN_part21 = true := by
  unfold sub_6NNYYN_part21
  exact joinAttachSplit sub_6NNYYN_part23_ok_lit sub_6NNYYN_part22_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part19 : AttachEnum :=
  (.split 6 sub_6NNYYN_part20 sub_6NNYYN_part21)

private theorem sub_6NNYYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134160351 sub_6NNYYN_part19 = true := by
  unfold sub_6NNYYN_part19
  exact joinAttachSplit sub_6NNYYN_part21_ok_lit sub_6NNYYN_part20_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part17 : AttachEnum :=
  (.split 5 sub_6NNYYN_part18 sub_6NNYYN_part19)

private theorem sub_6NNYYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134160383 sub_6NNYYN_part17 = true := by
  unfold sub_6NNYYN_part17
  exact joinAttachSplit sub_6NNYYN_part19_ok_lit sub_6NNYYN_part18_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part15 : AttachEnum :=
  (.split 15 sub_6NNYYN_part16 sub_6NNYYN_part17)

private theorem sub_6NNYYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134193151 sub_6NNYYN_part15 = true := by
  unfold sub_6NNYYN_part15
  exact joinAttachSplit sub_6NNYYN_part17_ok_lit sub_6NNYYN_part16_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part13 : AttachEnum :=
  (.split 14 sub_6NNYYN_part14 sub_6NNYYN_part15)

private theorem sub_6NNYYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134209535 sub_6NNYYN_part13 = true := by
  unfold sub_6NNYYN_part13
  exact joinAttachSplit sub_6NNYYN_part15_ok_lit sub_6NNYYN_part14_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part11 : AttachEnum :=
  (.split 13 sub_6NNYYN_part12 sub_6NNYYN_part13)

private theorem sub_6NNYYN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134217727 sub_6NNYYN_part11 = true := by
  unfold sub_6NNYYN_part11
  exact joinAttachSplit sub_6NNYYN_part13_ok_lit sub_6NNYYN_part12_ok_lit (by rfl)

private theorem sub_6NNYYN_part9_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_6NNYYN_part9_trie [853511] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853511 8 0 (.pin (.branch (some sub_6NNYYN_part9_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_6NNYYN_part9 : AttachEnum :=
  (.pin (.branch (some sub_6NNYYN_part9_trie) [] sub_6NNYYN_part11))

private theorem sub_6NNYYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853511 8 0 sub_6NNYYN_part9 = true := sub_6NNYYN_part9_branch sub_6NNYYN_part11 sub_6NNYYN_part11_ok_lit

private noncomputable def sub_6NNYYN_part52 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_6NNYYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853510 7 0 sub_6NNYYN_part52 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part8 : AttachEnum :=
  (.split 0 sub_6NNYYN_part9 sub_6NNYYN_part52)

private theorem sub_6NNYYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853510 7 1 sub_6NNYYN_part8 = true := by
  unfold sub_6NNYYN_part8
  exact joinAttachSplit sub_6NNYYN_part52_ok_lit sub_6NNYYN_part9_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part53 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853508 6 1 sub_6NNYYN_part53 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part7 : AttachEnum :=
  (.split 1 sub_6NNYYN_part8 sub_6NNYYN_part53)

private theorem sub_6NNYYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853508 6 3 sub_6NNYYN_part7 = true := by
  unfold sub_6NNYYN_part7
  exact joinAttachSplit sub_6NNYYN_part53_ok_lit sub_6NNYYN_part8_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part54 : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_6NNYYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 3 sub_6NNYYN_part54 = true := by decide +kernel

private noncomputable def sub_6NNYYN_part6 : AttachEnum :=
  (.split 2 sub_6NNYYN_part7 sub_6NNYYN_part54)

private theorem sub_6NNYYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 7 sub_6NNYYN_part6 = true := by
  unfold sub_6NNYYN_part6
  exact joinAttachSplit sub_6NNYYN_part54_ok_lit sub_6NNYYN_part7_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part4 : AttachEnum :=
  (.split 3 sub_6NNYYN_part5 sub_6NNYYN_part6)

private theorem sub_6NNYYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 15 sub_6NNYYN_part4 = true := by
  unfold sub_6NNYYN_part4
  exact joinAttachSplit sub_6NNYYN_part6_ok_lit sub_6NNYYN_part5_ok_lit (by rfl)

private noncomputable def sub_6NNYYN_part2 : AttachEnum :=
  (.split 4 sub_6NNYYN_part3 sub_6NNYYN_part4)

private theorem sub_6NNYYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 31 sub_6NNYYN_part2 = true := by
  unfold sub_6NNYYN_part2
  exact joinAttachSplit sub_6NNYYN_part4_ok_lit sub_6NNYYN_part3_ok_lit (by rfl)

private noncomputable def sub_6NNYYN : AttachEnum :=
  (.split 7 sub_6NNYYN_part1 sub_6NNYYN_part2)

private theorem sub_6NNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 159 sub_6NNYYN = true := by
  unfold sub_6NNYYN
  exact joinAttachSplit sub_6NNYYN_part2_ok_lit sub_6NNYYN_part1_ok_lit (by rfl)

private noncomputable def sub_6NNYY : AttachEnum :=
  (.split 8 sub_6NNYYY sub_6NNYYN)

private theorem sub_6NNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853504 5 415 sub_6NNYY = true := by
  unfold sub_6NNYY
  exact joinPieces sub_6NNYYN_ok_lit sub_6NNYYY_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part2 : AttachEnum :=
  (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 548419925947520416246291049734843457884284977239)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))

private theorem sub_6NNYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853376 6 39 sub_6NNYN_part2 = true := by decide +kernel

private noncomputable def sub_6NNYN_part4 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853280 6 13 sub_6NNYN_part4 = true := by decide +kernel

private noncomputable def sub_6NNYN_part6 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17840596499109522761903894394091750845550952535)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 196159429431362074695100302668173686817301585019055112295)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_6NNYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853256 6 7 sub_6NNYN_part6 = true := by decide +kernel

private def sub_6NNYN_part10_trie : Trie := ⟨12146425446121145534832526118468345560378878158890589575849663140370888286910963930881257978037126469276357760740516375362577884140056114849673829555386150401329153022627670584993709982252152689796031277312369950420784109730791006609012934501328089585564806420783350440441751152620716591338577997898669897984589820193015602762761541803789594242264210735953102547856641797659099218095143550180182249292004657074918143114805697541119445220039743218220115222473832694551000734186224503080567359506101654758946936⟩

private noncomputable def sub_6NNYN_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 8 1 66612 sub_6NNYN_part13 = true := by decide +kernel

private noncomputable def sub_6NNYN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 16 1 16810084 sub_6NNYN_part15 = true := by decide +kernel

private noncomputable def sub_6NNYN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 32 1 8405184 sub_6NNYN_part17 = true := by decide +kernel

private noncomputable def sub_6NNYN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 64 1 4202880 sub_6NNYN_part19 = true := by decide +kernel

private noncomputable def sub_6NNYN_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 128 1 2359553 sub_6NNYN_part21 = true := by decide +kernel

private noncomputable def sub_6NNYN_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 8192 1 8443904 sub_6NNYN_part23 = true := by decide +kernel

private noncomputable def sub_6NNYN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 32768 1 2441216 sub_6NNYN_part25 = true := by decide +kernel

private noncomputable def sub_6NNYN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 16384 1 4395008 sub_6NNYN_part27 = true := by decide +kernel

private noncomputable def sub_6NNYN_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 8388608 1 56623104 sub_6NNYN_part29 = true := by decide +kernel

private noncomputable def sub_6NNYN_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 2048 1 34608132 sub_6NNYN_part31 = true := by decide +kernel

private noncomputable def sub_6NNYN_part33 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 4096 1 17302530 sub_6NNYN_part33 = true := by decide +kernel

private noncomputable def sub_6NNYN_part35 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 16777216 1 104858624 sub_6NNYN_part35 = true := by decide +kernel

private noncomputable def sub_6NNYN_part37 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 4194304 1 3211520 sub_6NNYN_part37 = true := by decide +kernel

private noncomputable def sub_6NNYN_part39 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 2097152 1 1836289 sub_6NNYN_part39 = true := by decide +kernel

private noncomputable def sub_6NNYN_part41 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 33554432 1 67896833 sub_6NNYN_part41 = true := by decide +kernel

private noncomputable def sub_6NNYN_part43 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 311871094985523921754036765407736890825098003162714949858682080677283223150834308894148471935611004151278429253175480315116549912525654326336537076446696725731719873318411223817133268818211204386900434304668076151))) (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874323079622594255496009360569040920584073940514066887186940309355323189536702198994644952560308093317695925521461410819708731703329621879)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350579954843496619099610620004453059821441546764143984875309309101697084947685860609553567925864615461274012609493059175217621774398967304022270661751792368148092039399016311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 49876253404485240421191165547680410219671886240606520069875318754258232565160885301607329766825885333653338956112552238764263213552667621653233841253527041245312766159566866039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25443201047332792830055893242376858807278905076213976850002059025158240510017225422778125030720468384779597702747863679420862028800585848271696367425837139319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57663042364987854093625237961562755672075583588892498577969340162488291771657591730114187621490195719299875322626018569534184543638007368004730716012691622413212880108386322039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955536350734152903938131276013387975267481874322724715458037535377618009411260065955440291846947919575295785557027934286867632757340898584161975907781402300859294010377584075933559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668186274428589667570005970451797275298463908994458114366721661014427718535711143944201145608099858532363589602637424597273817981120328955074924357432209556134457505460848247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 1048576 1 68027139 sub_6NNYN_part43 = true := by decide +kernel

private noncomputable def sub_6NNYN_part45 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497620695366322216343235624877092013929405167288912361381046350114597524517948279457176568919759750504791029087701085534960695813871175843040526617518434090164656630130526980471))) (.split 19 (pinCover (nat_lit 21635383595227723987046503650295338124830043762370893484301444152722483172951982722786754622068807542722491350652357988691789888475382466372562449783384507767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1658518908368901586448965702305069357183138557619316523014293966733794289276856442506061786784425424488338438291999958960039373433598902260964136817821233566383872370144492137267204391677823862511206055226045168811673536326365709128024960961862503031)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978449447370437668048549476580002864476747091969662211073972132820650309481542037168462134179986646826253109811687262583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978775759668394273557646696390521242214907337919668844188695103442074106740130623852881477699571093580962414210631928183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135279260537995362674350755614709162803830180757787863742542798588610889270553065354497973374905751166898225846189761353065497316651008595076380674202158658987234839704721227339475102791764084599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978449447370437668048549476580002864476747091969662211073972132820650309481542037168462134179986646826253109811687262583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913385022101209446507994297831708496242564260039370255149269902764840497606658592506342511349321347814745221987001559135610980636420248976412051420016438489424883739832987656546036896565888887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 67108864 1 919299 sub_6NNYN_part45 = true := by decide +kernel

private noncomputable def sub_6NNYN_part48 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470143721396804849375932261717689659592638360271046625766118959295769436305128883659957918690782020983)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360133875930407838337530829629937497237193327613097487493526298653603891858837975838503097166824564021749980161505835553244001501261119957377166938558571071213788327859641321335))) (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624578160159032331763577537857681635146984066451399450129544797491726389917698957435240646543916328458227808568565892471)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201021192878814199967962390679553095062367793726272354730366893516162169382932496419027084342972975937422875556799324641129634927320515711775447053992493088573047))) (.split 19 (pinCover (nat_lit 21667281137219881772994486896188272320478260630891019123181408446688204271222386858340159106625796474650156721722305415552489810560140722857212210480420029815)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194430459012277810042937191230954590733361829916647070892697132132444825248586353888985462344116143479)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017639912708927468768952458257505355987792011957741721946434669830437119455961720781817454517514585486104440075622242383819052272311675177951237613142555035255))) (.split 19 (pinCover (nat_lit 21667281137219881772993739883080637280335139072718091175323425008127481374412378994153633587353929486061785060049067039286480293720184296919019722168759027063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194019805083145960151832299068803690641646550320352063102934029530619865250528137040103888880273524087)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847805640771971527139703649847373790370112251582868293802926838744619511289470763730295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491006297736498657660969385443439998976143235135138802649969802888334315765592440629218472872441513367140876224016825344908432440246402090359))) (.split 19 (pinCover (nat_lit 21613649905499915491005933962234789010059808755499039403561344274594513342835140521413339127276856531136730027799432504028229846289947208759808478836895581559)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 116628789413552528645682423348460951522279508497356506697719898713802456878080689162291275128883531879729048986370101006550961748380643183707921986678596681172936974759725396950821989054832445303)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006661510762526311233567274299652782513732811567764990066705556271398038244938422785039800768204069731671578074619212820479017039961326967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006661510762526311878962131380958548725125995683091957104465255255292403908024727300215717083594230253522601743703481057056401655908599159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173767300127742163038433559323075605696219555485636220171856083675887619303081335))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173767300127742163038433559323075605696219555485636220171856083675887619303081335)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496760256339156891293059130065803408047438055688964107631481139337354322198939129780512028811618064864335967850157114743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496768562763202434262925262215132650234544900417459267967970153961152513335146396404828920471491409134679216526726333815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 9373426473153650393408994682325612981165583001641552587203801823348325651370935260371734636695900600461406025390554781077080034526854448247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961226114631475761464256672790731814184354167854139487982497181920255242733728645301943679425682232440953375601018988867056201949150143987433208761501502387328820083518670455))) (.split 19 (pinCover (nat_lit 21667227957409185522782656348487086085082691344825280526291715529575710834523374744480861548618603310927027302602551616611461973574073625573142109900051121527)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524254505741203922009650567549834671313407379545465668475487332992491219071074107925882429961183324381343356582201491917139259401122192885111)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243345924252166683845951860500178752498769121933207234505254641542863734160973166802639656410954102609063667876148348279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241242399020760471872075109555836521192258870799927455424090026098970055421554986219663205375690905692755507946052538926455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 10845258215016628948909162572203657685691296990665852186550898432813958902785837704586888284303004688995725651001408534604202487687257588855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241243365624954651430490507346850375307918535484010440258480926421629788252146436759966059427945458983664902633757839787383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_6NNYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 3 2 984836 sub_6NNYN_part48 = true := by decide +kernel

private noncomputable def sub_6NNYN_part49 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470143721396804849375932261717689659592638360271046625766118959295769436305128883659957918690782020983))) (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470143721396804849375932261717689659592638360271046625766118959295769436305128883659957918690782020983)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496760256339156891293059130065803408047438055688964107631481139337354322198939129780512028811618064864335967850157114743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006661510762526311878962131380958548725125995683091957104465255255292403908024727300215717083594230253522601743703481057056401655908599159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470216411705621032847173767300127742163038433559323075605696219555485636220171856083675887619303081335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668857365915180451927355895908616868691510402376893961738928772486811589435523581235692346228102378493150646335838608689739247527485303863996582937880495479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 1 1 984836 sub_6NNYN_part49 = true := by decide +kernel

private noncomputable def sub_6NNYN_part47 : AttachEnum :=
  (.split 1 sub_6NNYN_part48 sub_6NNYN_part49)

private theorem sub_6NNYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 1 1 984838 sub_6NNYN_part47 = true := by
  unfold sub_6NNYN_part47
  exact joinAttachSplit sub_6NNYN_part49_ok_lit sub_6NNYN_part48_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part50 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411973277906144366253334500609499756749047589883340366627906724547229323302559538702944387408409462135))) (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411973277906144366253334500609499756749047589883340366627906724547229323302559538702944387408409462135)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185248878616832098883323519738829929221791151760885190436092495536764773238174893674622593045411578315116182053015229812563772948160487921616247)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185247406722012654946347050479804287231484662594510477169275844983719479587253391616479021382509844961424971820587311252152142135346977639040375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185247406745425077843503211124230194210343785558740213182120099256633175310692862080080747176896594800534421634414172457695492409301738185622903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965419689067063936430494738780091003565948082418974606513904503954663199210317413229728570951492536263523403936909333477249868407530549478775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378412045968214960549724576006191937839319447663171616816467483984806945523217602511126662356336930522487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215665469173512683077554555196061054661190203606175561979096349111331969663943454840956419586582746974809138426703515399342757939172672887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822016432445993723270113743895331013024994238215747289480873968708651896519325054158312035098588092303129784959874724816619903514280710964599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 984838 sub_6NNYN_part50 = true := by decide +kernel

private noncomputable def sub_6NNYN_part46 : AttachEnum :=
  (.split 0 sub_6NNYN_part47 sub_6NNYN_part50)

private theorem sub_6NNYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 984839 sub_6NNYN_part46 = true := by
  unfold sub_6NNYN_part46
  exact joinAttachSplit sub_6NNYN_part50_ok_lit sub_6NNYN_part47_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part44 : AttachEnum :=
  (.split 26 sub_6NNYN_part45 sub_6NNYN_part46)

private theorem sub_6NNYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 68093703 sub_6NNYN_part44 = true := by
  unfold sub_6NNYN_part44
  exact joinAttachSplit sub_6NNYN_part46_ok_lit sub_6NNYN_part45_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part42 : AttachEnum :=
  (.split 20 sub_6NNYN_part43 sub_6NNYN_part44)

private theorem sub_6NNYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 69142279 sub_6NNYN_part42 = true := by
  unfold sub_6NNYN_part42
  exact joinAttachSplit sub_6NNYN_part44_ok_lit sub_6NNYN_part43_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part40 : AttachEnum :=
  (.split 25 sub_6NNYN_part41 sub_6NNYN_part42)

private theorem sub_6NNYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 102696711 sub_6NNYN_part40 = true := by
  unfold sub_6NNYN_part40
  exact joinAttachSplit sub_6NNYN_part42_ok_lit sub_6NNYN_part41_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part38 : AttachEnum :=
  (.split 21 sub_6NNYN_part39 sub_6NNYN_part40)

private theorem sub_6NNYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 104793863 sub_6NNYN_part38 = true := by
  unfold sub_6NNYN_part38
  exact joinAttachSplit sub_6NNYN_part40_ok_lit sub_6NNYN_part39_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part36 : AttachEnum :=
  (.split 22 sub_6NNYN_part37 sub_6NNYN_part38)

private theorem sub_6NNYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 108988167 sub_6NNYN_part36 = true := by
  unfold sub_6NNYN_part36
  exact joinAttachSplit sub_6NNYN_part38_ok_lit sub_6NNYN_part37_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part34 : AttachEnum :=
  (.split 24 sub_6NNYN_part35 sub_6NNYN_part36)

private theorem sub_6NNYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 125765383 sub_6NNYN_part34 = true := by
  unfold sub_6NNYN_part34
  exact joinAttachSplit sub_6NNYN_part36_ok_lit sub_6NNYN_part35_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part32 : AttachEnum :=
  (.split 12 sub_6NNYN_part33 sub_6NNYN_part34)

private theorem sub_6NNYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 125769479 sub_6NNYN_part32 = true := by
  unfold sub_6NNYN_part32
  exact joinAttachSplit sub_6NNYN_part34_ok_lit sub_6NNYN_part33_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part30 : AttachEnum :=
  (.split 11 sub_6NNYN_part31 sub_6NNYN_part32)

private theorem sub_6NNYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 125771527 sub_6NNYN_part30 = true := by
  unfold sub_6NNYN_part30
  exact joinAttachSplit sub_6NNYN_part32_ok_lit sub_6NNYN_part31_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part28 : AttachEnum :=
  (.split 23 sub_6NNYN_part29 sub_6NNYN_part30)

private theorem sub_6NNYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134160135 sub_6NNYN_part28 = true := by
  unfold sub_6NNYN_part28
  exact joinAttachSplit sub_6NNYN_part30_ok_lit sub_6NNYN_part29_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part26 : AttachEnum :=
  (.split 14 sub_6NNYN_part27 sub_6NNYN_part28)

private theorem sub_6NNYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134176519 sub_6NNYN_part26 = true := by
  unfold sub_6NNYN_part26
  exact joinAttachSplit sub_6NNYN_part28_ok_lit sub_6NNYN_part27_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part24 : AttachEnum :=
  (.split 15 sub_6NNYN_part25 sub_6NNYN_part26)

private theorem sub_6NNYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134209287 sub_6NNYN_part24 = true := by
  unfold sub_6NNYN_part24
  exact joinAttachSplit sub_6NNYN_part26_ok_lit sub_6NNYN_part25_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part22 : AttachEnum :=
  (.split 13 sub_6NNYN_part23 sub_6NNYN_part24)

private theorem sub_6NNYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217479 sub_6NNYN_part22 = true := by
  unfold sub_6NNYN_part22
  exact joinAttachSplit sub_6NNYN_part24_ok_lit sub_6NNYN_part23_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part20 : AttachEnum :=
  (.split 7 sub_6NNYN_part21 sub_6NNYN_part22)

private theorem sub_6NNYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217607 sub_6NNYN_part20 = true := by
  unfold sub_6NNYN_part20
  exact joinAttachSplit sub_6NNYN_part22_ok_lit sub_6NNYN_part21_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part18 : AttachEnum :=
  (.split 6 sub_6NNYN_part19 sub_6NNYN_part20)

private theorem sub_6NNYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217671 sub_6NNYN_part18 = true := by
  unfold sub_6NNYN_part18
  exact joinAttachSplit sub_6NNYN_part20_ok_lit sub_6NNYN_part19_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part16 : AttachEnum :=
  (.split 5 sub_6NNYN_part17 sub_6NNYN_part18)

private theorem sub_6NNYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217703 sub_6NNYN_part16 = true := by
  unfold sub_6NNYN_part16
  exact joinAttachSplit sub_6NNYN_part18_ok_lit sub_6NNYN_part17_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part14 : AttachEnum :=
  (.split 4 sub_6NNYN_part15 sub_6NNYN_part16)

private theorem sub_6NNYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217719 sub_6NNYN_part14 = true := by
  unfold sub_6NNYN_part14
  exact joinAttachSplit sub_6NNYN_part16_ok_lit sub_6NNYN_part15_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part12 : AttachEnum :=
  (.split 3 sub_6NNYN_part13 sub_6NNYN_part14)

private theorem sub_6NNYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217727 sub_6NNYN_part12 = true := by
  unfold sub_6NNYN_part12
  exact joinAttachSplit sub_6NNYN_part14_ok_lit sub_6NNYN_part13_ok_lit (by rfl)

private theorem sub_6NNYN_part10_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_6NNYN_part10_trie [853255] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853255 8 0 (.pin (.branch (some sub_6NNYN_part10_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_6NNYN_part10 : AttachEnum :=
  (.pin (.branch (some sub_6NNYN_part10_trie) [] sub_6NNYN_part12))

private theorem sub_6NNYN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853255 8 0 sub_6NNYN_part10 = true := sub_6NNYN_part10_branch sub_6NNYN_part12 sub_6NNYN_part12_ok_lit

private noncomputable def sub_6NNYN_part51 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_6NNYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853254 7 0 sub_6NNYN_part51 = true := by decide +kernel

private noncomputable def sub_6NNYN_part9 : AttachEnum :=
  (.split 0 sub_6NNYN_part10 sub_6NNYN_part51)

private theorem sub_6NNYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853254 7 1 sub_6NNYN_part9 = true := by
  unfold sub_6NNYN_part9
  exact joinAttachSplit sub_6NNYN_part51_ok_lit sub_6NNYN_part10_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part52 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853252 6 1 sub_6NNYN_part52 = true := by decide +kernel

private noncomputable def sub_6NNYN_part8 : AttachEnum :=
  (.split 1 sub_6NNYN_part9 sub_6NNYN_part52)

private theorem sub_6NNYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853252 6 3 sub_6NNYN_part8 = true := by
  unfold sub_6NNYN_part8
  exact joinAttachSplit sub_6NNYN_part52_ok_lit sub_6NNYN_part9_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part53 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853248 5 3 sub_6NNYN_part53 = true := by decide +kernel

private noncomputable def sub_6NNYN_part7 : AttachEnum :=
  (.split 2 sub_6NNYN_part8 sub_6NNYN_part53)

private theorem sub_6NNYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853248 5 7 sub_6NNYN_part7 = true := by
  unfold sub_6NNYN_part7
  exact joinAttachSplit sub_6NNYN_part53_ok_lit sub_6NNYN_part8_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part5 : AttachEnum :=
  (.split 3 sub_6NNYN_part6 sub_6NNYN_part7)

private theorem sub_6NNYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853248 5 15 sub_6NNYN_part5 = true := by
  unfold sub_6NNYN_part5
  exact joinAttachSplit sub_6NNYN_part7_ok_lit sub_6NNYN_part6_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part3 : AttachEnum :=
  (.split 5 sub_6NNYN_part4 sub_6NNYN_part5)

private theorem sub_6NNYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853248 5 47 sub_6NNYN_part3 = true := by
  unfold sub_6NNYN_part3
  exact joinAttachSplit sub_6NNYN_part5_ok_lit sub_6NNYN_part4_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part1 : AttachEnum :=
  (.split 7 sub_6NNYN_part2 sub_6NNYN_part3)

private theorem sub_6NNYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 853248 5 175 sub_6NNYN_part1 = true := by
  unfold sub_6NNYN_part1
  exact joinAttachSplit sub_6NNYN_part3_ok_lit sub_6NNYN_part2_ok_lit (by rfl)

private noncomputable def sub_6NNYN_part54 : AttachEnum :=
  (.split 7 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991630151703639031754684546874720458271032835833959)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 10798013076918379053913079351631682056672181648868396530208593449906770921528884820671979994410070459394873866258595145753846920168950006903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 884609449702644965555649117029380793575830195677323241241543040996789019490548515191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821559961963731234988925919843317180327514096086939450196599681597616946572821367888315110705027554029011151705294176634250913118225783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.skipNonCanon true 3)))))

private theorem sub_6NNYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852992 4 191 sub_6NNYN_part54 = true := by decide +kernel

private noncomputable def sub_6NNYN : AttachEnum :=
  (.split 8 sub_6NNYN_part1 sub_6NNYN_part54)

private theorem sub_6NNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852992 4 447 sub_6NNYN = true := by
  unfold sub_6NNYN
  exact joinAttachSplit sub_6NNYN_part54_ok_lit sub_6NNYN_part1_ok_lit (by rfl)

private noncomputable def sub_6NNY : AttachEnum :=
  (.split 9 sub_6NNYY sub_6NNYN)

private theorem sub_6NNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852992 4 959 sub_6NNY = true := by
  unfold sub_6NNY
  exact joinPieces sub_6NNYN_ok_lit sub_6NNYY_ok_lit (by rfl)

private noncomputable def sub_6NNN_part3 : AttachEnum :=
  (.split 6 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8569759262666867949957161012270800976210231383)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))

private theorem sub_6NNN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852864 6 71 sub_6NNN_part3 = true := by decide +kernel

private noncomputable def sub_6NNN_part5 : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 202054379233775933619476786300001517639)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))

private theorem sub_6NNN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852800 6 11 sub_6NNN_part5 = true := by decide +kernel

private noncomputable def sub_6NNN_part7 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6422614978727219778205259539471478561721811031)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 383123893779958540966915627088241148366015612891168871)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_6NNN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852744 6 7 sub_6NNN_part7 = true := by decide +kernel

private def sub_6NNN_part11_trie : Trie := ⟨12146320462208486124850137714674256379886142402645130512938228780631548683102210161624161112598669665970279560628287733575031685292123206980917549619737847556011148788957903404195802202167336777997248493071810170993842525825644922324630411806011634707338039028630045886545534834352824514265813616140243817702495088326041704595575972102469531844410322109852939451844833458917475933144649792395357079832728752488596404077309920696558154143017311157016073699725974706085148704697362054401644180899498778828011576⟩

private noncomputable def sub_6NNN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 16 1 16777324 sub_6NNN_part14 = true := by decide +kernel

private noncomputable def sub_6NNN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 32 1 8388808 sub_6NNN_part16 = true := by decide +kernel

private noncomputable def sub_6NNN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 8 1 67076 sub_6NNN_part18 = true := by decide +kernel

private noncomputable def sub_6NNN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 64 1 4194689 sub_6NNN_part20 = true := by decide +kernel

private noncomputable def sub_6NNN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 128 1 69533953 sub_6NNN_part22 = true := by decide +kernel

private noncomputable def sub_6NNN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 8192 1 12638208 sub_6NNN_part24 = true := by decide +kernel

private noncomputable def sub_6NNN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 16384 1 6393856 sub_6NNN_part26 = true := by decide +kernel

private noncomputable def sub_6NNN_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 4096 1 25168898 sub_6NNN_part28 = true := by decide +kernel

private noncomputable def sub_6NNN_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 8388608 1 56623104 sub_6NNN_part30 = true := by decide +kernel

private noncomputable def sub_6NNN_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 16777216 1 104859648 sub_6NNN_part32 = true := by decide +kernel

private noncomputable def sub_6NNN_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 2048 1 33555972 sub_6NNN_part34 = true := by decide +kernel

private noncomputable def sub_6NNN_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 4194304 1 3211776 sub_6NNN_part36 = true := by decide +kernel

private noncomputable def sub_6NNN_part38 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_6NNN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 2097152 1 1868033 sub_6NNN_part38 = true := by decide +kernel

private noncomputable def sub_6NNN_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 11031640177938742232248736861411497456751228552469200194825752290309984409553676347369855988934422608750054337534558997486858155878788433015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_6NNN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 32768 1 459526 sub_6NNN_part40 = true := by decide +kernel

private noncomputable def sub_6NNN_part42 : AttachEnum :=
  (.split 0 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135275083362413396987340279925655125175545045920257584605532563142140651990963970512454372227045550442322102204227121635892224689844695973777039608926190847466085426474848871846361804922864994167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_6NNN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 33554432 1 67897089 sub_6NNN_part42 = true := by decide +kernel

private noncomputable def sub_6NNN_part44 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 50084891315368479735360666428576873070562989249121571320784634222533005036029711023075574405527870657272255300978197713237703401199264153209873877944710915998196006208054363767))) (.split 26 (pinCover (nat_lit 311871094985523921771787232535576944142469503448624390785523521383284910801983230355857299289812701145617487823065933550379942092606666886186460185985593615932404269339442046906534740076155704837073604777274837111)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 135252527487495257598864459535292485765300592544617371634457201185974381861070024803246988965490404570045918208988903273483647531972779885856111934463430869607612681314306054233804008688987473783)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 49876253404485240421191165547680410219671886240606520069907137437775973609564725279184109276821865433003123297379054191778843942965614310120115777781426189086053462210987427447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311871094985523921771787232535576944142591120861654315052069063336805395963854610521199246947028840950865369992519721355959104194667103465703940906946495728012818330909662967182536315615546807670828451086776469623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265187649400418012439480929204151912504108636238484765641771931361864552694800023059231838245265341856558994776480631181432419423690065879038370948118665490141927228129522211077015471784020644212518819527964887159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 132961923127300313130482574291644920468819877699903590137848137358658814495158062886004971765409677624706703064205237462461905044410882260332292570751484578299714634647892359728957883805559031671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116913454644459789832237726718981643899302549479823899596081851039635550474110136406608453345776666467711243403120701144891368855167979421385320983685432751964520194573813238805140886668507678583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 1048576 1 68027139 sub_6NNN_part44 = true := by decide +kernel

private noncomputable def sub_6NNN_part46 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 613138754958838142424052430755951796840869808240793242482861730489511131337601007005353942007079770274554490288903116912592022708502302543886016747156043077764974239880384006504896385386841860010897014722994027751760689623160916343))) (.split 19 (pinCover (nat_lit 21635383595227723987046503650295338124830043762370893484301448490403187467538717874042101551798141544261030621023351459089571036390567655209808491962392708471)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1658518908368901586448965702305069357183138557619316523014293966733794289276856446223129148194655697994317825096668848896950856213145982130335769988492389783375721843632397913431923738660940290097591290591332730263946232905496666839869713195935533687)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135279260537995362674474420815446166774117434307264151447443495699086390168947531160514922004499816418954776335001212063875232541487406143761643912037431638355191102318251722958568932419006629751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383178648673814770417211784880488135977978459449381165866573886081626904455040643823219859352449473333878949293162385984540145309784760639488695026573940689271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311932737203134545705073108655599922620950138467477912496081127161327470306185596798478457987618549699117415678788187583499869338007232102502773502377594799202809102094168974380541311830465557210974543386692880503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265249031076875919167331695353469440466817396200695607870728577978071844345536507547062984218219470534450991972083444534171175441552517915425981014495565214798256755854528628545695935763172430898218047438964459639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913385022101209446507994297831708496242564260039370255149269902764840497606668594517070709874657952861646812550898290385808122011921450034711035100860385861108059344606980318987953658819315575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 67108864 1 919299 sub_6NNN_part46 = true := by decide +kernel

private noncomputable def sub_6NNN_part49 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263426359471035039812854980631443365617364650700395393354521653376028108640460781716855)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 266955127779208329867192803647339099746044173770285508016799090555712421938086077571820855873114456144818992811367180223028515429010990301849801959553280780427946505793633428467995956957885942060669188932996106359))) (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624578160159032331763166883928549785255879174289248550037829517895431382127935854833415686545858111609346235104723273079)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491006292324291330078922460144283711894885517193231486725034967482397745635439423987370066223031554906104132692083960271530917369971110643063))) (.split 19 (pinCover (nat_lit 21613649905499915491006246897564229027022004526440322440637891016505553036500154033052916740637572226951264741850878897407320038950707682635147417015752394103)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194028348900919341306751064344131356746559503106292754530115985523308349572721400434653576754099193207)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 612524353264400021359539984375696411756573558132894821054881614136166257410967301640593619803667353807906429446871068129294559362555385757426300776602457848133813010194183057469934549143411785107438478470421355266810534568024803703))) (.split 19 (pinCover (nat_lit 612524353264400021359540006154447619801079571340336882111089482227954245772507098860185171248303387752094608353516313890211327528605452360209775548836912418826245941165042790457998274480414919344018292610092472286510462897078077815)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50703339943348224841671168054009228429455355077254335159761561927780449406780359994089787756591559619927207887709328446898177287316756346109182292295535404322841328623134180983)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021359540006154447619801079571340336882111089482227954245772507204425446427635318146464715675198580324102944462211795149947740724884784978019428112268615303451957185190942898280690951335511874437282877104520692959607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263304972511137337495118513248638376605824236700747716177718487057067549160627793626487))) (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263304972511137337495118513248638376605824236700747716177718487057067549160627793626487)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194028348900919341306751064344131356746559503106292754530115985523308349572721400434653576754099193207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006292324291330078922460144283711894885517193231486724913580522500043317702956604565077211491140906456455515280793952570357890138122552695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021359540006154447619801079571340336882118990421431028970592559369342929354614968664187727636983837326891829829896770184521733048474433430575098838734283973686950991999698192688004001607987028447123852104911706851703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971915927183997587806089011750999194267591254647360948554211237667113075587055890203473257232331769207))) (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971915927183997587806089011750999194267591254647360948554211237667113075587055890203473257232331769207)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194028348900919341306751064344131356746559503106292754530115985523308349572721400434653576754099193207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495833053549946826166777569195530732236011951814931443401368079658995344789131308422014456785798026126270655841392723319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612572132146574874331025806247877754219855041509505473890251525572072658762136529954460403769998658456951474513358832454082972791622417993540746213200424287569096623121262492503624787979840059169023110278986963849422249840174172535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971915927183997587684702051853296876531123871842371937013797238019435898783889571242913777399343678839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667227957409185522782679760909983241242408567943049320288808834657536520638373852054251436688832835354763486083400039782061149397442798090457971289939314039))) (.split 19 (pinCover (nat_lit 21667227957409185522782656348487086085081734287813678416090017017382872047243213112524672726826509724652002536539514896427463695026057439998697447432150648183)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475761517897135472579337123833292381420194632131084021930562875458214464816757467806067482524216985963859449317531150384213983352117740242780828942108688118777463)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524440569711490903916661389205562032593086307880692525108995665375945730908697817160185751103018107258060315392488015547105309332199036749175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384388518504292898535383248245543261125157007431062148059970899556117139991246755170751036904048247006881722650080339036811286661443897091496916408535511979472543487352838559377061979268745398388855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241242408567943049320288808834657536520638373852054251436688832835354763486083400039782061149397442798090457971289939314039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185522782679760909983241242408567943049320288808834657536520638373852054251436688832835354763486083400039782061149397442798090457971289939314039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_6NNN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 3 2 984836 sub_6NNN_part49 = true := by decide +kernel

private noncomputable def sub_6NNN_part50 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263426359471035039812854980631443365617364650700395393354521653376028108640460781716855))) (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263426359471035039812854980631443365617364650700395393354521653376028108640460781716855)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194028348900919341306780707571288958275854325651779138824713562691218631157273954855290790046197679479)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006292324291330078922460144283711894885517193231486725034967482397745635439423987370066223031554906104132692083960271530917369971110643063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021359540006154447619801079571340336882111089482227954245772507098860185171248303387752094608353516629414089072093771019438460577480119332203635556227204343214426419702935010324717837692616057211917243504943997061495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971928808682475263304972511137337495118513248638376605824236700747716177718487057067549160627793626487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491003384969393470648053269632503466215971915927183997587806089011750999194267591254647360948554211237667113075587055890203473257232331769207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668857365915180451927355895908616868690553345365291851537230260293972802155361949279503524436008792218125880272801888505740968979469118289551920469980022135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 1 1 984836 sub_6NNN_part50 = true := by decide +kernel

private noncomputable def sub_6NNN_part48 : AttachEnum :=
  (.split 1 sub_6NNN_part49 sub_6NNN_part50)

private theorem sub_6NNN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 1 1 984838 sub_6NNN_part48 = true := by
  unfold sub_6NNN_part48
  exact joinAttachSplit sub_6NNN_part50_ok_lit sub_6NNN_part49_ok_lit (by rfl)

private noncomputable def sub_6NNN_part51 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21614487906282218965416412525694880766669046281213511232913758365191814780303761709926849910011389861055659358226438465646853241519084031071095109178409158007))) (.split 19 (pinCover (nat_lit 21614487906282218965416412525694880766669046281213511232913758365191814780303761709926849910011389861055659358226438465646853241519084031071095109178409158007)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185249064704214808762386045849758905583856842831726349028370720765700859193689377430290876014108462811898996907797906135280140231524991439537527)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965419319880592740198186471213465584664623314440507198330418234255348838978987787847368263237254164666324949493438662542120774983047219053943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612548043171959939497152493033960140082207925499947282021691977671747625292761778080696506640343194006020588715950390913188737624576479330147286805098062348084147265502936373926089584162558109509604247582862975553673929199294024055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965416412525694880766669046281213511232913758365191814780182374750029147592274922478250670346686024465999176064715917712110535629345421067639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965416412525694880766669046281213511232913745483693337104683491250642809291424000484259654689415999002918572962584486545246459725949959210359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667176390318764354215665469173512683077523460215137104341535247219218172074172170535075080849477994003741605556317012416567409808601377105121091045448287607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822014249035196998751281085516414284879496023303032959894924395917969246672587396429484354090186624044229408878091249308988054236050710660471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_6NNN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 984838 sub_6NNN_part51 = true := by decide +kernel

private noncomputable def sub_6NNN_part47 : AttachEnum :=
  (.split 0 sub_6NNN_part48 sub_6NNN_part51)

private theorem sub_6NNN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 984839 sub_6NNN_part47 = true := by
  unfold sub_6NNN_part47
  exact joinAttachSplit sub_6NNN_part51_ok_lit sub_6NNN_part48_ok_lit (by rfl)

private noncomputable def sub_6NNN_part45 : AttachEnum :=
  (.split 26 sub_6NNN_part46 sub_6NNN_part47)

private theorem sub_6NNN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 68093703 sub_6NNN_part45 = true := by
  unfold sub_6NNN_part45
  exact joinAttachSplit sub_6NNN_part47_ok_lit sub_6NNN_part46_ok_lit (by rfl)

private noncomputable def sub_6NNN_part43 : AttachEnum :=
  (.split 20 sub_6NNN_part44 sub_6NNN_part45)

private theorem sub_6NNN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 69142279 sub_6NNN_part43 = true := by
  unfold sub_6NNN_part43
  exact joinAttachSplit sub_6NNN_part45_ok_lit sub_6NNN_part44_ok_lit (by rfl)

private noncomputable def sub_6NNN_part41 : AttachEnum :=
  (.split 25 sub_6NNN_part42 sub_6NNN_part43)

private theorem sub_6NNN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 102696711 sub_6NNN_part41 = true := by
  unfold sub_6NNN_part41
  exact joinAttachSplit sub_6NNN_part43_ok_lit sub_6NNN_part42_ok_lit (by rfl)

private noncomputable def sub_6NNN_part39 : AttachEnum :=
  (.split 15 sub_6NNN_part40 sub_6NNN_part41)

private theorem sub_6NNN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 102729479 sub_6NNN_part39 = true := by
  unfold sub_6NNN_part39
  exact joinAttachSplit sub_6NNN_part41_ok_lit sub_6NNN_part40_ok_lit (by rfl)

private noncomputable def sub_6NNN_part37 : AttachEnum :=
  (.split 21 sub_6NNN_part38 sub_6NNN_part39)

private theorem sub_6NNN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 104826631 sub_6NNN_part37 = true := by
  unfold sub_6NNN_part37
  exact joinAttachSplit sub_6NNN_part39_ok_lit sub_6NNN_part38_ok_lit (by rfl)

private noncomputable def sub_6NNN_part35 : AttachEnum :=
  (.split 22 sub_6NNN_part36 sub_6NNN_part37)

private theorem sub_6NNN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 109020935 sub_6NNN_part35 = true := by
  unfold sub_6NNN_part35
  exact joinAttachSplit sub_6NNN_part37_ok_lit sub_6NNN_part36_ok_lit (by rfl)

private noncomputable def sub_6NNN_part33 : AttachEnum :=
  (.split 11 sub_6NNN_part34 sub_6NNN_part35)

private theorem sub_6NNN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 109022983 sub_6NNN_part33 = true := by
  unfold sub_6NNN_part33
  exact joinAttachSplit sub_6NNN_part35_ok_lit sub_6NNN_part34_ok_lit (by rfl)

private noncomputable def sub_6NNN_part31 : AttachEnum :=
  (.split 24 sub_6NNN_part32 sub_6NNN_part33)

private theorem sub_6NNN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 125800199 sub_6NNN_part31 = true := by
  unfold sub_6NNN_part31
  exact joinAttachSplit sub_6NNN_part33_ok_lit sub_6NNN_part32_ok_lit (by rfl)

private noncomputable def sub_6NNN_part29 : AttachEnum :=
  (.split 23 sub_6NNN_part30 sub_6NNN_part31)

private theorem sub_6NNN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134188807 sub_6NNN_part29 = true := by
  unfold sub_6NNN_part29
  exact joinAttachSplit sub_6NNN_part31_ok_lit sub_6NNN_part30_ok_lit (by rfl)

private noncomputable def sub_6NNN_part27 : AttachEnum :=
  (.split 12 sub_6NNN_part28 sub_6NNN_part29)

private theorem sub_6NNN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134192903 sub_6NNN_part27 = true := by
  unfold sub_6NNN_part27
  exact joinAttachSplit sub_6NNN_part29_ok_lit sub_6NNN_part28_ok_lit (by rfl)

private noncomputable def sub_6NNN_part25 : AttachEnum :=
  (.split 14 sub_6NNN_part26 sub_6NNN_part27)

private theorem sub_6NNN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134209287 sub_6NNN_part25 = true := by
  unfold sub_6NNN_part25
  exact joinAttachSplit sub_6NNN_part27_ok_lit sub_6NNN_part26_ok_lit (by rfl)

private noncomputable def sub_6NNN_part23 : AttachEnum :=
  (.split 13 sub_6NNN_part24 sub_6NNN_part25)

private theorem sub_6NNN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217479 sub_6NNN_part23 = true := by
  unfold sub_6NNN_part23
  exact joinAttachSplit sub_6NNN_part25_ok_lit sub_6NNN_part24_ok_lit (by rfl)

private noncomputable def sub_6NNN_part21 : AttachEnum :=
  (.split 7 sub_6NNN_part22 sub_6NNN_part23)

private theorem sub_6NNN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217607 sub_6NNN_part21 = true := by
  unfold sub_6NNN_part21
  exact joinAttachSplit sub_6NNN_part23_ok_lit sub_6NNN_part22_ok_lit (by rfl)

private noncomputable def sub_6NNN_part19 : AttachEnum :=
  (.split 6 sub_6NNN_part20 sub_6NNN_part21)

private theorem sub_6NNN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217671 sub_6NNN_part19 = true := by
  unfold sub_6NNN_part19
  exact joinAttachSplit sub_6NNN_part21_ok_lit sub_6NNN_part20_ok_lit (by rfl)

private noncomputable def sub_6NNN_part17 : AttachEnum :=
  (.split 3 sub_6NNN_part18 sub_6NNN_part19)

private theorem sub_6NNN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217679 sub_6NNN_part17 = true := by
  unfold sub_6NNN_part17
  exact joinAttachSplit sub_6NNN_part19_ok_lit sub_6NNN_part18_ok_lit (by rfl)

private noncomputable def sub_6NNN_part15 : AttachEnum :=
  (.split 5 sub_6NNN_part16 sub_6NNN_part17)

private theorem sub_6NNN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217711 sub_6NNN_part15 = true := by
  unfold sub_6NNN_part15
  exact joinAttachSplit sub_6NNN_part17_ok_lit sub_6NNN_part16_ok_lit (by rfl)

private noncomputable def sub_6NNN_part13 : AttachEnum :=
  (.split 4 sub_6NNN_part14 sub_6NNN_part15)

private theorem sub_6NNN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217727 sub_6NNN_part13 = true := by
  unfold sub_6NNN_part13
  exact joinAttachSplit sub_6NNN_part15_ok_lit sub_6NNN_part14_ok_lit (by rfl)

private theorem sub_6NNN_part11_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_6NNN_part11_trie [852743] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852743 8 0 (.pin (.branch (some sub_6NNN_part11_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_6NNN_part11 : AttachEnum :=
  (.pin (.branch (some sub_6NNN_part11_trie) [] sub_6NNN_part13))

private theorem sub_6NNN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852743 8 0 sub_6NNN_part11 = true := sub_6NNN_part11_branch sub_6NNN_part13 sub_6NNN_part13_ok_lit

private noncomputable def sub_6NNN_part52 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_6NNN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852742 7 0 sub_6NNN_part52 = true := by decide +kernel

private noncomputable def sub_6NNN_part10 : AttachEnum :=
  (.split 0 sub_6NNN_part11 sub_6NNN_part52)

private theorem sub_6NNN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852742 7 1 sub_6NNN_part10 = true := by
  unfold sub_6NNN_part10
  exact joinAttachSplit sub_6NNN_part52_ok_lit sub_6NNN_part11_ok_lit (by rfl)

private noncomputable def sub_6NNN_part53 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852740 6 1 sub_6NNN_part53 = true := by decide +kernel

private noncomputable def sub_6NNN_part9 : AttachEnum :=
  (.split 1 sub_6NNN_part10 sub_6NNN_part53)

private theorem sub_6NNN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852740 6 3 sub_6NNN_part9 = true := by
  unfold sub_6NNN_part9
  exact joinAttachSplit sub_6NNN_part53_ok_lit sub_6NNN_part10_ok_lit (by rfl)

private noncomputable def sub_6NNN_part54 : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_6NNN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852736 5 3 sub_6NNN_part54 = true := by decide +kernel

private noncomputable def sub_6NNN_part8 : AttachEnum :=
  (.split 2 sub_6NNN_part9 sub_6NNN_part54)

private theorem sub_6NNN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852736 5 7 sub_6NNN_part8 = true := by
  unfold sub_6NNN_part8
  exact joinAttachSplit sub_6NNN_part54_ok_lit sub_6NNN_part9_ok_lit (by rfl)

private noncomputable def sub_6NNN_part6 : AttachEnum :=
  (.split 3 sub_6NNN_part7 sub_6NNN_part8)

private theorem sub_6NNN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852736 5 15 sub_6NNN_part6 = true := by
  unfold sub_6NNN_part6
  exact joinAttachSplit sub_6NNN_part8_ok_lit sub_6NNN_part7_ok_lit (by rfl)

private noncomputable def sub_6NNN_part4 : AttachEnum :=
  (.split 6 sub_6NNN_part5 sub_6NNN_part6)

private theorem sub_6NNN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852736 5 79 sub_6NNN_part4 = true := by
  unfold sub_6NNN_part4
  exact joinAttachSplit sub_6NNN_part6_ok_lit sub_6NNN_part5_ok_lit (by rfl)

private noncomputable def sub_6NNN_part2 : AttachEnum :=
  (.split 7 sub_6NNN_part3 sub_6NNN_part4)

private theorem sub_6NNN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852736 5 207 sub_6NNN_part2 = true := by
  unfold sub_6NNN_part2
  exact joinAttachSplit sub_6NNN_part4_ok_lit sub_6NNN_part3_ok_lit (by rfl)

private noncomputable def sub_6NNN_part55 : AttachEnum :=
  (.split 7 (.split 6 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991084770952191083389679280701644254767734841147495)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 523134982737615686586568796181977628743)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 4115668070608228606936947444686662467915286542189779885483494838927571553750582605056051351179213925261006196471892083575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 869195206782924603638904829201499483785412439645354080429079596756038381541201609079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 11032049029578830471825256548846739538513641516044657252734181838582105290560943874736434845710237934641752780072137149769750914718568088695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_6NNN_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852480 4 223 sub_6NNN_part55 = true := by decide +kernel

private noncomputable def sub_6NNN_part1 : AttachEnum :=
  (.split 8 sub_6NNN_part2 sub_6NNN_part55)

private theorem sub_6NNN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 852480 4 479 sub_6NNN_part1 = true := by
  unfold sub_6NNN_part1
  exact joinAttachSplit sub_6NNN_part55_ok_lit sub_6NNN_part2_ok_lit (by rfl)

private noncomputable def sub_6NNN_part56 : AttachEnum :=
  (.skipNonCanon true 9)

private theorem sub_6NNN_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 851968 3 511 sub_6NNN_part56 = true := by decide +kernel

private noncomputable def sub_6NNN : AttachEnum :=
  (.split 9 sub_6NNN_part1 sub_6NNN_part56)

private theorem sub_6NNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 851968 3 1023 sub_6NNN = true := by
  unfold sub_6NNN
  exact joinAttachSplit sub_6NNN_part56_ok_lit sub_6NNN_part1_ok_lit (by rfl)

private noncomputable def sub_6NN : AttachEnum :=
  (.split 10 sub_6NNY sub_6NNN)

private theorem sub_6NN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 851968 3 2047 sub_6NN = true := by
  unfold sub_6NN
  exact joinPieces sub_6NNN_ok_lit sub_6NNY_ok_lit (by rfl)

private noncomputable def sub_6N : AttachEnum :=
  (.split 11 sub_6NY sub_6NN)

private theorem sub_6N_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 851968 3 4095 sub_6N = true := by
  unfold sub_6N
  exact joinPieces sub_6NN_ok_lit sub_6NY_ok_lit (by rfl)

noncomputable def sub_6 : AttachEnum :=
  (.split 13 sub_6Y sub_6N)

private theorem sub_6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 851968 3 12287 sub_6 = true := by
  unfold sub_6
  exact joinPieces sub_6N_ok_lit sub_6Y_ok_lit (by rfl)

theorem sub_6_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 851968 3 12287 sub_6 = true := by rw [forb0Lit_eq]; exact sub_6_ok_lit

end CertAttachK12L27
