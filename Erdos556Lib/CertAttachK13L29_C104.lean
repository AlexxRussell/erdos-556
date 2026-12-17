module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK12L27_C10

public section

open OddMidAttachV3

namespace CertAttachK13L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨4682441205085483958053274175779568502719430806832888600906919990825812101593244901865433377885908352644475025670017856326153994564118655538357677508294627308573929117473158354180359189803206171866852234899318074582114322471438229751770189643167375715197099295533643394180232093639183758330740699959938702259206399185030605163395718204408002026259709372203635844336157669168599501832346180636850826953799207486842979538401159042954033989479772083189208805718560689215424764125187297418553411423127948292431034947947710523306794469865115359312347152⟩

private theorem forb0Lit_eq : buildForb0 29 1 = forb0Lit := by rfl

set_option Elab.async false

private theorem joinPieces {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet forb0Lit v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104Y : AttachEnum :=
  (.split 11 (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1364143597399191960171016869423605809223)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2042051172061012431136426723510822568007)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1361129489360201822635041029204846837831)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 740505279232514979992023082999748254498903)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 178405995515201338425659934421540159000936535)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2192430861991869576994696581464082595665965940823)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1364154002909134119571978717260534775879)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 873164909212505508687725093175117704921175)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2042051193231014926704216435393600159815)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2192253501519586365873516518209087619016394276951)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1605741172005061202323983950921501776087351383)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1176956762474528924447522167004593543727581553222492553319)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1364311048972799928940575723439528345671)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1449548486277388750641092438454431285862662231)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 8364821394244752542197392142942498794242135)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1361152895260844542110944456546239119431)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 101400743518307942322271657249488722281103447)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 183981215678831846220989664144687253058748503)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1553055256082586582419408942193922511679369773143)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 22836662023632707002719815976461816647683145815)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 365379591088123641995224892243869591675785642071)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.skipNonCanon true 20)) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 67791603242660897711901371115106730055)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 748295261450905260160147433126164067787411525730407)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 550248587092347721734341896136796596514823602263)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.skipNonCanon true 2)))))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 13023635243839524699806554433184544810379444311)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17305378448200962799918583910525420297633136727)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 95780998427399435276593554204712259894569988058710119)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1364144916389629332827650237500647604295)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6422614808594741182334642406323273771246616663)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 374221170102910821079964315957921054791)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1701129805654689505010650902127669731614261335)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730750916700731732730761696349944977406348492887)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6896229959773814197334176980560051599082601738961682535)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 1706355490742210504548225569681948921756319831)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192536790701672142005205521301291181895509082199)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 392423618926149263894792317041818643729134472451774742631)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 713973659484556389242226583068110615866245207)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 784637716929782886079062947900527537894196630444361056359)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2042092731605805834072789343097052725319)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 98079714617559197910982769293522888156150878407344783463)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 13026261058211274161265619380674923990465913620667564135)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 1096683920856794193368232878244857692863713050711)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17327679023279080962741359823014423946935140439)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 421249166675066830299325035887083945106419820191071467286025994359)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 8750254921245011408605116219739140976513450071)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 411376139429076505319523174737609778358253370760076955783069815)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11972719224126777546533506036161753294269135280406631)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11974906079758877055079953001607705086698949255626855)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 119749623847184990783030709551078713618069344990789735)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 766259488326057912539367244747158715837740219368472679)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 392528379736203076794464458443384836263463059969736245351)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 766248502298888551493489965755507847688980557921255527)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 147119571923694010327233045283777530691634529134892023911)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 26328073322101267109467059614870439657153688710048118662105137271)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.skipNonCanon false 15))))))))

private theorem sub_104Y_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 737280 4 3071 sub_104Y = true := by decide +kernel

private noncomputable def sub_104NY : AttachEnum :=
  (.split 10 (.split 9 (.split 8 (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5709012570199405531036528691394643340966232151)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 34708983810434879400137584599861537275991)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 17126995452436066743888267776267967069147365463)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4489733029902345814927744190765377516736564816969831)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 4491194710119896731400065778756770407785331203178599)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461859168338677493402089679742783371828134936663)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2192275301261296764617430465687527114300881109079)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3236633575572938182932262067949869231399434737036307726455)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6324679757835752165047908475618465267500236615459209319)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))))) (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 730750818698692548978977916466063146164612497495)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5709012570200054568139009841576506535749615703)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 17138145994428662192415933383716004037438996567)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12057396871133078401123521462098509608537665568871)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 10477596760305349259105238040257200487691396015390823)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 784637716923341412527856178412948107910012657616410378343)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461513332563528406491135280281980464136502378583)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 392318864405106075657576575971365013033583140024109498471)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6321651526532732139505218012279056986704391177752281191)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))))) (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 44601506862483670207306192071614968582307927)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 718863463354445723598737509195542178234455)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5709016633698951285931826418881581816879775831)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 1462215261379298677734783918011979491994997096535)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192520086890982690780596888124145700737607270487)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2993155397887880618271910680325585693346246273007719)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2995347784834526891462190600276409572050691778871399)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1461691890766791669406092457852498174096053370967)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 374604675410218191190129552278322044639314007)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11619418881365372335446590455579176827237695575)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 3065740466741998838226142597128784516963379909046042727)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6228757843323250541612338156888585716763085232421208167)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1611925786904846262411557686716090662108528727)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 11976219034077702555061283472204133535395807319)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 12876241252176043251108653997656383892654129239)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17305403286142964046042367009594654224578773079)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392318858564460744759781859385655753689684575404520636519)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 957810443838725140271346453109888980289825880890409063)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 14965776810903147705560734249331308843449230548795495)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1461395742772196699287756120740650953093152855)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 3065388621642852329258994756333238472688387357151592551)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 191564135061421677145158285182610126986724047910535271)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)) (.done 7 .triv))))))))

private theorem sub_104NY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722944 4 1919 sub_104NY = true := by decide +kernel

private noncomputable def sub_104NNYYYY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 766247770432957361904418955495148529934446151319224423)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (.pin (.branch none [] (.split 2 (.done 7 (.cover [(1,33554434),(1,131080),(1,525328)])) (.split 3 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 12 (.done 7 (.cover [(1,33570816),(1,16779264),(1,9216),(1,67108864)])) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 22 (.done 7 (.cover [(1,1),(1,65664),(1,2097152),(1,276824064),(1,1048576)])) (.split 21 (.done 7 (.cover [(1,1),(1,134217856),(1,8912896),(1,1048576),(1,268435456)])) (.split 23 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,262144),(1,134217728),(1,268435456),(1,1049088),(1,525312)])) (.split 16 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965561555010162119537738467841892719198800609341543359197761348346365023035324354562771323497190696246203074707211480332453715019845678060962149087997110483839184421184977766519)) (pinCover (nat_lit 3313165894525834620993763614186923199723049830039053039039715743619536989850281975891117002161451683013117559909526082324667070528587719827884324586632873972136587203793850227524939934018684886697975764601944763214653026295217068046162730922622832901001255337861647223))) (.split 28 (pinCover (nat_lit 270530366209973622058375455961035759181514348330178904434866917497398926171166732081855259840115970777402196151052357622460676976410672059590161844132277937178264070038596671647697922479282237603923573379680176247)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818209545283842759142372479496120018342338175620249879074016536592525829515499843180160171470792545982060261578690244421873038598612278167649759626138219442341751)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201052084468445312513097385913396551608509042065776523990860479576601430062452754335553155854253208465397062891210103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965561555010162119537738467841892719198800609341543359197761348346365023035324354562771323497190696246203074707211480332453715019845678060962149087997110483839184421184977766519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308385568371787928057312975533197980919732666955891971886486876040056402425359328502682341346106313516431626808438279254144972698445398748582522251045505143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201383787925751404163437354899597202147869625346988558418944385695768732476151072096672033229485996507887062147663223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965507223193484319180064475360643546562642509474926330479594302985636429569334655328511853288450185210578719239376633239729543911592817721849750537960402280180054141644885461111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 1 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25552192653775495414413988754918729674372929954087439023188219908319077275064056252907060043171599669801680366083675273361698958312028624782620261793893975415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 58793677542470442236288508748101460746196246141435010458264327435413853989640570590335114193050689700971834073862145796227374377659957205084751353780526495309084690648022517367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 7 (.split 8 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58919344800789732587235075906478003922017751897789909128172551825935909291785781017265797814782917535441203514566497563763579574173918691585357655698534290185238024460024678007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 27 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135568990347269623126348340648505304530458055307091544406983981115944726428184399475408487528602658097931350429984126410834420758962882115918213943958085576600139316009611907074951924342961014647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542475944433012029653581893282632366625686592210366606284491428286550206848417663095)) (pinCover (nat_lit 264982566783054374486389237306356232698119586522144616613230413278874853197140178587862479390517060602638264593898332204552259961729802970556707279589549666960362076575955089211981677752453577730041806685010528375))) (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775135943746968268882623275956301109574279001958530285197684634118433828562350013108641930639362710342275590691480356984935069185915611847707290836855049681608073649934436471)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397672888284588316507462485486590466822585932642950169462490164235865932215527543337375917572432646363652760865069080363799949658755615164023)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205636748201562053934281588369761996455682438394315205381466420518098421429202442234644066532945079378163785051346640134791157756570924942689330928741942229995223069826959756672268709006470495181524734616857450121591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542475944433012029653581893282632366625686592210366606284491428286550206848417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542475944433012029653581893282632366625686592210366606284491428286550206848417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818213023772831005614208006276442640083737832966493440116822197833162042446763443638898075054222835547027610389426133647020916345894033462553232312160537960515447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476563979458213264583671433427432664626200446723446799095712735029014009471212751734603696110325378377376184244256809138479322316993200484767626807947646265575843825483864057098381757253495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491778466767638892762772447299602850802858587132791549634539006853737904934945752095783317814866900077672270292464167052831942076255688559922422159683584582972480084502675433319928070488197239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722816 7 7 sub_104NNYYYY = true := by decide +kernel

private noncomputable def sub_104NNYYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 90631532776837901242452308455339288473632855)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 732893171300127853504069145633580299704470863959)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192431580838338218925144985604997758201337741399)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722696 7 7 sub_104NNYYYNY = true := by decide +kernel

private def sub_104NNYYYNNYYYTrie : Trie := ⟨16424616702786870517136329593075374069235082134808479767877335108582319462844961465075651102041303874280528652475402904286697917237085235651650482800491713457012719382884092192955434796160208116219847813070860164019916838808308210579028838670861550909452527701647854054405770778176507028723842476581664337661673526857561726959945951007941063717740374854929421672985516344405259946872809875520096040414461694990310671973330844054760122318412385505799970353103000747535033181906887852493507909662489077199331057373538607951946744325623674043493316728⟩

private theorem sub_104NNYYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722695 9 0 (.pin (.branch (some sub_104NNYYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNYYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNYYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNYYYNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 32768 1 14770176 sub_104NNYYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 8192 1 58742784 sub_104NNYYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 16384 1 29429760 sub_104NNYYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 4096 1 117443584 sub_104NNYYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 2048 1 235013124 sub_104NNYYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33685504),(1,67108900),(1,1040)]))

private theorem sub_104NNYYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 8 1 100795444 sub_104NNYYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 16 1 117440612 sub_104NNYYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 32 1 58720448 sub_104NNYYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 64 1 29360512 sub_104NNYYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 16777216 1 113246208 sub_104NNYYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 128 1 15204609 sub_104NNYYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 33554432 1 210240516 sub_104NNYYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 67108864 1 404227072 sub_104NNYYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2162688),(1,9437184),(1,268435456)]))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 4194304 1 280035585 sub_104NNYYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097154),(1,512),(1,65536),(1,131072)]))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 8388608 1 2294531 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,262144),(1,524288),(1,1048576),(1,268435456),(1,134217984)]))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 2097152 1 404488449 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,512),(1,262144),(1,524288),(1,268435456),(1,1049600)]))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 134217728 1 270272001 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269214680408917032644836934317942436534575630534357050435597701121036299028247553259441564724134095678483030205689459819001398197694191079753230904390104638520290895253906408840876618080978543193916278960143206519)) (pinCover (nat_lit 50826882519790503560141896262872006914663220334316376660434572056632812683287430273838753921832378637763736977213430062868207829845814332850713281578005439927007395188197361271))) (.split 28 (pinCover (nat_lit 116753256545735446399902265865951305502658758139412701276556682423275803338510287127288201550285225593972311491473040826223766726665202257490939257013273663312955419570094620522584036334215890807)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 722347562415948305199923078026824838231780467814419201333341508714443615090119446460802009994711088758892268860791314057880315489364687815678598751116231978199874050067394937400957178545402312838436595879926131760415830757668948343)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476632031513551322222578262782194205406363842909775663021856990288081346103250121400684574296970082563765157903013424979600977705388292778680312226973369108573007640519960366408265885812599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 620766788798600149978120481688007967437642948220996790188561993753059207181060703678669072886005010376442006089967302398698077017817068331942865483018181038273460237637243986217992442838107591139449360005586796766913470937654626679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 622282919748118098918596225682036051219574023792147020164086544091668086740261939081629649113938008386980540964579980334886047675287285629537909216902747328989264147605318878577347127313258804417641822182332385352674930578644273527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269214680408917032644836934317942436534575630534357050435597701121036299028247553259441564724134095678483030205689459819001398197694191079753230904390104638520290895696704516604111221233672969215034873975870326903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542714920945755604725669530112998828826113038435778087524755526723152387454148169598766225197136707001364747927094705103444126092215189747358611575280238014104587590985294050786085049891137222731987501931338750951459592299034246783397491968631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 1048576 1 269353731 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621130487940045611319042569947636692701539637374775234987722656637555979694849061226654866563525569970471284594812466540237479194947929472854888179304732017403299816954892678072695)) (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621122544259072236057243447352739843126159262455503876086164964341373461705386253070044323250229101902788501927354739293393052587813076396116847419336437914490385864764807857834359))) (.split 19 (pinCover (nat_lit 135858476632031513543160198622023798826928075046762629627225716912421519565686787513297260479523567436842572830301317920719050950606882850086273918813780621523680488978625132845447627588693133175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50881104865757163094290553956595890499656096931559561262237684842247555596862172508484897215269596544774296633518255556595705612082407045459948848382916206198868038667441800823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58901831787150254643687419776298783920744819544578463146832044267655885390098720037978302890241339140610089762984016711138566280648823702496110897761479991692379127219749127799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621130487940045611319042569947636692701539637348917317420351937257127689013530662608406654398570704588550222888742703314397559452246139846052097059029402576789343497136822236219767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270529714384308929338598153323645724704309599726386601456033886749153081362447068572932606177306325328081250732424726450761091227034755691900226910516590844255041561877309359937308195655792549939680820538468010103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621130487940045611319042569947636692701539637374775234987722656637555979694849061226654866563525569970471284594812466540237479194947929472854888179304732017403299816954892678072695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961107209016522623092334027929135512725503242748955174830538447660487480348280320057056103881682358559498867376145878848033443287105638788004376834291300326255186586381059703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 268435456 1 919299 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866503867130131043879089046725628446092015716259683502019049226381585026117351070447742222011103488671378047982767769719))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847181946316563856630584130381852163551481466972477045571378680139907018006552127965212765661921020791)) (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847181946316563856630584130381852163551481466972477045571378680139907018006552127965212765661921020791)))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094837068956364498765817835985276678294149835174081809775637659804727760099313942333559)) (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866503867130131043879089046725628446092015716259683502019049226381585026117351070447742222011103488671378047982767769719))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503137914495311170501509273301839270570903599610005837086590891014513647309147520166827965286845751827310356947943311402331875698563668723366520440452499361303800021715099100580131045302393505383368449335082093431)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989994816202108168204446489907617135104124706992722954988259034697549122568682241583209425184249170748751203772467319)) (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866504023449125353305428695049456968390050884602177459156201500139604281090084578607515655798627933114366699872597903479))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503127477757694970261604683570167531998081461256811336017343269833008296574578923846251549922166192906584155384079168013640353691776356311070936494220832799584364634270308926808635782372295318851986672947300928375)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740978927431405000783357345162848238417408142226516485040830184202773334107212698955253025803766708864243685767858686071)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094836831582581562267617217664757410483938735970613245212481378916680543877398180464759)) (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866503867130131043879089046725628446091778342476747003818430905862317215906251866979177658854822600624161826067005900919))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248755964740889200081611099655682232594250663468842250616741836433835271151643604035684638051836342427285922913835718246664286139692928859715081583204715531347893794691397850004816117328500460209893588789015453894265776006096227191)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094836831582581562267617217664757410483938735970613245212481378916680543877398180464759)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989994816202108168204446489907617135104124706992722954988259034697549122568682241583209425184249170748751203772467319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723445710442962421424432593604322967566821150194242621233335901145269760750162384221849950706479402314831741122578551)) (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678065753246979611836007356735407895944237474343366207558648681153153674222513581045378978822446577006052001728266058750154296324150163345932780409948014711))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255382077293323484241820638309315489006197077638368194971966554600778251141266917892278627965848179313162014593382628442054327485567457058454481246015182373274193478699860085685399780399254391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723445710442962421424432593604322967566821150194242621233335901145269760750162384221849950706479402314831741122578551)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723602029437271847764080917432845265601989492688199758385609659164524733483670543995283738230923845303483630952712311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723445710442962140375053680154742278526831030025751787971244957754720864155553123945723151411842347411333430316173431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094837068956364498765817835985276678294149835174081809775637659804727760099313942333559)) (pinCover (nat_lit 270242712717688071654349762283480809343489891825751254417124145193002688770304320095096782925085275503570090711693464699451416969559251310023272879778625300061400895029997853368954060400917730379422518969731975287))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368709812216837840444217368753575817400526173869781666412358025822401644424780781545391387176684374130966555462137682976986676620683643767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094837068956364498765817835985276678294149835174081809775637659804727760099313942333559)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698584910742657239868217154945378038904664890800925675207363143041794424091600536902360686969086077917720076491101154044229027240736746929171647321394923869094464730217088544423253913375901852633463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989838497207798741864798166079094837066875725395282792449467985541419288990935636772814908774720724297457124894115959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723445710442962421424432593604322967566821150194242621233335901145269760750162384221849950706479402314831741122578551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924360552000743217722057338869122956160622497185766031200535696318300881942944655440173820259456491497273974988540023)) (pinCover (nat_lit 270242060735106022889959513767966587602078190074887725165781075939175664820790321819198684436027693110614608652614427709433211502547308164230781127853346432152421648719836243696954609837261027535448787391837964407))) (.split 19 (pinCover (nat_lit 3288974619807166830819767084853377716346699646954520658758628392951156469697625561860337224728422449353229636399110045430323617146182509916946312876588655575156580372037601313670133990767152621119932931120148517644111699637006236656794280930156104517410932051803638647)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924360552000743217722057338869122956160622497185766031200535696318300881942944655440173820259456491497273974988540023)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924516870995052644061705662697645254427378693196250298239356957613733215653505705711394237150248995442650812747679863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924360552000743217722057338869122956158971580466007781974949759695596084468344305028578772382557815895674519489677431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909733760606087005772058526044990664452657967765235906897281691766394351086658487282881242834597886320785276492857932957852248133306131166052006402168785015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924360552000743217722057338869122956160622497185766031200535696318300881942944655440173820259456491497273974988540023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608079614086461145673161884956312116587057178984318678240509780553968349683832166454415649437671051874529820536012867703)) (pinCover (nat_lit 270242712717688071654349792741522615171897055196770716970172500209085602162564991037961947351733593642719384390810386133515861467842003938879503414441723021658875081651348062820348095811114735818147769204838303863))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847181946316563856630550988119478739712509083020348774388024784105083977270443717585130613236623215479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608079614086461145673161884956312116587057178984318678240509780553968349683832166454415649437671051874529820536012867703)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608079770405455455099501533280140638885092347326812635377662054311987604656565674614189083225195496317518472425843001463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608079614086461145673161884956312116586819805201382180039891460034700539472732962985851086281390163827313598620250998903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329990445661578321912628538832487541705086478794315033586188867701056626045816809847696043818430137716531932011579643915201453590986835685445344241738385527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008484805058161320532389066593476041990008217881155500833846114851982089696551829468498291101313287327786719970056538231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270262037225263512320742644391407234911049581821709204580240644545262597201460034659914679921772600247921420516896924292779183863303395268263315351682355348685967773728959846132826587793459947777996767093110409335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 1 1 984838 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393207531746435298272362037508691717278258567406893879090246449939592144358222661751)) (pinCover (nat_lit 270252986577385049262390493394123274490333120645408297920491092851438466315734217234530552203351993547335633126228218584815035464311953509803209408852642623262401833375397061097244335820132246782876528279024109687))) (.split 19 (pinCover (nat_lit 3289108570243749326150955562465643996207707852536419139200983634501413285817210695571121691222947835700355855168698652721086327443057876629879439525312813772791694616104481600327928115718661750903676215291942966671451942892495129878782602159089439099379719649781877623)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393207531746435298272362037508691717278258567406893879090246449939592144358222661751)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141392970157963498800071743716989423907067159363938329315933965561892375922442460792951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141392970157963498800071743716989423907067159363938329315933965561892375922442460792951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675832163483622982520514940582019732498446869478877536866850559445368009229904397620439971218279265738421931924026189354380175271657685193335197308562245751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393207531746435298272362037508691717278258567406893879090246449939592144358222661751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938607826808419701501655775266334424674295988427680509694006164229885145532027050026378120977527125480312902177515215152912372433332835699780386321631651588132181864133704991004786605117600761975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174217021362851731810935071560861032766454912461170086208790332258318929632064781011508300800526809694271800180025526480699524080072695147781959665484475110458363956483061383742266655910218238071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 984838 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 984839 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 269420295 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 270468871 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 404686599 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 406783751 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNYYYNNYYYPNNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 415172359 sub_104NNYYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNYYYNNYYYPNNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 419366663 sub_104NNYYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNYYYNNYYYPNNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 486475527 sub_104NNYYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNYYYNNYYYPNNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 520029959 sub_104NNYYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_104NNYYYNNYYYPNNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 520030087 sub_104NNYYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_104NNYYYNNYYYPNNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536807303 sub_104NNYYYNNYYYPNNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 6 sub_104NNYYYNNYYYPNNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536807367 sub_104NNYYYNNYYYPNNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 5 sub_104NNYYYNNYYYPNNNNNNNY sub_104NNYYYNNYYYPNNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536807399 sub_104NNYYYNNYYYPNNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNNN : AttachEnum :=
  (.split 4 sub_104NNYYYNNYYYPNNNNNNY sub_104NNYYYNNYYYPNNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536807415 sub_104NNYYYNNYYYPNNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNNN : AttachEnum :=
  (.split 3 sub_104NNYYYNNYYYPNNNNNY sub_104NNYYYNNYYYPNNNNNN)

private theorem sub_104NNYYYNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536807423 sub_104NNYYYNNYYYPNNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNNN : AttachEnum :=
  (.split 11 sub_104NNYYYNNYYYPNNNNY sub_104NNYYYNNYYYPNNNNN)

private theorem sub_104NNYYYNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536809471 sub_104NNYYYNNYYYPNNNN = true := by
  unfold sub_104NNYYYNNYYYPNNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNNN_ok_lit sub_104NNYYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNNN : AttachEnum :=
  (.split 12 sub_104NNYYYNNYYYPNNNY sub_104NNYYYNNYYYPNNNN)

private theorem sub_104NNYYYNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536813567 sub_104NNYYYNNYYYPNNN = true := by
  unfold sub_104NNYYYNNYYYPNNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNNN_ok_lit sub_104NNYYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPNN : AttachEnum :=
  (.split 14 sub_104NNYYYNNYYYPNNY sub_104NNYYYNNYYYPNNN)

private theorem sub_104NNYYYNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536829951 sub_104NNYYYNNYYYPNN = true := by
  unfold sub_104NNYYYNNYYYPNN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNNN_ok_lit sub_104NNYYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYPN : AttachEnum :=
  (.split 13 sub_104NNYYYNNYYYPNY sub_104NNYYYNNYYYPNN)

private theorem sub_104NNYYYNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536838143 sub_104NNYYYNNYYYPN = true := by
  unfold sub_104NNYYYNNYYYPN
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPNN_ok_lit sub_104NNYYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYYP : AttachEnum :=
  (.split 15 sub_104NNYYYNNYYYPY sub_104NNYYYNNYYYPN)

private theorem sub_104NNYYYNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNYYYTrie [722695] 9 9 0 0 536870911 sub_104NNYYYNNYYYP = true := by
  unfold sub_104NNYYYNNYYYP
  exact sub_104NNYYYNNYYYJoin sub_104NNYYYNNYYYPN_ok_lit sub_104NNYYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_104NNYYYNNYYYTrie) [] sub_104NNYYYNNYYYP))

private theorem sub_104NNYYYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722695 9 0 sub_104NNYYYNNYYY = true := by
  exact sub_104NNYYYNNYYYPin sub_104NNYYYNNYYYP sub_104NNYYYNNYYYP_ok_lit

private noncomputable def sub_104NNYYYNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNYYYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722694 8 0 sub_104NNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNYY : AttachEnum :=
  (.split 0 sub_104NNYYYNNYYY sub_104NNYYYNNYYN)

private theorem sub_104NNYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722694 8 1 sub_104NNYYYNNYY = true := by
  unfold sub_104NNYYYNNYY
  exact joinPieces sub_104NNYYYNNYYN_ok_lit sub_104NNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722692 7 1 sub_104NNYYYNNYN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNY : AttachEnum :=
  (.split 1 sub_104NNYYYNNYY sub_104NNYYYNNYN)

private theorem sub_104NNYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722692 7 3 sub_104NNYYYNNY = true := by
  unfold sub_104NNYYYNNY
  exact joinPieces sub_104NNYYYNNYN_ok_lit sub_104NNYYYNNYY_ok_lit (by rfl)

private def sub_104NNYYYNNNYYTrie : Trie := ⟨16406290201376939218689899361750947626903713373097424763230419962664761672704929496126002218244151258408134761925385961860322317502201053509180762460256343241317969616062772726639623294312052706608411206407452224816579057332165155462198265178649342519043251563401415758570050350838006928951701720308064453831669739857527904641921723128098024438081709125510453670526508916457097906673481765097675701812507654632920687060203989881816702758730661508309599301295136097880429933972271574041706476008896224636563417943976995546982401043145796805388687416⟩

private theorem sub_104NNYYYNNNYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722691 8 0 (.pin (.branch (some sub_104NNYYYNNNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNYYYNNNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNYYYNNNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNYYYNNNYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8392704),(1,4202496),(1,16809984),(1,65536)]))

private theorem sub_104NNYYYNNNYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 16384 1 29470720 sub_104NNYYYNNNYYPY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 32768 1 14753793 sub_104NNYYYNNNYYPNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 8192 1 58726401 sub_104NNYYYNNNYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 4096 1 117443586 sub_104NNYYYNNNYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,67108868),(1,33685504),(1,134217730)]))

private theorem sub_104NNYYYNNNYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 2048 1 235013126 sub_104NNYYYNNNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777220),(1,33554496),(1,8388616),(1,67108896)]))

private theorem sub_104NNYYYNNNYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 16 1 125829228 sub_104NNYYYNNNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388616),(1,16777344),(1,33554496),(1,4194304)]))

private theorem sub_104NNYYYNNNYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 32 1 62914760 sub_104NNYYYNNNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 16777216 1 113246280 sub_104NNYYYNNNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 8 1 100795398 sub_104NNYYYNNNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 33554432 1 210240516 sub_104NNYYYNNNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,128),(1,256),(1,2097152),(1,4718592),(1,8388608)]))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 64 1 15204737 sub_104NNYYYNNNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,262144),(1,524288),(1,134217728),(1,268435456),(1,1049600)]))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 67108864 1 404489728 sub_104NNYYYNNNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,65664),(1,2097152),(1,276824064),(1,1048576)]))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 4194304 1 280035713 sub_104NNYYYNNNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097154),(1,65664),(1,512),(1,131072)]))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 8388608 1 2294659 sub_104NNYYYNNNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 7 (.split 0 (.split 8 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 7591991010143761842523697431085848815077536529730124929895932333835985170575408975845417246011061765450391126790417770492077636478689657688144449047379156491684778398085931968801213573440740762670284584708541165101052816190621982686460804872729921467165632558178715060438515841119095927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 3259378334638895587093832037294890045584264573132434010386442604131266139900444804861850864226522016321032486859158716640489305523357193470088125952363851925654582020598900624460574845106855323672219992441356772371699615364744040270413443853054340135258707696530557815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 2097152 1 404488577 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288982613090364526748568715186504438883075142416832483559598604129294767077973983349163314216664554124054237977608491498569994048182085067318064346212012684504274226716591536054664035953453944798039275997894794223127725008531922308494332596029904754900735426044627831)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 266955127779208329868618005058811517405481678030686510030263410642636274208432254711444930189565646428530267531451638098903984368160381128609051069391411318213299170724559886741981693181414430095816894109564209271))) (.split 19 (pinCover (nat_lit 3288982613090364526495828242647865566746764268341937751301735509032104502037795761599813277669575619784080533776777482270069040346913500547652660967672002211935356146291191883627762490905751924605996905828140766908611212756437307344531786292472655485591459052252564343)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50208679140400208958804327348565876479986748206004484437418448373710775648401601353828628506718081154221534619411649560621553699465019518336294942594648876001518309720124294775))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503127477757694970261604683570167531998081461256811336017343269833008296574578923846251549922166192906584155384079706816500535043830047564817498287799941534107423077126147988094921926056803888615583514329468111735)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50208679140400208962735329023239246464334582983339556477515846371639633519085551148884459161582145625099843003952275955073049991875943913489460814372144024166270456744493975159)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 266955127779208329866907651108736670987338056669736232092668048431207793484698211529528752379529125195769733166729950553373523285116140001353121616683430080671894384963879524506043884874714570884388562093446137975))) (.split 19 (pinCover (nat_lit 618588877062471817121753587004626801869762804923586364348692818773478636105685438479788031971382787349674457524630872763278462582470181188561206424857379769949838084529027551399905323693937702013731649960300729503685315112527726967)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243922726897331793558385961051954468757370370734047941152471254988230197716745961071655775180572095436272152472533677154487121485956452553478108558924983825166782316667712913803904900750392538977428467250083989879)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199094490757386155758072734351486278866757594928927209657197490216739121870033124669436532019788893415666164938065258539612589589111141866383861871371736293024564738993357338895655810105870199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436856717604845245076895286367641812244551260458170031289105681647984603926967707014101166360134186970834881845293228139825556202275402164348092465862600237771143581767840621623609439467774928928893903630497974463282108422240988209878861328572549751))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255382077293323484241820638309315489006197077638368194971966554600778251141266917892278627965843381686030551611752248998768985718122548640093719232957684135287874039862657475074996642899299191)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21774543600659814340424033455770068036456365005199899989011995475997185340790631431541817807064975944643697231084327603851484178087972647435376589582159644023)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50208679140400208958804327348565876479986748206004484437418448373710775648401601353828628506718081154221534619411649560621553699465019518336294942594648876001518309720124294775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329868618005058811517414545950761439423846552500072512567067177884338777161791327198291738724759394966368062180101379708294319452569477466267183783373969248516041120441733813258540171460919486384247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 40619297184115594980414468444049903433963457627465757327359764144090735933575389138887461377123668054879096069322325311840949866766771868643907246571685704359526931578408147768757715512300344736639710634519310236878934995919959432211404638973743648783739960260167464595030111507729184912360636467000572337032008164457385591))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368709812216837840444217368753575817400521376242650203430727646379116302657335873127030625163626875892980236023300480366376273483183688567)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223326688939605426096646246054189569781496154061530592725012965825893307372825874037067064591252397940165526321666405008396438910412470315306508727188591889589615033692756516384361600608864536472433172967851778630608832253055109119009029713685482376055)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698584910742657239868217154703848129226266734043942980417259430379450252040827662416389319892331215141968636040452287604031284078839297033991401880794425978043297380519788519530934975774640627517815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7583877565819804621356751154202341411363355375905656590077842052375787987190561042715879836997280084870672913278758892730247236284320068143058793565523107896907880162736630916216468250494589314961398739202265676467370199117630099702081730099934399033573704858963693703622796216740940919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223326688939605426096646246054189569781543690484843483024722367021971917870344203093595058632188175846127029274676248591433621930233315784382476055748626793157195359010374143549588027293625862992053875750486229651753537059957837456180667590564622437239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436856717604845245076898409458445815710983696775265530992807393449203174674865008005884790114962832139570356526706475766390988507007767257488511210165592800076729805569307935838320109105635178989835758239945929774311908646880252054431100812743215735))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847177148689432393648920608676193397945064174601988012374967285867097657831606514974520210099123260279)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50208679140400208959126119648983097354696162127975253622929648583811199462798118719534220792573890344995036443746556957407186723867608981654514399672901907638804265762770454135)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50208679140400208958804327348565876479986753973157448208713356296812278666015765529650134121806649554154586531251067781547870393529581265100606107103266556420540709869816645239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329868618592446907071192262131183148792728550761725922572418777378158230031153472582705238918630374382610152780100761704259975834724744039405192807115544060611970960636110408562120762970824057096311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329990445661578321912628538832487541705086478794315033586188867701056626045814729208592560793043620425395057150735405470164492862101751681982702052690167927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223326688939605426096646269906039857160059196807082523462622600478689648286901440610346072847752315212004449126043669273402440660536263195804334581322299504185526801914836464137503255599693852907879921683276536144375457551280365227500464153074715921271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436846423128250408205625614368956096692689346674802014602580614881646995032792187314029968366460309603022269804112040793747345711048685142640995672516171140836085351578619475349153696426789885809110519550924015625168535342239255020907321372724234871))) (.split 19 (pinCover (nat_lit 3288958875643474807906813979796559766517111237361985164986706826878751073112948116846450770548039506268189756853673177232169920590553829228257156134843024731536548924813969749983171764236364008213528639699603934893590754209136200907867562701605301812104945479597951863)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 116628228132012802510360538108897352506696735802807102179217267878258534854345186964506728976630286609474811573797013324337595320723421854297692334765576346791769170003952549989749274493051275127)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50455645387669813245957963344000640844272726819197517652649596648549722876918436713752161417170139942855560423984024710988180582707545801309528007809532146593582092319170496119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174212535328408616226963500192348044411491662463764280258243663174951247425003675969932063929551283395165845174506156047137634585439171736508404144707436173789638729320988960460532017552991783031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174212535328408616226963500192348044411491662463764280258243663174951247425133229905752875235707188583882826689996375333575915832693616834989290709067158835590275725111486262491239167827192121463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313418802473102183867830656327132397262253977837757773117072096342416646666846884343944205673122519645203378430289187994933262708735100071591647129960904866386474452993579263975436893304167947006642501196408384262276164525745089133510353686449188017884087645760981879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174217021362851731810935071560861032766454912461170086208790332258318929632064781011508300800526809694271800180025524400060420597047308630490822790623630872013326995754176299738804013721170020471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 4 1 984835 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 264981282589783318770642815796852009270688252965721767873856887924664400119260668341122117755415219723346730651320110470096625709181628200312397852863942985568011020204359858220850897540897020534979155867265534071)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50826761727165544959105042841080028275756502527676248870593244875150713107355379098296249379874110369667831711348979553129289319751015574993910086874919089646648059382731441783))) (.split 28 (pinCover (nat_lit 3313150150362142598070326038298738244515419262969037004789764527890584700555495384047099348772548752130617851795528570382410125390235630198093926182639246283181469555501937206348468682394911906910126576282861006371245561618409531018696709936042921271641307493498620791)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50826761727165544959105042841080028274075305144146547625702443829961921470987247172133896872157308713524105551355215259125462444226177736130096763507400059101733062601738094199))) (.split 28 (pinCover (nat_lit 117198533209554808810483483613913019191274279230036389148071113539349399599727203787929243979405098404594280625097035067312951269227839375926522228553160092718458457273006088667182365503001986935)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 115487617977940236256757364413274093420235012613720977049888789645393271711924871757917635860121041020014233898674593626010476343438505685205133563723353457516065930232847786030593133458531682167)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50826761727165544959105042841080028275756502527676248870593244875150713107355370766122439867919623290673912251905754505999677020003373145142704942350582011099120204853975516791))) (.split 28 (pinCover (nat_lit 3313150150362142598082350174390316819241917782680138640168009941503191617636644800388785690625091203935063840087088628760903978271555164583861699529411677967184805085856614471752847447682281846379507442254588774740649890910940042523270877295076909738510740795227769719)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853964957403970405622307988527958422128891579160739683216176787635762733926170415345862728997814501709661544590984569569792950434306362323121893278219736843401886993763450203311480394454744153983095)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268960376213036002430465410193416348896484536603064717153730003282213491951974619428681349918082295844969161738621759825199434786106353322760259792511070050876538428759732683101276851513504241821190582033582199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117198533209554808810467904992294716197015154730251260288438706375683956721885037098667884809791236191445911588094038405544131530524509823414936571933698464462522538251236318338977709570434598775))) (.split 28 (pinCover (nat_lit 1436849836317324271979154511748275066547602267629712043190558383054171971035379392617694043601263160240791602182065741075102181080466740704785277009806384608969552819209627950664432151056062673188460232309191527919881727702498626766164336006408571511)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853964957403970405622307988527958422128891471099351561752162809310397182645150853927759782246665848715397739821217681660811542688638359688322584705836491992982923654359249144542580850128543535204471)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117483685748157237561095328789141147845956898788822599223123294102133265845383739946228832500510653562303137899415485973000034627250956396738152820670336702608180596186342111487276800295240468343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853964957403970405622307988527958422128891579160739683216176787635762733926171058998739571244820214233697349828277895759532482467389791777526183938117672153235339386583418914056677888728199678134391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50826761727165544959105042841080028275756502527676248870593244875150713107355370766122439867919623290221157691556293521543957035438000275461912193776204653080458615772741699191))) (.split 28 (pinCover (nat_lit 1436849836317324271979154511748275066547602267629712043190558383054171971035379392617694043601263160240791602182065741075102181080467845367813285041982450565091273024749905688265622785247364335360603405689099920579532398043866053205483423305157446263)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853985248276059595384593295920838098224520421972870421824616134006639260529130713941744565433187443029550108344968273421422685189090478840221612610621380630534970375344190039327657292198293887256695)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 115487617977940236256757364413274093420827455536860321231720818968202216385530587542282522442760069074439622355829409722667451579016403058583647885860662293517668810407748134143902633993546631031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853964957403970405622307988527958422128891579160739683216176787635762733926170415345862728997814501709661544590984569569821898898327457566573868420296284006094833446800834563226084320858272759548023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853964957403970405622307988527958422128891579160739683216176787635762733926171057887001260477974031838647293980497186639009534158081521725963044529094260309662444469991956181733050957596658793449591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 40620657557360027757715210732565110283096997556772052353683313860014388527840726493039202701669419901942939366640913953903016670364130807444995822272984649828626786542496604056603837724832313768517313637525009116197248412098776647253349439805987924532744301813803888196379372323776765556136196407761662041881254631821348471))) (.split 28 (pinCover (nat_lit 624674270233683021677474960488916656667289551401872616010631027803583659556929623007945598346220797795962831983416872028574056296175950471927960679095329764684377141433510357611848637039186852244229853588437596254007979515348322679)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3321338112964493658136836557674502178033304467618622383918561562967332945241260234823786735269300396743145230382837801197870729469191096112847597399218833592984900975075613203649828319390121995176096103146527395006185507051092099518899417627752171289863074019369421687)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270909280353262483068710885241505480302744110558143059487912011276710288329721009751588988948047357683369574201944901832594616945598470985242838293508338434294399924191583816302481941910745123784463087911320160375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270909280353262483068710885241505480311630361710954295609356792855341470840278665087738296996559486408782451494099517707220898780481872218291590190603243136882726649887295037815105815431403352244989429382962612343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347565310562612875846013655000249867958322897202443739466716530723546336696213083685685538920874999226827958423063262180970774290309489912904701573730918380600940281476997874064752533073629965475362285111866427891343881475852663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624674270233683021680762545427396398452455485232435272369488870390154978551503156698343679456079741550499166601214486212044544352525064514284414570975897892484174752843321079586111868484910059103610741823659309868835136068246440311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270241418491350905607481668330895600551151734139921331681037362684786028347690497083614757769157304526937415963050360217584561880146795385782709425621977953956496059953105839525387962097941245595155569716587464823))) (.split 28 (pinCover (nat_lit 270241418491350905607481668330895600551151734139921331681466562077069074475183470541553397081822238489047602378294941188236572518267478145890844003381141285531987068900552645945154587482289597177827463543015344247)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 624650416577791718360521962294020664860903439211890367099604377700483887603817703002411290748538523666303171289033250799200993735299430089491707579990196588434017034737148636483269907953197848015719073514087170148962544775602637175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117038717875214399471753086061854013074765353521867950526184477491350532565877263601187476299215442094085791428701501281609974417216382423041627140314490742240034436563864397739406778961736435575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898935479046853985243263008656454496606664685529170735389932136144691817156969038733036352258962318945647779065199153165574925515836002710558848187800505086662219262479483435536519626236419592505822810685048951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58778048476840153414741400962988145984010999298805451244402784852388087064213017906068614424979365975853821384451735320981763367499258396456526052689139613023070146621725738615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624650416577791718313549248251520072035260102943745811286875856165053417088475289485702807959839174464903312770883130130442666960760557690564546704679228345733968919917453617880640582488002571958084531895318864152838535801757763959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3321338112964493658136836931089008185541144632794626483534210252032972478772967118545980034993476427145319111754637223973039129472265954423017440096883837801912302924440186373835599210750526430567438317944111821120892216780972497501816422376154262458567138373812882295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 128 1 270402307 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1436857144364280682230665098580116871512408756322734366173466698083110975946666376958454863866713557033255294869892895255041848808368632603212497773054393281215571145991928515381322810703205308986545875473363242228990270216790325724984386339408579191)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7621055257574241179875011178948819278064575492367986158607762751918336164186302910077235745866952756027654649022305098947005429735353383530351086081039255225241871132484408458025650367526535066854635360341273091024192055004446845964895427560506813347507376464178759530199260929704070263))) (.split 28 (pinCover (nat_lit 313269060707651551440542905716866165496088441553720315753500846800429316429896812826707667222770405954051687435291760175321670369291304570878411906884789842811953049210570088006939907752749545240042298471677692023)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1436857144364280682230665098580116871512410040516005421889213119592615199372472306416294360362656634760807733432113721475523234170280193763594944271958263825200259304058843922396654533802187414655222899329642821788766242920948948306828702666247506551))) (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703814473171922693387223121036247654201440218580769730731503416418227560881377265645581705148351588121321208297378272974655451078600613144778035101186938493899511646776336626120640579743702748994005297061488364407)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313269060707651551440542905716866165496088200023810637355344194564635643744962202882138537151414689766686801809457782659965110433499545950083632910227360788081380720318146677560984458155933333968442351576565418103)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1436853257745368117385603408734236904437742689864177471050027672784030019256538949723833660406939196689877032443822487698871635167335344717665159181583668507915399624878932911027851467593011815768600390901003185049030934077823289148269337739117333111))) (.split 28 (pinCover (nat_lit 1427894807026813456298465464537852790746377626977602653880431993308092737448994349874658936953948446532319237613878368288712290232093297073045079378196561503474610603331538999251796005644670115385805670643915684735748076114885145060734922926697286263)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268319839730714109331159919310542062040155010579848953878994265676317737105532425239524808576385294109571326905562491872303155891885907511935912103342415571662783859339001544995880513101446252281126528196282487)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1427894807026813456298465464537852790746378170302952872264966990320285056102039608226341483983282509506685603611362145917564670606674411444157977039285285886392067443898684829566265287647085086057736214120971360185638883928726358538356097279703976567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1436857144364280682230665098580116871512410040516005421889213119592615199372472306416294360362656634760807733432113721475523234170280193763594944271958263825200259304058843922396654533802187414655222899329642821788766242920948948306828702666247506551))) (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703814473171922693387223121036247654201440218580769730731503416418227560881377242582515189451413586148072024595208027790371858102558340876728883548766900166705579200269226651887629965643609972039094823654443584375)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313269060707651551440542905716866165496088441553720315753500951547330433848674865226310587924288999523561916948326305180389653089056208602771207315689709202918404874217142989385451115397797166127510052412047231095)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703815757365193749102969542545751877627246148038609227227446494145779999443598068802996574813325147308454471094111898334356546260625256283744215271865882272374256224125506231447405938347768594620939139981282511735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7629166432855842207861642247395049676463292307091788821461016805524945039406756749333252622211157285036509450649394718016911098580854543790225487542109400431654615965474401797137075072774234134980966218316883536957581693561668551263432001190206608841582471550537869814670764199949634679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313167001571128042056487509849392902589083268681282989703821946112695975221508539342952022293316247878658556011245897532026611508800571367424847785079076722812460474735729105738327988286927512892562865870581480655449157911795467810070253489477414964875436820409748343))) (.split 28 (pinCover (nat_lit 7592011954148742961536822667766058267003904692190298951016174328568374000344310286930723979772172063835224308390493192099289986491628677475779371683464915015155159792104979658862758810047632841882907085215529436755296067058870809549876012711323906659553931508954342959498001327892532343)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 1665624022823419244486829923380937610735193472369924869196122952334355225730270497688463369421586962813738914730292426064957540232867117998260913259477725166883625011426597360993128920028099634669963699769160098347702659229956884969447674713519426167)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858798476691674840768434046779196018671773852244738788178807242479815252744941863018966653026710774750214323087054576797751034922700420184684209427893955607974464202734409699333299301243815799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 8855955382350149022341707021682970886604963164109683430931683619925761494250274013475930342146332431729715900123542746796707058564422867318098639831191760289941582222686498044194557335582897660125392580554352475256045682659935664167401770549531112902280573355046053849462470469814914167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858798476691674840768434046779196018671668286983482401164023370653943955407211359633269620661055283240044958261774139677185637103789087206346641409331957919003944935509178230442769263495350135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3256739057876621749748175021742305206870500676540993676129961715571130161506502674804226708425102878855619250776815380994526943521461117918035868127256084428816192430148258684363227065186138945273068624210695989464409708906845241069413492325916351059323370427176323959))) (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703814473171922693387223121036247654201440218580769730731503416418227560881377265645581705148351588121321208297378272974655451078600613144778035101186938493899511646776336626120640579743702748994005297061488364407)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313269060707651551440542905716866165496088441553720315753500951547330433848674865226310587924289175738053878564320558411405561082244599190188448174026147546976473988350630781195052011782489650024824402907739981943)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703815757365193749102969542545751877627246148038609227227446494145779999443598091866063090510263149281703654796282143518640139236667528551793366824285920599568188670632616205680416552447861371575849613388327291767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840658425991491055998912097086703555153372307232050260819721536579479446787671131532518516278190751749804537603807200193951860725060470881488259346806864215161191562415856662228952917926494986947611192384372490027463299169495160523114314087481323982169885059391294327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657303593796380898823290602771308703815757365193749102969542545751877627246148038609227227446494145779999443598068802996574813325147308454471094111898334356546260625256283744215271865882272374256224125506231447405938347768594620939139981282511735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665624022823419244486829923380937610735193472369924869192696141041879924041938918082549153584714054769374932038854312112090336102911243768836354266751609542149751816732947170032326382977600081768182961215988241477624912831915446717414391480201579127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1437294146026168329240414989087404715685561411578275201811312197806497500321231980908404839591138984845234604039044394043433293679687228687626766282926725280647105674244726945411437135369261460043748985344155512603563063238836880725375718742261107319))) (.split 28 (pinCover (nat_lit 3292510341689594798470657730353231818054106064402817020128688977886058662322981340371043053617141449707833921103028251214287118147680748707029607398917723629329943510817658738168537674357320433150662839755932333588335803979776806487968824695088498408126726975357455223)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313269060707651551440542905716866165496088441553720315753500951547330433848674865226310587924289175738053878564320558411405561082244599190188448174026147546976473988350630781195052011782489650024824402907739981943)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657730353231818054106064402817020128691002947250555369939186377859181815708293688750050926216942544994811635652921980277519664795159064224293860600809643498337080557570728825716498790212753785843187999894533648047113072768868279873919421952297847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7660535748402881850716286108015841632614128040716437564183516424611885394643818341501381339379620581741921137200700024569740935918381739278020230632679506184711757592807658659220644092946986136232584404108755854364842489035496064173277636966624955820563128922679469034723990076909685879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657730353231818054106064402817020128691002947250555369939186377859181815708050271830367069004432984672743591356623893748092622143326638302222147261236935467162866379113039500452562771478985680772936353329582148828079647485772009986309217407208311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840667509005771486337334725398540630841324634238753474041842558768954720486324303307211495298549994907899809714336621622286158374076166006364307037877110807924703178885668987521502423829173945644643485807014523138082504965603054104268153456489280849853641521484794743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798470657730353231818054106064402817020128691002947250555369939186377859181815708050271830367068950800934605320466753959284295509785556626900432996917724882999926137725372519859676814422551824582733681486322938549126412994211091570898289332763129809783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 65536 1 269354755 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 10 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313167001571128042312730448548297480910724793299714698081046516113485827821438237164648733102148631491058213420545816316695543129733726542671146950012638536129836060313416649454709743040180668301257906355143839728254862345551720277867359317969968726853389052151597943))) (.split 28 (pinCover (nat_lit 268557905544480769954030026418132700987855771256197335769820425555837196746945979388682989445771392567769679617515366803239830801651179296665523422350057743262104797691732363163535674012624254372586681024809011319)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 3308632611316596596321773382191946810154383980084184116794650894633948841071197795880675959556515689249524888709707074469603979554959563103141667236256111826786480210245779287380978200836853109080569202364587295602314251780718275858365041366880062674969178004334578551)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 8855976326355130140774431781852857123427037818589387332602196306261536192112569163640307054991989048310012444390983151876708778292988412362309913560974373996061762649407469623865742451208385749940223413038292873983161016784558180679967772487854221487333991351486161058689839616190123127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 8855976326355130140774431781852857123427037818589387332602196306261536192112569163640307054991989048310012444390983014392437005301993681875052013964897534629192620238840171743227343013599034038766461468493516507971663236765987672982256610222020503915212354856658136255489974929482910839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510341689594798697894700407880497804270728852215353648270635798332544378557550566531069230301327073462973558933337396951112101283009440565335192223283608598371123265942390033969157134492657916109699228831234454480784581079835295220696691634586829908161415694846839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 40366059335153024914483011306440158377944439615587914610567368566506467477610522819984778408196589157382890574988549016426817338241862279566683017913669212963611355668156027467091772388960331413140106660359375013378046789389542619945953919359147402273554512240799243883710290755723660086221729116260288330421486570248212087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17444328305836789596268800861832906512554484737654259053346174598712286110758041755796375849250534179426773895818471772167639637542724713200916248990186814967875584085613409696643674802608456995726918348316129133751562207558708491996829135818498049368348308499244359872629993814257828174212113987214249335))) (.split 28 (pinCover (nat_lit 613186136945624712951147161448360739075818816923360687825026661289482417191166464145898169295963072934110828660840597159208197023543446911618870008843759143016437420991610656933029570738347705109957420764566469626736814655772625271)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3840658425991491056016391896841695967540300969152001058489875307132159542603764432046679610247695062572885080255708632872720850580667257486785906987773050645309985251718885718185654280703964547740288897525935775577981433545779156549235369243035702252776629238786952055)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 620766791693214457608016586385799530624253670333249346139437902881225580561151095207476184455648762587148633771749177911719701336448469720481321687603661577996746697313545848066964258881875371916237979190206558212870168552634583415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 7610578721499802024902465059478147423307819929530228434099847869577111319064712527549923509803560545198744649664274614727694564145675392256808932364258493306653516893646256381552356891058436940956628876533131153669816781286114293996850697661963332606011207550152172062277538597889444983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 17634562183083502251943344839238651952435949918925166828296337935501505212285810254884268374652105738065611983122920821416456513937474630737636436652913789931250963996173484352726290522155937278025158008636243738188451531745448228414324904172186937702161687629567331206845993263849531128765763764950142327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3316692516070240426709074150180187539967885392583832712361316857745864218380639783045574502869477894321634103924663963258102190023240627996488501816258106756858554366233526134766800313694854854912055988655013495606208967676254007094927943908178485855687388715918297975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1437290679492165035831196386070324115956143038971402087682739647317694085285797056827887969099653444688834731543521006487223065483499585280467430216931609162191613280788618454842034962200952465003294811809352236115623873283382062083860729108801653367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 624653585937946424747068134411006013364244203868372014191793789176002542163520479962594778130215473849085266362315677866786238912466522651711811999605354397184724467842805276580827927526375552006752846343136334177105242957344672119))) (.split 28 (pinCover (nat_lit 93761449761900584959879070834053520939106020919180687140029946907723064933176954954982525168684856939605898719863916120206069151874984230440451583396954035013298257999887064897150352318912278173320298055237793084003667777598188393456332867496863727875763131186419061867415177880649360986028837329028578249650742684876952961634233478433804151)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 619252369068812522110080195311816134079089805385934978368564812594826716274024843067756471623852271103189071923962025670225056395671946421413993927172252873086118057313236191533690783128869955266838335272045128411550430647579838839)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 722349273635678626323060081684978622538201999754887141788830970674812638169810376308146235387287578095176653827639995458185322242699667903235034227794043065297704831451383497907709964827696267310437070654745917144336854191538702711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 8855685893365125443845346124522997918712657653760917542803546125023997261089847950334514315453671112508831796069262798425740097466259819007164593694996907180360783790852582299058782494399072400272498641927035197401733887956607706979831737026320606310667346956431497631192604187034651767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 3840541553774281665064244243951114435451795664523833488552419763161501119783863809340785590875737777993811764383870462053142041306436575890887299621477931283315760732849152122900750682370486569635936028575491160957594825609684320112128926488945357173871945207620569975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 8855685893365125443831513890751886445128670528054733884507242817278096433352179144315598596536561130803116448861666214827074593924738848097823510046865953960886276800046239609054605250744394161353884766712343421232640324777719361750710608821296511450964334162861386491094631581527575671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 7592011954148742960956422191255735051892625727954785284673853272190602911664533498754681202121359499228152969522355301029064029640775127677996150222655159380459994801710304351363575179967614872984541879553858195078254927826383879061634269228122815497167411005991635517594090471088983159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 1665568864995744644554679028569174700679068172817912330802691920963247876994628159946392117469690791880962196598039713381066702841094915647364974312427194824304671713285192493198511930019089958701853328417184504661330230402654567207851427843099658871))) (.split 28 (pinCover (nat_lit 7647754144211882389708367125143750032649841626058056710075065940505090698076704703682954798703986030664792317799694258966833495800530598851414109674261860987197138971955445848467204757893733136158973774025729880367161723487210184653220889217137825853686723019836143621889663194219220087)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 1662070984656602212441903165440316421320796083419741624594738007969771120444191311647414895851403854117141414979940531017675286841595629309305362321645532691859568921844633222517765335189109780738226128423705136138493831275546157512315145190794988151)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 1665620083693893020712892756978255415040394003296617167615148219107813707226667505105313949013318985267046567179884195839171018758680363993810654417767091805791256467532417287655054920216964594502106070078429482374832249062447356790293698848183814775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 116463770873442053941625751938848711954987351897605120296906898531412855259691015139606678517318793861561607799763252093705289488577991867679580810400084607933316439402697601814925758825700263799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 313186130216249882192298805504228451875835852000793735519020196651636079671433345222589790373040727494987423356817516110059379956275178769368875213575472615547474898154626163181423115352572515248499784950109898871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 622259880857672067827655094238974663905658083264502773432704565426188901816841345010631284802071987928597488283694040705582636155859406439193586361751539991094707113381924347356400764255241252918260174291302037500263686205820111223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 3840658425991491056005850886249699333458787624447107429386096917705412592840067998430270174907808703899490572331673855093557444022305010050944568846347388060444581876919778272583026803726407131727069334612405314214160694309776183268770059042629519875622563969346571127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 3308500997911673003630984334744136043063471305890784332266577981618453334586923562707812812045291058420008400797654781559000227430733922597116719404356865644762209210797479542653884391283026559628567411941759818785566930391791402595689745635947536498032880268524718967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 404621059 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 404686595 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 404686723 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 2 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 404686727 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNYYYNNNYYPNNNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 406783879 sub_104NNYYYNNNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNYYYNNNYYPNNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 415172487 sub_104NNYYYNNNYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNYYYNNNYYPNNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 419366791 sub_104NNYYYNNNYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNYYYNNNYYPNNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 486475655 sub_104NNYYYNNNYYPNNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNNN : AttachEnum :=
  (.split 6 sub_104NNYYYNNNYYPNNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 486475719 sub_104NNYYYNNNYYPNNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNYYYNNNYYPNNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 520030151 sub_104NNYYYNNNYYPNNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNNN : AttachEnum :=
  (.split 3 sub_104NNYYYNNNYYPNNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 520030159 sub_104NNYYYNNNYYPNNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNNN : AttachEnum :=
  (.split 24 sub_104NNYYYNNNYYPNNNNNNNY sub_104NNYYYNNNYYPNNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536807375 sub_104NNYYYNNNYYPNNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNNN : AttachEnum :=
  (.split 5 sub_104NNYYYNNNYYPNNNNNNY sub_104NNYYYNNNYYPNNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536807407 sub_104NNYYYNNNYYPNNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNNN : AttachEnum :=
  (.split 4 sub_104NNYYYNNNYYPNNNNNY sub_104NNYYYNNNYYPNNNNNN)

private theorem sub_104NNYYYNNNYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536807423 sub_104NNYYYNNNYYPNNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNNN : AttachEnum :=
  (.split 11 sub_104NNYYYNNNYYPNNNNY sub_104NNYYYNNNYYPNNNNN)

private theorem sub_104NNYYYNNNYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536809471 sub_104NNYYYNNNYYPNNNN = true := by
  unfold sub_104NNYYYNNNYYPNNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNNN_ok_lit sub_104NNYYYNNNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNNN : AttachEnum :=
  (.split 12 sub_104NNYYYNNNYYPNNNY sub_104NNYYYNNNYYPNNNN)

private theorem sub_104NNYYYNNNYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536813567 sub_104NNYYYNNNYYPNNN = true := by
  unfold sub_104NNYYYNNNYYPNNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNNN_ok_lit sub_104NNYYYNNNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPNN : AttachEnum :=
  (.split 13 sub_104NNYYYNNNYYPNNY sub_104NNYYYNNNYYPNNN)

private theorem sub_104NNYYYNNNYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536821759 sub_104NNYYYNNNYYPNN = true := by
  unfold sub_104NNYYYNNNYYPNN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNNN_ok_lit sub_104NNYYYNNNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYPN : AttachEnum :=
  (.split 15 sub_104NNYYYNNNYYPNY sub_104NNYYYNNNYYPNN)

private theorem sub_104NNYYYNNNYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536854527 sub_104NNYYYNNNYYPN = true := by
  unfold sub_104NNYYYNNNYYPN
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPNN_ok_lit sub_104NNYYYNNNYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYYP : AttachEnum :=
  (.split 14 sub_104NNYYYNNNYYPY sub_104NNYYYNNNYYPN)

private theorem sub_104NNYYYNNNYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYYNNNYYTrie [722691] 8 8 0 0 536870911 sub_104NNYYYNNNYYP = true := by
  unfold sub_104NNYYYNNNYYP
  exact sub_104NNYYYNNNYYJoin sub_104NNYYYNNNYYPN_ok_lit sub_104NNYYYNNNYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNYY : AttachEnum :=
  (.pin (.branch (some sub_104NNYYYNNNYYTrie) [] sub_104NNYYYNNNYYP))

private theorem sub_104NNYYYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722691 8 0 sub_104NNYYYNNNYY = true := by
  exact sub_104NNYYYNNNYYPin sub_104NNYYYNNNYYP sub_104NNYYYNNNYYP_ok_lit

private noncomputable def sub_104NNYYYNNNYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNYYYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722690 7 0 sub_104NNYYYNNNYN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNNY : AttachEnum :=
  (.split 0 sub_104NNYYYNNNYY sub_104NNYYYNNNYN)

private theorem sub_104NNYYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722690 7 1 sub_104NNYYYNNNY = true := by
  unfold sub_104NNYYYNNNY
  exact joinPieces sub_104NNYYYNNNYN_ok_lit sub_104NNYYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNNNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNYYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722688 6 1 sub_104NNYYYNNNN = true := by decide +kernel

private noncomputable def sub_104NNYYYNNN : AttachEnum :=
  (.split 1 sub_104NNYYYNNNY sub_104NNYYYNNNN)

private theorem sub_104NNYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722688 6 3 sub_104NNYYYNNN = true := by
  unfold sub_104NNYYYNNN
  exact joinPieces sub_104NNYYYNNNN_ok_lit sub_104NNYYYNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYNN : AttachEnum :=
  (.split 2 sub_104NNYYYNNY sub_104NNYYYNNN)

private theorem sub_104NNYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722688 6 7 sub_104NNYYYNN = true := by
  unfold sub_104NNYYYNN
  exact joinPieces sub_104NNYYYNNN_ok_lit sub_104NNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYYN : AttachEnum :=
  (.split 3 sub_104NNYYYNY sub_104NNYYYNN)

private theorem sub_104NNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722688 6 15 sub_104NNYYYN = true := by
  unfold sub_104NNYYYN
  exact joinPieces sub_104NNYYYNN_ok_lit sub_104NNYYYNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYY : AttachEnum :=
  (.split 7 sub_104NNYYYY sub_104NNYYYN)

private theorem sub_104NNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722688 6 143 sub_104NNYYY = true := by
  unfold sub_104NNYYY
  exact joinPieces sub_104NNYYYN_ok_lit sub_104NNYYYY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3256553035795976666596763020512540320902861174063235175)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (.pin (.branch none [] (.split 2 (.done 7 (.cover [(1,33554434),(1,131080),(1,525328)])) (.split 4 (.done 7 (.cover [(1,8388616),(1,33685536),(1,16777280)])) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 3 (.done 7 (.cover [(1,16777728),(1,33816576),(1,67108866),(1,65536)])) (.split 12 (.done 7 (.cover [(1,33570816),(1,16779264),(1,9216),(1,67108864)])) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,262144),(1,134217728),(1,268435456),(1,1049088),(1,525312)])) (.split 21 (.done 7 (.cover [(1,1),(1,134217856),(1,9437184),(1,268435456),(1,4718592)])) (.split 22 (.done 7 (.cover [(1,1),(1,65664),(1,276824064),(1,1049088)])) (.split 23 (.done 7 (.cover [(1,1),(1,2),(1,256),(1,131072),(1,1152),(1,65536)])) (.split 16 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 3313165894525834620993760515331403244324523674460430985565173590843548306792806088176832557578091459890553179352795965546513595619903429970192400503977600135673030688891697567646199127378699787322098664659649165668140034175102567982638687460058645337567946416291384183))) (.split 28 (pinCover (nat_lit 270530366209973622058375455961035759181514348330178904434866917497398926171166732081855259840115970777402196151052357622460676976410672059590161844132277937178264070038596671647697922479282237603923573379680176247)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818209545283842759142372479496120018342338175620249879074016536592525829515499843180160171470792545982060261578690244421873038598612278167649759626138219442341751)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201052084468445312513097385913396551608509042065776523990860479576601430062452754335553155854253208465397062891210103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818209545283842759142372479496120018342338910386528683521197430924207559629483285434525664234098872822759083884982474664913838016363941578646108695139730376099703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524964572235291422308203924075766021011037163498867639526444041773402974128687614988444424918971635837275878144531435350309745659442866821374517283405851412281862284573493724186743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201383787925751404163437354899597202147869625346988558418944385695768732476151072096672033229485996507887062147663223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965507223193484319180064475360643546562642509474926330479594302985636429569334655328511853288450185210578719239376633239729543911592817721849750537960402280180054141644885461111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 1 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25552192653775495414413988754918729674372929954087439023188219908319077275064056252907060043171599669801680366083675273361698958312028624782620261793893975415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 58793677542470442236288508748101460746196246141435010458264327435413853989640570590335114193050689700971834073862145796227374377659957205084751353780526495309084690648022517367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 7 (.split 8 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58919344800789732586997773323773009280088870578222847872726576461345354867757296870674061675466963842661021670419018810544907374254268431122821036628690587296101634014236116599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 27 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58793677542470442236288508748101460747688050227130299159038945184217279557727901072796741380490544865772823162669218829575584093182052251043968956332285826947224254378936698487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 265650540887871793196579915317856085285494119692896124857675154769118189219478282699705140436264555973735720860115636569675969599729525814884680457496680985150220241040775644446924798311353478090997379836274673783))) (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775135943746968268882623275956301109574279001958530285197684634118433828562350013108641930639362710342275590691480356984935069185915611847707290836855049681608073649934436471)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397672888284588316507462485486590466822585932642950169462490160530575615727482198081651062814443368451519731049271050907817152803976830518903)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205636748201562053934281588369761996455682438394315205381462544000603881464429598690738600021291514810865593175165796841195521211205488276548561078587022337601359494303903494044441743569491348240727795121975690791287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205594009597361970997864518147221301294426589785512490658318268725168205728187585649293395968123374386897935907335585085669428258410320913833656828924639912204440247671370976574876705729331084691542722056403485460855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323844307261000571717778424472609689294785506017160878744387356081816824528226445055863168642480386780218956814463959081599218774636152710756727317491464480732525061238396140077028829334603639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323844307261000570852123906469802330158621412489336591645695521742874742006112352480452340667040095336515831761944015468993250426043226215058686811027828176171368570386199812993086077872113527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476563979458213264583671433427432664626200446723446799095712735029014009471212751734603696110325378377376184244256809138479322316993200484767626807947646265575843825483864057098381757253495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205593720719874811053721496911802373973578451018285599760415302999384501159242665044781780915976857156666312788726572090661379062031762874710256547185369837736572518723396562296770899843233028736626843583553128892791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20))))

private theorem sub_104NNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722560 6 23 sub_104NNYYNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNY : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722448 6 14 sub_104NNYYNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 (.cover [(1,33554560),(1,16777232),(1,72),(1,67108864)])) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 (.cover [(1,512),(1,65537),(1,2097152),(1,4718592),(1,8388608)])) (.split 12 (.done 7 (.cover [(1,33570816),(1,16779264),(1,9216),(1,67108864)])) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 11 (.done 7 (.cover [(1,1024),(1,524296),(1,33685504),(1,67108864),(1,134217728)])) (.split 25 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 27 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 11077868688288755094882242923570231956757661731472943693765175951374872043333543842876511377163951036700205901063538872880937202666668360823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 21 (.done 7 (.cover [(1,1),(1,512),(1,9437184),(1,4718592),(1,268435456)])) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 11078232462552623745791977373450063811922336131142633966540840480116455374961000505695350750104941279945867954871661141888402977255289062519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 4805833144573374513555585677170061572541277728908849563858027309480127237875490762921174554358672425269283097364046283639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.split 0 (.pin (.branch none [] (.split 5 (.done 7 (.cover [(1,33554560),(1,16777232),(1,72),(1,67108864)])) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 12 (.done 7 (.cover [(1,33570816),(1,16779264),(1,9216),(1,67108864)])) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 8 (.done 7 (.cover [(1,512),(1,65537),(1,4718592),(1,2097156),(1,8388608)])) (.split 11 (.done 7 (.cover [(1,1024),(1,524296),(1,67108865),(1,33685504),(1,134217728)])) (.split 21 (.done 7 (.cover [(1,1),(1,134218240),(1,9437184),(1,268435456),(1,4718592)])) (.split 22 (.done 7 (.cover [(1,512),(1,65537),(1,9437188),(1,268435456)])) (.split 27 (.done 7 (.cover [(1,1024),(1,524288),(1,34603008),(1,67108865),(1,268435456)])) (.split 26 (.done 7 (.cover [(1,1024),(1,524296),(1,34734080),(1,268435456)])) (.split 20 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 4805833298489809760804293933362951444324058492028956771662586676023855639181873641857268113639113682411869587967968805751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 28 (.done 7 .triv) (.split 0 (.split 23 (.done 7 .triv) (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 22042646592248118564665668596816402754152960862239258591453674612801665664793962441386666439253004221777919141597531784620322431277276827495814145046878684535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.done 7 (.cover [(1,4),(1,512),(1,1024),(1,262144),(1,33554434),(1,131072)])) (.split 23 (.done 7 (.cover [(1,8),(1,512),(1,1024),(1,65536),(1,33554434),(1,131072)])) (.split 25 (.done 7 .triv) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 11077868688288755094882242923570231956757661731472943693765175951374872043333543842876511377163951036700205901063538872880937202666668360823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 27))) (.split 1 (.split 0 (.pin (.branch none [] (.split 12 (.done 7 (.cover [(1,33570816),(1,16779264),(1,9216),(1,67108864)])) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 (.cover [(1,512),(1,4194312),(1,8388608),(1,65537),(1,2097152)])) (.split 5 (.done 7 (.cover [(1,16777232),(1,33554560),(1,4194376),(1,67108864)])) (.split 6 (.done 7 (.cover [(1,8388608),(1,35651712),(1,16777488)])) (.split 24 (.done 7 .triv) (.split 4 (.done 7 (.cover [(1,1024),(1,33685504),(1,142606344),(1,67108864)])) (.split 7 (.done 7 (.cover [(1,512),(1,9437184),(1,4194306),(1,131328)])) (.split 8 (.done 7 (.cover [(1,512),(1,65537),(1,2097152),(1,4718592),(1,8388608)])) (.split 22 (.done 7 (.cover [(1,512),(1,65537),(1,2097152),(1,276824064),(1,1048576)])) (.split 21 (.done 7 (.cover [(1,1),(1,134218240),(1,8912896),(1,1048576),(1,268435456)])) (.split 23 (.done 7 (.cover [(1,1024),(1,33554434),(1,512),(1,131072),(1,65537)])) (.split 25 (.done 7 .triv) (.split 11 (.done 7 (.cover [(1,1024),(1,67239936),(1,524296),(1,134217730)])) (.split 27 (.done 7 (.cover [(1,1024),(1,524288),(1,67108865),(1,1179648),(1,268435456)])) (.split 26 (.done 7 (.cover [(1,512),(1,1024),(1,262144),(1,524296),(1,1048576),(1,268435456)])) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 22043485398591391951019854103248355369244216888077728938100132864366765092704343666219187996431662967568040174010430501886045171742781741120922269757704570231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 (.cover [(1,2),(1,512),(1,1024),(1,262144),(1,268435460),(1,131072)])) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 25544664878221173034939386371063342866222733706063405931127263559033912296826013841530782492020643416782399351008085857056071168452000318607271643360483411319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 25545435595596604914754789652854349711761103284515155166686245447967635299459615997278540537618682908764671994333598140327635054104459196127278684332992038263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722440 6 7 sub_104NNYYNNNY = true := by decide +kernel

private def sub_104NNYYNNNNYYYTrie : Trie := ⟨16424616702786870517136329350998952983633548987082319373436567666797871263499726498748512065850051170690253780742561263105822717416246219136947266459434330062075307760448193892104835556101030021176893073859592570207209253798452717193534700836045489064724300453500489466813380282410654242268903477298586689442047471712634863132172586735349950549829530768243474342207213615519434709899642077444878031765402511205345204226708776027711841913918099022523793745729181282805157491118944272161302570841558324545698224753021505016476681993769094254939928696⟩

private theorem sub_104NNYYNNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722439 8 0 (.pin (.branch (some sub_104NNYYNNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNYYNNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNYYNNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNYYNNNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8392704),(1,4202496),(1,16809984),(1,65536)]))

private theorem sub_104NNYYNNNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 16384 1 29470720 sub_104NNYYNNNNYYYPY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 32768 1 14754304 sub_104NNYYNNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 8192 1 58726402 sub_104NNYYNNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 4096 1 117443588 sub_104NNYYNNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777224),(1,33554560),(1,8388624),(1,67108928)]))

private theorem sub_104NNYYNNNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 32 1 125829336 sub_104NNYYNNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388624),(1,16777472),(1,33554560),(1,4194304)]))

private theorem sub_104NNYYNNNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 64 1 62914960 sub_104NNYYNNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 16777216 1 113246352 sub_104NNYYNNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,134217736),(1,33685504),(1,67108868)]))

private theorem sub_104NNYYNNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 16 1 235013132 sub_104NNYYNNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,512),(1,2097152),(1,4718592),(1,8388608)]))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 128 1 15205121 sub_104NNYYNNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,524296),(1,33685504),(1,67108868),(1,134217728)]))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 2048 1 235537420 sub_104NNYYNNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,8912904),(1,67108868),(1,134217728)]))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 33554432 1 210240524 sub_104NNYYNNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 67108864 1 404227080 sub_104NNYYNNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 117203554418307525323455462547941875767340776992745305126322789706958679105594275604243181729327349427446559250888892724922424604882495090967117530201749700926248508481266912056198213404789639031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 8 1 460294 sub_104NNYYNNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,512),(1,2162688),(1,9437184),(1,268435456)]))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 4194304 1 280036097 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.done 7 .triv) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (pinCover (nat_lit 21686553211549779288221798275256390744142246700042832996908384529945741633673032827925209103310491172996471180810194170455662140627481116703175595373323486583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 8388608 1 2295555 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 8 (.split 0 (.split 9 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268319839730714130106925222470359613774646543394274965160531149273540949612087705510876441193592850234061304637142469716285839322802536667884014257518337291440385947282177899293535743379198283846317307247790199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 9 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 308583780621107525115393342246627361516359797094491199593221393128530178532382417010475232419599099474258817488299324491480543173010035183938759261811909859712675085474930183164106275678014895880249265158595217527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 2097152 1 404488961 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 115612968235985892661687806691759259164928736816530740786813598133682147435554939709652169685999574744314537791889769289165731030182516169160869794445821869301141007788034945085467094168636491639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 134217728 1 270272001 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288966868926672503582875137591047616920021770773496544466075702445269316638494295961095643000161743916359517538257324848672988109347575760581261284277779467705550624072803838544608538777492520088901940435148856018899681357526979509479704991372513697367747197172976503)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50579672855455000438982773300258958233753651504003846693040037368205804307099933199061757392322144254240731302785659390946285616034407869657258802677849043070109614709615953527))) (.split 19 (pinCover (nat_lit 3288966868926672503586371097542046099418979721440141811630316453386805611667836492496832181832709509411119695137934864052018194401373102228451753973484974002248220512735267350045964732402495313380575479215004034106800674632794126287339775256794901754855744633745967991)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436849889662253701619869312779982340947589476809442914016133933831171530995436924704221901792668573295938901802949577338629408186258113366494184863597165096560149031939947797890454386408844087490536127188286000740470741470949767736032420518794168951))) (.split 19 (pinCover (nat_lit 3288966868926672503586371097542046099418979721440141811630306016649189411427931902765160443259887371057925194068687242870512843666804505907875338608805415081522018948871123961354442725615182901084991532983337472714158689568327508759274493997153111045092934204179090295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938603340773976585917683947271831714248735046844432026683414407935756387404954931795681881747016711049737709431605439495106369498143061319539341632256680974628853530179122536709936609945105008759)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3313150273367175200417238569093135311188932163430323388641733840912820875669773118739422000921027641147915573861986252043410461270780685473919311487437189036938021402767865865458560792711780570090840303506206494328295201110480240778538522041568374989893088862680976247))) (.split 19 (pinCover (nat_lit 3288966868926672503586371097542046099418978035887874361208789638547176673760577882663835161878547746234949129202987577073189185144061924488909711600474940421602149704484884807429170617043542121361948833453902522807816770246195485917102318743416850265753071304760101751)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7639604396318140001445975453282121286205122826687675472794751238216216652442185048251568339550018307547893025901066074951093429954595398193175781365543306430805345078394651461082117161248202419776620129415762999234715020228875572422155198432771628469822866115178561071567597733300210807)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313150273367175200413735834548608146816471086484631485759406340499273992257540528087114539782800064395797637223347277470842496221938120611941491917395610976802676332622943217356884011562140352019730532866991462727922959905744242489882771822211358873557808319176444791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198537560703638206201981908177294078926067708145038378951750125141643646613595476067756196005277357927743679795622304058752717318789682343152579669234673227400615218457962024951683906617804663))) (.split 19 (pinCover (nat_lit 3288966868926672503586371097542046099418979721440141811630317737580076667383582601272286234746047730439423173540350170115142915287197548616224566937780489092830142192757804127027251048432209218456109366248072129861455134163710208080482923433101256457172695079063128951)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938603340773976585917683947271831714248734988025694541049615181136254022534032676313960919708654778137168465516155598174030047255723464471337374977871986479190378323619991540764088464083109087351)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938603340773976585917683947271831714248734988025694541049615181136254022534032676470279914018081117785492294038453633342372541212860616744995732822882951946217595788113586751690996407808199034999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639604396318140001445975453282121286205122826687675472794751238216216652442185048251568339550018307547893025901065939324318787930453052012308027099630039103948986362565634946494820933364093208209435332039427432462793066659290309197660751034860359114259632610697982313511508394537192567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618589062139874628981546247835205927716871770469007020417048701641161893763246754815941516127432278978058023332569644677623074409820149544921901792965616571745977975004106783422788440410622619883038162020138524594093432027084491127))) (.split 19 (pinCover (nat_lit 3288983597130625345243106612646824785185931033912555860831503361095079663795112806040234292970698977349841081155307587505096145278454573858222672152217471364027169004911681594346170711623125645569461325059951516738994553746877221623612715746542633384898637597870918519)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618589062139874628981546247835205927716871770469007020417050635796904614803189778612664272615238919681817724028150274843754969406969120198156749560714448584778938033950577141673988665677645396377863146967991443015151940757468481911)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618589062139874628981546247835205927716871770469007020417050635796904614803189778612664272615238873900183486758289187483351950292203375521208595932912270121864342977546310049893299572835245456339262349755192383850815802342189566327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17615769682987218580159587005863317754842284284743129717738887775055299685532634139677716862829798685235832692304585549845799166333166676267071471705091756819667189004226333096307998886925273800093044892835484989469383271183380261114216813893471962532373307178329698490516910450331290522211265524852591991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639642968930281362261839942154618784980391196642239755699523293082053432159795197562741463357514568791452549269114706258104294626397709962320808684098626129496539099941215924395160461218238472064127234700051387782785665749020951150638036194935961583566129272868447163949465307003489399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50579686064525038652372988163839207567628018165911929386228048218003778808990404625631197694807306465028115135199061957621633913295007841735446788868272542309376226849200866935))) (.split 19 (pinCover (nat_lit 3288958875643474807906813979796559766516921718101505819885806931842650910863952781055330135990228359154343494450454071647638860488619175513163652758481302084192162342801996798316044976131784022151318627891039753856432478851343349015837769826245384360717259638540077943)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174213122716504170004679439084147734895332373848724363175499252480441473658983221725821415500641854252238756366230380979835269317177038121761034680397553656509784510933113652100374192287069571191)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174213122716504170004679439084147734895332373848724363175499252480441473658983221882140409810068193900562584888528416148177763274314190395419392525408519123537001975426708863027282136012159518839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313142280083977504737685291296158279211985821060198149370894879951993276283340331958498455188388689220237223423879689280484723608717102022708892054390864366939980817154617562785211793761473657780364285014112219501063335604544722446241762583405210009196424653370362743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174213122716504170004679439084147734895333107102605549231134227637139963076080228590529269388554881234983500875689140610698646682754958478923598262725301133970570315086429435911289715992795089015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 40619309248414088878434652888111139420014336452312282148289250457235829524086148153907976236625947221496790707748995648790324538899637586308453667992666739417763290941339381644872057665033614570778039273163284178331058296677815282722429415445989848339136702143325511736631102481411583729718600558043070248822184068190375543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436849836313190840039375766222328860212124694772399638175212479603439125083424260042872754602568930514382250070244939571016241838664919241614006464155468935678876550760328983687134564528221836602915240539638577477472873737474213330341897402540690039))) (.split 19 (pinCover (nat_lit 1426362009809258254115411868020848193545600581526129615997973869623587671925123555216323403119494741025857629269677005967650737761295895660271932919104365266808743018369148188231973780962666572389675506424922399294627891834344530752172923745831750263)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7639604112665868383437462602886933477849098282676170752593997528059159666153620197351529325569875902420542346623561024008353036549472558153310125270325901607393312152774875352500050001718150708207673414608855480117250492981283881679441587179347281394297559159985992863633537776515353719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17615727736350778159414427201934381505809515056105432412420621879787120237864291770963591949902851525418895181688205001927884618465034622246613337030879509168167194996215349614637009546540916685656522422699970028966659911331428039851378189626275948925089656195887501393317211307230489235787369150215163255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015937747326228115551682208071895484618446274607201197700000407962671623738307621155848025029834754229000508490286624060488280252612881960477433770359546267152952089773361302341877906548961368868983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639604112665868383437462602886933477849098282676170752593997528059159666153620197351529325569875902420542346623561024008353036549472500140133609548467838131449349235519587825527538683808190217219638054612627792584221175026561683917093956035261786316007837211966662074460557497102568567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618612752047434547119169008574415425606041412669313633423805501592836800378789339173316015218902820918521175853953570677989694250941795063690080992390302824275614183190558196840562383677531803257962880474684601528295650910882498935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639585991655881950029353896941668355175265799806325526920414606528931444684446252882282777489990618505732542821086827438099493054039124099803264053489195312690019471803054195176062785682343327278248109190692872393276224612400155831981013291142948690479232782656148431965387752499383415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 4 1 984835 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198537560703638206201981908177294078926067708145038380585686821370288921048446383222277787298482747699348282971855115709375461084544889416005329310283867386524863417783325498586970460762212215))) (.split 19 (pinCover (nat_lit 3288966868926672503586371097542046099418979721440141811630317737580076667383582914006336405258515438868959191633877888599759936713382844914339588140143110828532948605666698357098830938943580206645300117652561155838880893534796240372970617263576057054318989333389380471)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938603340773976585909361920486432168899415054833395026123703159135197455686504067021582287871344590230816435846765055778841115101005881636712690549492337262972886591908108646277296836116577060983)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639604396318140001445975453282121286205122826687675472794751238216216652442185048251568339550018307547893025901066074951093429954595398193175781365543306430805345078394651461082117161248134067148508240409869482370673402095606667419087967987173962812668645014510355095138469380618783863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938603340773976585909361784859657526875272708652527271857789891808341096970676172251668372794226249925286359707120521718010760115049022800351805244592972530448089380417190468967493926890592864375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618589062139874628981546247835205927716871770469007020417050635796904614803189778612664272615238873900183486758289187483351950292203375521208595932912270121864342977546310049893299572835245456339262349755192383850815802342189566327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270262047258329622650437997211759477298329149287363847608580357811381280721148692580749372317465328122434674754040922698431722422940769670242464256838591728928533506636734374982902483505915616641528630879176951927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639932839069308017290670531389533620994357358688836516679539982560189830730689600067379610936827831086319155099044064896479275894252545731065885346116503793338626431812887856894105814408401764700823774611667254994230001427395772279909678901595022928563811803092021601245707283625217143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 65536 1 919299 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 270241428524417015938603340773976585909361920486432168899415054833395026123703113708470354634603611560057892726523303702414330680528509085692296690471068697555184500645371815326345159191746849885472259998977951863)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117198537560703638214526212686506406758451640443563681381281936559018055811963222927886906952862085342695061370733583956414557859806841071541504307230512787663812446215510313123083155449479497591))) (.split 28 (pinCover (nat_lit 50455768011964538506011043002901477749955092080225766999983264089512307258565143145011051587682693585886338916146398188856500722629479873505343979978777460425587293202784978551)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 22042595012358528341438561954753060989084957884394569600189523437413246738350688443465690430176499397065659177417094824007554130584782911936828488770650703223))) (.split 28 (pinCover (nat_lit 270898945512112964296034180792934353691508704460551893004021680268416407424332449073157185071995655277248105167531594094639979355231838041588603358887542427443803681635715186925004006814268415969259047499467327607)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270898945512112964314943950180191345650185108232484848444707599469546761417719542290039961607722490845043325183665379103498050111311180881715823489316062767051810947109462308997285585466971694965984410983148423287)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 22042595012358528341438561954753060989702761645705987376203056254496469646145878810823965024730685606209895516798092874084446635691494549579659520793587025271))) (.split 28 (pinCover (nat_lit 618585915914395274032556184866092215712856468219449374615957428738735571812767851154642268176356734701139536686879549046178891448629556359489556680179803889901618206095248110878043721281224809539770517017740914626402858880096012663)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 116628232483498780696638138440015598206749963995671575203321512954165754638595778960658644241733784674582325054378526728617195406806395293126394525725859750996252171606640481142961108204839503735)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117483690099306066964411507824171916084541445748314212708577959102003082931815566314469082260509402148638118174372937209402090807327955948950115261925462381041073318278078846320797520009449572215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 135822833109114482744142149987566884366671757132546930072771606274865337828153210612757717061087887809846297500582090910823851274835123235253852578984077845365190711721726571310147805529338611575))) (.split 28 (pinCover (nat_lit 116343079944896351937668753502244414720434963384167823427721657820260311548769010479237383007529173812384873920611498851025034275404039157140955548130014032642718186515747652791466002409052178295)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 624650439712467069796105520478804456311112487583927284535075168013762479230369402469179884732312528764880967184304872240798307290810816715797351206104233909886102687000286226993692324011740485778934570521404076804157944725049051511)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 266296326598241325814919948467485865408643712065249873490087653734739330412280491768053739626856438150895196143174410000430139068652658414081056607915407712770093535649745366653992378902841450105874594230809659511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898945512112964295749028254331924941499604780380475749390319626074934728495195196204877343417644497028887739043863426308517135311772402592859064063642858372564874767746647288273330318537912713439115853510740087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50826763614175550418160855848566731672456421854951090881363865576354747056789848074873998712445796855461708896629542235423036781671806268357227788265318563319821546864293512823))) (.split 28 (pinCover (nat_lit 50455768011964538506011043002901477749955092080225766999983264089512307258565143145011051587804525187866976188448061202100372094679580703267196771683954035099415574890317874807)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 620102046863913223021402428028785908621658294106403954310242669693898446982644760088407515375729232195908929108382950782630453799069465449144790656699035040827736776085838963452408897218976423621466915518847278573540359212441536887)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117483690099306066964411507824171916084541445748314212710065434551257796321190334870181148695862775478190331175315587876189722334882247426540026216559920721439716568470705681717934104084377372535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 620102046863913223021402428028785908621658294106403954310242669693898446986089716488765725931657629053902125100731007759073403388195392134039899515974605262162708969391930230336113483704009208647921990461085277539965371017937029495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624650439712467069798735588429588249739697447819619719718783300448587761342095101142261308350642857531349511356387968554854316879918485481265711502398885432342036155123306135325482648940108422395678988923949390903077409134592919927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7639642968930281362221534268087114290530237826509201638863216855116314840540448752123405832881546219956343746886542617336734855268634118488941324501088842609976507446671770525494227595214875408660540559245904463006132598687425448634461325043402552860931687051085395895487365001458748535))) (.split 28 (pinCover (nat_lit 1665624022823419244586894334700221711886221613399958778409501713962682498358092359906858983919472097648277568438103564948129813594309088525708011226599002414982160260529283540222552679843223965467125034236647921139576400852836209201524892545471023735)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3840667509005771486355797267956187049469758355329331516607946981202147386470140304091068658173281595023441275717727534361505038790981251149843864477550752623984006759314101058920458268315720122308007049935899319155425107187662297749964277469675492913754588767762778999)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840666278945914417805307809219670235561565391151435058525532805841399350079606878102352834840321980284650166544503821813805182633317429076424050439648658009548907309974025397893346598975223921854936989950875997109515706756917971134935194122129287206713414744228760439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349042287132521142883004148206163602775542293770115656670763460891087446818264462104136840985816258363250051004779383359662286931716471674930010672771002881701641840494089171024683211392588457521247547566218676143558455253338487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 17548799741040811138121337401999765473685186375932934570784349101339834513102545129662767993870723911980064673171638564895914674528670915437129870983900573720272404289064398930348165516198866448580418500779513105906412124451837465003691919783691866121043311449628955119163699007902296404062534553513758071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 17634568723203496278799736928188412428236395704520189240932366052944985891259750692668626951584284635202351764271773180456304427274383147325226146765552772633772521844921796282120771303743250096798558690924270455050157147458065437133908244507003591690052248191044622358756281187288239212764508732462337399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 623181852326400342357752935033776401223121668610523716914894655220073204156887564300080094012974705221395362152787715946409011014214183203083225148956965905574692827880038853639666376025108393006739473692262439508531879728277686647))) (.split 28 (pinCover (nat_lit 50459645964802198843748666814643434236934844756592406257161772486611505303939903612130741080454328674018977253470142829720835678304576151778326126592518176994044676057784911479)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1440455477606669290904162539754162779035429975416112318870515415069865975380512581493425529682558837032212254677334640555933793854074622976283842458102009466343678641305707484660543649335252441109368649623469294851509482583242616440712748259762244215)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117492632049746846469119222332559402612104581656526329331792018629422271835002787588719014147893049784312802955819875737441181226495914856613601673480407796841885270620202124336024520520691222391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624697983275918291300941578393890280617473377796765767530541117585942751604192433728037950505766491889261076646973209989230859177610620370351478891189002660221784155787452263352533468356363879322700650420507300583266951340537416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347565310562612878476081605784043296548013431461057028265583518456947616556483317969851670344579438547250319253920707896936590941522467119464288012807392466991354405200696966271546942710623457499645606658297230903680234279930231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624697983275918291300941578393890280617473377796765767530541117585942751604192433728037950504272480203906590618284912381981237807117587886479137278870537160546281278863806638282735804018205606092639812724426156140883022075820247415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116468425851793178930520385772034619506371850778514131984722238207025067558765300341640294119819137440268415483098535308381636687477389388899029925228973301037904413169790658144219439222913763191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 135823154409358201405429882708771219809016327972365464077626205206423763585192822417173898471649395602372079924405858638178680905183831864091920145817734308803653197585767372643550118802384029559))) (.split 28 (pinCover (nat_lit 3321211408180676099337545627145470256056051579885333005306678462825719693160542763088259798239425033304835228916764054739091702302476773355130565080481682184836437613684525474186551670392200822370740736318868720474890469947983035973071035779932523440695709014819408759)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 622284422753977666344112413997635650515701760116967240219064169129762761001239810125786963201202229261079081975471078714134277545245498447273151875831216390000941254342524919520312108763548170036481620251146976625358552569611356535)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270898945512112964296159487539154567283589557664434949914825438047986616271159069490812823987596722406533151752207837585683001197929809073647419959747147669587732053631427120029480562690583122296250687929404885111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116628232483498780696638140327025603665805716573298853145393327560999394714188504603640048230106256259363492092769798355430314351167013957466208970559793897953210862372710377405520795022278526839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 8855973773660502329077759874951861483214406709592122143307421921095761885683357402607009361864305427502619589019564968917636602896583649890612303844615524244273824244513815354130082535177644423832037941601120928071356892196057601762920583585914840779287976764259436118216783053824789623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624650439712467069798735588429588249719077084500991873876626624902448466876335765404628545250857494147579485554640820796024252805636160002733813349819005337849164067743307164952241995956272843369341795924734730577232297770109438327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431394706107338162680498756353126586171233194534975062288927763456457053915460569613891567951031726490466701654425955861111926686183684847056835846997604625506830613237962430674089804301102702902240331804799780164713244081334053567199304578396850807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 268947013282937725955375491347861770677382883984181071640044293929901057776333582727367617985130729529456453011273059720625636542957743300385673281927623602675937882671072764034333964952589806716231358793464154231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 270403331 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 270468867 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 2 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 270468871 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 404686599 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 406783751 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 415172359 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNYYNNNNYYYPNNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 419366663 sub_104NNYYNNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_104NNYYNNNNYYYPNNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 419366671 sub_104NNYYNNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNYYNNNNYYYPNNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 486475535 sub_104NNYYNNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNYYNNNNYYYPNNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 520029967 sub_104NNYYNNNNYYYPNNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 11 sub_104NNYYNNNNYYYPNNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 520032015 sub_104NNYYNNNNYYYPNNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_104NNYYNNNNYYYPNNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 520032143 sub_104NNYYNNNNYYYPNNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNNN : AttachEnum :=
  (.split 4 sub_104NNYYNNNNYYYPNNNNNNNY sub_104NNYYNNNNYYYPNNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 520032159 sub_104NNYYNNNNYYYPNNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNNN : AttachEnum :=
  (.split 24 sub_104NNYYNNNNYYYPNNNNNNY sub_104NNYYNNNNYYYPNNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536809375 sub_104NNYYNNNNYYYPNNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNNN : AttachEnum :=
  (.split 6 sub_104NNYYNNNNYYYPNNNNNY sub_104NNYYNNNNYYYPNNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536809439 sub_104NNYYNNNNYYYPNNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNNN : AttachEnum :=
  (.split 5 sub_104NNYYNNNNYYYPNNNNY sub_104NNYYNNNNYYYPNNNNN)

private theorem sub_104NNYYNNNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536809471 sub_104NNYYNNNNYYYPNNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNNN_ok_lit sub_104NNYYNNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNNN : AttachEnum :=
  (.split 12 sub_104NNYYNNNNYYYPNNNY sub_104NNYYNNNNYYYPNNNN)

private theorem sub_104NNYYNNNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536813567 sub_104NNYYNNNNYYYPNNN = true := by
  unfold sub_104NNYYNNNNYYYPNNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNNN_ok_lit sub_104NNYYNNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPNN : AttachEnum :=
  (.split 13 sub_104NNYYNNNNYYYPNNY sub_104NNYYNNNNYYYPNNN)

private theorem sub_104NNYYNNNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536821759 sub_104NNYYNNNNYYYPNN = true := by
  unfold sub_104NNYYNNNNYYYPNN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNNN_ok_lit sub_104NNYYNNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYPN : AttachEnum :=
  (.split 15 sub_104NNYYNNNNYYYPNY sub_104NNYYNNNNYYYPNN)

private theorem sub_104NNYYNNNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536854527 sub_104NNYYNNNNYYYPN = true := by
  unfold sub_104NNYYNNNNYYYPN
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPNN_ok_lit sub_104NNYYNNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYYP : AttachEnum :=
  (.split 14 sub_104NNYYNNNNYYYPY sub_104NNYYNNNNYYYPN)

private theorem sub_104NNYYNNNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYYNNNNYYYTrie [722439] 8 8 0 0 536870911 sub_104NNYYNNNNYYYP = true := by
  unfold sub_104NNYYNNNNYYYP
  exact sub_104NNYYNNNNYYYJoin sub_104NNYYNNNNYYYPN_ok_lit sub_104NNYYNNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_104NNYYNNNNYYYTrie) [] sub_104NNYYNNNNYYYP))

private theorem sub_104NNYYNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722439 8 0 sub_104NNYYNNNNYYY = true := by
  exact sub_104NNYYNNNNYYYPin sub_104NNYYNNNNYYYP sub_104NNYYNNNNYYYP_ok_lit

private noncomputable def sub_104NNYYNNNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNYYNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722438 7 0 sub_104NNYYNNNNYYN = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNYY : AttachEnum :=
  (.split 0 sub_104NNYYNNNNYYY sub_104NNYYNNNNYYN)

private theorem sub_104NNYYNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722438 7 1 sub_104NNYYNNNNYY = true := by
  unfold sub_104NNYYNNNNYY
  exact joinPieces sub_104NNYYNNNNYYN_ok_lit sub_104NNYYNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNYYNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722436 6 1 sub_104NNYYNNNNYN = true := by decide +kernel

private noncomputable def sub_104NNYYNNNNY : AttachEnum :=
  (.split 1 sub_104NNYYNNNNYY sub_104NNYYNNNNYN)

private theorem sub_104NNYYNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722436 6 3 sub_104NNYYNNNNY = true := by
  unfold sub_104NNYYNNNNY
  exact joinPieces sub_104NNYYNNNNYN_ok_lit sub_104NNYYNNNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYYNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 3 sub_104NNYYNNNNN = true := by decide +kernel

private noncomputable def sub_104NNYYNNNN : AttachEnum :=
  (.split 2 sub_104NNYYNNNNY sub_104NNYYNNNNN)

private theorem sub_104NNYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 7 sub_104NNYYNNNN = true := by
  unfold sub_104NNYYNNNN
  exact joinPieces sub_104NNYYNNNNN_ok_lit sub_104NNYYNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNNN : AttachEnum :=
  (.split 3 sub_104NNYYNNNY sub_104NNYYNNNN)

private theorem sub_104NNYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 15 sub_104NNYYNNN = true := by
  unfold sub_104NNYYNNN
  exact joinPieces sub_104NNYYNNNN_ok_lit sub_104NNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYNN : AttachEnum :=
  (.split 4 sub_104NNYYNNY sub_104NNYYNNN)

private theorem sub_104NNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 31 sub_104NNYYNN = true := by
  unfold sub_104NNYYNN
  exact joinPieces sub_104NNYYNNN_ok_lit sub_104NNYYNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYYN : AttachEnum :=
  (.split 7 sub_104NNYYNY sub_104NNYYNN)

private theorem sub_104NNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 159 sub_104NNYYN = true := by
  unfold sub_104NNYYN
  exact joinPieces sub_104NNYYNN_ok_lit sub_104NNYYNY_ok_lit (by rfl)

private noncomputable def sub_104NNYY : AttachEnum :=
  (.split 8 sub_104NNYYY sub_104NNYYN)

private theorem sub_104NNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722432 5 415 sub_104NNYY = true := by
  unfold sub_104NNYY
  exact joinPieces sub_104NNYYN_ok_lit sub_104NNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYY : AttachEnum :=
  (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2230078604032156841737146385576364676676583511)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (.pin (.branch none [] (.split 3 (.done 7 (.cover [(1,67108882),(1,16777220),(1,33554464)])) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 2 (.done 7 .triv) (.split 6 (.done 7 (.cover [(1,1),(1,65664),(1,2097152),(1,4718592),(1,8388608)])) (.split 12 (.done 7 (.cover [(1,16779264),(1,33570816),(1,4203520),(1,67108864)])) (.split 24 (.done 7 (.cover [(1,8389632),(1,33570816),(1,71311360)])) (.split 13 (.done 7 (.cover [(1,8388608),(1,34816),(1,33570817),(1,2097152)])) (.split 25 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 14 (.done 7 (.cover [(1,1114112),(1,8388608),(1,4194306),(1,33024)])) (.split 15 (.done 7 .triv) (.split 22 (.done 7 (.cover [(1,1),(1,65664),(1,2097152),(1,276824064),(1,1048576)])) (.split 21 (.done 7 (.cover [(1,1),(1,134217856),(1,8912896),(1,1048576),(1,268435456)])) (.split 23 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,262144),(1,134217728),(1,268435456),(1,1049088),(1,525312)])) (.split 16 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 3313165894525834620993763614186923199723049830039053039039715743619536989850281975891117002161451683013117559909526082324667070528587719827884324586632863970125859005268517960158742638041523306703125553066746277072546809378905565549889972625909327873892483684674898807))) (.split 28 (pinCover (nat_lit 50881106752913383526314551220620393018575758236052718364985836418310226429050124056665712575403061180974392966862372652259899192679766091494434393723227533495943873565894641271)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 50881106752913383526529076147500258151649828454263546616831218796097774355146165273589282984871735701989659554726647437340280709310315734929670866250907200126741274253198624375)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775152926837017400384396474601802574827000683174916713139125361289302646313529850183274584094454119994034031013492400838787416799336827314286281586424308959785502682497943671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818209545283842759142372479496120018342338910386528683521197430924207559629483285377386339452832345973318245096461079009315196063639698870158042698323929417910135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524964572235291422308203924075766021011037163498867639526444041763400963400489089459263536534056520366799916553682480978758475875125517908770305350657551484329242078555342519928951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201383787925751404163437354899597202177512852504590087713766931182153027073728240006953617782040417145100354246149495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818209521721173288280248528587454694289000692009343355224175277667479649046700790454705027303853533207324958578882113495649060438518277789789536076404448578242423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 1 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25552192653775495414413988754918729674372929954087439023188219908319077275064056252907060043171599669801680366083675273361698958312028624782620261793893975415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 135568990347269623126348340648505304530872911151098688898558684027023769434055079333092486617953961523951784352074110205321268178185664741221063201924729098211986357728468912636763450117441324919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 7 (.split 8 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58919344800789732587020550979598138787203201003128069787315059295600519223931692830698027428618968949352360680732975810046906535541550138237939524264938936747452265281909687927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 27 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135568990347269623126348340648505304530458055307091544406983981115944726428184399475408487528602658097931350429984126410834420758962882115918213943958085576600139316009611907074951924342961014647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 264982566783054374486389237306356232698119586522144616613230413278874853197140178587862479390517060602638264593898332204552259961729799265266390791544204411235507318586677177078951861954424121747244951906225883255))) (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775135943746968264953205183244453079255215036277744689569737943891392861689781219249282328441653516562352236824978935431582439095563544056959035579250060193610912720805300343)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397672888284588316507462485486590466822585932642950169462490164235865932215527543337375917572432646363652760865069080363799949658755615164023)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205636748201562053934281588369761996455682438394315205381466420518098421429202442234644066532945079378163785051346640134791157756570924942689330928741942229995223069826959756672268709006470495181524734616857450121591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 622284422755770256648848413072612795890517820804509739443092856431768987064550776784403665782527585032505894085818875422415962888806035933253340347730569331323441650208700680945234349979800389517270860412385622579289829317602969975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542475944433012029653581893282632366625686592210366606284491428286550206848417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1438386145904970260775624632596292181290339723676224822490911336045305989967779595562546976756842190446066219842558268677442558912195517553111216854142955692485711997399247303473699069663577198618028770428133733780986205407744505236368456603125680759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476563979458213264583671433427432664626200446723446799095712735029014009471212751734603696110325378377376184244256809138479322316993200484767626807947646265575843825483864057098381757253495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491778466767638892762772447299602850802858587132791549634539006853737904934945752095783317814866900077672270292464167052831942076255688559922422159683584582972480084502675433319928070488197239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20))))

private theorem sub_104NNYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722304 6 39 sub_104NNYNYY = true := by decide +kernel

private noncomputable def sub_104NNYNYNY : AttachEnum :=
  (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 103475806220865047497637367237750549177649070167)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))

private theorem sub_104NNYNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722208 6 13 sub_104NNYNYNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17862986058089220938735762126023099396917297239)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 3460274687733240700748092347868996585245239837787684967)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 766271908090906350183210882572524384013279523425484903)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNYNYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722184 6 7 sub_104NNYNYNNY = true := by decide +kernel

private def sub_104NNYNYNNNYYYTrie : Trie := ⟨16424616702786870517136329593075374069235082134808479767877335108582319462844961461990451195582382160630380961468373800937951690758809134479860935171115388004960223706000440999055926797700172977339276609815472772423304104157503415572908462954753234568272617373735274945832519341468771017124489927636911372296741237459409467751176526922699781822218818999051653019338369801030309749873081980930457252857946507120688581910237880759840552342484384423439949206114704617990563434041158627588893561296604528208990339261720484633234524008303966308643436664⟩

private theorem sub_104NNYNYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722183 8 0 (.pin (.branch (some sub_104NNYNYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNYNYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNYNYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNYNYNNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33685504),(1,67108900),(1,1040)]))

private theorem sub_104NNYNYNNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 8 1 100795444 sub_104NNYNYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 32 1 58720464 sub_104NNYNYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 16 1 117506116 sub_104NNYNYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 64 1 29426048 sub_104NNYNYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2097152),(1,32769),(1,256),(1,4718592),(1,8388608)]))

private theorem sub_104NNYNYNNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 128 1 15237377 sub_104NNYNYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 32768 1 14770176 sub_104NNYNYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8392704),(1,18876416),(1,33570816)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 8192 1 60839936 sub_104NNYNYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,17408),(1,16779264),(1,37748736),(1,67108864)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 4096 1 121654272 sub_104NNYNYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8389632),(1,33685504),(1,67108868),(1,134217728)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 2048 1 243401732 sub_104NNYNYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,256),(1,4325376),(1,9437184),(1,16842752)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 16384 1 30605568 sub_104NNYNYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 16777216 1 113247488 sub_104NNYNYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 33554432 1 210240516 sub_104NNYNYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 67108864 1 404227072 sub_104NNYNYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2098176),(1,268500992),(1,9437184)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 4194304 1 280036609 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097154),(1,512),(1,65536),(1,131072)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 8388608 1 2294531 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,262144),(1,524288),(1,1048576),(1,268435456),(1,134217984)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 2097152 1 404488449 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,512),(1,262144),(1,524288),(1,268435456),(1,1049600)]))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 134217728 1 270272001 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 50826882519790503560141896262872006914663220334316376660434572056632812683287430273838753921832378637763736977213430062868207829845814332850713281578005439927007395188197361271))) (.split 28 (pinCover (nat_lit 269214680408917032644836934317942436534378765080809121138576868852726532426001549248421249721793092224101903576570964922307544771709427729107515606446556146909865669495639094135986575783868635271629545147428243575)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 722347562415948305199923078026824838231780467814419201333341508714443615090119446460802009994711088758892268860791314057880315489364687815678598751116230128695728175454495051455236931496486748284231185651543006569702827716231432567)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476632031513551322222578262782194205406363842909775663021856990288081346103250121400684574296970082563765157903013424979600977705388292778680312226973369108573007640519960366408265885812599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269872839188434151250545280816063973282714450295558464841711333762115255945190736971064970274673033980623308732912459769011228666985410151589481823025797627253136695782081719459310009625739728442027964901507532919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 622282919748118098918596225682036051219574023792147020164086544091668086740261939081629649113937982878419355053083272213475553558917214014316815759390255760577122493089287066821615159548722646333523326183191540439814104016392292727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269214680408917032644836934317942436534575630534357050435597701121036299028247553259441564724134095678483030205689459819001398197694191079753230904390104638520290895696704516604111221233672969215034873975870326903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542714920945755604725669530112998828826113038435778087524755526723152387454148169598766225197136707001364747927094705103444126092215189747358611575280238014104587590985294050786085049891137222731987501931338750951459592299034246783397491968631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 1048576 1 269353731 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621122544259072236057243447352739843126159262455503876086164964341373461705386253070044323250229101902788501927354739293393052587813076396116847419336437914490385864764807857834359))) (.split 19 (pinCover (nat_lit 135858476632031513543160198622023798826928075046762629627225716912421519565686787513297260479523567436842572830301316039549913692801973605431091687825465145938265549919617944938838686531247146871)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50881104865757163094290553956595890499656096931559561262237684842247555596862172508484897215269596544774296633518255556595705612082407045459948848382916206198868038667441800823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58901831787150254643687419776298783920744819544578463146832044267655885390098720037978302890241339140610089762984016711138566280648823702496110897761479991692379127219749127799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047859237632506668139368722505292276845078577003820029961803571715642503039068273746244469425902091997698133257365848923194310977880925343480082274194275954285421902658129777378316972890934037252151300986531803040119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270529714384308929338598153323645724704309599726386601456033886749153081362447068572932606177306325328081250732424726450761091227034755691900226910516590844255041561877309359937308195655792549939680820538468010103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811238250613196445847764071766870621130487940045611319042569947636692701539637374775234987722656637555979694849061226654866563525569970471284594812466540237479194947929472854888179304732017403299816954892678072695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613545158598798070627019632823691213194185155364301000676075595182010527355310566281623620946125050711671471878498526526083188262804207076588534920049591671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 268435456 1 919299 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 612524353264400021403747719303642194677775571587321988604983015138045296987903250651088811619223993065729781756625999265425188967005385795766767146254424642991599010826315664338815048862896578847060922845861767385012435255399287159)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866492956064328245920581593722397589672592275904637719442661745826947876285827798789750035333491280855077856352445991031))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503137914495311170501509273301839270570903465840728326029300929140036038373397824525077254047796628425561296570797872677584674013482707931584335015829199201488271401308438610965994072364588238192973991261579512695)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866504023449125353305428695049456968390050884602177459156201500139604281090084578607515655798627933114366699872597903479))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503127477757694970261604683570167531998081461256811336017343269833008296574578900783185034225228190933334971681908922829356760715734084043021784941800794472390432187763198952575625168272202541897076199540256148343)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740978927431405000783357345162848238417408142226516485040830184202773334107212698955253025803766708864243685767858686071)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866504023449125353305428695049456968390050884602177459156201500139604282209758300754965527453835561077128601576810285175))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248755964740889200081611099655682232594250663468842250616741838350300565006332571970849073709941638596034980156559373281456547983173948824478170533190943160627736686843307045314581105493250467593577347511618784699931735671804791671)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740978927431405000783357345162848238417408142226516485040830184202773334107212698955253025803766708864243685767858686071)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989994816202108168204446489907617135104124706992722954988259034697549122568682241583209425184249170748751203772467319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654064614096364358753411654884393201856374000183801119651560608975642560456997461165461250615070470384801860855249286748643821880232300644270832174619401424469584732344746001243259307125207795831))) (.split 19 (pinCover (nat_lit 265640093803816433172081349193255608625760613374172610299084051339397061968250374930671605574720718290981645600136658903456658670344686929059272293179023353906202479244990918125856894630468289654872337223858522231)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654064614096364358753411654884393201856374000183801119651560608975642560456997461165461250615070470384801860855249286748643821880232300644270832174619401424469584732344746001243259307125207795831)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654064614096364358753411654884393201856374000183801119651560608975642560456997461165461250615070457570053996570145623607247343802287619537889869563651193990711672768079192136713522780467414763639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17615812100740984346415478392581340957308112796082287260746321318348859725880261042043145191425398983405415064860405249370741676155918082826444205161012927612816246219478205486505260575183596347190558403108382181397094125682153432215138694370581649922096485595984585057192353322746380550841859405639126391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489891825751254417124145193002688770304320095096782925085275659889085021119804347775245491857523852148703335116395894338687960213830564997292057344723062869627392775323977847))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709530984310627437222936677230521529474005980965895083167872403545837660881546138632870616398585655102244536576689976855156375341434381514650314184741013782652636286392208247)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 623137269911025663946716888137253279102966127314206769343476005438417591915087848727952225235682031524324466951906254713036195706552142635328047574877183735540659490737919471049733799804288258013183618073988740764799615387872856439)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698584910742657239868217154945378038904664890800925675207363143041794424091600536902360686969086077917720076491101154044229027240736746929171647321394923869094464730217088544423253913375901852633463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349347896500409823539740989994816202108168204446489907617135339417850825738130220062262828484472823647265110811852580053214502330930486118519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654064614096364358753411654884393201856374000183801119651560608975642560456997461165461250615070470384801860855249283043353505392186955388545977416630123512336554916546716545260462452346423150711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242060735106022889959513767966587602078190074887725165781075939175664820790321819198684436027693266933602962040767357757040024845580706356211583191117026429708713903668955325292606781066360025653661197429966967))) (.split 19 (pinCover (nat_lit 3288974619807166830819767084853377716346699646954520658758628392951156469697625561860337224728422451269694930253799013365488052804287783022628854422374308636699658513348376094149629964711107982350624270852019385759944241294646269807467425552666658368166418310467423095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374913449486197945259214604335638266536737182142139983454813055141681151050419672997447987142647248675197082344666761335)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924516870995052644061705662697645254427378693196250298239356957613733215653505705711394237150248995442650812747679863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924516870995052644061705662697645254431513705896463119745544036982661268301055933366575716187890306100548325081679991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889674082828477385020401446629948781657698255387436911007312044374894267145292568244834363863247551556007938758680804080112230133330357125949421986950383998607773350495677611039699359535657977975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571285325547355535374924516870995052644061705662697645254433164622616221368971129973605366065775656283778170764064788981702147780580542583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654353691387870176978152446143574336443131577832578107296838893441038506637133998990010078875095952963476853915543227519901770692372829950234175886847900437462768734418562303761609542444473976951))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709530984310627437222936677230521529473619492991892194542966049235881588157956726796059830574506349350170079444379951136181316045664817255757121892954271435886099495286999927)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008473893992358522573881613590245185570584777526109718257458634297344939865028557810506104423701079511486528339734759543)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008484961377155629958728714917304564288043386223649457970998388610001344669285337628271724888837731770775371859886671991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008484961377155629958728714917304564288043386223649457970998388610001344669285337628271724888837731770775371859886671991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654064614096364358753411683189543283742210302146359633338391492039586347865779203861883758843647799742167699931316739800946080965281057370264019137391456908163372645974038917078143197719722264695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008484961377155629958728714917304564288280760006585956171616709129269154880384541096836288045118619817991593775648540791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270262037225263512320741779010400090523682755270402621469316010948514257019255693498378086557054133357124728879814973212088789206892693186909627506899797422757960497939529233275458412060751033245371445380190374007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270252986577385049262390493394123274490333120645408297920491092851438466315734217234530552203351993547335633126228218584815035464311953509803209408852642623262401833375397061097244335820132246782876528279024109687))) (.split 19 (pinCover (nat_lit 3289108570243749326150955562465643996207707852536419139200983634501413285817210695571121691222947835700355855168698652721086327443057853566812923828374811799542510913934236416044335139676389482854524662871904639477519496385385155645771988058996662144469246242737097591)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393207531746435298272362037508691717278258567406893879090246449939592144358222661751)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141392970157963498800071743716989423907067159363938329315933965561892375922442460792951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141392970157963498800071743716989423907067159363938329315933965561892375922442460792951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262110357713461881605128176608035811643024132135215344858643026658976652578146000223421125211340785853676853239874599948647498942930444105359823793718126416113244826635563087975701343765382367351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393207531746435298272362037508691717278258567406893879090246449939592144358222661751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241428524417015938602814301964643796782380410311079888329165367868956846545481808517483416313189444951127650201147841036176310921611916753326307121038787236966671126394054132431714022628061231702209865865300087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174217021362851731810935071560861032766448044889273055360908832608802363110697531645038984699642938978221422854648859803759098976920592125628764994455006878163546809601297479735436374736156297335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 984839 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 269420295 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 270468871 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 404686599 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 406783751 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 415172359 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNYNYNNNYYYPNNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 419366663 sub_104NNYNYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNYNYNNNYYYPNNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 486475527 sub_104NNYNYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNYNYNNNYYYPNNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 520029959 sub_104NNYNYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_104NNYNYNNNYYYPNNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536807175 sub_104NNYNYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 14 sub_104NNYNYNNNYYYPNNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536823559 sub_104NNYNYNNNYYYPNNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 11 sub_104NNYNYNNNYYYPNNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536825607 sub_104NNYNYNNNYYYPNNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 12 sub_104NNYNYNNNYYYPNNNNNNNY sub_104NNYNYNNNYYYPNNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536829703 sub_104NNYNYNNNYYYPNNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNNN : AttachEnum :=
  (.split 13 sub_104NNYNYNNNYYYPNNNNNNY sub_104NNYNYNNNYYYPNNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536837895 sub_104NNYNYNNNYYYPNNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNNN : AttachEnum :=
  (.split 15 sub_104NNYNYNNNYYYPNNNNNY sub_104NNYNYNNNYYYPNNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870663 sub_104NNYNYNNNYYYPNNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_104NNYNYNNNYYYPNNNNY sub_104NNYNYNNNYYYPNNNNN)

private theorem sub_104NNYNYNNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870791 sub_104NNYNYNNNYYYPNNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNNN_ok_lit sub_104NNYNYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNNN : AttachEnum :=
  (.split 6 sub_104NNYNYNNNYYYPNNNY sub_104NNYNYNNNYYYPNNNN)

private theorem sub_104NNYNYNNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870855 sub_104NNYNYNNNYYYPNNN = true := by
  unfold sub_104NNYNYNNNYYYPNNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNNN_ok_lit sub_104NNYNYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPNN : AttachEnum :=
  (.split 4 sub_104NNYNYNNNYYYPNNY sub_104NNYNYNNNYYYPNNN)

private theorem sub_104NNYNYNNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870871 sub_104NNYNYNNNYYYPNN = true := by
  unfold sub_104NNYNYNNNYYYPNN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNNN_ok_lit sub_104NNYNYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYPN : AttachEnum :=
  (.split 5 sub_104NNYNYNNNYYYPNY sub_104NNYNYNNNYYYPNN)

private theorem sub_104NNYNYNNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870903 sub_104NNYNYNNNYYYPN = true := by
  unfold sub_104NNYNYNNNYYYPN
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPNN_ok_lit sub_104NNYNYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYYP : AttachEnum :=
  (.split 3 sub_104NNYNYNNNYYYPY sub_104NNYNYNNNYYYPN)

private theorem sub_104NNYNYNNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNYNYNNNYYYTrie [722183] 8 8 0 0 536870911 sub_104NNYNYNNNYYYP = true := by
  unfold sub_104NNYNYNNNYYYP
  exact sub_104NNYNYNNNYYYJoin sub_104NNYNYNNNYYYPN_ok_lit sub_104NNYNYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_104NNYNYNNNYYYTrie) [] sub_104NNYNYNNNYYYP))

private theorem sub_104NNYNYNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722183 8 0 sub_104NNYNYNNNYYY = true := by
  exact sub_104NNYNYNNNYYYPin sub_104NNYNYNNNYYYP sub_104NNYNYNNNYYYP_ok_lit

private noncomputable def sub_104NNYNYNNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNYNYNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722182 7 0 sub_104NNYNYNNNYYN = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNYY : AttachEnum :=
  (.split 0 sub_104NNYNYNNNYYY sub_104NNYNYNNNYYN)

private theorem sub_104NNYNYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722182 7 1 sub_104NNYNYNNNYY = true := by
  unfold sub_104NNYNYNNNYY
  exact joinPieces sub_104NNYNYNNNYYN_ok_lit sub_104NNYNYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNYNYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722180 6 1 sub_104NNYNYNNNYN = true := by decide +kernel

private noncomputable def sub_104NNYNYNNNY : AttachEnum :=
  (.split 1 sub_104NNYNYNNNYY sub_104NNYNYNNNYN)

private theorem sub_104NNYNYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722180 6 3 sub_104NNYNYNNNY = true := by
  unfold sub_104NNYNYNNNY
  exact joinPieces sub_104NNYNYNNNYN_ok_lit sub_104NNYNYNNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNYNYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722176 5 3 sub_104NNYNYNNNN = true := by decide +kernel

private noncomputable def sub_104NNYNYNNN : AttachEnum :=
  (.split 2 sub_104NNYNYNNNY sub_104NNYNYNNNN)

private theorem sub_104NNYNYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722176 5 7 sub_104NNYNYNNN = true := by
  unfold sub_104NNYNYNNN
  exact joinPieces sub_104NNYNYNNNN_ok_lit sub_104NNYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYNN : AttachEnum :=
  (.split 3 sub_104NNYNYNNY sub_104NNYNYNNN)

private theorem sub_104NNYNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722176 5 15 sub_104NNYNYNN = true := by
  unfold sub_104NNYNYNN
  exact joinPieces sub_104NNYNYNNN_ok_lit sub_104NNYNYNNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNYN : AttachEnum :=
  (.split 5 sub_104NNYNYNY sub_104NNYNYNN)

private theorem sub_104NNYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722176 5 47 sub_104NNYNYN = true := by
  unfold sub_104NNYNYN
  exact joinPieces sub_104NNYNYNN_ok_lit sub_104NNYNYNY_ok_lit (by rfl)

private noncomputable def sub_104NNYNY : AttachEnum :=
  (.split 7 sub_104NNYNYY sub_104NNYNYN)

private theorem sub_104NNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 722176 5 175 sub_104NNYNY = true := by
  unfold sub_104NNYNY
  exact joinPieces sub_104NNYNYN_ok_lit sub_104NNYNYY_ok_lit (by rfl)

private noncomputable def sub_104NNYNN : AttachEnum :=
  (.split 7 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 862215820749066064362256074136253277565157886195662951)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11973375759427230311767022406643759458521635481452647)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 (.cover [(1,33554432),(1,67108992),(1,16777232),(1,134217800)])) (.split 6 (.done 7 (.cover [(1,8388624),(1,16842752),(1,33554688),(1,67108992)])) (.split 7 (.done 7 (.cover [(1,8388608),(1,37748736),(1,33024),(1,16777728)])) (.split 15 (.done 7 (.cover [(1,8388608),(1,4202496),(1,16896),(1,2162688)])) (.split 13 (.done 7 (.cover [(1,8392708),(1,18876416),(1,33570816)])) (.split 14 (.done 7 (.cover [(1,4194304),(1,1052928),(1,8388608),(1,16842752)])) (.split 24 (.done 7 (.cover [(1,1024),(1,8392704),(1,37748736),(1,67109120)])) (.split 12 (.done 7 (.cover [(1,1024),(1,4196352),(1,33554432),(1,67108864),(1,524296)])) (.split 8 (.done 7 (.cover [(1,512),(1,1024),(1,65537),(1,2097152),(1,4718592),(1,8388608)])) (.split 22 (.done 7 (.cover [(1,512),(1,1024),(1,65537),(1,2097152),(1,9437184),(1,268435456)])) (.split 21 (.done 7 (.cover [(1,1),(1,1024),(1,134218240),(1,8912896),(1,1048576),(1,268435456)])) (.split 23 (.done 7 (.cover [(1,1024),(1,33685504),(1,2050),(1,512),(1,65537)])) (.split 25 (.done 7 (.cover [(1,1024),(1,2048),(1,67108864),(1,524304),(1,134217736)])) (.split 4 (.done 7 (.cover [(1,1024),(1,134217736),(1,2052),(1,67239936),(1,65536)])) (.split 11 (.done 7 (.cover [(1,1024),(1,524296),(1,67239936),(1,1048576),(1,134217728)])) (.split 26 (.done 7 .triv) (.split 27 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 115772779218840323823203420391528719808540395216846874371583111963914407465565301412440878997694665626756728117896346665949540343868789816075376662861159479306040413192766227339666210409447491447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623134331897624472384982123621953105966850950550425876470471077682509875462050591583799851538489391010691975039685993442601536628901116965616478492567879534678165085015683668511429552585190651671514770995059045926389790936306616695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 25552191835351945809537192452508257830504998474922305939361873574515175062010744819766654200493610106803951670802154583956689482840551179351487801417810904439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_104NNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721920 4 191 sub_104NNYNN = true := by decide +kernel

private noncomputable def sub_104NNYN : AttachEnum :=
  (.split 8 sub_104NNYNY sub_104NNYNN)

private theorem sub_104NNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721920 4 447 sub_104NNYN = true := by
  unfold sub_104NNYN
  exact joinPieces sub_104NNYNN_ok_lit sub_104NNYNY_ok_lit (by rfl)

private noncomputable def sub_104NNY : AttachEnum :=
  (.split 9 sub_104NNYY sub_104NNYN)

private theorem sub_104NNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721920 4 959 sub_104NNY = true := by
  unfold sub_104NNY
  exact joinPieces sub_104NNYN_ok_lit sub_104NNYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYY : AttachEnum :=
  (.split 1 (.split 0 (pinCover (nat_lit 1096661445883195737808326822247230280380172140631)) (.skipNonCanon false 28)) (.skipNonCanon true 20))

private theorem sub_104NNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721856 7 3 sub_104NNNYYYY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNY : AttachEnum :=
  (.split 1 (.split 0 (pinCover (nat_lit 2192788044793137430842130229404421550676625260631)) (.skipNonCanon false 28)) (.skipNonCanon true 20))

private theorem sub_104NNNYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721796 7 3 sub_104NNNYYYNY = true := by decide +kernel

private def sub_104NNNYYYNNYYTrie : Trie := ⟨16406272339289795036137807324488448185926782227583268567874360803610403105192289524136334149736422559085923810366310472837086069872127254585307757150582718909096915485646068293446512143873334249307064055221567141519188129241705522244149165159619560092558142784299427493757971358215810550077622627753474933437485533745966666378906289273886065679580158048312162167382399917972207767241674118030513251969338641685938069704556256024241740974855418302468203839450699378912587352462481767035215052223895401200374106974395755086240994073938084720426375228⟩

private theorem sub_104NNNYYYNNYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721795 8 0 (.pin (.branch (some sub_104NNNYYYNNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNNYYYNNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNNYYYNNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNNYYYNNYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8388616),(1,33554464),(1,16777284)]))

private theorem sub_104NNNYYYNNYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 16 1 58720364 sub_104NNNYYYNNYYPY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 32 1 29360328 sub_104NNNYYYNNYYPNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 8 1 117441030 sub_104NNNYYYNNYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 4 1 34211330 sub_104NNNYYYNNYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,128),(1,2097152),(1,4718592),(1,276824064)]))

private theorem sub_104NNNYYYNNYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 64 1 283639937 sub_104NNNYYYNNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16778240),(1,33570816),(1,8390656),(1,67117056)]))

private theorem sub_104NNNYYYNNYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 4096 1 125856768 sub_104NNNYYYNNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,4194304),(1,8388608),(1,16809984),(1,2170880)]))

private theorem sub_104NNNYYYNNYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 16384 1 31563776 sub_104NNNYYYNNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 16777216 1 113256448 sub_104NNNYYYNNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 8192 1 46172161 sub_104NNNYYYNNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,1024),(1,134217730),(1,33685504),(1,67108864)]))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 2048 1 235013634 sub_104NNNYYYNNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 33554432 1 210241024 sub_104NNNYYYNNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,32896),(1,2162688),(1,9437184),(1,268435456)]))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 4194304 1 280068225 sub_104NNNYYYNNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2097154),(1,32896),(1,256),(1,65536),(1,131072)]))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 8388608 1 2326915 sub_104NNNYYYNNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.done 7 .triv) (.split 0 (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 268927668709230064608936166652607354325474318598699761167560263148618335525901411295703501518363378711906619964555131057016880351871259310689422176596869834536919809728967569328802938035862668747261710685577545847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 32768 1 2556675 sub_104NNNYYYNNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 7 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 135858476563979458221654494633901202650117846201673107291769918107743465229140525470568251266303920068304065387296628086478620566597946424663775244377555783781669216298291732439878044729648678775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 2097152 1 404488321 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,256),(1,262144),(1,134217728),(1,268435456),(1,1049088),(1,525312)]))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 67108864 1 404489984 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 27 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 116463770260973555974928383936193827843232962962255316353846310288419816364343287550715870839857312495501425042574273816840816392041553002012234969313393643989350952492692942323642333370370885495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 3272860220458330126297803532280646039055195600696973527625095234585493400863153067537232331074297048348082570178221814416963616014334467987283042264561566255000416464059800281468994540668644995927445081289344511649559169252944441557280243419702754994109055872226626423))) (.split 28 (pinCover (nat_lit 313268970410056558473569843711958948058101264467424440915887536722308046228423578200329996582923670037216555017753839415465389131020449043169083893761546520394862303689367511711572152152057975032668493742619232375)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 269872849222277673702490054685481416177672759949332148066613526204116630764561369532279366824669478849403133412093422478978906899669489387909923111358223017304633693744600361981613065124414510785684479967754455159)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 1665623542719054377684104332744772124206083950293698332516559403269655595806931532790508227373287354123484914240234174012164418815030028174961377846174270879942903330731794330189102359276619843908645751780585571612742732046026824222670651250639637111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 58919342913633512154996606882585163460690589365995361303944751291128276502164686668038970849875080962512761112648876693799469061262157852321073236918909655797729830967393388151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 16 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 313268960376213036002270623969297179359213518453023838155778175683813542600117808750282904283900211194272968881306555134542291190408480798379986620531405980728447411213610812027451864207758297470971820804155902071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 135858476563979458212591914767013011698813758903240152877128115119779762382525645182599276870363332267609814709456763304898498870169324941474915133399586448126238588393331326683654293828018112375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 50950438249816366707386594158566706201089839774758722486783912259842243705907354786028616519394799551642945699550483189962330424608626735618211606640637885821391455150657504887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 1024 1 403112707 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041810159609373037132566264867365029877447744459156312777915870104566330502097590452938177780634991429548028219710828865755913148391630376003432216028497504877297060506067143949462240244610210589085354025401815424893505380239411831)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1408888984651927955428695247863199502911966177903887111876987305782137738565536284769103272449391723558517896860087239866097522901516971434474936681580940519802700736245554815425290110238049894499412343786953174799681518105085970386959471260801174135))) (.split 28 (pinCover (nat_lit 115042623998441570508120709297762804483490449486602599333579862302122251084544902885870727398988410080977443281631039306755385107698354482923687562911475073038308374059563735313882397158557615991)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041813120757449580221104865824932611962040697084867871817354397504024502402056736269718830984683278283588630482185255568275568141573295484650195999518656553813499298999257213815226380579181503990175027356496810603107128566663481975))) (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531323340480151376176195455378214822524297614076851748186206577157678279403442297699886453765886186848313138854216939988232263093591363138429504804849511130411976238468076908757292606060453509326684905368174726007)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042623998441570508120467767853126088778610224552781950525498532128181326671104904729914619022035031088604596286216512981862196284989298478332007700515224455438037436535449589578071463111952247)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041813120757449580221104865824932611962040697084867871817354154087104818544844226709396762938895529183074025748845974056116903429541660431036268514135981629390795678068518024829905081457284663875976484962731900354905749591793207927))) (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531323340480151376176195455378214822524297614076851748186206577157678279403442297699886453765886159721255970607440980175486053321798332713550635101335108229863307049772731725985421846330920947061763891319949233015)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042623998441570508120709297762804486935367207247572054238160876300232099545590876096991373884819326346828626186187121619928701062081713334359299862292804013004046095981303083402715215985903479)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531324624673422431891941876887719045950103543534691244682149654885230717965663123920367839127797720881638417106344850719470741479865248120565966824434090335531984073629011305545197819035079569643608207646788160375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041813120757449580221104865824932611962040697084867871817354154087104818544844226709396762940386980197059203439533423142353496428233722776619021785340197467746158937853916148885149461634728072421765964641909988376112422909992110711))) (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531323340480151376176195455378214822524297614076851748186206577157678279403442274636819938068948177448709271651915354558206696948359656804275372863169126248760702611287744060288609934336698102298163737896164002679)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042623998441570508120709297762804486935367207247572054238160876300232099545580874086263175359487058980631330209029246915394977572228482917107840935259213649761103597297254039090798341583800183)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531324624673422431891941876887719045950103543534691244682149654885230717965663100857301323430859746035446401650950561010252653981150658520265000679853271356402648208800568463053120284925023905337741135940973759351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794279065128322243157377559264336531324624673422431891941876887719045950103543534691244682149654885230717965663100857301323430859561300362099283675042460315829409267120673093451485756332170463300252758162175067033493856751562624432347605331610487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041813120757449580221104164461606791771638379967164981583767313084367541322224485571198601077996169382526576618662732626242756295627352507126372500920254436636358412775072911419138736081870578952354607787098826777023770832166586999))) (.split 28 (pinCover (nat_lit 1665623542719054377684104332744772124162030312118223499387477916568447668854934160879790491744429344098973774131834404953309317724935677029256189857136481818674629804908561179935823613149285361337898997857368373576017751596940839917745972778954656375)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042623998441570508120709297762804486935367207247572054238136066451809106494227368446871661571840977107878163379476201458957849475964725128088165728432374710548062261622308690926422994220222327)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3300570246443238628826498424501639853691072572926237638397228133871963626289411573658892887809510159547525857316603922034600885346732127331730116691031969406811365284208955058926622094530856922105509516181345141147605278978045324791552480620721860472910701358425377655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268970410056558475280758943573520611833058115670387590652358073387905542187574040911054446505365045761599005148607959509019256955285786005201338712796575317823348757875395414170375878169022155744644602433898615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292509234644301377376473657498333644570473431249755843690967624558736596296137242520328263879417868094760441131524048229533690862980648929580549312597039419210525455314208695320773014690778730902708166015102354626668484313412538224758049875443784759130872172530371447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 17616401414584854585032042920311098360226757119624986058965902955900080632746391041737608581023635291891297446728212461977657765856335578079815368010054080757808208694559837464799773307194786963716678625603646454491614510404130519344056627990282024116202179286820766010373397947551321917824089610908929399))) (.split 28 (pinCover (nat_lit 3308623510988105479803240627853645282755338608114099099763708889521968068321267623434099766116160644190375606553836978125685469381666168507156703338169928267684816130210262039648448512801127541201172957056569922721717646419408519845622826674591787100450558044503804791)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042341246068818516522065073807144610981015007555426878571677716163156338499190750965733686487514626826213479534941542069506360120556392086714941551505611668052958902670363717786301350153815927)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 265927095313519934814572356113204127945499798737919228405603210268428991999102573378839613140950607551102151641356363830492065237190878229716496713366666117015285282583928835832367546924280197165659677020804876407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308623510988105479803240627853645282755338608114099099763709521732657075272623796428089767800554886993431617470883007220429107519042082390599000369242666397203938991336183249717047704978477589257324789645772337559099251495917736292209183243709747196910763168129092471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308623510988105479803240627853645282755338608114099099763709521732657075272623796428089767800554886993431617470883007220429107519042082390599000369242678671551740237849466908660015432857987639056918010314665681677158685861495221623673507465412498930488001433417812855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722347562054121516743720296011782653566691019991948167258539992487335311744827689308781943772517742604819880101488481969252549154276665097429109838470379001814634492896879786709562133091563754190333901488793577045833468235355588983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412378116660334894584784186021713565883138958479526353542524094813555930326229781214924585219849834648868639410795986153961995869455980689586822716633923540364262264147235004994181671888496659225487760038202179965514490722166573979110771486406871671))) (.split 28 (pinCover (nat_lit 3308631504271303175482794652479634329754029804634304334028088528381869032895656739483164158773359460622638513962377282386365434415094315774570992597584082293634559537822512470813057392091172307244397746517997307673642208634141994822669253516905034593943449957839670135)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115042623998441570508120709297762804486935367207247572054238160876300232099545590876096991373884819326346828626186190826910245189107426969059214057851570716146033861894010759066199569994770548599)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794652479634329754029804634304334028090464557722137375793409508182603940577076735261496037217408746726673402160054332091466290334461636887211928122380260151431368426881575262927937367845209544751183544481224337967216279073298769450108593579232119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794652479634329754029804634304334028090464557722137375793409508182603940577076735261496037217408746726673402160054332091466290334434509830043681346420447405221596633851150384058233853442308996081994849136041566096456549540736504529094545353739127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3308631504271303175482794652479634329754029804634304334028090464557722137375793409508182603940577076735261496037217408746726673402160031269024950593396452237283344725820794830125865223195175241108795995687460327893477556364148375869284544555317891740928941121568508791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 622284422755770256653819661453176916133367286114305520263480538071218067932118743274501131378124859116485416547382909060029289619869076974580286508931177941987533402803451026417940935255421533239024665273204463712167559297709377911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3321337989959461055554220231304650735125273777029000010783828619452744441468474741325876810059753455956747918911849240595951992443247671649331580887976445528963533081195077976431945702344077219419765127684331278403070863847977973724114681697502296560997787092910345079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 65536 1 269353859 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 9 (.split 0 (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1412384944602926438041813120757449580221104865824932611962040697084867871817354154087104818544844226709396762940386980197059203439533412231287693630275215391408348221332470978404985665541633868123380453005563221934527932478107436683657813063135005303))) (.split 28 (pinCover (nat_lit 3840666401960478065244133342001367033839127927722583753510876547329871890915979101890658344750694113858868124082095157520733060460305516696179533921099022440055457314985237078495297132716293534291140741963872535162212989012597526937801383406714100980739253678551665527)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 1410418466296982400886797346822988022991073163884538314794185599874171821693689762270221006065202229907271682715468229347960348525879533779684293156880183429164139401771302826660953227097326152838660962622317160601773670871792656662387047033744132727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328396230577028688038797187214135066605047765882650733045018540620072784078972295994246358229020355197397824059994935915103366769427188752215774392199798167636571127201090121315157946671285037395123991162419321244279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328396230577028688038797187214135066605047765882650733045018540620072784078972296788449275137602463635937818030107660836919670038044873264961911587682895052400507317867262143158927430790051436761387629860465219734135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328396231229168036745827595941976380952679271798081463186199036859831692896375376706225104702243510621409970925481548036762812896456429476080289646971594976260548401527968352549596438477171785542661260093344168675959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328396230577028688038797187214135066605047765882650733045018540620072784078972296788449275137602463635937818030107660841257350742339338612950629984147332183568792527086656122753529992768865811527834918701041059367543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 266297600758446271200966843788125416291338309978744474155972124146545545413762028324114473273585508427855402397119301324066104770141234503251159581137391264243915961599152069797874314811060436647721239539100485751))) (.split 28 (pinCover (nat_lit 17634562837141109809837781031949329466479873095078550501910640886937122674702381523062956392397079714415937010831049144377078571932608629851096018636503950376931910951475006454844419573485597346299795294758191312497618147942051239136348870663628972078959759339558235216952913274654268238036678563676556663)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313186780786575726558822527417082146927701142925413344192223635552132466677569408403932772288245130160607675181209082882805998566621902584265697127857662542326038750359318554952448586829148272728279812706908244087)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313186780786575726558822921521472816968888349756805296943378612059113235138016857776108097589392283871741642507409936751143750485846087563551511478732275535896495393496289697228239327463578540947846083197524248695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313186780786575726558822921521472816968888370599862606120499358414371908064373750047209071412436156268571384086906594725621387522857686353879129191281448721601917865343237619844454062212835959455244278879826217079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349065423600462977434298907875325882757390342742301488814768262691030599535921564978462429029835834643176340927986809302881064844524031657781517887631056132389255159120829779085026454821680983289237464785559413177526543786248567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858759316352210204316430361739259319854071170669850296876848491528233517151111660290800372760309394726451183027792182458209239932313948892510566486386920239437612487228355917655359172752443255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313186780786575726558822921521472816968888370599862606123945114110225820135256422391483316987686546912971787639785763682935964882504381379169450515019531080634810392223142799760263729151951232590048334249179220087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 0 (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 3840540323714424596512274118613621961836295696449247730829315889633021740137410352067004234628977918501698749989663504802447851748866572027777376271920107363355562535512098899301121995816494482421802754014855651720982933203042714540826684068449437643125749091066514295))) (.split 28 (pinCover (nat_lit 1665620076185051084263797568314271680985605263219935386885251857828097132129524825669755241787004130125483493809752324547306698321501603972040462453696117059069456546408644438925049268219055748658020559279045751035137827657769117743642007313056270967)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 135568990347269623126348340648505304530865195759184250584316917130659602958161651791438636573408955342889224199750882213237672532242448524414130514601198555607671101028025181457717285877178697591)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 1665620076185051084269839050327283137940312281907481159367269802856369058745283796976188991126183625927518612170098652006555546258131186615362912245982510498142960230229495522942218389852336536902235493734858466401261134025880278251946410542029343351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 622259877601230971692314349526561580053688820656524787027202193114368043267356284916762234787259841926341356535120789215064012008541686386783991084050531896363279861768198447977819225867492252006666572321234487340143456152122296695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 1662070985495051415093541362351087352781842395703951488163747056622424212133923678211023349506004820298348082371399066822837732323503101215907267764477481308137011995499148884742109163965167838654705977152703916606432181930258661125953628979864275575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 3832474762720679226966491845009129466863132072037084769039912219292928927721604003414090748191465040263388915135833314357938559361052974185289651905819781244096034363597434548337658375592865430661457669553515222358848788145056557586078725445555647117635582799947303799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 27 (.split 28 (pinCover (nat_lit 622259877601230971644972765385435437504891228504501517162439388324098931211236868782729891668171440856876454697532472184664516260202146515818474342959453922473652546046382715635457930921513870112430375041171311225085996708584229239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 3289093450705457459789061861897232648486113398696815695277701617655571343495644214324558688710094201436836499331332821430445540627278608749815567599238264337341117034792178127696054038300601099912220479072020529598098328257679121722805453851811888538473692959942708087))) (.split 28 (pinCover (nat_lit 40563606215946503004120822754760697523345780586264914853238832351550354844952387330578406822468384193183198622080303994014241821865268323169004072830291184315083293142544685393711662318315669959440026158129047148914508015261714542852313002870103253226312667037665905605321537910997598713353879623620484835352775582722559607)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 1662070985495051415093541362351087352781842395703951488163747056622424212133923678211023349506004820298348082371399066822837732323503101215907267764477481308137011995499144425929948471597835874821903872949837481770768123437788278617256857776859646583)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 266574619519847737820577369193546821890982145589497385865223074512575229773323768658023695747777067686280450237489529001688094523357583438270708052423242159242966881372082931602974461912653179492396866799346911351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 622259877601230971691656471353999295879027180622771145590644614117828675585311204829476426552913916152170642185075479572770748662724701022140053202341309076680964818289118476111653812810286991267209757216460096136397732876229609847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 8837085139607388693250498253458590931804470058696557177189267990871862852510863546954358893843439621718836202642669307659737925730079027010371484335962455208425336378339748665216881385090758880196165993236159202084175674816839806039908531677423468331139615476161686265702422171791920247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 1665568864995744644661092882749438381034809764369199028752759488595414117087174447512910941034280901590462980499107040173017761503192911376230627655661736460163554357058602184354164392821939023636117421080454466758248403072900131606019406495971019383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 1431337628729968815690032735753572378140513834545949278636975672921545093579473974247104222791431969004877613952261156179140681917596717155186952144925048528477409310480346148906829861271987212242719967304371053423676187592595621339503969409427573367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 17 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 266574619519847737820577369193546821883034633781322813262310589290083863712373087046218209436245010542716847315493452359516158437138040781247979869127559245175473449298312409082325176422670655079393216810407430263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 404620163 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 404685699 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 10 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 404686723 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 471795587 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNNYYYNNYYPNNNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 473892739 sub_104NNNYYYNNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 15 sub_104NNNYYYNNYYPNNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 473925507 sub_104NNNYYYNNYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNNYYYNNYYPNNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 482314115 sub_104NNNYYYNNYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNNYYYNNYYPNNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 486508419 sub_104NNNYYYNNYYPNNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNNYYYNNYYPNNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 520062851 sub_104NNNYYYNNYYPNNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNNN : AttachEnum :=
  (.split 11 sub_104NNNYYYNNYYPNNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 520064899 sub_104NNNYYYNNYYPNNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNNN : AttachEnum :=
  (.split 13 sub_104NNNYYYNNYYPNNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 520073091 sub_104NNNYYYNNYYPNNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNNN : AttachEnum :=
  (.split 24 sub_104NNNYYYNNYYPNNNNNNNY sub_104NNNYYYNNYYPNNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536850307 sub_104NNNYYYNNYYPNNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNNN : AttachEnum :=
  (.split 14 sub_104NNNYYYNNYYPNNNNNNY sub_104NNNYYYNNYYPNNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536866691 sub_104NNNYYYNNYYPNNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNNN : AttachEnum :=
  (.split 12 sub_104NNNYYYNNYYPNNNNNY sub_104NNNYYYNNYYPNNNNNN)

private theorem sub_104NNNYYYNNYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870787 sub_104NNNYYYNNYYPNNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNNN : AttachEnum :=
  (.split 6 sub_104NNNYYYNNYYPNNNNY sub_104NNNYYYNNYYPNNNNN)

private theorem sub_104NNNYYYNNYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870851 sub_104NNNYYYNNYYPNNNN = true := by
  unfold sub_104NNNYYYNNYYPNNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNNN_ok_lit sub_104NNNYYYNNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNNN : AttachEnum :=
  (.split 2 sub_104NNNYYYNNYYPNNNY sub_104NNNYYYNNYYPNNNN)

private theorem sub_104NNNYYYNNYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870855 sub_104NNNYYYNNYYPNNN = true := by
  unfold sub_104NNNYYYNNYYPNNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNNN_ok_lit sub_104NNNYYYNNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPNN : AttachEnum :=
  (.split 3 sub_104NNNYYYNNYYPNNY sub_104NNNYYYNNYYPNNN)

private theorem sub_104NNNYYYNNYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870863 sub_104NNNYYYNNYYPNN = true := by
  unfold sub_104NNNYYYNNYYPNN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNNN_ok_lit sub_104NNNYYYNNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYPN : AttachEnum :=
  (.split 5 sub_104NNNYYYNNYYPNY sub_104NNNYYYNNYYPNN)

private theorem sub_104NNNYYYNNYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870895 sub_104NNNYYYNNYYPN = true := by
  unfold sub_104NNNYYYNNYYPN
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPNN_ok_lit sub_104NNNYYYNNYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYYP : AttachEnum :=
  (.split 4 sub_104NNNYYYNNYYPY sub_104NNNYYYNNYYPN)

private theorem sub_104NNNYYYNNYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYYNNYYTrie [721795] 8 8 0 0 536870911 sub_104NNNYYYNNYYP = true := by
  unfold sub_104NNNYYYNNYYP
  exact sub_104NNNYYYNNYYJoin sub_104NNNYYYNNYYPN_ok_lit sub_104NNNYYYNNYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNYY : AttachEnum :=
  (.pin (.branch (some sub_104NNNYYYNNYYTrie) [] sub_104NNNYYYNNYYP))

private theorem sub_104NNNYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721795 8 0 sub_104NNNYYYNNYY = true := by
  exact sub_104NNNYYYNNYYPin sub_104NNNYYYNNYYP sub_104NNNYYYNNYYP_ok_lit

private noncomputable def sub_104NNNYYYNNYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNNYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721794 7 0 sub_104NNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_104NNNYYYNNY : AttachEnum :=
  (.split 0 sub_104NNNYYYNNYY sub_104NNNYYYNNYN)

private theorem sub_104NNNYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721794 7 1 sub_104NNNYYYNNY = true := by
  unfold sub_104NNNYYYNNY
  exact joinPieces sub_104NNNYYYNNYN_ok_lit sub_104NNNYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYNNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNNYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721792 6 1 sub_104NNNYYYNNN = true := by decide +kernel

private noncomputable def sub_104NNNYYYNN : AttachEnum :=
  (.split 1 sub_104NNNYYYNNY sub_104NNNYYYNNN)

private theorem sub_104NNNYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721792 6 3 sub_104NNNYYYNN = true := by
  unfold sub_104NNNYYYNN
  exact joinPieces sub_104NNNYYYNNN_ok_lit sub_104NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYYN : AttachEnum :=
  (.split 2 sub_104NNNYYYNY sub_104NNNYYYNN)

private theorem sub_104NNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721792 6 7 sub_104NNNYYYN = true := by
  unfold sub_104NNNYYYN
  exact joinPieces sub_104NNNYYYNN_ok_lit sub_104NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYY : AttachEnum :=
  (.split 6 sub_104NNNYYYY sub_104NNNYYYN)

private theorem sub_104NNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721792 6 71 sub_104NNNYYY = true := by
  unfold sub_104NNNYYY
  exact joinPieces sub_104NNNYYYN_ok_lit sub_104NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNY : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1706703939332966001230912180361041089043562583)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 287342925332513513788803739191580047970482273072119911)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721728 6 11 sub_104NNNYYNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730752246217771974333410663729856061310938120279)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 374171548056835239383244598484347902908248457478247)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 13884466958452688614138991487371462141837563658343)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_104NNNYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721672 6 7 sub_104NNNYYNNY = true := by decide +kernel

private def sub_104NNNYYNNNYYYTrie : Trie := ⟨16424580978612582152032145518550375187281219817534189212312721216137411041796709187850702242785176060031150589970059056676116711829321477064264813207444232167151027252002036526983804945489332484088928409514806559188185939503638898022688977546036165497148307316441552130482488388156264248500902335889153508186101177224596854066862446567367397810718508582284738727047632635272963812331447691437165975652931140801545118105075349562576785027692427956794205754250272252851605116836486268558759258709374911229981479929753084178637345631734832257485043768⟩

private theorem sub_104NNNYYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721671 8 0 (.pin (.branch (some sub_104NNNYYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_104NNNYYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_104NNNYYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_104NNNYYNNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33554496),(1,16777224),(1,67108900)]))

private theorem sub_104NNNYYNNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 16 1 117440620 sub_104NNNYYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 32 1 58720456 sub_104NNNYYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 8 1 100795908 sub_104NNNYYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 64 1 29360513 sub_104NNNYYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2162688),(1,4718592),(1,276824064)]))

private theorem sub_104NNNYYNNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 128 1 283705601 sub_104NNNYYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16778240),(1,33570816),(1,8390656),(1,67117056)]))

private theorem sub_104NNNYYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 4096 1 125856768 sub_104NNNYYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,16809984),(1,33570816),(1,4194304)]))

private theorem sub_104NNNYYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 8192 1 62965760 sub_104NNNYYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 16384 1 31555584 sub_104NNNYYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 16777216 1 113248256 sub_104NNNYYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,1024),(1,33685504),(1,67108868),(1,134217728)]))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 2048 1 235013636 sub_104NNNYYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,8389632),(1,524288),(1,67108868),(1,134217728)]))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 33554432 1 210241028 sub_104NNNYYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 67108864 1 404227584 sub_104NNNYYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,256),(1,32769),(1,2162688),(1,9437184),(1,268435456)]))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 4194304 1 280068353 sub_104NNNYYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,256),(1,32769),(1,2097154),(1,512),(1,65536),(1,131072)]))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 8388608 1 2327299 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.done 7 .triv) (.split 1 (.split 2 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 268280435614297204190101332459487697699443563755576642467048990301769849405621703973473419816405832298306120399557679076648651100598046424676121705863379536154042856794064163922624129428295656016821695313349249143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 32768 1 2556678 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 8 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 1640712800986907671274879800983608417874684076227553701771682238490847968911075798255060141701654357096892280763748921824491137075902133890733343873731321226055269647428238102136000287841598342893972204501442052862913192340847008471348829076451297911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 2097152 1 404488449 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 10 (.split 0 (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 720808389681370017538516631588840361953367038281479568781858136592024159383357492062704818983902300682384950294539012207587379126380219524407720713537856583177635640852462979128497912273169431149560683171728539330945528619034478967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 115608312713218325027827620171863948720194265698626176250333036616652324288017454963819196224183021434353858654309569155343961178276839939341460629966638610109593432838852179214864103947455563639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 134217728 1 270272257 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7528096000495502002899171028197263456103206871377815259067485521380166222790020274701438973939700485826459338691804586563585790167503170360201086597493639797186753587559462699344513681595268426160807433329292838367992843863416530497320046988795667103827390829221308308206523815000345719))) (.split 28 (pinCover (nat_lit 135858476632031513551304594403661702507790221687184475624358043817726182558167043780529776659830895124956434461101690848755965138788610634369136346819390948228481448987668577002403468821755135863)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 117323839955775022402297683259322708725606378999768652169980078233449391728210036561020863745630991310514189705211388318169771288819936091356809624968133380576056213942194409896179759210323576695)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 17634562183083502251943344839238651952435949903534757328994062340341676013235921538921440921550425466632242972963794093582072440080781181197438117147923953086631710260528201272762629359687300975034066432723277866429597263774598434898575072111348419440694319193491740962394463957117636029681435086825786743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800530568820263796175985452635969119467657013512205805013963430879802355634475774295601742253588856063448084106242159946498014982079188456347370909785257999193781238795911928777764021923049434024227671917187241569000814070008183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840658410601081556966756418726296526023806024661095053802828608666722097889210626735385228873124469994644401641879162269062901735740110377508971879223062951161123889814593566838112410133092235927287389878166656054424237386036952262141679869231448667050370035780422519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270529714384308929359129414435788654126480161699695770135857284059642584592224525578163747431095165667447245396680081343622709299741995367932248699096649409200871676235969622868731741992121509164624113929435613303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 624650439712467069798078071441892301379690853483999193333489344525707474420629019231978534738668830969756185381453450400956848262767927694060076455231061273047317567437164313113057903306669330048379552460022545358528420891631618423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 1048576 1 269353731 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623799050697636047814525835551676187654387363001753020887131996850422102902618151315947464831351038631984115112609488168486926878270431336446280036520924085090162625704787062990139709806090980915393815657529868034757861102133709175))) (.split 19 (pinCover (nat_lit 722347562415948305203210662965304580017226202292366131910051632516626003811806136797592524949449329645531916347168150072673388405788498234547561702321557274938111867723363995848981483727622015180981291354176756125348456202268051831)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 116468104007133017640932997976297944195287162235408012940984366307842012537646407877163319689594575107173857087310606403840736887041551947281545767879880878290689490352051138908587442340450535287)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7610578686011933872631208196742962530576168969545957935498111891130599770425701166506420729940888872089815626526714975810330837936870770217135539826266840335766577854927241464804456730451402708112805977442066620961214679336352741080280575321056904720376843437514638282744351586002275447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58901831787150254643687419776298783920744845751852411976884117215865905942703467204436736488338694569383031068250159886630123427684932909109305681201154144635033092548389504631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811895767600892394225802672660644807595734630172621204835753722810759115056256950489857469063243783970786635749613188480936899517245434154814913144639581218387656478232251296212411528829793459023895105616505014647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135818377056281355925048253027277265568450511095706890528781465606867989240238623898705582194066381424788469956264596663186542933479173052709621806185013309833970706076778075882582302356366690167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1440345849613252184221071343992913656508196333916924965292622764750307115033061525283132994966742546580636780115949541556699624248755017820735565908871874464455866753398534077926469346032918668866920105988837204965056603995501037546002941424646490743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 268435456 1 919299 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 1426368837751849797682008243852764790644075478026754718590073979404785735213355447837686785755088330096701070047602788687123701770260756657901388216197655687268175314998031013621815721973496628555002585098112671115846066558412884569323354410103343735)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343636874950099878655713573276845347363011013356546833559342152315184118530968117716016772229976723751432671940979794678168271839667403487079551213912330646033204365267971124136579639370385271))) (.split 19 (pinCover (nat_lit 3288982613090364526495828242647865566749799699626511383338895879360503819756420655256598508312549904657406162990970274083616002454901167478476087235726996132385240560376977346845831346871750523059515178573662077547222004583552374242495002332812494744036135571670174583)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623137269911025663946716888137253279102965570384153021394538014184196627850987141304185326013501524733318350976298744504184137529240115416110366636130916084218831802490358253812204422758456327750659867988829090515957818663969032567))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503127477757694970261604683570167531998081325571068531105364340023366251980723955098818297137331416443292016865622954508413656032751440158058059729865661771653003472206008404043825664811979497810836728615134563191)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50579672855455000438982878047160075652529520492810042875728513372561414640543963197461842416849176088352515214849365101322127274168925580247571676276968370981099362944899679863)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3313166017530867223330184846207361717671292686926653176491264186670780767616166448411548278656017607036491019285503802309735020711564470244003730421911953415721368647381114349725218368432372162123203126202006131240812008828114032143820869250063421826554406570432727927))) (.split 19 (pinCover (nat_lit 1426368837751849797572443763904660750968816220697376582267553642128518533193941176489026984781137752725032600324633156876589480004861214667317269719497991829125738591469576495755764953924201731372487832191049802057155371548786238940155986971513064055)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223330184846207361717671295648074729719579802787628348349700763303966704173576121407328582102838473388705120919878866504838683966849582495655869920687935873986335661355493473409948640137485782443935966599476046855488908987707395132212503414396601568119)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223330184846207361717671295648074729719579802787628348349700763303966704173576121407328582102838473388705120919878866504838683966849582495655869920687935870699961076303351056600029989678375082681669389477497102469195888358891791648424235288247414098807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623137269911025663946716888137253279102965570384153021394537878557421985826844795123317571747588282565666796712744885548800529366463851777168971484319946833350793725773744557017285694253131108202960734844865232570397910160110061943))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255382077293323484241820638309315489006197077638368194971966554600778251141266917892278627965848179313162014593382628442054327485567457058454481246015182373274193478699860085685399780399254391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50579672855455000438982878047160075652529520492810042875728513372561414640543963197461842416849413462135451713049983421841395084380024783716136239433249259028315584860661548663)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818712690963634473889256627914201988846178549137642417181998129104527374901960398886003097060618716029003292000630933623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223330184846207361717671295648074729719579802787628348349700763303966704173576121407328582102838473388705120919878866504838683966849582495655869920687935862156143302922196134129464345524224824473158594028080642601070170058771568929046888745594803784567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3313166017530867223326688939605426096646249015337646324632227141004387596397564706957627662913047173881902914124277629688891799471668066841626358022885967102676722860737353420455046598861542221511370986456776519180656990164963355300607771387302251269545388952984816503))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368277897515733899918855396600230290429310585307037192053498412987871716329591379359743117883592697210083750773206762114532339299517991799)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436856717604845245075382139702668348182835768707419461010949625384067318512019895480268966111646374318990521389803887276563051366981093636293515250959979225539882821969815124583309291156514806758244757841086756386861709530645675742417382564547857015)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698584910742657239868217154945378038904664890800925675207363143041794424091600535975157897759020952110429821854136618362068396553181396749868053152382693833908962216838528659889796890488508084914551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7639640699887925168501115174192738134228336888550295854754520176710972574203642055541386612490967009100654702503408780641728830217091838776004115997509932590179240230723016816485008579721993529859875282872718958568975208369398901168233253862869438386871972186985717975957664263720406135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223326688939605426096646249015337646324632229085801050606806959417667575681434332375622987257574418609665328335979407190191987554037981631263143507705590954842640971053672652094099340135726799194461828012986159823147785050709739395310865393048669981559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618587373692992870886067033145446284503893941663294130091001082965040156454018294020168264429473855476790438242385707899717194563716232523695510632090676462859680304166730592654707563577611863626200533147943810012473095723267197303))) (.split 19 (pinCover (nat_lit 618587373692992870884751999170054387787319962835741708604684327744921290281218548472839018448700843827168120769137128789149480212580853772107038257117318007627799442312142447644159696957709997816436521388892704791706251731575245175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104228313473351043613378870706218161847925307881909056492561110769450480253839145197963189727979664281839485804798732200330917775499261368358957353779356046118263830396357429360651061573313955959)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7583859134563622549492858899245664023235342770497527268708345186069272333556400021263594152382913323364603946773478373482727186335222565395934566557900302802194141837581388395252741262707293022753711765265377196183923348884055072629709286763645261495235836307138511044928131224402726007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313158024247669527650631194995878678183476855856715919789120505096698233827579986109933722787356142637478736691225791834666283264752349121558739309716313857350684065502700181197177460035755683506782554671706625366634902662968663739751897168969331497301602784972442487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104228313473351043622443141579473944701131388562237525634267442379439820184006447173325117727211154043795594445750904281212997537687894353783237217347016308379145965474368488210977077394194106487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7583859134563622549492858899245664023235342770497527268708345186069272333556400021263594152382913323364603946773478373482727186335222565395934566557900371291987758586419845986345314419125177265261716105462727786402490668843080036658410894284277319434894627618044718830838144979025071223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623137269911025663946716958368716051410833040126618718163749993278400701720506094725450469300767641486719221923008623986026745453227634923397247678643032669404618953943719243865791056990988553560015831191740329999159889679429994871))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847181946316563856630550988119478739712509083020348774388024784105083977270443717585130613236623215479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199094490757386155510997071857194948820313216596625240043672557192726071158392217454307184717582675952367229643595700703839583185909115973884511005526145291555354773801536600555710692857546615)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608068703020658347714650094272376965702048376127939933026372811194854170247230096725296920789403189563724566414089586807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223330185219621867725182168075149769717076568627512648055184614836587167731566594940529152354193541142566616875315363435250407594012119199282050819064412108160529359124142498079253566034171551413257451594163079806089846282119838773401574593001986001783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329990445661578321912628538832487541705086478794315033586188867701056626045816809847696043818430137716531932011579643915201453590986835685445344241738385527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 620125875577732659702264921951055888148819904317958493333578888935239685713765470313776007461669806981456570702875169383952660711750779340084012955105749732143917510397096485619598437266934418646537560270375939884736241513194391927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266974452286783770535011444096791690931414416278177601940462253826305894774232538642390287932525690003377831448705100205716495193134820571384584714373718220381917420988579377920932945800435688771384611285970258039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623160959818585582084328090823494743668342760422388362057763714134482386560040566264157711857482085252413575368910792873474717768254426845735522391278235701054600467859704248163589729755434722628751909429153740716553210615072098679))) (.split 19 (pinCover (nat_lit 3289108570243749326150955562465643996207707852536419139200983634501413285817210695571121691222947835700355855168698652721086327443057876629879439525312813772791694616104481600327928115718661750903676215291942966671451942892495129878782602159089439099379719649781877623)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50579431325545322040826959065247589023229885704939402221469804049904382902623017002530731284981762460922446546407605892558595557209328445333528572804123598014920002247114425975)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350471402109574846927622169245102335634612548704214687673179769335767337119590795445087081866621159543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313291974684252022981754752923814165296998179268845213418038678906260484106681283611538055362882159863734273960719433230872575295751875563298006032997654609108598697277281966544224314496646686199247416574500315298809279918258097128043706979149659959931629635632171895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675832163483622982520514940582019732498446869478877536866850559445368009229904397620439971218279265738421931924026189354380175271657685193335197308562245751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313291974684252022978320299472206043605172566525272352103922433776801564041198436882537147927870881632933418254047589801407624345039208873469011351948743859903538964145205559333108718784576376028381806819452808698017425405978671877303402243119433220693114171054164855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266953843585937274152876626513804157522020609722802822034517590139095435466359510428488262559452616146515699470510809780027894474556636045181398584901222541632195404724802241763247422503586053627065772152418011255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174217021362851731810935071560861032766454912461170086208790332258318929632064781011508300800526805356591095885560178491981127615635563979496750446090495515855801977668686617294977815334378604663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 984839 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 269420295 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 270468871 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 404686599 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 406783751 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 15 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 406816519 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_104NNNYYNNNYYYPNNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 415205127 sub_104NNNYYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_104NNNYYNNNYYYPNNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 419399431 sub_104NNNYYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_104NNNYYNNNYYYPNNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 486508295 sub_104NNNYYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_104NNNYYNNNYYYPNNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 520062727 sub_104NNNYYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 11 sub_104NNNYYNNNYYYPNNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 520064775 sub_104NNNYYNNNYYYPNNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_104NNNYYNNNYYYPNNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536841991 sub_104NNNYYNNNYYYPNNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 14 sub_104NNNYYNNNYYYPNNNNNNNY sub_104NNNYYNNNYYYPNNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536858375 sub_104NNNYYNNNYYYPNNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNNN : AttachEnum :=
  (.split 13 sub_104NNNYYNNNYYYPNNNNNNY sub_104NNNYYNNNYYYPNNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536866567 sub_104NNNYYNNNYYYPNNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNNN : AttachEnum :=
  (.split 12 sub_104NNNYYNNNYYYPNNNNNY sub_104NNNYYNNNYYYPNNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870663 sub_104NNNYYNNNYYYPNNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_104NNNYYNNNYYYPNNNNY sub_104NNNYYNNNYYYPNNNNN)

private theorem sub_104NNNYYNNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870791 sub_104NNNYYNNNYYYPNNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNNN_ok_lit sub_104NNNYYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNNN : AttachEnum :=
  (.split 6 sub_104NNNYYNNNYYYPNNNY sub_104NNNYYNNNYYYPNNNN)

private theorem sub_104NNNYYNNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870855 sub_104NNNYYNNNYYYPNNN = true := by
  unfold sub_104NNNYYNNNYYYPNNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNNN_ok_lit sub_104NNNYYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPNN : AttachEnum :=
  (.split 3 sub_104NNNYYNNNYYYPNNY sub_104NNNYYNNNYYYPNNN)

private theorem sub_104NNNYYNNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870863 sub_104NNNYYNNNYYYPNN = true := by
  unfold sub_104NNNYYNNNYYYPNN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNNN_ok_lit sub_104NNNYYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYPN : AttachEnum :=
  (.split 5 sub_104NNNYYNNNYYYPNY sub_104NNNYYNNNYYYPNN)

private theorem sub_104NNNYYNNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870895 sub_104NNNYYNNNYYYPN = true := by
  unfold sub_104NNNYYNNNYYYPN
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPNN_ok_lit sub_104NNNYYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYYP : AttachEnum :=
  (.split 4 sub_104NNNYYNNNYYYPY sub_104NNNYYNNNYYYPN)

private theorem sub_104NNNYYNNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_104NNNYYNNNYYYTrie [721671] 8 8 0 0 536870911 sub_104NNNYYNNNYYYP = true := by
  unfold sub_104NNNYYNNNYYYP
  exact sub_104NNNYYNNNYYYJoin sub_104NNNYYNNNYYYPN_ok_lit sub_104NNNYYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_104NNNYYNNNYYYTrie) [] sub_104NNNYYNNNYYYP))

private theorem sub_104NNNYYNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721671 8 0 sub_104NNNYYNNNYYY = true := by
  exact sub_104NNNYYNNNYYYPin sub_104NNNYYNNNYYYP sub_104NNNYYNNNYYYP_ok_lit

private noncomputable def sub_104NNNYYNNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_104NNNYYNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721670 7 0 sub_104NNNYYNNNYYN = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNYY : AttachEnum :=
  (.split 0 sub_104NNNYYNNNYYY sub_104NNNYYNNNYYN)

private theorem sub_104NNNYYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721670 7 1 sub_104NNNYYNNNYY = true := by
  unfold sub_104NNNYYNNNYY
  exact joinPieces sub_104NNNYYNNNYYN_ok_lit sub_104NNNYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_104NNNYYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721668 6 1 sub_104NNNYYNNNYN = true := by decide +kernel

private noncomputable def sub_104NNNYYNNNY : AttachEnum :=
  (.split 1 sub_104NNNYYNNNYY sub_104NNNYYNNNYN)

private theorem sub_104NNNYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721668 6 3 sub_104NNNYYNNNY = true := by
  unfold sub_104NNNYYNNNY
  exact joinPieces sub_104NNNYYNNNYN_ok_lit sub_104NNNYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_104NNNYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721664 5 3 sub_104NNNYYNNNN = true := by decide +kernel

private noncomputable def sub_104NNNYYNNN : AttachEnum :=
  (.split 2 sub_104NNNYYNNNY sub_104NNNYYNNNN)

private theorem sub_104NNNYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721664 5 7 sub_104NNNYYNNN = true := by
  unfold sub_104NNNYYNNN
  exact joinPieces sub_104NNNYYNNNN_ok_lit sub_104NNNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYNN : AttachEnum :=
  (.split 3 sub_104NNNYYNNY sub_104NNNYYNNN)

private theorem sub_104NNNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721664 5 15 sub_104NNNYYNN = true := by
  unfold sub_104NNNYYNN
  exact joinPieces sub_104NNNYYNNN_ok_lit sub_104NNNYYNNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYYN : AttachEnum :=
  (.split 6 sub_104NNNYYNY sub_104NNNYYNN)

private theorem sub_104NNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721664 5 79 sub_104NNNYYN = true := by
  unfold sub_104NNNYYN
  exact joinPieces sub_104NNNYYNN_ok_lit sub_104NNNYYNY_ok_lit (by rfl)

private noncomputable def sub_104NNNYY : AttachEnum :=
  (.split 7 sub_104NNNYYY sub_104NNNYYN)

private theorem sub_104NNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721664 5 207 sub_104NNNYY = true := by
  unfold sub_104NNNYY
  exact joinPieces sub_104NNNYYN_ok_lit sub_104NNNYYY_ok_lit (by rfl)

private noncomputable def sub_104NNNYN : AttachEnum :=
  (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 48639871018362480497824512345866124487114617573802087)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 631925172029573546497832613910828210583628199400770616392204419191)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1712279465790343641120323793228414686757126231)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 (.cover [(1,33685504),(1,134217800),(1,1056),(1,67108864)])) (.split 5 (.done 7 (.cover [(1,16777224),(1,33554560),(1,67174464)])) (.split 6 (.done 7 .triv) (.split 7 (.done 7 (.cover [(1,4194304),(1,8388608),(1,16896),(1,16777472),(1,65537)])) (.split 14 (.done 7 (.cover [(1,8388608),(1,4198400),(1,2170880),(1,16809984)])) (.split 12 (.done 7 (.cover [(1,35651584),(1,8390656),(1,16778240),(1,67117056)])) (.split 13 (.done 7 (.cover [(1,37748736),(1,9439232),(1,16809984)])) (.split 24 (.done 7 .triv) (.split 25 (.done 7 (.cover [(1,512),(1,1024),(1,8390656),(1,67108864),(1,524296),(1,134217728)])) (.split 11 (.done 7 (.cover [(1,512),(1,4195328),(1,524296),(1,67239936),(1,134217728)])) (.split 26 (.done 7 (.cover [(1,512),(1,1024),(1,524296),(1,1048576),(1,134217728),(1,268435456)])) (.split 27 (.done 7 (.cover [(1,1),(1,512),(1,524288),(1,1048576),(1,268435456),(1,2098176)])) (.split 3 (.split 15 (.done 7 .triv) (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 50828939329340824344801153667413386459540796346469003317358202888867580209194480743182479272508722727585974686935717420698733122988776496921746951827144477209995557550505133687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 15 (.done 7 (.cover [(1,512),(1,2162688),(1,8388612),(1,131328),(1,4194304)])) (.split 2 (.split 16 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268269509928935533862158057576041089614261386879445838237026716580580209377540796489641567828249137421477584990615792493116153308145434480495549759363726814087952935573855592035216569025186344093139386152858486903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.done 7 (.cover [(1,512),(1,65537),(1,2097152),(1,4718592),(1,276824064)])) (.split 16 (.done 7 (.cover [(1,512),(1,4194306),(1,1024),(1,131072),(1,8650752)])) (.split 22 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 10868880834008796734973894456768264476038162923258945751963656514964451568865975148524595000916392326640721037810201469995988796290906981495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_104NNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721408 4 223 sub_104NNNYN = true := by decide +kernel

private noncomputable def sub_104NNNY : AttachEnum :=
  (.split 8 sub_104NNNYY sub_104NNNYN)

private theorem sub_104NNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 721408 4 479 sub_104NNNY = true := by
  unfold sub_104NNNY
  exact joinPieces sub_104NNNYN_ok_lit sub_104NNNYY_ok_lit (by rfl)

private noncomputable def sub_104NNNN : AttachEnum :=
  (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 12265951734295075208610453730355076040842197478184910951)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.skipNonCanon true 20) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 814325328328764538540164906891039879337238881854554215)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 36292032208136368561962423568724273205268662536306791)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 55170401419309780692808562197299985797862913700148543591)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6098481760696386167833663851289505054050545847763047)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))

private theorem sub_104NNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 720896 3 511 sub_104NNNN = true := by decide +kernel

private noncomputable def sub_104NNN : AttachEnum :=
  (.split 9 sub_104NNNY sub_104NNNN)

private theorem sub_104NNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 720896 3 1023 sub_104NNN = true := by
  unfold sub_104NNN
  exact joinPieces sub_104NNNN_ok_lit sub_104NNNY_ok_lit (by rfl)

private noncomputable def sub_104NN : AttachEnum :=
  (.split 10 sub_104NNY sub_104NNN)

private theorem sub_104NN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 720896 3 2047 sub_104NN = true := by
  unfold sub_104NN
  exact joinPieces sub_104NNN_ok_lit sub_104NNY_ok_lit (by rfl)

private noncomputable def sub_104N : AttachEnum :=
  (.split 11 sub_104NY sub_104NN)

private theorem sub_104N_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 720896 3 4095 sub_104N = true := by
  unfold sub_104N
  exact joinPieces sub_104NN_ok_lit sub_104NY_ok_lit (by rfl)

noncomputable def sub_104 : AttachEnum :=
  (.split 14 sub_104Y sub_104N)

private theorem sub_104_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 720896 3 20479 sub_104 = true := by
  unfold sub_104
  exact joinPieces sub_104N_ok_lit sub_104Y_ok_lit (by rfl)

theorem sub_104_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 720896 3 20479 sub_104 = true := by rw [forb0Lit_eq]; exact sub_104_ok_lit

end CertAttachK13L29
