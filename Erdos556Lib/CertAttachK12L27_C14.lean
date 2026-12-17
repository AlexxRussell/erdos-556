module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertAttachK13L29_C56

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

private noncomputable def sub_14YY : AttachEnum :=
  (.split 12 (.split 10 (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.skipNonCanon true 21)) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 680629637805468216724671032250406010951)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365381028125684833321436678119374095751982809175)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1023596665497149929684468347814081986631)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 45214542594273380440010607919980085319)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 130285134324508903291621005846553034823)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1394142352064299177057473058407732669317207)) (.skipNonCanon false 17)) (.skipNonCanon false 17))) (.skipNonCanon false 17))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 22301097527026587997014006041642265243877463)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.skipNonCanon true 21)) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22835963850324978284011975518265210013366091863)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 182721155792393047500080241989348298528418824279)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 723111834764487799208720536341139619911)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 24530819820827743990254691419061872407409655895)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2090694961401757403474618195789118873600087)) (.skipNonCanon false 25)) (.skipNonCanon false 15)) (.skipNonCanon false 15))) (.skipNonCanon false 15))))) (.split 10 (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 170485883660838678189558657055920816199)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2741533246787292011004113274033078343)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2946485962015024836750025380984788866341339223)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 681593468041135290084984923896730878023)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 755479381163568645424049735090044999)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 96389799199711019501569616832056262727)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 87984140568535109514823395202263220295)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854496066774969427042035064498828160208994391)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 3064991267547162578410939890490838651595488888639127655)) (.skipNonCanon false 19)) (.skipNonCanon false 19)))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 431014373731476882852459068362081222847563474743263335)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 681960163637956685942771623035849343047)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 24265998470338657358507549643220173767889322071)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 737318779085765247317921125400879269662425175)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 1 (.split 0 (pinCover (nat_lit 5507080869544041154822890400087867463)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 174400534950561997326263422435277963067479)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365375409685020475427855904600067372014999109719)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 6445089595096525470195902926358719866515947607)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 91343852334639210990077800436852398513777606743)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2960424276396275040237269582579246955446730839)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 359599604242946116156808975308375306436345943)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 267217664330380604848558879764318257223)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 568756925678189126325131961322998741487059031)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 25874461938985828505427913185588573775523414103)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854496066506278267405820497721415623479656535)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon true 2)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 205724374462016982427049727309993099343885172823)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 1556440808222738430442455172960870905196681813848752231)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2855889526355532969846235678554928814952546391)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 7) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 14))) (.skipNonCanon false 14))))))

private theorem sub_14YY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1351680 4 5631 sub_14YY = true := by decide +kernel

private noncomputable def sub_14YNY : AttachEnum :=
  (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 15971505181438468825202183934396792903)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2865645768645029684164248249634573106237997143)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5337681508535175057513400630417358919)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 271183281008578892614566263082097639495)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11150729508706725716638630189928794244186199)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11150389214656583875339579589869630522392663)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 5986314097005002221338761133390391478581803633279079)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 680755560983089550463316696331249385543)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 146348986676022621174283827281538797496565847)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2856063406736588640885937616414874381853982807)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 101685982243354214456832101095211860039)) (.skipNonCanon false 26)) (.skipNonCanon true 4)) (.split 1 (.split 0 (pinCover (nat_lit 274388368928050071565683915173448711017061220439)) (.skipNonCanon false 17)) (.skipNonCanon false 17))) (.skipNonCanon false 17)))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 708099529586656799057667123693027399)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 15981889775832836359619411803069481031)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2954848749439192741936454688198439854958772311)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 42549575994661862245334677089260470343)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 1393842038659814511401975087781396069154903)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6169747237969661150310414648240832583)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 47890531686383367384901482702546870417397984249577575)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 44601581647785703838358085119407110085476439)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.skipNonCanon true 3))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 12259964332682096927819502635807406418981544922731839591)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 50572352871500543833133627605435474401683151888978608231)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3032901612846798430915974732979543729969889367)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 185543616349719810882920625937106134172063301719)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.skipNonCanon true 6)))))

private theorem sub_14YNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1347584 4 1791 sub_14YNY = true := by decide +kernel

private noncomputable def sub_14YNN : AttachEnum :=
  (.split 10 (.split 9 (.split 8 (.split 7 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 703827521862226509200149167591714652231)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365375409348692043026915054341453433434609746007)) (.skipNonCanon false 26)) (.skipNonCanon false 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 15950776833048921669980191023659221063)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1405092375185710023504524261538936779767895)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 365744068532108487737465265991561696197664047191)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854495385431391370512208009674480517203951703)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 374510162528695881688458370837371080641362249580647)) (.skipNonCanon false 19)) (.skipNonCanon false 19))))) (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8563486326378261784329853923780561803950686295)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 5709001855256097010684242552840877996976439383)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 15950857962688545350053483431799554119)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 142735930534224848334607544223410033505747337303)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 8931449472860035226020863720629092432539025495)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8563529780211054536389340205455738038283927639)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18)))))) (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 11468158229975787718452468864016812934802178135)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 703848291045100580328363330760067186759)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 377150289925833622104050909177746368871275102295)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 175833411471659700285284864638511743047)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 803470554625059648809117193873140233285056433171460149280887)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 51380917112916826251722017296546447799611293783)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 97052854078119555818768931379606842284783698007)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 182955520772251446634016450644407043213816299607)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366468145863902967176761562864409356982057173079)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon true 2))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 24520115726622026531942663399230756759362137319925678183)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12137878153837873148011719019042210716192866391)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 68507889425385882455803260033159984546182332503)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4)))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 23262139934630616058127129722474659911)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2855192965261028729963441172351787341326516311)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 822752474915813223572885337588313155782034306148527287508074615)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 365375409333415028222388814249586913518550581335)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 3222806651390135480648333938745569163895963735)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 15961163136010688502275397062684049479)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 51380961241954421926816197062956185243391885399)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1071133024392760412399774127317261330372624471)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3256553027194531157968412288108173147292220210365333607)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 2900490769417553271168218312727111177346809943)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8563529967634047371482293647364976671873564759)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1606002108941828398714722488854996727507714135)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 25690523888823116709261101838719783856934748247)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon true 3)))))) (.skipNonCanon true 9)))

private theorem sub_14YNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1343488 3 2047 sub_14YNN = true := by decide +kernel

private noncomputable def sub_14YN : AttachEnum :=
  (.split 12 sub_14YNY sub_14YNN)

private theorem sub_14YN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1343488 3 6143 sub_14YN = true := by
  unfold sub_14YN
  exact joinPieces sub_14YNN_ok_lit sub_14YNY_ok_lit (by rfl)

private noncomputable def sub_14Y : AttachEnum :=
  (.split 13 sub_14YY sub_14YN)

private theorem sub_14Y_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1343488 3 14335 sub_14Y = true := by
  unfold sub_14Y
  exact joinPieces sub_14YN_ok_lit sub_14YY_ok_lit (by rfl)

private noncomputable def sub_14NYY : AttachEnum :=
  (.split 11 (.split 10 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 88157059217576952266810877517106937593943)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 33451119799943827816886806749608015915122775)) (.skipNonCanon false 25)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11418112210076638492497061939418787719472480343)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 46780184043876124514033942249880913981025571307623)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11418112551026214688242627538143753813891219543)) (.skipNonCanon false 17)) (.skipNonCanon false 17))) (.skipNonCanon false 17)))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 11507184522556723179184698866624838781003366487)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 71507339990192306075179927569939825706899865687)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5847433884176705327230641803900569173695571951719)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 11972626453331749008873701359714223716652034512912487)) (.skipNonCanon false 25)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 16))))) (.split 10 (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 56111201890234076103553001381161559734091863)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 33494724451467646546031869241205029449236567)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2993156836297524293758015994198969417481169842667623)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 88157061813725442679425789079509622849623)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 2988299986888886863130159202052810648559026263)) (.skipNonCanon false 25)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11418112255602696711207862669981878970392510551)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 6129982187726864891669332343091472055366542528117473383)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11776317932487142125243835740221689455618031703)) (.skipNonCanon false 17)) (.skipNonCanon false 17))) (.skipNonCanon false 17))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 49039857332689503035752698964635198779781790962358354023)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 191561945619534628246681090785931413118187116279365735)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 45705400106579213824821926985096255477714518103)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 4370946059016539180195240633903851265664876631)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5937356238273245724994639373781671956763985903719)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon false 15))) (.skipNonCanon false 15))))))

private theorem sub_14NYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1323008 4 3327 sub_14NYY = true := by decide +kernel

private noncomputable def sub_14NYN : AttachEnum :=
  (.split 11 (.split 10 (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 43049527883086487504577630361605898311)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 66902960035407245144340305129633539982098519)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 25088362295220697046074393945801685020442711)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 203495344730647022218553427750810723886825559)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 25088511148697595955864502287091797820702807)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1496954470017765526207966213314685910640675623272551)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 395470662834587692666355390644836963761608448344653927)) (.skipNonCanon false 19)) (.skipNonCanon false 19))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 91343950382864494485979701102503746758275760215)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 98283249202321587972427118145548565588745512613432000615)) (.skipNonCanon false 25)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11692749023305568644111149389710424466374424264807)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1543905210160574401934758524927577600331422850089063)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1496954470148728402431606307666700132422271069323367)) (.skipNonCanon false 17)) (.skipNonCanon false 17))) (.skipNonCanon false 17))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5575272099155217456280126219949769607872599)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 719373281405002745580636278158059457488683095)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 23042337621085982697692066195637567063393828951)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 23945334370610716934331838717907713064689938097766503)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 10974121920318933847503391341803821072471)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 25043823970418862096027380051524177843594461271)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 24413221045438196989704036539134723244425303)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6129982164199480070178712644010152951126974783515787367)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon true 2))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 11508709670674030200287234005851759310457012311)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 802165657508213125763945038560709501814189705786425447)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 16)))))) (.split 10 (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 739496365759622205130004482306565597330145367)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 348260332314699366450178513696688439367)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 46768908360253403028538375934987569442483662291047)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 6129982164542354155211967450617544882223799551995215975)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 22925166234580038699309165149706085827895885911)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 47890486080215955056997977413167513328518715328692327)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2803993164828324897791608379395501520322647)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 23039458428026654074694430814862116062714921047)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 25089040868951612014552172335862348670566487)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160925821355629992716401778782347367658464382284726375)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 24520115726224261095795511273736599253907744106683039847)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2876796175975589912858577590843782435758407767)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 196159429334314981044832618742351028221983874093489848423)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 1 (.split 0 (pinCover (nat_lit 141298959271072486437547095395640812636805202007)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 23020325518952799806926211724080531017262170199)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 748472602290402634247383365251456654524152555765863)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 22842301206676162895462677447715218290102173783)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 23020048443344137497781153357433726244537499735)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1092736536019501848331659830283072115222511703)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_14NYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318912 3 3583 sub_14NYN = true := by decide +kernel

private noncomputable def sub_14NY : AttachEnum :=
  (.split 12 sub_14NYY sub_14NYN)

private theorem sub_14NY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318912 3 7679 sub_14NY = true := by
  unfold sub_14NY
  exact joinPieces sub_14NYN_ok_lit sub_14NYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318416 7 14 sub_14NNYYYYY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNYY : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729675591843101260835968226751901874987922948553244380719586273839064591384459260342104092565884175479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729679797980170347525544532720328794941485999848503137743028983909835789429329481348349708363993515127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236389659191846667945712580409908813188516952227153840953844737561362830492792549765328029453719651288183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071297167079012329632836185647781188844271870184792819042390674772252874173745462352706772464179885057217505232877069749517935434812834169847544069542318944028279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642648231028208980942976397451457131519338294113649037793671888856767115215931819422107294428266114946422870200353911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316403549609966323010905671398548462824476175231517864183996447214549710455630591877631729879400911204533609416906852282265149749920887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (pinCover (nat_lit 9373403415637889455239657257434957120658298513218932157570575544370456239468357654417168384874294634120417487149321633930369360603379729527))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580121270813248490967759090077073811430412550397378758029180048799215477131269960624385710788411655287)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348379052859063380846150799749029038790874398234047624912808165209737762656297561666966113328502027643013304416572472701131404640275417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734367734149895830318246134538318202627285045356518978201887537854106826749739184921730564123739998990620262902077019194487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.split 0 (.pin (.branch none [] (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452031000700200553529409743767370633047797406791646042873801324714172872119398308533631634173440035386837620885396847097910574525918541672310745226174072439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729675591843101260835968226751901874987922948553244380719586273839064591384459260342104092565884175479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729679797980170347525544532720328794941485999848503137743028983909835789429329481348349708363993515127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115211942224491833757420958497890036138492924923837651499546371479327784623336775199521197993925480819215570951518158322699795259452439773443340853505017300329975427008613597981491118959153448823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9420284868256846859824387448747517623704977362023289734416735451134023482625065150385706827644722799215345544671360329221437073314531050615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183535762728472539689695668183883777210899713173180287824538419200852090989559351736337592223969238997109625631127606723703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316758456746183535762728472539689678238596420193543349255644415939346785030219512148491416978122272566404712107429115914626777032492151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (pinCover (nat_lit 9373403415637889455239657257434957120658298513218932157570575544370456239468357654417168384874294634120417487149321633930369360603379729527))) (.split 20 (pinCover (nat_lit 21881752897088219714989831882736998057383931322915435414224614895855956916699847945867546344661755397163068125112408598396819126621110798919916089366291678583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9419921093992978208914810760806558051123154919813744768933149799752072587775651920183195719536679302279199722420073604215431034909371729015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734367734149895830318246134538318202627285045356518978201887537854106826749739184921730564123739998990620262902077019194487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50337792325026065145128211982172414535529526627226154867033232439666430311304320252011858380572825783903998592264932134612937224729489399242127730439622796501617664726861416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25)))

private theorem sub_14NNYYYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318412 8 3 sub_14NNYYYYNYY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNYN : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 8 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398408194745831950317141807240642535262678884200463317863238194998595195863510808556237173198489191543)) (pinCover (nat_lit 9373767189901758106149265040356840643568115198260997034436727274741113783525926171757052842443994876702518752530071225473127003691969217655))) (.split 20 (pinCover (nat_lit 21721698008271594250620100284763520258611765140425959483463740462808291622514921343212112311211954109797879875255404426795552153177242908177798399344880125303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236389659191846667945712580409908813188516952227153840953844737561362830492792549765328029453719651288183)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398408194745831950317141807240642535262678884200463317863238194998595195863510808556237173198489191543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398472406943507205278671888534108421050363990849344773650220251537895123688767109698511508144197272695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398476613080576291968248194502535341003927042144603530673662961608666321733637330704757123942306612343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21720808440398869607593275301625693073755424032884898115776976317803735882208822067075638063098615459283595079129328757468751662780222390683620656736780223863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398408194745831950317141807240642535262678884200463317863238194998595195863510808556237173198489191543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071297167079012329632836185647781188844271870184792819042390674772252874173745462352706772464179885057217505232877069749517935434812834169847544069542318944028279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404317113363882402244274390790657869499061476619671396398884351863879810640209003250744378776939863161210251373974736383512608330121020535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316403549609966323010905671398548462824476175231517864183996447214549710455630591877631729879400911204533609416906852282265149749920887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (pinCover (nat_lit 115487896574822116939108094291661434151308217838711438644753769153433976860535975572524804293710043883323639292803178664140032304306909651146058387543902283336837347800993832452281689587301549943))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580121270813248490967759090077073811430412550397378758029180048799215477131269960624385710788411655287)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348379052859063380846150799749029038790874398234047624912808165209737762656297561666966113328502027643013304416572472701131404640275417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734367734149895830318246134538318202627285045356518978201887537854106826749739184921730564123739998990620262902077019194487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947059416097912478996659799710451065625740152717478289828758315668608771886692628525031565990815490528104700014492214619504595669659715293600989237863489461175387095597198149495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086825500624075267507058509335931225132823664756220577707728898390899238409402092947426964336181291455636263771053591622252159518039769972128542104442200705198984875451942519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_14NNYYYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318408 7 3 sub_14NNYYYYNYN = true := by decide +kernel

private noncomputable def sub_14NNYYYYNY : AttachEnum :=
  (.split 2 sub_14NNYYYYNYY sub_14NNYYYYNYN)

private theorem sub_14NNYYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318408 7 7 sub_14NNYYYYNY = true := by
  unfold sub_14NNYYYYNY
  exact joinPieces sub_14NNYYYYNYN_ok_lit sub_14NNYYYYNYY_ok_lit (by rfl)

private def sub_14NNYYYYNNYYYTrie : Trie := ⟨12249519648352686137561886457477815473427677377309702407489393455769963759202033804417064044405695635418758328264193893817759786936508281418986923745874721651428555171232825581230510657686220176481095346850699924853316398878646548922291341257897904959681905737326061134527501196824939089306982790379182952823888117047906005409069024223007362560874426567574131557382901553510147981727753044024934836301145692170020272935716674546208890776627848538105116591123890595253062687733940341605920039868708872482054648⟩

private theorem sub_14NNYYYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318407 9 0 (.pin (.branch (some sub_14NNYYYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNYYYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNYYYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNYYYYNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 8192 1 53248 sub_14NNYYYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 32768 1 212992 sub_14NNYYYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 16384 1 71680 sub_14NNYYYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 65536 1 393216 sub_14NNYYYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 131072 1 262145 sub_14NNYYYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 32 1 16777432 sub_14NNYYYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 64 1 8389008 sub_14NNYYYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 16 1 33816588 sub_14NNYYYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 128 1 5243648 sub_14NNYYYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 4194304 1 28311552 sub_14NNYYYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 8388608 1 52428800 sub_14NNYYYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 16777216 1 100663296 sub_14NNYYYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 33554432 1 67108865 sub_14NNYYYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900567003653179800055308167744797563847441039614750879939384443146536311)) (pinCover (nat_lit 115492639186692952769499523836210103517837368730794989714691877590443587161176093668379935701539360746955441056010730817133512038154533153751178536419805578419720302078100745733509783051551704951))) (.split 20 (pinCover (nat_lit 49963282924181796549099043543145118177717708367765923532427599303584135116842387154482732701234560357149550395656966248723358238530148665965143045247966028602797263440069002871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900567003653179800055308167744797563847441039614750879939384443146536311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900567003653179800055308167744797563847441039614750879939384443146536311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901280580736541168076594103766220590742101121383794352817872878926148755299241657823830242415331048740490471310356579703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487414294122993166655896103169144126549239309269253002505673947818049861195297990674671755240953606386682369624894674083182163857180023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900567003653179800055308167744797563847441039614750879939384443146536311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25061971568789125328947933832805625750619829844341888443263133318188026525072155702667308390299492089929953810398071613390241646136188219670577039669767374199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 8 1 1838598 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814440384094925509448367454709779358690446270194572791202951234240781803422782789670940856234802501665836687270246648793366740641828245210299416564535776139872119)) (pinCover (nat_lit 115202469790486636901616602455923111424774644688194988497223053936410958843428251541839166915914765970571347351719698256730838807453081282331647415273697129795658295504425824912386786039668934519))) (.split 21 (pinCover (nat_lit 58040162514156179149692331078590505113187051628148784877636749418705337802239782818631736067446794442523240351433198352734865007352950272330863241294119144506967762465054590583)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 116913380670615231277515138002238842052729126973531518246306086980816445752687848751565727273211079520885692900582309718000538779333295238967570140886989534967616562465241439458670075025753704311)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511296194991796954650958636501248112257694213960205080671702479108080085529086678520063354058156518914697247990278606006674502336914850215500447780351730631148667880795723655087991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814440384094925509448367454709779358690446915440861867190222441395649358826065026247783180656502336030974748783929057235270464063280127418609026772438420695353207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814440384094925509448367454709779358690446270194572791202951234377618472911466091883715380020413984162152575550672269642899960784079985463343713604437263774713719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551373723172041015951125861905498232552049203115327035319482553777541915443152568808363125676316639946599608898108880321293230081210741388771883771003786008334327936966883646392879385512698019121271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116917920141323744921550953761286204656950957548172060903390822568753292093066498890494114178998267771603512290756127309222215056723197856917940744530077363214240753500183113314645743952974645111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 256 1 3673606 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115296583626653681891518497263924155623094599816146778028493061121823420946247476710261878244612718244073897006625096246594284497710685184126630038432633869154942422794045200002993829613769656183)) (pinCover (nat_lit 115296583626653681891516187808994245127703121536388560008145957495390093956511957443068982111128238776410929841773067346180377180105965163758645968139413560737854823271782455184382434153486419831))) (.split 20 (pinCover (nat_lit 269585185696148600843107016055574272896812229027129163351186117938638011149062303372454092079012881586699020783868631040066753199042251283449837866458285791463767449909044208286783048917267603827593920632599414903)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115296583626653681891518497263924155623094599816146778028493061121823420946247476710261878244612718244073897006625096246594284497710685184126630038432633869154942422794045200002993829613769656183)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118545964538667038898735682579247069873936011360711090409357447672615808609140980748800525454299274694131676456552152948002326205229548865108633310529399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602580088151046756884647307651315952674018050001859925650143514041623744611101548985276028167555695890903800613303814007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57789005904407444947178575438026139486401051720015522784314779050033146743755246870472429864700200703609365621905872692260482009721545757310137801282898545489605884525244974711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602422326212174474301795350191170645381727708243883537336740561660571683866812048469935925730959999034911988138658826103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115296587977802511295576665616366942226736653478589797588054454962069731601228489535346057294174332113615358866875094564111401628056781440594814332080347725208171833336903949595389504074065446775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 2097152 1 1576455 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215412735512706436430580039079717470392679086722650458076045904376810851591304438583975626501705602383523287383834953335)) (pinCover (nat_lit 58656335476421337588814920961857339525638034799835937288350776753552228057881104394857535961387902198118741536968709607704337640621178655606696519642987827772241436965115135607))) (.split 20 (pinCover (nat_lit 265187649400418012420977759682293629047030363818703566126863862899795309190278917574800511371603042801381313318406178600181191909847706958696123223925279649038032683944221276448932539121312007272845328535139715191)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215412735512706436430580039079717470392679086722650458076045904376810851591304438583975626501705602383523287383834953335)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215393034810221689786020215048816620509461816469568869370936460740250522704246375005362882258549677365055496424641857143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407668947048705711273534055618007513223917541890206145252358836452473984249717563649745277565796759446258107123204282172844710161946386185811936707695150711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168860640600920366300219053762685241668249265740992304876585403042571697657924440432247600320894758435630278707283155814007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240421186136801358054107917719207456970344053552786040312441303930669387590269589569602177325056548843806273843149636811610186761130280783730170888419390739580535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215412735512706436430580039079717470392679086722650458076045904376810851591304438583975626501705602383523287383834953335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 67108864 1 1842179 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017081280333122703902493022080157981672200114494059564656029830070383072583210738189687))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (pinCover (nat_lit 116913937600668979227440312919113863148773023838869737269510774320272994442783779614538854906490232121735843393249995374050327094875382868105968789499602384735494404870758062363373139984263415671)))) (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218713740504177679642381006765059174616707552067192303171310753626333732835412193857040933689796204503284678320893003127)) (pinCover (nat_lit 49961367609026255607982812084812215114788446552445607435377342822119030440792971750356012461946165660177764938019473201947039752385560565401373101306708467362185255290848478839))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780964622190282856322156243527512487693317840618805004262991975809861435100423523563239124878633503963936118110673700727)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821091694988904776195515193044676610384463229635288121465202385146495907478640912943953158084639309267674661197619847171810061643230020983)) (pinCover (nat_lit 25438130541429831983159757302484679231832682687030571845650362707698080246590144983473199860597655217709690944673449068279527450121654064285233216456957691255))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231630882117542691889869726544408387495932432809681891657276828535781307895983491489734947853078710682672147199792622278432154504183410394653062256886024055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224654321499765327275165212755682015002227892028468767523168151184194193642646128046672738926441602755205182594009530229078793796482558353856877723152140003772023)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730034574952432740169634379784322502611340175187247676760059570175167854687646800479607)) (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017081280333122703902493022080157981672200114494059564656029830070383072583210738189687))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218713740504177679642381006765059174616707552067192303171310753626333732835412193857040933689796204503284678320893003127)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821091694988904776195515193044676610384463229635288121465202385146495907478640912943953158084639309267674661197619847171810061643230020983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730155928826157512558454074517961934161531555035061920944391589718797781678189351863671)) (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017202634206847476291312716813797413222391494341873808840361849614012999573753289573751))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50085032809763259578699099939441284520208709226377338163402618778332406228535057379809654417062403308994405237841272967584653908838894849830188011941287223141399343581432448631)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584545316583634976317232630523446191196527937163130698134062747397462460035232065015111632137392943341453416956095592120007617237478223066442317638984502051672706244292037298089718084981048229499889951091722359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730155928826157512558454074517961934161531555035061920944391589718797781678189351863671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054414304493148699551046990407526497942529735724519396481124972689343219304418350531959)) (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258125375532887341461009873838663283905632703361977003389675031331284377095232584558437199982288242039))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096344801151916862706524304163397890946112349908638145299727108001394948245254664280617211195156334455)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218713740504177679642368125266581498996437092783151684583921376830329064024972731128760654755198718678649295092443055479)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268269511341191738263735945464658021663394710206931027434112835679901592785840179146194585594576905112059039489201249176234107037825418825981767515086461262916888180320564675582838754946486910642887896723552995447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054414304493148699551046990407526497942529735724519396481124972689343219304418350531959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054535658366873471939866685141165929492721115572333640665456992232973146294960901916023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730034574952432740169634379784322502611340175884145963889622987876343594502808314905975)) (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017081280333122703902493022080157981672200115190957851785593247771558812398372252616055))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396643435027370355070405926917136925123472165581756065532628125130286401042176934847381378781127293366166382756258174340268826640505701495)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821091694988904776195515193044676610384463229635288121465202385146495907478640912943953158084640006165961790761037548347549876804744447351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730034574952432740169634379784322502611340175884145963889622987876343594502808314905975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730155928826157512558454074517961934161531555731960208073955007419973521493350866290039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054414304493148699551046990407526497942529736421417683610688390390518959119579864958327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895)) (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895))) (.split 20 (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929899541615175672899654238183552469530730020187016526507087846980844995954158623332600755967629482856424176084815459373971968369612599623419767)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203070232028678883553949004793383772350743213199801479412236309147084159905313206101722154532399267453848204680901893840540078364738215845764294175030748265677276835436774241232693720223319927)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116098340999978226893755731970745424100843108110343306372457779243665572129994504562167144289721558528819087067699330667444917625384656307473729815059793511382550305600663627079566615528699135863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751052862622547587478910904499011799299645262635172386765129009016727414182005843966515397816940150474382465642046052874584735662022592375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268270262085261329878724008018798464084632111339588906740711766538458775298465999737926764171791110988701987088021177074597447130121495853918072921962897516123926127270723151495154377734994539155433962841036687479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 1 1 1842694 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191688299435997207433805683404783710208551791220853239676311051658553694015078920160631)) (pinCover (nat_lit 25169912200996316357076989275245419208952414425561759363701232470445236823186335882931414293538099202824698681373764564687255199880647591513639610668849104247))) (.split 20 (pinCover (nat_lit 116913380670615231270178108427176329162571900417465927575619517043374708176465064711616710687694401932595590082045151292515602792597900894081044053332106045979870577738520510235322322911140775799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105076180658295630583525567822804484937578760591966108061568973951082149906225607697954116899590175680256008679454680352119)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207204508186269984790897300261992189732393210477021866623744868708051058988481949911673197864273751881473848817995730138213324982036054451284202113891998384672702740825901197968159450117441399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191688299435997207433805683404783710208551791220853239676311051658553694015078920160631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191809653309721979822625378138423141758743171068667483860643071202183621005621471544695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177125094596274516068028976713166815218294027987705539741351758124959397376454172729058631850470212983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191688299435997207433805683404783710208551791917751526805874469359729433830240434586999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114958017885287141874301613513706042897110893946825177098556753062415160641331564471385705715830838057901316752640495732369195047658932324516963544252524491929773058658479574439981546416701179767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 1842694 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 1842695 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 68951559 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 71048711 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 71048967 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_14NNYYYYNNYYYPNNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 71048975 sub_14NNYYYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNYYYYNNYYYPNNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 104603407 sub_14NNYYYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNYYYYNNYYYPNNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 121380623 sub_14NNYYYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNYYYYNNYYYPNNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 129769231 sub_14NNYYYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNYYYYNNYYYPNNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 133963535 sub_14NNYYYYNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_14NNYYYYNNYYYPNNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 133963663 sub_14NNYYYYNNYYYPNNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 4 sub_14NNYYYYNNYYYPNNNNNNNY sub_14NNYYYYNNYYYPNNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 133963679 sub_14NNYYYYNNYYYPNNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNNN : AttachEnum :=
  (.split 6 sub_14NNYYYYNNYYYPNNNNNNY sub_14NNYYYYNNYYYPNNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 133963743 sub_14NNYYYYNNYYYPNNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNNN : AttachEnum :=
  (.split 5 sub_14NNYYYYNNYYYPNNNNNY sub_14NNYYYYNNYYYPNNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 133963775 sub_14NNYYYYNNYYYPNNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNNN : AttachEnum :=
  (.split 17 sub_14NNYYYYNNYYYPNNNNY sub_14NNYYYYNNYYYPNNNNN)

private theorem sub_14NNYYYYNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134094847 sub_14NNYYYYNNYYYPNNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNNN_ok_lit sub_14NNYYYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNNN : AttachEnum :=
  (.split 16 sub_14NNYYYYNNYYYPNNNY sub_14NNYYYYNNYYYPNNNN)

private theorem sub_14NNYYYYNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134160383 sub_14NNYYYYNNYYYPNNN = true := by
  unfold sub_14NNYYYYNNYYYPNNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNNN_ok_lit sub_14NNYYYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPNN : AttachEnum :=
  (.split 14 sub_14NNYYYYNNYYYPNNY sub_14NNYYYYNNYYYPNNN)

private theorem sub_14NNYYYYNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134176767 sub_14NNYYYYNNYYYPNN = true := by
  unfold sub_14NNYYYYNNYYYPNN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNNN_ok_lit sub_14NNYYYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYPN : AttachEnum :=
  (.split 15 sub_14NNYYYYNNYYYPNY sub_14NNYYYYNNYYYPNN)

private theorem sub_14NNYYYYNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134209535 sub_14NNYYYYNNYYYPN = true := by
  unfold sub_14NNYYYYNNYYYPN
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPNN_ok_lit sub_14NNYYYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYYP : AttachEnum :=
  (.split 13 sub_14NNYYYYNNYYYPY sub_14NNYYYYNNYYYPN)

private theorem sub_14NNYYYYNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYYNNYYYTrie [1318407] 9 9 0 0 134217727 sub_14NNYYYYNNYYYP = true := by
  unfold sub_14NNYYYYNNYYYP
  exact sub_14NNYYYYNNYYYJoin sub_14NNYYYYNNYYYPN_ok_lit sub_14NNYYYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYYYYNNYYYTrie) [] sub_14NNYYYYNNYYYP))

private theorem sub_14NNYYYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318407 9 0 sub_14NNYYYYNNYYY = true := by
  exact sub_14NNYYYYNNYYYPin sub_14NNYYYYNNYYYP sub_14NNYYYYNNYYYP_ok_lit

private noncomputable def sub_14NNYYYYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318406 8 0 sub_14NNYYYYNNYYN = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNYY : AttachEnum :=
  (.split 0 sub_14NNYYYYNNYYY sub_14NNYYYYNNYYN)

private theorem sub_14NNYYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318406 8 1 sub_14NNYYYYNNYY = true := by
  unfold sub_14NNYYYYNNYY
  exact joinPieces sub_14NNYYYYNNYYN_ok_lit sub_14NNYYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNYN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318404 7 1 sub_14NNYYYYNNYN = true := by decide +kernel

private noncomputable def sub_14NNYYYYNNY : AttachEnum :=
  (.split 1 sub_14NNYYYYNNYY sub_14NNYYYYNNYN)

private theorem sub_14NNYYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318404 7 3 sub_14NNYYYYNNY = true := by
  unfold sub_14NNYYYYNNY
  exact joinPieces sub_14NNYYYYNNYN_ok_lit sub_14NNYYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYNNN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318400 6 3 sub_14NNYYYYNNN = true := by decide +kernel

private noncomputable def sub_14NNYYYYNN : AttachEnum :=
  (.split 2 sub_14NNYYYYNNY sub_14NNYYYYNNN)

private theorem sub_14NNYYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318400 6 7 sub_14NNYYYYNN = true := by
  unfold sub_14NNYYYYNN
  exact joinPieces sub_14NNYYYYNNN_ok_lit sub_14NNYYYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYYN : AttachEnum :=
  (.split 3 sub_14NNYYYYNY sub_14NNYYYYNN)

private theorem sub_14NNYYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318400 6 15 sub_14NNYYYYN = true := by
  unfold sub_14NNYYYYN
  exact joinPieces sub_14NNYYYYNN_ok_lit sub_14NNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYY : AttachEnum :=
  (.split 4 sub_14NNYYYYY sub_14NNYYYYN)

private theorem sub_14NNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1318400 6 31 sub_14NNYYYY = true := by
  unfold sub_14NNYYYY
  exact joinPieces sub_14NNYYYYN_ok_lit sub_14NNYYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5846009429516173605447093485023940943804358459495)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.split 2 (.split 0 (pinCover (nat_lit 5872053825245156921054004144271063611547849850983)) (.skipNonCanon false 25)) (.skipNonCanon true 21))))

private theorem sub_14NNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317920 6 29 sub_14NNYYYNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317904 6 14 sub_14NNYYYNNY = true := by decide +kernel

private def sub_14NNYYYNNNYYYYTrie : Trie := ⟨12465363292033162454767092494368385691775441558802220851643737223521011460067773189350593737471562943715029113432481535663324037818762049735884480718731824061301235122273326651879534177522259419821253952731783884856156111465189359237309301558827019283381456581286844862802122090564742703696071622916700578130774480294432459669863623843709062893641858389050782084504786973585334293011763753297644525853704229778524986950526347014324954514049593645258143256186114065395137506895112080655427812880668704435856368⟩

private theorem sub_14NNYYYNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317903 9 0 (.pin (.branch (some sub_14NNYYYNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNYYYNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNYYYNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNYYYNNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 8192 1 1101824 sub_14NNYYYNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 16384 1 102400 sub_14NNYYYNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 32768 1 196608 sub_14NNYYYNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 65536 1 393216 sub_14NNYYYNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 131072 1 263168 sub_14NNYYYNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 64 1 16777648 sub_14NNYYYNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 128 1 8389408 sub_14NNYYYNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 32 1 33816600 sub_14NNYYYNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 256 1 5244416 sub_14NNYYYNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 4194304 1 28311552 sub_14NNYYYNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 8388608 1 52428800 sub_14NNYYYNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 16777216 1 100663296 sub_14NNYYYNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 33554432 1 67108865 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115492643537841782164741119645065386895024937567232417487638234063691396585495882820000821649539905117551756601037351415469446942425672310634329989220240779760140979102150593281679114358948693879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 16 1 789518 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25116406980417444895409129970654694328004807009705341257849230975942648645939408530006342601722517640858007322763879175260307194242554594984949612330200663415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 67108864 1 1579015 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466472373608068008765716300297910405553432718908324009212633904366796827244289274719125851964824407617954221606786295351402151627363944991423341909895314025626520698468375004776311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503278194517417277410681288098191313381578163811827316100013812363365526827393247003675772131682289271)) (pinCover (nat_lit 135251970625493564971501825816285933384778854056749026672035141580463278419750078059242818288869963433418178982830521119587711768007424111317900781560503584214685857432602347520222036448123291511))) (.split 20 (pinCover (nat_lit 21667177208678903322429544031865971579988770081152444325926819811657399395339829216879480690125593135368423201212724171962362317473264652715589644983561880951)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658555871351392927226654183344109853216300471223448309650939044213449500490085188803186327811120999119153491082418062967)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528078056118378819381925143494240025021225914004688009052759663336352423422792260085701359906857663212296715181318376907288698949363022995840279200595190805169783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503342406715092532372183521789969367134621991465472822611570905016709760997136705216235993059258795639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667177208678903324111088702953295072455497586986053565932130768180656627700918658981289820805398635478535338683887104133076165831584217441713910406948586871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503278194517417277410681288098191313381578163811827316100013812363365526827393247003675772131682289271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776061239163709779380160893098520978702110499736450858441421760970528526362785353022523776910837636903907736129873879030353072984247702940412570415570317419949608975648542510548855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 512 1 3935246 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412677827106423465168557862026199042770362194138699598322267765812894302892343802685816946260138206092528322973780281207)) (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412677827106423465168557862026199042770362194138699598322267765812894302892343802685816946260138206092528322973780281207))) (.split 20 (pinCover (nat_lit 115011431088051253132436999489585021287275189546260410539634771221833464124797589896675740783377102572138742085741152552885640231346717824481925147410723251482668089168419082907910250551855941495)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107256160129690502365876838630902585303737524037186615721270475746078931267327957213263389826480060648374146530873338845896488566445967223)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532925176491451947312699853197476259128535575338068643264407567585922179225898436293491556703645787505650523396323693513858793689669505796196981697542716262263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412835437536116647845880556173539637343757145992522008324328011593844471074009498902775870532653726077523829743124350839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412677827106423465168557862026199042770628920332834223789233796785213065116624552181752300861593617576487450221595985783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807723184205457303369826463853123884079964828374851319114334087651201670490208954983120633418672058523639639922714382897111465595841741242886009924224887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786438223422515929725762133663260666016104879134920139640774620012697447527099922398503007623993157671766103078557147037326006299313450794157226686850038564471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 2097152 1 1580039 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019884660036972581099927816818895358804215141906755381495609613369378357413188994679))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523070626175427984302984232953925079673204697597074992188863843005345284801794410615)) (pinCover (nat_lit 269585185696148600844527818524228711128383101700896597559686444044436665408525030472874462103947083382926129944243100091530857038189590552271405713760289964141395970050298199218460193589317577214157907204386064503)))) (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760279694789291989665329413971414727573324519782256214844697260107331241189954815607)) (pinCover (nat_lit 50332363211237267520131780394789081255879436142250901611951172829270393695827814703766448646633153983124318212172880251358384753607527841612478755885336015169704561659246347895))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164518895151267516120258759672891194099736315029658887541084236789683342358012264414569560612731455866681226527386896503)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579552413445240537186651183843552783045574052197014142866809956626589493788562878710388802603519012938504525600745643121252519448582554611123225839953030365441132532846823031)) (pinCover (nat_lit 50579552413445240540635698224617590333889126015585749970286581909120579136224169360288346011848047078765679726983007235443579830618148995326899571430547664395754117840054519415))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318599912931998564634958233567179120215049372567338038317824475053353340759085659063673429571589690571466970225811145252387420372084348774294705300288036225869737559978869262455)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654260179281611974376002221743010699475476939356005055604517330334503505107502201855765152432580381203429854629713776658843385479345956443663358057962423780983)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227635580671541833864962189471328426949669608308099909387755273781037081375386893992031814760578680439))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799365481811267764663380186324196293107446422040839450866868402008569992908541142721783977762669725815)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744648688186147238385667864646773449250105029537256724226832281424809902719364760044352172579119984067553111455734843193305339350960755246612480628818940164347305460831567600892799499634551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (pinCover (nat_lit 115488222770631107641640156362871406287747114529664504575425267334407625657851466387966962315958227657822873068006677100234059964260262082615261528651253367848626048368968313300380379993050580855))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523070626175427984302984232953925079673204697597074992188863843005345284801794410615)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224657394349269739057366388075698451587436549893972896002249659878618413983376370828897376200183232890833077904254170151218292905940322077110985536539595181786743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730779597058870081870877438867335822455562978546484901554028197444953767052245166193504020766248249275733698852030022551415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019880954746656093054582561094040600814937229773725565697580157386581502634404349559))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523070626175427984302984232953925079673204697597074992188863843005345284801794410615)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50332363211237267520185411626509047539524820476466923801104335821866747665147857984961022025125673027138169036811255766194456803629133208448191023521845119271524216388901209719)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579552413445240537186651183843552783045574052197014142866809956626589493788562878710388802603517188817325295360309632051579992447620118063508349100930762289253218811508164215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605351637764194089664816705080582289179271263938093159867437896840578902701113869943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760279694789291989665329413971414727573324519782256214844697260107331241189954815607)) (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019884660036972581099927816818895358804215141906755381495609613369378357413188994679))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523069235786933604119446985310456225046851200443517056064285890453534089197928843383)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50332363211237267520185411626509047541043954572161878271123283644895802860395759240830581766776672205412046642570236331642229180139184138625855258958822727648896106227258623607)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773049725893043665018077197615813025190489113556848026173870919782518638107660982893918259615705344393034678593614019120311381228746482588108532778527349179319690427460600751073019785481619319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760279694789291989665329413971414727573324519782256214844697260107331241189954815607)) (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019884660036972581099927816818895358804215141906755381495609613369378357413188994679))) (.split 20 (pinCover (nat_lit 269585195729214711155884891803077077714201765430436610112446155402901041337871026609072154542474307300814491120514759527732946112701292604948135988849264506628898173118130494935219488079050089011227947183720368247)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1415881491348148646528770588135189915045258403583905597472581051677747681176314353870556284303540417782307305474381325423186149353869429027693824548843271461493127365782525767726660586565994826607495152231227786344054777621480553608742730283150805623)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50088759921982666733886486433630910712663572385864879336233103897783330078939379252983465485036413538930813011399429223540654499038615058936121268492422660186505311480648369783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943078808337458057642246207709908421908820509160292899968520151592171363653807900535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961367609026255607984488086376822063614501665048427672761303079464539404734058449002697743001751992981294174661415390669993568443936228558342639969216543260227099579608270455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 1 1 1842190 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394914972659245556623008455396239350857357734500318962166765648964015334044073461367)) (pinCover (nat_lit 50581625910956865538425774774007026466372687648713743254529013734659496083058733725436753081571954574869539393220495948006012420829123944650959386276602635776754340836120462967))) (.split 20 (pinCover (nat_lit 269583901502877545110442560543166863943487055017060830480301316964936841791504111027103250454679766978674106037626394610110604313178877053613566800677299804595653901068707694574655821994218118212727449506107361399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394914972659245556623008455396239350857357734500318962166765648964015334044073461367)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581486569187961580202524484978091470767899463296614320183347089213817820684784520473125487394223380675985883306320094512661019639859274409954796585007729710696899643192116855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144474782434718502239992502093601402472750246885443901440897866374600662046542929586668791391463147127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417397206481562530478490301543167992418110289750800442848682694124253005445082643287128928567943747515652895156373315895517871911095975875233715354425550132128817831152106900424567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394911267368929068577663199671384592868079822367289146368736192981218479265288816247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394914972659245556623008455396239350857357734500318962166765648964015334044073461367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608068162505653956340982836905435853830045495595736620324094678709900309935073225953480564570346161856862069508157227605509157799627831681168820336578542438007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 1842190 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 1842191 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 3939343 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 9 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 3939855 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 71048719 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 4 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 71048735 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNYYYNNNYYYYPNNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 104603167 sub_14NNYYYNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNYYYNNNYYYYPNNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 121380383 sub_14NNYYYNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNYYYNNNYYYYPNNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 129768991 sub_14NNYYYNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNYYYNNNYYYYPNNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 133963295 sub_14NNYYYNNNYYYYPNNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 8 sub_14NNYYYNNNYYYYPNNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 133963551 sub_14NNYYYNNNYYYYPNNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 5 sub_14NNYYYNNNYYYYPNNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 133963583 sub_14NNYYYNNNYYYYPNNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNNN : AttachEnum :=
  (.split 7 sub_14NNYYYNNNYYYYPNNNNNNY sub_14NNYYYNNNYYYYPNNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 133963711 sub_14NNYYYNNNYYYYPNNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNNN : AttachEnum :=
  (.split 6 sub_14NNYYYNNNYYYYPNNNNNY sub_14NNYYYNNNYYYYPNNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 133963775 sub_14NNYYYNNNYYYYPNNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNNN : AttachEnum :=
  (.split 17 sub_14NNYYYNNNYYYYPNNNNY sub_14NNYYYNNNYYYYPNNNNN)

private theorem sub_14NNYYYNNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134094847 sub_14NNYYYNNNYYYYPNNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNNN : AttachEnum :=
  (.split 16 sub_14NNYYYNNNYYYYPNNNY sub_14NNYYYNNNYYYYPNNNN)

private theorem sub_14NNYYYNNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134160383 sub_14NNYYYNNNYYYYPNNN = true := by
  unfold sub_14NNYYYNNNYYYYPNNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNNN_ok_lit sub_14NNYYYNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPNN : AttachEnum :=
  (.split 15 sub_14NNYYYNNNYYYYPNNY sub_14NNYYYNNNYYYYPNNN)

private theorem sub_14NNYYYNNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134193151 sub_14NNYYYNNNYYYYPNN = true := by
  unfold sub_14NNYYYNNNYYYYPNN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNNN_ok_lit sub_14NNYYYNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYPN : AttachEnum :=
  (.split 14 sub_14NNYYYNNNYYYYPNY sub_14NNYYYNNNYYYYPNN)

private theorem sub_14NNYYYNNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134209535 sub_14NNYYYNNNYYYYPN = true := by
  unfold sub_14NNYYYNNNYYYYPN
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPNN_ok_lit sub_14NNYYYNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYYP : AttachEnum :=
  (.split 13 sub_14NNYYYNNNYYYYPY sub_14NNYYYNNNYYYYPN)

private theorem sub_14NNYYYNNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYYYTrie [1317903] 9 9 0 0 134217727 sub_14NNYYYNNNYYYYP = true := by
  unfold sub_14NNYYYNNNYYYYP
  exact sub_14NNYYYNNNYYYYJoin sub_14NNYYYNNNYYYYPN_ok_lit sub_14NNYYYNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYYYNNNYYYYTrie) [] sub_14NNYYYNNNYYYYP))

private theorem sub_14NNYYYNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317903 9 0 sub_14NNYYYNNNYYYY = true := by
  exact sub_14NNYYYNNNYYYYPin sub_14NNYYYNNNYYYYP sub_14NNYYYNNNYYYYP_ok_lit

private noncomputable def sub_14NNYYYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYYNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317902 8 0 sub_14NNYYYNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYY : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYYYY sub_14NNYYYNNNYYYN)

private theorem sub_14NNYYYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317902 8 1 sub_14NNYYYNNNYYY = true := by
  unfold sub_14NNYYYNNNYYY
  exact joinPieces sub_14NNYYYNNNYYYN_ok_lit sub_14NNYYYNNNYYYY_ok_lit (by rfl)

private def sub_14NNYYYNNNYYNY_trie : Trie := ⟨12451925351212757977021376808724970588704790853395329293236754287055853946723802344685337008129788270797572819073219495786561926129527768742052341746430555471611243105175858715285214372402889210712167805598606269524926074808253482555341001042880342424340782728563580670977288653978013184731129211408536480790852766514909330006888366449502011007929675911975261597739315124787596056469187673967978447888688366610885662067011040819258779615877996837020426868216236650491533691832875184910093531215393400692130800⟩

private noncomputable def sub_14NNYYYNNNYYNY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 64 1 16777648 sub_14NNYYYNNNYYNY_part3 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 128 1 8389408 sub_14NNYYYNNNYYNY_part5 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 32 1 34865176 sub_14NNYYYNNNYYNY_part7 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 256 1 5244420 sub_14NNYYYNNNYYNY_part9 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 8192 1 1101825 sub_14NNYYYNNNYYNY_part11 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 16384 1 67211264 sub_14NNYYYNNNYYNY_part13 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 32768 1 33751040 sub_14NNYYYNNNYYNY_part15 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 65536 1 17170432 sub_14NNYYYNNNYYNY_part17 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 131072 1 8651780 sub_14NNYYYNNNYYNY_part19 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 33554432 1 92274689 sub_14NNYYYNNNYYNY_part21 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 8388608 1 23068676 sub_14NNYYYNNNYYNY_part23 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 4194304 1 19922952 sub_14NNYYYNNNYYNY_part25 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYYNY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 16777216 1 67371016 sub_14NNYYYNNNYYNY_part27 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part29 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25116333663180836104430751369568472072731022180805295339184700513023534418520768452454337205979155784632620277684246550598189389650379294052886746493829055863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYYYNNNYYNY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 67108864 1 1579015 sub_14NNYYYNNNYYNY_part29 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part31 : AttachEnum :=
  (.split 21 (.done 7 .triv) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115492643537841782164741119645065386895024937567232417487638234063691396585495882820000821649539905117551756601158679380657713375673732721719200325468465065908836741657946501617292935897379309431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYNY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 16 1 2886670 sub_14NNYYYNNNYYNY_part31 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part33 : AttachEnum :=
  (.split 21 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256103422298917184273759176205343648008294359474600994069999445295885460072499171692089088035974947292855688797267551651591117641089282128347096555334999803511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135251970625493564971501825816285933384778854056749026672035141580463278419750078059242818288869963433418178982830521119587711768007424111317900781560503584214685857432602347520222036448123291511))) (.split 20 (pinCover (nat_lit 21667177208678903322429544031865971579988770081152444325926819811657399395339829216879480690125593135368423201212724171962362317473264652715589644983561880951)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202474141635466296237297954578857929226546478345675226000455479464046659709281714916607413683187318282996407652430135681761468401758909549206390170036025793050266653304310000984253600518899575)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528078056118378819381925143494240025021225914004688009052759663336352423422792260085701359906857663212296715181318376907288698949363022995840279200595190805169783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503342406715092532372183521789969367134621991465472822611570905016709760997136705216235993059258795639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667177208678903323922059535075793122434850939198901408363236311056644686193382810346895495139605522302829081737864505298219206066664213386032537300973454711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503278194517417277410681288098191313381578163811827316100013812363365526827393247003675772131682289271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49964973692517708224507236885701752809935796216143654633959119857404029970753403379613936749966159115567321237259302996212101254124196133247683113503777455051814142016493782647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYYNY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 512 1 3935246 sub_14NNYYYNNNYYNY_part33 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 57789005904407444947176946823904864392792957196159792770627973749119481219379166656893241264172883873886923182818258430417598443094011624613801211238792314071632158726732514935))) (.split 20 (pinCover (nat_lit 133831502986893720920931169347334480772551581098081041863612845524832204728450490344445031246764192044780099057960828339004401443104231053433724925266672898988186319971100902394669042455804970871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272864498248850458651798028303528521802239287448258806427767691299093480660180819731018914928144701506506343528298284325219206792405121213014229700334259447955228263654122719095)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 57789005904407444947176893644094168142581873661566241575374559417032491011932059387327616608624214940131166309692031932623107855056045661635928838838128351816359858752723748471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 57789005904407444947176946823904864392793320621067279962315035740609946772609765225965687779522159204317253455560349085768395722435385349164665451866225183091972448102157780599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 57789005904407444947176946823904864392792957196159792770627973749119481219379781685623360764885247404180997689820878685599536118135022000270613072276702977496667689189242439287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 308594445607956598134831594692564116495865881838415080036024208506151159572082794708078527243624672823003064106494372599735969083798078230277107848205545351898394515670112010107762774656479927435506961538989754487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115296587977802511286916239150140469529505526147592133463903530980165306739281999663213450919933154817870903242547545232813639448313331406695275958658820805589436203133763620150320866120540686199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYNY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 2097152 1 1580039 sub_14NNYYYNNNYYNY_part35 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 614064405468231403306195743440133588307192497898588985074489086260364084507579691504461847386545378914733502979478173008466643582357515930366249591547263760678105248219562359165169339369757776957440987350970055716279493897947711863)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50334295509482857593223257885903995887935463872505611982569876552724969375686982150695947872884213658745349454423818252764992653024171851338858659950836922850949695124954744439))) (.split 20 (pinCover (nat_lit 115492678347032417405404833682627418399812365036738472261109247252607900477874163244142769670750204516045238364358486250687412049695961149476840970018049719336502101110395461046431633135672231799)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579552413445240540635698224617590333889126015585749970286581909120579136224169360288346011848047078765679726983007235443579830618148995326899571430547664395754117840054519415))) (.split 20 (pinCover (nat_lit 269584543746632662391494086357509108023480935621777226952345681772083830549817951811432580377572222179583502859408637736457804084860983861264463812129565259488950886452830540402415594835584256336278824845773375607)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256103422298917184272289490909045031954409387772252922011838072304821435336206365579852499654326545830281385474969956157416720226228035980207073787252677084791)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50581625910956865538425836814988391747936567742449715940119195590703274993021063357125690647452892086651318261048706353897445471811849181687211932727195387633498012050759616119))) (.split 20 (pinCover (nat_lit 269584543746632662391494086357509108023483009119288851950135820362454631963864595475520162801327648662753295224916901812867225228006374732710203990513383754470916484763393685952887584393699997245903655720963803255)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 621645060215821147966713737823036262801006412452481647750907065673605889351012311361287105625714059698674918922662291898566118976636407138962184729433505983657872132382996149537182567028120471901940767807143784542790652841693809015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744648688186147238144137954968375292425444024927745621258216643678494026136885938812736900903872003621352755942612169553282112563756756066067380439377980201414426250377393409323137314588535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115492678347032417397206481562530478490300704361649144723935559920583036610411368738481146547290913617180748967811110239501441791888566137052409444729030180270657758152550834543243313667358459767))) (.split 20 (pinCover (nat_lit 269584543746632662391494086357509108023483009119288851950135820362454631963864595475520162801327648662753295224917517577879924302866065172561435681708921565384002113569729981541392583674022697529464962760088488055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268280535944958307486769751635895986936350806891386784998500304814140039659065540236250130973245396196866007673763299702113012486164789450214016043902305877157706821755720473390283301073600536244534420726941354103)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487897187290614914143080853160025259499711436939322698948658329110636340455025670909242371348651826288115039575591447452824773275765148302497842793107145303586054178292195766509410988582897527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417397206481562530478490301543167992418110289750800442848683339499409384266102210124826693698355367411685752283381656501499390914968322943005926052476031831796976561785704330430327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50581625910956865538425836814988391747936567742449715940119195590703274993021071900943464028607810851926645927153619306683386163239031137679900417049388651028047699924585285239))) (.split 20 (pinCover (nat_lit 269584543746632662391494086357509108023483009119288851950135820362454631963864595475520162801327648662753295224917517577879924302866065172561435681708921565384002113569729981541392583674022697529464962760088488055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21829021016763473780733469776987197254104124255343051477296989445244093718619473998481896053656630581676039074989002115088103932227212433767139482327731733879)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58037986828474536717009584947772911015600170203256906119524625004282149737867862756719140200500356633124192531278671165233193303671108425648784243867223179957372462652534621815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144474782434718502239986915634147656622495746505406912463304478656155907189506285697262995555232515703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086965108008849651737050945725058424762137797656776125805130284622644083995102005584225448023023391372926014088964348539879609395204295040835981935569218539484915817020262007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50581625910956865538425836814988391747936567742449715940119195590703274993021071900943464028607814557216962415198964562408240920994251491905432321594478425471662159349336770167))) (.split 20 (pinCover (nat_lit 269584543746632662391494086357509108023483009119288851950135820362454631963864595475520162801327648662753295224917517577879924302866063782172941301525384317740533258943376484387834647549444744977653767156222920823)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50334295509482857593276889117623962173099936875689487589841531750506989086007300511034147304492918431688248990019322572629867981675369933061539565686059678901787694886656673399)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773049725893043665018077197615813025190489113556848026173870919782518638107660982893918259615705344393034678593614019120311381228746482588108532778527349179319690427460600751073019785481619319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144474782434718502239992502093601402472750246885443901440897866374600662046542929586668791391463147127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417397206481562530478490301543167992418110289750800442848682694124253005445082643287128928567943747515652895156373315895517871911095975875233715354425550132128817831152106900424567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394911267368929068577663199671384592868079822367289146368736192981218479265288816247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYYNY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 3 2 1842188 sub_14NNYYYNNNYYNY_part38 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265660741853871491685981830948939013839077552049891081496494891590225774168272319579493300755823672979713952128825967406908867956547927074927305915405328777775158836818085561194264126953200826411454573872243869815))) (.split 20 (pinCover (nat_lit 265660741853871491685977304599661613974291695286594473509992459121085336565452952568764832465293271614548812956544226148379865081908481086274381176157288283179545422395626567290384009645004633317452240399087241335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265660741853871491685986290808437097661139190092747237215071795841810750916607386996192525401004339738677431835834420091745553411214108311242281330179039934945642510577548082445316149931744974978240011555176515703)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265660010862099408639977219197991602121996600394806185560713581312381903745065240496387706817673098348476716817475740351480556382161737317226428462402196328012370538075456810798041656139897843188645609099270097015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265660741853871491685986290808437097669051828784143861265064852717716704509925040672032941904435270345764656611107840041634917793762045650135870708071204887753176540431417293404866092293204285990619010904188061815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265660741853871491685986290808437097669051828784143861265064694791004890840935904737836470007663086229675475274631934535985402425260078391779761079758275430069310255264112725105851800064770762967767751715332360311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265660741853871491685986290808437097669051828784143861265064852717716704509925040672032941904435270345764656611107840041634917793762043768966733450266295643097994309443101817819451153234197098084010069846742075511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265742932731447312550316595134006802438270791601254309707817199432581534407613946336915330821354030720388923899036880795918407534737277845025363173947932996234408114369246965472897328719486325837497493900613453943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYNY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 1 1 1842188 sub_14NNYYYNNNYYNY_part39 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part37 : AttachEnum :=
  (.split 1 sub_14NNYYYNNNYYNY_part38 sub_14NNYYYNNNYYNY_part39)

private theorem sub_14NNYYYNNNYYNY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 1 1 1842190 sub_14NNYYYNNNYYNY_part37 = true := by
  unfold sub_14NNYYYNNNYYNY_part37
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part39_ok_lit sub_14NNYYYNNNYYNY_part38_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50581625910956865538425774774007026466372687648713743254529013734659496083058733725436753081571954574869539393220495948006012420829123944650959386276602635776754340836120462967))) (.split 20 (pinCover (nat_lit 269595469588911688763925622913719542861047066126211143584377803515214535850544732111564511060650502570230211551882523348381665991035413610453322487629951104415862029294034812347510928223112643805848744142800160887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1433415916310877014892198231097690868821283889954983002021542639114891754658766630921283365962876746257936958454840806813907029935816928801924206940001296754287937612691532441924162125675682068332198759606698404835082322261047380354770967781200890487)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581486569187961580202524484978091470767899463296614320183334360338479274454977349365681026479311359104636324907819568583495248334035219643193633908951588109264262046687954551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144474782434718502239992502093601402472750246885443901440897866374600662046542929586668791391463147127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417397206481562530478490301543167992418110289750800442848682694124253005445082643287128928567943747515652895156373315895517871911095975875233715354425550132128817831152106900424567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394911267368929068577663199671384592868079822367289146368736192981218479265288816247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394914972659245556623008455396239350857357734500318962166765648964015334044073461367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 618636488224345168223219347743585588777542779730836922452726294669981642775568498851069176094363468563550647859044214038028787460831922864480236669576036016735231698624964097176765478907790288652036493813465543761994857838913063287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYYNY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 1842190 sub_14NNYYYNNNYYNY_part40 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYNY_part36 : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYYNY_part37 sub_14NNYYYNNNYYNY_part40)

private theorem sub_14NNYYYNNNYYNY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 1842191 sub_14NNYYYNNNYYNY_part36 = true := by
  unfold sub_14NNYYYNNNYYNY_part36
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part40_ok_lit sub_14NNYYYNNNYYNY_part37_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part34 : AttachEnum :=
  (.split 21 sub_14NNYYYNNNYYNY_part35 sub_14NNYYYNNNYYNY_part36)

private theorem sub_14NNYYYNNNYYNY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 3939343 sub_14NNYYYNNNYYNY_part34 = true := by
  unfold sub_14NNYYYNNNYYNY_part34
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part36_ok_lit sub_14NNYYYNNNYYNY_part35_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part32 : AttachEnum :=
  (.split 9 sub_14NNYYYNNNYYNY_part33 sub_14NNYYYNNNYYNY_part34)

private theorem sub_14NNYYYNNNYYNY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 3939855 sub_14NNYYYNNNYYNY_part32 = true := by
  unfold sub_14NNYYYNNNYYNY_part32
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part34_ok_lit sub_14NNYYYNNNYYNY_part33_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part30 : AttachEnum :=
  (.split 4 sub_14NNYYYNNNYYNY_part31 sub_14NNYYYNNNYYNY_part32)

private theorem sub_14NNYYYNNNYYNY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 3939871 sub_14NNYYYNNNYYNY_part30 = true := by
  unfold sub_14NNYYYNNNYYNY_part30
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part32_ok_lit sub_14NNYYYNNNYYNY_part31_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part28 : AttachEnum :=
  (.split 26 sub_14NNYYYNNNYYNY_part29 sub_14NNYYYNNNYYNY_part30)

private theorem sub_14NNYYYNNNYYNY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 71048735 sub_14NNYYYNNNYYNY_part28 = true := by
  unfold sub_14NNYYYNNNYYNY_part28
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part30_ok_lit sub_14NNYYYNNNYYNY_part29_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part26 : AttachEnum :=
  (.split 24 sub_14NNYYYNNNYYNY_part27 sub_14NNYYYNNNYYNY_part28)

private theorem sub_14NNYYYNNNYYNY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 87825951 sub_14NNYYYNNNYYNY_part26 = true := by
  unfold sub_14NNYYYNNNYYNY_part26
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part28_ok_lit sub_14NNYYYNNNYYNY_part27_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part24 : AttachEnum :=
  (.split 22 sub_14NNYYYNNNYYNY_part25 sub_14NNYYYNNNYYNY_part26)

private theorem sub_14NNYYYNNNYYNY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 92020255 sub_14NNYYYNNNYYNY_part24 = true := by
  unfold sub_14NNYYYNNNYYNY_part24
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part26_ok_lit sub_14NNYYYNNNYYNY_part25_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part22 : AttachEnum :=
  (.split 23 sub_14NNYYYNNNYYNY_part23 sub_14NNYYYNNNYYNY_part24)

private theorem sub_14NNYYYNNNYYNY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 100408863 sub_14NNYYYNNNYYNY_part22 = true := by
  unfold sub_14NNYYYNNNYYNY_part22
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part24_ok_lit sub_14NNYYYNNNYYNY_part23_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part20 : AttachEnum :=
  (.split 25 sub_14NNYYYNNNYYNY_part21 sub_14NNYYYNNNYYNY_part22)

private theorem sub_14NNYYYNNNYYNY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 133963295 sub_14NNYYYNNNYYNY_part20 = true := by
  unfold sub_14NNYYYNNNYYNY_part20
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part22_ok_lit sub_14NNYYYNNNYYNY_part21_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part18 : AttachEnum :=
  (.split 17 sub_14NNYYYNNNYYNY_part19 sub_14NNYYYNNNYYNY_part20)

private theorem sub_14NNYYYNNNYYNY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134094367 sub_14NNYYYNNNYYNY_part18 = true := by
  unfold sub_14NNYYYNNNYYNY_part18
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part20_ok_lit sub_14NNYYYNNNYYNY_part19_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part16 : AttachEnum :=
  (.split 16 sub_14NNYYYNNNYYNY_part17 sub_14NNYYYNNNYYNY_part18)

private theorem sub_14NNYYYNNNYYNY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134159903 sub_14NNYYYNNNYYNY_part16 = true := by
  unfold sub_14NNYYYNNNYYNY_part16
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part18_ok_lit sub_14NNYYYNNNYYNY_part17_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part14 : AttachEnum :=
  (.split 15 sub_14NNYYYNNNYYNY_part15 sub_14NNYYYNNNYYNY_part16)

private theorem sub_14NNYYYNNNYYNY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134192671 sub_14NNYYYNNNYYNY_part14 = true := by
  unfold sub_14NNYYYNNNYYNY_part14
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part16_ok_lit sub_14NNYYYNNNYYNY_part15_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part12 : AttachEnum :=
  (.split 14 sub_14NNYYYNNNYYNY_part13 sub_14NNYYYNNNYYNY_part14)

private theorem sub_14NNYYYNNNYYNY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134209055 sub_14NNYYYNNNYYNY_part12 = true := by
  unfold sub_14NNYYYNNNYYNY_part12
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part14_ok_lit sub_14NNYYYNNNYYNY_part13_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part10 : AttachEnum :=
  (.split 13 sub_14NNYYYNNNYYNY_part11 sub_14NNYYYNNNYYNY_part12)

private theorem sub_14NNYYYNNNYYNY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217247 sub_14NNYYYNNNYYNY_part10 = true := by
  unfold sub_14NNYYYNNNYYNY_part10
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part12_ok_lit sub_14NNYYYNNNYYNY_part11_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part8 : AttachEnum :=
  (.split 8 sub_14NNYYYNNNYYNY_part9 sub_14NNYYYNNNYYNY_part10)

private theorem sub_14NNYYYNNNYYNY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217503 sub_14NNYYYNNNYYNY_part8 = true := by
  unfold sub_14NNYYYNNNYYNY_part8
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part10_ok_lit sub_14NNYYYNNNYYNY_part9_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part6 : AttachEnum :=
  (.split 5 sub_14NNYYYNNNYYNY_part7 sub_14NNYYYNNNYYNY_part8)

private theorem sub_14NNYYYNNNYYNY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217535 sub_14NNYYYNNNYYNY_part6 = true := by
  unfold sub_14NNYYYNNNYYNY_part6
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part8_ok_lit sub_14NNYYYNNNYYNY_part7_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part4 : AttachEnum :=
  (.split 7 sub_14NNYYYNNNYYNY_part5 sub_14NNYYYNNNYYNY_part6)

private theorem sub_14NNYYYNNNYYNY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217663 sub_14NNYYYNNNYYNY_part4 = true := by
  unfold sub_14NNYYYNNNYYNY_part4
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part6_ok_lit sub_14NNYYYNNNYYNY_part5_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYYNY_part2 : AttachEnum :=
  (.split 6 sub_14NNYYYNNNYYNY_part3 sub_14NNYYYNNNYYNY_part4)

private theorem sub_14NNYYYNNNYYNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217727 sub_14NNYYYNNNYYNY_part2 = true := by
  unfold sub_14NNYYYNNNYYNY_part2
  exact joinAttachSplit sub_14NNYYYNNNYYNY_part4_ok_lit sub_14NNYYYNNNYYNY_part3_ok_lit (by rfl)

private theorem sub_14NNYYYNNNYYNY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYYNY_trie [1317901] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317901 8 0 (.pin (.branch (some sub_14NNYYYNNNYYNY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_14NNYYYNNNYYNY : AttachEnum :=
  (.pin (.branch (some sub_14NNYYYNNNYYNY_trie) [] sub_14NNYYYNNNYYNY_part2))

private theorem sub_14NNYYYNNNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317901 8 0 sub_14NNYYYNNNYYNY = true := sub_14NNYYYNNNYYNY_branch sub_14NNYYYNNNYYNY_part2 sub_14NNYYYNNNYYNY_part2_ok_lit

private noncomputable def sub_14NNYYYNNNYYNN : AttachEnum :=
  (.skipNonCanon false 25)

private theorem sub_14NNYYYNNNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317900 7 0 sub_14NNYYYNNNYYNN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYYN : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYYNY sub_14NNYYYNNNYYNN)

private theorem sub_14NNYYYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317900 7 1 sub_14NNYYYNNNYYN = true := by
  unfold sub_14NNYYYNNNYYN
  exact joinPieces sub_14NNYYYNNNYYNN_ok_lit sub_14NNYYYNNNYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYY : AttachEnum :=
  (.split 1 sub_14NNYYYNNNYYY sub_14NNYYYNNNYYN)

private theorem sub_14NNYYYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317900 7 3 sub_14NNYYYNNNYY = true := by
  unfold sub_14NNYYYNNNYY
  exact joinPieces sub_14NNYYYNNNYYN_ok_lit sub_14NNYYYNNNYYY_ok_lit (by rfl)

private def sub_14NNYYYNNNYNYY_trie : Trie := ⟨12357859765469926632801367009221064867216549584330662413991841042841115043399790805817242062097840193231736524280630555040744673900223892457829250430323479260882175982647759583612183420973034127931698858425107372720891433700740035876863998549409602339174515891506600642095620149968797308674670705395090966669277509647186334817848215598329715819615393388433963362429780163969605322454538915754753652147660277610434437260912211203774614593832442362712925933425083458119326324462136461382320509398121563501536240⟩

private noncomputable def sub_14NNYYYNNNYNYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 32768 1 221184 sub_14NNYYYNNNYNYY_part3 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 8192 1 1069058 sub_14NNYYYNNNYNYY_part5 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 16384 1 69633 sub_14NNYYYNNNYNYY_part7 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 65536 1 393217 sub_14NNYYYNNNYNYY_part9 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 131072 1 67372040 sub_14NNYYYNNNYNYY_part11 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 128 1 10486624 sub_14NNYYYNNNYNYY_part13 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 256 1 5244480 sub_14NNYYYNNNYNYY_part15 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 64 1 22020144 sub_14NNYYYNNNYNYY_part17 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 32 1 42205208 sub_14NNYYYNNNYNYY_part19 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 8388608 1 56623104 sub_14NNYYYNNNYNYY_part21 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 4194304 1 19922946 sub_14NNYYYNNNYNYY_part23 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 16777216 1 100665360 sub_14NNYYYNNNYNYY_part25 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYYNNNYNYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 33554432 1 67371009 sub_14NNYYYNNNYNYY_part27 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part29 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115497099114243091920307444844724459097578527399217057636148526649866807538055785170515005880872586739228928206376436566018432305616845196786268685904037997579610710071358348077253207457416939383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYYYNNNYNYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 16 1 789518 sub_14NNYYYNNNYNYY_part29 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part31 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535058267508714273356534888387679991055442750217796126006328186501125570184469205534730149056274333584116283687142503538549367430829986350711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYYYNNNYNYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 67108864 1 1579015 sub_14NNYYYNNNYNYY_part31 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part33 : AttachEnum :=
  (.split 21 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675401806067163941144653176640918460287614082927467386635541461759700805451181719736875228877633880493532402495039025136261389466746585129443873876100365051561591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135251970625493564971501825816285933384778854056749026672035141580463278419750078059242818288869963433418178982830521119587711768007424111317900781560503584214685857432602347520222036448123291511))) (.split 20 (pinCover (nat_lit 21667177208678903322429907456773458771675674462213216696480164039210617205000217978802862767588220039660662737353585354967754587994403899540995919733612610935)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658555871351392927226654183344109853216300471223448309650939044213449500490085188803186327811120999119153491082418062967)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528078056118378819381925143494240025021225914004688009052759663336352423422792260085701359906857663212296715181318376907288698949363022995840279200595190805169783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503342406715092532372183521789969367134621991465472822611570905016709760997136705216235993059258795639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667177208678903324111088702953295072455497586986053565932130768180656627700918658981289820805398635478535338683887104133076165831584217441713910406948586871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503278194517417277410681288098191313381578163811827316100013812363365526827393247003675772131682289271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776061239163709779380160893098520978702110499736450858441421760970528526362785353022523776910837636903907736129873879030353072984247702940412570415570317419949608975648542510548855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYNYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 512 1 3935246 sub_14NNYYYNNNYNYY_part33 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412677827106423465168557862026199042770357098459888730093385262444570690276712393399229194337530797557920272591130068855))) (.split 20 (pinCover (nat_lit 115011431088051253132436999489585021287275189546260410539634771221833464124797589896675740783377102572138742085741152552885640231346717824481925147410723251482668089168419082907910250551855941495)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107256160129690502365876838630902585303737524037186615720998595101616098315692275778604599024497850638340436284659305349281434238922131319)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532925176491451947312699853197476259128535575338068643264407567585922179225898431197812745835416905002282199783708062104572205937746898387662373647160066049911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807710397328262107616701449865067412835437536116647845880556173539637343752050313711140095445508225520858458378089616188118610046317542915779360474138487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25061042745951143189754565923220855157441352197313315792416425485682620574177370106526073378321918676024455006990088637542717934251336215156361141147708687735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707532978807723184205457303369826463853123884079964828374851319114334087651201670490208954983120633418672058523639639922714382897111465595841741242886009924224887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786186101389773624122434462278026272290075221659752731286747705670753947774607023014656203155650890663968686186317328280602909415275939915006424878392544069239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYNYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 2097152 1 1580039 sub_14NNYYYNNNYNYY_part35 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 268270262085261329878724008018798464092832395757931436723312389896755137132515426985476207412661580604884510238889324006737352162778749234418829419067231259916480130217958691313953401843733687462568868188159740023)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50332363211237267520131780394789081255879436142250901611951172829270393695827814703766448646633153983124318212172790262827906250152097491735307650780677969336427433001006204535))) (.split 20 (pinCover (nat_lit 266297711122173484825624108198726237391623374917358321299732118830213282562412837044275073324291651292013272986148918574158688174561485192190784635202990360945003538346371428194394664156870936203854459403536173175)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25438130541429831981617740202296812667039680066912386564146404567984204069406568693154812293470239686805129776767938755762014887430633216656837016003908470135))) (.split 20 (pinCover (nat_lit 265639443390407944853480942431793214975400380944964157277033915650224196231716341494168821724476088412491094503003871914003613634639887053185541738063626048886722747080531814733005362114629079930100746253014927479)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938660582683978544712508044109519664722772752303960213890181610235267596109848020975543379785153007296358699564915265356547730545197523423461749880455866110091045247339246716791)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227635580671541833864962189471328426949669608308099909387755273781037081375386893992031814760578680439))) (.split 20 (pinCover (nat_lit 269583901502877545110443117473220611892794124673425103063714550192763754490454546289022602669734180827430304587867307603421624052876041926052979658733415048457878235959735816805266509718597299327311615867077265527)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744648688186147238385667864646773449250105029537256724226832281424809902719364760044352172579119984067552989566446695957947003720924265646592431580773249983045039886627691112969726985242487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115488222770631107641640156362871406287747114529664504575425267334407625657851466387966962315958227657822873068006677100234059964260262082615261528651253367848626048368968313300380379993050580855))) (.split 20 (pinCover (nat_lit 269583901502877545110443117473220611892794124673425103063714550192763754490454546289022602669734180827430304587867239250793512163870148409188938040600146143454811005514138151148112288617929093350882487514395838583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21988962962215012451384224157408705486630013070344646560815780478894359116479530801910276567932566447927817801823412653446392064180660217598463512223437555063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730779597058870081870877438867335822455562978546484901554028197444953767052245166193504020766248249275733698852030022551415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 621621370308261229827775943118232634837193419396738936476427936557600505746880287087540250014922347944754451095848262776418818760774461526312557077481886580396931898611065635198054734663103105482386001164117877842501537850600851831))) (.split 20 (pinCover (nat_lit 269583901502877545110443117473220611892794124673425103063714550192763754490454546289022602669734180827430304587867239250793512163870148409188938040600146143454811005514138151148112288617929093350882487514395838583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50332363211237267520185411626509047539524820476466923801104335821866747665147857984961022025125673027138169036811165777663978300173702858571019918417187073438247087730661066359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430774188238908076839619908114418396921710798086406246860162038803206457861847542083413129938597409878498623665101016314550336116975362114935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605351637764194089664816705080582289179271263938093159867437896840578902701113869943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943082513627774545687591463434763179898098421293322715766549607574968218432592545655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913985463643251436522605377616174148168449353158420264746044657417982359962407771511576082475417895540293973102761400264944377660928331041804716375530064841756859722467754718584241142729279351))) (.split 20 (pinCover (nat_lit 115203070232028678891503387014110114112038441569882107566778037725419403237928385917192689546958631496714525261889631482008655841505594911920803652847401810552112674180573262308486131783397803895)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913985463643251436522605377616174144736889329436388793609285137737097823610425935261737166485935773010400460271394671692805528828290535797257596887834329700756151274825345279697133106459051895)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913659880302758700825104250296228212620146231175808279589327212383970381205218129950412348049262602107484720474339324785419969074264758332612243899094430032129880727952093205067262176163792759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913985463643251436522605377616174148168449353158420264746044657417982359962407771511576082475413557859589678637380269284174489384824778804467225798196574204371840171984577891213248141591840631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703358813448279432280643958676289469598486601784057455334187759062194979067258742739024219248433304207718462130207499383611642467323724138947656699379329479962096675080898167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1426369371201144094018063593450989354014747099125197519166517711434714068695202765064327268267147027892586690562550689735412412758074742713584987170406296041576316617860208231116129448131942764006149227635717209813264637686733899007466792296955251319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYYNNNYNYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 3 2 1842188 sub_14NNYYYNNNYNYY_part38 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019884660036972581099927816818895358804215141906755381495609613369378357413188994679))) (.split 20 (pinCover (nat_lit 269585195729214711155884891803077077714201765430436610112446155402901041337871026609072154542474307300814491120514686311771070308068580414287014035386766226962982061955404221234144861242014066723391570659223013495)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1415881491348148646626276735968045312760499143901719875619416349699935700447252259073274477488202458100241375657258482888657764428540912496025352428610239030979414367098950390986492061358286186987587008767904377260017109076150768537861528185848531575)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50088759921982666733886486433630910712663572385864879335585029281016931050310231430987577676498428261682734791769293348982573818852141983117483196142283524995133893274056590967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379845242064460401605357224223647835515071205460619278156864651656537914724474540729984698537344501367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943078808337458057642246207709908421908820509160292899968520151592171363653807900535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913985463643251436522605377616174148168449353158420264746044657417982359962407771511576082475417895540293973102761400264944377660928331041804716375530064841756859722467754718584241142729279351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYNYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 1 1 1842188 sub_14NNYYYNNNYNYY_part39 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part37 : AttachEnum :=
  (.split 1 sub_14NNYYYNNNYNYY_part38 sub_14NNYYYNNNYNYY_part39)

private theorem sub_14NNYYYNNNYNYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 1 1 1842190 sub_14NNYYYNNNYNYY_part37 = true := by
  unfold sub_14NNYYYNNNYNYY_part37
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part39_ok_lit sub_14NNYYYNNNYNYY_part38_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50583558209202455611516414264339637624016051247574530698218687580035105933852161501890901895159884472049529227319532693595357983253217852557134237628411129418220538126301398647))) (.split 20 (pinCover (nat_lit 269583901502877545110442560543166863943488987315306420553391956455269452949147111201056550706682536442988943517866404943049659512352322204442542704075581317732331494059078468326565960722743647341160825870411106423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455607693679855356250674879136003021427249299665236274458167070780237281305581944909034228866655651386507255720652923916477732260172491051202039894112612395779703)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25061933005067576630689918727882213591216902441276749366223793751882289405006091444946753447251349279403699833508453527978327339120462261052980378341273503095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608067324517645847934462849559947939575743355470149838906937902558888867315827922399273591236571786992474789463864991774280775513398351423228134988681644082807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115497133923433727152772806762189550692855132999977058258800043386618259635254026603519629313975973088286443843551948792162538200944199572309059012053652046137386135333714650060694085781208303479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608067324517645847934462849559947939575743355470149838906937911102706640696982841164548918902676699945260730155292173730273463997720544686622684676555469751927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116958541227656348992185857374206896173704347673004821749848970519172091885561431276653418395802277489119052971147092792938762653943968875413283877153298189062073957558292967147213577885808068471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608068162505653956340982836905435853830045495595736620324094678709900309935073225953480564570346161856862069508157227605509157799627831681168820336578542438007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYYNNNYNYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 1842190 sub_14NNYYYNNNYNYY_part40 = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNYY_part36 : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYNYY_part37 sub_14NNYYYNNNYNYY_part40)

private theorem sub_14NNYYYNNNYNYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 1842191 sub_14NNYYYNNNYNYY_part36 = true := by
  unfold sub_14NNYYYNNNYNYY_part36
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part40_ok_lit sub_14NNYYYNNNYNYY_part37_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part34 : AttachEnum :=
  (.split 21 sub_14NNYYYNNNYNYY_part35 sub_14NNYYYNNNYNYY_part36)

private theorem sub_14NNYYYNNNYNYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 3939343 sub_14NNYYYNNNYNYY_part34 = true := by
  unfold sub_14NNYYYNNNYNYY_part34
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part36_ok_lit sub_14NNYYYNNNYNYY_part35_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part32 : AttachEnum :=
  (.split 9 sub_14NNYYYNNNYNYY_part33 sub_14NNYYYNNNYNYY_part34)

private theorem sub_14NNYYYNNNYNYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 3939855 sub_14NNYYYNNNYNYY_part32 = true := by
  unfold sub_14NNYYYNNNYNYY_part32
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part34_ok_lit sub_14NNYYYNNNYNYY_part33_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part30 : AttachEnum :=
  (.split 26 sub_14NNYYYNNNYNYY_part31 sub_14NNYYYNNNYNYY_part32)

private theorem sub_14NNYYYNNNYNYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 71048719 sub_14NNYYYNNNYNYY_part30 = true := by
  unfold sub_14NNYYYNNNYNYY_part30
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part32_ok_lit sub_14NNYYYNNNYNYY_part31_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part28 : AttachEnum :=
  (.split 4 sub_14NNYYYNNNYNYY_part29 sub_14NNYYYNNNYNYY_part30)

private theorem sub_14NNYYYNNNYNYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 71048735 sub_14NNYYYNNNYNYY_part28 = true := by
  unfold sub_14NNYYYNNNYNYY_part28
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part30_ok_lit sub_14NNYYYNNNYNYY_part29_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part26 : AttachEnum :=
  (.split 25 sub_14NNYYYNNNYNYY_part27 sub_14NNYYYNNNYNYY_part28)

private theorem sub_14NNYYYNNNYNYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 104603167 sub_14NNYYYNNNYNYY_part26 = true := by
  unfold sub_14NNYYYNNNYNYY_part26
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part28_ok_lit sub_14NNYYYNNNYNYY_part27_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part24 : AttachEnum :=
  (.split 24 sub_14NNYYYNNNYNYY_part25 sub_14NNYYYNNNYNYY_part26)

private theorem sub_14NNYYYNNNYNYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 121380383 sub_14NNYYYNNNYNYY_part24 = true := by
  unfold sub_14NNYYYNNNYNYY_part24
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part26_ok_lit sub_14NNYYYNNNYNYY_part25_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part22 : AttachEnum :=
  (.split 22 sub_14NNYYYNNNYNYY_part23 sub_14NNYYYNNNYNYY_part24)

private theorem sub_14NNYYYNNNYNYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 125574687 sub_14NNYYYNNNYNYY_part22 = true := by
  unfold sub_14NNYYYNNNYNYY_part22
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part24_ok_lit sub_14NNYYYNNNYNYY_part23_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part20 : AttachEnum :=
  (.split 23 sub_14NNYYYNNNYNYY_part21 sub_14NNYYYNNNYNYY_part22)

private theorem sub_14NNYYYNNNYNYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 133963295 sub_14NNYYYNNNYNYY_part20 = true := by
  unfold sub_14NNYYYNNNYNYY_part20
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part22_ok_lit sub_14NNYYYNNNYNYY_part21_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part18 : AttachEnum :=
  (.split 5 sub_14NNYYYNNNYNYY_part19 sub_14NNYYYNNNYNYY_part20)

private theorem sub_14NNYYYNNNYNYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 133963327 sub_14NNYYYNNNYNYY_part18 = true := by
  unfold sub_14NNYYYNNNYNYY_part18
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part20_ok_lit sub_14NNYYYNNNYNYY_part19_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part16 : AttachEnum :=
  (.split 6 sub_14NNYYYNNNYNYY_part17 sub_14NNYYYNNNYNYY_part18)

private theorem sub_14NNYYYNNNYNYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 133963391 sub_14NNYYYNNNYNYY_part16 = true := by
  unfold sub_14NNYYYNNNYNYY_part16
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part18_ok_lit sub_14NNYYYNNNYNYY_part17_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part14 : AttachEnum :=
  (.split 8 sub_14NNYYYNNNYNYY_part15 sub_14NNYYYNNNYNYY_part16)

private theorem sub_14NNYYYNNNYNYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 133963647 sub_14NNYYYNNNYNYY_part14 = true := by
  unfold sub_14NNYYYNNNYNYY_part14
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part16_ok_lit sub_14NNYYYNNNYNYY_part15_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part12 : AttachEnum :=
  (.split 7 sub_14NNYYYNNNYNYY_part13 sub_14NNYYYNNNYNYY_part14)

private theorem sub_14NNYYYNNNYNYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 133963775 sub_14NNYYYNNNYNYY_part12 = true := by
  unfold sub_14NNYYYNNNYNYY_part12
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part14_ok_lit sub_14NNYYYNNNYNYY_part13_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part10 : AttachEnum :=
  (.split 17 sub_14NNYYYNNNYNYY_part11 sub_14NNYYYNNNYNYY_part12)

private theorem sub_14NNYYYNNNYNYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134094847 sub_14NNYYYNNNYNYY_part10 = true := by
  unfold sub_14NNYYYNNNYNYY_part10
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part12_ok_lit sub_14NNYYYNNNYNYY_part11_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part8 : AttachEnum :=
  (.split 16 sub_14NNYYYNNNYNYY_part9 sub_14NNYYYNNNYNYY_part10)

private theorem sub_14NNYYYNNNYNYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134160383 sub_14NNYYYNNNYNYY_part8 = true := by
  unfold sub_14NNYYYNNNYNYY_part8
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part10_ok_lit sub_14NNYYYNNNYNYY_part9_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part6 : AttachEnum :=
  (.split 14 sub_14NNYYYNNNYNYY_part7 sub_14NNYYYNNNYNYY_part8)

private theorem sub_14NNYYYNNNYNYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134176767 sub_14NNYYYNNNYNYY_part6 = true := by
  unfold sub_14NNYYYNNNYNYY_part6
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part8_ok_lit sub_14NNYYYNNNYNYY_part7_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part4 : AttachEnum :=
  (.split 13 sub_14NNYYYNNNYNYY_part5 sub_14NNYYYNNNYNYY_part6)

private theorem sub_14NNYYYNNNYNYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134184959 sub_14NNYYYNNNYNYY_part4 = true := by
  unfold sub_14NNYYYNNNYNYY_part4
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part6_ok_lit sub_14NNYYYNNNYNYY_part5_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNYY_part2 : AttachEnum :=
  (.split 15 sub_14NNYYYNNNYNYY_part3 sub_14NNYYYNNNYNYY_part4)

private theorem sub_14NNYYYNNNYNYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134217727 sub_14NNYYYNNNYNYY_part2 = true := by
  unfold sub_14NNYYYNNNYNYY_part2
  exact joinAttachSplit sub_14NNYYYNNNYNYY_part4_ok_lit sub_14NNYYYNNNYNYY_part3_ok_lit (by rfl)

private theorem sub_14NNYYYNNNYNYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYYNNNYNYY_trie [1317899] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317899 8 0 (.pin (.branch (some sub_14NNYYYNNNYNYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_14NNYYYNNNYNYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYYYNNNYNYY_trie) [] sub_14NNYYYNNNYNYY_part2))

private theorem sub_14NNYYYNNNYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317899 8 0 sub_14NNYYYNNNYNYY = true := sub_14NNYYYNNNYNYY_branch sub_14NNYYYNNNYNYY_part2 sub_14NNYYYNNNYNYY_part2_ok_lit

private noncomputable def sub_14NNYYYNNNYNYN : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_14NNYYYNNNYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317898 7 0 sub_14NNYYYNNNYNYN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYNY : AttachEnum :=
  (.split 0 sub_14NNYYYNNNYNYY sub_14NNYYYNNNYNYN)

private theorem sub_14NNYYYNNNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317898 7 1 sub_14NNYYYNNNYNY = true := by
  unfold sub_14NNYYYNNNYNY
  exact joinPieces sub_14NNYYYNNNYNYN_ok_lit sub_14NNYYYNNNYNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNYNN : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_14NNYYYNNNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317896 6 1 sub_14NNYYYNNNYNN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNNYN : AttachEnum :=
  (.split 1 sub_14NNYYYNNNYNY sub_14NNYYYNNNYNN)

private theorem sub_14NNYYYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317896 6 3 sub_14NNYYYNNNYN = true := by
  unfold sub_14NNYYYNNNYN
  exact joinPieces sub_14NNYYYNNNYNN_ok_lit sub_14NNYYYNNNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNY : AttachEnum :=
  (.split 2 sub_14NNYYYNNNYY sub_14NNYYYNNNYN)

private theorem sub_14NNYYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317896 6 7 sub_14NNYYYNNNY = true := by
  unfold sub_14NNYYYNNNY
  exact joinPieces sub_14NNYYYNNNYN_ok_lit sub_14NNYYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNNNN : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_14NNYYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317888 5 7 sub_14NNYYYNNNN = true := by decide +kernel

private noncomputable def sub_14NNYYYNNN : AttachEnum :=
  (.split 3 sub_14NNYYYNNNY sub_14NNYYYNNNN)

private theorem sub_14NNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317888 5 15 sub_14NNYYYNNN = true := by
  unfold sub_14NNYYYNNN
  exact joinPieces sub_14NNYYYNNNN_ok_lit sub_14NNYYYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYNN : AttachEnum :=
  (.split 4 sub_14NNYYYNNY sub_14NNYYYNNN)

private theorem sub_14NNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317888 5 31 sub_14NNYYYNN = true := by
  unfold sub_14NNYYYNN
  exact joinPieces sub_14NNYYYNNN_ok_lit sub_14NNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYYN : AttachEnum :=
  (.split 5 sub_14NNYYYNY sub_14NNYYYNN)

private theorem sub_14NNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317888 5 63 sub_14NNYYYN = true := by
  unfold sub_14NNYYYN
  exact joinPieces sub_14NNYYYNN_ok_lit sub_14NNYYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYY : AttachEnum :=
  (.split 9 sub_14NNYYYY sub_14NNYYYN)

private theorem sub_14NNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317888 5 575 sub_14NNYYY = true := by
  unfold sub_14NNYYY
  exact joinPieces sub_14NNYYYN_ok_lit sub_14NNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 16747337019789015669902130076235588487348311)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 1532495540963519952880135464645101642520182672647716967)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))

private theorem sub_14NNYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317440 6 27 sub_14NNYYNYY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317392 6 14 sub_14NNYYNYNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNYY : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180233566416989446167996482127877006807349012533663353750405813869238727459157042501303309698084783238600653785534920983671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818179585343982410410718140427886997126710432034509038769451671610235734941892320937837953974532367217799229169279240931181687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397412517053305371919523783890536841767969324707043201356637982659675022031264476936480824869293963004213045863313679555886540725279589495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071297167079012329632836185647781188844271870184792819042390674772252874173745462352706772464179885057217505232877069749517935434812834169847544069542318944028279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21988978753754677012043403114013244836132119859955805430712539184014859190721179679536750910630303153450210263773797736764711965883042954067309101863963526519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821455513616165537650889643957996559741337420098749903674503970569654240046738147679639679190245830386394640307318169857993234039496050039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (pinCover (nat_lit 9373403415637889455239657257434957120658298513218932157570575544370456239468357654417168384874294634120417487149321633930369360603379729527))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580121270813248490967759090077073811430412550397378758029180048799215477131269960624385710788411655287)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348379052859063380846150799749029038790874398234047624912808165209737762656297561666966113328502027643013304416572472701131404640275417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744036219688188975367330475528429482503752234612887014299124622854397095243768148475205602389754169746203111284279311896599951888128387684071372244706089593039303444193725365553972843251575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308130411190647839154200740168823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796549571678376499324807179085275579198777670326946746353057234478651579017998289747652795704582992242850298033021243936735890103743744985265914950161565833299575)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180233566416989446167996482127877006807349012533663353750405813869238727459157042501303309698084783238600653785534920983671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180233566416989446168005098225943616268056211667874146675213198603475083475895563549646411288235237842135329373653469037687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49965215222427386622663993868396542915143231143175842198276116051435577720800771616532518612610385319074704621832904809483597413765273611882567247855229266313210972340829095543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9420284868256846859813184850725596593884455335502892040810405595646627526655296997947637618792338284519575923158549985634290213422314357879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21988978753754677012019394983080960196063054513513404605340830411315110944157474968950991449118417397593818509191219539491514558508539903099159724990715200887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21684878053918675430309577876708566618179662296344199458026146642493098333935220828600983762377876118397888677124820014402266046920334317656907407813800691063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 9373403415637889455239657257434957120658298513218932157570575544370456239468357654417168384874294634120417487149321633930369360603379729527))) (.split 20 (pinCover (nat_lit 21881752897088219714989831882736998057383931322915435414224614895855956916699847945867546344661755397163068125112408598396819126621110798919916089366291678583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9419921093992978208914810760806558051123154919813744768933149799752072587775651920183195719536679302364558425619735117304004875802659325047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21720859201928320864381549222311822320102973537345225463051383385557635133955476639071756446315816898020077096970998277446185804376372086229243865929337668983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50337792325026065145128211982172414535529526627226154867033232439666430311304320252011858380572825783903998592264932134612937224729489399242127730439622796501617664726861416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086825500624075267507058509335931225132823664756220577707728898390899238405027591497844962033900592789721590371552051236191535160441910560314863101969877351554229324644681335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25)))

private theorem sub_14NNYYNYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317388 7 3 sub_14NNYYNYNNYY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNYN : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 9397026029079302483294617429580580769053128915769396420137153216501803335482014415412638739927328853574537650708645051131884321660802761847))) (.split 20 (pinCover (nat_lit 21721698008271594250620100284763520258611765140425959483463740462808291622514921343212112311211954109797879875255404426795552153177242908177798399344880125303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9397026029079302482527550083735277355471369910633456329282513500387884865312452629256251471682464124981906057006636263288719933235290768503)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397026029079302483294617429580580769053128915769396420137153216501803335482014415412638739927328853574537650708645051131884321660802761847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397026029079302483295564443740262465817487940694249826823302510578905390370401984460892781252748162799677752002202010668839714638104953975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397026029079302482647499619590920198656186047131926444561825073311228037864450829561897086720346453075163377839982039825507349551879619703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487626680237895056060782097979902273416845079096842635628625830691425461306974861832990644449917930731023917007096210520781391850924603522669504799417387615726448610525320076925428031757551479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397412517053305371919523783890536841776718327606207205961199379991504368775352057179485528039744521798607802264323383098568706026610164855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071297167079012329632836185647781188844271870184792819042390674772252874173745462352706772464179885057217505232877069749517935434812834169847544069542318944028279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21988978753754677012043403114013244836132119859955805430712539184014859190721179679536750910630303153450210263773797736764711965883042954067309101863963526519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821455513616165537650889643957996559741337420098749903674503970569654240046738147679639679190245830386394640307318169857993234039496050039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115487896574822116939108094291661434151308217838711438644753769153433976860535975572524804293710043883323639292803178664140032304306909651146058387543902283336837347800993832452281689587301549943))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580121270813248490967759090077073811430412550397378758029180048799215477131269960624385710788411655287)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348379052859063380846150799749029038790874398234047624912808165209737762656297561666966113328502027643013304416572472701131404640275417663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744036219688188975367330475528429482503752234612887014299124622854397095243768148475205602389754169746203111284279311896599951888128387684071372244706089593039303444193725365553972843251575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947059416097912478996659799710451065625740152717478289828758315668608771886692628525031565990815490528104700014492214619504595669659715293600989237863489461175387095597198149495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070482370248056380585652443790961629520694464942321704935618815529140308209639353162103491519406212215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086825500624075267507058509335931225132823664756220577707728898390899238409402092947426964336181291455636263771053591622252159518039769972128542025214038190934647556785899127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_14NNYYNYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317384 6 3 sub_14NNYYNYNNYN = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNY : AttachEnum :=
  (.split 2 sub_14NNYYNYNNYY sub_14NNYYNYNNYN)

private theorem sub_14NNYYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317384 6 7 sub_14NNYYNYNNY = true := by
  unfold sub_14NNYYNYNNY
  exact joinPieces sub_14NNYYNYNNYN_ok_lit sub_14NNYYNYNNYY_ok_lit (by rfl)

private def sub_14NNYYNYNNNYYYTrie : Trie := ⟨12249519648352686137561795398448870384824285710234795559377791833820064608932501115322508900521613061251481769540582398807211341745385740935860664540000763956596370945277089869393797982805275248315078209999631913661834733267906233378851605652935047732280425543428821324774578419928384958233049577796677807876158022909629384785390126684324200436807339399104431223517972558317118920957870414905323398739569188437619493455385071944993801662334563485408161512227705508290422820117468514699493492344463236880523768⟩

private theorem sub_14NNYYNYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317383 8 0 (.pin (.branch (some sub_14NNYYNYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNYYNYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNYYNYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNYYNYNNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 8192 1 2150400 sub_14NNYYNYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 32768 1 213120 sub_14NNYYNYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 65536 1 409664 sub_14NNYYNYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 16384 1 1054976 sub_14NNYYNYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 131072 1 264225 sub_14NNYYNYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 32 1 16777432 sub_14NNYYNYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 16 1 33816652 sub_14NNYYNYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 64 1 8651136 sub_14NNYYNYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 128 1 5243648 sub_14NNYYNYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 8388608 1 56623104 sub_14NNYYNYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 16777216 1 104861696 sub_14NNYYNYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 33554432 1 67110913 sub_14NNYYNYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 4194304 1 3150336 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266307894684275469466406385524974598390512903690276562645481249981988935570179411448575676658613441120350674644962217231563493294420769218631035377365002997330635046397318186671926791662598471485970399661374376055))) (.split 20 (pinCover (nat_lit 49963282924181796549099043543145118177717708367765923532427599303584135116842387154482732701234560386098014416752209700698500315077311358911596082632325943206723666968674567799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49839617723444792578858015100919900057465132082385153714479281144692590885224887647180655270757056697016462917535539370517346483682799603181263744810122677501310592858397542007)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49839617723444792578858015100919900057464768308121285063569704456751631312642996786636365963622394330095486279219955272435603639040718740068617367083244541352686631448891033207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114922334109488095243519150002049732303271350678746552392425427722773487602731242881990121067038987851697569466735622312623931963411094140946209163511726433373057662994296668508783796092477310839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487414294122993166655896103169144126549239309269253002505673947818049861195297990674671755240953606386682369624894674083182163857180023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49839617723444792578858015100919900057464768308121285063569704456751631312642996786636365963622394330095486279219955272435603639040718740068617367083244541352686631448891033207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57788971939004758984425606599535610976162974610519468476869572609391417160373520416303248866092974214613084377065490989210572305899129241541209739321481374171073406286948402807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 8 1 1838598 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115202469790486636901616602455923111424774644688194988497223053936410958843428251541839166915914761699641256447770957585900004883658658384461480253721949564163464631359094679759996802034486216567))) (.split 21 (pinCover (nat_lit 58040162514156179149692331078590505113187051628148784877636591810680515523865588376971541298742364729038217188363408872593969153244453103201671802080814436648644236850035230327)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830088658518437392038955319808542446222378970451165531555288154992049195092344074468963860912497550191650812205284708054379224524432682582080894919573828122248823)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 269584095106590499877213017721950582558646485851218682924495202610930302691494903925020711531671002711896417464883288624869935424363047310336122016255006649583654571249743189166644150516134236099680358201157552247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511288239463972263158672259506186910175065266799657180616915710140472191305683384264897379313235428213337079529073151764187008111062584016760071352258157842418517028713090656569207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814443778896649712312754665558238946953380448346855759195714412252364817961608397791388708554274590353496249678858601243273268420876003097013785987414854768592759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551373723172041015951125861905498232552049203115339822196677746191763421021133834147595220456088230202057723487711600209178031121797850721574358957342364875890160209298863523416218469603715893495927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116917920141323744921550953761286204656950957548172060903390822568753292093711776140031203344405052589719306151336442120789569807113087349883165580604943908802435036372095289589102724111209138039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 256 1 3673606 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133831498635744891524783747633756312997708382920101476172472453500018992185248621008466636379553790137577695829226540086292540597403582869422619415858785664834209270580493197069240000133858920311))) (.split 20 (pinCover (nat_lit 269585185696148600843107016055574272896812229027129163351186117938638011149062303372454092079012881586699020783868631040066753199041979433081182912016654789603702983087342226280387258700401034819627143857370105975)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118545964538665551471197337043949287874144772546040792764558995077158274109052290325712110450220159851502695514325284300244418145359907655742391107258231)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266954477365799841547826111372796506744190272200252791784333065457878119694684554285610715114849215738566777254010906497789713687583091737604680580009449959627226429830152237188617140830427527306712098869561264247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602580088151046756884647307651315952674018050001859925650143514041623744611101549027063633284734503486769015915912169335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786438223422515929725762133663260666016155600310425724254993793238632650985542853446514005914378605445511173425571317024286016130782153683315218311067741521527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602422326212174474301795350191170645381727708243883537336740561660571683866812048469935925730959999034911988138658826103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831502986893720928841915986199099601352172208407558226600292575928889902050432389571923817729974684933342318043423487052064721626718349533691170076200390502120626915351043714748485743957051255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 2097152 1 1576455 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58656335476421337588814920961857339525638034799835937288350776753552228057881104394857535961387902198118741536968709607704337640621178655606696519642987827772241436965115135607))) (.split 20 (pinCover (nat_lit 265187649400418012420977759682293629047030363818703566126863862899795309190278917574800511371603042801381313318406178600181191909847706958696123223925279649038032683944221276448932539121312007272845328535139715191)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978508947850820933674973461443387211342551135925416626191679937248912791696847391190438148391523048643752393147859029267977828992159912301134029978666615)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978508947850820933674973461443387211322696517005422732923599713458190995039103235799305047161006754166456730567056125738915364698931849183776152579278455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407668947048705711273534055618007513223917541890206145252358836452473984249717563649745277565796759446258107123204282172844710161946386185811936707695150711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21796339459360678682505170305108051865657635905066932121316699840360293971897536902004892216785272099358774841431531528681655904367404308393334232817712760183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240421186136801358054107917719207456970344053552786040312441303930669387590269589569602177325056548843806273843149636811610186761130280783730170888419390739580535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168860660301622851046863540896407326334661209981266653523385908345719312921689008182813171644579311645897782374964283377271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 67108864 1 1842179 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 116343680386438393918619091851275966556279662506088727059312887278839645100338390298908507779689508125391821178807364331366840402817284669516708273343387810021836961573277360183253063109475567479)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961367609026255607982812084812215114788446552445607435377342822119030440793040102984124350952088820268964157682036929495593367125755808226437603991929227759251596935628392055))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780964622190282856322156243527512487693347483845962605792286798355347819395021100731149406463186058384573331402772186999)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961126080987675405560250826988078595601053659076354338039672653397929908604342667808424288101818239682918891615965499621882015023490521711975022619852468591357519939075376759))) (.split 20 (pinCover (nat_lit 1433360704304783901003514658520868078923404752345094208363130342727312493947411474386403679555843525770924077415619523246256963953320913900916775012106333721106160681003551061361222253304699983431322424359219912546279213065252321733700856405713488503)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224654321499765327275165212755682015002227892028468767523168151184194193642646128046672738926441602755205182594009530229078793796482558353856877723152140003772023)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017202637912137792779358062069473228123164407662872552983678798269238947102521333712247))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042971484931699107380655295450834401224344905720034933309168661725038819680990529399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218713740504177679642381006765059174738065131082281180036350742990620041016069953804314933819845204116008523642229032311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224653999600839403094263804611873370252656563327700608689290688297059821832088747001212413073218368393092588134031682046410620556379596506584934921820269045679735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269585296060653226592731335598042252925360001688193264944697747047618881288862114977697997834992358375489321716228341146035620993784571271045353914009670160163433136303968949869133381711775318063768609289197848695))) (.split 20 (pinCover (nat_lit 265640194134477536469903670129252622661814217236394242607684700314922826473967581335277484066444148614880641627193137267594558533076499986383719065121856320733499098261695537116457614152568476293475181030838110327)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269585296060653226592731335598042252917447362996796640894704585424811810276766818103245630332852679530627631140702661741935530297607101998812520614690727380206040498787141274066558084233244203292899798234856163447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265639443390407944835151068647298456518982834379334648813334938420040815696872309116383120990399335713631121764350510611588617523298084971052554735581254487640354052494295754059804695492302061446597669712703785079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 618589108409225331947316309277470644623441627900766730629375839723576574044151267357129499603442228263701934509456424607906581933487713182404297546340186183054097901185106340801684676555540895834407604392421094782925695672103471479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258125375532887341582367452853752160770672692726263311570332791278558377225281584171161045303624271223))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096344801151916862706524304163397890946112349908638145299727108001394948245254664280617211195156334455)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111718067015300597290579123973350876403061849536827143186694162455227742524921223404049996636221843977917786137934421786366398054598167802384658902967425500791)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224653999600839403094263804611873370252656633934717522082437132500154865171996750721943464793368544592397438150223578891143014236930986702603315790512938743301751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054535662072163788427912030396890784250710393484466670481255021688955943149739686561143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50085032809763259578699099939441284520373699099208360978815885306523938590702068340015010825154676721760707803457928114390528321145389979822817233635530259804205436940212242039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017202637912137792779358062069522267980380772950905125785723296771171536243693588645239))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042971484931699107380655295450834401224344905720034933309168661725038819680990529399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396643435027370355070405926917136925123540518209867954538551285221485620704740662395934993521322536191230885441478934737335168285285614711)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224653999600839403094263804611873370252656563326322465113378340768268451502047989718852143548058575026402584133608809532801167404887550224740765568731505346283127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730155932531447829046499419773686788919520833644093237889753036875956318348129650935159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585296060653226592731335598042252925360001688193264944697747047618881288862478751961866485901935063430281288810232006579910300919229932676014064279909002520321222956771900848749943640623998229595715919919712375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054535662072163788427912030396890784250710394181364957610818439390131682964901200987511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115203070232028678890513980494063123435457777747870630601396815626558010048690135494736981674231218325017353420862780738583027875890546929883589840512493741495148598917499416109040778914275002231))) (.split 20 (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929899541933173853285794024632315686913646325905067353791209093939381426828026144088442735476166937380810619256471912717193592499815098210060151)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203070232028678883553949004793383772350743213199801479412236309147084159905313206101722154812230792640889377578702799550145782322819729496400942664969617564758947698126243666332074372539615095)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116098340999978226893755731970745424100843108110343306372457779243665572129994504562167144289721558528819087067699330667444917625384656307473729815059793511382550305600663627079566615528699135863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203070232028678890513980494063123435457777747870630601396815626558010048640017220253774112383891158713368199874022646848085980106364409606026702184098552081769372169610743144007808444563195767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268270262085261329878724008018798464084632111339588906740711766538458775298465999737926764171791110988701987088021177074597447130121495853918072921962897516123926127270723151495154377734994539155433962841036687479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317368495591584955997416363788812688656001494617721778035832713730513286921627105367525495672243330921445720330695083895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25436559465553564360482234775737252738452623045069529523862421526451131128072099040214355586541035086083781330926564643784281548348898409118585556235841504631))) (.split 20 (pinCover (nat_lit 116913380670615231270178108427176329162571900417465927575619517043374708176465064711616710687694401932595590082045180935742760394081121589021536668446364486333922116239377615948672081532275394423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21988978651459659448961215193775573895523198422954605726286691405336454658992239319044893183885003043600613795224409944418555362606552595581672240602124715383)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086825766239945693942624636125850751611206795495716082282869128193989261087692495303350685315515142815430575248396656556427820008147880880214054079216015811254653988210017911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25436559465553564360482234775737252738452623045069529523862421526451131128072099040214355586541035086083781330926564643784281548348898409118585556235841504631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269595569920350204200777079215139775777076764941745553129504740728629014016940884372294275801073893295755176704249409024972094859121547399489910718499342864529877744442504127106564233509524321141853019090239621239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25436559465553564360482166285943635989614165453976956367444550165441604463495013322820375139319144998471047403238778660854458281115553043267905129873438475639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191809657015012296310670723394147996516732449677698800806004518359342157675561770616183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114962473461688451629866006415119525026573844288477206089424045474637271341888697357585052466923440468358261648638772869897136522061498947949940203815604238220260872666109055010910184554935617399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 1842695 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 68951559 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 71048711 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 71048967 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 71048975 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNYYNYNNNYYYPNNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 75243279 sub_14NNYYNYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNYYNYNNNYYYPNNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 108797711 sub_14NNYYNYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNYYNYNNNYYYPNNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 125574927 sub_14NNYYNYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNYYNYNNNYYYPNNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 133963535 sub_14NNYYNYNNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_14NNYYNYNNNYYYPNNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 133963663 sub_14NNYYNYNNNYYYPNNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_14NNYYNYNNNYYYPNNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 133963727 sub_14NNYYNYNNNYYYPNNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNNN : AttachEnum :=
  (.split 4 sub_14NNYYNYNNNYYYPNNNNNNY sub_14NNYYNYNNNYYYPNNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 133963743 sub_14NNYYNYNNNYYYPNNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNNN : AttachEnum :=
  (.split 5 sub_14NNYYNYNNNYYYPNNNNNY sub_14NNYYNYNNNYYYPNNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 133963775 sub_14NNYYNYNNNYYYPNNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNNN : AttachEnum :=
  (.split 17 sub_14NNYYNYNNNYYYPNNNNY sub_14NNYYNYNNNYYYPNNNNN)

private theorem sub_14NNYYNYNNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134094847 sub_14NNYYNYNNNYYYPNNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNNN : AttachEnum :=
  (.split 14 sub_14NNYYNYNNNYYYPNNNY sub_14NNYYNYNNNYYYPNNNN)

private theorem sub_14NNYYNYNNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134111231 sub_14NNYYNYNNNYYYPNNN = true := by
  unfold sub_14NNYYNYNNNYYYPNNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNNN_ok_lit sub_14NNYYNYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPNN : AttachEnum :=
  (.split 16 sub_14NNYYNYNNNYYYPNNY sub_14NNYYNYNNNYYYPNNN)

private theorem sub_14NNYYNYNNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134176767 sub_14NNYYNYNNNYYYPNN = true := by
  unfold sub_14NNYYNYNNNYYYPNN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNNN_ok_lit sub_14NNYYNYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYPN : AttachEnum :=
  (.split 15 sub_14NNYYNYNNNYYYPNY sub_14NNYYNYNNNYYYPNN)

private theorem sub_14NNYYNYNNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134209535 sub_14NNYYNYNNNYYYPN = true := by
  unfold sub_14NNYYNYNNNYYYPN
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPNN_ok_lit sub_14NNYYNYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYYP : AttachEnum :=
  (.split 13 sub_14NNYYNYNNNYYYPY sub_14NNYYNYNNNYYYPN)

private theorem sub_14NNYYNYNNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYYNYNNNYYYTrie [1317383] 8 8 0 0 134217727 sub_14NNYYNYNNNYYYP = true := by
  unfold sub_14NNYYNYNNNYYYP
  exact sub_14NNYYNYNNNYYYJoin sub_14NNYYNYNNNYYYPN_ok_lit sub_14NNYYNYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYYNYNNNYYYTrie) [] sub_14NNYYNYNNNYYYP))

private theorem sub_14NNYYNYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317383 8 0 sub_14NNYYNYNNNYYY = true := by
  exact sub_14NNYYNYNNNYYYPin sub_14NNYYNYNNNYYYP sub_14NNYYNYNNNYYYP_ok_lit

private noncomputable def sub_14NNYYNYNNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYYNYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317382 7 0 sub_14NNYYNYNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNYY : AttachEnum :=
  (.split 0 sub_14NNYYNYNNNYYY sub_14NNYYNYNNNYYN)

private theorem sub_14NNYYNYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317382 7 1 sub_14NNYYNYNNNYY = true := by
  unfold sub_14NNYYNYNNNYY
  exact joinPieces sub_14NNYYNYNNNYYN_ok_lit sub_14NNYYNYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNYN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYYNYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317380 6 1 sub_14NNYYNYNNNYN = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNNY : AttachEnum :=
  (.split 1 sub_14NNYYNYNNNYY sub_14NNYYNYNNNYN)

private theorem sub_14NNYYNYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317380 6 3 sub_14NNYYNYNNNY = true := by
  unfold sub_14NNYYNYNNNY
  exact joinPieces sub_14NNYYNYNNNYN_ok_lit sub_14NNYYNYNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNNNN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYYNYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317376 5 3 sub_14NNYYNYNNNN = true := by decide +kernel

private noncomputable def sub_14NNYYNYNNN : AttachEnum :=
  (.split 2 sub_14NNYYNYNNNY sub_14NNYYNYNNNN)

private theorem sub_14NNYYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317376 5 7 sub_14NNYYNYNNN = true := by
  unfold sub_14NNYYNYNNN
  exact joinPieces sub_14NNYYNYNNNN_ok_lit sub_14NNYYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYNN : AttachEnum :=
  (.split 3 sub_14NNYYNYNNY sub_14NNYYNYNNN)

private theorem sub_14NNYYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317376 5 15 sub_14NNYYNYNN = true := by
  unfold sub_14NNYYNYNN
  exact joinPieces sub_14NNYYNYNNN_ok_lit sub_14NNYYNYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNYN : AttachEnum :=
  (.split 4 sub_14NNYYNYNY sub_14NNYYNYNN)

private theorem sub_14NNYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317376 5 31 sub_14NNYYNYN = true := by
  unfold sub_14NNYYNYN
  exact joinPieces sub_14NNYYNYNN_ok_lit sub_14NNYYNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNY : AttachEnum :=
  (.split 6 sub_14NNYYNYY sub_14NNYYNYN)

private theorem sub_14NNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1317376 5 95 sub_14NNYYNY = true := by
  unfold sub_14NNYYNY
  exact joinPieces sub_14NNYYNYN_ok_lit sub_14NNYYNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYYNN : AttachEnum :=
  (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 6130028931613560019278072335035473979985382046550720615)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1532592001401211545538411237819281707378415227025752167)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 16))))

private theorem sub_14NNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316864 4 127 sub_14NNYYNN = true := by decide +kernel

private noncomputable def sub_14NNYYN : AttachEnum :=
  (.split 9 sub_14NNYYNY sub_14NNYYNN)

private theorem sub_14NNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316864 4 639 sub_14NNYYN = true := by
  unfold sub_14NNYYN
  exact joinPieces sub_14NNYYNN_ok_lit sub_14NNYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYY : AttachEnum :=
  (.split 10 sub_14NNYYY sub_14NNYYN)

private theorem sub_14NNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316864 4 1663 sub_14NNYY = true := by
  unfold sub_14NNYY
  exact joinPieces sub_14NNYYN_ok_lit sub_14NNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160177531112413135167292204183228512577964572202238055)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 3213876089652197187816673610691339127171113881059895498309751)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 401734523043220708590722239155858908842884707024532128202871)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))

private theorem sub_14NNYNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316480 6 23 sub_14NNYNYYY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316368 6 14 sub_14NNYNYYNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNYY : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734712221264624913424721341646455))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734712221264624913424721341646455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729675591843101260835968226751901874987922948553244380719586273839064591384459260342104092565884175479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796553342735048466369790953436756246987258534488566152157708282105630267171796878486508015416574140720181513891991429945822638760352303722895022959218187036657271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200237841904362924932604217299764663559202959199829757620176094327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236389659191846667945712580409908813188516952227153840953844737561362830492792549765328029453719651288183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115207203895717772018949644064728308194604825246894152683346773835698451831854666982979325107619733025774816294362084280461508178767444964984049632456827982365527388590057973948978059516278212471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642648231028208980942976397451457131519338294113649037793671888856767115215931819422107294428266114946422870200353911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316403549609966323010905671398548462824476175231517864183996447214549710455630591877631729879400911204533609416906852282265149749920887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580052173510987323304621350103875737896883510556457295123116603129372597613808765507756303679163991159)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348378737744470307333004464380407635563782540677831447764736129724437565595294050095146264154740780206048063048763942069292933367107594356343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682899935929248886683131662944933079147345137339020076556823086368367147330471041607391881656865587408337698578956619022608850529773697435255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244285868525386163745988665550922079583177237965271858461386856774083974896122770738771627261099574391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397709964216749429219839799106896766725810551269900091253616231980695565647584800665527039317724616533297405305696778713663394107751466103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070478032567352086120302573903427907278654052001930254553323745341163390336257398808205709886120592503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864411354097826534743607139313303997220277444305120995528073522950132835913655933085372997927002720765559))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452031000700200553529409743767370633047797406791646042873801324714172872119398308533631634173440035386837620885396847097910574525918541672310745226174072439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734712221264624913424721341646455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729675591843101260835968226751901874987922948553244380719586273839064591384459260342104092565884175479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207486648090524010548165664389242814383521410449560904245152906184311093090723789331324068838990882575646006213397239030305025088192962871668610194487066148236220305994716941021512171629447031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9373790252968273803087267013606024345729611379645426005874438145458435989200134997869530349554969531725854829152641538210533501887930500215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115211942224491833757420958497890036138492924923837651499546371479327784623336775199521197993925480819215570951518158322699795259452439773443340853505017300329975427008613597981491118959153448823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9420284868256846859824387448747517623704977362023289734416735451134023482625065150385706827644722799215345544671360329221437073314531050615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183505047616189982255327010913731327724704827307012564151166471625716058745951082495377030755698843930427812411948243420279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316758456746183535762728472539689678238596420193543349255644415939346785030219512148491416978122272566404712107429115914626777032492151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463))) (.split 20 (pinCover (nat_lit 21881752897088219714989831882736998057383772149300496222449511737554221949343199763678212364513074753353729117481077869603863670898137558006070510299772880247)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9419921093992978208914810760806558051123154919813744768933149799752072587775651920183195719536679302279199722420073604215431034909371729015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682899935929248886683131662944933079147345137339020076556823086368367147330471041607391881656865587408337698578956619022608850529773697435255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244285868525386163745988665550922079583177237965271858461386856774083974896122770738771627261099574391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50337792325026065145128211982172414535529526627226154867033232439666430311304320252011858380572825783903998592264932134612937224729489399242127730439622796501617664726861416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070478032567352086120302573903427907278654052001930254553323745341163390336257398808205709886120592503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25)))

private theorem sub_14NNYNYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316364 7 3 sub_14NNYNYYNNYY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNYN : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,2),(1,2048),(1,524288),(1,1048576),(1,513),(1,4096)])) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864411354097826534743607139313303997220277444305120995528073522950132835913655933123151929719591138297463))) (.split 20 (pinCover (nat_lit 21721698008271594250620100284763520258611765140425959483463740462808291622514921343212112311211954109797879875255404426795552153177242908177798399344880125303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236389659191846667945712580409908813188516952227153840953844737561362830492792549765328029453719651288183)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734712221264624913424721341646455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398472406943507205278671888534108421050363990849344773650220251537895123688767109698511508144197272695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071297167079012329632836185332666595770758724007186136511446165766654118141904682783274555930597836253361616775287165403042504287236498995928549655737422699431543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21720808440398869607593275301625693073755424032884898115776976317803735882208822067075638063098615459283595079129328757468751662780222390683620656736780223863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366660581848746236398408194745831950317141807240642535262678884200463317863238194998595195863510808556237173198489191543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963160299887071293717757598353148142451961218016067043608118040503978811090556306830948560491090596409198403467394088146701799456189362192688143288514011035269498635104290423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814400129046058881205094834746308578159252018149415847014828718317419209791353770077460542492486765095098640787484135209250182586817941115831671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21684877235558536463655583114435303902549391838962100509592914934983785796613008514252793162352751713480166710339318591616296491855468380747260125636223632759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115487896574822116939108094291661434151308217838711438644753769153433976860535965570514076095184707278276737702360667214257648370529670752063560720245295710652587671630898373071275136300829181815))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580052173510987323304621350103875737896883510556457295123116603129372597613808765507756303679163991159)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354580550048742506489096421006240798738992159300098716590068649801179173159472488980633080726490236689224624789998471112211747474444371613582711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682899935929248886683131662944933079147345137339020076556823086368367147330471041607391881656865587408337698578956619022608850529773697435255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244285868525386163745988665550922079583177237965271858461386856774083974896122770738771627261099574391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947059416097912478996406674769823724245161477538981066566655290807722097981180132735104773717188873245902442080413414829341105981551891209508449039291770829479692545974058157943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397709964216749429219839799106896766725810551269900091253616231980695565647584800665527039317724616533297405305696778713663394107751466103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086825500624075267507058509335931225132823664756220577707728898390899238409397755266722669870831421568102541529013178681860709135744699784151624231060246351301203242166322807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_14NNYNYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316360 6 3 sub_14NNYNYYNNYN = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNY : AttachEnum :=
  (.split 2 sub_14NNYNYYNNYY sub_14NNYNYYNNYN)

private theorem sub_14NNYNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316360 6 7 sub_14NNYNYYNNY = true := by
  unfold sub_14NNYNYYNNY
  exact joinPieces sub_14NNYNYYNNYN_ok_lit sub_14NNYNYYNNYY_ok_lit (by rfl)

private def sub_14NNYNYYNNNYYYTrie : Trie := ⟨12249519648352686137561704339419925296220894043159888711266188071082683132366657972145322852680777430208008183540493359802985874332119488996823001431763955084164936832209612584121354181433832550870028103303899410376092172222857602027742680197988520204166525416694509987353933300932090630421699721194696954665703451398050940028070849854598119029716712525225673216287541000554545230695781468715780859314245991699030504367359680558612930678442368408836193638182270748892154974179746074043486345093247644880462328⟩

private theorem sub_14NNYNYYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316359 8 0 (.pin (.branch (some sub_14NNYNYYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNYNYYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNYNYYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNYNYYNNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 32 1 16777432 sub_14NNYNYYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 64 1 8389008 sub_14NNYNYYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 16 1 33817612 sub_14NNYNYYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 128 1 5505792 sub_14NNYNYYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 8192 1 16831488 sub_14NNYNYYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 32768 1 4407296 sub_14NNYNYYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 16384 1 8460288 sub_14NNYNYYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 65536 1 393730 sub_14NNYNYYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 131072 1 262401 sub_14NNYNYYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 8388608 1 56623104 sub_14NNYNYYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 16777216 1 104857600 sub_14NNYNYYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 4194304 1 3146752 sub_14NNYNYYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 33554432 1 67112961 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115492639186692952769499523836210103517837415965823631414022108018672542231793395794728812993562527112453551833288674079720288420899282123188237130110141791690866603718554468651398323795213485943))) (.split 20 (pinCover (nat_lit 49963282924181796549099043543145118177717708367765923532427599303584135116842387154482732701234560357149550395656966248723358238530148665965143045247966028602797263440069002871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900566950376755979568638511808954611492882078210963274563216779900028279)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952760682949405612594835776393768960544036233830908240354392209592117591739089846021817163342399827954012030047029668945553527359227226041243262413643447695753131222223900142405495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901280580736541168076594103766220590742101121383794352817872878926148755299241657823830242415331048740490471310356579703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207486648090524010548165664389242817831107850683378004158247868354878260031894708362297542563754233961058929441781656307820807330353222464070018586241908325410314144815417771375777009208002423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21614488724642357932022487419839547006901132517489425433612969571427143629580092963012900567003653179800055308167744797563847441039614750879939384443146536311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25061971568789125328947933832805625750619829844341888443263133318188026525072155702667308390299492089929953810398071613390241646136188219670577039669767374199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 8 1 1838598 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115202469790486636901616602455923111424774644688194988497223053936410958843428251541839166915914766037321960742236305574618401348095789552746689473115929158766026610173469446207285642610325849975))) (.split 21 (pinCover (nat_lit 58040162514156179149692331078590505113187051628148784877636749418705337802239782818631736067446794442523240351433198352734865007352950272330863241294119144506967762465054590583)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 116913380670615231277515138002238842052729126973531518246306086980816445753321580927493162515574582904501575577596216742762345278693836679544821292350394275067741758782857571553156869849145739127)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814443778896649712312754665558238946953379804516376645340963237386909579465710250107755419918626577181457524259215852807866202282962237615759639941967286321088375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814440384094925509448367454709779358690446260107659204889120754888522658522347730055176694620547086241563590934237054570863668404990343305774166287069426989729655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116913464632841705997430653604803814440384094925509448367454709779358690446270194572791202951234377618472911466091883715380020413984162152575550672269642899960784079985463343713604437263774713719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551373723172041015951125861905498232552049203115327035319482553777541915443152568808363125676316639946599608898108880321293230081210741388771883771003786008334327936966883646392879385512698019121271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116917920141323744921550953761286204656950957548172060903390822568753292093066498890494114178998267771603512290756127309222215056723197856917940744530077363214240753500183113314645743952974645111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 256 1 3673606 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133831498635744891524783747633756312997709116992330509333756914694447702464545609500713173492010731529706169938146878584715266372084411391448615429858173648520752926890217868235595929045434959735))) (.split 20 (pinCover (nat_lit 621621115825039773211273684504030762861118365167603146890260783125770631079680808349169449824207416348411584996341855070939612471768716167341201710286637735017748063863473816873111753871897458316166257815978695628780152412355234167)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 711570298817931540225104487689924151013852670129645516129622899277578417519767144142735135507658706542225431589438943926408315964057742031375234293528126071872223741945432938838994198043413289649916378454718299417161737655049324919)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308594425541824377475440889051859631705276920529268287087871819076428936112144703462649023644215473697180385640609598922754241418150948106703226173406763148526827301339769222094081809169228444186443847159031335031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602580088151046756884647307651315952674018050001859925650143514041623744611101548985276028167555695890903800613303814007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272868253577336707529549033332178219195568302642065539345064212620662485212778741343326137137513113789609125013306389242102311665941489517348687606212513198818450648790471149431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891524783747633756312997710118558751415860747221449854398155602422326212174474301795350191170645381727708243883537336740561660571683866812048469935925730959999034911988138658826103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831502986893720928841915986199099601352172221194435420308615290100708810583435151296353523863409219732632505631727906930137925487746062783938208502841380108580275332825936533916603656400602999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 2097152 1 1576455 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58656335476421337588814920961857339525638034799835937288350766751541499859355767789810634370945390748236357603191470708621839973322572082922446843472892368391234883678642767479))) (.split 20 (pinCover (nat_lit 265187649400418012420977759682293629047030363818703566126863862899795309190278894511733995674665198438561822798913183419736123344907588136918355998936901494336773955779199738173164649378691777879212392968917944439)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215412735512706436430575701399013175927329216835116735834005491436419401209009368395998708628323648029625505750549333623)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215393034810221689786020215048816620509461816469568869370936460740250522704246375005362882258549677365055496424641857143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481080858615562354550876164470183334744337424923843628088732765223153628119271068272500803936793608176909338863078429387605986967404548000190060453708031395447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168860640600920366300219053762685241668249265740992304876585403042571697657924440432247600320894758435630278707283155814007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240421186136801358054107917719207456970344053552786040312441303926331706885975124221613458928592111712637988633930242832015584199151466408963723599578814899947127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843533998216926535223577886224501168215412735512706436430575701399013175927329216835116735834005491436419401209009368395998708628323648029625505750549333623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 67108864 1 1842179 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 115488222770631107649840440781213936270348576694304139795828953957155921734375745491371747855028024388766055352067121875590643353014944388755498180608865211421699409279910305503504355688558102391)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21667289320821271455344717780386940458564043275134768953937398544203000631031134947118570483690181150243015420749976818525437470705892134172156052920257807735))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780964622190282856322156243527512487693317840618805004262991975809861435100423523563239124878633503963936118110673700727)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25438130541429831983159757302484679231832682687030571845650362707698080246590144983473199860597655217709690944673449068279527450121654064285233216456957691255))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231630882117542691889869726544408387495932432809681891657276828535781307895983491489734947853078710682672147199792622278432154504183410394653062256886024055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487897187290614906808468493688833200145010690445086602804499800903620336252904089267296396839911743644407143542622859310654586818588437153324730994771452109795998503547937429462706887958005623)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115488222770631107641640156362871406288014427790181827073128908427403625696208993484807576769468944566394354455781747433156168143405397974623767231942356262214019685473378715852018128888321410935))) (.split 20 (pinCover (nat_lit 614040715560671485168584540753892123741810565248482808589692641011694921280388098216913526989688965054912769961781052729134139141562446250310801429261075551308235488832388870655673974270205983946658988653069695103340632822600173943)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406288014323043280709654350856027800704994690223700805385640440146330310463742828449108555815388218695014734391534813017656892877765645609155084439169673474475895)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989067709116129871587613616949474601430352224218161864920119577245258526742791726675934847342514509093415788129730679700027097856858797251157476390813697399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017202634206847476291312716813797413222391494341873808840361849614012999573753289573751))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50085032809763259578699099939441284520208709226377338163402618778332406228535057379809654417062403308994405237841272967584653908838894849830188011941287223141399343581432448631)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584545316583634976317232630523446191196527937163130698134062747397462460034843131546438528953780440870186930032679749345696349943212759213751182249653375723026396874450185222911684630254648304865152430077118583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406288014427790181827073128908427403625696208993484807576769748767547763622247524625868300129693213221279763608431015835263387383056215845465899770966888027391863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258125375532887341461009873838663283905632703361977003389675031331284377095232584558437199982288242039))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096344801151916862706522422994260633141203105253455914311411632415980009186247476374008270137710348151)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794429305632988516168566721835536002454213872032974867851177743577413255488183255884919568010090766117950167908813599531650611733641245660087671)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268269511341191738263735945464658021663394710206931027434112835679901592785840179146194585594576905112059039489201249176234107037825418825981767515086461262916888180320564675582838754946486910642887896723552995447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268270262085261329878724008018798464084632111339588906740978240992632824409815381461269335388219338936584001302271391723862360681912509106866122605095747377906774086888646555892949956678500772745539122397737781367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054535658366873471939866685141165929492721115572333640665456992232973146294960901916023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639050977912708532616699963657204471297258138257031365017081280333122703902493022080157981672200115190957851785593247771558812398372252616055))) (.split 20 (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512587267118001297780957347344778456096349533072415873042941841704541505851360472905348016929747328552124651724616107304401606388892043127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396643435027370355070405926917136925123472165581756065532628125130286401042086946316902875325696943488995277651600128506991697982265558135)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821091694988904776195515193044676610384463229635288121465202385146495907478640912943953158084640006165961790761037548347549876804744447351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406288014427790181827073128908427403625696208993484807576769468944566394354455781747433156168143405397974623767231942356262214019685473378715852018128888321410935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286936493115255730155928826157512558454074517961934161531555731960208073955007419973521493350866290039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170069309347991057829030312311453318218733441206662426286923611616778054414304493148699551046990407526497942529736421417683610688390390518959119579864958327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317358493580856757472079758741911098213491925904475102063503059303197850611336008268690758561155059447048108101668702071))) (.split 20 (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929899541615175672899654238183552469530730020187016526507087846980844995954158623332600755967629482856424176084815459373971968369612599623419767)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203070232028678883553949004793383772350743213199801479412236309147084159905313206101722154532399267453848204680900012671402820559828971190582063186715272680262337776429586334623752662777333623)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116098340999978226893755731970745424100843108110343306372457779243665572129994504562167144289721558528819087067699330667444917625384656307473729815059793511382550305600663627079566615528699135863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406288014427790181827073128908427403625696208993484807576769468944566394354455781747433156168143405397974623767231942356262214019685473378715852018128888321410935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751052862622547587478900902488283600774312995268975090787967429021877202646807357824409180900628647978109707345332547847475964008835843959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268270262085261329878724008018798464084632111339588906740978240992632824409815041564094229331041762751674422537008013722318289075950236449207147361481512398851437865511161609114777007242251855124678577004472305783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114917917697675354074222077400984703731944340871956916180751121352416164336317358493580856757472079758741911098213491925904475102063503059303197850611336008268690758561155059447048108101668702071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169912200996316357076989275245419208952414425561759363701232470445236823186335882931414293538099202784087537742118668041836640495227881931933301345531004279))) (.split 20 (pinCover (nat_lit 116913380670615231270178108427176329162571900417465927575619517043374708176465064711616710687694401932595590082045151292515602792597900894081044053332106045979870577738520510235322322911140775799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21988978753754677010527580588913247865203065752000263084843234738783960464790282793945451916114527215361348505611747645364308571410090118018581571896333108599)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207204508186269984790897300261992189732393210477021866623744868708051058988481949911673197864273751881473848817995730138213324982036054451284202113891998384672702740825901197968159450117441399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417397206481562530478490568017622166467221639175155661469278049515407031079682403012277540065400720800532530981159075385433796354677218821747430346058986527811045170185549633423223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191809653309721979822625378138382530615111525172022065301257651492601914696298153444727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177125094596274516068028976713166815218294027947094396109705861479540837991034463147352322527152113015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170070127708130026066125209441891105724598541650940700177137976094752191688299435997207433805683404685822055878983266923887390147830720700616189284409476471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 114958017885287141874301613513706042897110893946825177100187776641738854066763701185262423962489660062659959326410316002974768905969034580519618026331917242258369432736190739760081652109292078967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 1842695 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 68951559 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 71048711 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 71048967 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 71048975 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNYNYYNNNYYYPNNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 104603407 sub_14NNYNYYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNYNYYNNNYYYPNNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 108797711 sub_14NNYNYYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNYNYYNNNYYYPNNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 125574927 sub_14NNYNYYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNYNYYNNNYYYPNNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 133963535 sub_14NNYNYYNNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNYNYYNNNYYYPNNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134094607 sub_14NNYNYYNNNYYYPNNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 16 sub_14NNYNYYNNNYYYPNNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134160143 sub_14NNYNYYNNNYYYPNNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_14NNYNYYNNNYYYPNNNNNNY sub_14NNYNYYNNNYYYPNNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134176527 sub_14NNYNYYNNNYYYPNNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNNN : AttachEnum :=
  (.split 15 sub_14NNYNYYNNNYYYPNNNNNY sub_14NNYNYYNNNYYYPNNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134209295 sub_14NNYNYYNNNYYYPNNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNNN : AttachEnum :=
  (.split 13 sub_14NNYNYYNNNYYYPNNNNY sub_14NNYNYYNNNYYYPNNNNN)

private theorem sub_14NNYNYYNNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217487 sub_14NNYNYYNNNYYYPNNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNNN : AttachEnum :=
  (.split 7 sub_14NNYNYYNNNYYYPNNNY sub_14NNYNYYNNNYYYPNNNN)

private theorem sub_14NNYNYYNNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217615 sub_14NNYNYYNNNYYYPNNN = true := by
  unfold sub_14NNYNYYNNNYYYPNNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNNN_ok_lit sub_14NNYNYYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPNN : AttachEnum :=
  (.split 4 sub_14NNYNYYNNNYYYPNNY sub_14NNYNYYNNNYYYPNNN)

private theorem sub_14NNYNYYNNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217631 sub_14NNYNYYNNNYYYPNN = true := by
  unfold sub_14NNYNYYNNNYYYPNN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNNN_ok_lit sub_14NNYNYYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYPN : AttachEnum :=
  (.split 6 sub_14NNYNYYNNNYYYPNY sub_14NNYNYYNNNYYYPNN)

private theorem sub_14NNYNYYNNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217695 sub_14NNYNYYNNNYYYPN = true := by
  unfold sub_14NNYNYYNNNYYYPN
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPNN_ok_lit sub_14NNYNYYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYYP : AttachEnum :=
  (.split 5 sub_14NNYNYYNNNYYYPY sub_14NNYNYYNNNYYYPN)

private theorem sub_14NNYNYYNNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYYNNNYYYTrie [1316359] 8 8 0 0 134217727 sub_14NNYNYYNNNYYYP = true := by
  unfold sub_14NNYNYYNNNYYYP
  exact sub_14NNYNYYNNNYYYJoin sub_14NNYNYYNNNYYYPN_ok_lit sub_14NNYNYYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYNYYNNNYYYTrie) [] sub_14NNYNYYNNNYYYP))

private theorem sub_14NNYNYYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316359 8 0 sub_14NNYNYYNNNYYY = true := by
  exact sub_14NNYNYYNNNYYYPin sub_14NNYNYYNNNYYYP sub_14NNYNYYNNNYYYP_ok_lit

private noncomputable def sub_14NNYNYYNNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYNYYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316358 7 0 sub_14NNYNYYNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNYY : AttachEnum :=
  (.split 0 sub_14NNYNYYNNNYYY sub_14NNYNYYNNNYYN)

private theorem sub_14NNYNYYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316358 7 1 sub_14NNYNYYNNNYY = true := by
  unfold sub_14NNYNYYNNNYY
  exact joinPieces sub_14NNYNYYNNNYYN_ok_lit sub_14NNYNYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNYN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYNYYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316356 6 1 sub_14NNYNYYNNNYN = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNNY : AttachEnum :=
  (.split 1 sub_14NNYNYYNNNYY sub_14NNYNYYNNNYN)

private theorem sub_14NNYNYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316356 6 3 sub_14NNYNYYNNNY = true := by
  unfold sub_14NNYNYYNNNY
  exact joinPieces sub_14NNYNYYNNNYN_ok_lit sub_14NNYNYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNNNN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNYNYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316352 5 3 sub_14NNYNYYNNNN = true := by decide +kernel

private noncomputable def sub_14NNYNYYNNN : AttachEnum :=
  (.split 2 sub_14NNYNYYNNNY sub_14NNYNYYNNNN)

private theorem sub_14NNYNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316352 5 7 sub_14NNYNYYNNN = true := by
  unfold sub_14NNYNYYNNN
  exact joinPieces sub_14NNYNYYNNNN_ok_lit sub_14NNYNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYNN : AttachEnum :=
  (.split 3 sub_14NNYNYYNNY sub_14NNYNYYNNN)

private theorem sub_14NNYNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316352 5 15 sub_14NNYNYYNN = true := by
  unfold sub_14NNYNYYNN
  exact joinPieces sub_14NNYNYYNNN_ok_lit sub_14NNYNYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYYN : AttachEnum :=
  (.split 4 sub_14NNYNYYNY sub_14NNYNYYNN)

private theorem sub_14NNYNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316352 5 31 sub_14NNYNYYN = true := by
  unfold sub_14NNYNYYN
  exact joinPieces sub_14NNYNYYNN_ok_lit sub_14NNYNYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYY : AttachEnum :=
  (.split 7 sub_14NNYNYYY sub_14NNYNYYN)

private theorem sub_14NNYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1316352 5 159 sub_14NNYNYY = true := by
  unfold sub_14NNYNYY
  exact joinPieces sub_14NNYNYYN_ok_lit sub_14NNYNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNY : AttachEnum :=
  (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 100433729919305385464001864196617447427789381352915374964855)) (.skipNonCanon false 25)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1532495906242697518010714845553626282015087155623755879)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315968 5 55 sub_14NNYNYNY = true := by decide +kernel

private noncomputable def sub_14NNYNYNNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 9073025000529662333401272696811048043642803144622183)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.done 7 .triv)))

private theorem sub_14NNYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315872 5 29 sub_14NNYNYNNY = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYNYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315856 5 14 sub_14NNYNYNNNY = true := by decide +kernel

private def sub_14NNYNYNNNNYYYY_trie : Trie := ⟨12465350169044080028519113248633561634016494404179765515004431520039481583914049885755656641617643293417058378684771437121390576380357635798519982580275050986290771271725481638316024702621477387779751979133872088815617155275595965401643112140679431630139657102433356667403913235132497564036183845623391171318536110854938096403978487299964777689815819805518899130966556436957995654300345102791000722691977630080212818945728495822859144737857349546560371119775917440236691874777419289585351489434668701122290672⟩

private noncomputable def sub_14NNYNYNNNNYYYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 32 1 33816792 sub_14NNYNYNNNNYYYY_part3 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 64 1 16908688 sub_14NNYNYNNNNYYYY_part5 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 128 1 8717056 sub_14NNYNYNNNNYYYY_part7 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 65536 1 442880 sub_14NNYNYNNNNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 131072 1 296192 sub_14NNYNYNNNNYYYY_part11 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 32768 1 4219136 sub_14NNYNYNNNNYYYY_part13 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 256 1 5244416 sub_14NNYNYNNNNYYYY_part15 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 16384 1 10498048 sub_14NNYNYNNNNYYYY_part17 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 8192 1 22024192 sub_14NNYNYNNNNYYYY_part19 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 16777216 1 113246208 sub_14NNYNYNNNNYYYY_part21 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 4194304 1 11535360 sub_14NNYNYNNNNYYYY_part23 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 8388608 1 35655680 sub_14NNYNYNNNNYYYY_part25 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 33554432 1 67112961 sub_14NNYNYNNNNYYYY_part27 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part29 : AttachEnum :=
  (.split 26 (.done 7 .triv) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 50086950011928805979343718808755672153347978916347244915753411492021075198555480448129211528409793072964057385477433065737604521966334915100676113870693546868717664752437102199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYNNNNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 16 1 67898382 sub_14NNYNYNNNNYYYY_part29 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part31 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 135279591084953182788967538009286366838966939889616193811984800669223423971179577443793152952715867499582319557346591873056693281926953278371905777575531191237744992800875137060214388689063708535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_14NNYNYNNNNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 67108864 1 1579015 sub_14NNYNYNNNNYYYY_part31 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part33 : AttachEnum :=
  (.split 21 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466472373608068008765716300297910405553432718908324009212633904366796827244289274719125851964824407617954221606786295351402151627363944991423341909895314025626520698468375004776311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135251970625493564971501825816285933384778854056749026672037393071104657744764388811033308494721992841561764646230609907470387840163837646742298316732495377949037277594641896282226308642879309687))) (.split 20 (pinCover (nat_lit 21667177208678903322429544031865971579988770081152444325926819811657399395339829216879480690125593135368423201212724171962362317473264652715589644983561880951)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658555871351392927226654183344109853216120997559038089160792177123374246570896988196175580157818252552834724361934210679)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396640240511229935997983829592125488224858318817600289766532447436562046089822098756766384296390871210114828886551796705348349493985412215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503342406715092532372004048125559146644475124375397568692382704409699013343833958649917226338774943351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202474141635466296360963155315861899942834332974744628783725169312220177259771935216719400656042855784761132503417850143951481812298550079406464200322135154163641723968050175144529667870689143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528082095338575438968528430764052503634139658565719445685878503278194517417277410501814433781092891431296721752062180825611756354779174090500437357005411198436983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776061239163709779380160893098520978702110499736450858441421760970528526362785353022523776910837636903907736129873879030353072984247702940412570415570317419949608975648542510548855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYNYNNNNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 512 1 3935246 sub_14NNYNYNNNNYYYY_part33 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713614836517436947912720588764339383233511250764416934574886130543211772865866415362552780428399297532212109017258595304971501956829907735264776309859495773815))) (.split 20 (pinCover (nat_lit 133831498635744891516747183106630185252396271292975096991515802950594457995542095159457108170644920894366371980627343705076204885574318341725372802066997326298122783444113972825143402276531013495)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786438223422515929725762133663260666016155600310425724254998236158416977329496240532441813393519355143841374262739334096899679276310092303671803520626762778231)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21684877235558536463584668072978505446853295956523475407651375086943211591776300264930523029589657131735981403449294116495296391194355506953856223129123226999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 50001922579269824626337286216760277695340270817772643534635334122386146552948795150532671000087425237690461915317738363444746170074269023285819237092488150984914371167106696823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 50001922579269824626337286216760277693844073337087673075878663761885518027903016054408297643677182898776049408777006825241961546533365538913834495088535480769419923782421775991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786439061423298233200175161219562076135416810431513174140217564166119312605726672528044179962714933684175329938258409310121777279842288401520680834664203617911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58040198956422807786438223422515929725762133663260666016104869132909411442249283407650545936657410948620623690215918772683605411258540464641756623143355334776220133563566196343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYNNNNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 2097152 1 1580039 sub_14NNYNYNNNNYYYY_part35 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 265640194134477536450138796710915304164786957477355429097426235684695019048511257739996688495848110274177338578276773829399280371805110610775611932862742361039766743993233035755319341644542081729157442154953443447)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21828183015981170306320487647060973729964902412519681075411667192371093353070644115362320143122779926043791038354946873157487975399818508579681070827356358007))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164518895151267516120258759672891194099736315029658887541084236959407381034950629276936526522347356722298713393422403703)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927028328887686639220549027311480988772939645936436858471351398308009879874592219857494762044881783136982017955268226694147321713550663833074433887975484581231805743030880810851123616827745824690731254102362231))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318599912931998564634958233567179120215049372567338038317824475053353340759085659063673429571589690571466970225811145252387420372084348774294705300288036225869737559978869262455)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654260179281611974376002221743010699475476939356005055604517330334503505107502201855765152432580381203429854629713776658843385479345956443663358057962423780983)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 612521623486016590185487249352568074929830295841108979926201760366371691773544970935696489088230705898763713610176388005846315573659914479385021549740516172584502630518119443261184245500788125710860616385176968367786930822413551991))) (.split 20 (pinCover (nat_lit 1433361291103141059020527887632833735121962937918390741538611755605100034594672075234800946052087957900255815533459931716465510696531939713007400940727327671339014372678672649064510217844311497540495940825786126370065160438304584410552050134665923191)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 612521623486016590185487249352568074911584993230118282881611109147913627844386099857841662990208185455394015390009442523155632590563562691336898698873439522028233246969180482876003306191489616534406033214081834214338540647802210679)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202513306289389627690806674147023366322933370964653060947817806157468388959930242985974049596803848072050529360626485282252359961420948520226353863652498187684893611502291765376731554445789047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115488222770631107641640156362871406287747114529664504575425267334407625657851466387966962315958227657822873068006675219064922706455352837960079297662937892263211109309961125393771438935604594551))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523070626175427984302984232953925079673204697597074992188863843005345284801794410615)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730789694900358680072476691307267826720053204058581603063820320886787619372459651682065899066060527024017500566412253988727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891610497224657394349269739057366388075698451587436549893972896002249659878618413983376370828897376200183232890833077904254170151218292905940322077110985536539595181786743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3305106112767692347822993269703269080426324299522873715089296774617155100474209594623462732396388936864937515968672828326120535706272680817343157180286816101577055005036877730013469252022049548572715200022186975788074797346030187914103622898820948239144238546234116983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019880954746656093054582561094040600814937229773725565697580157386581502634404349559))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523070626175427984302984232953925079673204697597074992188863843005345284801794410615)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50332363211237267520185411626509047539524820476466923801104335821866747665147853647280317730660323157250635314569215353254065353246838138260214105648463164917626434755615590007)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579552413445240537186651183843552783045574052197014142866809956626589493788562878710388802603517188817325295360309632051579992447620118063508349100930762289253218811508164215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612521623486016590185487249352568074929830295841108979926201760366371691773545809742039762474584896778623525683107218137137013137641367394793983992563830147687269688109413830718923673566727731157158890065660949483187075111735789943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943080632458637287882682218779580948909782945707907776707542419668359277375146559351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019882778867835323295018572163713127815899666321340442436602425462769416355743008375))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453424909106908733164511771814942215799981246823966839523069235786933604119446985310456225046851200443517056064285890453534089197928843383)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50332363211237267520185411626509047541043954572161878271123283644895802860395759240830581766776672205412046642570236331642229180139184138625855258958822727648896106227258623607)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773049725893043665018077197615813025190489113556848026173870919782518638107660982893918259615705344393034678593614019120311381228746482588108532778527349179319690427460600751073019785481619319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612521623486016590185487249352568074929830295841108979926201760366371691773545809742039762474584896778623525683107218137137013137641367394793983992563828757298775307925876583075454818940374234003600953941082996931375879507870222711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943080632458637287882682218779580948909782945707907776707542419668359277375146559351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNYNYNNNNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 3 2 1842188 sub_14NNYNYNNNNYYYY_part38 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579693612711275465335197324655780590293204143588928496429521745327665142227644124489315215019882778867835323295018572163713127815899666321340442436602425462769416355743008375))) (.split 20 (pinCover (nat_lit 269585195729214711155884891803077077714201765430436610112446155402901041337871026609072154542474307300814491120514759527732946112701292604948135988849264506628898173118130494935219488079050089011227947183720368247)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1415881491348148646528770588135189915045258403583905597472581051677747681176314353870556284303540417782307305474380964881865974788822638041229031867503783390870312234710328844363238166323500326083635277895324746079438777865322566427212663584129616503)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50088759921982666733886486433630910712663572385864879336233103897783330078939379252983465485036413538930813011399429223540654499038615058936121268492422660186505311480648369783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612545313393576508323099736232080595210954194424318070081239862908751589164337538620899068875757410620327395344983846750037331917354224876023748421544279449317602763960095111073022101546009005308979233347077674523649997245358541175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641640156362871406287747953336007777961779458214267437730134221902491260851310601169570692043943078808337458057642246207709908421908820509160292899968520151592171363653807900535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882777563400810334379853785882233782760275989498975501619984158246559969584046607649226399046667804124534386411170170487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961367609026255607984488086376822063614501665048427672761303079464539404734058449002697743001750111812156916856506146014811337455620752972927700910209355353618158522162284151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYNNNNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 1 1 1842188 sub_14NNYNYNNNNYYYY_part39 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part37 : AttachEnum :=
  (.split 1 sub_14NNYNYNNNNYYYY_part38 sub_14NNYNYNNNNYYYY_part39)

private theorem sub_14NNYNYNNNNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 1 1 1842190 sub_14NNYNYNNNNYYYY_part37 = true := by
  unfold sub_14NNYNYNNNNYYYY_part37
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part39_ok_lit sub_14NNYNYNNNNYYYY_part38_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50581625910956865538425774774007026466372687648713743254529013734659496083058733725436753081571952693700402135415586703363090154167735579889875927569680613406173486827172267639))) (.split 20 (pinCover (nat_lit 269583901502877545110442560543166863943487055017060830480301316964936841791504111027103250454679766978674106037626394610110604313178877053613566800677299804595653901068707694574655821994218118212727449506107361399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394913091490108298818099210753317084195969369739235503459843626593434480035125266039)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581486569187961580202524484978091470767899463296614320183347089213817820684784520473125487394223380675985883312902112741945843808479151097648902739821365240309393167615526519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612521623486016590185485313176714970449693625816090534758984144253748709698705683381678523487519158221103051990356846220239044247472835513516878890952207188643035590844728930821083272312933324846595305187659865765413498193967057271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116062983424237274915357325488501938930352808821125943987171422958711350830531952490373143844556277848862174388870255375187799223347085085612181854595881417154083579255247146029542973687464068983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394911267368929068577663199683644557195006933191620626720821358517246566313786607223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053681624774229056144483326252491883394913091490108298818099210753317084195969369739235503459843626593434480035125266039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608068162505653956340982836905435853830045495595736620324094678709900309935073224072311427312541252612219147241495839240748074340920909658798239482569594242679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNYNYNNNNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 1842190 sub_14NNYNYNNNNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYYY_part36 : AttachEnum :=
  (.split 0 sub_14NNYNYNNNNYYYY_part37 sub_14NNYNYNNNNYYYY_part40)

private theorem sub_14NNYNYNNNNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 1842191 sub_14NNYNYNNNNYYYY_part36 = true := by
  unfold sub_14NNYNYNNNNYYYY_part36
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part40_ok_lit sub_14NNYNYNNNNYYYY_part37_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part34 : AttachEnum :=
  (.split 21 sub_14NNYNYNNNNYYYY_part35 sub_14NNYNYNNNNYYYY_part36)

private theorem sub_14NNYNYNNNNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 3939343 sub_14NNYNYNNNNYYYY_part34 = true := by
  unfold sub_14NNYNYNNNNYYYY_part34
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part36_ok_lit sub_14NNYNYNNNNYYYY_part35_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part32 : AttachEnum :=
  (.split 9 sub_14NNYNYNNNNYYYY_part33 sub_14NNYNYNNNNYYYY_part34)

private theorem sub_14NNYNYNNNNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 3939855 sub_14NNYNYNNNNYYYY_part32 = true := by
  unfold sub_14NNYNYNNNNYYYY_part32
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part34_ok_lit sub_14NNYNYNNNNYYYY_part33_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part30 : AttachEnum :=
  (.split 26 sub_14NNYNYNNNNYYYY_part31 sub_14NNYNYNNNNYYYY_part32)

private theorem sub_14NNYNYNNNNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 71048719 sub_14NNYNYNNNNYYYY_part30 = true := by
  unfold sub_14NNYNYNNNNYYYY_part30
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part32_ok_lit sub_14NNYNYNNNNYYYY_part31_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part28 : AttachEnum :=
  (.split 4 sub_14NNYNYNNNNYYYY_part29 sub_14NNYNYNNNNYYYY_part30)

private theorem sub_14NNYNYNNNNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 71048735 sub_14NNYNYNNNNYYYY_part28 = true := by
  unfold sub_14NNYNYNNNNYYYY_part28
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part30_ok_lit sub_14NNYNYNNNNYYYY_part29_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part26 : AttachEnum :=
  (.split 25 sub_14NNYNYNNNNYYYY_part27 sub_14NNYNYNNNNYYYY_part28)

private theorem sub_14NNYNYNNNNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 104603167 sub_14NNYNYNNNNYYYY_part26 = true := by
  unfold sub_14NNYNYNNNNYYYY_part26
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part28_ok_lit sub_14NNYNYNNNNYYYY_part27_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part24 : AttachEnum :=
  (.split 23 sub_14NNYNYNNNNYYYY_part25 sub_14NNYNYNNNNYYYY_part26)

private theorem sub_14NNYNYNNNNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 112991775 sub_14NNYNYNNNNYYYY_part24 = true := by
  unfold sub_14NNYNYNNNNYYYY_part24
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part26_ok_lit sub_14NNYNYNNNNYYYY_part25_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part22 : AttachEnum :=
  (.split 22 sub_14NNYNYNNNNYYYY_part23 sub_14NNYNYNNNNYYYY_part24)

private theorem sub_14NNYNYNNNNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 117186079 sub_14NNYNYNNNNYYYY_part22 = true := by
  unfold sub_14NNYNYNNNNYYYY_part22
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part24_ok_lit sub_14NNYNYNNNNYYYY_part23_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part20 : AttachEnum :=
  (.split 24 sub_14NNYNYNNNNYYYY_part21 sub_14NNYNYNNNNYYYY_part22)

private theorem sub_14NNYNYNNNNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 133963295 sub_14NNYNYNNNNYYYY_part20 = true := by
  unfold sub_14NNYNYNNNNYYYY_part20
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part22_ok_lit sub_14NNYNYNNNNYYYY_part21_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part18 : AttachEnum :=
  (.split 13 sub_14NNYNYNNNNYYYY_part19 sub_14NNYNYNNNNYYYY_part20)

private theorem sub_14NNYNYNNNNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 133971487 sub_14NNYNYNNNNYYYY_part18 = true := by
  unfold sub_14NNYNYNNNNYYYY_part18
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part20_ok_lit sub_14NNYNYNNNNYYYY_part19_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part16 : AttachEnum :=
  (.split 14 sub_14NNYNYNNNNYYYY_part17 sub_14NNYNYNNNNYYYY_part18)

private theorem sub_14NNYNYNNNNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 133987871 sub_14NNYNYNNNNYYYY_part16 = true := by
  unfold sub_14NNYNYNNNNYYYY_part16
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part18_ok_lit sub_14NNYNYNNNNYYYY_part17_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part14 : AttachEnum :=
  (.split 8 sub_14NNYNYNNNNYYYY_part15 sub_14NNYNYNNNNYYYY_part16)

private theorem sub_14NNYNYNNNNYYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 133988127 sub_14NNYNYNNNNYYYY_part14 = true := by
  unfold sub_14NNYNYNNNNYYYY_part14
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part16_ok_lit sub_14NNYNYNNNNYYYY_part15_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part12 : AttachEnum :=
  (.split 15 sub_14NNYNYNNNNYYYY_part13 sub_14NNYNYNNNNYYYY_part14)

private theorem sub_14NNYNYNNNNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134020895 sub_14NNYNYNNNNYYYY_part12 = true := by
  unfold sub_14NNYNYNNNNYYYY_part12
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part14_ok_lit sub_14NNYNYNNNNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part10 : AttachEnum :=
  (.split 17 sub_14NNYNYNNNNYYYY_part11 sub_14NNYNYNNNNYYYY_part12)

private theorem sub_14NNYNYNNNNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134151967 sub_14NNYNYNNNNYYYY_part10 = true := by
  unfold sub_14NNYNYNNNNYYYY_part10
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part12_ok_lit sub_14NNYNYNNNNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part8 : AttachEnum :=
  (.split 16 sub_14NNYNYNNNNYYYY_part9 sub_14NNYNYNNNNYYYY_part10)

private theorem sub_14NNYNYNNNNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134217503 sub_14NNYNYNNNNYYYY_part8 = true := by
  unfold sub_14NNYNYNNNNYYYY_part8
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part10_ok_lit sub_14NNYNYNNNNYYYY_part9_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part6 : AttachEnum :=
  (.split 7 sub_14NNYNYNNNNYYYY_part7 sub_14NNYNYNNNNYYYY_part8)

private theorem sub_14NNYNYNNNNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134217631 sub_14NNYNYNNNNYYYY_part6 = true := by
  unfold sub_14NNYNYNNNNYYYY_part6
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part8_ok_lit sub_14NNYNYNNNNYYYY_part7_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part4 : AttachEnum :=
  (.split 6 sub_14NNYNYNNNNYYYY_part5 sub_14NNYNYNNNNYYYY_part6)

private theorem sub_14NNYNYNNNNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134217695 sub_14NNYNYNNNNYYYY_part4 = true := by
  unfold sub_14NNYNYNNNNYYYY_part4
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part6_ok_lit sub_14NNYNYNNNNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYYY_part2 : AttachEnum :=
  (.split 5 sub_14NNYNYNNNNYYYY_part3 sub_14NNYNYNNNNYYYY_part4)

private theorem sub_14NNYNYNNNNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134217727 sub_14NNYNYNNNNYYYY_part2 = true := by
  unfold sub_14NNYNYNNNNYYYY_part2
  exact joinAttachSplit sub_14NNYNYNNNNYYYY_part4_ok_lit sub_14NNYNYNNNNYYYY_part3_ok_lit (by rfl)

private theorem sub_14NNYNYNNNNYYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNYNYNNNNYYYY_trie [1315855] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315855 8 0 (.pin (.branch (some sub_14NNYNYNNNNYYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_14NNYNYNNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNYNYNNNNYYYY_trie) [] sub_14NNYNYNNNNYYYY_part2))

private theorem sub_14NNYNYNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315855 8 0 sub_14NNYNYNNNNYYYY = true := sub_14NNYNYNNNNYYYY_branch sub_14NNYNYNNNNYYYY_part2 sub_14NNYNYNNNNYYYY_part2_ok_lit

private noncomputable def sub_14NNYNYNNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNYNYNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315854 7 0 sub_14NNYNYNNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYYY : AttachEnum :=
  (.split 0 sub_14NNYNYNNNNYYYY sub_14NNYNYNNNNYYYN)

private theorem sub_14NNYNYNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315854 7 1 sub_14NNYNYNNNNYYY = true := by
  unfold sub_14NNYNYNNNNYYY
  exact joinPieces sub_14NNYNYNNNNYYYN_ok_lit sub_14NNYNYNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYYN : AttachEnum :=
  (.skipNonCanon true 4)

private theorem sub_14NNYNYNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315852 6 1 sub_14NNYNYNNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNYY : AttachEnum :=
  (.split 1 sub_14NNYNYNNNNYYY sub_14NNYNYNNNNYYN)

private theorem sub_14NNYNYNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315852 6 3 sub_14NNYNYNNNNYY = true := by
  unfold sub_14NNYNYNNNNYY
  exact joinPieces sub_14NNYNYNNNNYYN_ok_lit sub_14NNYNYNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNYNYNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315848 5 3 sub_14NNYNYNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNNY : AttachEnum :=
  (.split 2 sub_14NNYNYNNNNYY sub_14NNYNYNNNNYN)

private theorem sub_14NNYNYNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315848 5 7 sub_14NNYNYNNNNY = true := by
  unfold sub_14NNYNYNNNNY
  exact joinPieces sub_14NNYNYNNNNYN_ok_lit sub_14NNYNYNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNNNN : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_14NNYNYNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 7 sub_14NNYNYNNNNN = true := by decide +kernel

private noncomputable def sub_14NNYNYNNNN : AttachEnum :=
  (.split 3 sub_14NNYNYNNNNY sub_14NNYNYNNNNN)

private theorem sub_14NNYNYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 15 sub_14NNYNYNNNN = true := by
  unfold sub_14NNYNYNNNN
  exact joinPieces sub_14NNYNYNNNNN_ok_lit sub_14NNYNYNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNNN : AttachEnum :=
  (.split 4 sub_14NNYNYNNNY sub_14NNYNYNNNN)

private theorem sub_14NNYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 31 sub_14NNYNYNNN = true := by
  unfold sub_14NNYNYNNN
  exact joinPieces sub_14NNYNYNNNN_ok_lit sub_14NNYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYNN : AttachEnum :=
  (.split 5 sub_14NNYNYNNY sub_14NNYNYNNN)

private theorem sub_14NNYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 63 sub_14NNYNYNN = true := by
  unfold sub_14NNYNYNN
  exact joinPieces sub_14NNYNYNNN_ok_lit sub_14NNYNYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNYN : AttachEnum :=
  (.split 7 sub_14NNYNYNY sub_14NNYNYNN)

private theorem sub_14NNYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 191 sub_14NNYNYN = true := by
  unfold sub_14NNYNYN
  exact joinPieces sub_14NNYNYNN_ok_lit sub_14NNYNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNYNY : AttachEnum :=
  (.split 9 sub_14NNYNYY sub_14NNYNYN)

private theorem sub_14NNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1315840 4 703 sub_14NNYNY = true := by
  unfold sub_14NNYNY
  exact joinPieces sub_14NNYNYN_ok_lit sub_14NNYNYY_ok_lit (by rfl)

private noncomputable def sub_14NNYNN : AttachEnum :=
  (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 182688750013843454226463871898682673987360063575)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1532495540888201173244374641871327562558583999864242279)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 2867040076320088856818633581739531277882818647)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734632993102110649087402675603063))) (.split 20 (pinCover (nat_lit 21721751188082290499266008321986324588648273594060162189854926460079506825747770025124966151594821074530620221562460959630147600359131041880389632946748786039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682900007629393271807144381888591208864402605094927370739002577915972167873478441224348874279358332784696171734632993102110649087402675603063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913464632841705989230072371825799232534041247894653314077178831936542811967903310878133466679022108681674798541160105525507067411373004863403775414386207118427089490696242370149944436210075511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796553342735048466369790953436756246987258534488566152157708282105630267171796878486508015416574140720181513891991429945822638760352303722895022959218187036657271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397049092145818180232619402829764471214625097153825391574864087219125541157965162363566483263988269013153508407728124544112629766516966519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49965215222427386622409303617887766553647857022145189849293786441533645951374987981841514498723331193108229016585695656802397409850355367135381445868128053051056011219103188599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266307242701693420685103393846251545847583183049178315384551207197389785060707642631551210334377298504056222760556616734289678956113389858401812162112298162510070306025464740226423661591186070379404512719075018871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21988978753754677012043403114013244836132119859955805430712539184014859190721179679536750910630303153450210263773797736764711965883042954067309101863963526519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 21 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794430821455513616165537650889643957996559741337420098749903674503970569654240046738147679639679190245830386394640307318169857993234039496050039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463))) (.split 20 (pinCover (nat_lit 9396662254815433832324531373322161803580052173510987323304621350103875737896883510556457295123116603129372597613808765507756303679163991159)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350257224055215606876348378737744470307333004464380407635563782540677831447764736129724437565595294050095146264154740780206048063048763942069292933367107594356343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961126080987675405452988440518563682899935929248886683131662944933079147345137339020076556823086368367147330471041607391881656865587408337698578956619022608850529773697435255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744036219688188975367330475528429482503752234612887014299124622854397095243768148475205602389754169746203111284279311896599951888128387684071372244706089593039303444193725365553972843251575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9396662254815433832385987755799302893244213178216569980274715635572189137678573097476326793338896543761042554337520055987807503983034041463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397709964216749429219839799106896766725810551269900091253616231980695565647584800665527039317724616533297405305696778713663394107751466103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10868880834008796734366629486867822286070478032567352086120302573903427907278654052001930254553323745341163390257029236293941372567454549111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon true 3))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))

private theorem sub_14NNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314816 3 767 sub_14NNYNN = true := by decide +kernel

private noncomputable def sub_14NNYN : AttachEnum :=
  (.split 10 sub_14NNYNY sub_14NNYNN)

private theorem sub_14NNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314816 3 1791 sub_14NNYN = true := by
  unfold sub_14NNYN
  exact joinPieces sub_14NNYNN_ok_lit sub_14NNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNY : AttachEnum :=
  (.split 11 sub_14NNYY sub_14NNYN)

private theorem sub_14NNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314816 3 3839 sub_14NNY = true := by
  unfold sub_14NNY
  exact joinPieces sub_14NNYN_ok_lit sub_14NNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYY : AttachEnum :=
  (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1496943052057955418067179518258590577652732369305703)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.skipNonCanon true 12)) (.skipNonCanon true 12))

private theorem sub_14NNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314560 6 15 sub_14NNNYYYY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314320 6 14 sub_14NNNYYYNY = true := by decide +kernel

private def sub_14NNNYYYNNYYYYTrie : Trie := ⟨12464523420731887174907713509726164249032818375051573892068684095982084850660902942002740670279989954676157631467707220330050970565738191188574308697579629940953699118972234960185909041179985809982344985214792605199997061535162699449895310920393691871948359579937185260350362568348273948647582620184266050706054889708704862675338708066855202348743995699053609694470793540069545569885765362570527327265992827656857766141861970080976625122342356539322917924742245895050595630966761819092180951213931188497670640⟩

private theorem sub_14NNNYYYNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314319 9 0 (.pin (.branch (some sub_14NNNYYYNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYYYNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYYYNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYYYNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 16 1 262248 sub_14NNNYYYNNYYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 32 1 200 sub_14NNNYYYNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 64 1 384 sub_14NNNYYYNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 128 1 768 sub_14NNNYYYNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 256 1 1311232 sub_14NNNYYYNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 8192 1 33609728 sub_14NNNYYYNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 16384 1 16879616 sub_14NNNYYYNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 32768 1 8585216 sub_14NNNYYYNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 65536 1 4587520 sub_14NNNYYYNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 4194304 1 28311552 sub_14NNNYYYNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 8388608 1 52428800 sub_14NNNYYYNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 16777216 1 100663296 sub_14NNNYYYNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 33554432 1 67108865 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49966796931276272870635113592219358609510402561803074579540075449159770519993866347874796959706540160947935515643555961836431855130595063235153887907611185305554106009457329783)) (pinCover (nat_lit 9397049092145818179595747381680342167490226508724447690690890840210092359227158977196902639065231810518129288906950306963407122611855950967))) (.split 19 (pinCover (nat_lit 49966796931276272870635113592219358609510402561803074579540075449159770519993866347874796959706540160947935515643555961836431855130595063235153887907611185305554106009457329783)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549574190806082975662603720965527764319385491885761497299595797151384881437493605806374856767018960420077907970206295605547164268783557615773265737443310634615)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49966796931276272870635113592219358609510402561803074579540075449159770519993862010194092665241190291060401793401515548896040404748299993047176970034229230951656324376171710071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549574137626272279412392637430934213124778891325481882335526286577402565043739408526472114659886451832339556409302303467905422383240897704456659266482089297527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297202048718664559400356779034482576930228559835683086225337165550900775852678317356843064046530476005806336087870851770105925906139872165096548007805119501698679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49966796931276272870635113592219358609510402561803074579540075449159770519993866347874796959706540160947935515643555961836431855130595063235153887907611185305554106009457329783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49966796931276272870635113592219358609510402561803074579540075449159770519993866347874796959706540160947935515643555961836431855130595063235153887907611185305554106009457329783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 131072 1 790030 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544392629579104794078742316074480512443756842556389286212348869150089388511994431911259768156146469539335033068630247031)) (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544392629579104794078742316074480512443756842556389286212348869150089388511994431911259768156146469539335033068630247031))) (.split 20 (pinCover (nat_lit 25170907297343807603256830847362479532962598960375017233133780424931426002617738419642169938749239996536090932039037266894511685315746799581378375664527279479)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 308594629335214618392850365612141095960003667107655479070850428765917126167490535265805278475793251860007565888414029368256289561946277509797447344833238841835664966473925526878822749124336960815684440829280258167)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540159553622488479602339894408236273651577434871244060225488331183393316811747490376700414673907935583967591614420462352774105604890494583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21684877235558536463655579499328913891345798833781613867682002103727515957857078034931243660863932063111510725864797387398098123091020901389888515502942258551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544392629579104794078742316074480512322397675075557002754855807300413836793059932051819991943848265017302379180733957751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 133537248188253461473576175477856499391370222951611045333279793471462893982359283565101641857370470859921316432870489538272563359779730912841986328006470152323088335159682059147666934823869679479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544392629579104794078742316074480512443756842556389286212348869150089388511994431911259768156146469539335033068630247031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 2097152 1 1576455 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25443270018594769014371399426214771724060381740672316519332814329123816683441342466864621294250639908323446966738996742348905415334354760323680433045999256951)) (pinCover (nat_lit 25116333663180836102968396861908694979175717981503355974270529291345391466783050175166646974523286975002536982069212640578001770849517317864642440403194348919))) (.split 20 (pinCover (nat_lit 25443270018594769014371399426214771723416109838017464631350812387792762030556710147154230419905358853872057491293436878840790357775153814487578627769989662071)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25116406980417444893781014106301583000774174428508646418951542179244484506404966851055686977405976917510439920926216643266879583883549541519310645176718984567)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25443270018594769014371399426214771724060381740672316519332814329123816683441342466864621294250639908323446966738996742348905415334354760323680433045999256951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25116406980417444895432391693447051311048713548086412154071538412673320684839856860374009937739937474701958554651756798549696711835867726593867420577705559415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58668186303913121057834741573692111851613875301092828466751863546288918953159547552277624950532766914003036881022614277846164463117350743864721314061909093119486748949064386167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25443270018594769014371399426214771724060381740672316519332814329123816683441342466864621294250639908323446966738996742348905415334354760323680433045999256951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200777912996386419988691474148220579090539778400475573679403122296832236741142952649014028453350335264168098440511833727311728585323622740486437822238126713967072174734706332600183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 67108864 1 1580039 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688791860309848742671474413979686719288354356469614017493312155602578485222812961228457913235222935027110595741935800048896778733486374317113681300345426032686587392816410897134344203106650209585271)) (pinCover (nat_lit 266296958965847688810198259523809280473705274778784257881653221799026070877596901978127374012770399942793037227109450456949134236685635436544386242119038425892149744370727087259673374534003607969953650459636074615))) (.split 20 (pinCover (nat_lit 49961226144144350256466460644819745373638935107046991444032378758334073017256259937550483517083506072668300557663442514739194118257866993567411201858343580999732791192463607415)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947308761706638302976841082415004527415363985555939723451620899600989562735080131682515579971220303733975835684176335345393085884498428144076919896149158467297605336382381950839)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688791860309848742671474413979686719288354356469614017493312155602578485222812961228457913235222935027110595741935800048896778733486374317113681300345426032686587392816410897134344203106650209585271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947308761706638302976841082415004527415363985555939723451620712136337477507327379089840563136912715833742557857082184744032936290510940160531805869170484996831908300757638776695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654262638531384928981169202863486698803880092893170680212890453381520629463502140958191321797731949917873213445948225448609046865149138647390450068109066962551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25061932889075887493677718422118924597358536900638306329255904401505318476757334969705039203896828490933807598912222647483370607538908243380804838496175064439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266307242701693420685103393846251545846962790801067505518878418081781823235275184271615265171073552368220156780138002861911222205053921022022597756245804136756990647519742744807390838720977683437465481550932150391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 4096 1 1838087 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713617348947020598768278252476976702731450881124839093648565997883971372865084260503040227937815942059079465021143256773716509056857728881687044507037885073015))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680895052743408025331450258145660988920086187591263184982343986298358259154506480451101876509512242891519761032292306744221301353828321399)) (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680895052743408025331450258145660988920086187591263184982343986298358259154506480451101876509512242891519761032292306744221301353828321399)))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (pinCover (nat_lit 58037986828474536713617348947020598768275342282865753524174267621311417067910870999617058408006961567672414831291269274425522264006609868815338035042703792498052815761833002615))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680895052743408025331450258145660988920086187591263184982343986298358259154506480451101876509512242891519761032292306744221301353828321399)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (pinCover (nat_lit 58037986828474536713617348947020598768278252476976702731450881124839093648565997883971372865084260503040227937815942059079465021143256773716509056857728881687044507037885073015))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680895052743408025331450258145660988920086187591263184982343986298358259154506480451101876509512242891519761032292306744221301353828321399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963974228896882582125403671401118902829506264877808049152156145985441578721120159351)) (pinCover (nat_lit 58037986828474536713617348947020598768278252476976702731450881124839093648565997883971372865084258621871090680011032814424282790154941298131094117798721693780435565980439086711))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124868513960652146902819590073971626874678500894286157721042767223779495986777098939170439593110449092648490862341575470397042902459425004528723510721251447)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963974228896882582125403671401118902829506264877808049152156145985441578721120159351)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963974228896882582125403671401118902829506264877808049152156145985441578721120159351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621780195060819070959981529452060139768563557226390488165415307176310262966804086418261810545779855777485350615810499371636778219804557379191)) (pinCover (nat_lit 21828175650739919592189901202890192405966194163973660254611564659240400353719143948856006080733502146533487340183124171886346587182608957115050599991702783351))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685123979673205599843523756765231334462355824607779218564248283856426635997115816977510848718649978626645842440031234989523384516693791209564853785300675070071)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621780195060819070959981529452060139768563557226390488165415307176310262966804086418261810545779855777485350615810499371636778219804557379191)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21828175650739919592190925500257840518431105296009675733340949783911880274311950519817829350602581089578882682998046085493833799023715298651433101689136153975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1419376971194782262218938232431051282005454360441075732471028331359345136038245088629652640521406258169073456730786458531889524216053485579621480531032527490861653547109487651388895947228298279436493988602393704238662949008796909393461165662140369527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155883493576987523194066670067367114580678553824164897265233381727066725438136648424745809213642279361254252990966561572471)) (pinCover (nat_lit 58037986828474536713617348947020598768278252476976702731450870971319186350135136418999003309033388612985345131107212073868603648741076643026616393830865592861737165388509152887))) (.split 20 (pinCover (nat_lit 266954475953543637147295272380990014502772373619620401858632399489566027241718617632912255153020963681389416635446929991350901692103824810728776339453674448356583489118347022972174495900509515022121975887500937335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939021178050036129936063464152826023169959894506665928496134982466140887753209489783378249875624749764395397416664274708810171469065323146652393886951063111653128605902401832823)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155883493576987523194066670067367114580678553824164897265233381727066725438136648424745809213642279361254252990966561572471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155883493576987523194066670067367114580678551942995760007428472482411543207148332949160394274583272173347644049909115586167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891344881354224225376879774113517182115997353753473842001959024827814284921302833271110812745764305044786431880522887462762476918834085577372243066509330903617885872129655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (pinCover (nat_lit 58037986828474536713617348947020598768278252476976702731450881124839093648565997883971372865084260503040227937815942059079465021143256773716509056857728881687044507037885073015))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680895052743408025331450258145660988920086187591263184982310844035984835315534096498973605326158346856696720296183896364139148928530516087)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963976110066019839930312916056301133817821740463222988211163333892050519778566145655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010664495956112820963974228896882582125403671401118902829506264877808049152156145985441578721120159351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621780195060819070959981529452060139768563557226390488165415307176310262966804086418261810545779855777485350615810499371636778219804557379191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155883493576987523194066670067367114580678553824164897265233381727066725438136648424745809213642279361254252990966561572471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010651023097943071537053157416805605301460617649961152222147060927795884104227545588919129906339710583)) (pinCover (nat_lit 58037988715484542172673101524647876708861888219334079001228227579394088607042781367703926681090741999611462375407036769883102023161662942046233432549519873597418676039029163639))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680849626016306973430994640302271534672460010865329496447530536953529364352654720032300395328836234194707107899039717848451348398470072439)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010651023097943071537053157416805605301460617649961152222147060927795884104227545588919129906339710583)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010651023097943071537053157416805605301460617649961152222147060927795884104227545588919129906339710583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010651023097943071537053157416805605301460617649961152222147060927795884104227545588919129906339710583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116058488687496500523267468133767738163253417057702589270895631713456106141845961815329686866417257861808970017592609131342308021875974082101714722220040771185791759830833996130861815657125709687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 618609628956630543657328837046188292032059438493413469513257089058851290336670106360105221073695208720392262357267165915661037439125543869257603883521092901314367178476151817773709084478732156792926065270822303398609056987798899063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774105929715388871991278595412622155234943784147129976010651023097943071537053157416805605301460617649961152222147060927795884104227545588919129906339710583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 1 1 1838606 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829858507342666812574914337769998425012447849131818117164715794066065091964881994276249304019051266044161055167970618888179171181737428114122457068599314039)) (pinCover (nat_lit 58037866091189816916497445488511139754093784129682862501417903809808135527603710205932295243889463153790971425600213589170208238228862872006992124023576009435812963563581015671))) (.split 20 (pinCover (nat_lit 266965411671971417804933904435937694387616728457313127943022606432204513451402300847029117592506197655487878631243902241234575302408681149926926645017401548448403739329517764322055375369160082967944045402689374327)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829858507342666812574914337769998425012447849131818117164715794066065091964881994276249304019051266044161055167970618888179171181737428114122457068599314039)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829858507342666812574914337769998425012447849131818117164715794066065091964881994276249304019051266044161055167970618888179171181737428114122457068599314039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829858507342666812574914337769998425012447849131818117164715794066065091964880113107112046214142021388978824179655143302764232122730240207513516011153327735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829805327531970562363830803176447229759033517044827909717608524500440436416213060520492430892824768249670467130004655910306798781073465858850157094590547575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614062693886674293687189675301151039605420224584093732017271837788837675415464728686807168168336704342488226294416162591979874450614731460742758097808656546538110405163503843526395919124137510922775977876061545291898660114168547703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829858507342666812574914337769998425012447849131818117164715794066065091964881994276249304019051266044161055167970618888179171181737428114122457068599314039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038232132404226029885611084969944753158550080127374695438186486097513111020250507690391962118439769956580375044423447080339423769135440940685069132797133378132718841076188791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 1838606 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 1838607 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 12 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 1842703 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 68951567 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 71048719 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 71179791 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYYYNNYYYYPNNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 104734223 sub_14NNNYYYNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYYYNNYYYYPNNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 121511439 sub_14NNNYYYNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYYYNNYYYYPNNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 129900047 sub_14NNNYYYNNYYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNNYYYNNYYYYPNNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134094351 sub_14NNNYYYNNYYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 16 sub_14NNNYYYNNYYYYPNNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134159887 sub_14NNNYYYNNYYYYPNNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNNN : AttachEnum :=
  (.split 15 sub_14NNNYYYNNYYYYPNNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134192655 sub_14NNNYYYNNYYYYPNNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_14NNNYYYNNYYYYPNNNNNNY sub_14NNNYYYNNYYYYPNNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134209039 sub_14NNNYYYNNYYYYPNNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNNN : AttachEnum :=
  (.split 13 sub_14NNNYYYNNYYYYPNNNNNY sub_14NNNYYYNNYYYYPNNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217231 sub_14NNNYYYNNYYYYPNNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNNN : AttachEnum :=
  (.split 8 sub_14NNNYYYNNYYYYPNNNNY sub_14NNNYYYNNYYYYPNNNNN)

private theorem sub_14NNNYYYNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217487 sub_14NNNYYYNNYYYYPNNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNNN : AttachEnum :=
  (.split 7 sub_14NNNYYYNNYYYYPNNNY sub_14NNNYYYNNYYYYPNNNN)

private theorem sub_14NNNYYYNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217615 sub_14NNNYYYNNYYYYPNNN = true := by
  unfold sub_14NNNYYYNNYYYYPNNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNNN_ok_lit sub_14NNNYYYNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPNN : AttachEnum :=
  (.split 6 sub_14NNNYYYNNYYYYPNNY sub_14NNNYYYNNYYYYPNNN)

private theorem sub_14NNNYYYNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217679 sub_14NNNYYYNNYYYYPNN = true := by
  unfold sub_14NNNYYYNNYYYYPNN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNNN_ok_lit sub_14NNNYYYNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYPN : AttachEnum :=
  (.split 5 sub_14NNNYYYNNYYYYPNY sub_14NNNYYYNNYYYYPNN)

private theorem sub_14NNNYYYNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217711 sub_14NNNYYYNNYYYYPN = true := by
  unfold sub_14NNNYYYNNYYYYPN
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPNN_ok_lit sub_14NNNYYYNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYYP : AttachEnum :=
  (.split 4 sub_14NNNYYYNNYYYYPY sub_14NNNYYYNNYYYYPN)

private theorem sub_14NNNYYYNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNYYYYTrie [1314319] 9 9 0 0 134217727 sub_14NNNYYYNNYYYYP = true := by
  unfold sub_14NNNYYYNNYYYYP
  exact sub_14NNNYYYNNYYYYJoin sub_14NNNYYYNNYYYYPN_ok_lit sub_14NNNYYYNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYYYNNYYYYTrie) [] sub_14NNNYYYNNYYYYP))

private theorem sub_14NNNYYYNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314319 9 0 sub_14NNNYYYNNYYYY = true := by
  exact sub_14NNNYYYNNYYYYPin sub_14NNNYYYNNYYYYP sub_14NNNYYYNNYYYYP_ok_lit

private noncomputable def sub_14NNNYYYNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYYNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314318 8 0 sub_14NNNYYYNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYYY : AttachEnum :=
  (.split 0 sub_14NNNYYYNNYYYY sub_14NNNYYYNNYYYN)

private theorem sub_14NNNYYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314318 8 1 sub_14NNNYYYNNYYY = true := by
  unfold sub_14NNNYYYNNYYY
  exact joinPieces sub_14NNNYYYNNYYYN_ok_lit sub_14NNNYYYNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314316 7 1 sub_14NNNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNYY : AttachEnum :=
  (.split 1 sub_14NNNYYYNNYYY sub_14NNNYYYNNYYN)

private theorem sub_14NNNYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314316 7 3 sub_14NNNYYYNNYY = true := by
  unfold sub_14NNNYYYNNYY
  exact joinPieces sub_14NNNYYYNNYYN_ok_lit sub_14NNNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314312 6 3 sub_14NNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNY : AttachEnum :=
  (.split 2 sub_14NNNYYYNNYY sub_14NNNYYYNNYN)

private theorem sub_14NNNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314312 6 7 sub_14NNNYYYNNY = true := by
  unfold sub_14NNNYYYNNY
  exact joinPieces sub_14NNNYYYNNYN_ok_lit sub_14NNNYYYNNYY_ok_lit (by rfl)

private def sub_14NNNYYYNNNYYYTrie : Trie := ⟨5368870731907685285823100478191009078610749741187701168015979851114628885344346177622570155306487420946460115142887723384165833995790769278354080701867331865046202828870161546750473654863653504073235679181874008116237260095190046477027650760000467902886982453660284928379355836038504760255982716093822456896796566875217770402749176537077473970025069640243175905537695516058411388891010104778858325712823318659592669120386848611740762764997954702146530187190545597560876812576264704067922927826606587994300656⟩

private theorem sub_14NNNYYYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314311 8 0 (.pin (.branch (some sub_14NNNYYYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYYYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYYYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYYYNNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33570944),(1,69632),(1,34816)]))

private theorem sub_14NNNYYYNNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 8192 1 33675392 sub_14NNNYYYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 65536 1 4636688 sub_14NNNYYYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 16384 1 16947264 sub_14NNNYYYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 32768 1 8785952 sub_14NNNYYYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 4194304 1 61866112 sub_14NNNYYYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 33554432 1 92274705 sub_14NNNYYYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 8388608 1 87031872 sub_14NNNYYYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 16777216 1 69206049 sub_14NNNYYYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 16 1 262380 sub_14NNNYYYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 32 1 460 sub_14NNNYYYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 64 1 904 sub_14NNNYYYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 128 1 1049344 sub_14NNNYYYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 114917878533086785495162134205400866689766601186347841122870344344604765055358656430425786502482676819788845788731655166809405176181289103242808193008325252714296241026358572256191141329534191479))))) (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 614040507348593321828863840116208606848779368198858240676280722374245635786241831153725471067829666193574029296051651190824407430619606259491215251603955204139987849247196765824824100407376517818096162778258480495745560616496007543)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913937600668979218497997667154724097968857211497390726240164808771298590403325067492223762956124092185162290734020099717980843588193736142557967922487919915740311753562086698018064646777407351))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680849626016306973430966161820896339766940458782154775220581827797300603440959744378295615728139544088130917941317554824840766576511682679)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 50456011428884222359239025222091465913272273514994445835532625219932896490902718765868018137151065569129716422911194506793798978012253451653333820383253620102759038671712159351)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 711543648123763349391990559286197346185544879180000395270834412103914026086324646714909034405424097532934697601756477764192348942137229337316394189044442374273797017655693691487212868842588998239973986141110453372603325097294825847))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290189333130898971267521318772198460821040824370458557883782565584390828331251184413958252603678732598205977113007035442071434969562168166007)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50208681027410214418235460328751459915025273201019635270542110234126290388217144013957883035806028674349700686343812898616871603556978395601010516329384089716149426280331544183))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680849626016306973430966161820896339766940458782154775220581827797300603441011166395711903416956886875085672885320227180308702985216591991)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49843495678323609720751218131441976632685431965199958435419676286883624271557857508698531565441523890973069827304340234109445827952591141453112189060383748539542118523821164151)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 21881806882459885875788767858751125841423303788107707528736998811505002811483899819017297078369778174059264008770419356533657107520721868689814472892369864055)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459387845401518347752173545064328814457851926104008430506268653791857023587409485190743380536101821206150032600816996010628843066973480485285138238272025810681305311267852344756087))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913937600668979218497997667154724097968804031686694476029081274177747395149910735405233555509016822619537635185351165962223970461967238348067379884521956937867939352898124442745764672768640887))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124868513960652146902797226413386271912196377818705210738142222698264062267287208487264336299653462231190964276896193686973568855580122395526598549154302071)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961350625936206476537234114573043816801793699154712709791052484661180523663118322521635665289710892281770833297778811697322516729290195920641416426199812593610777030021940855)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 311869810949170222100529911019817362289595085225020540853174788144901609532202608437500442719901449817156422048068148678858599559526141369750383688000911442589505618395411312986884205126381185130558388522887546999))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290189333130898971267521318772198460821040824370458557883782565584390828331251184413958252603678732598205977113007035442071434969562168166007)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226641924702542091031594489757441130632292422721554541552796920713532560763411693515683695154040485740040631536918352122053169584005114627959)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49843373054028884464575562095305239677917327875548741935609194906867978009442133706202508674298862309289958414199293559239934197698427352233027063161670635854100792933616780919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 9350167988883242234871225329820537066880215490080261282117042648612797274766977532855116364910635321469681589261338959011821135508554646647)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 308582867645618217751486769519132334187148623471860958037538785550520648675853460183388958165801175061618013833193998423295870998134762682807883765231566183092972680898055594097755432155257599649039347432397604983))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143219814468063386285482875711675992504157024359281642169994022231014187705359664759)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269585205763058233625473121054532606720471821743628461400359243784134608445636860806273832088726514542941016086345908599758382376116186155128443610259470430823541582830755282842887604236077459128778793783867279479))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685123979673205599843523688275437717713517358238907754959569444092003426872264301962607790912542382847807479679542353058062013662002125557263311882275086403703)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938790282682845173176608019774186815283153301938898457872866003225233843580999976790969687528168300177896349226907761366935298003851399518130428209073841188069365601000227932023)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 614040507348593321781976616016224979889743252625918359906124281075887629722532957566184863098281934015561547720970099712449914488174665676897779344038596643573952126834777735985497899318659152263664914454134473651460424270906526071))) (.split 20 (pinCover (nat_lit 21989069345899818444597522516904495604508694913178739895693421001974232768516258992384090940615380605188521799162501446480734379593180369100573785132043339127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215112093492310974024162450461282297705329947014052635321021179129113744560351175178083033294894461812332200849825726328732296473944446673401788697706621013722743)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344657763064016228351907244252124584887460776362003611370611486382164497502137829929290034507171354062992243729752234811879597464023757164004574250448985647023735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135252296753250500352085686855911949806274547023461394736823839454971154501450703322201833415603089270047262825331050653407845789767539173792650583585184525754118726612605786888589385031955646327))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143219814468063386285482875711675992504157024359281642169994022231014187705359664759)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226644170919251620650031487720478268760692692273004382586332427218508504131149469377927540180069945325587213427753715604471323005232016131959)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1433360810998776192213253904148114401722552416826154564890878698409014005085214891545444092648777599371300008304920915690902117166571279835213754739729723836541190736207813341800444990955992908693157657646777420334313433542816072140049736019812026999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215112093492310974024162450461282297705329947330362922549428162889728508177138591975098388536353737557849457696299171276183510652925129067578815081615834254542455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 15 4 1969664 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 21881806882459885875788767858751125841423303788107707528736998811505002811483899819017297078369778174059264008770419356533657107520721868689814472892369864055)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459387845401518347752173545064328814457851926104008430506268653801859034315608010527348427437692263715718745847492968340283270382409790776382237073009136898952779708880081371137911))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913937600668979218497997667154724097968857211497390726240164808771298590403325067492223762956124092185162290734020099717980843588193736142557967922487919915740311753562086698018064646777407351))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535898032905515249685124973260861769565680849626016306973430966161820896339766940458782154775220548685534927179602038782443583632233602990840262632149211816800226550559918786679)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938790282682845173176608019774186815283153301938898457872866003225233843580999976790969687528168300177896349226907761366981268391950732881433657616978142276958163208207858730871)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 311869810949170222100529911019817362289595085225020540853174788144901609532201879075635894722076402533659169885937192552580245300955160702901959469705168446378406500885607241911561630069219016997617458725742053495))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290189333130898971267521318772198460821040824370458557883782565584390828331251184413958252603678732598205977113007035442071434969562168166007)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226641924702542091031594173447153902225308662106790924765501507182113061618503658779853477867448968867798329183186276382137955598171984234359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49843495678323609720751218131441976632685431965199958435419676286883624271557857508698531565441523890973069827304340234109445827952591141453112189060383748539542118523821164151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459387845401518347752170100251355070602550045903260582547007072329268642904017865205910820975158754162698532605897530147607290862898861126343915437541354356351233546152407552362359))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115541758173157936168674775985555694849786474914000140585747766991788856929075776129104562123378003582957071037106417560506936455555420780704010142593755514487)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961350625936206476537234114573043816801793699154712709791063395726983321621625775524866521709134332636816615874166292299462538506145147485657575583729846469139043103097816695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226641924702542091031594489757441130632292422721554541552796920713532560763411693515683695154040485740040631536918352122053169584005114627959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135252296753250500352085686855911949806274547023461394736823839454971154501450713324212561614128425875094164415652176738185350151372158046793336833042045043881076836773375621251817073880871602039))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143219814468063386285482875711675992504112422868926119298579229415641250141057320567)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226644170919251620650031497722488996959218028878051284176653553303286008492754088250928226429526805843714171537914485438834550694080932087671)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938790282682845173176608019774186815283153301938898457872866003225233843580999976790969687528168300177896349226907761366935298003851399518130428209073841188069365601000227932023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215112093492310974024162450461282297705329947014052635321021179129113744560351175178083033294894461812332200849825726328732296473944446596030536242370354100962935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664778161797899530773226644170919251620650031487720478268760692692273004382586332427218508504131149469377927540180069945325587213427753715604471323005232016131959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 11 3 1969664 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 11 3 1969668 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 21881806882459885875788767858751125841423303788107707528736998811505002811483899819017297078369778174059264008770419356533657107520721868689814472892369864055)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826490548423288791903569870790538777187117991257477409905167422744688507870625040601146655736019608634707070357987631713794841771470832660544827544173732866576444702503756695338242885412063095))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269585205763058233644096580531266681265468622982347699805726575569679176671203111915444482412670400894196732092741985294336784807049149317373621233548390315207580860968844637187469423990704560443730209521028630647))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535774367704749902612421444550065871490292489918601201525511438709564653549594362084532650657970419415666062586149902754416719737975028021221994094324354391379921226901940602999)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938790282682845173176608019774186815283153301938898457872866003225233843580999976790969687528046648028329369103474227696718391195535034439860523595350460341154237499986194532215)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135251970625493564972243951550522345987522116880685384891351992807862616207172985103837297610086482438891038605083216878778815186732477193408705293888562186001714226825063022683875698531027519351))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290189333130898971267521318772198460821040824370458557883782565584390828331251184413958252603678732598205977113007035442071434969562168166007)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713592684498077989712015666847138372177393301904834867720609413465713383313176642870948178947960852040517982559939936677602344516084161795422991122014002350199)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49843495678323609720751218131441976632685431965199958436066667035839248590116558050234656343189864084517264510361359901967369339186080546995688683189143915928289305740553815671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826490548423288791903569870790538773742305017513622108024943611830213549351150476960551363420457324425355855271510332169798158350370997772302089501393314914492341634243144641553882380388140919))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207345105685593603093492457396700982535432632057350113107328242512395163990668309101334297607366607928303345554754672696709725095106733462117605547096221774424514439217521608755063)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116058488687496500523267468133767738163519067575409743756133549909287381391567894483158899276454180360090583978862934926154458698239935395866132574198230922274091032814343062126567083736694851447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713592684498077989712016396209002920175218349188332119882740369591991737571747621656627465908451685792073899446461425273092252152082316775649323110753701857399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135252296753250500352460666199756663904729286015805684978152077732133126949790168498701295650192312581524304233457358757259608885363651757801868967863698722248001731387147688091244275648216565623))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143219814468063386285482875711675992504112422868926119298579229415641250141057320567)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713597863921174837569340034030665804143690131701408609893457827873721139310615274028712670802644221947941639794535882519091397715817280578995149966516790102135)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488183610291643005982313249757664777732748045771042955846796479580784525634864436757196226344847421723223073217921883112359693628623859974757791678158070253577652082610648545214863256478353271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207344489416193052831053285781043477490355826998918577393923657560759617597599628106099019110626547700904284400742940540850866461519434242995730323074985077405502570428449700382583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713597863921174837569340010967599288446752119726148697992762246084390644744251875675886014888619564747747021098571912026731428991556417967677011804260829366391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826494899572118195961738223233325377384358679956641667586360515143039901270175277304642313677648645616607987540942497730917052651704067576525046572528647697005124573908176215968801900915459959))) (.split 20 (pinCover (nat_lit 50703341830358230300778863394789537290191579347608500885958643047533555554950738488396872028143225400927517132135737376091712981481707204383919820835269545149296434018386970231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207345105685593603093492457396700982535432632080413179623025180524370423902569004683123628101933092710140107952983065064691346342989550863188937392447432955472943747303157679916919)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938790282682845173176608019774186815283153301938898457872866003225233843580999976790969687528046648028329369103474227696718391195535034439860523595350460341154237499986194532215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713592684498077989712015666847138372177393301904834867720609413465713383313176640760908740307023150278960775272716928335787975511344977248276001290315761059959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207345105685593603093492457396700982535432632057350113107328242512395163990668309101334297607366607928303345554754672696709725095106733462117605547096221774424514439217521608755063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297620824578491841452911251123302433332595986240515713597863921174837569340034030665804143690131701408609893457827873721139310615274028712670802644221947941639794535882519091397715817280578995149966516790102135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 9 2 1969668 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 9 2 1969670 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 58656329903727943400844660203331044816448284639582976365618211614379521671670740100205484522629815235800385207168672942513778992943174523087888639823828422435967042425285248631)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913415615846697428674235791084980311578105045789829979026317170877691640196128755893534963098860091869112155005055268221953110356422510557699072695154842801963319026111180875278925240493016951))) (.split 20 (pinCover (nat_lit 9536602127211084439354919796211779253763905438762456452714828635830980035404952518599601456351409962084264202089068748260870971341842416759)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3248803019181277433802011299006451615418616707094150005429509271315099634310555458420025448847441122036314471235324881803612159719865967141236458338915697181799880354033032958788551702841538009384221843386263283153829559783696790424145572684523828707865901244053916535))) (.split 20 (pinCover (nat_lit 265650377696579521088075051474984076660107003523479010898381022974315276168040871285535968064771813571588061590290472866080583219154242894132410856737934491870456339513379051473272094116610922072085276408120608887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913415615846697428797900991821984281972551499154071394927289379601854404378630082456054329406169465027221167555749174628505943811092130945689519596498538212846468141642747714295473744481683319)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115492639186692952760682949405612594831952641323623555299382175206430131378088306485771944607052170172253966195193707548512286041808120158387401013814698932366147580909598446827643196953122441079))) (.split 20 (pinCover (nat_lit 50705274128603820373870340885904451922245360861153681638160008256951521631008939691826232459234067824981129374934980320580832949074435724284124231787020658458552486293393114743)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397577129608501215963302573292677738883540539363970158023491456839978106278405690510597110573935723269687237718232753374583)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584072378690219673958885258745132261511789156742273477767682590929270187681244495312269638360031157641428177789556490396251698183379000997401965897478381570133256577441543000241563882266968173129733374028744823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50086948124918800520235270381039138616587336768671225072170518843885667147956611055784950293579886381156377159256467503770395402352600727078521744741094811472213956009990162039))) (.split 20 (pinCover (nat_lit 50705274128603820373870340885904451922247607077863211256597332532286616364918310800767296164851461905924008692527297507965648653999089601856075527945244566998510019249575036535)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397577119606490487764777236687630837293098029795256911347519127185550790842095399413498275836824634998212840106003726992759)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913415615846697428797900991821984281972551499154071394927266316535338706795204780743833893844309392455026347342930597957139101025586207048136437267546333980341866767118913385097501266385373047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397577445918788444370286333907441355670835952895389657168399491575808323564997207382839412927667799009602451704065883768183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 114922334109488095242161109875587367386647362189771941692097595875203223821956768636858496917494307494356775040188901785543732140017829157588517853248563879276321482306802564898830940842616031095))) (.split 20 (pinCover (nat_lit 21721751188082290499289264676489500963378453196125321787677136607544774329358981372332457807735390674550580934001952442176528083333973317991999767838989485431)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546464621261468509468829259270315588070052083227841949800663368626658070320581933847176477684720155116072431705736528790605728941776548129788734342060552757278346382420608887)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913415615846697428797900991821984282294392913205776578335471487251468458224093585597839705006331393109013811634566085899511273842843317715818348468137422758384866460160787566895688563001722743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546326871628913006477008352596857357670734701926848557299570715329770566964964721641061703378849193671805757356616700148471678248168858746627588595006384095507590908834350967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546464621261468509468829259270315588070052083227841949800653366615929871795245328800274887363594070338568070101117655789919479484916030002830624181290718394050657533504653175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115492639186692952760682949405612594831952641323623555299382175206430131378108480312944572268010874690543767065314836214426020479854568009972133100663257120778601255971381563246395212963697264503))) (.split 20 (pinCover (nat_lit 50705274128603820373870340885904451922247607077863211256597332532286616364918310800767296164851461905924008692527297507965648653999089601856075527945244566998510019249575036535)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397556955781328588302685631496648141364576019904937049314402361453292661966337655511076458464781711010982777760027326416247)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913415615846697428797900991821984281972551499154071394927289379601854404378630082456054329406169465027221167555749174628505943811092130945689519596498538212846468141642747714295473744481683319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397556955781328588302685631496648141364576019904937049314402361453292661966337655511076458464781711010982777760027326416247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668119956362324215620621503095934397556945779317860104160299229281944068598858324942199102867162967150555749421344008580185706484997505955668988374139667831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266307894684275469449493642361765767580177896682015049185201759772678698996615579034794458809945607616572711416166413551233324207520277830530535110076811165729233269908149919952218331743355129654956752847906408567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50084649814971675829407316409631622467231236624208368184475176110598889187097941739521143464692927010636364179729893102184239254523762314255548446817736662554232080002426734199))) (.split 20 (pinCover (nat_lit 50702975818656695679593907337295081320616918907858196589137882744561537593727759497828531481176789274096146936365320978058204155866201704942161357385126480921114224305203316343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667123223307237160283836337374419878886468836981638761434558789573069456690302782290264403890257487968431382036935931993887301021541581176372835166139581815)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703111681360675459057069745593654242359548281411533826608636765260827410593519200697068638519307222981349594125319507980675051751434530679750156003705759191990243223451797111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667123223307237160283836337374419878886468836981638761434558789573069456690302782290264403890257487968431382036935931993887301021541581176372835166139581815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667123223307237160283836337374419878886458834970910562909222184526167866247793213577017727917927833541115945726644834895052563910453309701975222937113199991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115501581137133732258304824884633700239278641155476330970502215845568531820440203213577041225675133014871722330722778840854539582060631390347607573667251831881536182991834584638344238310613190519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49960984614234671855204998493217281921815735960077083284516746334303900358825219990238157563987303759349730880399251560387747402301620878716864192577368729051810004378950436471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 8 1 1969670 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 8 1 1969671 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 618586124126473437376877668887043570925016446323926508111433212474183949875954778868842122457132617369912708003423568104429920879694121342358151439646413095214257352883549193683457546213041571961136802047369216852175642253916113271)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 308582867645618217769821177811308546636593320020611023731977114415400604642345087389848271524961398138123292679043135406081532999307168936954247961433892788675242847527915428936197991700924017861199358462437886071))) (.split 20 (pinCover (nat_lit 266296416895836318763269312304437018179161039510909678998320447145202484754107646601964310143482912565772072711249594296261193604771398929420400675318526175548918519714368634874922007972442183104190043980846073975)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269584727160512848562662501902174143153646229801569349518885345650690942804783609333897757633822165772449880058680793751561257097079064409283005049425777979045636534232740918949154779586159884637680887543682828407))) (.split 20 (pinCover (nat_lit 621618386025509335257994819705703742838211654695205301752230873606543732646641643651946979404564035690850819056311849393352362680248947904642446703101402408488318786401199260540470302048889206549421521739243314006488209793030293879)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269584001834316060548429610141392924779432186187539784156104500854286681520058252181572040107521664082199902764013810686920986496489674164915766814710438026420785638349721288923510628026054563722646085856861358199)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 711543648123763349386729678002399912872492166925033472026666467562730515024167941773174050942210067346384177977880959322996090717320450920866011303864998038037096503678735747960835448362299049872365335216159134204534535883070114167))) (.split 20 (pinCover (nat_lit 266296416895836318763269312304437018179161039510909678998320447145202484754107646601964310143482902563761344512724262028894996308794235468256413205978418444751630071809741656793234310616721490170472331270213339255)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50455784995054587636974894308834705631069344492868822729938065863750183765482919147151488257156747320671725564790792730638394731006498351175434820963435712602442632217183651447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296416895836318780182333868869771570215490743427130389911586172881313552414282695392573275963431417338064348786156170414859286814071889329338273398525295936028627012334492803364995290964844416807255966315710583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1433360704304783900995930827553979821825292138842490931884173982996142189800640950016680741533447477429361331938799611581132459245793639498865110829750401463170310216481248669355246941853476097364177450857007145310290932690409745065391034443690412663))) (.split 20 (pinCover (nat_lit 266296416895836318763269297964971627346919236727090265566364602807929637911485009682798476697182983256153983724134527138251383460084374896673377634338562573056290845856663071793244861090467195886347130336622676087)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1433354409815620085922120613587906448077548275649070497608751110623695213246536719827404757993596118182228199099532291173972472543632385543880349090540300244539733911183645167493488903747801197350711090531553703110054681670238055809345626906902399607)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584001834316060549000428636826087432307147272654735744430050254380222523251036886682339467851755718575985078824265847406056092189441745232904369331144528657221671182412943637543951008285935930449774497213974647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1433354409815620085922120613587906448077548275649070497608751110623695213246536719827404757993596118182228199099531930632652297978585584555404828210675962712628209001640887218305755480711056679763990064348075129691638029643138886446140110776393796215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 614037731277919590597488393408835211995884151704908031602226247307433701299212477802436468870307283682063456973021662335059269312104771094021571230144168518386319996527487922993503846773039899072782391267133436848162389724706113911))) (.split 20 (pinCover (nat_lit 266296416895836318763269312304437018179161039510909678998320447145202484754107257668495637040299300063300806224326178453486882337477133465567709539929195049220272210344526782799743974517715783179555306459831470199)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487661489428530296473512004070965408359301731135130097843536095133669261021085195610224880414834777694440908511152947878520839233459416291920800303702737040314731042085038600925366047659263863)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296416895836318780182333868869771570215490743427130393304711077445462091867427252539749780149650978199038299682495611476803432657912887014167835976978655632332919526325990788148942300155749701389184113126148215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487661489428530296473512004070965408359301731135130097843536095133669261021085195610224880414834777694440908511123539854927924535075740003400065825374970490537154481277786716323388290455570295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621618386025509335261283588506016024899705535639491586073400067421902351532590376351294895841679814713002117125001168273882298328909979504650908225646131736801730002687682715623480240464428612773587975413630218199811712733419669879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 308582877678684328099516530631660789032195031319783034284765536332724196540528867811701515945728846451267012261076183315918548077690739262970851289206841541115865442503177791561010130610239424682008295647058856055))) (.split 20 (pinCover (nat_lit 621642075933069253395617580444913240727376841319110605003421346501062436096208985637537944237164430724289251055262661626392370743001672497013589418893682926707965603387835218727796716178867250440319667937132178203819276039803636087)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50457717293300177710065533799167316788712705208142297546987626314529813927062486428994530097569752257056191873821893493917232497396858137852975826709277813300206476939483416183)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265649173767837348031072926342226191696720092592798555037751015739210187132065928698348889640212983511405692776661482489084180369565568689588450629146822511086520271387539802562356172499660818663826086944311871607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50457717293300177710065533799167316788712344666822122981940835328065021245723002696052419260962903322411165918016530161654825951825286565090550134859658651232134918548601964151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1433409035023356041798336573830643697371113967487729807187158668203150223887991002639241091514623252125706688690710299959094216273990674236583192036404833034382521416381685813432152322628745194742947036910671415615338834678848629943307853752216586871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115527761677040318096553048116792304573533396813044122285366415811845356633577271009794750792724722480391000624392267335656284983264242093589014725390690010865701277005197177506339410592312330103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 612521600328401641611531702366142326487783998362638951656484804419282437140965187798385412188221368130116188332042043250720920075382055637356500560856038463658585882001193695117392062851905978887080555020165313088209428509851388279))) (.split 20 (pinCover (nat_lit 266296416895836318763268755374383270229852037556299816341816574427042960897514256592818758728326184870544426135016219067441412634176072830789296023509295886426215564468099699467158845320503126781591272742854330487)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202508950826101537144878185735484221522830426037900888925193559632331554316656799925400593563357066204535046165154654740729768426713214753123743358445547269178521465817113466958525798755600247)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612521600328401641656920838522907188103735753676428709076215655875008463632082550416402635970953576433274784705914790612135395608932360151324608291630643054609228434283781480885507472522859447614299396391459734863698479658717153655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202508950826101537144878185735484221521999074355243691952867405473545894600003421715500386738200916837660230236529336754667402873641470958157151004513531573084124924102401059111002937150146423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1433354409815620085922117652439829904989009674691502915524158714928037402156407437799476132607353354643929137796373692415606848738966538663212897133576138559094121867885136651025130962043186478006460935448040485300674231153941315245751049788992785015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269595539820374461071793092656185239630256869505249943526985797408809556561844736456822809650758189354424769553496748029946490047475727935576776903454693078522257141640971155662676070147032645539613452940289771639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206964527227411292709271087148966350985780767689929879792485971854442254873789686124747344655959476661479942163431792268671242829279838173840438617434145776094917353176696080129173141645166455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 131072 1 1838599 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 615553654015359376152096551035127992158794900380310502078482785369988153444049689988948241756063162605150819330950279668789921077834000763671426917270904666748561145612104638008439615553379668743660933618077142464968812871729285495))))) (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 266296326598241325812923601555645842060491070113179123627239252015302932000875799422022133900763318103947044172710970609480059163704079362668867511791088993833221114804476466804754071455121561064454383335023577207)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1419370089907261289117495966687557659211207243708695096519479798028671919644407104973213473354919917943162630632635856188415295111200571025929615924767415045690793036644768179327473680982265139167275259334697246660202545208747993604196097115166870135))) (.split 21 (pinCover (nat_lit 25170907297343807604767516276080156027318408393602686308488842377902599658566462538984508674874090678342523737808321392966017163007535211503325718187213915511)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 115487622329089065651749210481981189512363141988204738082543767221513099078186023641761452189430988237333146382066355334964468064198246076530108503809177600780626139962549379431701001035418961783)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 135252840765628871988671536818630905787261942134465717016900541405796638074468742544259289998309789621266862319721687051179667939384800422594854844956988583060196811355729758186622964130103953271))) (.split 21 (pinCover (nat_lit 4068385196601507348708999434720432219298849112047597349626681348724035226031104304715221662967657228827467851732726907767)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1415874129956262806627638186149396761431264652102412966044613478798204669566624876040628289071241465457106622929299670435206083167516186176196049422655401674570520951744509876210135205076036204222356489020724247998992910849860821698262506208026954359))) (.split 21 (pinCover (nat_lit 267611360573633222527221094111962491790274607976274982665322459958028394788393538775796420461699326115564438117078752489796552056406804946944175684876143789629191547908478963256005879672903062005440795570017994871)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 308594425541824377456914792327221665813104770832591874083967106483008675564262185292224418886647889280347408137782959636209580845873737240471219044167477927603701987235313321183804717824490792585427997269335541879)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 614037523065841427254482033660870746485600797029677080812821210433995184057136409834483251277608946831729182885349303195048029524941409054461235333449708680787566839883917874651504063020621290337378514988018042647028841911247964535)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 615553654015359376152096551035127992158795761478220872391435848189726439322390417752947276945053835355506279717602369102411378212698616340183986215535297318446365427866854017788892034941187555151416089748765672150372403099768719735))) (.split 21 (pinCover (nat_lit 4068385196601507348709687977519401927349784303150264543600750292039130268070151239756540249012896247921596969687097869175)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1433360704304783900995930619341901658440686098500369288139202691532757373122060348171629774817037751609715723350316455303551406662938523599591766793951593586128533511196542454110213268660184815902934544067300450966173237470173938836994944674365966967))) (.split 21 (pinCover (nat_lit 133831498635744891517697853353866666842722763777141791265739889141707574320213950552096106250765163563933021430704261048278863201573961956274180296520869452133049259008270973328121696715940104055)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807604767516276080156027318397028009346210538842259496839185371061963857150136168473973666542814718584870859459477076368694934290997161124496759)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 614037523065841427215484545315114084311866887419545451966193128252090248697225047717888063213594967564473218027605255460923030178353160535681504221608447799595503387087612412013373954042350714325616524491356053663538981300241172855))) (.split 21 (pinCover (nat_lit 133831498635744891525032728557823404764109444411196803401965151521047275230633747752228251835175222955051821895674930106161111326909312673190296858795943415690688979048221858625302838041310726007)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9381057564372065589804443482121438418094621685851924814661064648063545840853161966660674801290317677609329963201250019635616335058015683703)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 267611360573633222527221094111962491790276820104223253738145846863107376601435083674717703244989109133950632665468356556194752279389659873543765122035370711980118728046505203154821315687853073218358851657098397815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 266296326598241325814349372951282418381002410656776452797261561056499550588546508123618947626891920777486519728788883863580169129534464950075717628079224145299129893281247101032374215216689632517435996939458971767)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266953843585937274151445825207781128370931427537449152388889082780796807297769434861736109433921198057274092471724590445635387837715652244155223659526077407302938964394030106376621649403171191716868123455202003063))) (.split 21 (pinCover (nat_lit 4068385196601507348709687977519401927349784303150264543600750292039130268070151239756540249012896247921596969687097869175)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857469215289085252686639426227465372067342964086512005089164785530141004996653879330195626617399219422449746199333632248878005411785470904439))) (.split 21 (pinCover (nat_lit 25170907297343807604744673730377835923162035290769865015545863636428306862322995927751962270811223814607387054220324958479214568569057983470078755339821450615)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807604767516276080156027318408393602686308213937305318586822011616334392293704265455951427445431007714027098311377944430254145186898780013790583)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487622329089065651749210481981189512363141988204738082543767221513099078186023641761452189430988237333146382066355334964468064198246076530108503809177600780626139962549379431701001035418961783))) (.split 21 (pinCover (nat_lit 25170907297343807604744673730377835922558238969460631834148956455129795986390958200532314102382792488678026582747731504838863717235259533148898293230237451639)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9381057564372065589804443482121438418094621685851924814661064648063545840853161966660674801290317677609329963201250019635616335058015683703)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 268926394549025119241513574229808709381863870965320459696506025432720857047078432385648867533201554928487609400181744107914252836593406656875902342677584357285705390512626986263813518010663443908032201017535826039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 614037523065841427254483317854141802201347218539181304238627139891834680553079487562035689839829773052210568247260864355430476023564637745555178933552819273943725010810927461270623077353424968678612702722917133307024311467453188471))) (.split 21 (pinCover (nat_lit 21684877235558536463582120627183984364811325577871719212814236730069056364623931982007056137153671040271488773299862514450152941130554662363511868621460669815)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581548433653586786657640150569533919519171749062031967429455031761073668015313903288731553439482743)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891517698116198352212708240833859831099600128085127072248647986900694597621374075623606705896151142987237963431797831869094396835153232911445775554077285423858616326864528859006839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690636578500963227171108328443748647765915311416577561113571061693889384435189657571294534415939371722269880895380302376948117924688103557017650857223839090295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 263 4 3935744 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 266296326598241325814349372951282418381002410656776452797261561056499550588546508123618947626891920777486519728788883863580169129534463068906580370274314900631687721287198384172784974144005888867466999620546070647)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266953843585937274151445825207781128370931427537449152388889082780796807297769434861736109433921198057274092471724586772377763498234130918623980821867999085347080382608013849592329370442354272950569830056020936823))) (.split 21 (pinCover (nat_lit 21988963780638562056095642230846122276028346728984458963813732342629074263551849983419168817477180132067939090911889932792322257192410703995168617933872629111)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 116913937600668979218868749852446052152902585854177205310096389869836110664801414467120610402109315751136448237147763046100819483733255304124904123387766119133811277963907594172491157555815384951))) (.split 21 (pinCover (nat_lit 133831498635744891524783747633756312997710110222883618888160116039300826970690470670683775848177649457773854017187412107759804096163828996592535042727424217063506002427114242581807597095736248183)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807603256827297907218427223069333846124552106701385471214594989583603039023376435711003081375852551521604918212386627006578206234754066013554039)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487622329089065651749210481981189512363141988204738082543767221513099077539209869954076946053391541749838120271883681111453298204528166567447051072693878542090027056889197567145330375453050743))) (.split 21 (pinCover (nat_lit 308594425541824377476014999975047300826763600388570445380681619920380012017782611214512531129664869658720252154079112650402908688619338480684554316205933983827918634332165458904360559148751544556406079556706044023)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462275680195630539575829432937099381308110159360337476751370795516732219133660215398510442895052190230468886801420282313676784257930245768567)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594425541824377476020100794812307912033932672467871532892987747882236434579348863456009585624558805961371338057725142289232506790921538310952074937880674947328944058836483090813880230567928041850428321705429111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584151838889273464951616999382335635411936265552907697225180144212829010961865700321762653941307869097162372632272280309669002262066752411879468188085406411631111553693790948132405350693238830953080909359745143))) (.split 21 (pinCover (nat_lit 133831498635744891524783747633756312994528164251059519788177714312629760168535253584652206311877230014602555576897199408648448241381417664224279254998987738796974148094765510004164753913388664695)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581548433653586786657640150569533919519171749253593727350030028835968152309762993532167261795713911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133252375274086790264919005240897925285313645564487109683552058194017084327342404720431596516972495336925600366771429219493838070577292842289966808931961441560889317906682130278059276896954419063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594425541824377476020100794812307912033932672467871532892987747882236434579348863456009585604384978788743677090271621100267632070923148372212643354443271921348496456666948902854404704787791198474997257011923063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266296326598241325796011136921266836611801046611572320833653386303710391247088840962314500805919477417217122495961903714287897533489906886480356194436906614535790748303754478762293435746545035303431166696172292215))) (.split 21 (pinCover (nat_lit 21684877235558536463582120627183984364811325577871719212814236730069056364487156223193769627156899632662454697695006448103225300877272758475591522311473399159)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581548433653586786657640150569533919519171749253593727350030028835968152309762993532167261795713911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681891127903685146370013327426955118279528343386333024524403765030807660960265663333415691020052757176639119948817011974315486555327919378431111737312604228460183634977279419025271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891524783747633756312993900626051297968861797095893527265437223625300598005006680289380262508619747658818406329489026739962249775450146697598189996266837546648274439333000487569271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525034940685771675836932831316275785215006696419968558013923530770614446383564827021450022118523084239671416013973050799911916651833982072304393350417258686675461401548560729975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 259 3 3935744 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 259 3 3935748 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 266295674615659277049959124435768196639590601377698241962188856387554013208933468633862127099304784275730989651611832808558302422625702491590923123875809907668568654594442242799539455062082896469909964757322958967)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266953191603355225387055293939894154637921219283004732190213337984432598652026143454211161841846488256345443401823523209002286489598614029829012763578171054979771272859735543275524055226864038817687924885739800695))) (.split 21 (pinCover (nat_lit 4068385196601507348709687977519401927349784303150264543600750292039130268070151239756540249012896247921596969687097869175)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266295674615659277048533909970185368268388262788710775448670420064516918477856198862394947855990134090934203413961963773070558253424374715704152625088466264094204459189999122618032433970702906664846266901598308471))) (.split 21 (pinCover (nat_lit 58040160627146173690745507683883740921753476518901401748366777044095350393798494871481830244681355118786505779814432008010764971865428602615791195866113293016316115220396312183)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807604767516630987292245279040136162315968732055805540806761278981347962059865867871282789333042669437958440099522023976724413753084239934457207)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266295674615659277029623901342368617074350846944889668240230420474058108845938405635530994572532500741618789619703179994065518457342488813813416182472580323644847129943960046690844544940059507745968225569301596279))) (.split 21 (pinCover (nat_lit 58040160627146173690636578500963227171108328443748647765915311416577561113571061693889384435189657571294534415939371722269880895380305164541262548719137714154806407772698117751)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9381057564372065589804443482121438418094621685851924814661064648063545840853161966660674801290317677609329963201250019635616335058015683703)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 267610708591051173762830845596448270048865133449439768159248798230298576176590171337678614914150298377435110274203695218902335335844952321514862747869667917750955350648990376404033703514010612082429591066168592503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 614036019696362481017482382002151436883294624966850870236030075409494322060339154917599722772369700239394145034793990188519556725718559725972286886015677586084971231680348925378073827034594952315600128688094728549140809887983339895))) (.split 21 (pinCover (nat_lit 58040160627146173687563562543193975857900846475266781406344168263145532258484031283661883851543247884516162982516993082914861814499543473017717675241235682302958710082650572407)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581548433653586786657640150569533919519171749062031967429455031761073668015313903288731553439482743)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891517697855270331960697411731712306226923845185310456631562937605586888368094246183528696110380690488677558706093725871151583945284685619459516733017730874304133787656381648668535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525034940685771675836932831316275785215006696419968558013923530770614446383564827021450022118657785032760700764068539595541224038933969655589504415063171869838220894128391128951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266295674615659277031620888405752614870389237332494109998580681634764853867475801472557680278332340915461592418784852659266030826459165740666116697879466741162940700694487301710448359090216658185054086957689210999))) (.split 21 (pinCover (nat_lit 21684877235558536463582120627183984364811325577871719212814236730069056364623931721470879947296479972495210084375398277932075604671315430928174236864010585463)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581548433653586786657640150569533919519171749062031967429455031761073668015313903288731553439482743)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891517698116198352212708240833859831099600128085127072248648631044670252109877394314326033590769617900771262710549220411866531050619112509469394723087058832490398205251772082095991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687243451205561710164883276791716495102606414789585397607114216336200829118089577632303052963822849848716293379151947778762838970321006606368291690235722532471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690745516122046555455906577095559738087525705200965873140219079259254061249614763611058669971570868971015220502384247146009431217327785589945734428303933113975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 611052804730256750878839316651273169456822180982095022731678180894182042175273535067439771351396192982667733000808277751982590690176123657766033974687008375827125668115862811221774877457478950231554749007089716824846730310162123127))) (.split 21 (pinCover (nat_lit 58040160627146173690636578500963227171108328443748647765915311416577561113571061693889384435054956749256785644748639474665431431733152100716553822657830459250964961115403126391)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9381057564372065589804443482121438418094621685851924814661064648063545840761013711450878825054935387630848367227197852563606401474890892407)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891524783747633756312997710110222883618888160116039300826970690470670683775848177649457773854017187412107759804096163828996592535042727424217063506002427114242581807597095736248183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594425541824377476020100794812307912033932672467871532892987747882236434579348863456009585604384978788743677090271621100267632070922887836036453497252204145069807532202712384777068245548559763137365499561838711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891524783747633756312994528105432322034154378487513127395297612987191865441475556793986710785099493045262152540182621946183133955450003882321701948201222186951126008326916408543095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525034940685771675836932831316275785215006696419968558013923530770614446383564827021450022118523084210722951992877807347936774575286819379357940313032898772071534998019955165047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 257 2 3935748 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 257 2 3935750 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 266296326598241325814349085915812892314994005224276220538375854107105241016862700372815557917601715015160907601546059697430525091038610953913782520071499630919180784840695833076214108723722127158211353981169436791)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 265638809610545377436583040012730053253222565616149462415981673465731029721648333010970526661947262478809680648853927359749424292239383147776854476202713862444152237847675713907569629866296118630389450383039662199))) (.split 21 (pinCover (nat_lit 21828070085478663206694141059661834414914315148143020110754931597278641199305475938795645278286332472822270465208592249066741633144073256017583380415883314551)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487622329089065651662413086798874488556782239248021235429136747625492701101573053627206382226729718362447298022702696083090298178563642028138020795846531650619105863047508271840657829000120183))) (.split 21 (pinCover (nat_lit 1640769452438356104889264062646092291177235801688657987077346321653374594315240245118789386515769910295165734582878109286399194348348614519836231053278806033895246737383749621575955456936296205348793398805558594501839849745291965263506695363190917751)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946573004247748303106623137369112986192211550794560744865473883566951464675508658703709290880763161187059659267794124686097123178718781976413559)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487622329089065651749210481981189512363141988204738082543767221513099078186023641761452189430988237333146382066355334964468064198246076530108503809177600780626139962549379431701001035418961783))) (.split 21 (pinCover (nat_lit 133831502986893720928841915986199099597850107407004607689105859070329069201955586474989894485297561053197638062258069839605141582238232032359175171510281202715680425348471913003755459412887668599)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9381057919279201807753389783758754127375757132525169669567929518051826459386927807069231866844085710756461826189862099295234505520352134263)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 617069784964877325135610752408803188473074247978857892265002949779465899533157659859941707815124919227922750437269406798098185221689010832281890115907015882473159618487273780801788555558763223104458600741323129998132907482572458359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 614037523065841427254483327887207912531042571359533546634228851191006691105867909479359281738010643279952863460751699165046519024942545298179709805432171417233617485475696386375817691585643658999856531508301118618507022282580298103))) (.split 21 (pinCover (nat_lit 133831502986893720921017897132725342975910678970421453643384039373344994478593178565933288336895212944808232774142642584487564975908223475247487686721615365991173446468093838452506022321054615415)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581615184266977303264958038132074562227442163924500488466262651540519545975327127562311140933436279)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1640769452438356104889264062646092291177235801688657987095546559024822414068934156259851402525948995824486333519943022388426522962899883672370563542163636509265209602095342610982098433969649954340914567434497326312920272804609793930643559569440180855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511295325467080889191673353424051377213962222418848755840943943371341874393929606652133234997393848738929457990302516496532874920305697174885233936393039752228541769446838131296119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266296326598241325796010579991213088662492044656962458177149513585550867390495450953168949390762749721989475919728528485468116562894580787849251542627676325425347734063218784543633983536504243886877475048793311351))) (.split 21 (pinCover (nat_lit 50208437610490530564203832661367487245401863381414951379445354260948557858949191854671707657351534279642298802218105035181704912111443619902222450643311106167971125399958652535)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355285581615184266977303264958038132074562227442163924500488466262651540519545975327127562311140933436279)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021810234294634361169922896291321938228374813005410355509383393340381631199133756727579177831042684192740110313336404256463890802117681578209154942492487970459415719677060113626516321562511797014876085047363670870211186931075447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720921017897132725342979658040978646927938267429441785704765825717954044694006115242601651254783421126015505357458771375101607072590318105778047965103511305224394019108472914773879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089039960070964974665372847024508079103838876469485294961923364060307983242839823324867790173206111777286881064926560674014572024222197443401806438815998477943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266296326598241325796010579991213088662492044656962458177149513585550867390495450953168949390762749721989475919728528485468116562894580787849251542627676325413087793057485543269459681522827688143517418787326396535))) (.split 21 (pinCover (nat_lit 711570321952606891749280897919860190683062817408621165533796479195188777039839105349049010680796182245138235343441276615543267809432307708301614022994916347450032381524171534725518043311810731321347321037523946202930568573473720695)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50705283563507632696197670352211495453963535824450364617127882233668698698539908466276751249349159186929396789687219548339452531107277832504624345001053405469152081518216676983)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551373723172041015951125858040960708634894232138613844533144866352080790317257649987592285388450819548299210459451503303006009725905016164987200580306548582818695948392773940320454294727052280137847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551370386557586746811318311036010438614535860670086533322472039772266139841135836464286889325527721017191454262048440739389612491201702318163755093303296739352680624322441605173120792192960198543479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607504395054466260831730346864808946423112714287972012247975540499072291623260589200484410487508526584112287761942250615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 711570321952606891749280897919860190683062817408621165533796479195188777039839105349049010680796182245138235343441276615543267809432307708301614022994916347450032381524171534725518043311810731321347321037523946202930568573473720695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 266295674615659277031624786984180905845200535534366637558642833538485639072405496696505320391356140889226812053373674863736999847074872458838627195489384878413163252395910157532938261639439666694446182325864630391))) (.split 21 (pinCover (nat_lit 115487339576716313660278233924974424565822239999677907812825044087332814835358741288239709318566492410280253952102194287945794073674044067586959993470470334996445928621572007661561345479546046327)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 4734124598028864355284133418196318850448325453440223364283158382204918707399978617885466284817526050876447089292076974967)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1415870663422259513300267037518254669053753666598306599545516915080618355497425155117115251232538417008742523464763782322131386076252393225930205336663277504422066738198594522349330985732504536534499783972602028525223914166681372777880766217565833847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115487339576716313668102252778448181187761668436261061858546863784316889558721149197296315466968840518669659240217621543063370680004052624698647478259136171720952907501950082212810782571379099511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115487339576716313660278233924974424565822239999677907812825044087332814835358741288239709318566492410280253952102194287945794073674044067586959993470470334996445928621572007661561345479546046327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 49960984584721797366487672533543022078062674609042566062397332510473343802795682934830413850976962324818119300397538699728211147255110580024766601229867151614784435886215988855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 711570483895334352127174733279388108302172062809092321423528184974287077119658970683181837970647947476478007889958011381451766082340501069989708115771149887597895986534869551290438638034325349406369530415424255846761858080246532471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 256 1 3935750 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 256 1 3935751 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 1433360704304783900993398752426161565127198853509247064174978321671083681529112867585148458255086564511316629265224802283263346827062620658238375931997461693358742230528279396759049003125061574708755674943203030517617109275893844639063948662516746871)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 618586286452196758294415148590349692071767585926788748653005694297363137345737440477640714095699442569201128847375945104244080140553896941681061532400334313481255678985371362564097731958584111825640886758407885150155187296588532087))) (.split 20 (pinCover (nat_lit 1433360704304783901093463395093991771454469521955082028868344821869779217264104894246591650395516191059279400179738078457708792204359105058659274783380898313064072492554531350144864976284632672908247685909783029063425339998094774680765756926308387447)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 307259057986872710877404686536802875314411871139048813121269969166154730456402793013787847632999781320060432659014986824907176143968793826781103265222607811205343411159196112338811384993432216174612776260058220663))) (.split 20 (pinCover (nat_lit 269585185696148600824572101046483063263170107231464998257105244807423168439348843422807237490755351429596855732484083416344103445807945976154835146835906197792678647235572979495636160184608042023164850692644407415)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 618586286452196758294415148590349692071767585926788748653005694297363137345737440477640714095699442569201128847375945104244080140553896941681061532400334313481255678985371362564097731874053050195776000177657040634704232740788111735)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133252375274086790264955976946169150709411585124731727953202400033837706310127111061519552678817206177735977529253256467929767397567921358322553128737941340634696081402465440757976801421252102007))) (.split 20 (pinCover (nat_lit 1433360704304783900993398752426161565127198853509247064174978321671083681529112867585148458259055283842056165367048493971780105490927454584860040228205891459744183061457609618040101768239290177117637959224244792962100857489127949550951387972246178423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 618586286452196758294415148590349692071767585926788748653005694297363137345737380047781288638017889122581960068475577004174319764093819120654126201705413715760311387227858542683606113381840827077973480263302238312153479621250648439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710877404686536802875314411869222583519266581001230990294796812201961848772203613250556260488864157807401435420094562039328544256438874153500079768225580409568606221819121465748067033151087810447479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 307259057986872710895939561643886805599224596009314529446718166196208362492671464677817438407341061765320761806722363296509674854924773737428922133760090743579283141469359510227589146418173785626031878552806230135))) (.split 20 (pinCover (nat_lit 1433360704304783900993398752426161565127198853509247064174978321671083681529112867585148458255086564511316629265224802283263346827062620658238375931998145876706185647039076195376464039316065076046559424578174269450532945616360510485880391998087105143)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710876255174679607046511306485751665894009844826990159997435291766739310066691503145165193246554415955603544384991814553512002973290036584451077422796943050678271979241644991310957064684542237870199)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710895939561643886805590197042281847018311679051288243373160029413618160585222721565352778561908291295619350782830947516115766164366671829677951766122237072970027223126388775383199461673042037442679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710895939240343643086937940988225585358154862420553548355090317416968277671729349556125959173916793763501724922226077885398424358861131835097121466948251208868798931266810434065029997998620029225079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133252375274086790272994197689308308245668889703016068635518173740934720168824987809471604161052397800395405795985318347952769695152852087617360726221793765736731652917714470083033457198217824119))) (.split 20 (pinCover (nat_lit 1433360704304783900993398752426161565127198853509247064174978321671083681529112867585148458255086564511316629265224802283263346827062620658238375931998145876706185647039046552149306437786770253501073040283576692282622664031807956065243178705988618871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268361502993757712233535502437277778330458582694985970568730723890356170325543382172721082667956128178364636496417935857348830990109017585837440410322901459989056906496229806428549339696042393055675208915608406135)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 708491150876615456581292358415387723938327757005299253204697695249234373114296441682804742790623871532017025653017776459871181621331008715597799169287567855243994560170850966140484898943277049866055167630929108844475057942491564407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272994058347539404287821774909368023709277716917734035104919402381075123776329086258446813060050223645783683123611649976499309351625141359113109662790100586184580833337476646775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710895939561643886805599228464320799971526604213789653875468284654161621305023074215631584669632887933802346243335961926065503306658943727261788974411121932389601892369227424079157012281416375863415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133252375274086790264955976946169150709411585124731727953202400033837706310771255037174041182135896897063672147728168120059908891151554885604752773289753248834904790408324233789140514642730682231))) (.split 20 (pinCover (nat_lit 621621300902442585071723782057776954423912055150440267084762196397555659135602081558266113834026975266220449362192883897679498149458676412012342368526352746016361638146953237384533637277136741691994295346703757888335154945769081207)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 618586286452196758294415148590349692071767585926788748653005694297363137345737440477640714095699442569201128847375945104244080140553896941681061532400334313481255678985371362564097731958584111825640886758407885150155187296588532087)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710877404686536802875314411869222583519266581001230990294798297496845038790390276126285268170815533966860144087193982564316332123115265789371240396192006130629369712687211821697462337875536903669879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790264955976946169150709411584293597393917072628350801259849994513819012783175695286972994028598594282843386231438932715233846434905817833083452436500950846557153549047452811134839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710895939561643886805599228464320799971526604213789653875468284654161621305023074215631584669632887933802346243335961926065503306658943727261690150336368677409649134765221372165942123662588793325687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133252375274086790272994197689308308245668889703016068635518173740934720168824987809471604161052393462714701501519968478065235972910811674676969275839498695548754735044332515729135675564932204407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133252375274086790264955976946169150709411479546696276498294575951198339149119888010665080549985179456237832504115903638544611180984809546471311663545685889468908345753522272057254271317417920375))) (.split 20 (pinCover (nat_lit 1433353876362192357536369840825100902271790492551330135416795180317634957994957123807274556357278751466144502839407059076299750478871775040623108194898949891770086532576500953736994223781019774636890888467658468299535240332017171953880946667915053687)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 618586286452196758294415148590349692053442874766538331671018801583038681021793807813949119795317313114261208295305460257841230606851381283645064054377312046873020297098831802117227206791590114239596382271992120872807316965703551351)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710877404686536802875314411627692673840868424244248295504694584834500866739617401640313901094060671191108703636545237512957396445109271911857000485154961962001321060072644272569312564765263175092343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466480452558289664641457935472441976162001611990764821104574894797520121463581175708562832664565226779043144297983365892217281117527467466808885191777784614036244622756483167160183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307259057986872710895939561643886805599228464320799971526604213789653875468284608734894203971173760013741280178640307625620309647427112616158477764141875501271348855188001400952322112088119577046353709633435076727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170908115703946572981405202600786518980996010153370918909642138359495667894798443997192321580695589817382284244230452050035381265606093905185273855000708471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9404319597713835927968686603531947431124813109161897160658503165604491182229401075201764791722132320342365890554566912432547092487614301303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 2097152 1 1838599 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 614040715560671485168583256560621068026064143738978585163886487008906893713898703254823120327328701666674232882803341616002357265759752563488049165513654838530828340720017425166344076878409965037465126525016136273046026956938676599))))) (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 115203070232028678882811682071290936238016454322641942287463890999512675564094975349104573252476875324923833477165063233243152736337312703910408137878612535570015709978794226438333829341315663735)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512541069994878067518706780743806975552595038342643681894750875009140918413011563562726439681858868809784831680984308466147548042634463095))) (.split 26 (pinCover (nat_lit 57914322394324100234842914974710321104501320034038443666102160221224394476796249974642003740415079757258784385536668643773346490792896816775798254124508865752401219197304702583)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890990090765713449425782765856219521761766927334695678984517297451669162503311892846082512195702019274053301179242375871551454288033517983987452351241938568789272905083933434552174840912516206544594845638131437631685966840578254518489896883522069768411300471876385852469777793243812699002264607118500621565125932245640244931679870191757558165711382546913249305223210763574463616609317303072174285163462086409387119642201340540742835354793405183895971785915843946649477874217535276877342895605434929714046452659340320714319418772340048385336106054044086905711933343205021051712152386057287034502954615149834396636052499439404458712568249994346596433676157170843025587262232734563167020030763253475702427801469788901945228913136518339441879757698293541975623144871502167987790234072791254803896499934005393957848396165384801179239753758745647325292817550180521378614230659718319970472937661345920729672559644594457983311922702903807351738258788257885749395328407145060164803115269471609216221654615396468958497223706710733168179727637366430189041638417481626386383531468658916324370903956132568402354186120546756843529742849496258476138810266078306336509024)) (readWits 15 (nat_lit 23888166237583785995622527694029980631890439327597867360432690393525317814435533932184841968903752571071117203232873356958684557229875654079002385015105767490102641324779523725489227988110724352269054907764769871048399292710044826605035162492289297298774653366847928763182339)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))))) (.split 20 (.split 26 .skipTie (.pin (.leafWt 132903416 1 1 9 128 none none (readWits 55 (nat_lit 36151351789890323435009179668453444221643147549908397849034781590150918205541662486576211071726342974333283614870063364503587476688071416529868807972541819273559898185352737909035874768708230401359668130290422752348268542973687236696045418581475939022144243143005663556652129757467500575333430368723429836475314639640409738536898854353895752986368452381930704988410054177376364665665679999789945889639856731188905460128460560825538796161602905034458987067581214112280340028814910415245071158537171278412866351236663177812593817304366323631407323562650803214263853132643968801984521011382483756251995333890332732772969095109060056379621382004944805600772033648132004351306455369507775199824685476347634206955201805535354416480415314934563619196960266645715772747438487680190405909311213462656675566994379104618461116530712623644474755082851273245659683080998321291225755063258203141038755629827540974605341046179928755129181669217324227976009822939442739400981448340143094346853201500215425632117778168215506016)) (readWits 56 (nat_lit 16707469856268473632943009166520228071404797761980993685742653709575243256736401539126518600657689663505257679039566199225447749584909669925904913519295482355832361204202973024623272204054257782587542623415169482018196205307872373336998860668357175581019751110168393378380340287645206035193976635885201708743159478602974550754127510938520535548375035158591994386708519254005007064269359908913243417241833347272837511597679042936389971256882236891975706866815959017242520482897769991097512674036890045600556011230843591349301582799206323433066216908454183417232206772640531979594334209793034276941816617146880467883408550668857799670143543650580128103458175336925544452835669840740916703695657091371535764576696279415683355889400067792325291148123194281982311591567021667403091180387746769951771592168523028409417261315347142572748616651689782771214382971166220014747825632265567258657298473779252463627525650100060014337600951132262193854502230052313354833294150139894087202767357856230414478514744369070880208246160490988334339)) (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 .triv (.split 14 .triv (.split 15 .triv (.split 12 .triv (.split 17 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 .triv (.split 23 .triv (.split 24 .triv (.split 26 .triv (.split 21 .triv (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 .triv (.split 5 .triv (.split 6 .triv (.split 3 .triv (.split 8 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 719269401295924360414445954741812529576861108938693022588801857756582345506285658518222718438324948838791975405611428238605557921701454407876203604138363235423278862211410882251706833332966985532709432858124668980828208485728520567)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890990090765713449425783836294278710797660720788392581022796813017437395612767249634062637126040184034984330728221997058596961553439691243270133781052694653390360028354922265038515506395348260206546674249536856887899667973757791134861584435689024670959206675048961699441591858860060825138653821044652807148422827926733470595256351793829946160635678925511942881202026386120935129555619337411211870932281157250893092683134851727250557956673418671050604531696076361070601362783750923773655111453272455904594300702116124105699148169127397917286133388229542721652108196292029410532081580920209061168555511246239580522947915742983357348972477437430167509227931441479250340349018926719450980412498678426698671492913759769076928887468568951590963770447112435988823109126603797678756568908088341293702002365864516950755942554828402432014109525796070508833286933814640787684123230246988289595956744573766774584699186178089929080740799015656682084668959040049949640785523995704974207923734264497291688966431505956092466817237482849857687739159131031656471549941872048351441384063804009943645758889174831545466679362402050728673639417766045595248267992850553442405472)) (readWits 15 (nat_lit 23888166237583785995622527694029980631890439327597867360432706636824981795812924292361600302741136690017774863823488963511628788897433341930585230004163242829158806480055307840511770590088384442262970877765188246315317881566669150211967500607746185607528339654711648546483459)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 58668147974636486955158895452881197339445204573878584575411496378054206179529498777760158316187453098968696169630661262544566544118275694050303267329065435061075216583732495991)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715953644517436179956558503420048936614861610827623757350546356990721615764409719674020610183874956343949670644479320599305424010030526910946418057903487652363378672533290076242773839124020561709175)) (.done 7 .triv)) (.done 7 .triv))))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 114917917697675354066413417070117104517490116251082772894276906831900023546412308462424482722265817383770952758317580338635099094203183807285238626782456204361232956709416323379207454919292487543)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512541069994878067518699505898302575326788327887547067244374876094877420001380060658213021511182673798670358526966911806613036320852805495))) (.split 26 (pinCover (nat_lit 58656192419658171694271517589032780483638512666295379135558960444716859339580553686720452224329533573216259142200719901203359515375035219035043091340044562895414986924595152503)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 25170069309347991057829030312311453317570324195978855158415872294067304239229499299068069667523431004897714213390923295159297439366108690095605216493507249527))) (.split 26 (pinCover (nat_lit 25443201252867546582570221375946206253856523228232131552204322713175180544093183924144314989527540837401142532403812830170068602366922459660832135836846392695)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203350356897254880614710505503363643493173851444291378091853773432260826705737554016443394928966302707259745963013586084861199673051224508263722464031125085362289129651794675575)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890990090765713449425783836294278710797660720788392581022796813017437395612767249634062637126040184034984330758364490843496247342778936293306075302000654885494234409800743244211603402564807670692141581478030465230016220224159609170067609131868751940757427819770633755791813878809789689177284649830755631523263846171269181504556922705867632376566576253929312085085386280645155977142889449835130171042118989432944904589412432686049548199511583360323941170993318113723250776111714627051791986542471554882774877681219590448885323990619980202137744075431452360212823965644457515225048096400722761175195858819441402378673678472005855606565440318776588368351248414481415256595137378334321817108772445834467604155901159415412594093911465735673220373722483024171894377503571228209552260893996433590871933061537262558220727949090299672031288966495044687191851092672487226097041898130389691215396935955577368671893887078115458404148848744691278415399724045519795042291514311983052793235205275592407631423307654125982280386667650170376096407887893508678510226822029700420755730266739997076368397558358456441775789741025676414246741836541470216177711326662638092946528)) (readWits 16 (nat_lit 55707442477962376035546742121964268094272558140951081231883105165498138817904470970549502309750524943857589008479599258528254085484755798213627336431786253755826030454663340028039719064394106768051932608352876130372922555898915562154260587734997233142755434907443710536193119978234130879507715)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 311933378994955715973917324393500431123975065382324163731247446874668069907985259975747962647752376430414836663568964665285985294654647024486423548570343174530475975537065429696537389273682746402363837852548335735)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081159093871283069838200798566746438734672299646410087840170894680363340459389072788107019560863493195177827140062393473186776423142183783530000388893221454726403530822237179348855)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081159093871283069838196554890892328892183800531751039582586331313706631499370648523362003722171133186373394564022225075406316734783190970148900580993021692020114415633992863844215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 115488222770631107641763438834461040037105841051597616283110258053042079769131380802441380636635662994377683175338616444651634795519114342928025652460157273179379595250661920749666970949316052855)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1433360704304783901003514658520868078923405503089163799979544120111490807945877829739289581189715109852085168369195705932187570340514297889816389831500771795153294645871474751772135278508646928042132809351412701605371054818450995874106087537097312887))) (.split 26 (pinCover (nat_lit 133541335426300308236573013055644916322096037731109191386271899257269053511836230923201393672921958216134283351355804828300604436814685194760582529495903879916979751126213618670510343286306703223)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50085032809763259578699038704020889150585992456199767431479405786092152638457862473840481291457308205615010745132355150368295365374418164188680631998317474969183804778563569271))) (.split 26 (pinCover (nat_lit 57914322394324100234848003688822393586558775123150868277784292547770403596514900317236642184043810576684035043091773977388462653465112829953950466651497029119524498276105651831)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203350356897254880614710505503363643493173484564502067763223311103430628637816803798132723921845991355692142963049938938433562460012810058216694926889303992218939936010519775095)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890990090765713449425783836294278710797660720788392581022796813017437395612767249634062637126040184034984330728221997058596961553439691243270133781052694653390360028354922265038515506395348260206546674249536856887899667973757791134861584435714087239752786601779824878422295652171455457743882931827030299397547688128134300404196541625886270934462542788026963307770634525485258909088689082977711917769219306119138412241183550124968968520365900428757748362764745548997465657893964208864217758715739176874642089863654618467595240533116045012408615059949942031906991236552742805183423245131346075750809174147187751438466760770953064949180533244001826346781814377388947467057141027627956813321549485738349789144335946715975210093633244876503326378698290334400491063074080631273556257198075801404769452095111816660938969555306326029431466539434381887127117422108095130869478164652157853669199272332619902484741153607237548269372162178600643156048875925478747333254168064489547116049266493921458504336537861010795617492319409311184047692310717239824573004716171548070703227144458418823016667409213763018095131414122802843458183795881815321525831925953238435105888)) (readWits 15 (nat_lit 23888166237583785995622527694029980631890388882888915183491586607543345036715789296333707684988147725901071946285171593433713783564241510508273761138836621335689883795610751207869098239121708236196767068851607118793759202089079338492009125829326928969913326505922530287054083)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 25443253395920770417569730363179565344602305499196811995112567239049771606670308332764544545722613906801054908079123533244788248779429012945103288861121840503)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269401295924360414446853608517902228681199699369969334020537097137616347200426068946701742196908011553406377460647615825928049328843779784854365962803680212063621159006926697140354176956914404805181152057711083277172663465806199)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081159093871580239739926546104372401568596480754980458617572869225515855689878759903239864431980035144107767705477022803181797130801364291980015774539934227066956023376764207236983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50085032809763259578699038704020889150585992456199767431479435488805365583627750227556875142852337185975408823130622667206570460795492660075589216664804950660862585757657794167))) (.split 26 (pinCover (nat_lit 133541335426300308236584746831506125721347248587400806769774647133442849981537793256616139737044525040179339508812009077000946120681402595305588225889049764700352179143474369305086172795683538807)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203350356897254880614710505503363643493173484564502067763223340957653020682892220749455290033314730646112573636221737954340592710919753182297223416285941251708817286985803171703)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090013961716359655258876676232440675864232924873436845374701939370622177780079302195604392484646916656338978568156405955943000067354906564742853515765519896610679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715973917334449801618120235097479679961739407679638611341456105794327592793227865740559384102986051931934467061855329331926883129547170656142429425018058236485699330469801683602867218076833212008567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 519 4 68951040 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 618586078217526483240781702002093129737202951743960533088065330548720664975020105926450213404377512960966097404490738377684617429159155778127201513836567917567564453817972020139665361910476630740442174170969559631224094186128279927)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621618340116562381121898852820753301685649754029851969927854484687525787737307533931258754490672231240553439836552176168737526990561361159113708020082933838329844764669888304980554990507923303071108836537185713280146460218728384887))) (.split 26 (pinCover (nat_lit 57914322394324100234842914974710321106149790676196683765963505428991973719604222330526717217243424578771822637946143757720373975248574514733166825394165519380047035129007572599)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269583981924484050868549072355380759486875304414173743255597064381254959062921327390977505008572544699632733236464118857214382459150858384857685544709402498383834742249530522753206435314621496929456686155831511159))) (.split 26 (pinCover (nat_lit 25443201252867546584109694179497310507223070693228362606200596320305131592238098197949440222896572508367990337634614538003652254011387712858671183413614609783)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114646825334184838630479544170563592776100878818322740791093204341753501238420180619820671600319841282141269259746458802127833565335710686483267351139380130828697353134218479479)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 64 (nat_lit 66618087530054225663944282736371710910665764239283633193079322267289979866835567875693940835315657008953147479471457678808973163631424652245959543092969280918373692860107495508739501493628680386692481788990356178035637111208744299176402895332153674935649503118318420625101306391429278292086422974615786297288156207797443736643258658699569092102830185497513974747943466632177348913438090972194531512914512081880998696670487706328074486657325037478447669550826219744397297588915796409523698603560800594028862801900446089723234568639940310619748825300840763664416229188044336302713133606983173146224751261836564324915703012184304204365770929635032175661208243386403088374493008974336167614630113349297669726497894922427882456266361838503344468820095551507155321418695565623045587713379411700351959468155932376989140147266395340189254598185950237524911524992624082071155448467568590674083844239339446133538949662815749382250578441572107220877343101281425543045699760646322752877928819623680170563624215221759744955233503778406800507247110478633643261018258328300178549477956776105850039858318541915117344093560631395570268394846134489097951493600773699443752020194316873712012384)) (readWits 16 (nat_lit 55707442477962376035546742121964268094272558140951081231883900831020442931233777912913127838892318727725358134146820127887614688685367843847744737786527417474735307808707782285201855202883795632619879130358202610897244314075410273205508326620994586544579490314107742312039974878246131534949635)) (.split 7 (.cover [(2,64),(1,544),(2,272),(1,32)]) (.split 4 (.cover [(2,8),(2,32),(1,68),(1,64)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 719269401295924360461120850696545546403464926022670040023381079586640108401590437856428562487481792879615066929997898164658154806870858318744623270946576584074480816508015214314425513413889038549885588544211356861917447239255198071)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715953644517436179956557749763526661717384482499841402016056008391508135070191326616675657637474238680880400958414297895611706237764816599492347468725091501727032679707595898627699496697802356951159)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668147974636486955158968770117806130236786382532414029552606210826489694138607307763921207732302480626550409119497045018952806869463450542116673127413265147031801679889630839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269583981924484050868549072355380759486875304414173743255597064381254959062921327390977505008572544699632733236464118857214382459150857016611318580328577669078250166933431865949676694835300327557614405151076976759))) (.split 26 (pinCover (nat_lit 58656192419658171697698012014205452820881947754576182784349826236436838082784154326250297576207116391634177125040238585471680892896088849800379137581891935569311779909295015543)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114646825334184838630479544170563592776100878818322740791093204341753501238420180619820671600317944144550763332474497751876415603611241894405917951526794406050072547678587520887)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895598130796248344645115044986561333214545138022581672952293080919606526407804522253047361289881050292539341196811556243204149214434827044215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933582788345956888724516723464820167069090733232171536836959621446474743859145577154275435719009491638446535371177238080904980477366789809365193151106573506816431096340847344848845419157239652664638523094141047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 21988969521908365647055941988928378130643422052936135587416898777361450836213162686794843915723140203574893544436350545047414187793615074659444117300004849015))) (.split 26 (pinCover (nat_lit 135251971237962062946287819595329289562975050693044149364480740215804490608908323757403959509634747957778370944343396389977722015147264231547043047481935514193872475528736713319739807049420506999)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114646825334184838630479544170563592776100511938533430462462554548271217942746677808834983758890044892749882505416700004039972063162847489729710824758961841719914847938843838327)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121057840607489662827669578346199064195793670934164029170365502750284372399973234776643434438330689181994274037144761621947291262591063431151495104671601593550455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933582788345956888724516723464820167069090733232171536836959621446474743859145577154275435719009491638446535371172900400200686012018801090968728713975405221607211702361252742286866604782473205375797947254507639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461796062491625847320084187493617398051172242756890948723823483834949522874368092094095341975538466686004173527733827082589705751209837943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 7 3 68951040 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 9 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 7 3 68951552 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 617072977459707383010702725429811623032014975748957539772703187239117244429756796040538914499364116139312074115596749339520501906501133898382750756002429989124631455225019441404840893462878691973773499176790533478293956959567874423)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913937600668979219487351911695870217231692117537938061512541069994878067518699505898302575326788327887547067244374876094877420001380060433322218419958246253757672169206910149144185400609212279))) (.split 26 (pinCover (nat_lit 719122826618381599487445499763887880752756003685521034486879955412971846402160149522716510550646672406093533152969957403547079506801637923561073808207001132851631667722836216746278941705250741980454970545867012408362578676483164535)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115202187722948896891741891340591035557127879094013772820448259380195706814202270709633071891084936913999200922867007129404502998158809183930470269975887408696213419009287096834525319172413523831))) (.split 26 (pinCover (nat_lit 135279261630805557869707981641275437675617169804577018022076911604431116343675276194556642290179111407600374833073443056289321369492796229272517398096813823897144686060615239796861121828221421431)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269871211488571392158952445736321819678463446304096241914554923596976773341944579126872841165368272849342250267298934976005584569756799267320136713402300837588880620759252539170540430591691835170093226553772113779162306849606007)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 64 (nat_lit 66618087530054225663944282736371710910665764239283633193079322267289979866835567875693940835315657008953147479471457678808973163631424652245959543092969280918373692860107495508739501493628680386692481788990356178035637111208744299176402895332153674935649503118318420625101306391429278292086422974615786297288156207797443736643258658699569092102830185497513974747943466632177348913438090972194531512914512081880998696670487706328074486657325037478447669550826219744397297588915796409523698603560800594028862801900446813751711026565270962787616742258866178062683807206525921540281044733255727004971292350544329145825696767534204184623322222735779723819715110760519428312946180936878298094808895006660343086813620972867514553162771176630177966714649264618693470478795722969930709002356361835938015792463116879064021320716668554963120467947480430411432438053386534222168519082679083555442893316202641364537500508813928538920751783792506137042193952406186330622979403936755109826330731301051278495638384330342252431239156286501045669035978963826354559827723033920025315640424513608036520816256829517355052761420828250476074140485292463090029041460080823803157480117749358428425312)) (readWits 16 (nat_lit 55707442477962376035546742121964268094272441823371592035239712180900931062431743819443189305942004909963988019064575407841564214821073943781331930296392652973681567792785138264800777367124744661462762085082726165468113519546537238438544707264583007051827237679862849996254332168648470765792515)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 135279538870830081167131853266103283325726267933076379526721963051653210843856899150826029522173750044879118996232589920376547887374284381326020397323507892828331543394698379105885251370832234359)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715953644517436179956557749763526661717384482499841402016056008391508135070192061530601533216665048384668548211184133530321154067544505274094777311970444680367303611813788722561398492675155278432375)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933469606239507901291573667416125539290976434103254905569169453001249814714964227638952444958368412604668016047661123897586477314407956435736260768481766207115779931982563843567831220736461879248530107303069815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 133827043127328207336288854067865533546619993110595728211610249243685538156498712562157483215006128162116571555777864163929521936667794776817302870563623748160481094353600124100471478833543972727))) (.split 26 (pinCover (nat_lit 307925354733795576204446859546663709321244569376164495998446544661714302425299181282716749527956965972275558654447951518915239995762948731425825866019675170430153119059394130054928034452242794980447999203490728055)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269871211488571392158952445736321819678463446304096241914554923596976773341944579126872841165368272849342250267298934976005584569756799267320136713164927054652382420140932019902730219492488366605530070272884066562940391087737207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340344167461687041188356365267873543835725873480630010303575096109455901278215319652471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081159093871283069838200471592772919715866030102606298592663580687185523422609200022602594114587766328666478419314533512497702780509723729100409889832416507804544438069470402316151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 614040715560671485125638548122088203809913774349040900227655904884599302270237848006575423412458711330535873391481008030527823578378027399779603200321605696812262384622850852445777804848472848550334753901707334744548675985656056183))) (.split 26 (pinCover (nat_lit 307925354733795576204446859546663709321244569376164495998446544661714302425299181282716749527956965972275558654447951518915239995762948731425825866019675170430153119059394130054928034452242794980447999203490728055)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269871211488571392158952445736321819678463446304096241914554923596976773341944579126872841165368272849342250267298934976005584569756799267320136713164927054652382420140932019902730219492488366605530070272884066562940391087737207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340344167461687041188356365267873543835725873480630010303575096109455901278215319652471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167131853266103283325726267933076379526721963051653210843856899150826029522173750044879118996232619563603705488903579204021303777493749971699047268157838720967950901261522831223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269676537115963018145755756135993451440420059598601156435049620638186684083912876326731248539449066332216740340025167469858413573592445589243342119369893187283071038758847976297087651926378335077915306540273961079))) (.split 26 (pinCover (nat_lit 266564827241659722228178659844518886690445349089375943829953539676392740861613520332607199107108418013717125498741263427621206226581959906235912233365721551531131877348159022014895193629667726531600512561369712759)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421191106652221661416399029019413891399840040858229931038435312382220579412787244758911484883457699272079929957237865725054782831034737711003732694296830150263)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 269676537115963018166117465690442753488858229559638678036064665784128235837138518803015745471517571791217196480449314118345859009939581861029916957122700955997290872718754419925087568046187939772396812208250620023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1658523282596111715444953554642615595040006396338352220491364152216906759219727823663594662731624818648850643913094397667286724443116068072982108103855902332145133209155143851570235023725212381418117804907277113147908122736286146166369412308774619767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362077464244453518403754473869874990675729594698707505316516016000670741444894443507336837146912560247871148621574559906573674878986250680653900195205644685862137426442782583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122534391438522740921379804872245043691086496136990583838417253077731655074186594613039980242452174395947621060749278396546171983140437198177188858960605906018314800877200017271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 3 2 68951552 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 3 2 68951556 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 114917917697675354066413417070117104517490116251082772894276906831900023546412308462424482722265817383770952758317574723679935887607146839385779545823072993377127913042397122904536844635690108791)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929899541615175672899654238321128090722798064597038910140058148740028128211993782561784147760787570573339515941916672164106096785519664276965239))) (.split 26 (pinCover (nat_lit 58656192419658171694271517589032780483638512666295379135558960444716859339580553686720452224329533573216259142200719901203359515375035219035043091340044562895414986924595152503)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 266297711122173484808710803813934031424896806964583577936779907421084862583328945339818766923453671736247002360650213542583865838274907532830775615154071633727614668822781578605674372320254163434841378187620124791))) (.split 26 (pinCover (nat_lit 57914324281334105693903756266449671527142410865508244547622634404560203127546186613057704840901815178093941804063385524408149902397157862880571166420639655721239456711260636791)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203350356897254880614710505503363643493173851444291378091853773432260826705737554016443394928966302707259745963013586084861199673051224508263722464031125085362289129651794675575)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890998692580025315707427144216822838690345635524800893406232841206522098491936547979411101103023936261974108140057172408058272600093241274514096495499549676257001554702875416768818340518928546710045656711465578363670607698573006779682086292829450435437353191066823368958198968780335354375503116888340498275802178551240320159808008420398147783070342968907396599119250349924685358339580603900820075535691004283474428697703306839748638708677631122644652217559879128688273623801448611976707990890470054783558075978112159068157904068967089056062979492078700779761424594208587414063406823745478592569583970234919494807393600639353736315332801820218386923225240059532407369849418984149431821169547315031815779659872855028734473855534187581395926607512002336204897436408228462500360149375075306036832036645297555813945696000700299866538715748583133111322015693326987815429433499465664495294044126926111681241076892140356711496838890853513045811486533332531770439902412247774499582629238754460243001181865729970117947875205086535295181107410820071510764284231124182471265879996497125610470692630298388332447375589609605405547906374733876588824891160895316336577632)) (readWits 15 (nat_lit 23888166237583785995622527694029980631890439327597867360432690393525317814435533932184841968903817470568463745862610832820200112652540872545006543001899217636021417556647477687434719011749194527274325336746956506011045090895038822773617618398942671468017253447446184477617411)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 135279538870830081167885681528718462191056225326722251593087774385158805137297012780035004315723577195757270360352256197989222875388382453881896751051773430831096983576605334431424555344176875383)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269401295924360414446853608517902231559662778102444036188810432066058686790702216400310507414452057166916513116817334899668931311637073093846706571487387773004787635401966698172511739872631149216962676859495149949275605851179383)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885784725418982336939921707605259531343962095905762110771777802986530955661681785110459665916931171419652743704326166605499285567061776264466060369608968724449902521146410871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115488222770631107641640156362871406287747057322048958765508367182022064695071214067437220118779180754906145510992951764301550237822581435090922749622764679988851284559090499754819735697578788727))) (.split 26 (pinCover (nat_lit 58656192419658171694271525976072279694483998985970309139784254337736737959805622527215342470647569622812386180549637064788286816307885857802799811735378104518663263538310088311)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054414113064490155332358870875313593871926555899882587691471645049902246924418956879287703283117455009229229368125524855594075037483775700132984798324793607799)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090013961716359655258876672984330218613745458063673667419867100971125491341269955614341996263714034716051507443025428539502191955291635094943565610989847333898103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885681528718462191056225326722251593087749225954000685022976965504697401382052213527248400192653101057508378314635425634993286324012441868565327848757070655413779232668780407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50085032809763259578699038704020889150585992456199767431479435488805365583627750227556875142852337185975408823130622667206570460795492660075589216664804950660862585757657794167))) (.split 26 (pinCover (nat_lit 133541339777449137640642915183948912324989302249843826329336040973689160636518806081700318786606138909720801369062007394518063251027498851773772519536763620753581589686333118897481847255979329399)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203350356897254880614710505503363643491690760494419346954822762616748058374607353682829202262589957943437516365449780204281615388480113940442737607161722770344454401054434985847)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090013961716359655258876676232440675864232924873436845374701939370622177780079302195604392484646916656338978568156405955943000067354906564742853515765519896610679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885681528718462191056225326722251593087774385158805137297002778024276117198313281019184953380988134858414281986452872742857764581059593991978446380560035380744912043671553911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090013961716359655258876676232440675864232924903291067766747014787573500346190770934894812915320088455354885598407312899067080595844303202002343393116495180007287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913415547927426597228227730998347456663253961511835921537395021701771517496176460754129605997092586692337867675727500016314937701361021652945509810525863240752728167971785845536378253742311287))) (.split 26 (pinCover (nat_lit 58656192419658171697698012014205452820881947754576182784349826236436838082784154326250297576207116391634177125040238585471680892896088849800379137581891935569311779909295015543)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014371399426214771723416109838017464631355186889242344032857034014221128648206342354711411275412500045327604987479892500500351741632417498487)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895598130796248344645115044986561333214545138022581672952293080919606526407804522253047361289881050292539341196811556243204149214434827044215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1658522320719526247677695240643180266720139845882157917638153930398651465881608257339736092641445863611660170712375904132422179022806367515774589308632420401371905680906713640905490849805731805464596182264698012642325480556246264143772127564527307383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 9380680658744525582766903378696178690898056438868467538005443560503482206705294809537883413502651168011715986807632703681306804822531769463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461796062491625847320084187493617398051172242756890948723823483834949522874368092094095341975538466686004173527733827082589705751209837943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116058527847835965159791000288842866727799270543444847811850275224349255090395511471140345576188903216662615048361393584338089798910739880363736368455180818983484196129206969888907431630065633143))) (.split 26 (pinCover (nat_lit 307925445031390569171705034929833890881659971068712590973542341917626629508927013332397406449374479258819945666849240748259545587519391247264937857254158880510271659606933249567698088300855653666803212380610824311)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269871211488571392158952445736321819678463446304096241914554923596976773341944579126872841165368272849342250267298934976005584569756799267320136713164927054652382420140932019902730219492488366605530070272884066562940391087737207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340344167461687041188356365267873543835725873480630010303575096109455901278215319652471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57912559183599630906046376735282405768052247690465955576965627149911587346152500302462376520314442344468566717558458372250386958021892395698040269092770336006297054919304414839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948835160268962954520450219147320403213280208239411845923514768929552089708349195766899674257472430218408728336783524420394224740091051794267897939826423746153720621164853447019545110637440435357815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 1 1 68951556 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 1 1 68951558 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 114922373274076663821977809971530586644110459216326822259321373670099891186612945179931359515980699498046736488563574376886279972148553783117901062937101617461731274113330960417736096171056957303)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621618154676963230083724753111229303176012390644618145138174060226830361344520787383018831025714401408921441765874955138085479888446687634643257501340023046846972303788812070070317424636006954033968574816179561696841409582198688119))) (.split 26 (pinCover (nat_lit 4068207950401834747913762197422968637259015232964649404500695850772076483941673463252167715176882467997230765523128091511)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 25170070127708130026066125209441891105076180658295630583525554941306007261958490132682067442981584574286145237415168235225836620655578194431373296226230404471))) (.split 26 (pinCover (nat_lit 57914322394324100234848003688822393586558775123150868277845287950005208169069389656466981275468410728873493131843438515198172918783077015015419686621912875507733897837890111095)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477960184556425167470264303152195137685896552551848651271525931948453342956433668578357866732999307903085380099357666163665823806783366841964678537162514826871)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132379128 1 1 8 60 none none (readWits 63 (nat_lit 28890852465936764145852476871559137762678585369427925603314151136619911833731540982218277479266219772758663876377369205991092388321956450460714899792446700657594841158335644368404986460289822453496830275805938696994458681762499334166039099556448101006144172243969149982024259961039586568240916883916462151955200048731773153723916020721980619423656428149285138889949663128340778599113998367750067892278630294539892477892587333621418538438849741266307502067869045530890761080807312768372500070422528883601685174061171321835259297649773441841025450245348477504598430941914534745357110150663279251697102971345529943206005485835844337167158672796545914985042638550453622781483201788614432238677152959175445471157252705492049796169786242962993596077609568008010405399928370716764091063798028676212950629683349729485992731539626016772179858260615449614013750711090513846047622479841574878179623809039517021658833312235113812389622649391693390975740818706001412781863111294165930130105065903803544322996791962441706401090836186784677272171073491566559864868887749146554262567862311584259548127951321559583431486564336108128093755951719819065759848664041624152050784)) (readWits 16 (nat_lit 55707442477962376035546469849074808282425013668807150960295388792120389889004152326346660769464092448766590214582273029840957100094739227382066218015904072712523816825094953336228950460843815817267324918601932786583222943168330598601387401962488104077459740116819934416869698550680225479945475)) (.split 4 (.cover [(2,32),(2,136),(1,68),(1,64)]) (.split 7 (.cover [(2,64),(2,256),(1,544),(1,32)]) (.split 5 (.cover [(2,264),(1,68),(1,64)]) (.split 6 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,16384),(2,69632),(1,34816),(1,32768)]) (.split 16 (.cover [(2,32768),(2,131072),(1,278528),(1,16384)]) (.split 14 (.cover [(2,135168),(1,34816),(1,32768)]) (.split 15 .triv (.split 17 .triv (.split 12 .triv (.split 22 (.cover [(2,8388608),(2,35651584),(1,17825792),(1,16777216)]) (.split 25 (.cover [(2,16777216),(2,67108864),(1,8388609),(1,8388608)]) (.split 23 (.cover [(2,69206016),(1,17825792),(1,16777216)]) (.split 24 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 311933389028021826303612677213852673519576776681496174284035868791991661806166130203490257861243211240030879664946885690768685915960918415135213769818619142317155813375680887420178506367973064034181083761117235319)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269424430599711897003115802736176174268234756580134461125066494151659215746967083877365797800479228179479970212997247802737039957812497093659536863309213313112493702465381670264129702520772220988546629026878903153287521099581815)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279543221978910563152039932682526530188158034844588156042148820704928227850238340939868928321517109405893840285144306453959865173808682920497326000321311654418889536093004455027992281949013879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 25170070127708130026066125209441891105076180658295630583525554941306007261958490132682067442981584574286145237415168235225836620655578194431373296226230404471))) (.split 26 (pinCover (nat_lit 4068207950401834747914367836469366317767283129281752542333437478867802784345024479755074594608539163767814199267459400567)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 4068221739841426993482267771557473610580378578884408055412436832300500449238225727828760861535212603768898235421210248055)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477960184556425167470267523281698386792038246077630615535484478799432783620954412157776276071548863449179320480298368553321402296043870101730812091565831947895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933389028021826303612687270153860515836808778851972292196101555934933354286664555335088442000896675007284917491404644194391560219822055859635562921976528022822507861303537506894165866766636908989434424721672311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50086965108008849651789678194353500308228992630153067683482204953120203063867833776457806146658493187714849176356360098223001681614280873990704530561027889290554872089076106871))) (.split 26 (pinCover (nat_lit 57914322394324100230964707337333190406905906826529146828621390970813361130043084238442152040006657325260379330508233469661764807863766502462417648703385982195535679486140417655)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477960184556425167470264303152195137685896582254561864216695819702169736807828697558718264810997575419923655194778740659552732391449854317656357318141609051767)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477960184556425167470267523281698386792038246077630615535484478799432783620954412157776276071548863449179320480298368553321402296043870101730812091565831947895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933389028021826303612687270153860515836808778851972292196101555934933354286664555335088442000876974304800170846849157844195004801952517863565291941956044996672570532116659139900801148142469070427154015022483575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477960184556425167470267523281698386792038275780343828480654366553149177472349441138136674149547130966017595575719443049208310880710357577422490872544926172791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269583981924484050868553527931782069242439697315587225385059968794743356268809794203099059878533174194616653694848359059479207119599993681325131846349258069424769728047465188363506933565498364264159375054884374647))) (.split 26 (pinCover (nat_lit 58656192419658171697698012014205452820881947754576182784349826236436838082784154326250297576207116391634177125040238585471680892896088849800379137581891935569311779909295015543)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754316796594717285134158386966390894407919279264268894530966440116975361193171625799317167813533857680243020087001832367393416804578208449911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895598130796248344645115044986561333214545138022581672952293080919606526407804522253047361289881050292539341196811556243204149214434827044215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933582788345956888724516723464820167069090733232171536836959621446474743859145577154275435719009491638446535371177238080904980477366789809365193151106573506816431096340847344848845419157239652664638523094141047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 9380680658744525582766903378696178690898056438868467538005443560503482206705294809537883413502651168011715986807632703681306804822531769463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461796062491625847320084187493617398051172242756890948723823483834949522874368092094095341975538466686004173527733827082589705751209837943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 133827047478477036740348954718553910223352640335207727143835817657784593232885991460341073452099463372366844184284878010371951211857742241227721250885170542035739661635520266415933762186175907703))) (.split 26 (pinCover (nat_lit 307925354733795576204446859546663709321244569376164495998446544661714302425299181282716749527956965972275558654447951518915239995762948731425825866019675170430153119059394130054928034452242794980447999203490728055)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269871211488571392158952445736321819678463446304096241914554923596976773341944579126872841165368272849342250267298934976005584569756799267320136713164927054652382420140932019902730219492488366605530070272884066562940391087737207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340344167461687041188356365267873543835725873480630010303575096109455901278215319652471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279543221978910571190021618546069929368321595519399086283356891899521498837911975910208571735363914420580856482588237893665017720380637794204690971221748881560953937557128698280925831128024951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279617327549841366949770234194574153088510223553638295696348326480946871465366454204950262148220803270828328653253747765056584010266467410613512402251525966764907074138500712583823784526808951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115528322958242895441737083159803056110729365809910720102101000457600763268110335222064878200773354389127028609232850017707986686477317925025253994322755991787136672611333190940586138766349698935))) (.split 26 (pinCover (nat_lit 4068208104318269995163076092662256189550063892401859750137996845411531185651407358691168153888980420910400689871381922679)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 4068221739841426993482273751773618918689899424956227129113916870182528343648577915374268210963987096186053393092956455799)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477961022557207470944680550837999796910654022726340660552426308355942123137831814396668086168705272678791614221160156318572862183041300756773798560283459389047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279578031169545804409196700703541623834708288709427629140318947375601032126128205792615761778102021630427102602241055643277048503248762095555393881198135310161678462334080762985625486838990711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4068221739841426993482879390820016599198167321273330266946658498278254644051928931877175090395643791956636826837287764855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477961022557207470944680550837999796910654052429053873497596196109658516989226843377028484246703540195629889316581230814459770767707788232465477341262553613943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 9380680658744525582766903378696178690898056438868467538005443560503482206705294809537883413502651168011715986807632703681306804822531769463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991304733065330752467807145320818691340343930087904104690155746947354276025514774277161445740418815221408685056299557783671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 68951558 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 68951559 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71048711 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71048967 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180039 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180047 sub_14NNNYYYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_14NNNYYYNNNYYYPNNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180175 sub_14NNNYYYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 6 sub_14NNNYYYNNNYYYPNNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180239 sub_14NNNYYYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 5 sub_14NNNYYYNNNYYYPNNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180271 sub_14NNNYYYNNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 4 sub_14NNNYYYNNNYYYPNNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 71180287 sub_14NNNYYYNNNYYYPNNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYYYNNNYYYPNNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 87957503 sub_14NNNYYYNNNYYYPNNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYYYNNNYYYPNNNNNNY sub_14NNNYYYNNNYYYPNNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 96346111 sub_14NNNYYYNNNYYYPNNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYYYNNNYYYPNNNNNY sub_14NNNYYYNNNYYYPNNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 129900543 sub_14NNNYYYNNNYYYPNNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNNN : AttachEnum :=
  (.split 22 sub_14NNNYYYNNNYYYPNNNNY sub_14NNNYYYNNNYYYPNNNNN)

private theorem sub_14NNNYYYNNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134094847 sub_14NNNYYYNNNYYYPNNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNNN : AttachEnum :=
  (.split 15 sub_14NNNYYYNNNYYYPNNNY sub_14NNNYYYNNNYYYPNNNN)

private theorem sub_14NNNYYYNNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134127615 sub_14NNNYYYNNNYYYPNNN = true := by
  unfold sub_14NNNYYYNNNYYYPNNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNNN_ok_lit sub_14NNNYYYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPNN : AttachEnum :=
  (.split 14 sub_14NNNYYYNNNYYYPNNY sub_14NNNYYYNNNYYYPNNN)

private theorem sub_14NNNYYYNNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134143999 sub_14NNNYYYNNNYYYPNN = true := by
  unfold sub_14NNNYYYNNNYYYPNN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNNN_ok_lit sub_14NNNYYYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYPN : AttachEnum :=
  (.split 16 sub_14NNNYYYNNNYYYPNY sub_14NNNYYYNNNYYYPNN)

private theorem sub_14NNNYYYNNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134209535 sub_14NNNYYYNNNYYYPN = true := by
  unfold sub_14NNNYYYNNNYYYPN
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPNN_ok_lit sub_14NNNYYYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYYP : AttachEnum :=
  (.split 13 sub_14NNNYYYNNNYYYPY sub_14NNNYYYNNNYYYPN)

private theorem sub_14NNNYYYNNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYYNNNYYYTrie [1314311] 8 8 0 0 134217727 sub_14NNNYYYNNNYYYP = true := by
  unfold sub_14NNNYYYNNNYYYP
  exact sub_14NNNYYYNNNYYYJoin sub_14NNNYYYNNNYYYPN_ok_lit sub_14NNNYYYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYYYNNNYYYTrie) [] sub_14NNNYYYNNNYYYP))

private theorem sub_14NNNYYYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314311 8 0 sub_14NNNYYYNNNYYY = true := by
  exact sub_14NNNYYYNNNYYYPin sub_14NNNYYYNNNYYYP sub_14NNNYYYNNNYYYP_ok_lit

private noncomputable def sub_14NNNYYYNNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314310 7 0 sub_14NNNYYYNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNYY : AttachEnum :=
  (.split 0 sub_14NNNYYYNNNYYY sub_14NNNYYYNNNYYN)

private theorem sub_14NNNYYYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314310 7 1 sub_14NNNYYYNNNYY = true := by
  unfold sub_14NNNYYYNNNYY
  exact joinPieces sub_14NNNYYYNNNYYN_ok_lit sub_14NNNYYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNYN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNNYYYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314308 6 1 sub_14NNNYYYNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNNY : AttachEnum :=
  (.split 1 sub_14NNNYYYNNNYY sub_14NNNYYYNNNYN)

private theorem sub_14NNNYYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314308 6 3 sub_14NNNYYYNNNY = true := by
  unfold sub_14NNNYYYNNNY
  exact joinPieces sub_14NNNYYYNNNYN_ok_lit sub_14NNNYYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNNNN : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_14NNNYYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314304 5 3 sub_14NNNYYYNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYYNNN : AttachEnum :=
  (.split 2 sub_14NNNYYYNNNY sub_14NNNYYYNNNN)

private theorem sub_14NNNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314304 5 7 sub_14NNNYYYNNN = true := by
  unfold sub_14NNNYYYNNN
  exact joinPieces sub_14NNNYYYNNNN_ok_lit sub_14NNNYYYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYNN : AttachEnum :=
  (.split 3 sub_14NNNYYYNNY sub_14NNNYYYNNN)

private theorem sub_14NNNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314304 5 15 sub_14NNNYYYNN = true := by
  unfold sub_14NNNYYYNN
  exact joinPieces sub_14NNNYYYNNN_ok_lit sub_14NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYYN : AttachEnum :=
  (.split 4 sub_14NNNYYYNY sub_14NNNYYYNN)

private theorem sub_14NNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314304 5 31 sub_14NNNYYYN = true := by
  unfold sub_14NNNYYYN
  exact joinPieces sub_14NNNYYYNN_ok_lit sub_14NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYY : AttachEnum :=
  (.split 8 sub_14NNNYYYY sub_14NNNYYYN)

private theorem sub_14NNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314304 5 287 sub_14NNNYYY = true := by
  unfold sub_14NNNYYY
  exact joinPieces sub_14NNNYYYN_ok_lit sub_14NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYY : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314080 6 13 sub_14NNNYYNYY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160925808532723238393995690096276741206850240246710375)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.split 1 (.split 0 (pinCover (nat_lit 196160925808890928957509955694441080909234444498135679079)) (.skipNonCanon false 26)) (.skipNonCanon true 12)))

private theorem sub_14NNNYYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314056 6 7 sub_14NNNYYNYNY = true := by decide +kernel

private def sub_14NNNYYNYNNYYYTrie : Trie := ⟨12249099712702048497631969317584342030547886617747111807422860696338270252528456511177388869542774296286917855832430079961806200608118910743119622966125727042099978829071419792571195698108566067058238366527302455400072176498647150222683036764257639038074303635599278707113730403253892445729961086929481077736222978895966947042263223715402508297194605708942324694132455255737227925516831320799458863419711042475055582907134801048630265700236106783306143368944663007498071806163960954683688143885649177691152632⟩

private theorem sub_14NNNYYNYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314055 8 0 (.pin (.branch (some sub_14NNNYYNYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYYNYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYYNYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYYNYNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 8 1 1310772 sub_14NNNYYNYNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 16 1 655460 sub_14NNNYYNYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 32 1 327872 sub_14NNNYYNYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 64 1 33152 sub_14NNNYYNYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 128 1 1066240 sub_14NNNYYNYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 32768 1 8609792 sub_14NNNYYNYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 8388608 1 56623104 sub_14NNNYYNYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 8192 1 34625536 sub_14NNNYYNYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 16384 1 16846850 sub_14NNNYYNYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 65536 1 4588544 sub_14NNNYYNYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 16777216 1 104859648 sub_14NNNYYNYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 33554432 1 67109889 sub_14NNNYYNYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 4194304 1 3148032 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343636874950099878037389456748045925753573892431283184450602502226868523519150699594321357648728392634912960702365461916601656379693415241457057733531092035448689370113275620700492570022643575))) (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537527599745272010359353519210799240703994877503652054660053298483757045333988858206773572766580386749306941760698474204879017832092204307259702313095731021687)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517732160770360232242120229435477634098547757550505099084386573302955834769568212460290410444350482305087411300783540701659783236324743766471526707620547380053879)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537525976041212063387829031292946383411114559211981164575930620330678741142944657376637712699551440266835982074168656653055429164280720540103239472398220855159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500352074093302512162311041218635216814368855740574556481091927399049427593822739155888163598468755073016646879379837437730442210700737696182882940633101461778987272126106271156087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266296958808930332765705585105611884702171254599808580303223877420194087646240749044462953515852778075046383124610794348837579647905617004212037984279887077089525952182796062836822556571612423199184906351335835767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537527599745272010359353519210799240703994877503652054660053298483757045333867471249135226132929278327956594428233067257345735688418735730997146763165680469879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311869812204509070438727016837430471836903644659155500837254286047470806765765548438614607001139134933199595007896835997426024476509789798163151548022919761956601445049354692830759956699895202416496825109855799415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 131072 1 790023 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265639441821234384390220787035974276931537096256592692171743445644505054261809050659820527021078000848843727951023201576036385236566003880604321519599181490899276172793855448669746368786623978446048817607095814263))) (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737001407927229305117955479224853774380101474296886122479361057616315239312001897947471541271095513905633895776912773835008489947244273444521591)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 133541335426300308236584746831506125725268868751838567757169205266631802617491625010868720036399331765067478543098559318572473778625863093085573040557719364339314730791187667813063337327216166775)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737002893517092074613730353849739934555927139953213165042343789921008189775275266713451801621063840051429198673044359655587304682379313270687351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 710027526572569371400288514597476426049934093719468437107822801509968869989103832110882166646961429696214617455262999259882556533248233425679030961126641952534337392462855945034008607976511410880782230422613928800293933696219810167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135251971237962062946274293713995579538168789513663361372006775138709584209953439955623631794861829042658851112030421055745811576201196251298724660459826947880906753629283094893425157680212936567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737002893517092074613730353849739934555927139953213165042343789921008189775275266713451801621063840051429198673044359655587304682379313270687351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737002893517092074613730353849739934555927139953213165042343789921008189775275266713451801621063840051429198673044359655587304682379313270687351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 4096 1 69996035 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50001922579269824629983213790489005497643636547175861031705383477355269547330803515387606772055549396693182971327623783433169091227558789631048314539288733527998257500542600823))) (.split 20 (pinCover (nat_lit 10916148159020261972150156144055552918243737781018635575115224648024458180080193091096071959576891388330992664101679271158821581092523410551)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50001922579269824629983266420722112961824919731501983116331456015013053934895069618500366999476774454706841953514201449106025140520313182547527539442127473395926505872778462839)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 307915930047600906337486082901982436820866120054540863578914321682392043990699271811160271833166297359941313046870131759930266976662758941659236239821456558461131134796186803068942287574974339683770649721185634423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 115296583626653681882734405596960678958597339851246530900651181616100765181884463283618519477771960907834621774034311811331479374476374836979799670130594117154526387046468083201216543205879777143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 308594629335214618376226856166423635855985673622171498056752401758880133981482385020036381603122094604413321519189691912839537731282979823129674837954234593728225147377337077606709258385393034501206270128487008375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 50001922579269824629983266420722112961824919731501983116331456015013053934895069618500366999476774454706841953514201449106025140520313182547527539442127473395926505872778462839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 50001924466279830089039018998349390902408555473859359386108802469568048893371866575091090564910178903927290625734148458316002124134394030412679019240854253609432064746148988535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 2097152 1 1574663 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265186750533712639789403852956783576655612939474022058177601970210634819607834142050309268489929459316104168207206741106762472015472017657883270823044175886430140012274876520441273758344153206578149654213900306551))) (.split 20 (pinCover (nat_lit 135279538870830081159093871283069838196556623907798303899989141308499343587666039404454900500470671552486476259442533572212949752673972385589676416516850898348617389298996453024077632039776421751)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571438184602616199306240239568671737414897214314006579194612264871834611490641362238840908918292141544751317711120600789463626139514433993253471263177458499809776545552009947754157764849758673637239826625463961323895)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012441223553896166627434054273115470233759050731649911608488837097351243056694210454916375483300128392626635153811450852520232707155859058764414630820004960660431672158572896702372956619145621997687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012441223232595922908772766797020255620387308938413806088110869860157899423400485795410749987584034222326013832701566545068184131987428662057156465981550372832543439869355118232121354397634924841079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 710029599218078169874605355438623638325942783875173759935583436258389609502791574062457150968807753608745041575202972277015131682314983746783482807936115699358004618717442663320177331096361916558448477672533597699573295309095373175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012441223553896166627434054273115470233759050731649911608488837097351243056694210454916375483300128392626635153811450852520232707155859058764631871041984118720730458768863685013866149298329053497463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012441223553896166627434054273115470233759050731649911608488837097351243056694210454916375483300128392626635153811450852520232707155859058764631871041984118720730458768863685013866149298329053497463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 67108864 1 1838595 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 266955127779208329867192803647339099746046117419988833139731844597542188841539523435997119690464759372935764827432078176434708535245404751715979027637068201050091216892080628568577988596117806953690817371963394167)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582048051406113020821600227968272253708020233054584232599189170966044238758030926295650267502274865208040500378686728769577953194186923640695))) (.split 20 (pinCover (nat_lit 617072746112953868181852528582992664263708748490122213084242027041636104896755003738117634510767367230840877380247423117852738317668407226707051313040118906400273574081940797799659209454052418208499620227587942103774411258208455031)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050961600223970028876841471799930288675359938938547056266469901412051864555599080304210259411512112941671400501753858766944885462975711095))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583696518090147262889952532738303199634794662531987950889866926071695889435660585610412038045441003128747334135121961124265487490918385783)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786418159740889861257250799482836363401132268333028502871183178385953104053592976054317778228631994915568846872482219895)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050961600223970028876841159316945480285753635331595731058021060967986002108007003216317333164972485342559563882747327679929872251899414391))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583695797553441244235692570904272993274942613579050604284009492090261176030401244260430882400155458085395702903035960717690400284433451127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786417847257905052867644495875885038192683427888962640423591101298060177807053348455205941609625463828553833661405923191)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786417847257905052867644495875885038192683427888962640423591101298060177807053348455205941609625463828553833661405923191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115773331797745242360133875930407838334082575568163092465669747565140279434655279800170243075942248451427286580049529500542680944049643307447880893543616896533999370382211844313028119297398998903))) (.split 20 (pinCover (nat_lit 1433360757653846762573391927136987183134189007849315719037940137887334058813972746525534901367908361499229566268249247465045665973001406857055446705352203934738953523491750450475732708741227656836474726934783794066243820893447769142692883258831538807)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115773331797745242360133875930407838334082575568163092465669747565140279434655279800170243075942248451427286580049529500542680944049643307447880893543616896533999370382211844313028119297398998903)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773331797745242360133875930407838334082575568163092465669747565140279434655279800170243075942248451427286580049529500542680944049643307447880893543616896533999370382211844313028119297398998903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773331797745242360133875930407838334082575568163092465669747565140279434655279800170243075942248315909394182445173639361794631238942387176843068129875950463483696183287114957527067034521765751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21667281137219881773156552833119373859606467045974091588501841584349857060251812838479736245710575045940515809944083600989460904873137715527224951203221800311))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046227038118131450898455658421306110997618687578114894495604445652464926802735005636368996836757214390723021539195087632097160871705847241995941700916154302313410021496457335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1412384997947855867585707666487529259321856782952989722765985832094334817105147587128306181361085351166932225474798081733570906542352011754179965223765185832937470036556619219699228990374919526086518733064372628569660484765922181332689291864628595319)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50085013939663204988463419896495112570327140247197342041094513393184218599024981667974619539092402952188281603581117197886633630256638070847212229764483950405749818421819803255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621138961507715002870737823286973801581455363288023979097474052759063949324637835678887190202350740862059201769761925878915076948402910690711918781407600451898324706053765657460105780466796894098861436553011580650671324529690999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1412384997947855867585707666487529259322514299940685671123132072153257925900419667957682471490757765466489157843431276361869504929982858347874648500807171498822504003176051329347731825241305457747795918113723201139617855025941109304623653545235778167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459387845401518347752173491537012848983088523413832110716430317847948130867232372699989536812159838767714768141084396605159820507458288268208802381345174840355214851128507623343991))) (.split 20 (pinCover (nat_lit 266954475796626281102802272379452126013036150695454091342660288430144561070840359683838098618914787113966264675486097575915328574756495760990592491268260161982256810545416611093661224106276680216330063846824740983)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57788882720145516639708774038976998845456574479780172529902333732862927422283545314413322719392888890375855657347659815884543661299155953363959432746340622579223830752266290807)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585379299861555576041590956951340880897050529788425050514313364837933344273325275271319768895954019212038834564264566478402093265798572264188480196610098618877542483411533551123807622168022146859399928190404727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620103504642510819825310574579384473771701904266348042617130620435957051094077654163737480365845255044747104516871688714426840633270518018519517406115632444394049759612767261845027575167398114490472940499863688001057339160346495351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773049045372490368535231706452178458128223368470947291498354986043726604891122656873164913814314281212060927651076871396051678234371762438722340989023004536073616660301066325875597703115769719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614038980844439024067022210420691301094455712385126644831290696192394482852178425014655147820127629281304497300213604856026195317647673419123318088554682859709493597807815153097127248500743800329617939260591763590989981445382080887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050961600223970028876841471799930288675355601257842761801121912693655400118467912019001040017532518339109421687379092319656044887136077687))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583696518090147262889952532738303199634794662531987950889866926071695889435660585610412038045441003128248873637631072701390595049487599735)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786418159740889861257246461802132068935784279614632038434052010100743884659613381451755799414257228468280006296642586487)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786418159740889861257246461802132068935784279614632038434052010100743884659613381451755799414257228468280006296642586487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786417847257905052867640158195180743727335439170566175986459933012850958413073753852643962795250697381264993085566289783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115773331797745242360133875930407838334082575568163092465669747565140279434655279800170243075942248451427286580049529500542680944049643307447880893543616896533999370382211844313028119297398998903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582051325374487838679786418159740889861257246461802132068935784279614632038434052010100743884659613381451755799414257228468280006296642586487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612568912545099348294554426802606441534463825532106381798957995460713331166866689643802083753320761519798607876402881313741470503629835055000997469014007109348193684526707615705303596503176892909338377962766241451999820380996438391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985628998460349009170840872346069882680613141715566561549001502329211743683498494599891452807685469801985122276346848902244147367536181184375))) (.split 20 (pinCover (nat_lit 266965401638905307475238547264436622597763122203450799726143026907518902444662102138422556578061930465765683361718527167274369064510048087960823922072818222591282680046658310643669174078275910295421052766930339959)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046719549717551656370514492602714931993285398486898463488083850105939931153898844614412028416730269240746633879776978215906272678108926704242012028120761040439159)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985629362234612877821750449034010842253195032576110850856258113740235007712638809511182258017961148648023042991004572680786345219471403190135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985629362234612877821750448721527857444805426272503899531049664899790941850191217434094365091714609020423931154385566149699330206260326893431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115777787374146552115700201130066910536636113833057311447108161867346843812232049979900921164318062693359158447973840691431592764084473197032228411950689634065276846673881482410334098549856339831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985629362234612877821750449034010842253195032576110850856258113740235007712638809511182258017961148648023042991004572680786345219471403190135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268926394549025119222884545384550454757719240710061577656969261245349791994245649251357671831987206840819979053614770513841895723910549968153709334671815183696079488290390584407723907662545208661438139414986360951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187038113884902066555289270068994693182484806894357391640490320975723857150292248292842468505240541301909880164674740302733501453117176268050193250837467003915049002680840252931204375971703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 1838855 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 68947719 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 71044871 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 12 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 71048967 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 71180039 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNNYYNYNNYYYPNNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 75374343 sub_14NNNYYNYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYYNYNNYYYPNNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 108928775 sub_14NNNYYNYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYYNYNNYYYPNNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 125705991 sub_14NNNYYNYNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 16 sub_14NNNYYNYNNYYYPNNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 125771527 sub_14NNNYYNYNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 14 sub_14NNNYYNYNNYYYPNNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 125787911 sub_14NNNYYNYNNYYYPNNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_14NNNYYNYNNYYYPNNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 125796103 sub_14NNNYYNYNNYYYPNNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYYNYNNYYYPNNNNNNY sub_14NNNYYNYNNYYYPNNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134184711 sub_14NNNYYNYNNYYYPNNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNNN : AttachEnum :=
  (.split 15 sub_14NNNYYNYNNYYYPNNNNNY sub_14NNNYYNYNNYYYPNNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217479 sub_14NNNYYNYNNYYYPNNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_14NNNYYNYNNYYYPNNNNY sub_14NNNYYNYNNYYYPNNNNN)

private theorem sub_14NNNYYNYNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217607 sub_14NNNYYNYNNYYYPNNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNNN : AttachEnum :=
  (.split 6 sub_14NNNYYNYNNYYYPNNNY sub_14NNNYYNYNNYYYPNNNN)

private theorem sub_14NNNYYNYNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217671 sub_14NNNYYNYNNYYYPNNN = true := by
  unfold sub_14NNNYYNYNNYYYPNNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNNN_ok_lit sub_14NNNYYNYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPNN : AttachEnum :=
  (.split 5 sub_14NNNYYNYNNYYYPNNY sub_14NNNYYNYNNYYYPNNN)

private theorem sub_14NNNYYNYNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217703 sub_14NNNYYNYNNYYYPNN = true := by
  unfold sub_14NNNYYNYNNYYYPNN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNNN_ok_lit sub_14NNNYYNYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYPN : AttachEnum :=
  (.split 4 sub_14NNNYYNYNNYYYPNY sub_14NNNYYNYNNYYYPNN)

private theorem sub_14NNNYYNYNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217719 sub_14NNNYYNYNNYYYPN = true := by
  unfold sub_14NNNYYNYNNYYYPN
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPNN_ok_lit sub_14NNNYYNYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYYP : AttachEnum :=
  (.split 3 sub_14NNNYYNYNNYYYPY sub_14NNNYYNYNNYYYPN)

private theorem sub_14NNNYYNYNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNYNNYYYTrie [1314055] 8 8 0 0 134217727 sub_14NNNYYNYNNYYYP = true := by
  unfold sub_14NNNYYNYNNYYYP
  exact sub_14NNNYYNYNNYYYJoin sub_14NNNYYNYNNYYYPN_ok_lit sub_14NNNYYNYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYYNYNNYYYTrie) [] sub_14NNNYYNYNNYYYP))

private theorem sub_14NNNYYNYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314055 8 0 sub_14NNNYYNYNNYYY = true := by
  exact sub_14NNNYYNYNNYYYPin sub_14NNNYYNYNNYYYP sub_14NNNYYNYNNYYYP_ok_lit

private noncomputable def sub_14NNNYYNYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYNYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314054 7 0 sub_14NNNYYNYNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNYY : AttachEnum :=
  (.split 0 sub_14NNNYYNYNNYYY sub_14NNNYYNYNNYYN)

private theorem sub_14NNNYYNYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314054 7 1 sub_14NNNYYNYNNYY = true := by
  unfold sub_14NNNYYNYNNYY
  exact joinPieces sub_14NNNYYNYNNYYN_ok_lit sub_14NNNYYNYNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYNYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314052 6 1 sub_14NNNYYNYNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNNY : AttachEnum :=
  (.split 1 sub_14NNNYYNYNNYY sub_14NNNYYNYNNYN)

private theorem sub_14NNNYYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314052 6 3 sub_14NNNYYNYNNY = true := by
  unfold sub_14NNNYYNYNNY
  exact joinPieces sub_14NNNYYNYNNYN_ok_lit sub_14NNNYYNYNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYNNN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314048 5 3 sub_14NNNYYNYNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYNYNN : AttachEnum :=
  (.split 2 sub_14NNNYYNYNNY sub_14NNNYYNYNNN)

private theorem sub_14NNNYYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314048 5 7 sub_14NNNYYNYNN = true := by
  unfold sub_14NNNYYNYNN
  exact joinPieces sub_14NNNYYNYNNN_ok_lit sub_14NNNYYNYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNYN : AttachEnum :=
  (.split 3 sub_14NNNYYNYNY sub_14NNNYYNYNN)

private theorem sub_14NNNYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314048 5 15 sub_14NNNYYNYN = true := by
  unfold sub_14NNNYYNYN
  exact joinPieces sub_14NNNYYNYNN_ok_lit sub_14NNNYYNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNY : AttachEnum :=
  (.split 5 sub_14NNNYYNYY sub_14NNNYYNYN)

private theorem sub_14NNNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1314048 5 47 sub_14NNNYYNY = true := by
  unfold sub_14NNNYYNY
  exact joinPieces sub_14NNNYYNYN_ok_lit sub_14NNNYYNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNY : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313824 5 29 sub_14NNNYYNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313808 5 14 sub_14NNNYYNNNY = true := by decide +kernel

private def sub_14NNNYYNNNNYYYYTrie : Trie := ⟨12464523420731887174907712086928836982023385443933678138292198891835406324776448309896271827480265979706714507775357733578048939600895129628818830119992674460431068486482729376819934411343010327607896379492169261598333452986499961389882238158830550539943776831038683681930998451524825897668807206881925148232279490564167599289273974375909818628366126901015499265685292123770399710567383190479928541017793657518813441747227204062014538502017931692868357456235903185662111536050862020342446993933408935088480752⟩

private theorem sub_14NNNYYNNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313807 8 0 (.pin (.branch (some sub_14NNNYYNNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYYNNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYYNNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYYNNNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 64 1 16810416 sub_14NNNYYNNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 128 1 8405792 sub_14NNNYYNNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 32 1 33882136 sub_14NNNYYNNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 256 1 5506560 sub_14NNNYYNNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 16384 1 16887808 sub_14NNNYYNNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 32768 1 8593408 sub_14NNNYYNNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 8192 1 34609152 sub_14NNNYYNNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 65536 1 4588544 sub_14NNNYYNNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 8388608 1 56623104 sub_14NNNYYNNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 33554432 1 83886081 sub_14NNNYYNNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 16777216 1 71305216 sub_14NNNYYNNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 4194304 1 3147776 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21668120774722463183903464303376679271742283285876134829459533349061490903252782883856463742892398760466783360050310812342413029236837618755256856214054634871))) (.split 19 (pinCover (nat_lit 25169912200996316357053727596464201376155283571237703736761052372038577340217303455037575506109270944094909390467296566992774300055615921722304175227168753015)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 133826207796050536799317750865623310212912962008949379032061561631862595495136855057058377814860043363295636062619792898827807193476435315591479811427922096619869461758931254218298782329136547703)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266307904717341579797527501242821924286959813471032785630855618524898136157162995940947689277537504119175963510337562623060011962510963692409541739311538689421106872083958324744083223736132610325304318442391079031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49839619610454798037911141501135935661519283917597468065834772008005909840200315791395127562166387483991067567729495710353910190161683408124967085238946171706231933556939425399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115492643537841782164741119645065386895024937554445540292442503608468888041505799497639403418268599555030048974200167149135639681981688450797618582187863116076910349707048758947236101580755961719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114922338460636924646959108903687140455996981720806043920267306079951347844475355808721614533773040842214953935658294630766790705178491925325487175977626160207420408746847582985960111728115451767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115497099114243091920307444844724459097579365374438288847472783540132213248367841973740369067033510144276106779097273012445033213407917009150912876165785035459587915385247104669678947200452134775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 16 1 920590 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 25438068385255945193393724705972321766490060145597278818962714489150961815763047804574921047516131359440203239046933514502109755959407767576912645923017327991))) (.split 19 (pinCover (nat_lit 25438068385255945194865238089164023228273316468623791131010018592756352176034079317163480663106163363146950393090460563992461795697447050402209417417968321911)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 268268887594395281214057396151543488256209864177524949239073898736916421517800998884921955826653514933268255286305242411366537643754370651082568915186276437145982893014053447019452558828421152589726963575125182583)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25438068385255945194865238089164023228273316468623791131010018592756352176034079317163480663106163363146950393090460563992461795697447050402209417417968321911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 50455784995054587637405618616032622839194217822970435355352298833308079102656894650815957530018337584166106733568308255131164194250955897872270501892368236641144039350566127223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 719122826256554811068628180774654466513452674651725437903898234469241740718867769057469302891397860366325509554511058285256640072157579048703909562368661269911270305896609589159897286596823369421312087744464083784469663914189130103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25438068385255945194865238089164023228273316468623791131010018592756352176034049909139887748407779686894818956443547273037121608143728010608850523300060726647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25438068385255945194865238089164023228273316468623791131010018592756352176034079317163480663106163363146950393090460563992461795697447050402209417417968321911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 131072 1 790030 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25116333663180836104619751840260316916883953467455971521787163138543049545950163099591211056225968536836067912575410937013171036941172414332556546043116848503))) (.split 20 (pinCover (nat_lit 311933582788345956870769121082294749614311819758382476519366526207351872172309252347267193919282453937420451934982653715106588920616403492458345335239370725466017200421436226717826989983217356790838653141744945271)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58668147974636486955158968770117806130376339417597680288664010740101528948396878746003666669861994178952459004667211967938366528113114298067473543744160608154958502759536592503)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991314977589346759480968194775560514372277561739230641160250851261341192672392262799394029548984062189865907012184877107319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481080964180823610937890978164389544884195281348783798882730048684457448037547889440288418568096726623336766789294815259332025023941713954875004758376240449143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133541725247594204202606586206581856508994249000420659804950962092609967063243219239495900107602900876667337797125268977049049613670974816726758788742461029485964039405512758667957486084806477687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856271020345544843929660042267593678357470536741224122051877995601161656991314977589346759480968194775560514372277561739230641160250851261341192672392262799394029548984062189865907012184877107319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133541725247594204202606586206581856508994249000420659804950962092609967063243219239495900107602900876667337797125268977049049613670974816726758788742461029485964039405512758667957486084806477687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 67108864 1 1580039 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 9 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25170907297343807604744673730377835922475967556473189363559980735930552154388259838780766794334900853739791132963402374408177095638967720894083469289296299383))) (.split 20 (pinCover (nat_lit 116057931757442752581913649308907472849381665661569389180166389042557414121808715002316294255006028340265132967927007727601938165895582461443535227053395874293329177410333640017761094735778350967)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 308594425541824377476020100794812307912033932672467871532892987747882236434579349218363145803575261245364380350769439576064310603408303909906807611114797868000578218401799034257700745001227100083030669404647000183)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308594425541824377459102535340668295386359183665590633689020762320873411401538465138755452725059376042422188691825296572460131402127517058913807232124626343276828946237188965857247853177210673246013269358531381367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308594425541824377459102535340668295386359183665590633689020762320873411401538465138755452725059376042422188691825296572460131402127517058913807232124626343276828946237188965857247853177210673246013269358531381367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308594425541824377459102535340668295386359183665590633689020762320873411401538465138755452725059376042422188691825296572460131402127517058913807232124626343276828946237188965857247853177210673246013269358531381367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115296587977802511295450702283192856131727075430960601292454104169792516914448111529338708163820576910647305981484147839288864150398695967955947603101865568838412616628909950016139432847904671607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459395794498341529830734300765423955542754716826752099704801800217975586003804478773084935804759941018343131669211339261376714164121253703425397519788347083263654379902735768749943))) (.split 20 (pinCover (nat_lit 58040160627146173687205795881935840979400877341652269761749546569912418150377697478297241741152353786496744656946954507179201788083820383858216250308002735797243449609631827575)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57789005904407444947233194989950686336027019285577934549490749091607694272129403926324503898742260248692110155603148869979152213661079469086732560067359767484037430339719661175)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466481064830625427256886512133251457767171513564401043183257739733295654495327489932055633163703392602750283151348630579597031315294453740678877936297443880278861111188678624544631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466481064830625427256886512133251457767171514293762907731255564780579151747489620888181911517961963581535962438309121413348587232180975229274365720446290126646851061759000028252023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 133831587017039466481064830625427256886512133251457767171513564401043183257739733295654495327490547084363283203983786620630378600935092063400674112186381244437271691079973102042562907652596828023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115202187722948896891742012400646276571848393281863349708816642927043280167594888228039262269352418585703553857529245111228961688038522721128674041966826401327981378513494859848251125388865308535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115202187722948896891742012400646276571848393281863349708816642927043280167594888228039262269352418585703553857529245111228961688038522721128674041966826401327981378513494860287218282072794793847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 2097152 1 1580551 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 115772779218840323814882802685341089341690636544559825776635681167381011808110927481125250756365639531135059220274465368345157823217721680264793208971429195179521523891128701370765874191078000503)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296336631307436142618954375998084456092783299361139638615770161620629111739937593201198950531808103821668023669913368823861662286521855057670690572715720171830297718196917629283077042214350408005867205455513719))) (.split 20 (pinCover (nat_lit 266953853619003384481141182379282200160783101493065890532677133974394754843487569872140802689868323263624617662614155165590434541937383988766172591031067592307160523493582142809200590387529801712087049293740902519)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296336631307436123709789781756662607017329118646692858472572453520751737383829731465342542771193780666876244793716411124809193361381321955619972395808085599955456047831297747037781410978375038268589631063722103))) (.split 20 (pinCover (nat_lit 266953853619003384481141182379282200160783101493065890532677177487473812150404693524033530441117991205940565649135555992311237788590935414967384574500302690165937025319309041586736724190973915322432881098372417655)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619511306051832405401785253971002295119642879780152968332627070723343318082033588280433925353922081914475062894918464496615260482576935630734190280917105656717352019077967604893576521939159159)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1415874183301192236358889960939211801966578228342170252462480532174247358178366781813767625507764363018175395287395378564663420512386675066845974942043671360381775517977444894565710002770493365489094856865175078697082986073270273834614877389317999223))) (.split 20 (pinCover (nat_lit 266953853619003384481141182379282200160783101493065890532677133974394754843487569872140802689868323263624617662614155165590434541937383988766172591031067592307160523493582142809200590387529801712087049293740902519)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619511306051832405401785253971002295119589699969456718122244067753199169789698138499287659064566439789416133162632711310803178890251914796422029104657660144750471590836677938359816069241112695)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436123709789781756662607017329118646692861899060230429235608529738513512347958556507462804556949209439853191753379196131644620093455000025212321875987599602861185302409734927944938339248681305245815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265638819643611487766278397184231125059826764956917549463637384944353173514403876134670975396050669359723128504472366698415873692767737263820825132857856887807051029012710563240107998650251375846083464953444960375))) (.split 20 (pinCover (nat_lit 266953853619003384481141182379282200160782977011274034309649093631867872558555871034317423016341059764416042550093705358641959053326753909418684606524429245730335074822108791602071013285651628160892007882531276919)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614037546200516778692779213877690393754018969236328325111111099792825508102676517720295960797167976997206735280316289358232053548622715212162893940046450705011708969973899942694663475865738248218707801371857131799541306150698879351)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638819643611487766278397184231125059826764956917549467063911401049817186027512440813455175244250949140575535524055723831499693654343515761000959151721884680037080045545847589822840017954272403929438413725370487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638819643611487766278397184231125059826764956917549463637384944353173512915631264751048367677159833845448982090759245711600294462020399888017094584938702370207803236135037627055064050867690379592880455659030647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202474141635466304667787091753130185451139171803680135068383843752213378483229940928329922465946782055142390078262296611760037993932869107512822262090629920318494921233312343774173053056976759))) (.split 20 (pinCover (nat_lit 266953853619003384481141182379282200160783101493065890532677133974394754843487569872140802689868323263624617662614155165590434541937354580742579676332683916055029086846668851853860402833810761918728155175833307255)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619511306051832405401785253971002295119642879780152968333327602346750365688535799049314599903288597643642632881847953688775342275399583117081693023521824242394854886016868909596898017304119415)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436123709789781756662607017329118646692858472572453520751737383829731465342542771193780666876244793716411124809193361381321955619972395808085587695538488956581469064387790918408773184739579686553719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202474141635466304667787091753130185451085991992983884857300309158662182584392280378302981627224624200915890359047054233787874502238774609401598402282436942952135246138292714214374007996680055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638819643611487766278397184231125059826764956917549463637384944353173514403876134670975396050672288705662068275703027553710497992621618375940321320075320522018966876789309620940262338933546146902832476741175415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115206929718036776060232179993166612314914089513455709125935676255974324079040362827127676673558549192512087286076539434139701512396499492540489435079953944705208284428652861222028670447323711351))) (.split 20 (pinCover (nat_lit 266964127478700362089186925996379723012499864746618178717484127655404887571565953128812626650077847552057792072620506677890474943065023969359623281286411796063162130821233415860818851795014827365258027462870173815)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266306610491004413750660799346748045501556087904355398423554325709470867863187440984410349232306150310192185491134502240830009854309907979789402253842274453871118420525482776045736049715439891178471711820272896119)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266306610491004413731755533398854185458734092372198981043279566134530884465462235351797751857943171713694256406877448915867190306981562483844748005032965722580826098049048605262458081851623212632299047348506462327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776060232179993166612314914036333645012875724592721380772883141525166577649732719827034657860786357324191761729348904805398042378211220145751727841924753557841592468871402263414647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49963041394272118151736820204646820850888568496266355722223790078051131634906737430330572686503258087393688726945003383391155733095982216301630703086147619899880205305642026615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187106165940238659381659252897926565432222409370563384576092948823669193024178602717795223122615905498351582378657222667328456913532182077329526941784796248106843713252563912316802668955511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202474141635466304667787091753130185451139171803680135068383843752213378483229940928329922465946782055142390078262296611760037993932869119772739820965346198291888541293278608858023104434145143))) (.split 20 (pinCover (nat_lit 265638819643611487766278397184231125052882445267764259571608609291305823275317862150385335536364866862908419412092236745767493067091799531640631170380641290849980488511289407189706634823652383116892569983747360887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487626680237895055807380721433981575115469027880018370601159316824962356650408124819710744799259267363924336488587827948206565950235663998136245523470571441196277439743502112425085579623925623)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436123709789781756662607016964964442289204140159434689224678903063297642075270086226429284153227814601683535328652420624848391318732292554506807745483750804413978497111979695092508583057535551932535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202474141635466304667787091753130185451085991992983884857300309158662182584392280378302981627224624200915890359047054233787874502238774621661515961157153220925528866198258979298224059373848439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638819643611487766278397184231125059826764956917549463637384944353173514403876134670975396050640161845583524617348112138560485418227677055020720545303818595921301240691478914086595610109495949130781609997371511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202474141635466304667787091753130185451139171803680135068383843752213378483229940928329922465946782055142390078262296611760037993932869107512822262090629920318494921233312343774173053056976759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776060232179993166612314914089513455709125935676255974324079040362827127676673558549192512087286076539434139701512396499492540489435079953944705208284428652861222028670447323711351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 512 1 1838095 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 614040715560671485168583256560621068026064143738978585163886711553855424784444913966047688942676603120518849868555474764265737314793380665465667348805613810148989361113219914834570181290069652215128218404148650773290775435173431671)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 49961367609026255607982750849391819745165729782268036702870182243039809213875938280578955414785444335243247273048551718306484417240605427659016698542843080347651269805211715191))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453378711983785502902261053704791635350697554488022388301169349419994801691103824542548346939447609661115267415082260368892656459347658871)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595356920874227663543567773955616510936053702352834225319165693577353979548996719166698848656835829247033186549656181893570657038424000782142491761929511030625510332530282238276273987399811088749766992540909654413041988657145508531585788018363343489793635968299816599986476677931513261116297773264797231614383051345205031446038077129225173178782317720828553949949988724886169582171338753859947418548405095793139967117126893863932776912445680715712738839686057517300574817303630212152834298924686335417779476463860487784799366343377096127325370755308876171361828764763588250598468071225220808980896555386799769477988465146057939677614990077280435249749796020671485487165187129557542433209180994150285972348531412647194458305444400993791164627393897164786511347547005271583756981718561788795541547849412894835340851796423561824124731798950512060729752057816386010114953762879199963311173006095367762747810871251214752135560201156132894109480235250352688767309020434812601860285923456570098809609687845032544336758719834894805744847284663639901185716268925543873749529506693629570226588960)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 20 (.pin (.leafWt 132903920 1 1 9 128 none none (readWits 58 (nat_lit 443214283314247923862145321973812192025576733074322287186781102702597196562088487132788828562463449893801801638631760755603757803903185286160150964052830216831635965305521941913955487908315531540950504680039464225776518459543686013330389099391141349988580156693734829488713013005274976415777443755866806991433737267304435863918975500771455143402699526768557220737087433383243614506298378232272646687263757037459180037125642253796448383710286587376793832532057262238634335080983284513696429417762324100052432010996675261245471353225197717461706080828174899113608251724121257054734607894644047810906494213876458637426268412635456041486981910598910155917352177249634957344051936503373025931681921945557614202324244306717646494567468207468567976667497449503796623690489286726410484153028652530353870885741010932514195798381472513738724825481026410781678614283905784450985040162467842327749982376779155662542534657097306669682046014685494513079744344157904512571351444827947111072645130224002263316720647993728185941014357656172402098247833146306442664093839695006928160)) (readWits 37 (nat_lit 2319193515127244563162657381633269785783496090542418899759507333450829150579321131689238995426867169870265089184128696741865896794914386783123125155931749478953761522841420362597759677369733048523887512813483037704799370144864684960973536162703226481031516453001156034766513216925473344737015685308435254592713329806633103708005058036418665232653724875098078074247207094845528895898124042208483835033090205334536419465221257357122723846133400589930891045045287649779151487151430072868135135644797788241957174723770585520774271560765166119429773285706865978410318842094559575506860799004712217123768451896201076136142966583206867868692417310469973359763046752266109001605539466532)) (.split 6 (.cover [(2,288),(2,144)]) (.split 7 .triv (.split 5 .triv (.split 8 .triv (.split 4 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 25 .triv (.split 24 .triv (.split 22 .triv (.split 26 .triv (.split 21 .triv (.split 9 .triv .triv)))))))))))))))))))) (.done 7 .triv))) (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595356920961539341672841336100843746458123863874027431788974897474766076634697672183131020982007758022144135525638566362467514365409140129375197280169261608282572935917085973264318268913022513970304703575346177743126376883721350833838255038963475121939108478565894980130442708612021343743438979698520430343113033327650077207826976879483762893473012550043701850591540312153032937499041277199664343342974940467076124515649498369945754186841864559013322388982403455123832108929748345959365949422842587542327072216440719014355712778773709086792633933816863241890224241297578416403128165352023343907945269475613460582395127013131021272376387137585349217597829289384286815048342725389464367480605717797798931297438708013987680920571710511930585216919075362800417787587054489912348947155761321674654251444088660414904060890533155858801613626360674369027073154404779596481890586355177835646116588555437159409885051894193979047980009437490234644754315186459010261049849733031593488180687750995057089255572786637840432311568893255010571749124741477452452320444625028504697103683786206334384868640)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628832925040822685647467833894351454384324343182184904444649900921650514388939335331693036323305604556970203270546755578524990850542023538106373023801344726972595642820463184275752645935826807))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453378711983785502902253930368466335029804276626398958864813220714532207257466009793704455448303747255115699710891947223995407694630488183)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882747860687597389209957488348066550210328243863249757516803688622344182735790155769629330057987065038305917558250276471)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 59 (nat_lit 1021982556763816137114561367173265861112038026972213500505502745049004416166593643609160596647409950389585205939893820770206142214415945736021001376083165224170175860534591930321955531998911581163581836710572142985343011530942053013851620735922669769958743171161861830946320390380538820619262880763394873909159803149709009756631984809031392884987374841266993965975445225510678379928500522236703110550755910980847283251292003795703353824627024325829110645704986981152916388186525020203801705136458220803870246309742183151564277257659106939594407314471340976409460971244044198593547505620268645705874903363422782372806549365865257339785348883097441354093348229037530254298094250677643756227042296238161997607890444655759157323954972276204197264545193701837641280531422872246452478725704181899250125807989511061742338412079810646165471981157427308430754092406022386290986619580582646024852909067818327606992489263353464781304207225843574295974481509727963176556835498320133905551197178367574684118596454912139102422206389549418783603572284474516169442584153767513141097936202742497807648)) [(4,9,20139480327715)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 12 .triv (.split 17 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628832925040822686265673425077986438574646329780898242615394875086954392581530428641370277275159437036094861672191621523521941224639250725597466713021635788157041847148637280626725043616941943))) (.split 20 (pinCover (nat_lit 269585185696148600826189538982724835318600054131264599559657732667217310471453378711983785502902253930368466335030420041639098033724503660565763898453003820706790084254640042843620698991214647507556714733755172983)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21720920552541237739169274958176841716973475380176006536996731284671202783815936633741581635298293000810817731570701933835178446130703955671332155584684361079)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952182993485116301241583082674077587588653457423649838356408639226564880798553912341775580558695684808129157547186848459721446952602522022425334974601167450801806842726336172375207966209456682117921452903271137142652519677588927550111417082484396851021310627415572192964202195442537413335533374125995013392826864672007398185908824537088531834744656996873144028128153546690889062116110266918660455310059513817670226020350642111171368127835103602735498219265180964088254028051688534036499685626200871067704292304043359263431038317205068754944788530857929355721903502828955417128426404198600305820236569444841145884523404963038998299704384231587546186734012381110774262314547310470522114038667894837814875970103939971730786588705461811151549111640385053943299878784823198922101480081060200794145682178160492151941248007924165852594535622163625065160727019274103535805928712624226724862794412392461351264328660637873702114599316420802737719518651200767565832596174145594742225411179084750391575961180343055829108842508481860148190701934456007425860535331316654730462629152)) [(4,9,20141859022371)] (.split 6 (.cover [(2,288),(2,144)]) (.split 7 .triv (.split 8 .triv (.split 5 .triv (.split 9 .triv (.split 4 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 25 .triv (.split 24 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929899541570104204849277633200122988483755259232709898543640609160544095792310680666088799579396957183766744480413835560578023053890893455165303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927779072957278237295962907759444465740952356590883257420032079724158686332434463450349611962821393864352507068771708610937415155068891445829837345103976969176812106641082233737536542450358050619450548996343927))) (.split 20 (pinCover (nat_lit 621621115825039773172264638262067940976346752273378869906853874099087253359388271353554066310105203261505426797923079439163777688071616560181359819388957003416198213574919583586965141907013972007505361306544593530379892216148527479)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107641763438834461040037486131197212366206496753280215154821926325063551109550223287249725920181406465994279404490160697861688616353269950463495080016907758707667549129223738296183)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952182993485116301241583082674077587588653457423649838356408639226564880798553912341775580558695684808129157547186848459721446952602522022425334974601167450801806842726336172375207966209456682117921452903271137265312565570394919653075183594421493448729714888238710119752391214178816007260560294965715445774482327900942229012361595694684087311857231946666917135376882845219665538327703703037385704656956331444106941052071038085248725581807536256562308340295493528186401896585741459933938972853691628635642717714212600910101815039774461298344872386934334539546970328200877592463938900714505734632475913955471910379581765823583633615910773433678763084767511293844574319284099036856758359432416055415965388584935337178206355621139569825249037844258856631040507977286744727830400645806933299517326116228001043379765971700162487918995712596343478622633524341275892873864420412453146804199241071970549954729507507364164457903356261115118973764041012154381406920691423268124446745865709484178530572433597138307833160507578758447648485088688480280475834375241277278070913895712)) [(4,9,20141859022371)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621370308261229832378451657801880929885527673562139636300944430976232506304929379585615222385782549928969742956067592113439512881005048171646561785267546589490635762859587943310193442439562887918859641840676097251245991941114231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621370308261229832378451657801880929885527673562139636300944430976232506304929379585615222385782549928969742956067592113439512881005048171646561785267546589490635762859587943310193442439562887918859641840676097251245991941114231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628832925040822685647467833894351454384324343182184904444649900921650514388939335331693036323305604556970203270546755578524990850542023538106373023801344726972595642820463184275752645935826807))) (.split 20 (pinCover (nat_lit 265640194134477536469894719815971528973866736297850058910905604478286404604070528706787410123198867157311019588730207756869814636554960489646042410812916985816620539766470552190887683642395244211053590823771834487)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703358813448279432602422346971147882858063074778452125782559204840909824859823700620921863536687636164156503316100103815793018672803059071704873889547729642529979562195420791)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595356920961539341672841336100843746458123863874027431788974897474766076634697672183131020982007758022144135525638566362467514365409140129265455251139485736787338128040270218710335286497837876084577632895794638094939101647461461799607582201887865374370890554284758133232739564867248425639228857318137211916162308032562936284289151457319140276666268692180093111636361234135752080958416098307189330281591190157022109762662575026513679256749486079582312271130019047281260969582660233696860106360685485103381210368916622455060763939890686146593674165020797909778544681533107896913161230073465020450724777522660140889517981891441031761945579825103884339988602997307626418772350648603755518499579080198983899274634337989825393426946140951385156523136846034361752043661471050594051106717951573738356758317436618571708322729813695745576220342998289923696117094176671334450275912378785645785962673520045827744678855653923006410329753555050497023045562136331222847189012317894259881199325735125719122196651607832429387270182639622074047864621995862901089812092075605800495413252449868415118085408)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21989083500655794429278737377167499849657631224323374533584429446037263354168171141003649854534910965545978308562690910659182791865036444555784495120899376503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488222770631107649840682311123614668505333676998929901036703261261959542397921528863888859429417558275897093882313285192013949132133032000918153142658474471498786965824353483830072610589378423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913985463643251437264575824781922946544533116715791025902650629774762708825013900140778482009859370536441788587781197193109549644262110595367606401452886573132019365846918424110975405554927479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 3 2 1842188 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYY = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628832925040822685647469720904356913440076920809462845028285643279026784166285789886687994800102561147693768703951204798973663070489032748083356637882192592124075441547243397781311519306352503))) (.split 20 (pinCover (nat_lit 269585195729214711155884891803077077714201765430436610112446155402901041337871343836856518503898953840428787610298542550101295116684499534779021383872583408954677519304871534172824732336986448525213288074443753591)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1415881491348148646618695635162221959830021080184612959366614537900289947921958127766355633683763438962548545706290592141618077360973682255962807478863601764554884619373887331316499367034506690970146360122170270317429565222136525984431022084311812727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 60 (nat_lit 2356531421754459723661141708982155300328164647518456730862598011153065669378514521713776471065842571925589471835486592600215036075444041157982693451647171927961746459564058350977265725035855936088232482072031386992795337122486876210370199037977186644496056164500257144918903024736699048236250682399281035908119570717487149867664420994348827830036372210482624020660587187244134029376144369879347793130155774047441231959365990842368805677971267344366374595021988589669215394607786751604096555656973358302274554395681908030258989610003949119945669233763304926155222847831770585660725147848280627227604574955829714393129564702369629074323382951972174837002057726673550395921255134452991812909738719090536247878072785790232024243953789909434509519114092847713881937079867709180401378919759434667036698692032701172880263676321433660979439939832351853374143516634234208721430655385365034294539850875568644570688280128741250939874601306916602351431203719624527673874048321766069380136533087977468084469908984346947649973697169139911035828502049831389463669164695983690214838453563902669042233970778926661242144)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579693612711275461886150283881743037954174761829285389882747860687597389209957488348066550210328243863249757516803688622344182735790155769629330057987065038305917558250276471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938784505009340131334036507637299178468596057476243465112179875370695451818294394585156154639921563701359112502873841472025841289055030145074238892278134828458710829265963779959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621370308261229832378461690867991259580880493914382031902655730148243059093351296909207120566652777671264956446902401729482514258926073654347183091538937238280857011135555729990031281055020611559976736130993729068491900510013815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961367609026255607982750849391819745165729782268036702958137546587116711427485379831569064434208797732499815651318197742370031033383085550089202569234990781533307069827974775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 1 1 1842188 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 1 1 1842190 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116633288501442132441830066326491468568037596671432927233482687287309065093138663314840717028367761847493039757670474345510917161477460374526351150949603622013518192591544863783203168222737139575))) (.split 20 (pinCover (nat_lit 269583901502877545110442560543166863943487055017060830480301316964936841793066855740608320701747719735539377640952775743856279170315409201227765378991712450011126956288190155095539627475932100875015731055060584567)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053651922061016110974587028718324650844963521733203324474482730047168806019823370487692077380055453894990010412368922231)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132379632 1 1 8 60 none none (readWits 60 (nat_lit 2356520108503291965065788096695813131914437147215400856420202058539986784396954258225834533020007100522353594907298930754665717626144176130163750893161148774667312931960500848939967842791386548664578499466328404903574091887469196924007551127544883694948528858553025822638459930923605764883191408626381712864178828366030110621472103255608983549008593501502076616622526424262292478992373243710634101113709548906113251576639843834440178126562604246253033068387452252996178116435713848365421205669902662657218372656285865625920924968681470068436691355030765882471920072585095621551645696332470220261927839108883873033523461713333190784880901360090359576035662446962235197709165521223138152171827052453579370139352658645427414885170664308931977760046132790899205010590539634237599959725347306039306623837910260455130193988712933787763563617435951138974291995164750779943457753932358332336522375333087514253864007945557685158873880978967701224887420518460556776312248054462849845850211689761672687343054234751333291384419221823668676143545814272872596742955129353940847958530288846657740261920876422076304672)) [(4,9,20141859022371)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 14 (.cover [(2,73728),(2,36864)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 12 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581625910956865534976685027313236776819485961087152132053651922061016110974587028718324650844963521733203324474482730047168806019823370487692077380055453894990010412368922231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492678347032417405405077099547102257024874597060540305405525815085746366583456112452870481770461633455551618918244369735992554459588951042566816692040978368008176519077595892716495458598651767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621645060215821147969989654344043345495267460323668316128923091311291936471009316806546325688061010230222058050683552333412750547314364372326004481001391346113731623230890542830488634491273402989895703674766919630255589328301853047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21988978753754677010501048402472066339825765821381955775108975437506590450996650417134163068266852575954371711027935911462130225290881894782776301643599709559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50583558209202455608068162505653956340982836905435853830045465893023407378924782412366142702523274502554522338197636131512998963319693241496530914841121486099795012946837898871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 1842190 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 1842191 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 9 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 1842703 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 3939855 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 71048719 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 71179791 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 4 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 71179807 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNNYYNNNNYYYYPNNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 75374111 sub_14NNNYYNNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYYNNNNYYYYPNNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 92151327 sub_14NNNYYNNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYYNNNNYYYYPNNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 125705759 sub_14NNNYYNNNNYYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYYNNNNYYYYPNNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134094367 sub_14NNNYYNNNNYYYYPNNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 16 sub_14NNNYYNNNNYYYYPNNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134159903 sub_14NNNYYNNNNYYYYPNNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNNN : AttachEnum :=
  (.split 13 sub_14NNNYYNNNNYYYYPNNNNNNY sub_14NNNYYNNNNYYYYPNNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134168095 sub_14NNNYYNNNNYYYYPNNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNNN : AttachEnum :=
  (.split 15 sub_14NNNYYNNNNYYYYPNNNNNY sub_14NNNYYNNNNYYYYPNNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134200863 sub_14NNNYYNNNNYYYYPNNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNNN : AttachEnum :=
  (.split 14 sub_14NNNYYNNNNYYYYPNNNNY sub_14NNNYYNNNNYYYYPNNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217247 sub_14NNNYYNNNNYYYYPNNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNNN : AttachEnum :=
  (.split 8 sub_14NNNYYNNNNYYYYPNNNY sub_14NNNYYNNNNYYYYPNNNN)

private theorem sub_14NNNYYNNNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217503 sub_14NNNYYNNNNYYYYPNNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNNN_ok_lit sub_14NNNYYNNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPNN : AttachEnum :=
  (.split 5 sub_14NNNYYNNNNYYYYPNNY sub_14NNNYYNNNNYYYYPNNN)

private theorem sub_14NNNYYNNNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217535 sub_14NNNYYNNNNYYYYPNN = true := by
  unfold sub_14NNNYYNNNNYYYYPNN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNNN_ok_lit sub_14NNNYYNNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYPN : AttachEnum :=
  (.split 7 sub_14NNNYYNNNNYYYYPNY sub_14NNNYYNNNNYYYYPNN)

private theorem sub_14NNNYYNNNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217663 sub_14NNNYYNNNNYYYYPN = true := by
  unfold sub_14NNNYYNNNNYYYYPN
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPNN_ok_lit sub_14NNNYYNNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYYP : AttachEnum :=
  (.split 6 sub_14NNNYYNNNNYYYYPY sub_14NNNYYNNNNYYYYPN)

private theorem sub_14NNNYYNNNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYYNNNNYYYYTrie [1313807] 8 8 0 0 134217727 sub_14NNNYYNNNNYYYYP = true := by
  unfold sub_14NNNYYNNNNYYYYP
  exact sub_14NNNYYNNNNYYYYJoin sub_14NNNYYNNNNYYYYPN_ok_lit sub_14NNNYYNNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYYNNNNYYYYTrie) [] sub_14NNNYYNNNNYYYYP))

private theorem sub_14NNNYYNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313807 8 0 sub_14NNNYYNNNNYYYY = true := by
  exact sub_14NNNYYNNNNYYYYPin sub_14NNNYYNNNNYYYYP sub_14NNNYYNNNNYYYYP_ok_lit

private noncomputable def sub_14NNNYYNNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYYNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313806 7 0 sub_14NNNYYNNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYYY : AttachEnum :=
  (.split 0 sub_14NNNYYNNNNYYYY sub_14NNNYYNNNNYYYN)

private theorem sub_14NNNYYNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313806 7 1 sub_14NNNYYNNNNYYY = true := by
  unfold sub_14NNNYYNNNNYYY
  exact joinPieces sub_14NNNYYNNNNYYYN_ok_lit sub_14NNNYYNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYYNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313804 6 1 sub_14NNNYYNNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNYY : AttachEnum :=
  (.split 1 sub_14NNNYYNNNNYYY sub_14NNNYYNNNNYYN)

private theorem sub_14NNNYYNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313804 6 3 sub_14NNNYYNNNNYY = true := by
  unfold sub_14NNNYYNNNNYY
  exact joinPieces sub_14NNNYYNNNNYYN_ok_lit sub_14NNNYYNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYYNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313800 5 3 sub_14NNNYYNNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNNY : AttachEnum :=
  (.split 2 sub_14NNNYYNNNNYY sub_14NNNYYNNNNYN)

private theorem sub_14NNNYYNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313800 5 7 sub_14NNNYYNNNNY = true := by
  unfold sub_14NNNYYNNNNY
  exact joinPieces sub_14NNNYYNNNNYN_ok_lit sub_14NNNYYNNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNNNN : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_14NNNYYNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 7 sub_14NNNYYNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYYNNNN : AttachEnum :=
  (.split 3 sub_14NNNYYNNNNY sub_14NNNYYNNNNN)

private theorem sub_14NNNYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 15 sub_14NNNYYNNNN = true := by
  unfold sub_14NNNYYNNNN
  exact joinPieces sub_14NNNYYNNNNN_ok_lit sub_14NNNYYNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNNN : AttachEnum :=
  (.split 4 sub_14NNNYYNNNY sub_14NNNYYNNNN)

private theorem sub_14NNNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 31 sub_14NNNYYNNN = true := by
  unfold sub_14NNNYYNNN
  exact joinPieces sub_14NNNYYNNNN_ok_lit sub_14NNNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYNN : AttachEnum :=
  (.split 5 sub_14NNNYYNNY sub_14NNNYYNNN)

private theorem sub_14NNNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 63 sub_14NNNYYNN = true := by
  unfold sub_14NNNYYNN
  exact joinPieces sub_14NNNYYNNN_ok_lit sub_14NNNYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYYN : AttachEnum :=
  (.split 8 sub_14NNNYYNY sub_14NNNYYNN)

private theorem sub_14NNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 319 sub_14NNNYYN = true := by
  unfold sub_14NNNYYN
  exact joinPieces sub_14NNNYYNN_ok_lit sub_14NNNYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYY : AttachEnum :=
  (.split 9 sub_14NNNYYY sub_14NNNYYN)

private theorem sub_14NNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313792 4 831 sub_14NNNYY = true := by
  unfold sub_14NNNYY
  exact joinPieces sub_14NNNYYN_ok_lit sub_14NNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYY : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 17423222993794843899189115661651427414179927)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.split 1 (.split 0 (pinCover (nat_lit 385862133864199726357865631491637364494682361626727)) (.skipNonCanon false 26)) (.skipNonCanon true 12)))

private theorem sub_14NNNYNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313600 6 11 sub_14NNNYNYYY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159440922846888978272115285402484583230748823916642407)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 5986676083359882533656063945683724337403970969796711)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11783374417367953315229686728835501307123991773287)) (.skipNonCanon false 26)) (.skipNonCanon true 12)))

private theorem sub_14NNNYNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313544 6 7 sub_14NNNYNYYNY = true := by decide +kernel

private def sub_14NNNYNYYNNYYYTrie : Trie := ⟨12249099712702048497631923788069869486246190784209658383367058814969579514245534939588795845622356468182763103904240694654908344786872056463664527791469600471646019587111097139124092604315561919915159598035115192909813841185915193720636878518728232140089239305805251208159637166387268597957507658486478950377582615411719621843754197498771317237186320138324256800734336616166329681693407893757327531952141751387594816734277949361069816777663042188751211559509005472734221479254762506625889293915397410105975032⟩

private theorem sub_14NNNYNYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313543 8 0 (.pin (.branch (some sub_14NNNYNYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYNYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYNYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYNYYNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 16 1 108 sub_14NNNYNYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 32 1 200 sub_14NNNYNYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 64 1 262528 sub_14NNNYNYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 128 1 1179904 sub_14NNNYNYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 8 1 1311236 sub_14NNNYNYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 8192 1 41998336 sub_14NNNYNYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 8388608 1 56655872 sub_14NNNYNYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 33554432 1 83888129 sub_14NNNYNYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 16777216 1 71323648 sub_14NNNYNYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 32768 1 2310656 sub_14NNNYNYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 16384 1 5312768 sub_14NNNYNYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 65536 1 4587776 sub_14NNNYNYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 4194304 1 3146240 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 614038980844439024109306643482256171983946374779443548686188979780342506689415371432840433041297973874163766708892230188551373588360662890829147357483394933447175809410301095631798313470635760289577103804926787291952515783486278007))) (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737002891410084135344093265102961910091814372608855395145596100978006372657310871035248475962593051925018687152866362004824379820957227889657463)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 133541335426300308236584746831506125725268868751838567757169205266631802618136862702404754074780767319395998143378857572672112320926343600153545205760032969666185852484536017051599358818113423223)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192419658171697692146098234737002891410084135344093265102961910091814372608855395145596100978006372657310871035248475962593051925018687152866362004824379820957227889657463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311869812361426426484753286198787840319339219502905441545670426001968992360203742635677026295398476402715632916323218510757362986240876456867911863659682737429326300601474363107182644124457641715920146919471646839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135251971237962062939005072805144780506416560393126367173462997502406689101859894265855888889959984438812940927892566448272839489222024765896721887436121586400819282695557469497806787057017882487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135251971237962062939005072805144780506416560393126367173462997502406689101859894265855888889959984438812940927892566447820084928820939289927295690157315661025107658013158913477706564566217066359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135251971237962062939005072805144780506416560393126367173462997502406689101859894265855888889959984438812940927892566447820084928820939289927295690157315661025107658013158913477706564566217066359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 4096 1 67898883 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384841983032002593622804052000757370724572607040585517449095324534050121153915020932494209254956787040348102595714704357606274733933428100207073741596425351916839516344311634986871))) (.split 19 (pinCover (nat_lit 266297610791512381530095833621126106443582941254592065878727905165612597957155247024118742200148317059700500036483397142944692696094645577717643713323785112493231347411246949962530795153035288191485541789497165943)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266297610791512381530095833621126106443582941254592065878727905165612597957155247024118742200148317059700500036483397142944692696094645577717643713323785112493231347411246949962530795153035288191485541789497165943)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 614040484213917970346308329921398772875558486379860708010056898869846493395982428421585379892630600079709553811714207194543635928173556437334973209998489447431360347092072305430116951729038914500175962953250317389119506850161756535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266297610791512381530095833621126106443582941254592065878727905165612597957155247024118742200148474670130193219160719837092033290546653366582644521105602019352269632407358385483762274305925538448835958045026682999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266296958808930332765705585105611884702171254599808580303278300697237327093965637389503416583780408882607013778810351947114766105835836086431519270161126916157262643756170824635487003953969975882718861559996745847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500353074991803268673246797544907863174635425789267083113216364431446139706564706644014828756275517440784207554796974572227173509250354399374901566830633590193150138832468495697783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 614064174121477888483920066056841701540268607578891484166632631595905828167997241252919862011344589655786720330976379074314869588766314066262660882132322630572307212512007266075716422687551440734461501407813677156712742411505371511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 131072 1 790023 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133537248120201406151963831964023830255673491504165322055853566663084943123658220742232733485865490340242714774360531203609905766514458679187987852251964257237728518607338177979194450015545329527))) (.split 20 (pinCover (nat_lit 50332344341137212933077889217712836593208343972572392752854273906765130699635515737484963014423080865262758001780082502626574349168298155873203308436077192123835827033451071095)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 10892140022537222574111314238300423441271844824578393594059258855232119524595767490968899909383860354909713587608912549205654352412959310967)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 133537248120201406151963953321078914389064128658654565888858895888268258370963391043653472472511777473105190116273874905520947551572083138748966085075596921311944879771151415554977344589871056759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 307915930047600906337486082901982436820866121941521626046810292312064784904573343630931300680097685042617714108535738475598990231894114221258220608513529403343436899743740992404211194382776592944261221696415074423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848562377162403464026134128752040650731093427941360482646535843185656440420029515854978622206542905843600924717152874737728076350524705240501330335678477355078811404442013291969201323262852914612343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 133537248120201406151963953321078914389064128658654565888858895888268258370963391043653472472511777473105190116273874905520947551572083138748966085075596921311944879771151415554977344589871056759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 19 (.split 20 (pinCover (nat_lit 133537248120201406151963953321078914385640998549075956695413294536120807024384904956270468182945283096268480288258955708625478088699521430281648003508656043888877769421051400554022217417229469559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 2097152 1 1574663 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 719269817743020284232131673378815637382865386284194575121692920706422571422743480526081656132224091246943865708471559595186836345247311153402457704280439659061223659346633648125955053247405510109362535808534843964301177951221909879))) (.split 20 (pinCover (nat_lit 135279538870830081159093871283069838196556623907798303899989115101225394757723841349977779712632962654867498685216779103785925211134614531223484219445483608041070069732231867498190099524422207351)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571438184602616199306240239568671737414897214314006579194612264871834611490641362238840908918292141544751317711120600789463626139514434022896698420778987794632322031936304545331325675131343226191660463838756059810167)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012441223553896166627434054273115470233759050731649911608488837097351243056694210454916375483300128392626635153811450852520232707155859058764631871041984118720730458768863685013866149298329053497463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57912559183599630905937492306796650927179624894551236659490392982235052398088844456155145222895090710799480104513223684947650377858855935049807893420569793926536515544026711671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901264187037047053865163535984299613029411557117669833454100088337835038500548653357998437351110375419285211531115522951407675944216678931991023545216461679114538775988268773242672245765440204376439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901264187037047053865163535984299613029411557117669833454100087974410131013356966296006946885557144752363510972711167782559928817765454111446213960722109334854649964777966294809656814758630863866231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901264187037047053865163535984299613029411557117669833454100087974410131013356966296006946885557144752363510972711167782559928817765454111446213960722109334854649964777966294809656814758630863866231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 67108864 1 1838595 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 621621138961507715004185771798678870516444240558339099079918050081525346438652384978176287703505824375500915045958301157019249238346159752214733408771649683436248605164974284960176299776041548943112185227034138704227320887027698039)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927678742296174938631523824108426124884907096297338253608449970260612516338487191760175460687050455336842467928232563853410325496672787731001703602239244398138115365808735023265044304963992083957918156937300087))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541335928479607652297805597971223419490816624930997564692581301739894627168437116873775525889174859875248649203776285386113582914285195153504575255799682566263)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927678742296174938631523824108426125874243800225041726532631760045598715860876481395575507655272427487105939402873673957178009258363094484975944273970654127135522318341195856021654799686728850789212877399066743))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583650370826340192335394714999755821610099975978517881390411493085562156316217579413122252430694020275037473469809925611482250520711661687)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271126533760305718127662092190296481128906160764416486895673333867805241513832512102499036363739957111)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 615556615163435919240636436185966629938514459561089562250857903079462683258303586922042192895405235414654689076324360165233066543495483812043922742974452531244099405524553651195112865795363970681808888532929005892284937967133264247))) (.split 20 (pinCover (nat_lit 133827043127328207336288835195922723865013149568040646219433853876689879366091768827315751489593438280047790547610266981488304464701943748074564535479238864400691990467436233116935478847357323127)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 615556615163435919240636436185966629938514459561089562250855611756695792855246962182992669146452929402632271087168587394858084694070830073655094790728556366200048077791062270262558131598265922337931887281179139613017204387377842551)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1433360757653846762576424189036023081015306158667975890950858721709667923448443592666899102147741258599073233402252584726150756854447260587940021271387841942197957475088413733224927526787609834722814238699790950590056864932185912459884841723728235127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927678742296174938631523824108426124884907096297338253608449970260612516338487191760175460687050455336842467928232563853410325496672787731001703602239244398138115365808735023265044304963992083957918156937300087))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583650370826340192335384712989027623084767708612320585413249913090711944781019093271016035514382517778764715173096420584373478867524913271)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271126533760305718127662092190296481128906160764416486895673333867805241513832512102499036363739957111)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271126533760305718127662092190296481128906160764416486895673333867805241513832512102499036363739957111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 615556615163435919240636436185966629938514459561089562250857903079462683258303691668943310314183259162182158156872574780797682283933053118028412409928288902910312398401544625654497299340811655381140278987152478306832655452461861239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21667281137219881773156552833119373859606467045974091588773599418679161875232374146428057006474000616663204887289411788062878322686519152983961445010360042871))) (.split 20 (pinCover (nat_lit 615556615163435919240636436185966629959134274515526284543723360441546816787419161161842534520542347806848907454028040996148123626087564821417393841929596096731580513574550427571686998268406248503922219003048595225126600079175584119)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50085013939663204988463419896495112570327140247197342041185582225611116144797020130602116030231453947235103402507290665968056717467228127443747865279793375762472294180723885687)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50085013939663204988463419896495112570327140247197342041185582225611116144748758912700007569859299938758946577897260160415747476903648247823079704168356674526553036240851109495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 611008222314882072413700574056408785186325230207445712985743784186739276929249862135068307000535023730485718241128665448499087836764685310214564021426156019606987762188463651538458490845866078478215532281425717305969967546273630583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50085013939663204988463419896495112570327140247197342041185582225611116144797020130602116030231452095014430165797624873288016563026075344804785963605146102459789756651883464311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927026759714126174240992556221452399823963868066516607667558151397993777470003464081131909003647572485024222217913673681898438183470800573863104937132082851115553319683011133276251459152732799199380146341611639))) (.split 20 (pinCover (nat_lit 266954475796626281102802272379452126013036150695454091342660288430144561070840358963301392600260684914071106751709029066087792193791850072058971164905323660478913748122067724804232661273678666039394817494622406775)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57788882720145516639708774038976998845456574479780172530549483520465133943644583717652084603828138609451993060906423598040149160611184330449979918159406524143310345546692036215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202743968167632851373743880704583115720732016729017922807859723600687570615116872212876072226336775882111666963385770912354982206082251043976955175401994478898514221778273179932394208076302199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 615555111793956973003634848351394215874401657414699196320950942205984765576674180751666265648712156491363956078188548825861093085381739457302385133807238866423007863789229102561246269030628632938305421609594295637766612408421321079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202743968167632851373743880704583115720732016729017922807859723600687570615116872212876072226336775882111666963385770912354982206082251043976955175401994478898514221778273179932394208076302199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614038980844439024067022210420691301094455712385126644831290696192394482852178425014655147820127629281304497300213604856026195317647668490082921720282686082916240005374566318926437474310806901052938951071908150648001989004550605175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927678742296174938631523824108426124884907096297338253608449970260612516338487191760175460687050455336842467928228226172706031031324799012605239165108076112928895971829140420703065490589225636669077581097666679))) (.split 20 (pinCover (nat_lit 266955127779208329867192803647339099746046358949898511541336033226508769716583650370826340192335394714999755821610099975978517881390411493085562156316217579413122252430694020275037473469809925611482250520711661687)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271122196079601423662314103471900016691774992479207267501693739265243262699457745655210195787900323703)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271122196079601423662314103471900016691774992479207267501693739265243262699457745655210195787900323703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 615556615163435919240636436185966629938514459561089562250857903079462683258303691668943310314183287814257609777843129949235257672524282048127813455927747150554135672665911355359633804935424663869920992562669110677067042403195554167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896582050936091662784117380113337203966617271122196079601423662314103471900016691774992479207267501693739265243262699457745655210195787900323703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50085013939663204988463419896495112570327140247197342041185582225611116144797020130602116030231453947235103402507290665968056717467228127443747865279793375762472294180723885687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612568912545099348294554426802606441534463538496636855732949465546421242684952942351880891896705254931171838493585420829986173712127529485316560402181922688120690349368755623428671487897650645109686000241688294571804399382584428919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268937952601993152546677267441205948984550935376063224991151134629554638625704708828786746712907709072478577537324081676044023180481579002105474064611558987322703735657306187385058777125568538953433634008799971447))) (.split 20 (pinCover (nat_lit 266965401638905307475238547264436622597763122203450799726143026907518902444662055991158749507507372648027135983693832480720898995010592654974690188953375216393992894431911327790457773910454763205512708238154401911)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046719549717551656370514492213432106938722992182075926564839863981674208623253571144235885684708526963729012343159820296264086165572211904759198958310252298176375)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985628972951787823259344144211473919009208908310388320210984643564092275690896532493560721400803229005836530454289773197973275408962660927351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 615580305070995837378259196925176127846009403374076403324551522013671653218492982047436298103734285530896560136939326984587114024443721514203180474845089506646163522687365083711554240231482498485125672415816570071538514767238924663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115207482296941694598536539476164046722981277575378401985628972951787823259344144211473919009208908310388320210984643564092275690896532493560721400803229005836530454289773197973275408962660927351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086946237908795061554007819737302560898262137181795718202389806253474594115460525186022916471126527870641561034611275863935616096054955211689276780286977990854472149563868791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325796010579991213088670441551213085735128041069560375581238937244419445172126443153474945420456268829477738618186044752525950927346383754168708768874052423195269464210072308764214924607566057048183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187038113884902066555289270068994693182484806894357391251207495921161450845469711369598482380974818771264606694498597570711759176099554731433035331195280491378334203198027183120695633708919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 1838855 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 68947719 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 71044871 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 71175943 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 12 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 71180039 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNNYNYYNNYYYPNNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 75374343 sub_14NNNYNYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_14NNNYNYYNNYYYPNNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 75439879 sub_14NNNYNYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 14 sub_14NNNYNYYNNYYYPNNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 75456263 sub_14NNNYNYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 15 sub_14NNNYNYYNNYYYPNNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 75489031 sub_14NNNYNYYNNYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYNYYNNYYYPNNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 92266247 sub_14NNNYNYYNNYYYPNNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYNYYNNYYYPNNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 125820679 sub_14NNNYNYYNNYYYPNNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYNYYNNYYYPNNNNNNY sub_14NNNYNYYNNYYYPNNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134209287 sub_14NNNYNYYNNYYYPNNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNNN : AttachEnum :=
  (.split 13 sub_14NNNYNYYNNYYYPNNNNNY sub_14NNNYNYYNNYYYPNNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217479 sub_14NNNYNYYNNYYYPNNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNNN : AttachEnum :=
  (.split 3 sub_14NNNYNYYNNYYYPNNNNY sub_14NNNYNYYNNYYYPNNNNN)

private theorem sub_14NNNYNYYNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217487 sub_14NNNYNYYNNYYYPNNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNNN : AttachEnum :=
  (.split 7 sub_14NNNYNYYNNYYYPNNNY sub_14NNNYNYYNNYYYPNNNN)

private theorem sub_14NNNYNYYNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217615 sub_14NNNYNYYNNYYYPNNN = true := by
  unfold sub_14NNNYNYYNNYYYPNNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNNN_ok_lit sub_14NNNYNYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPNN : AttachEnum :=
  (.split 6 sub_14NNNYNYYNNYYYPNNY sub_14NNNYNYYNNYYYPNNN)

private theorem sub_14NNNYNYYNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217679 sub_14NNNYNYYNNYYYPNN = true := by
  unfold sub_14NNNYNYYNNYYYPNN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNNN_ok_lit sub_14NNNYNYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYPN : AttachEnum :=
  (.split 5 sub_14NNNYNYYNNYYYPNY sub_14NNNYNYYNNYYYPNN)

private theorem sub_14NNNYNYYNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217711 sub_14NNNYNYYNNYYYPN = true := by
  unfold sub_14NNNYNYYNNYYYPN
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPNN_ok_lit sub_14NNNYNYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYYP : AttachEnum :=
  (.split 4 sub_14NNNYNYYNNYYYPY sub_14NNNYNYYNNYYYPN)

private theorem sub_14NNNYNYYNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYYNNYYYTrie [1313543] 8 8 0 0 134217727 sub_14NNNYNYYNNYYYP = true := by
  unfold sub_14NNNYNYYNNYYYP
  exact sub_14NNNYNYYNNYYYJoin sub_14NNNYNYYNNYYYPN_ok_lit sub_14NNNYNYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYNYYNNYYYTrie) [] sub_14NNNYNYYNNYYYP))

private theorem sub_14NNNYNYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313543 8 0 sub_14NNNYNYYNNYYY = true := by
  exact sub_14NNNYNYYNNYYYPin sub_14NNNYNYYNNYYYP sub_14NNNYNYYNNYYYP_ok_lit

private noncomputable def sub_14NNNYNYYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYNYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313542 7 0 sub_14NNNYNYYNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNYY : AttachEnum :=
  (.split 0 sub_14NNNYNYYNNYYY sub_14NNNYNYYNNYYN)

private theorem sub_14NNNYNYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313542 7 1 sub_14NNNYNYYNNYY = true := by
  unfold sub_14NNNYNYYNNYY
  exact joinPieces sub_14NNNYNYYNNYYN_ok_lit sub_14NNNYNYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_14NNNYNYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313540 6 1 sub_14NNNYNYYNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNNY : AttachEnum :=
  (.split 1 sub_14NNNYNYYNNYY sub_14NNNYNYYNNYN)

private theorem sub_14NNNYNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313540 6 3 sub_14NNNYNYYNNY = true := by
  unfold sub_14NNNYNYYNNY
  exact joinPieces sub_14NNNYNYYNNYN_ok_lit sub_14NNNYNYYNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313536 5 3 sub_14NNNYNYYNNN = true := by decide +kernel

private noncomputable def sub_14NNNYNYYNN : AttachEnum :=
  (.split 2 sub_14NNNYNYYNNY sub_14NNNYNYYNNN)

private theorem sub_14NNNYNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313536 5 7 sub_14NNNYNYYNN = true := by
  unfold sub_14NNNYNYYNN
  exact joinPieces sub_14NNNYNYYNNN_ok_lit sub_14NNNYNYYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYYN : AttachEnum :=
  (.split 3 sub_14NNNYNYYNY sub_14NNNYNYYNN)

private theorem sub_14NNNYNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313536 5 15 sub_14NNNYNYYN = true := by
  unfold sub_14NNNYNYYN
  exact joinPieces sub_14NNNYNYYNN_ok_lit sub_14NNNYNYYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYY : AttachEnum :=
  (.split 6 sub_14NNNYNYYY sub_14NNNYNYYN)

private theorem sub_14NNNYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313536 5 79 sub_14NNNYNYY = true := by
  unfold sub_14NNNYNYY
  exact joinPieces sub_14NNNYNYYN_ok_lit sub_14NNNYNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 25701608862623761967759094407112724217849905239)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.done 7 .triv)))

private theorem sub_14NNNYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313344 5 27 sub_14NNNYNYNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313296 5 14 sub_14NNNYNYNNY = true := by decide +kernel

private def sub_14NNNYNYNNNYYYYTrie : Trie := ⟨12464523420731887174907622450697219160429426707976667043957081136040009246456176211853271089023112055764850666966977498645258276346945380622985573021338085239039562331491887380181301683569087574169085016458819763212289640135805929958805820690378086702936672276125844860710209305302677896968908540535628700029189161187921680819567349016692366605518186666279688861447183880145642358794023739843530065825166412078293839168147142437672679962786905285380882417630081924312827784736314960723591214725629222500688368⟩

private theorem sub_14NNNYNYNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313295 8 0 (.pin (.branch (some sub_14NNNYNYNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_14NNNYNYNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_14NNNYNYNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_14NNNYNYNNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 16 1 262248 sub_14NNNYNYNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 32 1 131276 sub_14NNNYNYNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 64 1 328064 sub_14NNNYNYNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 128 1 164608 sub_14NNNYNYNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 256 1 1393152 sub_14NNNYNYNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 65536 1 4636672 sub_14NNNYNYNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 16384 1 22065152 sub_14NNNYNYNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 32768 1 10625536 sub_14NNNYNYNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 8192 1 44046336 sub_14NNNYNYNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 8388608 1 56625152 sub_14NNNYNYNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 16777216 1 104861696 sub_14NNNYNYNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 33554432 1 67110913 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 4194304 1 3150336 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9397049092145818179595747381680342167240118998578257968857052052525476132771263591472639530014819884223379609242758198357895583829063631991))) (.split 19 (pinCover (nat_lit 115215589396783649551970938122824728806347493387925559392714205034108925031671111902494660250242889782618984800952396495884440921603204311086318028677610737794315269220926794229347295461816469367)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549574137626272279412392637430934213124132077553674507092148689881819256781944936872619099893892733922234377524860621199101824791514083760232489595918132250231)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324215620621503095934397608672164719743425614717866971473235196335590389228201422668950897066224522889052339384414355855664067854465828745512311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 133252079265830320018863709064489439706399134773850844620960151284497567881409723620523406120028464681153523929581882689852600039305726643606727770497326642066293522240451589760674644612377282423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266307242701693420703441900383319847458229910478808206937167166714988446851500809150742934620184658303091893066278661137212774123534923654852772638763260938461748869947338289596781663610095757748862454424848566391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115215589396783649551970938122824728806347493387925559392714205034108925031671111902494660250242889782618984800952396495884440921603204311086318028677610737794315269220926794229347295461816469367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115215589396783649551972870421070318879438132878258170550357205208062225283673881366809497730482973331519915804758552497623881274828941742102749249496398951709430583117149732859039581793234782071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 131072 1 790030 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544550240008797976756065010221821107017151794410211696214409114931039556693660128128218692428661989524330539837974316663))) (.split 20 (pinCover (nat_lit 58040198956422807789885696471039133236967098107620464439331521762480362358498515472158966050034421009799329483050071390418542551984231848614869365825644857719092767895414965879)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 308594629335214618392850365612141095960003667107655479070851266766699429641903926247014175786095922887767655077383866547271945298162942251295381016650181720523885085629765452474892559727242631319859294555305281655)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21684877235558536462003479093375992330960711974913785000919762742085940168496228887679743954026589120504382483281592166887300363544575251228784112335497790839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21684877235558536463655579499328913890640985946132560169894241259322676380992803312818980671155657194071526250697019414376761966178726497840535330179545892215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544550240008797976756065010221821106895792626929379412756916053081364004974725628268778916216363785002297885950078027383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544550240008797976756065010221821107017149970289032465973973103861367029692697691580603815689639721448142626116635657847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 57912549837376157566688143536512639680540185760896437309544550240008797976756065010221821107017151794410211696214409114931039556693660128128218692428661989524330539837974316663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 2097152 1 1576455 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25116333663180836102968396861908694979175717981503355974270529291345391466783050175166646974523286975002536982069212640578001770849517317864642440403194348919))) (.split 20 (pinCover (nat_lit 115603735442546493343455958184861604804502309139128197743781936980442948625472677786129912290843608586159182227912068211279678453573522554057569590005098564866227138296399410758726280590618068855)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58668186303913121054355415415873373072391396077716323511815909668931185580628812395348184192021612343889574901029905189057367353113266725072662613986036936452677362588765587063)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115603735442546493343455958184861604804502309139128197745267526843212444400347302672290088116509264913201745210644372904230141726942288534317919558331244360169123269882219989573461415630444234615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115006810238502994561807396230426078356732452130093277890004872258395628930241025702129065076074082731112681629534124614392494498791178009466642430944603502314987554017968175372465754487629481847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58668186303913121057834741573692111851613875301092828466751863546288918953159547552277624950532766914003036881022614277846164463117350743864721314061909093119486748949064386167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115603735442546493343455958184861604804502309139128197745267526843212444400347302672290088116509264913201745210644372904230141726942288534317919558331244360169123269882219989573461415630444234615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200777912996386419988691474148220579090539778400475573679403122296832236741142952649014028453350335264168098440511833727311728585323622740486437822238126713967072174734706332600183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 67108864 1 1580039 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296958965847688810198259523809280473705274778784257881653221799026070877596901978127374012770399942793037227109450456949134236685635436544386242119038425892149744370727087259673374534003607969953650459636074615))) (.split 20 (pinCover (nat_lit 49961226144144350256466460644819745373638935107046991444032378758334073017256259937550483517083506072668300557663442514739194118257866993567411201858343580999732791192463607415)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116947308761706638302976841082415004527415363985555939723451620899600989562735080131682515579971220303733975835684176335345393085884498428144076919896149158467297605336382381950839)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688791860309848742671474413979686719288354356469614017493312155602578485222812961228457913235222935027110595741935800048896778733486374317113681300345426032686587392816410897134344203106650209585271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891344881354224491185324193081672878821003714703141527156603402975459263074720652097236218065536602725892122167283717604573978038547820993219736953549109478059715789522551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654262638531384928981169202863486698803880092893170680212890453381520629463502140958191321797731949917873213445948225448609046865149138647390450068109066962551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266326577242334971681192155246542155931025913631670044163110140413274026210163524624107173270412890228328490393232542927571368571886696362718394408198929762619853774360044937879456960151386653408281795256731764855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266307242701693420685103393846251545846962790801067505518878418081781823235275184271615265171073552368220156780138002861911222205053921022022597756245804136756990647519742744807390838720977683437465481550932150391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 4096 1 1838087 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 116913946303303786799999073222541045584263648640208674781732815052828577033887974795765932930039179397996008707488599293027817619379125728307738958163756181492432246439874222820062839442432329591)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713617295767209902516687967320468952823097436427507542553422739581262734720299558830440096069802261860833153385877859070278359460427752124951492164316349662839))) (.split 20 (pinCover (nat_lit 267612654799970388554319553416365709090776581247481995610914061752947738808995324545452535017560260600434338000530984053240817201006114512015878720983238820416946717202286173277131262507459355411279699110958991479)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 133826486197274459387350861423229167688775254681596096133404189416246211080092839850901077830335861647263635900753589627713431823773427960875976084563344467899112393216893774950218669881456396151))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535897791375605571286968216278166979461968232708571357252456944586076099487412754949800615980819423345827995128892650690859839729972265145866816381035962020023269240696746281079)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611594750625105400768153240977144673972470508424335733373238756288585742084480390575293431832798889591)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3272860466468395330967146734047021873264850352858032661956505690305918612651733412437899947549662015992900956486738022490183750851957377135542868483443479409984927928060782500763893962139116020415188037482312268813452637353166858725766548279137167765702619644512177015))) (.split 20 (pinCover (nat_lit 21720913187299987024875873695280603652346833796333601734623876137546809233985455875366059752936158888191779134279856269717788600297592512627623557460383499639)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 3272860466468395330967146734047021873264850352858032661956505690305918612651733412437899947549662015992900956486738022490183750851957377135542868483443479409984927928060782500763893962139116020415188037482312268813452637353166858725766548279137167765702619644512177015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3272860466468395330967146734047021873264850352858032661956505690305918612651733412437899947549662015992900956486738022490183750851957377135542868483443479409984927928060782500763893962139116020415188037482312268918793752505370627408148263150402989268993434292325452663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21828175650739919592189901202890192405966194163973660254611564659240400353719143948856006080733502146762637327290694995132113342175680941453438358612311344503))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535897791375605571286967222690510809739811094421059283689481338636412141809385508104986185348370763737406033454851191867750749171998750885889316963067234893508471733969500506231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1640714774719179803598911197690335331543988598421217021697476971663840890802230748551529508539216967760197095560796807707630985676394330100445388402281799910717162296894216672091648102570951149914525418716129154123219992731507571082174922261050493559)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21828175650739919592190925500257840518431105296009675733340949783911880274311950519817829350602581089578882682998046085493833799023715298651433101689136153975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3288982736095397128863709651860732555309556313727862596868196377785421172309037893292821698203748560414641105004614305441244880987014320718069130703587359894054598648168264299530127033850049003937227520498270042486394550859072170562376392010480775487078239906043005815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713617295767209902516687967320468952823097436427507542553422739581262734720299558830440096069802261860833153385877859070278359460427752124951492164316349662839))) (.split 20 (pinCover (nat_lit 266954475953543637147295272380990014502772256571502579683503682849398119422937654126563584053673732431452024544843635643445244071694972352462371701275820344812686836956240322013688931917511086066073489304350361719)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939021178050036129936063410973015326919748787909005861603944827025174405375042768832147317272421463503955378415556617243795765297421996192774085949141047637140871101454844299127)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016398223794435549079297667600322036107160482730955076022099275539319434760037692065440571171967515596417937495903020794316407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3272852352103966220325384254816090568358102964778324553594651960279934063268362445301398971748722577761710845307838248408698521128859752740732620559231994325916718443829940794456594765539607866370297140004386332400536147348550631954317255425336374724687934737209101175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50084891344881354224225376879774113517182115997353753473842001959024827814284921302833271110812745764305044786431880522887462762476918834085577372243066509330903617885872129655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713617295767209902516687967320468952823097436427507542553422739581262734720299558830440096069802261860833153385877859070278359460427752124951492164316349662839))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535897791375605571286968216278166979461968232708571357252456944586076099487412754949800615980819390203565621705053678306907711458788911249831993340299853609643187088271448475767)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611594750625105400768153240977144673972470508424335733373238756288585742084480390575293431832798889591)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611594750625105400768153240977144673972470508424335733373238756288585742084480390575293431832798889591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3272860466468395330967146734047021873264850352858032661956505690305918612651733412437899947549662015992900956486738022490183750851957377135542868483443479409984927928060778163083189667673768031696791573045181100528243417959187264123204569464762401318413779068672543607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611594750625105400768153240977144673972470508424335733373238756288585742084480390575293431832798889591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016398223794435549079297667600322036107160482730955076022099275539319434760037692065440571171967515596417937495903020794316407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037988715484542172673048344837180457271603062826329092874782882062537511899523064995288536306038445842193249588447326981608156907949763022668897060535928955257392260047767159))) (.split 20 (pinCover (nat_lit 266955137812274440196888160818840171535899723673851161360058855768499590619611164392731040755621256459298363811234967137692020320048493630173455034896498034263537023103267376852108427698839592802281100665761564791)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611581277766935651341228407158793181538708965362813520789248601167743698918537414365553100903126468215)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611581277766935651341228407158793181538708965362813520789248601167743698918537414365553100903126468215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3272860466468395330967146734047021873264850352858032661956505690305918612651733412437899947549662015992900956486738860490966054326370404691844278602059256058694972945002612057273233479016518259306998134638721498425746378214954623977226435276567822808689088362139618167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116058488687496500523267468133767738163253417057702589270895631713456106141845961815329686866417257861808970017592609131342308021875974082101714722220040771185791759830833996130861815657125709687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 618609628956630543657328837046188292032059438493413469513257089058851290336670053180294524823484125185798711162013751583574047231678436599691979227972423967558610305349925320038611683827921475976210731709968492255501558676460734839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774052749904692621779805777994016397575244642708686079611581277766935651341228407158793181538708965362813520789248601167743698918537414365553100903126468215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037866091189816916497392308700443502503479404365578911883226312494183113934189633190659659867826636748798682874206884991772654848032456517930507558932775845635166483020580471))) (.split 20 (pinCover (nat_lit 266965411671971417804933904435937694387614554629157859471775209959177112190046638328903766567628922519103479649496487454542997094439604507717123161529808327840710371973482453382236681476606857617299698414189021303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829805327531970562363441520351392667352748707693374220765646048735057671769059125187374138061208858412195654723387634713541925055054484797365369122832057975)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829805327531970562363441520351392667352748707693374220765646048735057671769059125187374138061208858412195654723387634713541925055054484797365369122832057975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3272986423621780130618778093913801820223800555101295150654360399978446649859724688731919300167181471949682207813526485220995641100340336551587021956848190218087807587020354239649999812143573892542366730118190803623423982769976699202373701682969644753940390242256161655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829805327531970562363441520351392667352748707693374220765646048735057671769059125187374138061208858412195654723387634713541925055054484797365369122832057975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614062693886674293687189675301151039605420224584093732017271837788837675415464728686807168168336704342488226294416144122608871681959842023935680516653035251133420201136909745180054251070437549020888625749817631768020575619641248119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038230245394220570829805327531970562363441520351392667352748707693374220765646048735057671769059125187374138061208858412195654723387634713541925055054484797365369122832057975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038232132404226029885557905159248502947077262708768937778487344659069214621180762359384541922615019698567951281671794793191792336236981180632883947107002154766689837862946423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 1838607 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 12 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 1842703 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 68951567 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 71048719 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 71179791 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 75374095 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_14NNNYNYNNNYYYYPNNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 108928527 sub_14NNNYNYNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_14NNNYNYNNNYYYYPNNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 125705743 sub_14NNNYNYNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 23 sub_14NNNYNYNNNYYYYPNNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134094351 sub_14NNNYNYNNNYYYYPNNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 13 sub_14NNNYNYNNNYYYYPNNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134102543 sub_14NNNYNYNNNYYYYPNNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 15 sub_14NNNYNYNNNYYYYPNNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134135311 sub_14NNNYNYNNNYYYYPNNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_14NNNYNYNNNYYYYPNNNNNNY sub_14NNNYNYNNNYYYYPNNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134151695 sub_14NNNYNYNNNYYYYPNNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNNN : AttachEnum :=
  (.split 16 sub_14NNNYNYNNNYYYYPNNNNNY sub_14NNNYNYNNNYYYYPNNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217231 sub_14NNNYNYNNNYYYYPNNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNNN : AttachEnum :=
  (.split 8 sub_14NNNYNYNNNYYYYPNNNNY sub_14NNNYNYNNNYYYYPNNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217487 sub_14NNNYNYNNNYYYYPNNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNNN : AttachEnum :=
  (.split 7 sub_14NNNYNYNNNYYYYPNNNY sub_14NNNYNYNNNYYYYPNNNN)

private theorem sub_14NNNYNYNNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217615 sub_14NNNYNYNNNYYYYPNNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNNN_ok_lit sub_14NNNYNYNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPNN : AttachEnum :=
  (.split 6 sub_14NNNYNYNNNYYYYPNNY sub_14NNNYNYNNNYYYYPNNN)

private theorem sub_14NNNYNYNNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217679 sub_14NNNYNYNNNYYYYPNN = true := by
  unfold sub_14NNNYNYNNNYYYYPNN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNNN_ok_lit sub_14NNNYNYNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYPN : AttachEnum :=
  (.split 5 sub_14NNNYNYNNNYYYYPNY sub_14NNNYNYNNNYYYYPNN)

private theorem sub_14NNNYNYNNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217711 sub_14NNNYNYNNNYYYYPN = true := by
  unfold sub_14NNNYNYNNNYYYYPN
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPNN_ok_lit sub_14NNNYNYNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYYP : AttachEnum :=
  (.split 4 sub_14NNNYNYNNNYYYYPY sub_14NNNYNYNNNYYYYPN)

private theorem sub_14NNNYNYNNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_14NNNYNYNNNYYYYTrie [1313295] 8 8 0 0 134217727 sub_14NNNYNYNNNYYYYP = true := by
  unfold sub_14NNNYNYNNNYYYYP
  exact sub_14NNNYNYNNNYYYYJoin sub_14NNNYNYNNNYYYYPN_ok_lit sub_14NNNYNYNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_14NNNYNYNNNYYYYTrie) [] sub_14NNNYNYNNNYYYYP))

private theorem sub_14NNNYNYNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313295 8 0 sub_14NNNYNYNNNYYYY = true := by
  exact sub_14NNNYNYNNNYYYYPin sub_14NNNYNYNNNYYYYP sub_14NNNYNYNNNYYYYP_ok_lit

private noncomputable def sub_14NNNYNYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_14NNNYNYNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313294 7 0 sub_14NNNYNYNNNYYYN = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYYY : AttachEnum :=
  (.split 0 sub_14NNNYNYNNNYYYY sub_14NNNYNYNNNYYYN)

private theorem sub_14NNNYNYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313294 7 1 sub_14NNNYNYNNNYYY = true := by
  unfold sub_14NNNYNYNNNYYY
  exact joinPieces sub_14NNNYNYNNNYYYN_ok_lit sub_14NNNYNYNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313292 6 1 sub_14NNNYNYNNNYYN = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNYY : AttachEnum :=
  (.split 1 sub_14NNNYNYNNNYYY sub_14NNNYNYNNNYYN)

private theorem sub_14NNNYNYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313292 6 3 sub_14NNNYNYNNNYY = true := by
  unfold sub_14NNNYNYNNNYY
  exact joinPieces sub_14NNNYNYNNNYYN_ok_lit sub_14NNNYNYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313288 5 3 sub_14NNNYNYNNNYN = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNNY : AttachEnum :=
  (.split 2 sub_14NNNYNYNNNYY sub_14NNNYNYNNNYN)

private theorem sub_14NNNYNYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313288 5 7 sub_14NNNYNYNNNY = true := by
  unfold sub_14NNNYNYNNNY
  exact joinPieces sub_14NNNYNYNNNYN_ok_lit sub_14NNNYNYNNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_14NNNYNYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313280 4 7 sub_14NNNYNYNNNN = true := by decide +kernel

private noncomputable def sub_14NNNYNYNNN : AttachEnum :=
  (.split 3 sub_14NNNYNYNNNY sub_14NNNYNYNNNN)

private theorem sub_14NNNYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313280 4 15 sub_14NNNYNYNNN = true := by
  unfold sub_14NNNYNYNNN
  exact joinPieces sub_14NNNYNYNNNN_ok_lit sub_14NNNYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYNN : AttachEnum :=
  (.split 4 sub_14NNNYNYNNY sub_14NNNYNYNNN)

private theorem sub_14NNNYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313280 4 31 sub_14NNNYNYNN = true := by
  unfold sub_14NNNYNYNN
  exact joinPieces sub_14NNNYNYNNN_ok_lit sub_14NNNYNYNNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNYN : AttachEnum :=
  (.split 6 sub_14NNNYNYNY sub_14NNNYNYNN)

private theorem sub_14NNNYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313280 4 95 sub_14NNNYNYN = true := by
  unfold sub_14NNNYNYN
  exact joinPieces sub_14NNNYNYNN_ok_lit sub_14NNNYNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNY : AttachEnum :=
  (.split 8 sub_14NNNYNYY sub_14NNNYNYN)

private theorem sub_14NNNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1313280 4 351 sub_14NNNYNY = true := by
  unfold sub_14NNNYNY
  exact joinPieces sub_14NNNYNYN_ok_lit sub_14NNNYNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNYNN : AttachEnum :=
  (.skipNonCanon false 9)

private theorem sub_14NNNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1312768 3 383 sub_14NNNYNN = true := by decide +kernel

private noncomputable def sub_14NNNYN : AttachEnum :=
  (.split 9 sub_14NNNYNY sub_14NNNYNN)

private theorem sub_14NNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1312768 3 895 sub_14NNNYN = true := by
  unfold sub_14NNNYN
  exact joinPieces sub_14NNNYNN_ok_lit sub_14NNNYNY_ok_lit (by rfl)

private noncomputable def sub_14NNNY : AttachEnum :=
  (.split 10 sub_14NNNYY sub_14NNNYN)

private theorem sub_14NNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1312768 3 1919 sub_14NNNY = true := by
  unfold sub_14NNNY
  exact joinPieces sub_14NNNYN_ok_lit sub_14NNNYY_ok_lit (by rfl)

private noncomputable def sub_14NNNN : AttachEnum :=
  (.skipNonCanon false 9)

private theorem sub_14NNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1310720 2 2047 sub_14NNNN = true := by decide +kernel

private noncomputable def sub_14NNN : AttachEnum :=
  (.split 11 sub_14NNNY sub_14NNNN)

private theorem sub_14NNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1310720 2 4095 sub_14NNN = true := by
  unfold sub_14NNN
  exact joinPieces sub_14NNNN_ok_lit sub_14NNNY_ok_lit (by rfl)

private noncomputable def sub_14NN : AttachEnum :=
  (.split 12 sub_14NNY sub_14NNN)

private theorem sub_14NN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1310720 2 8191 sub_14NN = true := by
  unfold sub_14NN
  exact joinPieces sub_14NNN_ok_lit sub_14NNY_ok_lit (by rfl)

private noncomputable def sub_14N : AttachEnum :=
  (.split 13 sub_14NY sub_14NN)

private theorem sub_14N_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1310720 2 16383 sub_14N = true := by
  unfold sub_14N
  exact joinPieces sub_14NN_ok_lit sub_14NY_ok_lit (by rfl)

noncomputable def sub_14 : AttachEnum :=
  (.split 15 sub_14Y sub_14N)

private theorem sub_14_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1310720 2 49151 sub_14 = true := by
  unfold sub_14
  exact joinPieces sub_14N_ok_lit sub_14Y_ok_lit (by rfl)

theorem sub_14_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 1310720 2 49151 sub_14 = true := by rw [forb0Lit_eq]; exact sub_14_ok_lit

end CertAttachK12L27
