module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertAttachK11L25_C29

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

private noncomputable def sub_11YY_part1 : AttachEnum :=
  (.split 11 (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 1578823656432484655206230621715169351)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1536921890466213822329957897024503879)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 89202995499356986350553362989353897373007959)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 83117995745609929283074628483285063)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 45671926507228146992581974074289815849765240919)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 10385606354442006143416450478374983)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 168791230310722002165048786807291975)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1526537296807172901490246140311044167)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2093146691802458177838835656879177799)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 11440630829222840655914076908048922702439317591)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 5753592793577098542937276352294166819215835223)) (.skipNonCanon false 26)) (.skipNonCanon false 19)))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.skipNonCanon true 20)) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 172158554990456650322102346073319211079)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 22835963423710128635137551885120765965862371415)) (.skipNonCanon false 26)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 68507889420111026046815208876829371795978059863)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 24264605105804425455730051419516929247773982807)) (.skipNonCanon false 25)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 63803432480014335839831297967208005703)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 205545968665353670185397380455630504635881488471)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 23549587185124930553722433559065623781184372823)) (.skipNonCanon false 26)) (.skipNonCanon false 16))) (.skipNonCanon false 16)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 44601498539881549225018948880729714123538519)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 98364211003429443114997716088567955527)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11417982606110073438197024482623621176654757975)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 401500887929457705253407192719165216557957207)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 97816817944672830581751715885698239053718618199)) (.skipNonCanon false 26)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 2077933874072528534348633435427897415)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 382943576032256142358495723057117855815)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 34610756888858836457729750965451608669405380695)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 85267940573471156755222640417349566535)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 348547518322955046050964067823509685469271)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 10385607592382044996451157660270663)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 91991105676756661222127518644976550289670231)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 91343853015273351297728028556004210551802757207)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365420011229243481885325454385358724725826846807)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 4376521787869004718721416039115070727871725655)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 92419951443598219410312349242631081547605803095)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 47891045144326760807585141616019292569301549178159207)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 401413419064426437635868888213260483769729111)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 23909186956522830169248595511257257099682447447)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 4181900345643043193607136888812950268215383)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.skipNonCanon false 14))) (.skipNonCanon false 14))))))

private theorem sub_11YY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 614400 4 2559 sub_11YY_part1 = true := by decide +kernel

private noncomputable def sub_11YY_part3 : AttachEnum :=
  (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 340284963195882120780445982522383466567)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 22639753914188198694881934886410846279)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 21042526550801597153456425795655)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 45526100433242270904876582783080267847)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1394182073175394930224643238771887825813591)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 33989424605463879522083102063303065671)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 194819310071010027815480881654709191433817096279)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1605653688282980587741648446873418411272110167)) (.skipNonCanon false 26)) (.skipNonCanon false 19))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 510488454266092056853041796072176418887)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 510468983042210239938226400928809025607)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 703255072085499366906309880757415051335)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 194819310054398592399140869932109455301540380759)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 763800618777780385198404877983182404438786135)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5720838066966621084612500157397483561483763799)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 1501344766492463934162790872285970503)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 171561276824670242997293114869829664839)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 33241449825190728431798376140739117127)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 766425244306763515582764002154663379015)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 383123956668059833356548154935781572151803571863814247)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 766247771152851611084845571932681036192206428702310503)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 85080997618998661523801606893723189319)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 50177020016595297968346691342563647754862679)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 747075644897240864788814701817193863853572183)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1650255177922940049268064179160364623137341527)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 91745265833199323313781301749355703453133373527)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 131858705182215376813325402845895393351)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 91701012793485162254467496864907930123062411351)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 178406029379361449716005057001221279224889431)) (.skipNonCanon false 26)) (.skipNonCanon true 4)) (.done 7 .triv)) (.skipNonCanon false 16)))))))

private theorem sub_11YY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 608256 4 895 sub_11YY_part3 = true := by decide +kernel

private noncomputable def sub_11YY_part4 : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 5320806332140795321479052245281996871)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159429236721170610271448850206919412883836476629975143)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 386117223258138530273307612055242252244830993531338855)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 3064991629973297685384478310375277920427406805067825255)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 90720480749966189431739318884640030791)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2854495410667293219271633573049936717112606807)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 63886082050756956206944182298417889351)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 11417981586924629676793666311418710279886798935)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 388211394556350035910714526222284882840270340183)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159429231552972910662595122728457894600955036435480679)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 735924615563308323285373130242970696591933527)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159429243015555985076436206138954230048412807373783143)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 45772279863021045577138200768428456475486650455)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5708991111130930828749703683569140837526863959)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 134501413354195485875565457511045764556980311)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 182776918666469414518465338759985235641226494039)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159429430826878638883579182485810176415332541164159079)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 11972804150929511241034372758415938663984521172025447)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 274031557033449995739214029369390486721504804951)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 182710354064741619956003633243278054289343381591)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 408072995212907434819663985914579648583)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)]))))

private theorem sub_11YY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 606208 3 1023 sub_11YY_part4 = true := by decide +kernel

private noncomputable def sub_11YY_part2 : AttachEnum :=
  (.split 11 sub_11YY_part3 sub_11YY_part4)

private theorem sub_11YY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 606208 3 3071 sub_11YY_part2 = true := by
  unfold sub_11YY_part2
  exact joinAttachSplit sub_11YY_part4_ok_lit sub_11YY_part3_ok_lit (by rfl)

private noncomputable def sub_11YY : AttachEnum :=
  (.split 13 sub_11YY_part1 sub_11YY_part2)

private theorem sub_11YY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 606208 3 11263 sub_11YY = true := by
  unfold sub_11YY
  exact joinAttachSplit sub_11YY_part2_ok_lit sub_11YY_part1_ok_lit (by rfl)

private noncomputable def sub_11YNY : AttachEnum :=
  (.split 11 (.split 10 (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 61859941136706746666880426049607)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 713623931434290969852403632203685284695507031)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 752944904428687005419405693885087815)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1331824822682812210125043608375525447)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 65132821465442958051624412627819561031)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 766972342692272461655395166911069159495)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 44544716691467983053238157047700652103)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 6129982186307881977430990131174833125669753336136466535)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 22861051784190702065252403579795458755719659607)) (.skipNonCanon false 26)) (.skipNonCanon false 19))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1334461848861659481997735103287001159)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 92414985384148447860054189420112097130550657111)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 22300757837920806868545797214433272981356631)) (.skipNonCanon false 25)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 65506017802345994768543316990074814535)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 914330575072261819262810379884352529529569367)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1428729326375096169058034637771263840501629015)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23549586953574827486540171663772330013284106327)) (.skipNonCanon false 26)) (.done 7 .triv)) (.skipNonCanon false 17)))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 11994246626425243501810933079038492743)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 4165522175783798110694807032599937095)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 735925272288361691085258471241074709867200599)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 33241126005375036238984240040903901255)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 51984828451833813637272969937420359)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 23694712673214852247514741414516890028998743)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 11972667932370261688594889126887306997511880513159271)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1414942132608315013941506354691178567)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 364416345600297677679468360492930039879)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 178580529187964547880232903706263729146429527)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22301425862567839398863952169564554690822231)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 97058674126839784854760107975685177415)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1393811218201366664551847216408021698084951)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 92079777331476954476771839734758243959700455511)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 340639398303850100132635698792649719879)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon false 16))))))) (.split 10 (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 11979969433112143427593940787779534919)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1021014593027601901594679130470260670535)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 182866110651942299939938384352640732430778564695)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 571077483069440575758883980422220305583554625623)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 44570718739921529418635065438085578823)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 24519928653946212477912653327160088289653519126318547047)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 1630829116902286207327075689486265973704491095)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1331824901913392428450998695893663815)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 178406155847830551375148520283094045057089623)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 22835963850600088917170710574277812445165650007)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1430035987895890581666185210163899748976689239)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 383123886655219409853842473196074708659933625768804455)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23549935402718555002670551035695983977780740183)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 713624017254309489562184403822781963427643479)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383124262021732321689646098254729492640350170765131879)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 19270631444726357307692384234995925343106039895)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 47099174901577740551514178625923505008177840215)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 194105686222715169409037883966267966135694000215)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 1538751515755662906837217505119184580701061207)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 68686295554426866731326307387509178899976683607)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 713624612175594040621107965218285618984910935)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 97044029281323462439155380920241356871)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_11YNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 598016 3 3583 sub_11YNY = true := by decide +kernel

private noncomputable def sub_11YNN_part1 : AttachEnum :=
  (.split 10 (.split 9 (.split 8 (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32679070277362849686213320169271241211991)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 366089033540644301255794417371447478809249448023)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 365375431451095156364704029811210059520923926615)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 8362804871098643049337543674577377416118359)) (.skipNonCanon false 24)))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123890931038171720849324576647222792468819631341671)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 383123902393621374592156224426369990808192795892973671)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 4490098405660126977900473404622937606470341340889191)) (.skipNonCanon false 26)) (.skipNonCanon false 19)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365375475040785552186932777729795852359217184855)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 17862897414778947364331241599733326981382537303)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 548063179366907588415383200485445151306035494999)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160177520408012256562624996775439061435797908097073255)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 350918828911444767652913446380118212679)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 713624027838074686132621774626100697729859671)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 373554606459477833826071131087246983239)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 33040620292495244193955627770300123840599)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 377507015061025630603908782380562081482027827287)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 411047357310660167272497097801648380567491182679)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123902343466305231243812659298385817364240943546471)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1427248236360210157815199205205904739115991127)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366089033551595626043060585294301634080586858583)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 406755449717471185023044693898333192263)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1093433763942071968936843660725293578938679383)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 95497365177276711591573143479907947043291223)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32679070277798580419898383831129098027095)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 32764307022592247931553455451393237712983)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 188396717897154096229620239385728900315253047383)) (.skipNonCanon false 26)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2993520728684833288119954142767270252597954639036519)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 364220478372145475701404829830599606343)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5798259789036857057565572544139557380726718551)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 1444321713459693672898971207192878477199540311)) (.skipNonCanon false 24)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 70203094685127782231032871187786584667056504919)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 22301426435708168742650942050123589819564119)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 33040620292494625224231349157576129904727)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))))

private theorem sub_11YNN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591872 3 1919 sub_11YNN_part1 = true := by decide +kernel

private noncomputable def sub_11YNN_part6 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4181457516001343707122734932379375023620183)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1496579817498654841170468825952567143290659410739303)) (.skipNonCanon false 25))) (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 3 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 2 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 20 (.split 0 (.split 1 (.split 7 (.split 8 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 49876253404485240421184445865037183257670709628575003309466726887891491707263419433069721307514739334355237523654833406523911938471123064806160570232836413355667277527685596791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 7 (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 11031708662181604221711220157902275604000306491225488982202230164516692293366985801827009816189136369656280963225115483319431680537658197111))) (.split 26 (pinCover (nat_lit 311933389028799238424858761028618673085933831764257612175897565178855974434518025241758265864162756341264531948278627722973453739262514439341686075185281640656766054485396693953727749592664169554250468828307327095)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 58668149861792707387348866405897757734515476628474898101767658604976227660130346533650071207892900709395150236041802457725426782611642667909173919071957629729631718959324071543)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238445185281603738000769812936692542327792005012313515049848004350709177112137325908678668060409227120175903370314267311067444194019981381910510298423172945777685381739745806020059707653188186867831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238424858761028618673085933831764257612175897565178855974434518025241758265864162756341264531948278627722973453739262514439341686075185281640656766054485396693953727749592664169554250468828307327095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238424858761028618673085933831764257612175897565178855974434519072951159581460997062756095741764682273638082576008256327156827338757957494548195089088890492802381855991180508451102786664224836356215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737046217189660468512513104451352419238879126992162081982273021182087399885065614044701233379826931244872783805666411387640672789040848499997290862002467035609002442101666111348541232984349244400612689905783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238424858761028618673085933831764257612175897565178855974434518025241758265864162756341264531948278627722973453739262514439341686075185281640656766054485396693953727749592664169554250468828307327095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 .skipTie (pinCover (nat_lit 11031666429618729131456439009011392096366359188425732608062942616548816381904333642024055928512115611302581413423730083600997614167920542839))) (.split 26 (pinCover (nat_lit 58668149861792707387348866405897757732823446917255243294220803305145504450738840686256796250519367995179845140331776917179876991351794688588419685991162483152877983076926883447)) (.done 7 .triv))) (.split 18 (.split 26 (pinCover (nat_lit 58654399433639368092166973053136005792834058796802167085210847593208478524201685487981165188537898971268202891935613525722912999124111251466353022581294032651871261520883680887)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986759661840785662905199192055845066831832606627053343971836840880462037281158622909961040495325679719334392459712763501415626896060619786153508556341671050159691615485311798806391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986759661840785662905199192055845066831832606627053343971836196254850595453694793595855404219969486280815598413796827186097466972004396905200154649331266025327704240632912757196663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986759661840785662905199192055845066831832606627053343971836196254850595453694793664208032331858492203975689613016489749825015525619137100442979713833951246088101306974557537109879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 115318582767839953925193845512210770113742110145414144327993992279188403263502857913755557423969039748504377409269687948019642432329459210845788740679599668069456666948072024809674138399078418295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247515593441268098374364690448291827450262608961311454639389860000338542471595344969957978699425554782898859601973359475047585251640529890087082874803484840495694588062323791491430487524181879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 10892109989634355688216347947131142018766572007674206700974838215472222207494812302084124173743761022958089838663381737616993248238274675831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279543222316059336301115289548459223046174976650285291629566855112110871468568132208982196120110808399894001465074764716573047926762917178277999329474374788482490675814867271003068809689040759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 135274804961526623172937298714652377245231284059768345741007831784759183154374201043307727397070740145228086612602284825937811853074690090481458356526524430720275693079310883294617524097703806839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 58666252118685868624523073218525729284225363909761576936624556452443640501837680639988849230787737947672058850481428695831018777889920102537392440648210559792384189883055933047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_11YNN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591744 6 7 sub_11YNN_part6 = true := by decide +kernel

private noncomputable def sub_11YNN_part8 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6422614978728193333787654345435213071251406935)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 13558854144089786577567247342260108492149030999)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 548063876299381125044752503412429664002987196503)) (.skipNonCanon false 26)) (.done 7 .triv)))

private theorem sub_11YNN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591624 6 7 sub_11YNN_part8 = true := by decide +kernel

private def sub_11YNN_part12_trie : Trie := ⟨12146425446121145534832526118468345560378880627050514742987025283260363554719374427379866330763273785986113272610376914230054445655240122651003595574884069398231491330367630398242807864219967720865131225519370120005691450446106932369344850854787309235313965370431994299396949806787844983034301316548504648849828273776226776034562886571754146871622736886209193073880747278190595369797274251934810337724891930605322744092051704166974864822933268767640722307592455470133826032008377611030822089736347005063583864⟩

private noncomputable def sub_11YNN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 32 1 8388824 sub_11YNN_part15 = true := by decide +kernel

private noncomputable def sub_11YNN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 8 1 197652 sub_11YNN_part17 = true := by decide +kernel

private noncomputable def sub_11YNN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 16 1 16842820 sub_11YNN_part19 = true := by decide +kernel

private noncomputable def sub_11YNN_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 64 1 4718976 sub_11YNN_part21 = true := by decide +kernel

private noncomputable def sub_11YNN_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 128 1 2883841 sub_11YNN_part23 = true := by decide +kernel

private noncomputable def sub_11YNN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 16384 1 4304896 sub_11YNN_part25 = true := by decide +kernel

private noncomputable def sub_11YNN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 32768 1 2433024 sub_11YNN_part27 = true := by decide +kernel

private noncomputable def sub_11YNN_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 8192 1 8394753 sub_11YNN_part29 = true := by decide +kernel

private noncomputable def sub_11YNN_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 4096 1 16780290 sub_11YNN_part31 = true := by decide +kernel

private noncomputable def sub_11YNN_part33 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 2048 1 33686532 sub_11YNN_part33 = true := by decide +kernel

private noncomputable def sub_11YNN_part35 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 16777216 1 113246208 sub_11YNN_part35 = true := by decide +kernel

private noncomputable def sub_11YNN_part37 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 8388608 1 39911424 sub_11YNN_part37 = true := by decide +kernel

private noncomputable def sub_11YNN_part39 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 4194304 1 3212292 sub_11YNN_part39 = true := by decide +kernel

private noncomputable def sub_11YNN_part41 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 2097152 1 1835265 sub_11YNN_part41 = true := by decide +kernel

private noncomputable def sub_11YNN_part43 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 33554432 1 67896833 sub_11YNN_part43 = true := by decide +kernel

private noncomputable def sub_11YNN_part45 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 311871094985523921754036765407736890825098003162714949858682080677283223150834308894148471935611004151278429253175480315116549912525658031626853564492041981456574631307689135950163084616240660369697289083452721271))) (.split 26 (pinCover (nat_lit 25115495675185019559033866261668914408663828958432809406659514614733126904952061589191084772601597463849790632008734103115078988206709028919170775738989217143)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 25116406980417444893921318717021604127525651357863665270781993193519395786719989263100145549679530372480816220821816631305334250455549747244506640985678218615)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25061094888280901893408756914531749746567017969758165970658065736083827348816229915471367540183549524519867155680864173190810092500340264395997604617693365623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25116406980417444893921318717021604127526116789296667280119709254195286242101594670605591718338629175711009230004058027398226225104544458174677108094143628663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656433654439105170282262979019495941032286752909364750978202527847013845215303763048823396239362430736154384939225768848046548487025601453640963598272540627615076681891513975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25116406980417444893921318717021604127526116789296667280119580620292822602272496938975018031033314494031560492171390330148141049648226226330685802167684629879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25116406980417444893921318717021604127526116789296667280119580620292822602272496938975018031033314494031560492171390330148141049687840307587817970827017651575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11YNN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 1048576 1 68027139 sub_11YNN_part45 = true := by decide +kernel

private noncomputable def sub_11YNN_part47 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497620695366322216343236462877874317403818211126335630747583321926289001111806356657849590925158822267737513538220203332506754891688520149183194415615300970440767786697891055991))) (.split 19 (pinCover (nat_lit 11034229540201470286072993565248824318742807294961693401847452086786534915805731494802222454958625030785332213546920534743285449257715762295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1658518908368901586448965702305069357183129003440941694868664347671930858484861126774909318929797182898244343406945374192121353768033068032401420100536272837870860642548667114989337536565260104743774265152262131952921819518117536546529402540101012087)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383179486674597073891624806048461094173302854730007148795664246029089383474662966249142631864790076944549950587802851888540583866239266558223092544783969749367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383179486674597073891624806048461094173302864732017876994189582634136285065105475817855878540762406598977266024113142985639418603350354829697490157012996131191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21689014826947690270505846028528582302712031273774698924762975064638456863116983818988661638719669798180997004744587378424680966165265944392029588443498218871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313994574870144575497622629522064937383179486674597073891624808887718183916987918672494914278334530635914044579244395926414007833581729249872366917406934436373723755986726591846019640692361464183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913385022101209446507994297831708496242564260039370255149269902764840497606668594517070709874657952861646812550898290385808122011921450034711035100860385861108059344606980318987953658819315575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11YNN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 67108864 1 919299 sub_11YNN_part47 = true := by decide +kernel

private noncomputable def sub_11YNN_part50 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380755022752981372997279444708627245629038244533106840753456242687384174426116387534705579156289445200777935580313879076844608945617883777291868721494949890167)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360133875930407838337530829629937497237193327613097487493526278952901407112193420352152900611406696621384432295042766522547832622756356963986531112188797100549218318533733844855))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031061037410647645414465564954868256220852790641208792556378638019384853880233395657216297313766708767071571777511740198951763470550368332286260493582669804084571388517818288310391)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380756692899232068048814010393799006989287255251417267166265656876491559604361038283409260397903872269677729404325469523575952682233758365500680350628812687479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194430459012277810042937191230954590733361829916647070892697132132444825248586353888985462344116143479)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380755022752981372997279444708627245629037277928912661195041255532586405828130770347747704076630385368300234098443073877851076169100551295922909693554073274487)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194019805083145960151832299068803690641646550320352063102934029530619865250528137040103888880273524087)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807537909562033066975816585694873482591989746093462871352547386934592332305209034103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968137687486758356612676572113618731366177381770886913210349763192925676337898175717029199782278992027976480619459324191464045392034070796655412821117647052008110192195012727)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772970498694756950273624588313678939630194439002830051191197859661796598744883620038427442520309157000258163125368809073266332004996726457719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455185079638554306763824746221506470816608869694928670323492565340023432501778036360567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847685646584225113819112438272743785777620474734836183335843179881764481782347369350519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667281137219881772993763295503534436496779957041641637937614616415999963465305456054511974094550170033523200703702123171147855181392035528905977176064591223))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380755022752981372997279444708627245629038244533106840753456166328071065021750033475841592063700184416878939081663722887676476601732994308083887415399520143479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545723359765755347918109615603608100021550991825262868922872644570475017333430665687801778301336227959697927940695992244520523289406574159588196138508182685559)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907546773258484953082011746475926397046058051053970734475064016017299707693682389490870970059545276843383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496768562763202434262925262215132650232645938705774110455367404570396873854445796632044975306760498743410259970942371191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496779957041641637937614616415999963465303574885374716289640925378340969438303373501535011365958110782016917717363262839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613596725689219240794484845596643971632513679333204154307383316977906454900750926826363748050895409469127845824969351154330745498058537080450211535943435639))) (.split 19 (pinCover (nat_lit 268269509772018177816239294881491057319958065059816980182079277956617164351536153301102298036963534732178191683555175450751073077877958628502241117549018967125763119130578792843028547044666021440967199774728521847)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50455886917579491644114825073596548366763510402122487334993953452869242215416371385969579456749984926849980829129044779752855021061152033727152720373014639128928385928566736503)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613596725689219240794439418869542919732058061489814700059757140251972766365937477481534853249043649050326364644293342457518092364805948184680258580585186679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475761196108888444693210385215691483837566472768971963306139870133031752510705832093867199222807118698489520448442272200416644063108438634645733758721371036255863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613596725689219240794484845596643971632513679333204154027475500270313170048292913266643461767658311712362839887232713857870885264289254571215106571662067063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475761196108888444693210387444529007663137205895091562045886219290131968580004710003688778805130376639482565267454386804054400315642036601807857107436449886701175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11YNN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 3 2 984836 sub_11YNN_part50 = true := by decide +kernel

private noncomputable def sub_11YNN_part51 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143841283753087154464408410620455116067319237615406189969227013703862558789345167345015))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380755022752981372997279444708627245629038244533106840753456242687384174426116383829415262668244099945053080822324601164711579129819854321309071866716165245047)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 311861483141319620830371436937896499939278686030140242823748908363889194988842985578335104007728146274307214706968632359838619297773216010707280190056463556874160381737594248305320775915277130274122753823103584375)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005522953463094114985472393576804907222521882351575455306470303742325569606558860036314586138561606709377316093761114966788836389809096055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436495813352847462079522216825402145847807539733683212297216252596764546009592952182641077748091569655010780246026547692919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491005568380190195166885928011420194361470148059077509143719893087899135658626597981925272297789545703625482976625817928919202454733394609527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772993763295503534436496779957041641637937614616415999963465305456054511974094550170033523200703702123171147855181392035528905977176064591223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115211407389778586985623275708603877417943909973757449359562699490465857649253625824052606088404651275548621593115934882708008428295021815392987431705898348530526721114347066644013028838191728503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11YNN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 1 1 984836 sub_11YNN_part51 = true := by decide +kernel

private noncomputable def sub_11YNN_part49 : AttachEnum :=
  (.split 1 sub_11YNN_part50 sub_11YNN_part51)

private theorem sub_11YNN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 1 1 984838 sub_11YNN_part49 = true := by
  unfold sub_11YNN_part49
  exact joinAttachSplit sub_11YNN_part51_ok_lit sub_11YNN_part50_ok_lit (by rfl)

private noncomputable def sub_11YNN_part52 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660718685991978964561564819850067409808181025380657649856224444358905545258062794786167))) (.split 19 (pinCover (nat_lit 268280435614297204188675569766475553904686968866059278638652551177422999464222798103310034494694222146446867266751260504943595830589430079024111275010982564610716503993823905087032455925011448730809361107748653175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185248878616832098883323519728676409314492720899420218066536444664874718355368184944637382184039176134985492160352202949274947640818838545696119)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965416412525694880766669981021023079841056765986730674343488084177387779225482937765158743681655603717334625215890973054337687595618715895159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185247406722012654946347050449950064839439586766922938517646704095893645731982999756970044415947050915391067036959801072337400648777880396957047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501704660130239378411977615586848660597295326790945755783007211537566038651333468876942863623248583962188923451022050679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185247406722012654946347051426707778926296433026178924741318412733506071914466586784528524254510563845462286999729917758006744081850679289775479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613545158598798072227515980587274465367158227418003232725692350459640397496125241272084354035764203099097494722874620944091013868982394550940407073889912183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822016432445993723270113743895331013024994242553427993775339320200021361324140826418496104540141210959240205492796609636822504384935096288631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11YNN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 984838 sub_11YNN_part52 = true := by decide +kernel

private noncomputable def sub_11YNN_part48 : AttachEnum :=
  (.split 0 sub_11YNN_part49 sub_11YNN_part52)

private theorem sub_11YNN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 984839 sub_11YNN_part48 = true := by
  unfold sub_11YNN_part48
  exact joinAttachSplit sub_11YNN_part52_ok_lit sub_11YNN_part49_ok_lit (by rfl)

private noncomputable def sub_11YNN_part46 : AttachEnum :=
  (.split 26 sub_11YNN_part47 sub_11YNN_part48)

private theorem sub_11YNN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 68093703 sub_11YNN_part46 = true := by
  unfold sub_11YNN_part46
  exact joinAttachSplit sub_11YNN_part48_ok_lit sub_11YNN_part47_ok_lit (by rfl)

private noncomputable def sub_11YNN_part44 : AttachEnum :=
  (.split 20 sub_11YNN_part45 sub_11YNN_part46)

private theorem sub_11YNN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 69142279 sub_11YNN_part44 = true := by
  unfold sub_11YNN_part44
  exact joinAttachSplit sub_11YNN_part46_ok_lit sub_11YNN_part45_ok_lit (by rfl)

private noncomputable def sub_11YNN_part42 : AttachEnum :=
  (.split 25 sub_11YNN_part43 sub_11YNN_part44)

private theorem sub_11YNN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 102696711 sub_11YNN_part42 = true := by
  unfold sub_11YNN_part42
  exact joinAttachSplit sub_11YNN_part44_ok_lit sub_11YNN_part43_ok_lit (by rfl)

private noncomputable def sub_11YNN_part40 : AttachEnum :=
  (.split 21 sub_11YNN_part41 sub_11YNN_part42)

private theorem sub_11YNN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 104793863 sub_11YNN_part40 = true := by
  unfold sub_11YNN_part40
  exact joinAttachSplit sub_11YNN_part42_ok_lit sub_11YNN_part41_ok_lit (by rfl)

private noncomputable def sub_11YNN_part38 : AttachEnum :=
  (.split 22 sub_11YNN_part39 sub_11YNN_part40)

private theorem sub_11YNN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 108988167 sub_11YNN_part38 = true := by
  unfold sub_11YNN_part38
  exact joinAttachSplit sub_11YNN_part40_ok_lit sub_11YNN_part39_ok_lit (by rfl)

private noncomputable def sub_11YNN_part36 : AttachEnum :=
  (.split 23 sub_11YNN_part37 sub_11YNN_part38)

private theorem sub_11YNN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 117376775 sub_11YNN_part36 = true := by
  unfold sub_11YNN_part36
  exact joinAttachSplit sub_11YNN_part38_ok_lit sub_11YNN_part37_ok_lit (by rfl)

private noncomputable def sub_11YNN_part34 : AttachEnum :=
  (.split 24 sub_11YNN_part35 sub_11YNN_part36)

private theorem sub_11YNN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134153991 sub_11YNN_part34 = true := by
  unfold sub_11YNN_part34
  exact joinAttachSplit sub_11YNN_part36_ok_lit sub_11YNN_part35_ok_lit (by rfl)

private noncomputable def sub_11YNN_part32 : AttachEnum :=
  (.split 11 sub_11YNN_part33 sub_11YNN_part34)

private theorem sub_11YNN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134156039 sub_11YNN_part32 = true := by
  unfold sub_11YNN_part32
  exact joinAttachSplit sub_11YNN_part34_ok_lit sub_11YNN_part33_ok_lit (by rfl)

private noncomputable def sub_11YNN_part30 : AttachEnum :=
  (.split 12 sub_11YNN_part31 sub_11YNN_part32)

private theorem sub_11YNN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134160135 sub_11YNN_part30 = true := by
  unfold sub_11YNN_part30
  exact joinAttachSplit sub_11YNN_part32_ok_lit sub_11YNN_part31_ok_lit (by rfl)

private noncomputable def sub_11YNN_part28 : AttachEnum :=
  (.split 13 sub_11YNN_part29 sub_11YNN_part30)

private theorem sub_11YNN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134168327 sub_11YNN_part28 = true := by
  unfold sub_11YNN_part28
  exact joinAttachSplit sub_11YNN_part30_ok_lit sub_11YNN_part29_ok_lit (by rfl)

private noncomputable def sub_11YNN_part26 : AttachEnum :=
  (.split 15 sub_11YNN_part27 sub_11YNN_part28)

private theorem sub_11YNN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134201095 sub_11YNN_part26 = true := by
  unfold sub_11YNN_part26
  exact joinAttachSplit sub_11YNN_part28_ok_lit sub_11YNN_part27_ok_lit (by rfl)

private noncomputable def sub_11YNN_part24 : AttachEnum :=
  (.split 14 sub_11YNN_part25 sub_11YNN_part26)

private theorem sub_11YNN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217479 sub_11YNN_part24 = true := by
  unfold sub_11YNN_part24
  exact joinAttachSplit sub_11YNN_part26_ok_lit sub_11YNN_part25_ok_lit (by rfl)

private noncomputable def sub_11YNN_part22 : AttachEnum :=
  (.split 7 sub_11YNN_part23 sub_11YNN_part24)

private theorem sub_11YNN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217607 sub_11YNN_part22 = true := by
  unfold sub_11YNN_part22
  exact joinAttachSplit sub_11YNN_part24_ok_lit sub_11YNN_part23_ok_lit (by rfl)

private noncomputable def sub_11YNN_part20 : AttachEnum :=
  (.split 6 sub_11YNN_part21 sub_11YNN_part22)

private theorem sub_11YNN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217671 sub_11YNN_part20 = true := by
  unfold sub_11YNN_part20
  exact joinAttachSplit sub_11YNN_part22_ok_lit sub_11YNN_part21_ok_lit (by rfl)

private noncomputable def sub_11YNN_part18 : AttachEnum :=
  (.split 4 sub_11YNN_part19 sub_11YNN_part20)

private theorem sub_11YNN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217687 sub_11YNN_part18 = true := by
  unfold sub_11YNN_part18
  exact joinAttachSplit sub_11YNN_part20_ok_lit sub_11YNN_part19_ok_lit (by rfl)

private noncomputable def sub_11YNN_part16 : AttachEnum :=
  (.split 3 sub_11YNN_part17 sub_11YNN_part18)

private theorem sub_11YNN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217695 sub_11YNN_part16 = true := by
  unfold sub_11YNN_part16
  exact joinAttachSplit sub_11YNN_part18_ok_lit sub_11YNN_part17_ok_lit (by rfl)

private noncomputable def sub_11YNN_part14 : AttachEnum :=
  (.split 5 sub_11YNN_part15 sub_11YNN_part16)

private theorem sub_11YNN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217727 sub_11YNN_part14 = true := by
  unfold sub_11YNN_part14
  exact joinAttachSplit sub_11YNN_part16_ok_lit sub_11YNN_part15_ok_lit (by rfl)

private theorem sub_11YNN_part12_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11YNN_part12_trie [591623] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591623 8 0 (.pin (.branch (some sub_11YNN_part12_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11YNN_part12 : AttachEnum :=
  (.pin (.branch (some sub_11YNN_part12_trie) [] sub_11YNN_part14))

private theorem sub_11YNN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591623 8 0 sub_11YNN_part12 = true := sub_11YNN_part12_branch sub_11YNN_part14 sub_11YNN_part14_ok_lit

private noncomputable def sub_11YNN_part53 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11YNN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591622 7 0 sub_11YNN_part53 = true := by decide +kernel

private noncomputable def sub_11YNN_part11 : AttachEnum :=
  (.split 0 sub_11YNN_part12 sub_11YNN_part53)

private theorem sub_11YNN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591622 7 1 sub_11YNN_part11 = true := by
  unfold sub_11YNN_part11
  exact joinAttachSplit sub_11YNN_part53_ok_lit sub_11YNN_part12_ok_lit (by rfl)

private noncomputable def sub_11YNN_part54 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591620 6 1 sub_11YNN_part54 = true := by decide +kernel

private noncomputable def sub_11YNN_part10 : AttachEnum :=
  (.split 1 sub_11YNN_part11 sub_11YNN_part54)

private theorem sub_11YNN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591620 6 3 sub_11YNN_part10 = true := by
  unfold sub_11YNN_part10
  exact joinAttachSplit sub_11YNN_part54_ok_lit sub_11YNN_part11_ok_lit (by rfl)

private noncomputable def sub_11YNN_part55 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11YNN_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591616 5 3 sub_11YNN_part55 = true := by decide +kernel

private noncomputable def sub_11YNN_part9 : AttachEnum :=
  (.split 2 sub_11YNN_part10 sub_11YNN_part55)

private theorem sub_11YNN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591616 5 7 sub_11YNN_part9 = true := by
  unfold sub_11YNN_part9
  exact joinAttachSplit sub_11YNN_part55_ok_lit sub_11YNN_part10_ok_lit (by rfl)

private noncomputable def sub_11YNN_part7 : AttachEnum :=
  (.split 3 sub_11YNN_part8 sub_11YNN_part9)

private theorem sub_11YNN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591616 5 15 sub_11YNN_part7 = true := by
  unfold sub_11YNN_part7
  exact joinAttachSplit sub_11YNN_part9_ok_lit sub_11YNN_part8_ok_lit (by rfl)

private noncomputable def sub_11YNN_part5 : AttachEnum :=
  (.split 7 sub_11YNN_part6 sub_11YNN_part7)

private theorem sub_11YNN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591616 5 143 sub_11YNN_part5 = true := by
  unfold sub_11YNN_part5
  exact joinAttachSplit sub_11YNN_part7_ok_lit sub_11YNN_part6_ok_lit (by rfl)

private noncomputable def sub_11YNN_part56 : AttachEnum :=
  (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3448114978367669003954865260164880993858012598248079463)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 11 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 4095494243435600945978242926396861597653773605703971623999796545004203621199994009538182158280971490088983895525349720951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 .triv) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 4115500306658628125828831638195064206306699475060945428883529159932473665410400557545696100425534855057625803923183960951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 17 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 11032049029578830471825256548846739538793468040294117272634269675579441375250398054281365054298393949397735341862848399495992164326144279671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11YNN_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591360 4 159 sub_11YNN_part56 = true := by decide +kernel

private noncomputable def sub_11YNN_part4 : AttachEnum :=
  (.split 8 sub_11YNN_part5 sub_11YNN_part56)

private theorem sub_11YNN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 591360 4 415 sub_11YNN_part4 = true := by
  unfold sub_11YNN_part4
  exact joinAttachSplit sub_11YNN_part56_ok_lit sub_11YNN_part5_ok_lit (by rfl)

private noncomputable def sub_11YNN_part57 : AttachEnum :=
  (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 49039857354183196477249121541315821206627741438922784871)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 24976835665133985318526696201540279680872415319)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 49039857525363716607831913889617406735720742332535013479)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11418014259287067626210133145704963286169026647)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)])))

private theorem sub_11YNN_part57_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 590848 3 447 sub_11YNN_part57 = true := by decide +kernel

private noncomputable def sub_11YNN_part3 : AttachEnum :=
  (.split 9 sub_11YNN_part4 sub_11YNN_part57)

private theorem sub_11YNN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 590848 3 959 sub_11YNN_part3 = true := by
  unfold sub_11YNN_part3
  exact joinAttachSplit sub_11YNN_part57_ok_lit sub_11YNN_part4_ok_lit (by rfl)

private noncomputable def sub_11YNN_part58 : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 91345943053382568475833343844960860332962807895)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5851721115331245890641532230255410151710959927399)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 12850804517876801098415529473841802787114516567)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6422614957711398401662080342424614475303747671)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,2),(1,17),(1,68),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,256)])))

private theorem sub_11YNN_part58_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 589824 2 1023 sub_11YNN_part58 = true := by decide +kernel

private noncomputable def sub_11YNN_part2 : AttachEnum :=
  (.split 10 sub_11YNN_part3 sub_11YNN_part58)

private theorem sub_11YNN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 589824 2 2047 sub_11YNN_part2 = true := by
  unfold sub_11YNN_part2
  exact joinAttachSplit sub_11YNN_part58_ok_lit sub_11YNN_part3_ok_lit (by rfl)

private noncomputable def sub_11YNN : AttachEnum :=
  (.split 11 sub_11YNN_part1 sub_11YNN_part2)

private theorem sub_11YNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 589824 2 4095 sub_11YNN = true := by
  unfold sub_11YNN
  exact joinAttachSplit sub_11YNN_part2_ok_lit sub_11YNN_part1_ok_lit (by rfl)

private noncomputable def sub_11YN : AttachEnum :=
  (.split 13 sub_11YNY sub_11YNN)

private theorem sub_11YN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 589824 2 12287 sub_11YN = true := by
  unfold sub_11YN
  exact joinPieces sub_11YNN_ok_lit sub_11YNY_ok_lit (by rfl)

private noncomputable def sub_11Y : AttachEnum :=
  (.split 14 sub_11YY sub_11YN)

private theorem sub_11Y_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 589824 2 28671 sub_11Y = true := by
  unfold sub_11Y
  exact joinPieces sub_11YN_ok_lit sub_11YY_ok_lit (by rfl)

private noncomputable def sub_11NY_part2 : AttachEnum :=
  (.split 11 (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 175708623770855335775873413443164831815)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 86449187439206433191566099834820624455)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 45671926342839359198640010533986098766900363351)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 717892858819760376927356476153671051898781783)) (.skipNonCanon false 26)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11064827036498564534599655992113150034007)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 68608242779112074133372848266794564687610511447)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 91366164103495501679192023248417478412504924247)) (.skipNonCanon false 25)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32670064563337757695577431658402047066199)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 68296035001337730793296864954231561297330263)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 35917865669090785960289620610592649625016098726346855)) (.skipNonCanon false 26)) (.done 7 .triv))) (.skipNonCanon false 16))))) (.split 7 (.split 6 (.split 5 (.split 4 (.skipNonCanon false 23) (.split 0 (pinCover (nat_lit 49137158241498003457807529116867373984956078006276784231)) (.skipNonCanon false 22))) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 12259964419007628246539958473020386896069576794014023783)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 22858623167013951021766388108090138879974178903)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23945265857472566547088761337883343564778669934903399)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 713755280649599082880436399102865211759001687)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 91499957550916662788114410116126536403546800215)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 23407644081021922962729637398069975164924333129831)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 15))))))

private theorem sub_11NY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 552960 4 2303 sub_11NY_part2 = true := by decide +kernel

private noncomputable def sub_11NY_part3 : AttachEnum :=
  (.split 11 (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 43557670515282126561866925075726512160855)) (.skipNonCanon false 24)) (.split 0 (pinCover (nat_lit 759662690154313547486048611713055066640547927)) (.skipNonCanon false 22))) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1625959966481116131539501451799691335)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 21779667548336987734336888605050223657047)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 22975342742181848672611269083515322303177228375)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 197672448339319315649725738615046215)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 22836006640965873379059137230543045318959693911)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 1046028684259858137441051005913044626309207)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 98675191345269436134890003034275911)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 47389083717067274456902398208089894227542103)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 340411039874711685491108643421674668103)) (.skipNonCanon false 26)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 66902279657424278619002015886807449320947799)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 714494969410375560373641486418194748453945431)) (.skipNonCanon false 24)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 44130305982499396001847266650257489991)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 3321198571455352051101243799612499590381655)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32670064563002216689743029319910332825687)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon false 16)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.split 0 (pinCover (nat_lit 11692119027189037500521032140090080687738674217063)) (.skipNonCanon false 22)) (.split 1 (.split 0 (pinCover (nat_lit 23616489335894608191122939794530023563484266583)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 2178573469367926379628279556064583585103959)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12259964373379628449630268881173536402260225393296408679)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 45672101073246101032874706010786020367542648919)) (.skipNonCanon false 24)) (.done 7 .triv)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 402154039656802626917716184531732636526182487)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 680796156135638860642242391372386533447)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 713623846485547038336319235906839302231687255)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)]))))

private theorem sub_11NY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 548864 3 2559 sub_11NY_part3 = true := by decide +kernel

private noncomputable def sub_11NY_part1 : AttachEnum :=
  (.split 12 sub_11NY_part2 sub_11NY_part3)

private theorem sub_11NY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 548864 3 6655 sub_11NY_part1 = true := by
  unfold sub_11NY_part1
  exact joinAttachSplit sub_11NY_part3_ok_lit sub_11NY_part2_ok_lit (by rfl)

private noncomputable def sub_11NY_part4 : AttachEnum :=
  (.split 12 (.split 11 (.split 9 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5575529596148671020325790522319833994887255)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 719395038144116595294587137229699228981264471)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 719895939081649237660151791092543640461443159)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8058567924354819041001523236824940615)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 45672024344409025374524454363859040532476985431)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 196160925811459761722272288155889895927596215703399563367)) (.skipNonCanon false 26)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365562178116364110047187110426256115110783221847)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 1427422641879116671183318741791687221148909655)) (.skipNonCanon false 24)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 16725605593994833229406933987849465755598935)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 4372040979400278525760119661088006907887703)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 35076797521278602488049813555076080493094296879207)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon false 16)))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 49175289525105433751151710118530934293069911)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 781942337192148705907091794139234474722852951)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 719896024235318748032650878337413030961807447)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 135664455282643945398557326841630163015)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))) (.split 11 (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 713623891580563341797508644579595972637818967)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 364301933537966115061153074153614671943)) (.skipNonCanon false 24))) (.split 1 (.split 0 (pinCover (nat_lit 91366153086869409652495343513621525013113012311)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22458699904308345191267623464268671746135)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 365397710485997255038654583137057576625111040087)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 47411564822969710882275518885881867944329303)) (.skipNonCanon false 26)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365380984527499231957829446954437173502969643095)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 50177019993534118789661290365947453609934935)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 66902286106336997355937066756935090014519383)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 91366360055215406856498317897073681909472559191)) (.skipNonCanon false 24)) (.done 7 .triv)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 12544191814048751791261140174907064583192663)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 713983546129195244774778227407770220285132887)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 44602171359005971159265289442875223589257303)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 22301267274568757978166221843231741157376087)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196165415564377812703913956590732884391998897649976541287)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 22881305379394702887657492102844718301799710807)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 22300872808455686314071777612578401712865367)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,2),(1,17),(1,68),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,256)])))))

private theorem sub_11NY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 540672 2 7167 sub_11NY_part4 = true := by decide +kernel

private noncomputable def sub_11NY : AttachEnum :=
  (.split 13 sub_11NY_part1 sub_11NY_part4)

private theorem sub_11NY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 540672 2 15359 sub_11NY = true := by
  unfold sub_11NY
  exact joinAttachSplit sub_11NY_part4_ok_lit sub_11NY_part1_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part1 : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 33456563315569260499701676208269701591072855)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 91382884083793555221600524741719255482414137431)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 195147896867306428281733659023651103127371863)) (.skipNonCanon false 25)) (.done 7 .triv))))

private theorem sub_11NNYYYY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539680 6 29 sub_11NNYYYY_part1 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part3 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539664 6 14 sub_11NNYYYY_part3 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part7 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 18 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 9 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170070946068268995821203245593971301035869814152550166796942252931135026902614108700261239425663522861549588694116345367269748471387853562291273678350058871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972274728748427012112288029240493128043299953495133592878613605248584318192662118578270219207840634547915111501329991287)) (pinCover (nat_lit 21720921370901376708738642406778355477989486452391960813489267733853818853372364773589737907253840245142564461802071768425172453085315544040634579905646167415))) (.split 21 (pinCover (nat_lit 25439072496276530055495475624358786501503218350505679416132848856767828493310620379554534122112078787098390172076126102713529625614577626437363015503671461239)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309604425085780169902803993163130826537821116044942708002038015101147124366581607863294503050391413342386985761006495214901225603072600666708228000678282871)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972255028045942265467728205209592278160082683242052004073107493607858420865799628035471251264228991807481265025436485239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525653266659967664840369974516468292291682091992973013390966938344244467037590179653657053796935550111950426111052436199939206837181767671171011692343154226563686401848305125239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038228358384215115219973826082517304118347789546848238275616169565001855329885148847160231181893091739240359669575914041326988519244469400284857776779182063009617005677512311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462159385639295757458206490401194129082341586625384936343837260932763729884807717615181777493151078963539489030868122240243094515638938961271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972274728748427012112288029240493128043299953495133592878613605248584318192662118578270219207840634547915111501329991287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107695749621183303421970589084985831216693476704402715582265098560614458561301806742966443421699006567414761420670374700516983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260499763786239695015669546344240692900543262597325086713425409826217515897029876110905355517552035191)) (pinCover (nat_lit 4085397351911120390409783023800687422478729002336842592046865874678199787619736811474354214046907217433026990588375073655))) (.split 21 (pinCover (nat_lit 21684878053918675430396068047493028696313516633259340789139039936714272962568847608643009115889330634018941994466680547624896299406540302573982344395569562999)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260499763786239695015669546344240692900543262597325086713425409826217515897029876110905355517552035191)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915777885629461043053296367241286436896695383563003609353522269780513017825823235078170822514931228274957410597859537309241669660921562231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430512340688201980350035990498788134919300779652550746635126217538824373350269752568209308792294579662245012586343445757664492024585015985527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260568182120984036666775933606133498641791420541465299523850176436288641767156398259425306261369455991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107695749601482600937223944456743465571501942380745200607870551806344873695191669455709290551605192829249872466873154989590135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 4078472264104256426437753358276912822006207274015968530281347534315107058544295762587921655253773196658564046723284009847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398633143513315605074947558627295125825067938300251136297080604271316128638773492199689089300390092581235423423567200404782846530642951865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26))

private theorem sub_11NNYYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539662 8 1 sub_11NNYYYY_part7 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part8 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 18 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 9 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21776115673683442838600151027799621167499569858854963427106583419655828187623812870619652763284151584473803738184031330548971792015469893155812280377106695543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 21721759371683680183151640262935169597966691012023868835754237005108316213346567930096900355740455587844590604218014947659506655352442183268910509609338537335))) (.split 21 (pinCover (nat_lit 25439072496276530055495475624358786501503218350505679416132848856767828493310620379554534122112078787098390172076126102713529625614577626437363015503671461239)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365357002713058110486439735520507096294678837610856564236051617869891778503787253592454222755848047450570420499543070455935590198687958910280796888924030583)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571327800962860111425024675953994534533476781944643246292733337305341082905673930543058012665604108454925173776830029536326687676249505138039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720929711435012410451444012028178911311851243485833219324045947951169328646087151793523198515657185548429467543241398532456407391130829481527224241102886012976156082076308600915831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038230245394220570827352035327947704368001197556961394833327379664815035207557246026038613136237032918461029617497960105387966751902807646824069892888069522158509608137786999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260572519801688331132125803493667220883831833457336821069603320224169142430672802766479505749892990327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827051829625866152480038170336168131180607837407636840981212947481724115273916144078792775852378224387196905226820448446865016896397216565817810229511330484157747519861304934945145659890141047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107695749621183303421970589084985831216693476704402715582265098560614458561301806742966443421699006567414761420670374700516983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 9420284923764394447203968917923729905572742751054902834870559666914131250624582080506775900339494997952704227140848970364962862304387400823))) (.split 21 (pinCover (nat_lit 4078472264104256426437136912211774683069877176205669561584959643168927925887213120413421160312721699279818614199658546039)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365357002713058110273861417417318992052613050260667496236136015512989952578549354727397555706801222287332596908630744116991726906234616520596029770386507383)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915777885629461043053296367241286436896695383563003609353522269780513017825823235078170822514931228274957410597859537309241669660921562231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430512340688201980350035990498788134919300779652550746635126217538824373350269752568209308792294579662245012586343445757664492024585015985527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 4078472264104256426437753357233934485836746064171113356939420600831255609713773812543809954815208141465631217238515712887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571327800962860111425024518192055662250893929987183100985441048844752243775165436835332142835848134429995248613452441027377304804832306136439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 4078472264104256426437753358276912822006207274015968530281347534315107058544295762587921655253773196658564046723284009847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398633575422476784997727620596814257073956390942299280911850674125558079248570326918480774257494381174226215667240415423993502890252215846263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25))

private theorem sub_11NNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539660 7 1 sub_11NNYYYY_part8 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part6 : AttachEnum :=
  (.split 1 sub_11NNYYYY_part7 sub_11NNYYYY_part8)

private theorem sub_11NNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539660 7 3 sub_11NNYYYY_part6 = true := by
  unfold sub_11NNYYYY_part6
  exact joinAttachSplit sub_11NNYYYY_part8_ok_lit sub_11NNYYYY_part7_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part9 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 8 (.done 7 (.cover [(1,4718592),(1,2097280),(1,576),(1,1024)])) (.split 6 (.done 7 (.cover [(1,8388640),(1,17301504),(1,2097296)])) (.split 7 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 18 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 9 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827051829625866152480038111310419143343258110370989167247648728026539607559905128653988794182718379800808419962024370628748269003498948245958644325720310397372205651578739916315920370361436023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 21720921370901376708738642406778355477989486452391960813489267733853818853372364773589737907253840245142564461802071768425172453085315544040634579905646167415))) (.split 21 (pinCover (nat_lit 25439072496276530055495475624358786501503218350505679416132848856767828493310620379554534122112078787098390172076126102713529625614577626437363015503671461239)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309604425085780169902803993163130826537821116044942708002038015101147124366581607863294503050391413342386985761006495214901225603072600666708228000678282871)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972255028045942265467728205209592278160082683242052004073107493607858420865799628035471251264228991807481265025436485239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525653266659967664840369974516468292291682091992973013390966938344244467037590179653657053796935550111950426111052436199939206837181767671171011692343154226563686401848305125239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038228358384215115219973826082517304118347789546848238275616169565001855329885148847160231181893091739240359669575914041326988519244469400284857776779182063009617005677512311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170069309347991059347714815569547333345324992851884500239058739884511435182272325646231151851209917055701388615877290693006944309513390962153065661176481143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972274728748427012112288029240493128043299953495133592878613605248584318192662118578270219207840634547915111501329991287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040164401166184608421161941790893333044427540248483965526967637858416929065881942421940258910108851936030937318507623668538285420823814308573178805294194974926229248071042679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 4085397351911120390409783023800687422478729002336842592046865874678199787619736811474354214046907217433026990588375073655))) (.split 21 (pinCover (nat_lit 21684878872278814398632799519715979292132477352642846692475897192140551614440798196766926899187334939907235250072990887239399678202436230948047760868926621047)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404317113363882401445663295923112684803706909855426646113651335148412940726299714759232755708607353663043379077972876067878285945788236919)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915778240536597261013928109800916097414813883785223548620887283350279179428238566440058434176655159616745554677406007577807855120842228855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398749072160424930945854951218171640822637636907977025286998168126948291133567756874097602047900890001859515965139341686038557441058373043575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398632780093948041901005954248868567732597425437547262688538726521730051281939795726429758555130160516050792020563052326633490722734726514039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040164401166184608421161941790893333044427540248483965526947937155932182421253700056295067375785194421056542771753354083672175283536557155703084991556030085972432028360115831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170077492949380741715055023377576067505579710105990763088008843441193434938650198370576131841245267565543754713622962033918576672041925057814961724160476535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398633143513315605074947558627295125825067938300251136297080604271316128638773492199689089300390092581235423423567200404782846530642951865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv))

private theorem sub_11NNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539656 6 3 sub_11NNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part5 : AttachEnum :=
  (.split 2 sub_11NNYYYY_part6 sub_11NNYYYY_part9)

private theorem sub_11NNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539656 6 7 sub_11NNYYYY_part5 = true := by
  unfold sub_11NNYYYY_part5
  exact joinAttachSplit sub_11NNYYYY_part9_ok_lit sub_11NNYYYY_part6_ok_lit (by rfl)

private def sub_11NNYYYY_part13_trie : Trie := ⟨12136137022680523356558460412451614971576807293993220148029845283148656578579154970466424090602949851635990944910930549075811657300636469324015635890578320552332385190484488056928132864644084298946419238331598113761304656801064961415273280793960024675822128035457759415568300214541875851355419396533604141426973514350113250541640472120064128944192817481423111969911651215747835013479271757495376606592850441037615041077005862169633614439014612021931049618337600231358026094057903624457400736048389812742308856⟩

private noncomputable def sub_11NNYYYY_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 16384 1 34709760 sub_11NNYYYY_part16 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 32768 1 16986240 sub_11NNYYYY_part18 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 65536 1 8781889 sub_11NNYYYY_part20 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 131072 1 67896353 sub_11NNYYYY_part22 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part24 : AttachEnum :=
  (.done 7 (.cover [(1,524288),(1,529),(1,33555456),(1,67108864)]))

private theorem sub_11NNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 262144 1 101189137 sub_11NNYYYY_part24 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part26 : AttachEnum :=
  (.done 7 (.cover [(1,4194336),(1,35651648),(1,16777344)]))

private theorem sub_11NNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 8388608 1 56623328 sub_11NNYYYY_part26 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 16777216 1 104857712 sub_11NNYYYY_part28 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 32 1 34078936 sub_11NNYYYY_part30 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 64 1 4718992 sub_11NNYYYY_part32 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 128 1 6816512 sub_11NNYYYY_part34 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 4194304 1 3145988 sub_11NNYYYY_part36 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part38 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 33554432 1 67645457 sub_11NNYYYY_part38 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part40 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 16 1 1575948 sub_11NNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part42 : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868855681101391165249694546060343180649915697153317692240164776703979340412518550945226212002809817178004356121361985401475527058161599607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNYYYY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 256 1 3673604 sub_11NNYYYY_part42 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part44 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (pinCover (nat_lit 21903602741160750217867299020309484290381849896497633879710583626354293978033223283264771562941006820442034044493490771234036608850878661819116500134987892087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNYYYY_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 67108864 1 1587203 sub_11NNYYYY_part44 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part47 : AttachEnum :=
  (.split 2 (.split 10 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 620104984875521824227760950736884878719023078454144505965431663674954151579243480626361021317353830399076369783447829435545799851494706123750822906415906044473940400893667345104327550429511912319517946631533056567140759951059847543)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 116913989814792080848408130868951554380066510038688168146389167625384330160536133729592006811544310213312713538107394609893118982421079208959515766885390285629553659743611880939643457942377727863))) (.split 21 (pinCover (nat_lit 9404316403549609965596750020321214253482147499356739352396127041048406716149008026947629499606084376456741918036385677287591040201746089079)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827043127328207337154526097252340082884530258200850949877448326425684174945700449597443714279148631049779835905938213758358843962750331190649207590370111136213487464422363177613939158549596023))) (.split 21 (pinCover (nat_lit 116913659948354814030349844011172473105216756170560743932017071161301917551571450328484660606141519954940856118314642259974320422396789142526137072799536432806394896535733497634806162602630645623)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50332222041484107087598733072059690371627560325714080127167132592456486956783662657506427018242375268721016316035979870825712255311225224096864957031951458476475685444782392951)) (.done 7 .triv)) (.done 7 .triv)))) (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584151838889273467233473781009309605418763543680999911164443879489679661390166821960428567324222901779925267855491199344015805962211985821786307358899084557777786069322833583578448839638837575769051771956168823))) (.split 21 (pinCover (nat_lit 21613649087076365884598095517127936859649648460342792236168063339818777934267345976737440261878568152080212627009952596049948851752374814673122082829871154551)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710327628256226971519922226753328556960135844189647263639196629775822451396581197936231523599415772194884867945857163613060263693517063799)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50332222041484107091139267542510559759255786897889731217332670760670690272480754886940199327670825700275738623370114794218596921016221448536193977027762450419142221141864351351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584151838889273467233473781009309605418763543680999911164443879489679661390166821960428567324212899769197069330158931977818509985050405826936095823700598415671569153011331087305690542925332548660280118769420407))) (.split 21 (pinCover (nat_lit 21613649087076365884598095517127936859649648460342792236168067677499482228732695846624973984120608565020604077393318102007455239532836663386250844990746461559)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710327628256226971519922226753328556960135844189647263760548654437277308265582935860975553177238225153880874319960512103614998417139566199)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915777530722324825666337054439745714927694240853615962895236903707431119138627112482843522196136331134808232051150124715280278207062934647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710357677757204430026571330294507618496739016310912920957852760523162137493696601283282987555689015051828307697510664246758688281082463863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584151838889273467233473781009309605418763543680999911164443879489679661390121395233327515423767283936535813607865022618082117427398536476957412557047324138976304888646824886765795706386248679999098816597919863))) (.split 21 (pinCover (nat_lit 21613649087076365884598095517127936859649648460342792236168067677499482228732695846624973984120608565020604077393318102007455239532836663386250844990746461559)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 116058532198984794563766058410792218382458097819141578749093314780935959047964245010287002763330289417467014429201334447633163114188156444450460771665427650707097889525015105480685326394814891895)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50332222041484107091139267542510559759255786897889731217332670760670690272480754886940199327670855371998605685724176302838763857993869743529467519798499005427489788153094211191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058532198984794563766058410792218382458167108573337981854078697323705795838593681431939550361364328360987705320039191737295296111495763622432253214430577831965662386923232891655870695153600375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058532198984794563766058410792218382458167108573337981854078697323705795838593681431939550361364328360987705441393065462067684931190497261863803405810425646209846718942776521582861237704984439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 116914021494908753360416764829227982016250815109875051224262076664827321282734595894325272961145646931484483125592458296090422347408803684267925776129799399822513979855780167420748342180306814839))) (.split 21 (pinCover (nat_lit 114917869830451977914034094344615273116693196091477008414761642063110164481727704600772251597471275073871759877432963404252966828189379850032456277273738535255487921997315982047983486976049874807)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536463631544961685669659117021050918884279355571529941372034761337451534082594935291701654592265116677834617925846307000777860543345727681856887)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058202332547527761697052697775358793101088777980371261455475624840812629566619717988013376869303934195376891237863962877289879883539918662257798463045991387845565816668299548908949151756322679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536463631575011186647117623670154460063340892174702062637691958639708556649892212712371362212178881571229660625101726634734864314779772695872887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058532198984794571804296458668567443056903585763694342488996203369455180342037616491628283830684413103586998410197726730192432493535558518967968972615010173495703018047549982545083108958668663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536463631575011186647117623670154460063340892174702062637691958639708556649892212712371362212178881571229660625101726634734864314779772695872887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNYYYY_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 3 2 3685380 sub_11NNYYYY_part47 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part48 : AttachEnum :=
  (.split 2 (.split 10 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584151838889273467233473781009309605418763543680999911164443879489679661390166821960428567324222901779925267855491199344015805962211985821786307358899084557777786069322833583578448839638836538732450674005641335))) (.split 21 (pinCover (nat_lit 116913989814792080840457104755155730886674345966176045612200053303502890412526231864116007544227384483012460088956751985895216683159548588872497596920450326425238762417778700586988860319392663415)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710327983163363189480553969312958217478254344411867202906561643345588612998996529298119135261139703536673012025403633881626449153437730423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 711570298817931540268049729577658479327406948661763049555428409210893849291035388360378380112886937640646462639154406385419101923944913999868154813569963765518190194937592160035574607285073635951403225256515876932582644790797797751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710357677757204430026571330294507618496739016310912920836498886798389748674001867643851437364309167237584123365491120616831697738531079799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50332365098247272979205120887153624204710357677757204430026571330294507618496739016310912920957852760523162137493696601283282987555689015051828307697510664246758688281082463863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058532198984794563766058410792218382458167108573337981854078697323705795838593681431939550361364328360987705320039191737295296111495763622432253214430577831965662386923232891655870695153600375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536463631575011186647117623670154460063340892174702062637691958639708556649892212712371362212178858735266577329743788158484234077580187983414647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYY_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 1 1 3685380 sub_11NNYYYY_part48 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part46 : AttachEnum :=
  (.split 1 sub_11NNYYYY_part47 sub_11NNYYYY_part48)

private theorem sub_11NNYYYY_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 1 1 3685382 sub_11NNYYYY_part46 = true := by
  unfold sub_11NNYYYY_part46
  exact joinAttachSplit sub_11NNYYYY_part48_ok_lit sub_11NNYYYY_part47_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part50 : AttachEnum :=
  (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 308584161871955383796927986918935052060112587134377809533337883896266812423598501536248045831737463620372471997384516369076770511160070141977862114912487626335540382227862735695535160276463833754736079697634986103))) (.split 21 (pinCover (nat_lit 21613544340175248465819997690797915106230423058497211652891643264689657827244587777970108822177399100437281657072581400122530482369843969705698787599325922679)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50334297396492863052295761195846374330590059274432477819341652410451671940537076648516856919317303219639180587920322934840956000024514325724503560637976030616817966498292434551)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50334297396492863052295761195846374330590089323933455277848301513992851002073679820638122576514605476661747885197743604548575913789407720767202816057609987620589400543306450551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50334297396492863052295761195846374330590089323933455277848301513992851002073679820638122576635959350386520274017438338188007463980787568581447000389629531250516391085857834615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116062987775386104319330453199215705970976870027852644913305006851903192766173073022186281259930763695408656166751720778485685442734009396253125932087500024204033538073009595718332076911413692279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675431868306483409597713442630873843569244229031957488916343830590296680567675510716677250505434487881569275128480522530663238380196246052930935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50351688080703173710111523974081125463507674139519712908243873167277941454266147059583009477617564785431971113911419236691096201615294702533771050286679790654408725786284787319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYY_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 8192 1 3677190 sub_11NNYYYY_part50 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part53 : AttachEnum :=
  (.split 3 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 58654623980312782385907556764984055477911234686321904205077893650460181992038916948501494828650515380606096768221684429967934793777400530406587590388324691655543416331183851127)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487339644768368998618102797855801610119875479361556803496667220695948508251215053952357121723379899891388903684219284194378578563881603629617507072108787496341424543330052222256879687548929911))) (.split 21 (pinCover (nat_lit 21684878053918675430217671356215320184760917435378045661532733689106623399186302354935271173026857471977716905682083768686851021661713545715285690295350461815)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487339644768368989304190004193877213783275538470997649637122438323433007912934637460197503763965655957468373198694570723137327750113754899162344870154285288358267735499118934343284829292922743))) (.split 21 (pinCover (nat_lit 133831502986893720920436508544386464889679552159654453343120105662521297583088383759227328151242186658587550384845580781478368215781940060012161381512847607208194928766015887639114353422456915831)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920436508544386464886130000328552524229671434098134304386090568292756954904189133889719161196067369144522557945322923742599642341458582213334869265732108481502314391029160150903)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487339644768368989304190004193877213675123506521894002822816011359076095200887146675685571321733416497143900527380319437921470978124024159401079260329806252235704638599635086071698240179341175))) (.split 21 (pinCover (nat_lit 21684878053918675431889331932301601927612432332060773036366156771274381883875383029228524272764102607566681218328135948281650946963086433161234599847017907575)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642645826083903430119291535822403801783700203210049622000783884883606955965289023260956112021229146467600356352263287)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827047478477036748421869758867632539701204447927969607686254887780228952527835754081459415434335171518387813693040733761476287779014158137726403626892390587369589089974005970250623867764868983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487339644768368989304190004193877213783275538470997649637122438323433008561314836383049541420557918658305900523225362360924434437672539782948783575035435414292490898143939336631915876374873975))) (.split 21 (pinCover (nat_lit 21684878053918675431889331932301601927612747855938517601531860686194672498461854975703656389043176245163414183492916470494650422348328583959384368611854452087)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642650635972513865757229922555737945904512074599302368679714855982522628811675526194570216404096189026157114758857847)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133537247983760146711745104428662172813780570978266902881545437245273233484677759477383378476850460684855961578136155223943882953261808697405117211184525883393830878989623692850207836449651558263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594435574890487805135958445088469459478442536594851740485152249447382501901568801846986767645528024367170572838569553937846925607304921395802663008586854620774073616607083185348000848565873718123724744993867895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 620127221303013974041050794068793568813194780342178646594293445104874298941944412924223144449646897427697623018541281533750320199162652151362049987500610023654717194775616593519668975503057443709667350896677220222684793939727747447))) (.split 21 (pinCover (nat_lit 50001924466279830089142022537423848253357178921827730953133602291025639489890280723110961815348770965790206206828503436891253467948213774803111919062454648814628992436208273015)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 133827047478477036748421709988315798130453679628132569982158949479330969628682219448900726097289052931775981515648276060636399894242712924447013631331788729120470162078284699722263900134795970423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551371821142915361028242859796469302347739062602190565059531785209212223234067910341194974534621052914978281483379897780819772366106877470939458504015888698986397771173395839282409321690728898889847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642648231028208648002472926864325892944494369257526080882149872048236251516425156600199078088866379186019958039577719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720928088085836427700303996438221594729227710596867573641375505794837420593942124983816841724436554904792864390640474011561015613803900389976467191055681358766002905494810286163831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 267622278246258877842904765780955143213869427635861083258460675114298125875987125071900724949263731368417122075155603566222166351310732330282798984476836017360395319641965931378146920534197128839433455764997671031))) (.split 21 (pinCover (nat_lit 58040162514156179149794391064681627737083736016226832144226913319209707733655523067740313148869909771937001702852443497198312510838208976185121033416352745818753273406742398583)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511287621151177449775314671611384670460050689939902189678552998847201901222962010533842106193012311591095839780724193545742424919804219528255479147685706618961952274853208001349495)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170070127708130026096654980728517994067988434062161874987274171831320232465892965476666430767965574111636931855228605238077613708667270917136305252828185975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170070127708130026096654980728517994067988434062161874987274171831320232465892965476666430767965574111636931855228605238077613708667270917136305252828185975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170070127708130027584446287792497929024791682270936168041192914114683769834572621166021561673033794835648841431955155423614740291771081801551857331542426999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50334156197226828131082292157593455215299113292238145238871331896212765240878092460172400825056931273507802201158097925910542707484483549726429219106760996060941925618748753527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNYYYY_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 6 2 3677704 sub_11NNYYYY_part53 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part54 : AttachEnum :=
  (.split 3 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115487339644768368989304190004193877210227685786576123736696819897402529010065815493767677585013921570264534486504716337451029366910764278164194437580176345517906867840061203771466079975663273847))) (.split 21 (pinCover (nat_lit 58040162514156179146244840051927545729276507347029067876750764502249541285715277322768757618488194246542821261871842682025354187547983820742188650375263068364459235669935457911)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642648231028208647869842394444729163274210763850280987239625394472692016631265396303116904985467098812222615429645431)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827047478477036748421869758867632539701204447927969607686254887780228952527835754081459415434335171518387813693040733761476287779014158137726403626892390587369589089974005970250623867764868983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085966896903468268636518142545246578027758837693684812470616881890799664226139405387413937042909739343637520621331945697916368412620150297776569704805751129719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675431892314592203678511983668152959479219380080738692731126711521639436408858294918646213618582550647811637955407828752623233960506296794940791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720928088085836427700303669622084942234882438155212439770777254124945673086069048121916165294129571322974617405921599595422463264613513214641085042000212680749322404178843670218615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594435574890487788797048410607337253976773773968644849288970736036085003126539450134031657835191507462929401689428146654864716604804930586246444313042403408123035862948960856898678607874401093779434033536960631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYY_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 2 1 3677704 sub_11NNYYYY_part54 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part52 : AttachEnum :=
  (.split 2 sub_11NNYYYY_part53 sub_11NNYYYY_part54)

private theorem sub_11NNYYYY_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 2 1 3677708 sub_11NNYYYY_part52 = true := by
  unfold sub_11NNYYYY_part52
  exact joinAttachSplit sub_11NNYYYY_part54_ok_lit sub_11NNYYYY_part53_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part55 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1415870664256575284026461535426954622971033621279078482976285532655884918105782308942139525883062337334221390116674808792950432312402604537906759845566545958541296308422277641050704239135727060835777000937557187967421535342598511049019000136736508535))) (.split 21 (pinCover (nat_lit 21667123223307237161839565321737660623397226745353250679493539485960753181886715836483395035981991109072293853515578333902615808996597241865929995325578216823)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9396616828088332780516286637164601942930165323215315212700924511020436662886387015622051037387972020857971185344714423747464103819114251383)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827082287667671980887216578409925368837633747472126084177405609750714192375938354754891811927246127850082695693027273898413330547784209883200752808603239013204873432844002709416019550131193719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 49960984614234671855618815625291557064662703586264174150017131244392917333603463443012057402239305502890115438432218979895422173130481256004363774547610266837448316503401236087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21667123223307237161842911395451214877968782456644758610068173289533443175074091350230675376217429632163707179214199798238205571932054372875949376272240543095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831542147233185564611601008412779736448105046929410918490699774656566671305139100244342879486379323959514145660702752047051478808033120481538317228862680826233837938643399859164121513592424311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170076674589241771990506758512122760619674189130209101682132215241549447320318238486837128420151972560780855251660098181910487153877310348194341130120988023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21667123223307237161842911389905790864233832549441885472833197085035132876500413552885439659488417045619850993393768982400220715734788103174949621644207916407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYY_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 3677708 sub_11NNYYYY_part55 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part51 : AttachEnum :=
  (.split 1 sub_11NNYYYY_part52 sub_11NNYYYY_part55)

private theorem sub_11NNYYYY_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 3677710 sub_11NNYYYY_part51 = true := by
  unfold sub_11NNYYYY_part51
  exact joinAttachSplit sub_11NNYYYY_part55_ok_lit sub_11NNYYYY_part52_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part49 : AttachEnum :=
  (.split 13 sub_11NNYYYY_part50 sub_11NNYYYY_part51)

private theorem sub_11NNYYYY_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 3685902 sub_11NNYYYY_part49 = true := by
  unfold sub_11NNYYYY_part49
  exact joinAttachSplit sub_11NNYYYY_part51_ok_lit sub_11NNYYYY_part50_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part45 : AttachEnum :=
  (.split 0 sub_11NNYYYY_part46 sub_11NNYYYY_part49)

private theorem sub_11NNYYYY_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 3685903 sub_11NNYYYY_part45 = true := by
  unfold sub_11NNYYYY_part45
  exact joinAttachSplit sub_11NNYYYY_part49_ok_lit sub_11NNYYYY_part46_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part43 : AttachEnum :=
  (.split 26 sub_11NNYYYY_part44 sub_11NNYYYY_part45)

private theorem sub_11NNYYYY_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 70794767 sub_11NNYYYY_part43 = true := by
  unfold sub_11NNYYYY_part43
  exact joinAttachSplit sub_11NNYYYY_part45_ok_lit sub_11NNYYYY_part44_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part41 : AttachEnum :=
  (.split 8 sub_11NNYYYY_part42 sub_11NNYYYY_part43)

private theorem sub_11NNYYYY_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 70795023 sub_11NNYYYY_part41 = true := by
  unfold sub_11NNYYYY_part41
  exact joinAttachSplit sub_11NNYYYY_part43_ok_lit sub_11NNYYYY_part42_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part39 : AttachEnum :=
  (.split 4 sub_11NNYYYY_part40 sub_11NNYYYY_part41)

private theorem sub_11NNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 70795039 sub_11NNYYYY_part39 = true := by
  unfold sub_11NNYYYY_part39
  exact joinAttachSplit sub_11NNYYYY_part41_ok_lit sub_11NNYYYY_part40_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part37 : AttachEnum :=
  (.split 25 sub_11NNYYYY_part38 sub_11NNYYYY_part39)

private theorem sub_11NNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 104349471 sub_11NNYYYY_part37 = true := by
  unfold sub_11NNYYYY_part37
  exact joinAttachSplit sub_11NNYYYY_part39_ok_lit sub_11NNYYYY_part38_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part35 : AttachEnum :=
  (.split 22 sub_11NNYYYY_part36 sub_11NNYYYY_part37)

private theorem sub_11NNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 108543775 sub_11NNYYYY_part35 = true := by
  unfold sub_11NNYYYY_part35
  exact joinAttachSplit sub_11NNYYYY_part37_ok_lit sub_11NNYYYY_part36_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part33 : AttachEnum :=
  (.split 7 sub_11NNYYYY_part34 sub_11NNYYYY_part35)

private theorem sub_11NNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 108543903 sub_11NNYYYY_part33 = true := by
  unfold sub_11NNYYYY_part33
  exact joinAttachSplit sub_11NNYYYY_part35_ok_lit sub_11NNYYYY_part34_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part31 : AttachEnum :=
  (.split 6 sub_11NNYYYY_part32 sub_11NNYYYY_part33)

private theorem sub_11NNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 108543967 sub_11NNYYYY_part31 = true := by
  unfold sub_11NNYYYY_part31
  exact joinAttachSplit sub_11NNYYYY_part33_ok_lit sub_11NNYYYY_part32_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part29 : AttachEnum :=
  (.split 5 sub_11NNYYYY_part30 sub_11NNYYYY_part31)

private theorem sub_11NNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 108543999 sub_11NNYYYY_part29 = true := by
  unfold sub_11NNYYYY_part29
  exact joinAttachSplit sub_11NNYYYY_part31_ok_lit sub_11NNYYYY_part30_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part27 : AttachEnum :=
  (.split 24 sub_11NNYYYY_part28 sub_11NNYYYY_part29)

private theorem sub_11NNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 125321215 sub_11NNYYYY_part27 = true := by
  unfold sub_11NNYYYY_part27
  exact joinAttachSplit sub_11NNYYYY_part29_ok_lit sub_11NNYYYY_part28_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part25 : AttachEnum :=
  (.split 23 sub_11NNYYYY_part26 sub_11NNYYYY_part27)

private theorem sub_11NNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 133709823 sub_11NNYYYY_part25 = true := by
  unfold sub_11NNYYYY_part25
  exact joinAttachSplit sub_11NNYYYY_part27_ok_lit sub_11NNYYYY_part26_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part23 : AttachEnum :=
  (.split 18 sub_11NNYYYY_part24 sub_11NNYYYY_part25)

private theorem sub_11NNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 133971967 sub_11NNYYYY_part23 = true := by
  unfold sub_11NNYYYY_part23
  exact joinAttachSplit sub_11NNYYYY_part25_ok_lit sub_11NNYYYY_part24_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part21 : AttachEnum :=
  (.split 17 sub_11NNYYYY_part22 sub_11NNYYYY_part23)

private theorem sub_11NNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 134103039 sub_11NNYYYY_part21 = true := by
  unfold sub_11NNYYYY_part21
  exact joinAttachSplit sub_11NNYYYY_part23_ok_lit sub_11NNYYYY_part22_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part19 : AttachEnum :=
  (.split 16 sub_11NNYYYY_part20 sub_11NNYYYY_part21)

private theorem sub_11NNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 134168575 sub_11NNYYYY_part19 = true := by
  unfold sub_11NNYYYY_part19
  exact joinAttachSplit sub_11NNYYYY_part21_ok_lit sub_11NNYYYY_part20_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part17 : AttachEnum :=
  (.split 15 sub_11NNYYYY_part18 sub_11NNYYYY_part19)

private theorem sub_11NNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 134201343 sub_11NNYYYY_part17 = true := by
  unfold sub_11NNYYYY_part17
  exact joinAttachSplit sub_11NNYYYY_part19_ok_lit sub_11NNYYYY_part18_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part15 : AttachEnum :=
  (.split 14 sub_11NNYYYY_part16 sub_11NNYYYY_part17)

private theorem sub_11NNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 134217727 sub_11NNYYYY_part15 = true := by
  unfold sub_11NNYYYY_part15
  exact joinAttachSplit sub_11NNYYYY_part17_ok_lit sub_11NNYYYY_part16_ok_lit (by rfl)

private theorem sub_11NNYYYY_part13_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYY_part13_trie [539655] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539655 8 0 (.pin (.branch (some sub_11NNYYYY_part13_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNYYYY_part13 : AttachEnum :=
  (.pin (.branch (some sub_11NNYYYY_part13_trie) [] sub_11NNYYYY_part15))

private theorem sub_11NNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539655 8 0 sub_11NNYYYY_part13 = true := sub_11NNYYYY_part13_branch sub_11NNYYYY_part15 sub_11NNYYYY_part15_ok_lit

private noncomputable def sub_11NNYYYY_part56 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNYYYY_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539654 7 0 sub_11NNYYYY_part56 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part12 : AttachEnum :=
  (.split 0 sub_11NNYYYY_part13 sub_11NNYYYY_part56)

private theorem sub_11NNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539654 7 1 sub_11NNYYYY_part12 = true := by
  unfold sub_11NNYYYY_part12
  exact joinAttachSplit sub_11NNYYYY_part56_ok_lit sub_11NNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part57 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYY_part57_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539652 6 1 sub_11NNYYYY_part57 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part11 : AttachEnum :=
  (.split 1 sub_11NNYYYY_part12 sub_11NNYYYY_part57)

private theorem sub_11NNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539652 6 3 sub_11NNYYYY_part11 = true := by
  unfold sub_11NNYYYY_part11
  exact joinAttachSplit sub_11NNYYYY_part57_ok_lit sub_11NNYYYY_part12_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part58 : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_11NNYYYY_part58_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539648 5 3 sub_11NNYYYY_part58 = true := by decide +kernel

private noncomputable def sub_11NNYYYY_part10 : AttachEnum :=
  (.split 2 sub_11NNYYYY_part11 sub_11NNYYYY_part58)

private theorem sub_11NNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539648 5 7 sub_11NNYYYY_part10 = true := by
  unfold sub_11NNYYYY_part10
  exact joinAttachSplit sub_11NNYYYY_part58_ok_lit sub_11NNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part4 : AttachEnum :=
  (.split 3 sub_11NNYYYY_part5 sub_11NNYYYY_part10)

private theorem sub_11NNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539648 5 15 sub_11NNYYYY_part4 = true := by
  unfold sub_11NNYYYY_part4
  exact joinAttachSplit sub_11NNYYYY_part10_ok_lit sub_11NNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY_part2 : AttachEnum :=
  (.split 4 sub_11NNYYYY_part3 sub_11NNYYYY_part4)

private theorem sub_11NNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539648 5 31 sub_11NNYYYY_part2 = true := by
  unfold sub_11NNYYYY_part2
  exact joinAttachSplit sub_11NNYYYY_part4_ok_lit sub_11NNYYYY_part3_ok_lit (by rfl)

private noncomputable def sub_11NNYYYY : AttachEnum :=
  (.split 5 sub_11NNYYYY_part1 sub_11NNYYYY_part2)

private theorem sub_11NNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 539648 5 63 sub_11NNYYYY = true := by
  unfold sub_11NNYYYY
  exact joinAttachSplit sub_11NNYYYY_part2_ok_lit sub_11NNYYYY_part1_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part1 : AttachEnum :=
  (.split 5 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 0 (pinCover (nat_lit 365386940864775947450456629582876840571342684247)) (.skipNonCanon false 24)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 366089065846333265642140885199375274703010660439)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNYYYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538688 5 59 sub_11NNYYYN_part1 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part3 : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 3138550891077377735030255881075892717713246434353156718711)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538656 5 29 sub_11NNYYYN_part3 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part5 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNYYYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538640 5 14 sub_11NNYYYN_part5 = true := by decide +kernel

private def sub_11NNYYYN_part10_trie : Trie := ⟨12245290765120874279184853886511773964570113115820307922817569218930465250621637797431981871860805848599843303167666253595024531028414338427244138546056350198080770435361109204620087402352857214285303693411780193011162658272171852485692234755214940568020855943156758865110133301099078406053020793373683612620306635480414069497290774613862902203423209272327811236417510204795329367116241030142082135477570982255883420558384703183333519882187551064747274637818374886575370209984215557162435007955761188625827824⟩

private noncomputable def sub_11NNYYYN_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 16384 1 36806656 sub_11NNYYYN_part13 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 32768 1 16982272 sub_11NNYYYN_part15 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 65536 1 8781952 sub_11NNYYYN_part17 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 131072 1 789569 sub_11NNYYYN_part19 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part21 : AttachEnum :=
  (.done 7 (.cover [(1,524288),(1,67110912),(1,545),(1,1024)]))

private theorem sub_11NNYYYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 262144 1 67636769 sub_11NNYYYN_part21 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part23 : AttachEnum :=
  (.done 7 (.cover [(1,4194368),(1,35651712),(1,16777472)]))

private theorem sub_11NNYYYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 8388608 1 56623552 sub_11NNYYYN_part23 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 16777216 1 104857824 sub_11NNYYYN_part25 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 64 1 34079152 sub_11NNYYYN_part27 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 128 1 4719392 sub_11NNYYYN_part29 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 256 1 6817280 sub_11NNYYYN_part31 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part33 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 4194304 1 3154432 sub_11NNYYYN_part33 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part35 : AttachEnum :=
  (.done 7 (.cover [(1,524288),(1,33554436),(1,67108880),(1,8),(1,2048)]))

private theorem sub_11NNYYYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 32 1 101189660 sub_11NNYYYN_part35 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part37 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 33554432 1 67641363 sub_11NNYYYN_part37 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908934064085541241372689389267106400134429549362549472953048744869320554836092306948920315370221794779484247246386751914799785813165153764389741519897975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNYYYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 512 1 3673100 sub_11NNYYYN_part39 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part41 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 12 (.split 13 (.split 19 (.split 20 (pinCover (nat_lit 21903602741160750217867299020309484290381849896497633879675527874775816868583638900840074646692911949117202598888866775035935630077080702429370930240597067127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNYYYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 67108864 1 1585159 sub_11NNYYYN_part41 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part43 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268938052942578796994908539388615898379367150200808773117270535143811353328621255018092813297623243900135343762964287139095150698127455831645167080824567530680601952541383550409734022010210227182731655076771006583))) (.split 20 (pinCover (nat_lit 21720754467826372501736571444776307011755365851320269799761555410516562456564273315953786155399806517468383921959661451545278491671565042670754008297466365303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115487339712820424318952474553310240670521686686312248468833492366701294961809790545713807233639149568223546679906096264838778410701209202703756213737837661988021436568148055904923808346862061431)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487339712820424318952474553310240670413534654363144822018822165473069398189281034434328106659185821811557420441351513617793978271826495764164452073110992993658149261770592482892356467703220087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 25061932850614969688280442889560380118859992913815415103782053914825896498878043951192992990883052462588927116133710260827600316707428642957006046809562285431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487339712820424318952474553310240670521686673525371273639948588058011712158167075766244808322878745412260166074690199328532090999020215072831417846712938225787796794098871483160331916459181943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487339712820424318952474553310240666966096934417374555892826051516522313054209381526320120351309763381272751457157450337435988416781643120076354605975475720029384637975860026012403257479071607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638157941798040781799516433462169271693891249363983497165203461597144267955105449164048203654720369645680833418155655984144453211778396832989505070118748675009507464039442593767949683668235061599773541403789431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 16 1 1580046 sub_11NNYYYN_part43 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part45 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 9420284923764394447203981798308247551708079119768519555711025812819701084650563123579031948133019679964278467275104000229755692599688561783))) (.split 21 (pinCover (nat_lit 58040162514156179146243899080643724774544009646346764220077742167281637967565512532041573687332424414293126289400658118089475903860898366142753023235556229077436206905709102711)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746184283642650635972513852565307239065389374646162377474333463591583705282078807154346486036195354883215769693558021552866423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915777885629461043053296367241286436896695383563003609353522269780513017825823235078170822514931228274957410597859537309241669660921562231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149692219682863089357660196233894162162789624818729024644051552783447581611881393504382902483978126881491170597901829651142191660725645635092815956557439370871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183505205380536110685239918426473425574765089726515549690233694635565223662769958111713249151440977104999101352998630851703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915777885629461043053296367241286436896695383563003609232372509522208511369052476485877177337267404736333824070437260753678401490828133495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915778240536597261013928109800916097414813883785223548499500149309038174770849487328496978787892132609557404993702842975028365034986931319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 1024 1 3676174 sub_11NNYYYN_part45 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part48 : AttachEnum :=
  (.split 2 (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 268927668708452652467332379273119053742153498744459876174410177907614847080822551454118857532080578250359713937819171553818095103690037441426054440017638931839110143566851810205900093971779191884393041406933862519)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 116913937600668979226822205801076740674598020088475373192185369524927533112993871056457568356787617788790897561914887418769667728615294621794324991701747043837314582547449123056737759749463869303))) (.split 21 (pinCover (nat_lit 9373426118219014196180490820135839420203814170676808097820895968872001192733565136582177022453717383617501693106856155947755773869913539703)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 58038228358384215111825336254669210307307159133275489392708025641786777704949367367096203818771624556115462879799405950591706171510291205884158140473809096552787944300523619959))) (.split 21 (pinCover (nat_lit 10916140950084557254017544469339408560983711136431814309125093615936720653089451764452886250223700827283220193992349138775431605999875916919)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217273507585190558037193926423397967450545123018015510334802343904578029965627529937722571833714873239159080920280948016247)) (.done 7 .triv)) (.done 7 .triv)))) (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827043127328207336536200093567320232644096506401387800311990897815697856811248056701482416927935734863622533904322367456514568384931027126248450211982476417031894829794363540524196732453586807))) (.split 21 (pinCover (nat_lit 10916140950084557254017544469339408560983702058636633789485280692535354915691365881996089094767792928763168093750701160561319962738026087543)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217918735476906591913214811613193341404629941774025498704325045751542618851312591663480390748162068679821557950956670551159)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9419950639517323417261133427758392625724940022194976622173069654786528942738781498841917780820519781710882710718516964828566808448263586935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827043127328207336536200093567320232644096506401387800311990537368637621105316311507638478327054288126802735048197238521326690013455834940403839309907260046797023753489492978697072257911555959))) (.split 21 (pinCover (nat_lit 10916140950084557254017544469339408560983710602454407170672750635000844344741312206306744610800334734903861572706284315963045798968096457847)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217918735476906591913214811613193341404629971417252656305854340574088105235607189240648301029746621234242195164248769037431)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831227687632242548672932061350343979368941455426697029333291047719566314977368425707917857154069837382775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507586966673262457670756045594068193610157939468910530853924556705495652927185718199910946888126563447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115488227121779937046563996744700999427814489235645580115296559063785837243918773847676485308926740440791175515952080288817418491098963797798452472324198149951712872277878636928813240157990881143))) (.split 21 (pinCover (nat_lit 21828183834341309276076671207965924630254446868438783999210292140602858888268557498314582608186378656515027605379234781683336518804294144401158938592530924919)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21630372826892938218635108842421357707356359692356806010031406022815626919423143225256948718342751824276696050452743480288395722392592447827199397836928320887)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21828121793359943994512791114229951945312815105846500359491930994884289443492006350141157352603144017847901596482447185598404137836612877215271138769576396151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21828183834341309276076671207965924630902996961890279269734168504821714175266562908907806457055224389677193525432824603484970599025195546638024086512561030519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21828183834341309276076671207965924630902996961890279269734177048639487556421515022700608212734777420733475359143882048778599180729970820436007842457269831031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827043127328207336536200093567320232644096506401387800311990537368637621105316311507638478327045744309029353893245124728524934333902803884122005598849814753168442048714219180713316313202755447))) (.split 21 (pinCover (nat_lit 21774552602621342992431286873749902441749663615415929942211517803063782557810548781884488509957352652976569811331957022021417324039824183589229772638939514231)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217918735476906591913214807209806004657519410586632118114555012620381245125830172368358482434972770708208080315729165157495)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831227687632242548672932061350343979368941455426697029333291047719566314977368425707917857154069837382775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507586966673262457670756045594068193610157939468910530853924556705495652927185718199910946888126563447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507595510491035838825678516159712347760416147979705980270384424831213953047408437577257489540736877687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21881815066061275559722055542181946819407780214913133326732951386178563886879494095903544709443571732291446042162359238301630002637430725069192564362403644791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNYYYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 3 2 3684364 sub_11NNYYYN_part48 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part49 : AttachEnum :=
  (.split 2 (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827043127328207336536200093567320232644096506401387800311990537368637621105316311507638478327054288126802735048167595294169088484161012394917455015309682878886742168936938558059858965813069687))) (.split 21 (pinCover (nat_lit 10916140950084557254017544623255843808232418858647297042455531398120951552545871572850473012106717613839955131986725573105632289572018979959)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217918735476906591913214811613193341404629941774025498704325045751542618850934380999974522825308672404062844186071461528695)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173686823626724751066309087262508650223560612753893025071477263779009660616840924446193401995318362707392626912745598998267510054427932264329718619690345503917687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507586966673262457670756045594068193610157939468910530853924556705495652927185718199910946888126563447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507595510491035838825678516159712347760416147979705980270384424831213953047408437577257489540736877687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21828183834341309276076671207965924630902996961890279269734177048639487556421485379473450611205482598187988974849284471610688899145418266015370629165171344759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254666094562790903831507595510491035838825678516159712347760416147979705980270384424831213953047408437577257489540736877687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 1 1 3684364 sub_11NNYYYN_part49 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part47 : AttachEnum :=
  (.split 1 sub_11NNYYYN_part48 sub_11NNYYYN_part49)

private theorem sub_11NNYYYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 1 1 3684366 sub_11NNYYYN_part47 = true := by
  unfold sub_11NNYYYN_part47
  exact joinAttachSplit sub_11NNYYYN_part49_ok_lit sub_11NNYYYN_part48_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part50 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 133827047478477036740594004291805703181953737150012880303067300151634700426623676696330704558285098555188937376117037701136595039692833836795577769436102939310346372335809519780931995850615359351))) (.split 21 (pinCover (nat_lit 9373380691491913144280035202292449965956187993950874409286082519527172297931713376163375541273041374920689039973603567051985820914555290743)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9380678884235498217918735476906591913214811613193341404629941774025498704325045751542618851312591663480390748162068679821557950956670551159)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868880817329032478208947318185795215810808225011247475281023522911239600096370696439247537925635409407353805514722750204054770623436817527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868880817329032478854173947520265626989178259336679484951771335026471328065700600432915278532298582636186014684823676080812853682566857847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868880817329032478854173947520265626989178259336679484951800978253628929594995422978401662826896159804096296269376230501450066974665344119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21829021835123612750489699119174470967479405353159953947194125105371047012566252631935026869964307159162170327372796168203936930222395391326923283342719452535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868880817329032478854173947520265626707968177836168414169159594328965552849361458924525939882284118968696423260610314935513413182803936375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10868880817329032478854173947520265626989178259336679484951771335026471328065700600432915278154087919130318091831427400322099088797357835383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNYYYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 3684366 sub_11NNYYYN_part50 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part46 : AttachEnum :=
  (.split 0 sub_11NNYYYN_part47 sub_11NNYYYN_part50)

private theorem sub_11NNYYYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 3684367 sub_11NNYYYN_part46 = true := by
  unfold sub_11NNYYYN_part46
  exact joinAttachSplit sub_11NNYYYN_part50_ok_lit sub_11NNYYYN_part47_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part44 : AttachEnum :=
  (.split 10 sub_11NNYYYN_part45 sub_11NNYYYN_part46)

private theorem sub_11NNYYYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 3685391 sub_11NNYYYN_part44 = true := by
  unfold sub_11NNYYYN_part44
  exact joinAttachSplit sub_11NNYYYN_part46_ok_lit sub_11NNYYYN_part45_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part42 : AttachEnum :=
  (.split 4 sub_11NNYYYN_part43 sub_11NNYYYN_part44)

private theorem sub_11NNYYYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 3685407 sub_11NNYYYN_part42 = true := by
  unfold sub_11NNYYYN_part42
  exact joinAttachSplit sub_11NNYYYN_part44_ok_lit sub_11NNYYYN_part43_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part40 : AttachEnum :=
  (.split 26 sub_11NNYYYN_part41 sub_11NNYYYN_part42)

private theorem sub_11NNYYYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 70794271 sub_11NNYYYN_part40 = true := by
  unfold sub_11NNYYYN_part40
  exact joinAttachSplit sub_11NNYYYN_part42_ok_lit sub_11NNYYYN_part41_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part38 : AttachEnum :=
  (.split 9 sub_11NNYYYN_part39 sub_11NNYYYN_part40)

private theorem sub_11NNYYYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 70794783 sub_11NNYYYN_part38 = true := by
  unfold sub_11NNYYYN_part38
  exact joinAttachSplit sub_11NNYYYN_part40_ok_lit sub_11NNYYYN_part39_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part36 : AttachEnum :=
  (.split 25 sub_11NNYYYN_part37 sub_11NNYYYN_part38)

private theorem sub_11NNYYYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 104349215 sub_11NNYYYN_part36 = true := by
  unfold sub_11NNYYYN_part36
  exact joinAttachSplit sub_11NNYYYN_part38_ok_lit sub_11NNYYYN_part37_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part34 : AttachEnum :=
  (.split 5 sub_11NNYYYN_part35 sub_11NNYYYN_part36)

private theorem sub_11NNYYYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 104349247 sub_11NNYYYN_part34 = true := by
  unfold sub_11NNYYYN_part34
  exact joinAttachSplit sub_11NNYYYN_part36_ok_lit sub_11NNYYYN_part35_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part32 : AttachEnum :=
  (.split 22 sub_11NNYYYN_part33 sub_11NNYYYN_part34)

private theorem sub_11NNYYYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 108543551 sub_11NNYYYN_part32 = true := by
  unfold sub_11NNYYYN_part32
  exact joinAttachSplit sub_11NNYYYN_part34_ok_lit sub_11NNYYYN_part33_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part30 : AttachEnum :=
  (.split 8 sub_11NNYYYN_part31 sub_11NNYYYN_part32)

private theorem sub_11NNYYYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 108543807 sub_11NNYYYN_part30 = true := by
  unfold sub_11NNYYYN_part30
  exact joinAttachSplit sub_11NNYYYN_part32_ok_lit sub_11NNYYYN_part31_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part28 : AttachEnum :=
  (.split 7 sub_11NNYYYN_part29 sub_11NNYYYN_part30)

private theorem sub_11NNYYYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 108543935 sub_11NNYYYN_part28 = true := by
  unfold sub_11NNYYYN_part28
  exact joinAttachSplit sub_11NNYYYN_part30_ok_lit sub_11NNYYYN_part29_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part26 : AttachEnum :=
  (.split 6 sub_11NNYYYN_part27 sub_11NNYYYN_part28)

private theorem sub_11NNYYYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 108543999 sub_11NNYYYN_part26 = true := by
  unfold sub_11NNYYYN_part26
  exact joinAttachSplit sub_11NNYYYN_part28_ok_lit sub_11NNYYYN_part27_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part24 : AttachEnum :=
  (.split 24 sub_11NNYYYN_part25 sub_11NNYYYN_part26)

private theorem sub_11NNYYYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 125321215 sub_11NNYYYN_part24 = true := by
  unfold sub_11NNYYYN_part24
  exact joinAttachSplit sub_11NNYYYN_part26_ok_lit sub_11NNYYYN_part25_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part22 : AttachEnum :=
  (.split 23 sub_11NNYYYN_part23 sub_11NNYYYN_part24)

private theorem sub_11NNYYYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 133709823 sub_11NNYYYN_part22 = true := by
  unfold sub_11NNYYYN_part22
  exact joinAttachSplit sub_11NNYYYN_part24_ok_lit sub_11NNYYYN_part23_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part20 : AttachEnum :=
  (.split 18 sub_11NNYYYN_part21 sub_11NNYYYN_part22)

private theorem sub_11NNYYYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 133971967 sub_11NNYYYN_part20 = true := by
  unfold sub_11NNYYYN_part20
  exact joinAttachSplit sub_11NNYYYN_part22_ok_lit sub_11NNYYYN_part21_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part18 : AttachEnum :=
  (.split 17 sub_11NNYYYN_part19 sub_11NNYYYN_part20)

private theorem sub_11NNYYYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 134103039 sub_11NNYYYN_part18 = true := by
  unfold sub_11NNYYYN_part18
  exact joinAttachSplit sub_11NNYYYN_part20_ok_lit sub_11NNYYYN_part19_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part16 : AttachEnum :=
  (.split 16 sub_11NNYYYN_part17 sub_11NNYYYN_part18)

private theorem sub_11NNYYYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 134168575 sub_11NNYYYN_part16 = true := by
  unfold sub_11NNYYYN_part16
  exact joinAttachSplit sub_11NNYYYN_part18_ok_lit sub_11NNYYYN_part17_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part14 : AttachEnum :=
  (.split 15 sub_11NNYYYN_part15 sub_11NNYYYN_part16)

private theorem sub_11NNYYYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 134201343 sub_11NNYYYN_part14 = true := by
  unfold sub_11NNYYYN_part14
  exact joinAttachSplit sub_11NNYYYN_part16_ok_lit sub_11NNYYYN_part15_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part12 : AttachEnum :=
  (.split 14 sub_11NNYYYN_part13 sub_11NNYYYN_part14)

private theorem sub_11NNYYYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 134217727 sub_11NNYYYN_part12 = true := by
  unfold sub_11NNYYYN_part12
  exact joinAttachSplit sub_11NNYYYN_part14_ok_lit sub_11NNYYYN_part13_ok_lit (by rfl)

private theorem sub_11NNYYYN_part10_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNYYYN_part10_trie [538639] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538639 8 0 (.pin (.branch (some sub_11NNYYYN_part10_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNYYYN_part10 : AttachEnum :=
  (.pin (.branch (some sub_11NNYYYN_part10_trie) [] sub_11NNYYYN_part12))

private theorem sub_11NNYYYN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538639 8 0 sub_11NNYYYN_part10 = true := sub_11NNYYYN_part10_branch sub_11NNYYYN_part12 sub_11NNYYYN_part12_ok_lit

private noncomputable def sub_11NNYYYN_part51 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNYYYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538638 7 0 sub_11NNYYYN_part51 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part9 : AttachEnum :=
  (.split 0 sub_11NNYYYN_part10 sub_11NNYYYN_part51)

private theorem sub_11NNYYYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538638 7 1 sub_11NNYYYN_part9 = true := by
  unfold sub_11NNYYYN_part9
  exact joinAttachSplit sub_11NNYYYN_part51_ok_lit sub_11NNYYYN_part10_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part52 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538636 6 1 sub_11NNYYYN_part52 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part8 : AttachEnum :=
  (.split 1 sub_11NNYYYN_part9 sub_11NNYYYN_part52)

private theorem sub_11NNYYYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538636 6 3 sub_11NNYYYN_part8 = true := by
  unfold sub_11NNYYYN_part8
  exact joinAttachSplit sub_11NNYYYN_part52_ok_lit sub_11NNYYYN_part9_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part53 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNYYYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538632 5 3 sub_11NNYYYN_part53 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part7 : AttachEnum :=
  (.split 2 sub_11NNYYYN_part8 sub_11NNYYYN_part53)

private theorem sub_11NNYYYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538632 5 7 sub_11NNYYYN_part7 = true := by
  unfold sub_11NNYYYN_part7
  exact joinAttachSplit sub_11NNYYYN_part53_ok_lit sub_11NNYYYN_part8_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part54 : AttachEnum :=
  (.skipNonCanon false 16)

private theorem sub_11NNYYYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 7 sub_11NNYYYN_part54 = true := by decide +kernel

private noncomputable def sub_11NNYYYN_part6 : AttachEnum :=
  (.split 3 sub_11NNYYYN_part7 sub_11NNYYYN_part54)

private theorem sub_11NNYYYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 15 sub_11NNYYYN_part6 = true := by
  unfold sub_11NNYYYN_part6
  exact joinAttachSplit sub_11NNYYYN_part54_ok_lit sub_11NNYYYN_part7_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part4 : AttachEnum :=
  (.split 4 sub_11NNYYYN_part5 sub_11NNYYYN_part6)

private theorem sub_11NNYYYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 31 sub_11NNYYYN_part4 = true := by
  unfold sub_11NNYYYN_part4
  exact joinAttachSplit sub_11NNYYYN_part6_ok_lit sub_11NNYYYN_part5_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN_part2 : AttachEnum :=
  (.split 5 sub_11NNYYYN_part3 sub_11NNYYYN_part4)

private theorem sub_11NNYYYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 63 sub_11NNYYYN_part2 = true := by
  unfold sub_11NNYYYN_part2
  exact joinAttachSplit sub_11NNYYYN_part4_ok_lit sub_11NNYYYN_part3_ok_lit (by rfl)

private noncomputable def sub_11NNYYYN : AttachEnum :=
  (.split 6 sub_11NNYYYN_part1 sub_11NNYYYN_part2)

private theorem sub_11NNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 127 sub_11NNYYYN = true := by
  unfold sub_11NNYYYN
  exact joinAttachSplit sub_11NNYYYN_part2_ok_lit sub_11NNYYYN_part1_ok_lit (by rfl)

private noncomputable def sub_11NNYYY : AttachEnum :=
  (.split 10 sub_11NNYYYY sub_11NNYYYN)

private theorem sub_11NNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 538624 4 1151 sub_11NNYYY = true := by
  unfold sub_11NNYYY
  exact joinPieces sub_11NNYYYN_ok_lit sub_11NNYYYY_ok_lit (by rfl)

private noncomputable def sub_11NNYYN : AttachEnum :=
  (.split 10 (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 2141285407885437344444239235921675617510096983)) (.skipNonCanon false 25)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 747140298630032152132880710749173104863346775)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 47110340735603190452053367651420101949146529879)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 18 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 9 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915778240536597261659165789338282781216958090950991027918028623754614745431554979162042787968042233300580746100431232922334796354464908407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 21720921370901376708738642406778355477989486452391960813489267733853818853372364773589737907253840245142564461802071768425172453085315544040634579905646167415))) (.split 21 (pinCover (nat_lit 25439072496276530055495475624358786501503218350505679416132848856767828493310620379554534122112078787098390172076126102713529625614577626437363015503671461239)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21989067709116129871658132943784179975691776121049477476834734069330914319798088246461695930355699785008901707584080627529659624331214125195333350876961113463)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038228358384215115219973826082517302630102237512268862707350396276508137232660201556689271100099344370655109492317273880474644466114028064171479389354768078283705364889339511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891525653266659967664840369974516468292291682091992973013391612185910354611648023140510984662661204081006494429176362298641281708907279471415400207710420760270077945489428753549175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21631246003838570178514001305079735269691284245293543064919628330108839151759917345477071606916419048555585836794732842808464495969119827864913340000261703031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462159385639295757458205218303672422623153986045015531322730405392370372576933936410266566530459274191015819409355431952761866156682937697655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731426617522294858571622545248886568101992311830848039136658188476046591086388290365862807466237285446678062174199081778415223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107696394868749413566581022045843158825557745235297259585330408423055801063371904446710672617717084173458275679757955148940919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 21721698136263284813575850261202623428970041291433924687814044519029591429743011241962466269614287498096810565749930284787641425427770838074547688903381419383))) (.split 21 (pinCover (nat_lit 58040162514156179146244840051927545729276507352574491891130824991680192821482352365510460825944376999743094696870434172785673711988367750022172069171898512963014196325481252471)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085226958413670007484182659739940283280212046612605613309371740329923938195038490759343466049164471936260553661095698945886062710957024758937842713127007356535)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170070127708130027584471773371020705862135719293626063900912006925609310606581533706893714469599713434822905222421991282917194317140570934122612469850178935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9419882149723706668422675836665819469643904006628421639461914975312754929829963648542548501326171732985316215290984012585393235570137826423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179146244840051927545730771978027915595107220898484788246619524075637856782275411090969980842151667388783603786926730307890778919924114372194073380691473447061111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038230245394220574275726403709795243213737979869645132484696850831503095709388739812668494882397406329210975971016125146311415269770109319251833317955026143269313494442444407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 4734121647212297404041000670907704558464628678924347773172882461415056124747974671613205562898346936740661414341065114487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040164401166184605301430630337127145768641326574381495614021588053286594942633732622101016070791270831208115302496864481917438395751737285460165040403107181352768320627607159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))

private theorem sub_11NNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 536576 3 1279 sub_11NNYYN = true := by decide +kernel

private noncomputable def sub_11NNYY : AttachEnum :=
  (.split 11 sub_11NNYYY sub_11NNYYN)

private theorem sub_11NNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 536576 3 3327 sub_11NNYY = true := by
  unfold sub_11NNYY
  exact joinPieces sub_11NNYYN_ok_lit sub_11NNYYY_ok_lit (by rfl)

private noncomputable def sub_11NNYN : AttachEnum :=
  (.split 11 (.split 10 (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5986310706529156725679898725992859061452300307398759)) (.skipNonCanon false 25)) (.split 0 (pinCover (nat_lit 11692292032188201498835701714348471489679079768167)) (.skipNonCanon false 24))) (.split 2 (.split 0 (pinCover (nat_lit 5986447724441908832303238544957604106338106431504487)) (.skipNonCanon false 25)) (.done 7 .triv))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 66924013698877944984066212551126109848076375)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 23945242859480631378537049961668285621581429010858087)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1496578457174704806334790974730737341410458388660327)) (.skipNonCanon false 26)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 803469046086442130805955622476284308689013113499762456264823)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11692013147648685094036019019986488596582056853607)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 18 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 9 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908934064085541076356981618009309316766349064329690314415116831396346695811154720916977203213405313832386207146481058080259296694156138112253229394953591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115488227121779937053649504966155738845944109914686655893963770294152212712973448364185045387053911526104068440179381636981275476418961915020011473832052243189212883841597168378247811314575738743))) (.split 21 (pinCover (nat_lit 25439072496276530055495107879637331240083092462798222240858499135603921539169463879086040628784760598947380765747380172899514620977949672861124245296953427319)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309604425085780169902803993163130826537821116044942708002033677420442829901231737975760780808351000401995535378711425026924307729690646312810446367392663159)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972255028045942265467728205209592278160082683242052004073107493607858420865799628035471251264228991807481265025436485239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173691013664698305279312784860729909585450036409531688981840412628930789415756147079794714834673637058455977179497556777361528076991632772227929001373694350722679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038228358384215115219973826082517304118347789546848238275616169565001855329885148847160231181893091739240359669575914041326988519244469400284857776779182063009617005677512311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462159385639295757458206490401194129082341582287704232049371911062876196162565677202241386042768783893351512112994740285889196734005653341559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 13 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173690309656786536337451877156055533731425972274728748427012112283691559788833577950083607599870636573192308192867810367048390293301334458680194017329868044371575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 13 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107695749621183303421970589080648150512399011354532828048542856520201518169851424447896255444781133185460407522888741414897271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 9420284923764394447203981798308247551708079119768519555830458439209618232654808261210853341978898252280959115411130094086557052574844060791))) (.split 21 (pinCover (nat_lit 21684878053918675430396068047493028696313516633259340789139039936714272962568847608643009115889330634018941994466680547624896299406540302573982344395569562999)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260499763786239695015669546344240692900543262597325086713425409826217515897029876110905355517552035191)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571486294298307881457388030534578184355710262296803581635476075394797247702140364200421168054412925349431044871273644931523930688752284992887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916141304991693472626715406654431076307254517189564021665851122685093035010926997640719313938207608854283067557117243254871594489486705783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430396048621725091305186993529485061829260568182120984036666775933606133498641791420541465299523850176436288641767156398259425306261369455991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149365409364163615392460791797891107695749601482600937223944456743465571501942380745200607870551806344873695191669455709290551605192829249872466873154989590135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 4078472264104256426437753358276912822006207274015968530281347534315107058544295762587921655253773196658564046723284009847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878872278814398633143513315605074947558627295125825067938300251136297080604271316128638773492199689089300390092581235423423567200404782846530642951865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 11565240607485736280185270211347161859227735)) (.skipNonCanon false 24)) (.done 7 .triv)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 11193930370058841984831725447141581748437079)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11692024597470015516607700158888591966626348269671)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 66924013698959074622329703505370070206382167)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))) (.split 10 (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 11972712862817770536295525117630620304943004954656871)) (.skipNonCanon false 25)) (.done 7 .triv)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5986858770340054065382033548881590233478689376436327)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5986310728830072439249179679661891027410904686788711)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11150375509691104405320876326969156753686615)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,256)]))))

private theorem sub_11NNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 532480 2 3583 sub_11NNYN = true := by decide +kernel

private noncomputable def sub_11NNY : AttachEnum :=
  (.split 12 sub_11NNYY sub_11NNYN)

private theorem sub_11NNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 532480 2 7679 sub_11NNY = true := by
  unfold sub_11NNY
  exact joinPieces sub_11NNYN_ok_lit sub_11NNYY_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531984 6 14 sub_11NNNYYYYY = true := by decide +kernel

private def sub_11NNNYYYYNY_part3_trie : Trie := ⟨12243640549243759178524187320396263063145082836384170996710808265612175408665938507726569213164135105421214239618016049127610918038636110533639068667566002293150309762845955462605906569705748828123391874597507096903307931333402005024014745454930907946645707330319278968823631607200121276806583919427611988562555764126169091096288330773732499861736032785251667084794139341331828995503320350375502920993402155814123326227679101193604334576402256440272683135373868696556682924451626398681493983968945833387344888⟩

private noncomputable def sub_11NNNYYYYNY_part6 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 16 1 35127400 sub_11NNNYYYYNY_part6 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part8 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 32 1 17301704 sub_11NNNYYYYNY_part8 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part10 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 64 1 8913280 sub_11NNNYYYYNY_part10 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 128 1 4719360 sub_11NNNYYYYNY_part12 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 256 1 2884096 sub_11NNNYYYYNY_part14 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 4194304 1 28377088 sub_11NNNYYYYNY_part16 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 65536 1 8830976 sub_11NNNYYYYNY_part18 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 8388608 1 52461568 sub_11NNNYYYYNY_part20 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 32768 1 16932864 sub_11NNNYYYYNY_part22 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 16777216 1 100679680 sub_11NNNYYYYNY_part24 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 16384 1 33566720 sub_11NNNYYYYNY_part26 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 131072 1 786945 sub_11NNNYYYYNY_part28 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 33554432 1 67645441 sub_11NNNYYYYNY_part30 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part32 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4784388609934387584857819756146739287753460643927154366592637742832850015811679241929897237499396373648778173233858937719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 8192 1 68687875 sub_11NNNYYYYNY_part32 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part34 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173752833702512546474462707307444417125641506147272370082434189959563171696446714774735854037380711601231354146034918707171649502442201255314807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 67108864 1 1841155 sub_11NNNYYYYNY_part34 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part36 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464717695191218337436462584504007620171621383091524587827735203829429240111954823015613499975474022263)) (pinCover (nat_lit 50208556545618358194885617648374711226770675349728126855126373492048277853522773971028796767494066886988093013840391019706911469526132490172344005967151101190130313140485883511))) (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128738122159374695853303665621412829978570629798635691249123226013755874920300546023119608536870768150166666122997196833001899225516136926640155022141968025463)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526512577060529213236025968029432422344278179381260398761615060812473773447631764563943171309766606470289179847516399767517403599452073679140400852502997958556988904784657737961189285516955906191312159847643482487)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464717695191218337436462584504007620171621383091524587827735203829429240111954823015613499975474022263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464786047819330226442356101368049238304890288094591818273332869486583461212623028992042628328155449207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464717695191218337315101564802502100004462528561808881667647921331027562225009345190898308558737311607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115500741454707232324730464480863150137814491596998439480986764768272321102483926094354447898647704567243447915738372350868563891203940383527345357502746109398189281503291837271674944511620089719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (pinCover (nat_lit 50084891344881354227940274955694349854465076484371412651944644057533271069405934092333030506494081100530369245430077494571611275995165916024565611114156073432334292298928031351))) (.split 21 (pinCover (nat_lit 21684877235558536461957680689907688994462759117880011185923772236565744863593989237984163453479548035855094160432100827920904067001748509281138186019205023095)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462027457207440322124019881241169853508932902744274070873797762891407782192120924914973608307837922803516940930119386319902868580785939613047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789989638695993464893563029149885858896151089942195388416685435607577367785160948909175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173686884050815547521735421848892643928862559468678473472959999206048833149974974297192672486515384275034483811379135780885776903794199751128859225193442313242231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178060199034768234941777970099039855854107596696267471294351404219797618076161276058830054762566643149879104787738834820729413201147912697720503422240818807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 1 1 3939334 sub_11NNNYYYYNY_part36 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part37 : AttachEnum :=
  (.split 12 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200769947820367821277242990768782213020090851056117605821155586701312802174068184623644867642326417536225559432042225750206551462489388066027341565372643086491115709533494707423095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607483289932690983364027581527495729255076928746002335435195741864143900177455698673186718203188220414309124165987271799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298029958154856830145274465683468718245751)) (pinCover (nat_lit 21668119956362324217301799461301081628841746138554675195758859158189902093150524059091721820190115651269132953154448723726802838032416274308113930907232044407))) (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298029958154856830145274465683468718245751)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298028867833365797524467642539223357130615)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019540129766400917589213148182569167417311534372286152934230442625351145108834357946746431432665098688237976616584931220271235101196824938359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952769499891705408769105607376820466328402329959284551802961763776278780031174587784332711762186055984246925933186211670148218529903865117042740290622708426551172513849127467026295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 265649725713997472327956870966968984472992746553861742021400188815390337372866629820672998120691143609997833585620836917054434823545064760774118244394986610234258113383925309099615599262931241081573071551776688247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952769499891705408769105607376820466328403822457663753593614057284380540486988984157060508722131401643919331492739382743275149668927018578542747270169114893851809833907927675635575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115497094763094262517112653928814359173905679683781885450528398501277160377139679961355619210409330401771105045126883737264760825655340254729926834405234950933457585716536115925168216350688085879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496222193827523232894370053918617613995850632780875600903920917533830396661447272804121667473760708503384748607765554511316181415791248221242629617533454199)) (pinCover (nat_lit 50086948124918800523790851784104910710794515810610116177732928470633676557083374518101944752347006839355808981952432606306746765082364955910766001148960196670280995364539532919))) (.split 21 (pinCover (nat_lit 21684878053918675431888968512939369498694338369458314217874496807117878718913364639457463416918679511522036758741314935658922930124213854739356429472736806263)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496152904395764001621808070624405127056960132952097274291768139133391756282439490066509975754145268917878572783232539932879501446412087734096997368998528887)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1640714828064109233343835223915648762274569896939522558140481155783242704115512524509883016233914901345065298137209199946755885556564732258766321407317713289315402038555697978595369569912581451740033592917111809903378898938383359352552322525929998967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511295576665616366942226299956270165657793831279797405555042700654764301483697948209441522378216725829753652476302951180101142713704394487864414514488274279467212290697252840015735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430264189034570408937799473703112989072734778462805108503508893797959545203730815975991136155338909512133544394936364188547639838161303045495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496222193827523232894370053918617613995850632780875600903920917533830396540056580926994524682063579364173799333343251400882169633634185242491050123199907703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496222193827523232894370053918617613995850632780875600903920917533830396661443567513805179428415452778529990618487642378286365617761792238445774838748809079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831507338042550324989339586787272835194028433897820733039399636522304538754209912420049608942331743666015822344850039541687470039803974181546025869560258429697071757376778027143862951199770487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_11NNNYYYYNY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 3939854 sub_11NNNYYYYNY_part37 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part35 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part36 sub_11NNNYYYYNY_part37)

private theorem sub_11NNNYYYYNY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 3939855 sub_11NNNYYYYNY_part35 = true := by
  unfold sub_11NNNYYYYNY_part35
  exact joinAttachSplit sub_11NNNYYYYNY_part37_ok_lit sub_11NNNYYYYNY_part36_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part33 : AttachEnum :=
  (.split 26 sub_11NNNYYYYNY_part34 sub_11NNNYYYYNY_part35)

private theorem sub_11NNNYYYYNY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 71048719 sub_11NNNYYYYNY_part33 = true := by
  unfold sub_11NNNYYYYNY_part33
  exact joinAttachSplit sub_11NNNYYYYNY_part35_ok_lit sub_11NNNYYYYNY_part34_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part31 : AttachEnum :=
  (.split 13 sub_11NNNYYYYNY_part32 sub_11NNNYYYYNY_part33)

private theorem sub_11NNNYYYYNY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 71056911 sub_11NNNYYYYNY_part31 = true := by
  unfold sub_11NNNYYYYNY_part31
  exact joinAttachSplit sub_11NNNYYYYNY_part33_ok_lit sub_11NNNYYYYNY_part32_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part29 : AttachEnum :=
  (.split 25 sub_11NNNYYYYNY_part30 sub_11NNNYYYYNY_part31)

private theorem sub_11NNNYYYYNY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 104611343 sub_11NNNYYYYNY_part29 = true := by
  unfold sub_11NNNYYYYNY_part29
  exact joinAttachSplit sub_11NNNYYYYNY_part31_ok_lit sub_11NNNYYYYNY_part30_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part27 : AttachEnum :=
  (.split 17 sub_11NNNYYYYNY_part28 sub_11NNNYYYYNY_part29)

private theorem sub_11NNNYYYYNY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 104742415 sub_11NNNYYYYNY_part27 = true := by
  unfold sub_11NNNYYYYNY_part27
  exact joinAttachSplit sub_11NNNYYYYNY_part29_ok_lit sub_11NNNYYYYNY_part28_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part25 : AttachEnum :=
  (.split 14 sub_11NNNYYYYNY_part26 sub_11NNNYYYYNY_part27)

private theorem sub_11NNNYYYYNY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 104758799 sub_11NNNYYYYNY_part25 = true := by
  unfold sub_11NNNYYYYNY_part25
  exact joinAttachSplit sub_11NNNYYYYNY_part27_ok_lit sub_11NNNYYYYNY_part26_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part23 : AttachEnum :=
  (.split 24 sub_11NNNYYYYNY_part24 sub_11NNNYYYYNY_part25)

private theorem sub_11NNNYYYYNY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 121536015 sub_11NNNYYYYNY_part23 = true := by
  unfold sub_11NNNYYYYNY_part23
  exact joinAttachSplit sub_11NNNYYYYNY_part25_ok_lit sub_11NNNYYYYNY_part24_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part21 : AttachEnum :=
  (.split 15 sub_11NNNYYYYNY_part22 sub_11NNNYYYYNY_part23)

private theorem sub_11NNNYYYYNY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 121568783 sub_11NNNYYYYNY_part21 = true := by
  unfold sub_11NNNYYYYNY_part21
  exact joinAttachSplit sub_11NNNYYYYNY_part23_ok_lit sub_11NNNYYYYNY_part22_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part19 : AttachEnum :=
  (.split 23 sub_11NNNYYYYNY_part20 sub_11NNNYYYYNY_part21)

private theorem sub_11NNNYYYYNY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 129957391 sub_11NNNYYYYNY_part19 = true := by
  unfold sub_11NNNYYYYNY_part19
  exact joinAttachSplit sub_11NNNYYYYNY_part21_ok_lit sub_11NNNYYYYNY_part20_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part17 : AttachEnum :=
  (.split 16 sub_11NNNYYYYNY_part18 sub_11NNNYYYYNY_part19)

private theorem sub_11NNNYYYYNY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 130022927 sub_11NNNYYYYNY_part17 = true := by
  unfold sub_11NNNYYYYNY_part17
  exact joinAttachSplit sub_11NNNYYYYNY_part19_ok_lit sub_11NNNYYYYNY_part18_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part15 : AttachEnum :=
  (.split 22 sub_11NNNYYYYNY_part16 sub_11NNNYYYYNY_part17)

private theorem sub_11NNNYYYYNY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217231 sub_11NNNYYYYNY_part15 = true := by
  unfold sub_11NNNYYYYNY_part15
  exact joinAttachSplit sub_11NNNYYYYNY_part17_ok_lit sub_11NNNYYYYNY_part16_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part13 : AttachEnum :=
  (.split 8 sub_11NNNYYYYNY_part14 sub_11NNNYYYYNY_part15)

private theorem sub_11NNNYYYYNY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217487 sub_11NNNYYYYNY_part13 = true := by
  unfold sub_11NNNYYYYNY_part13
  exact joinAttachSplit sub_11NNNYYYYNY_part15_ok_lit sub_11NNNYYYYNY_part14_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part11 : AttachEnum :=
  (.split 7 sub_11NNNYYYYNY_part12 sub_11NNNYYYYNY_part13)

private theorem sub_11NNNYYYYNY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217615 sub_11NNNYYYYNY_part11 = true := by
  unfold sub_11NNNYYYYNY_part11
  exact joinAttachSplit sub_11NNNYYYYNY_part13_ok_lit sub_11NNNYYYYNY_part12_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part9 : AttachEnum :=
  (.split 6 sub_11NNNYYYYNY_part10 sub_11NNNYYYYNY_part11)

private theorem sub_11NNNYYYYNY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217679 sub_11NNNYYYYNY_part9 = true := by
  unfold sub_11NNNYYYYNY_part9
  exact joinAttachSplit sub_11NNNYYYYNY_part11_ok_lit sub_11NNNYYYYNY_part10_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part7 : AttachEnum :=
  (.split 5 sub_11NNNYYYYNY_part8 sub_11NNNYYYYNY_part9)

private theorem sub_11NNNYYYYNY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217711 sub_11NNNYYYYNY_part7 = true := by
  unfold sub_11NNNYYYYNY_part7
  exact joinAttachSplit sub_11NNNYYYYNY_part9_ok_lit sub_11NNNYYYYNY_part8_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part5 : AttachEnum :=
  (.split 4 sub_11NNNYYYYNY_part6 sub_11NNNYYYYNY_part7)

private theorem sub_11NNNYYYYNY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217727 sub_11NNNYYYYNY_part5 = true := by
  unfold sub_11NNNYYYYNY_part5
  exact joinAttachSplit sub_11NNNYYYYNY_part7_ok_lit sub_11NNNYYYYNY_part6_ok_lit (by rfl)

private theorem sub_11NNNYYYYNY_part3_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part3_trie [531983] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531983 9 0 (.pin (.branch (some sub_11NNNYYYYNY_part3_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNYYYYNY_part3 : AttachEnum :=
  (.pin (.branch (some sub_11NNNYYYYNY_part3_trie) [] sub_11NNNYYYYNY_part5))

private theorem sub_11NNNYYYYNY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531983 9 0 sub_11NNNYYYYNY_part3 = true := sub_11NNNYYYYNY_part3_branch sub_11NNNYYYYNY_part5 sub_11NNNYYYYNY_part5_ok_lit

private noncomputable def sub_11NNNYYYYNY_part38 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYYNY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531982 8 0 sub_11NNNYYYYNY_part38 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part2 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part3 sub_11NNNYYYYNY_part38)

private theorem sub_11NNNYYYYNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531982 8 1 sub_11NNNYYYYNY_part2 = true := by
  unfold sub_11NNNYYYYNY_part2
  exact joinAttachSplit sub_11NNNYYYYNY_part38_ok_lit sub_11NNNYYYYNY_part3_ok_lit (by rfl)

private def sub_11NNNYYYYNY_part40_trie : Trie := ⟨12216764667602950223032755949109432857005045162017072284967199554738584671921617560600694132755923743444741857185956629680918883540282442253537044432972907504879907440484284869284337188967689124508973955245816700249057151816517110343888447916363599784615343816013569562796929580164447040935458653356694020242173573479177008097923244216325277938236291313391846642074211730716397959913288277345756892312888298323249993371714841562851201130380075289649056043064472619624158134053786077209060711899700322594030584⟩

private noncomputable def sub_11NNNYYYYNY_part43 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 128 1 4719456 sub_11NNNYYYYNY_part43 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part45 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 32 1 19398744 sub_11NNNYYYYNY_part45 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part47 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 64 1 9961744 sub_11NNNYYYYNY_part47 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part49 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 16 1 39321608 sub_11NNNYYYYNY_part49 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part51 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 256 1 2884100 sub_11NNNYYYYNY_part51 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part53 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 4194304 1 28377088 sub_11NNNYYYYNY_part53 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part55 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 65536 1 42385408 sub_11NNNYYYYNY_part55 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part57 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part57_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 8388608 1 52461576 sub_11NNNYYYYNY_part57 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part59 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part59_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 32768 1 84041728 sub_11NNNYYYYNY_part59 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part61 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part61_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 16777216 1 100810752 sub_11NNNYYYYNY_part61 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part63 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part63_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 16384 1 33566721 sub_11NNNYYYYNY_part63 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part65 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part65_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 131072 1 786949 sub_11NNNYYYYNY_part65 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part67 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part67_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 33554432 1 67645441 sub_11NNNYYYYNY_part67 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part69 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 11032049029578830471774367763308209893476585319503729780219633620240599165781841670437291228954637656082291284733003595497309477381529994359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part69_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 8192 1 68687875 sub_11NNNYYYYNY_part69 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part71 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21630376944230511865424838809875571747011271151555630411358910709415169503118007821493774531701284780974671544222182066549680342661380572219666381712834758007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part71_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 67108864 1 1841155 sub_11NNNYYYYNY_part71 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part73 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116343354190629403216087029781908749510358853113706963368945391590756923110044597658428268441324644325337836143609978185155654652826421080437621907856470735647947104435906231809418637292440979319))) (.split 20 (pinCover (nat_lit 115487896574822116939973543633568497478174994680592069456665436132419384443000366327699453669123124638529395292765888197836130807469299982534506440858777203068163738538677913325120874436894066551)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526510640884676108755889298004413977177060563327663165671181670994586799681406107994793123809137380779673124070015232414736907066334060188704362511883391806610645614190571472370357556757475893489341020141511706999)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973543633568497478174994680592069456665436132419384443000366327699453668843571127498052666504683472811296679119270787624741549947676250931984490173798865903438885547146413943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973543633568497478174994680592069456665436132419384443000523938129146851800378981092604936204813752038490014647897630851266930348637562078990422004645643462397314772547864439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973543633568497478174994680592069456665436132419384443000366327699453669123124638529395292644527178134625287302141128004790734698689920569762060651732435500405683020157355895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 50090461923552057207196063395375479107530894397447370007011369703017850347788053887424072694855639956064230282364900461293796882736376541334407510141005871651955077631632803447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50084891344881354227940274955694349854465007994577795903106186466440697912988062731323503841916995383136388798208187406958877348307379933094742343880810707581653865936525002359))) (.split 21 (pinCover (nat_lit 21684878053918675430194412517037775808242351579823146749778747992214243454733304839677847398379967673105275027700135098877195589877190907923769787952482747767)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607483289932690983364027581527495729255076928746002335435195741864143900177455698673186718202878735404487779098336232567)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430264189034570408937799473703112989072787878499922569464937078493101466137021344552223789175105957074473232452994828718545500182719217337719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607483289932690983364027581527495729255076928746002335435195741864143900177455698673186718203188220414309124165987271799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085701251321421951182909805795003901345279847379944779131586105295292155823887403638690718399171041108122031692571817758709614022528413317949750406890511730295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179145939804211534938644242216107224255728155775852411973821812860260850152192279652230016852970880815500843153910156935459737073721164537124531121231209860957815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10915778240536597261003838548418631956719173320888570984213464482207203347913956312117671673722809192645089428924795626869982892310040413303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNY_part73_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 1 1 3939334 sub_11NNNYYYYNY_part73 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part74 : AttachEnum :=
  (.split 12 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200769947820367821277246744955808082999798318157224959025591611805931811285868822145315795299822687718312455856469626682384786654314716134910348840540501092863954902440051639256951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607483289932690983364027581527495729255076928746002335435195741864143900177455698673186718203188220414309124165987271799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21668119956362324217301799461301081628841746138554675195758859158189902093150524059091721820190115651269132953154448723726802838032416274308113930907232044407))) (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298029958154856830145274465683468718245751)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298028867833365797524467642539223357130615)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019540129766400917589213148182569167417311534372286152934230442625351145108834357946746431432665098688237976616584931220271235101196824938359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952769499891705408769105607376820466328402329959284551802961763776278780031174587784332711762186055984246925933186211670148218529903865117042740290622708426551172513849127467026295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200777283040327901088204467634926466009085605859752627394438231677046821946642418568882916122843092004742486392386453677400524172260848678786457229187255639350797119699411547654007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952769499891705408769105607376820466328403822457663753593614057284380540486988984157060508722131401643919331492739382743275149668927018578542747270169114893851809833907927675635575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21829851652304526541039942004485531403726881441543301908513511200623933109026540021958150803456966167683829157357788434048058206908872897507336621720740103543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50086948124918800523790851784104910710794515810610116177732928470633676557083374518101944752347006839355808981952432606306746765082364955910766001148960196670280995364539532919))) (.split 21 (pinCover (nat_lit 21684878053918675431888968512939369498694338369458314217874496807117878718913364639457463416918679511522036758741314935658922930124213854739356429472736806263)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58038230245394220570791408325226111577274381067457340492058995893821246028202632816150364651050467952512665528980286132023856789334656013323637301246716410413173024788733560439)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 711546632406515243959139678268207877221840147228291932176430315116636788737811795375691748187062927219684918485576685949983332886785998704049367080560831967243957077953040744111740739207841623746421597374013842581598302080577112439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551372106375065041102318163524843276024558338786021790469069248419037308903130435480468773563800275940467606520681739270293597878115630687865792119006231401391804349796298245909827083716787945212023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085394698147717091726368447590376919109597170767108436229557606380053595583561379688678998292421569175660603968343123591788771116790802152826404865131495360119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916141304991693471981485978014811254975562318808535944927217781201726132419747947443590304584429284919570791662283317505311278500876977271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594435574890487786895302037325166371581154065760619468714977062979219099901257967430759152726715940836338722881619133538213855014005965964998011427241656889102429136900276551871323514756586888453130554892748919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58038232132404226029847161721213528486094748282037667357635129240587119229126945763491902197448812545933155049936275223635762586060998479639931462987906098368855403164627699319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_11NNNYYYYNY_part74_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 3939854 sub_11NNNYYYYNY_part74 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part72 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part73 sub_11NNNYYYYNY_part74)

private theorem sub_11NNNYYYYNY_part72_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 3939855 sub_11NNNYYYYNY_part72 = true := by
  unfold sub_11NNNYYYYNY_part72
  exact joinAttachSplit sub_11NNNYYYYNY_part74_ok_lit sub_11NNNYYYYNY_part73_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part70 : AttachEnum :=
  (.split 26 sub_11NNNYYYYNY_part71 sub_11NNNYYYYNY_part72)

private theorem sub_11NNNYYYYNY_part70_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 71048719 sub_11NNNYYYYNY_part70 = true := by
  unfold sub_11NNNYYYYNY_part70
  exact joinAttachSplit sub_11NNNYYYYNY_part72_ok_lit sub_11NNNYYYYNY_part71_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part68 : AttachEnum :=
  (.split 13 sub_11NNNYYYYNY_part69 sub_11NNNYYYYNY_part70)

private theorem sub_11NNNYYYYNY_part68_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 71056911 sub_11NNNYYYYNY_part68 = true := by
  unfold sub_11NNNYYYYNY_part68
  exact joinAttachSplit sub_11NNNYYYYNY_part70_ok_lit sub_11NNNYYYYNY_part69_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part66 : AttachEnum :=
  (.split 25 sub_11NNNYYYYNY_part67 sub_11NNNYYYYNY_part68)

private theorem sub_11NNNYYYYNY_part66_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 104611343 sub_11NNNYYYYNY_part66 = true := by
  unfold sub_11NNNYYYYNY_part66
  exact joinAttachSplit sub_11NNNYYYYNY_part68_ok_lit sub_11NNNYYYYNY_part67_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part64 : AttachEnum :=
  (.split 17 sub_11NNNYYYYNY_part65 sub_11NNNYYYYNY_part66)

private theorem sub_11NNNYYYYNY_part64_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 104742415 sub_11NNNYYYYNY_part64 = true := by
  unfold sub_11NNNYYYYNY_part64
  exact joinAttachSplit sub_11NNNYYYYNY_part66_ok_lit sub_11NNNYYYYNY_part65_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part62 : AttachEnum :=
  (.split 14 sub_11NNNYYYYNY_part63 sub_11NNNYYYYNY_part64)

private theorem sub_11NNNYYYYNY_part62_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 104758799 sub_11NNNYYYYNY_part62 = true := by
  unfold sub_11NNNYYYYNY_part62
  exact joinAttachSplit sub_11NNNYYYYNY_part64_ok_lit sub_11NNNYYYYNY_part63_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part60 : AttachEnum :=
  (.split 24 sub_11NNNYYYYNY_part61 sub_11NNNYYYYNY_part62)

private theorem sub_11NNNYYYYNY_part60_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 121536015 sub_11NNNYYYYNY_part60 = true := by
  unfold sub_11NNNYYYYNY_part60
  exact joinAttachSplit sub_11NNNYYYYNY_part62_ok_lit sub_11NNNYYYYNY_part61_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part58 : AttachEnum :=
  (.split 15 sub_11NNNYYYYNY_part59 sub_11NNNYYYYNY_part60)

private theorem sub_11NNNYYYYNY_part58_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 121568783 sub_11NNNYYYYNY_part58 = true := by
  unfold sub_11NNNYYYYNY_part58
  exact joinAttachSplit sub_11NNNYYYYNY_part60_ok_lit sub_11NNNYYYYNY_part59_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part56 : AttachEnum :=
  (.split 23 sub_11NNNYYYYNY_part57 sub_11NNNYYYYNY_part58)

private theorem sub_11NNNYYYYNY_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 129957391 sub_11NNNYYYYNY_part56 = true := by
  unfold sub_11NNNYYYYNY_part56
  exact joinAttachSplit sub_11NNNYYYYNY_part58_ok_lit sub_11NNNYYYYNY_part57_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part54 : AttachEnum :=
  (.split 16 sub_11NNNYYYYNY_part55 sub_11NNNYYYYNY_part56)

private theorem sub_11NNNYYYYNY_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 130022927 sub_11NNNYYYYNY_part54 = true := by
  unfold sub_11NNNYYYYNY_part54
  exact joinAttachSplit sub_11NNNYYYYNY_part56_ok_lit sub_11NNNYYYYNY_part55_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part52 : AttachEnum :=
  (.split 22 sub_11NNNYYYYNY_part53 sub_11NNNYYYYNY_part54)

private theorem sub_11NNNYYYYNY_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217231 sub_11NNNYYYYNY_part52 = true := by
  unfold sub_11NNNYYYYNY_part52
  exact joinAttachSplit sub_11NNNYYYYNY_part54_ok_lit sub_11NNNYYYYNY_part53_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part50 : AttachEnum :=
  (.split 8 sub_11NNNYYYYNY_part51 sub_11NNNYYYYNY_part52)

private theorem sub_11NNNYYYYNY_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217487 sub_11NNNYYYYNY_part50 = true := by
  unfold sub_11NNNYYYYNY_part50
  exact joinAttachSplit sub_11NNNYYYYNY_part52_ok_lit sub_11NNNYYYYNY_part51_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part48 : AttachEnum :=
  (.split 4 sub_11NNNYYYYNY_part49 sub_11NNNYYYYNY_part50)

private theorem sub_11NNNYYYYNY_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217503 sub_11NNNYYYYNY_part48 = true := by
  unfold sub_11NNNYYYYNY_part48
  exact joinAttachSplit sub_11NNNYYYYNY_part50_ok_lit sub_11NNNYYYYNY_part49_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part46 : AttachEnum :=
  (.split 6 sub_11NNNYYYYNY_part47 sub_11NNNYYYYNY_part48)

private theorem sub_11NNNYYYYNY_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217567 sub_11NNNYYYYNY_part46 = true := by
  unfold sub_11NNNYYYYNY_part46
  exact joinAttachSplit sub_11NNNYYYYNY_part48_ok_lit sub_11NNNYYYYNY_part47_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part44 : AttachEnum :=
  (.split 5 sub_11NNNYYYYNY_part45 sub_11NNNYYYYNY_part46)

private theorem sub_11NNNYYYYNY_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217599 sub_11NNNYYYYNY_part44 = true := by
  unfold sub_11NNNYYYYNY_part44
  exact joinAttachSplit sub_11NNNYYYYNY_part46_ok_lit sub_11NNNYYYYNY_part45_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part42 : AttachEnum :=
  (.split 7 sub_11NNNYYYYNY_part43 sub_11NNNYYYYNY_part44)

private theorem sub_11NNNYYYYNY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217727 sub_11NNNYYYYNY_part42 = true := by
  unfold sub_11NNNYYYYNY_part42
  exact joinAttachSplit sub_11NNNYYYYNY_part44_ok_lit sub_11NNNYYYYNY_part43_ok_lit (by rfl)

private theorem sub_11NNNYYYYNY_part40_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part40_trie [531981] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531981 8 0 (.pin (.branch (some sub_11NNNYYYYNY_part40_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNYYYYNY_part40 : AttachEnum :=
  (.pin (.branch (some sub_11NNNYYYYNY_part40_trie) [] sub_11NNNYYYYNY_part42))

private theorem sub_11NNNYYYYNY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531981 8 0 sub_11NNNYYYYNY_part40 = true := sub_11NNNYYYYNY_part40_branch sub_11NNNYYYYNY_part42 sub_11NNNYYYYNY_part42_ok_lit

private noncomputable def sub_11NNNYYYYNY_part75 : AttachEnum :=
  (.skipNonCanon false 25)

private theorem sub_11NNNYYYYNY_part75_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531980 7 0 sub_11NNNYYYYNY_part75 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part39 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part40 sub_11NNNYYYYNY_part75)

private theorem sub_11NNNYYYYNY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531980 7 1 sub_11NNNYYYYNY_part39 = true := by
  unfold sub_11NNNYYYYNY_part39
  exact joinAttachSplit sub_11NNNYYYYNY_part75_ok_lit sub_11NNNYYYYNY_part40_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part1 : AttachEnum :=
  (.split 1 sub_11NNNYYYYNY_part2 sub_11NNNYYYYNY_part39)

private theorem sub_11NNNYYYYNY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531980 7 3 sub_11NNNYYYYNY_part1 = true := by
  unfold sub_11NNNYYYYNY_part1
  exact joinAttachSplit sub_11NNNYYYYNY_part39_ok_lit sub_11NNNYYYYNY_part2_ok_lit (by rfl)

private def sub_11NNNYYYYNY_part78_trie : Trie := ⟨12189888785962141267541324577822602650865007468367474157855330135224061086950783710163906525574388613075865287832158136825327159543744533026120752386523638544228771169483384386356591796037446867437046676317193312895806169560596542277787096676171300683944587644579846072004807607755082827705685233869929136463030616587881054524848810455417147260129190004613002072956590464493267439574416873778872367799945822175249061974265605342382179180093546478548555424003456416354168082264580507760997475261484540891317240⟩

private noncomputable def sub_11NNNYYYYNY_part81 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part81_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 256 1 2884288 sub_11NNNYYYYNY_part81 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part83 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part83_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 64 1 11010224 sub_11NNNYYYYNY_part83 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part85 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part85_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 128 1 5767712 sub_11NNNYYYYNY_part85 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part87 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part87_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 32 1 21495832 sub_11NNNYYYYNY_part87 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part89 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part89_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 16 1 43515912 sub_11NNNYYYYNY_part89 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part91 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part91_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 16384 1 50442240 sub_11NNNYYYYNY_part91 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part93 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part93_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 32768 1 25370625 sub_11NNNYYYYNY_part93 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part95 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part95_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 65536 1 80084992 sub_11NNNYYYYNY_part95 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part97 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part97_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 8388608 1 56623104 sub_11NNNYYYYNY_part97 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part99 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part99_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 4194304 1 19922946 sub_11NNNYYYYNY_part99 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part101 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part101_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 16777216 1 100925448 sub_11NNNYYYYNY_part101 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part103 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part103_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 131072 1 34341385 sub_11NNNYYYYNY_part103 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part105 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part105_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 33554432 1 67645441 sub_11NNNYYYYNY_part105 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part107 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4784388609934387584857819756146739287753460643927154366592637742832850015823097223471547756085208381564057605031433143159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part107_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 8192 1 68687875 sub_11NNNYYYYNY_part107 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part109 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 10892505205279472871048539616814236708192796524146226765775577877920090763112351645041918687712712630793692826326063259127338647774973985911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNYYYYNY_part109_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 67108864 1 1841155 sub_11NNNYYYYNY_part109 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part111 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50208556545618358194885617648374711226770675349728126855126373492048277853522773971028796767494066886988093013840391019706911469526132490172344005967151101190130313140485883511))) (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128738122159374695853303665621412829978570629798635691249123226013755874920300546023119608536870768150166666122997196833001899225516136926640155022141968025463)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526512577060529213236025968029432422344278179381260398761615060812473773447631764563943171309766606470289179847516399767517403599452073679140400852502997958556988904784657737961189285516955906191312159847643482487)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464717695191218337436462584504007620171621383091524587827735203829429240111954823015613499975474022263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464786047819330226442356101368049238304890288094591818273332869486583461212623028992042628328155449207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 50084891344881354227672171132885278299982698489280101308020060869690159888115693762300479390683744337888018562410585321983508924107520152529556887185752930605780088804945233527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115500741454707232324730464480863150137814491596998439480986764768272321102483926094354447898647704567243447915738372350868563891203940383527345357502746109398189281503291837271674944511620089719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50084891344881354227940274955694349854465076484371412651944644057533271069405934092333030506494081100530369245430077494571611275995165916024565611114156073432334292298928031351))) (.split 21 (pinCover (nat_lit 21684877235558536461957680689907688994462759117880011185923772236565744863593989237984163453479548035855094160432100827920904067001748509281138186019205023095)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462027457207440322124019881241169853508932902744274070873797762891407782192120924914973608307837922803516940930119386319902868580785939613047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789989638695993464893563029149885858896151089942195388416685435607577367785160948909175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626231682288289742248439124987895040934637944122404563600593420898705251857994583983101357732514218312679819438827460515821524566948790307280720315544020452983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178060199034768234941777970099039855854107596696267471294351404219797618076161276058830054762566643149879104787738834820729413201147912697720503422240818807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNY_part111_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 1 1 3939334 sub_11NNNYYYYNY_part111 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part112 : AttachEnum :=
  (.split 12 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200769947820367821277246744955782484661685727020927629928307307842224672781098969326408663525043851874387208630673802055939226317184562338385081659588559690111985469796451223930743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404317113363882401568115032492320643882146081749715668522441942315768497037611073226031511839179630014974862282734690682875309625907938423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21668066776551627967090715926707530433588489416897378170989006230143506143169356560325745738932680494252525302852550791308735168803599626061408009349885920631))) (.split 20 (pinCover (nat_lit 58038232132404226033218244256791311504949533976494995478582452901962802834495244242386823203738620984185529679282959122872322579568274306834939015408955820814539686640196060791)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200776896258333204103906926789465849660458438900357130605173869903864654280824568474487098576527725435000880336796385361648603678620786750685601992222620762272657942091440731522935)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58038232132404226033218244256791311504949533976494995478582452901962802834495312595014935092744544144276728898945522850420876194308469549660003518094176581211606028284975974007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 21721698008271594250573271722936472698718671277985199915318203637454099412214763484899902160114089488064494127679382239798366395910799313111818442538584442231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115207203895717772010996063604651173450668972619350872202404204279228478504542358211369719442333432554113147661130890520198741329800101680626980398888647805227549891279019479725090080279052945271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436141727657098638892520599181376974495650667556635336316780153920162410725258140902665116260623234401436878351997096019854738678192710138996941204460406624612337325223651328998657213005801095497847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58038232132404226033218244256791311504949533976494995478582452901962802834495244242386823203738620984185529679282959122872322579568274306834939015408955820814539686640196060791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50086825500624075267615196566328312724263120130115334576803405836752352496134874805440294391235014816955156154473294200415668083967095661044539563631493380206353737644500911735))) (.split 21 (pinCover (nat_lit 50001926353289835544343189080264576067894700062806316598629362411976086203834613277728541283569146733292886135236179929472599879509731629886717534099168530429542479825630987895)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 133831507338042550324989339586787272835193959144466061501766837653228092051815319412591271282330178965265577181965842256804075778320188534596039850045027243851260391787997617539998230702664845175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1640714881409038662988245570640654476202679302637279658923888521937314898946781197605264410173995205559150597044841583845819857234765275602163589967593837119990361058344068157515071187318585132988803303881986342531022400554736561353650980828878015095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296592328951340699634833968809728829942009932608677353392673637651865697681667589385662747509823311063840076975828071169593433297276357610897998042201720467743898817138216804686371713135806327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296592328951340690978235597867987856788977183477988279312749944498886596894076820841431252714663450124612218218528313866278309147383615462420524549765301274390272659269139292209747968695273335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831507338042550324989339586787272835194028433897820733039399636522304538754209912420049608942331743666015822223459347664560327248106845042335076595137955319263059975219715048392283456866223991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50084774296763532052429386089286671517046693287466643018513690114232457730839986706020124700718587553038614744718870808257274503159265376125517992992539695804492944636673525367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831507338042550324989339586787272835194028433897820733039399636522304538754209912420049608942331743666015822344850039541687470039803974181546025869560258429697071757376778027143862951199770487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_11NNNYYYYNY_part112_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 3939854 sub_11NNNYYYYNY_part112 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part110 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part111 sub_11NNNYYYYNY_part112)

private theorem sub_11NNNYYYYNY_part110_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 3939855 sub_11NNNYYYYNY_part110 = true := by
  unfold sub_11NNNYYYYNY_part110
  exact joinAttachSplit sub_11NNNYYYYNY_part112_ok_lit sub_11NNNYYYYNY_part111_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part108 : AttachEnum :=
  (.split 26 sub_11NNNYYYYNY_part109 sub_11NNNYYYYNY_part110)

private theorem sub_11NNNYYYYNY_part108_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 71048719 sub_11NNNYYYYNY_part108 = true := by
  unfold sub_11NNNYYYYNY_part108
  exact joinAttachSplit sub_11NNNYYYYNY_part110_ok_lit sub_11NNNYYYYNY_part109_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part106 : AttachEnum :=
  (.split 13 sub_11NNNYYYYNY_part107 sub_11NNNYYYYNY_part108)

private theorem sub_11NNNYYYYNY_part106_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 71056911 sub_11NNNYYYYNY_part106 = true := by
  unfold sub_11NNNYYYYNY_part106
  exact joinAttachSplit sub_11NNNYYYYNY_part108_ok_lit sub_11NNNYYYYNY_part107_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part104 : AttachEnum :=
  (.split 25 sub_11NNNYYYYNY_part105 sub_11NNNYYYYNY_part106)

private theorem sub_11NNNYYYYNY_part104_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 104611343 sub_11NNNYYYYNY_part104 = true := by
  unfold sub_11NNNYYYYNY_part104
  exact joinAttachSplit sub_11NNNYYYYNY_part106_ok_lit sub_11NNNYYYYNY_part105_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part102 : AttachEnum :=
  (.split 17 sub_11NNNYYYYNY_part103 sub_11NNNYYYYNY_part104)

private theorem sub_11NNNYYYYNY_part102_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 104742415 sub_11NNNYYYYNY_part102 = true := by
  unfold sub_11NNNYYYYNY_part102
  exact joinAttachSplit sub_11NNNYYYYNY_part104_ok_lit sub_11NNNYYYYNY_part103_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part100 : AttachEnum :=
  (.split 24 sub_11NNNYYYYNY_part101 sub_11NNNYYYYNY_part102)

private theorem sub_11NNNYYYYNY_part100_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 121519631 sub_11NNNYYYYNY_part100 = true := by
  unfold sub_11NNNYYYYNY_part100
  exact joinAttachSplit sub_11NNNYYYYNY_part102_ok_lit sub_11NNNYYYYNY_part101_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part98 : AttachEnum :=
  (.split 22 sub_11NNNYYYYNY_part99 sub_11NNNYYYYNY_part100)

private theorem sub_11NNNYYYYNY_part98_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 125713935 sub_11NNNYYYYNY_part98 = true := by
  unfold sub_11NNNYYYYNY_part98
  exact joinAttachSplit sub_11NNNYYYYNY_part100_ok_lit sub_11NNNYYYYNY_part99_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part96 : AttachEnum :=
  (.split 23 sub_11NNNYYYYNY_part97 sub_11NNNYYYYNY_part98)

private theorem sub_11NNNYYYYNY_part96_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134102543 sub_11NNNYYYYNY_part96 = true := by
  unfold sub_11NNNYYYYNY_part96
  exact joinAttachSplit sub_11NNNYYYYNY_part98_ok_lit sub_11NNNYYYYNY_part97_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part94 : AttachEnum :=
  (.split 16 sub_11NNNYYYYNY_part95 sub_11NNNYYYYNY_part96)

private theorem sub_11NNNYYYYNY_part94_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134168079 sub_11NNNYYYYNY_part94 = true := by
  unfold sub_11NNNYYYYNY_part94
  exact joinAttachSplit sub_11NNNYYYYNY_part96_ok_lit sub_11NNNYYYYNY_part95_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part92 : AttachEnum :=
  (.split 15 sub_11NNNYYYYNY_part93 sub_11NNNYYYYNY_part94)

private theorem sub_11NNNYYYYNY_part92_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134200847 sub_11NNNYYYYNY_part92 = true := by
  unfold sub_11NNNYYYYNY_part92
  exact joinAttachSplit sub_11NNNYYYYNY_part94_ok_lit sub_11NNNYYYYNY_part93_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part90 : AttachEnum :=
  (.split 14 sub_11NNNYYYYNY_part91 sub_11NNNYYYYNY_part92)

private theorem sub_11NNNYYYYNY_part90_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217231 sub_11NNNYYYYNY_part90 = true := by
  unfold sub_11NNNYYYYNY_part90
  exact joinAttachSplit sub_11NNNYYYYNY_part92_ok_lit sub_11NNNYYYYNY_part91_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part88 : AttachEnum :=
  (.split 4 sub_11NNNYYYYNY_part89 sub_11NNNYYYYNY_part90)

private theorem sub_11NNNYYYYNY_part88_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217247 sub_11NNNYYYYNY_part88 = true := by
  unfold sub_11NNNYYYYNY_part88
  exact joinAttachSplit sub_11NNNYYYYNY_part90_ok_lit sub_11NNNYYYYNY_part89_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part86 : AttachEnum :=
  (.split 5 sub_11NNNYYYYNY_part87 sub_11NNNYYYYNY_part88)

private theorem sub_11NNNYYYYNY_part86_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217279 sub_11NNNYYYYNY_part86 = true := by
  unfold sub_11NNNYYYYNY_part86
  exact joinAttachSplit sub_11NNNYYYYNY_part88_ok_lit sub_11NNNYYYYNY_part87_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part84 : AttachEnum :=
  (.split 7 sub_11NNNYYYYNY_part85 sub_11NNNYYYYNY_part86)

private theorem sub_11NNNYYYYNY_part84_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217407 sub_11NNNYYYYNY_part84 = true := by
  unfold sub_11NNNYYYYNY_part84
  exact joinAttachSplit sub_11NNNYYYYNY_part86_ok_lit sub_11NNNYYYYNY_part85_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part82 : AttachEnum :=
  (.split 6 sub_11NNNYYYYNY_part83 sub_11NNNYYYYNY_part84)

private theorem sub_11NNNYYYYNY_part82_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217471 sub_11NNNYYYYNY_part82 = true := by
  unfold sub_11NNNYYYYNY_part82
  exact joinAttachSplit sub_11NNNYYYYNY_part84_ok_lit sub_11NNNYYYYNY_part83_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part80 : AttachEnum :=
  (.split 8 sub_11NNNYYYYNY_part81 sub_11NNNYYYYNY_part82)

private theorem sub_11NNNYYYYNY_part80_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217727 sub_11NNNYYYYNY_part80 = true := by
  unfold sub_11NNNYYYYNY_part80
  exact joinAttachSplit sub_11NNNYYYYNY_part82_ok_lit sub_11NNNYYYYNY_part81_ok_lit (by rfl)

private theorem sub_11NNNYYYYNY_part78_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNY_part78_trie [531979] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531979 8 0 (.pin (.branch (some sub_11NNNYYYYNY_part78_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNYYYYNY_part78 : AttachEnum :=
  (.pin (.branch (some sub_11NNNYYYYNY_part78_trie) [] sub_11NNNYYYYNY_part80))

private theorem sub_11NNNYYYYNY_part78_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531979 8 0 sub_11NNNYYYYNY_part78 = true := sub_11NNNYYYYNY_part78_branch sub_11NNNYYYYNY_part80 sub_11NNNYYYYNY_part80_ok_lit

private noncomputable def sub_11NNNYYYYNY_part113 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYYNY_part113_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531978 7 0 sub_11NNNYYYYNY_part113 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part77 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNY_part78 sub_11NNNYYYYNY_part113)

private theorem sub_11NNNYYYYNY_part77_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531978 7 1 sub_11NNNYYYYNY_part77 = true := by
  unfold sub_11NNNYYYYNY_part77
  exact joinAttachSplit sub_11NNNYYYYNY_part113_ok_lit sub_11NNNYYYYNY_part78_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY_part114 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNY_part114_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531976 6 1 sub_11NNNYYYYNY_part114 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNY_part76 : AttachEnum :=
  (.split 1 sub_11NNNYYYYNY_part77 sub_11NNNYYYYNY_part114)

private theorem sub_11NNNYYYYNY_part76_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531976 6 3 sub_11NNNYYYYNY_part76 = true := by
  unfold sub_11NNNYYYYNY_part76
  exact joinAttachSplit sub_11NNNYYYYNY_part114_ok_lit sub_11NNNYYYYNY_part77_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNY : AttachEnum :=
  (.split 2 sub_11NNNYYYYNY_part1 sub_11NNNYYYYNY_part76)

private theorem sub_11NNNYYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531976 6 7 sub_11NNNYYYYNY = true := by
  unfold sub_11NNNYYYYNY
  exact joinAttachSplit sub_11NNNYYYYNY_part76_ok_lit sub_11NNNYYYYNY_part1_ok_lit (by rfl)

private def sub_11NNNYYYYNN_part3_trie : Trie := ⟨12135297151379248076699354604896228794644329493548191727141148548986572544057063228681259046040157525841278030316322349507376480342200887625027993429610569906285034873017183544331153213012527100211374179884696052116501828672638102781174922400789013161385345189241678470357414872863720582750468480380209596768575363328989773350134590157166916103978008817093405853716999646636064526943580735786858783316017067744851574363310154328931309704703830380420491117037562188185839753122380710851992297104319393348764152⟩

private noncomputable def sub_11NNNYYYYNN_part6 : AttachEnum :=
  (.done 7 (.cover [(1,16851072),(1,33587200),(1,4096)]))

private theorem sub_11NNNYYYYNN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 16384 1 50442368 sub_11NNNYYYYNN_part6 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part8 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 32768 1 25370688 sub_11NNNYYYYNN_part8 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part10 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 65536 1 12976161 sub_11NNNYYYYNN_part10 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 131072 1 67895825 sub_11NNNYYYYNN_part12 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 8388608 1 56623200 sub_11NNNYYYYNN_part14 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 16777216 1 104857648 sub_11NNNYYYYNN_part16 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 32 1 524504 sub_11NNNYYYYNN_part18 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 64 1 4718992 sub_11NNNYYYYNN_part20 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 4194304 1 3145860 sub_11NNNYYYYNN_part22 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 128 1 2622208 sub_11NNNYYYYNN_part24 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 16 1 35127308 sub_11NNNYYYYNN_part26 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part28 : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2048),(1,4096),(1,524288),(1,67108864),(1,270336)]))

private theorem sub_11NNNYYYYNN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 33554432 1 67909633 sub_11NNNYYYYNN_part28 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part30 : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50085034696773265037701220466925046572724844502732372321857961136187387436982379731963194827151497154830351907184779835199395023116441694732198040160260074756246088317291005559))) (.split 26 (pinCover (nat_lit 135279538870830081159352891533673005731893252934614085996409041698898394881303292793193373422589012850653911951893038986932481677553454150656446310982650044417509785888883190050530017827030042487)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269702048496520086357602813763037457417766601429079268674290956008673428347211155735423186684290810314865052248934517559160297119511423830033198003188073447330765344473785108418607788049411170227863046041316287661300913405495671)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252862389851011052282675513420653853797090216958109917633170975285702602750072157329131203108618581427786101350086090589170644573519042833776064080555186146478788286509855751906597644540446583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252862389851011044395431605078680511955185530503810143074332792781958419670545777844461279169059671489936184079095840113748039865047419766900531258791082626769018930378692118871483426063910775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656578895183776536701432303384337206694689064763432049034769532928055099545063209505642505739864326723169198824631434857599974017713851744924543050794615320541508607073126007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719269702048496520086357602813763037457417766601429079268674290956008673428347211155735423186684290810314865052248934517559160297119511423830033198003188073447330765344473785108418607788049411170227863046041316287661300913405495671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719269702048496520086357602813763037457417770952577908672732459308451460031989264818178442746245684650561175707229947342643339346681125293371495058253186390964447895690570041576602901435763267223457273588900065880056975373701286263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 8192 1 68688899 sub_11NNNYYYYNN_part30 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part32 : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579452082801597063514756837891245110308420599595041285210816051388907892365128409524710979147722969755839750422144447590879979814355979936674272882517135747486966565799200375))) (.split 20 (pinCover (nat_lit 57914491452361589478089293856394934055913002322873337778261749841878127667098124715912646326176975323491781222392101699341196107195986489845980779113635560028754549790720722551)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 311933378994955715953644517436179956559565947126524389240767149232743738622529467030759229385748948470812443295302979940180681094363779640566441891545762786622909079123081538386654571576573684528291687051488135287)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589478089293856394934055913002322873337778260775739179687923156871059060875439502049009551266464136206869170200717874801175473607448796187762092918251687603406455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133541725247594204203222979941500418324185801845951379539952474922728840202758822196941671668583006021035200717539215074052292076992348409622101267942246096944136601148182882591587847711199659895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589478089293856394934055913002322873337778261749841878127667098193068540758215182898483582980442054665426889749721936181732671045281798856320425820891435500635767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049247668085120780497683232488602158942307167361692940935264005676008664980951505125665409695001355292499931962885976716416378193082474760183572534154725155829785145952432948643959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589478089293856394934055913002322873337778261749841878127667098124715912646326176975323491781222392101699341196107195986489845980779113635560028754549790720722551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 67108864 1 1842179 sub_11NNNYYYYNN_part32 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part34 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115207486648090524010544266630548522267888445460357846328419388270192053122859699044279964339144622860497239905229061470082288942284077370228235069750551106306859991980773027330559202693134550903))) (.split 20 (pinCover (nat_lit 115492639186692952768881561927562022824246384269832113556715305233698774004598678407795003751988752128209068164039890546683410543282310306947458151456910000495973525667682607938517355110710052727)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952768494779932865038526705485629405068679337279427616464435105802909067407503204880386439260932267088861749277547336792117590862687074347776906826843508819868108362686226655020919)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952768881561927562022824246384269832113556715305233698774004598836018224696934666074822356408758613285498537232953284370552728408319638575696712932449940198127923512861880054122359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952760682949405612594835776393756173666841038080655723000185874860561796905547155839342970020404587322743727656728232223325294075096612390704970473736821677186840752219542821996407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 50086948124918800520235270381039138616610595607848769448600196914122799057677586699959180637028271980880807778061016493845654264468120629270575035928918883606264932508754970231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266295674772576633093026949064010666074808046572561466163772215236577479128075250158076605345014984820211352291540634952988515420698435089193123854955356915665825430554392394484626146076373847460348063767152756855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1426423516304515183199652137196310624643589749187415910542669225982889791300852873504675518297305697750757114943169537063424156955868485185665079084282507271810824727477372453007953362978399374045896304442764334283248906353849918973718444174679804535))) (.split 21 (pinCover (nat_lit 9404316758456746184282191520072903501959996944387266724094244683428598900091779533119921551015733224254026270591143739058734036241813144695)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571330747250794494605361657286043745728333242429389958865644979077764624530458142401691286005686862343798308644144478466297137420269035521399)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551370680532760951313207753956633773177727123684856967651444647042742095462738451742168603833217535878754294378503762386870765959973203173809807150626771257831549627651920408738476880657345678477431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148054564592978079258468596729977040613902086534655884322669141469585207998905382137057536802523630194522567384987182644051177641255842330561513405929293431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148054564592978079258468596729977040613902086534655884322737494097697097004798927949563176031035987172731874377747541247658436126283962910917045287216285303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148054564592978079258468596729977040613902086534655884322669141469585207998905382137057536802523630194522567384987182644051177641255842330561513405929293431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 49960984614234671858799135298408158100883042292259658908566716199162610960994925599681386248641847752862548740444759818068211845091406732572614472582439464047496188760528324215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 8 1 3935750 sub_11NNNYYYYNN_part34 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part36 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636892925016066464733972679377741340258276027434863602271460257613005585953753301376951296664837890169410487620148819076275393688679144100050262035243208366661219260628333671483255))) (.split 20 (pinCover (nat_lit 308584161871955383796927986918935052060730899929191192887380138431911506956669550454020539766088279721377033978530254137384492362219179492231360522287854182386961678415626146660870982421146062952928273416292730999)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377438864057111930527289760587017050362448451562136738519948776199782137770894091990807413749140585471071489520980934600441973082930913911471070439882799829419617587420538036073721517447902208788599)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308584161871955383796927986918935052060730899929191192887380138431911506956669913878928026957775341712867499531760921059085050766574348339525732413163213742740826188202597536868889444149247137949697691144399423607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308584161871955383796927986918935052060730899929191192887380138431911506956669550454020539766088279721377033978530254137384492362219179492231360522287854182386961678415626146660870982421146062952928273416292730999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308584161871955383796927986918935052060730899929191192887380177111624744791939694164562855795336074468807460854588801742682884904303868374744237506304924013828556761034529946909631510090195681107387729853585361015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 308584232103418156104799912169882787754065111448667958650922540607852412745580067028871417067761111941759771794233759289782712321705466177927108361384683992428740516573549636345080875311066833268275619774562633847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1429857969760256736615885949637011409602226372014508493467834786926106376988115680021930692624268246911358644244277451938538922419702788478149546490837301180598727028688551081942551988308446146052205078290736534145732909496504780388563890106822363767))) (.split 21 (pinCover (nat_lit 58658501785934286519906653088486307812713903823397046932801181289547142643600071405629390640012317950221241302177552903389380788982026287867212363360876967906657062771441600119)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 116628232483498780695758958040538265197968019776064603544512430277900117310494121938023500994995992102686981723788488456970790263445422789945325615111103478497735411572743439639086135337228044151)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133827047478477036740387579275719139536892674665772884966226778061144382638722592400127775142562312658872593199585548674203510519439704795150136506521865713223204662094763891322871938650140116855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594435574890487786895302037325166371846148258545805572131801824995344000434809287174454506501584638348428850451939146081754805168827629174548598152511705832484761548379352008087015457576038310772999629004998775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511295576665616366942222821557873812831307366385740406590570493351544547689832565232558907901154648205162480316554151889900541356016071060727815818327751985842720185320843070539639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 620128836725809202786211167663872121131508465405718363293505728195438614308354028694910716099873702527726350163678723582587485593394700837937208350224548880724641818031582459093985237486708590350579309938217536642016239066805242231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 266295674615659277029623901342368617082426058614502536583181718353905623901171029739843927744133031452771473269563845141807415809686772936692716260969787562024406040491372264819412973231746278467376669994203089015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 256 1 3935750 sub_11NNNYYYYNN_part36 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part39 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 3256723559722994931515049589335349399048568431589449905941512660559071649911349289583840282750365170246598075358721560229150332381046393873450178749505306880435171204716529132424257823089290085888947068602139326168233624604020010971981331784424213008002307629588155255)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 17315712520464453295597120278953978170647190663174145508591793199120072134106894181258087372213910010517723108093434720301220687428456606043191725435801299489478150412647324084257798703969261663541173496389250864190146726523361861500567718884453928235073520545535677758548429291009655340910424557409537399))) (.split 20 (pinCover (nat_lit 115202513301974930933502921646590751979669233840276091115805065508209153168393527924100907594474398377267101928089623530571585410651125275559994701443116214958212462670162296958676687266736310135)) (.done 7 .triv)))) (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7509493253128803967425125686048656662589540635822141451859734675229287830995401737121611896046585229262187539694916942782079965909456204567524249747338479607466220457489187145796422852988806844845131153997395930861106317099236635628569930672012939412511296127455924822951851541143751799))) (.split 20 (pinCover (nat_lit 21667184573920154038054867663233935477203364567923953994066949557085549559179764784068425489073090583545800325955897439965323531182173460758765494903533274487)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577213166333339937541502583904999036493615554616849278380117293395505944028814241175804005164755504555887113882088369424954676827716693955059879250052830865720951)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3256723559722994931515049589335349399048568431589449905941512206099464686851006959903564615836032819736866397844878857915625267052306274775661381044818624082942391945013971428763152251334568431805372129871268911048194147883075799249214614876818915692092449339589266295))) (.split 20 (pinCover (nat_lit 49961126079116577209826159849018542429853791181149376312121151316208270614066872380733660790052723173907847757564083619414400471142155615434285558973834281567168290327855433335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268268977891990274162691877040638063951431095193356250328285616111382233279332654092987272072386785611137146340597682281146862554315640709011385499303660733279226812874756837980374403232441877407352770450242406519)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21667184573920154038054851587295048964718808732278514332467632629236049783084728848569589777178023083192459891731766254191066181449644590435504639779043083639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3256723559722994931515049589335349399048568431589449905941512206099464686851006959903564615836032819736866397844878857915625267052306274775661381044818624082942391945013975832150488998445099589798417561728986797943497461003330991001790884055817424162042895057901587319))) (.split 20 (pinCover (nat_lit 9396643434675455898220180452247071394486089225652816254684211723931681323529336101934125919525749785139854159783362095865481151171840246903)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577212893097123897583133797738625187382272071086745565472227163600706926242805968466581335411447867609571474030761000428831991887244205382358490291998357434992247)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21667184573920154037889470646824748042652633804083805733831507352211505317578330496630881120585910065093032124047548116861029491830448171092201012680159462775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 9396643434675455898220180452247071394486089225652816254684211723931681323529336101934125919525749785139854159783362095865481151171840246903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3256723559722994931515049589335349399048568431589449905941512206099464686851006959903564615836032819736866397844878857915625267052306274775661381044818624082942391945013975832150488998445099589798417561728986797943497461003330991001790884055817424162042895057901587319))) (.split 20 (pinCover (nat_lit 265638909941206480734107473739313835402276898028228100576459325981037514866330676715331890136011498011438844148022016700038880881139639219406851271044534517450803098304882844193528848988951631833844987331962013815)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1412378703454558620563684994024129342656936881098015424058044734452058552014865610858548018414940740871786332794292940210821516972242435735027899422613780980157929403799863507286271510925393110229126599807048164187872664837691247117887487684631399031)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480754157248619680969480391399568702407368125515718430211934608492957087314274837130569542341391593084459495767386843824798795061634284354912109739414892474438563054920715070073587186095276281628791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734107473739313835402276898028228100576459325981037514866330676715331890136011655621868537330699271041558109586707170297623789664442620680774172420335548451921243833745351500263048579040723142775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930942198268526122528975113723175439816991080962296713394236857177082159829002534987453055443906703196286418664138221614686916877684887938620470286849240475042498276713956595795831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115206968878376240696769371440866742908846009971785169467464433725400473468547262224447606241580936207134123583249830745097517805386553645475507912268987046588314138610614045055533648920713889655))) (.split 20 (pinCover (nat_lit 49963058377362167282916799339351153587497154780010163755810825161583880464860231804559697714634729910996638372000556637455192418826054280515395907640422014811568145973256455799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269585265960677483461760156326670236425228338867554670263643164411409572223564235641130683883543135883608478201031526636324026799571968087756995943496559478779108803667633633535960826243365537745921944063042455671)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21668022574702457512467879143596459083334585380988559349409466589132726047072664184519627182655157156140731681046078613415509609505362961583842499228993652087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49963058377362167282916799339351153587497154780010163755810825161583880464860300157187809603640653071087837591663120365003746033566249523340460410325642775208634487618036369015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 9397006859582943089907084833307843765039433453206034064465985619372230804402635416507040261131055479130913697238947650877255062130602869879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265731374678479279206479066105579753267665621881687665732371471448253948920017697153904279935570028611724682169102939488716185873992179454312493474187490518640069606354035150506101815034525374328813857685705394295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 262145 2 1580550 sub_11NNNYYYYNN_part39 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3288968098976998527020469060040745122340013872650122309907982893007564319390752545734958393205387829565714694169985731728180867876919684064663915991399736465256209924516788625668939137681276155841565758453289113324391894124894998394748158839226504403565939334291393399))) (.split 20 (pinCover (nat_lit 49961126079116577209826997849800845904266818737450786430736927964918315631008633584614888417924202252708458635057929121478140597263748137690539759825574945071696924043524507255)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930933504855802333473019612257636998847605146743821592363021682360205848455301570239789809545729845894631943285386610916317291884903567523667488227397496346523350174466189651150711)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577209826997849800845904266818737450786430736927964918315631008633584614888417924202252708458635057929121478140597263748137690539759825574945071696924043524507255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577209826997849800845904266818737450786430736927964918315631008701937243000306930125412799657854720492849026694212003943380515604262510795705468763265688304420471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 9396643434675455898220180452247071394486089225652816254684211723931681323529336101934125919525749785139854159783362095865481151171840246903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734111929315715145157841290929641582705922276322689543857197969127554000836568630897638190899114605571931023575065813910900910873530692135098169726780152889086697475417801918521453861472872499319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49963058377362167282924341346391884857214402786722854823352814999974285617336697813143753366531350061022929246408239703965836086582144167608393707156828679057054871074724972151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 262144 1 1580550 sub_11NNNYYYYNN_part40 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part38 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNN_part39 sub_11NNNYYYYNN_part40)

private theorem sub_11NNNYYYYNN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 262144 1 1580551 sub_11NNNYYYYNN_part38 = true := by
  unfold sub_11NNNYYYYNN_part38
  exact joinAttachSplit sub_11NNNYYYYNN_part40_ok_lit sub_11NNNYYYYNN_part39_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part45 : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (.pin (.leafWt 133685752 1 1 9 128 none none (readWits 63 (nat_lit 28890990090765713449395215521133738835413440692473474423739572248784496710301631713027481692981031286663164062900604483435962382931355378720779559550126510673683032727277509908269993844077829622647787098079716895759598329639302085282083565886061403206157475327850104696068790111570365918772234833196068015929610538197385011490478779082983613853367246173009614905909358063448229431604957037699024365383561857267611023348753899011448649105671796369624127463782833904488075363772484774080281112445243418409126527501639944513430000482221249048022185785408604546002057685903626341449005442410824352514040385186914593828494451026929453038189510493733249554022179062293268052469242591713783846397940380729507528019833119074436356860182034683376152326747648197928152018625831999471929254278563364760012252438141078598133865601650598062026889082320990769715031199595141346653229401535288822426350626088671765784257079670846287837139119351070272845678397547899851723419435076876071476662351545574162184010688804341595074542124088580460891405398951586617941224522867333469730197522602906398624715203784043015598526183425121342312801030995411407427496587807657792376224)) (readWits 49 (nat_lit 52972924547981325122874806641945248444624716849590780464340348039011208199463131288807624277328389359182929820464981420568704267350178204096038289078833916834826247244792484197913223259019560618532090520428701586405892090929855919864096881263201167367661842672458241885145433770388780280541622410385082320544728985970970702244012550999527918135555151723631990088561560384614910190579428570994883314006721071886011998294822949000546773556783559555740326140593014226888177763318235364177054010927321523087427376631889055302400494139413401579532072642237103989375754277942794608018349164617493285666925268873253943650372665658613397628936784293752417843576393634908788614093385804628942343768390712853746952351018168272664263275099972263081881983561396126955995448933941620792746303347085057184301761554269464910770780646756555496746363283900037633384668963476806484415993909731266414227521152931622147)) (.split 13 .triv (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 18 .triv (.split 21 .triv (.split 3 .triv (.split 5 .triv (.split 4 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 26 .triv .triv)))))))))))))))))))))) (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 58 (nat_lit 443214283314247923861676375985687917890253735638829958278913771001377648614845819635395908433680596889674140336055249512606281978178138015224517875732120799556444628554451112337854770437220298295673444977830758966584899178126576164613649270906609727473478610076451691930117683667083326905328726140020737634924524015503142411502999662519181105051890912867323396324949693840659861770580035358036111163164551550289295334584575622500151468810356352617069167431677902894445551156223431247205707964427989383690686654822883083546856110962616063432411274804493191357839423330845130477974928522445296868120464509466251318827784385854036594412780596304063070883831952064523246245064711146037229690047842149430116805857090578992351039642197174482711655182144012022559585726095927556117182530657919013848292289172572294214156624921205262400772679461959936913838489304641563783291883422547041442248828430190245067867595539885429448576866865129391906198051860556249609618008336794401254502543619483930893653720921436753278907229839815481882086208271208104784277492913788214054304)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 18 .triv (.split 13 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 116913937600668979227442481115636817541933812937589752542053297618563282311362574780848061784719489631962914447240795376848290841118757120932467919937117542570545674777858644352042047827173967735)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 66 (nat_lit 354202507882392299781212990865465833367071810788430587491665179849216963191358992951131322979995176447588845448880090133404075162967741401601574078199268532768705621354126060224529129441932830905219796587119177695788742103389826922188835090572677941623626426632873861470256655501568783409565808637444971116228233414838195346731672566680842619971335281088527990203241872956581578123914784358354519301482019269182170345343584444240908436291354194882041686994896028340091313427082444966025430445987329403695849980674177942327062056311094603132333985880155268291249797183100967894198532629821275616825036356861434975632135357671903143017810861010868603252525672273813157912652504773272188628700462375612254251054247913133922667862450506669106938365375294002118126782568890200388940353163754242482299940143826337213860711542039617693229088070622473365875622583591743793607596306477670806997054915793168727393447788912550946083715605334356698321964335001004986165984232711012407938226839095956927833443892649737922819456971311863740429905575158136998734590456383451073120182044049216067271771649661629613453173600387966155665441334700743826553815726124035702462962325080902496680126538428246081628355109510855672728992)) (readWits 6 (nat_lit 11917348062476071012088167385380133528769897890889628887768854251025286864885665838980618867630300640897953027)) (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 4 .triv (.split 3 .triv (.split 7 .triv (.split 8 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 115296583626653681883480257535458763825942604873189653124996502009966160004611970069195236176900920606557365669292347580726301097289632965292416227069986357077606890403461802158182028069577426807)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139194219703964039049309988883826942705205717135956534180509382377586582987107848715937840862432095654903374810824931592373208636603841787262753549783686375728841060217214470263)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372474925870872826980131273902112223173801894505259161500042705928201620522394302369993253808728442440870196245832602161716935064012249647071006072917910866767911720914823621920421458887537327031411943117015846895222194826953914581475025005581443754575407865279705834488112608715324653882798458262952912621203735782261411514648333932531802326711848556074037898239869770508105991458209140856665450292813383909278875178844303803082709599497459581988759057923266469496217869315128708428325682387830660280448061658638565863551122653075790041711619505340057010624161409698298976028912309158050595259618206515508462743761347383930523518210467778933659286598454876738616210648542504301125102702665767384557292900223428897174109994672462990546777951913815782232325785791361087488888150735608652999484569565103867108654597479915093900771397497737539954259201426391832058016305734729242995490009293737916118557570078395016619283257461607107499008479367100768587454313036443024257308479202718212112727165150044514634126483283625582464324387177201355754315429348322776583981453126765172186062312048385089649159703968)) [(3,8,17912501966363)] (.split 5 (.cover [(2,144),(2,72)]) (.split 7 .triv (.split 6 .triv (.split 8 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 58658503672944291978962404847753446785293343539104173980003564384523130137386952041996486066213682045887398228614884683417388745395171503541928335277978270699020467921852827255)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681884181412054877060100280989079461529858219357660523115587364660498492746034642315437914777263601370240403178730728039357559631908535872521876200181711999742156002136475593869175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282837951799245987105984446908267111572360617466041729288358731162631111390446180659062706164533991831347814667559386692357157913402888173490498498328471009975014796166259286330050704347362847092486778126131203672439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372474925870872826980131273902112223173801894505259161500042705928201620522394302369993253808728442440870196245832602161716935064012249647071006072917910866767911720914823621920421458887537327031411943117051228586222014738918586846674122478845393720930278670845491478702528461894022723878706256888244359301193976536603170494237297509873228851883076820383721704869068536628357564305906077846129717037359133083886886260456231576852063868596625503107943630423066395433690591106159765321472480015858708175999778924538868499339850152924553312394233617639824916191413926733418471137311218283496431195481758387074561467578062732279267777599460767781961285437425453969153196424066335178665557860775122228591581380292398108735318052996184566094308439132785443071141464113870829581295796119880354127716137612924081095753771833032474651455611688065222886226063378356400659620129401088003449198773811752966005715395233237398183292525358422256123038048524924983493818626327312387860892002829305353550692192119583650890417506675326942713526015014093611444813409070261027950909855856778031627924185080231245535505812896)) [(3,8,17912535521307)] (.split 6 (.cover [(2,288),(2,144)]) (.split 7 .triv (.split 8 .triv (.split 5 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 311882101091719470350284084349340205589837624519180678961208155111318783437262281253260108153138310341315154742647774951437748102179582156030638535291395047652147233221167769452946573987873978813377542985324431479)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441041835990600291895827148511031393966477403441994891006726855202535719773764025926367649357118146704880170598934251500824151773835319762648032024382700380082504274061314814557025934880517611063415)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282836615582812831979626354253211812209018057442893010221975356243173064932098746232134772004567514339171237502303443668047321562994119357216660308346364411115535628488498764588542270233498913226912986241002921003383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282841679776112314777324966488026129730544722571041750500128762838061850823490401931722685392559434885949956933396614377506617393940566134165726870258994048303624507361504097737962019049552063043826441650007498557815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYYNN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 519 4 3677184 sub_11NNNYYYYNN_part45 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part46 : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595354427616995638449363979902720464184880239156957126801466209101935953569917663722764328025943201070885236090877557190626709626024332131940654807815204088518274434507607770009257200236545713302899518781894512471911634085441981086830408701814334373734627476659916786913216952596578137973238028388470423684314957674181106723799656485003147197375324077498635267067513573066729717703557102877637065830354747682718328410894872170661296460499537151178574610919861137603891431990348513440220911683091040778972944171770681919993552349182620103310981091634756969179329071852388040606215379417315860079698817528187548136373190378057116936072950945241942812654770997095327165702981912147794397120114271856049585062899574012142038816389507544648205910732412369116489841927908761058250739908920351058975646828730422376108726122631999010573951292703681166627233103019292249476080044201411301380765060226911784799131140160298061564876934983009860755832937812218546723589502287106864503645254454040622133845287023875265761109519578240419949962956454677272893635196106738289713476809024575091632508320)) [(3,8,17908207064603)] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 58658369903666780921672442973275837849544079806509311918741264969844195262615358289113029195217975759789296695251123795274749793341306862088210028960078065387253941064501298807)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101665550479156045922572217037696428163385595956169778733094169484013142248084145235267402044061477536403396130797564400240247)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 113015363317834251819904443129078793861104634846830332105119501507981147529846004194183712125240665995918377082415161605008974442586678111141045452803080233684187049977505389590771650425211848567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101665550479156045922572217037696428163385595950583319279348319229512762211095167641879683599306620499759506725001728169608823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441042411022244688859922561811657094008546760365870805006465918640133554681240029656976701728149561305136789060486672678535868793563730400014237161955775743586129769687662290813035644666620366293111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 7 3 3677184 sub_11NNNYYYYNN_part46 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part44 : AttachEnum :=
  (.split 9 sub_11NNNYYYYNN_part45 sub_11NNNYYYYNN_part46)

private theorem sub_11NNNYYYYNN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 7 3 3677696 sub_11NNNYYYYNN_part44 = true := by
  unfold sub_11NNNYYYYNN_part44
  exact joinAttachSplit sub_11NNNYYYYNN_part46_ok_lit sub_11NNNYYYYNN_part45_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part47 : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 66 (nat_lit 354202507882392299781212990865465833367071810788430587491665179849216963191511827823349918318231418160416631508154504914292939000213935497884765117884997749895702223251290599935499263476683824898754469109268889894389251286197975089853692726661294208890008689965993931107470339848885269301345664040924451793781894792768245702221100071810359368791191667730881172781137483541961735975368757363121078436512890864935810210726394770119025192482415265375464416572581373635843705043761705779474837532497628323215097610632805929980887640514332947901235649125917186612295661587493470454359964275886612302484887291231382610419813062753914448205588227975921310650878943740044078579517362092359078919163065397868027855840586946406592824310602497157801961928051157646062683531472311912870921670346431530569332882986159361858026372572382470463943651903048627348180129446283012622614876939508673909543274143971599985805138889797337261440916034228198680781746458812802345489035165451429223371852064270469283301369193302494564191851773033786092135208979222489955716966683759307843590974878781681406745575354803951057014288426847345045124832902088776521706516607767514526169889058099226682755615724157807408809831195119634370530720)) (readWits 6 (nat_lit 2392737302992740411824634682774851598593911303918679525578810841607363729554665604453714795844441577451187459)) (.split 8 .triv (.split 6 .triv (.split 7 .triv (.split 5 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 13 .triv (.split 16 .triv (.split 17 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139176812302279549693248581853496169671527892872736273900733308328727008698475140865230387506730910585911547790420419257500884876007186095686307995438030616379698576385336936567)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 116628785062066550459834143258792246393127114426456370782572938045303925715768306793098924241639612149900125677520677418933866084622783664835046772918317378786119233697948245151615867421798172535)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 113015363317834251819904443129078793861104634846830332105119501507981147529846004194183712125240665995918377082415131961781816841006682686021953131760682714730920160271371139052713487976049411959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116628785062066550459834143258792246393127114426456370782572938045303925715768306793098924241639612149900125677520647747210999022347706374770138296641929978352548663303413134145713839682327938935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116628785062066550459834143258792246397042210862380353226599069101583875354589985853217729903576493579239295772902452466627605197077308065918171342440270706638155195846135090476477294378150266743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116628785062066550459834143258792246393127114426456370782572938045303925715768306793098924241639612149900125677520677418933866084622783664835046772655712144138840827745637684833695565676256692087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 3 2 3677696 sub_11NNNYYYYNN_part47 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part43 : AttachEnum :=
  (.split 2 sub_11NNNYYYYNN_part44 sub_11NNNYYYYNN_part47)

private theorem sub_11NNNYYYYNN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 3 2 3677700 sub_11NNNYYYYNN_part43 = true := by
  unfold sub_11NNNYYYYNN_part43
  exact joinAttachSplit sub_11NNNYYYYNN_part47_ok_lit sub_11NNNYYYYNN_part44_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part48 : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 59 (nat_lit 1021982861042214199299730517663212901147859906456067393424191094788513922892509131578052318593304384924114317397918086337576326050626751363946101600405266789304912825297729460354250714376216051907455154015255396292968556462812687435864683585721978103261792698675318786678908330001862255735398424004427695657463760357063163300597093620128330899710584590340270797799391788886287333434268000416569462328170350679092783853813685680742196896203915015834348400363556068351135381184665026825276683262679772064737987767504554132985129772369260682905629708209649560298978785344610543793587716784632574082004808365720300360040296469229243711723570978034191748173861455195214757467495127252056565117889088682976080281477585894754621214917111589598169114909414706207739106960032775747428037954055132884073378394181465426942982193353261463185700414379432252522779891600752185793223496829196506210145602815616792742622960704281456022978446344126016553943936124078670168494360919638269206207745660595704919834268176376387277225300078609692709085869567714209012237889781026341991549288333949703556512)) [(3,8,17912501966363)] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 135257300625194385574423217520846371776863515313946641720522094813182238584304506995713838657709278666351310267893199196911766183735589324068928690952599165014947846545374822306723511196577171319)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101664894818251025547186951798043631573700310516461889722593181366753100532856977932746737615427252771282197753358545572071031)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139194219703964039049309988883826942705205743343230483010451435112757451507535009259460373020185014296388837057983492558206206160059633213402068808452030428561504206047668602999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681884181413971342353954969957014625965516324653829272172830088326898878347975798426110818909555762802370330631468734890117689908062607456615310758923429282677818666216126906107767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441041831530740793811997174234297141186708833480867400076385202481443180132615414498129130865016122710830391697699319146483359028739988282111006365157609798689700533665685862566557822352459961993335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101665550479156045922572217037696428163385595956169778733094169484013142248084145235267402044061477536403396130797564400240247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50579687951535044111500125998236920149804286898355966786263033280140818729263958747148953972162167056955304823765253257018595436738240412728646034815850267877529294662513198711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 1 1 3677700 sub_11NNNYYYYNN_part48 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part42 : AttachEnum :=
  (.split 1 sub_11NNNYYYYNN_part43 sub_11NNNYYYYNN_part48)

private theorem sub_11NNNYYYYNN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 1 1 3677702 sub_11NNNYYYYNN_part42 = true := by
  unfold sub_11NNNYYYYNN_part42
  exact joinAttachSplit sub_11NNNYYYYNN_part48_ok_lit sub_11NNNYYYYNN_part43_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part49 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637176 1 1 8 60 none none (readWits 59 (nat_lit 1021977688458018311671137726203604160194731982057701837388993397024412135221671314513823463939530311151101586565155724998567449858192577846348686084727511992703559258213802993704056228820335432861768048355356894941831004714344237837930409955194072928298132901746126121239712417651133585688790268839979598718921869116457595335563308565195094345195606510194380298493869242946328696074902546792659860482519232147994410364398602656926996074459771281687599299288274162185506359810442679115477449877627300437282858610401454729315558263424581453492830625424447021659394640254690538302708484798236147352121559767019525132687733896356051933596645761983877995580889940095877707578914629916481564944853126853025355405778298443300580392326719733842396858039773510323307712737230362071013902239066876210426522984857897094643339910040680264882786348226450074394839214212657974498335471675906828243893161454673052521006735293327416340807502895851575150581130799418512556923159293207182388992670280864435652477336821269491416088806779758061049305640884905407861476846616934231634831857147970670038432)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 4 .triv (.split 3 .triv (.split 14 (.cover [(2,73728),(1,36864),(1,32768)]) (.split 15 .triv (.split 16 .triv (.split 17 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 58658503672944291978962405666113585753530484212323594274631978860287207501445527585225136495395979885216014512354805265146526834508891648425627910673232954265369527664236824183)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085233804452557192873734396128113400232790543066919520960633674200351097062314381525228934610250820681800698040466290230041824547655849175905974357190894945911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 713086453263593111037527588941120511291809810904435869777598812995695058685525239268857409686851423256827912891731004198693997829909102416133861244971811751224698133420838626895128259646699189759558149482050357874236129530962512247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720929091140327185875224964008452322029972573897009238705157593241686622654019127275922435522739752874088470179374775627854376398581115887248681513601854124739589222172426956179319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296631493997392475691216589523745280667549652011453752166647707053511857157217229062882988704769532490623085575049030639873406360892935343306656188183343198568484051929818894411634015327487863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511286549069756204183881942307366733605371890921643541661717209391170580583008228043599923720488240795332450617669705601810002250407795188792041161456524297947345069920943765194615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511286549069756204183881942307366733605370331804319640447536900535346901471404124322923658978465351933397177252104996752871068702778939199346239816704457755834551049401778857052023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594515839419370443273771448610694973011536190803531576455949491855255726518600642534529392205487027077510192362386128416056593623852407068555907379687931177006177304505442050961693277962102538004782834684594295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYYNN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 3677702 sub_11NNNYYYYNN_part49 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part41 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNN_part42 sub_11NNNYYYYNN_part49)

private theorem sub_11NNNYYYYNN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 3677703 sub_11NNNYYYYNN_part41 = true := by
  unfold sub_11NNNYYYYNN_part41
  exact joinAttachSplit sub_11NNNYYYYNN_part49_ok_lit sub_11NNNYYYYNN_part42_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part37 : AttachEnum :=
  (.split 18 sub_11NNNYYYYNN_part38 sub_11NNNYYYYNN_part41)

private theorem sub_11NNNYYYYNN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 3939847 sub_11NNNYYYYNN_part37 = true := by
  unfold sub_11NNNYYYYNN_part37
  exact joinAttachSplit sub_11NNNYYYYNN_part41_ok_lit sub_11NNNYYYYNN_part38_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part35 : AttachEnum :=
  (.split 8 sub_11NNNYYYYNN_part36 sub_11NNNYYYYNN_part37)

private theorem sub_11NNNYYYYNN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 3940103 sub_11NNNYYYYNN_part35 = true := by
  unfold sub_11NNNYYYYNN_part35
  exact joinAttachSplit sub_11NNNYYYYNN_part37_ok_lit sub_11NNNYYYYNN_part36_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part33 : AttachEnum :=
  (.split 3 sub_11NNNYYYYNN_part34 sub_11NNNYYYYNN_part35)

private theorem sub_11NNNYYYYNN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 3940111 sub_11NNNYYYYNN_part33 = true := by
  unfold sub_11NNNYYYYNN_part33
  exact joinAttachSplit sub_11NNNYYYYNN_part35_ok_lit sub_11NNNYYYYNN_part34_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part31 : AttachEnum :=
  (.split 26 sub_11NNNYYYYNN_part32 sub_11NNNYYYYNN_part33)

private theorem sub_11NNNYYYYNN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 71048975 sub_11NNNYYYYNN_part31 = true := by
  unfold sub_11NNNYYYYNN_part31
  exact joinAttachSplit sub_11NNNYYYYNN_part33_ok_lit sub_11NNNYYYYNN_part32_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part29 : AttachEnum :=
  (.split 13 sub_11NNNYYYYNN_part30 sub_11NNNYYYYNN_part31)

private theorem sub_11NNNYYYYNN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 71057167 sub_11NNNYYYYNN_part29 = true := by
  unfold sub_11NNNYYYYNN_part29
  exact joinAttachSplit sub_11NNNYYYYNN_part31_ok_lit sub_11NNNYYYYNN_part30_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part27 : AttachEnum :=
  (.split 25 sub_11NNNYYYYNN_part28 sub_11NNNYYYYNN_part29)

private theorem sub_11NNNYYYYNN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 104611599 sub_11NNNYYYYNN_part27 = true := by
  unfold sub_11NNNYYYYNN_part27
  exact joinAttachSplit sub_11NNNYYYYNN_part29_ok_lit sub_11NNNYYYYNN_part28_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part25 : AttachEnum :=
  (.split 4 sub_11NNNYYYYNN_part26 sub_11NNNYYYYNN_part27)

private theorem sub_11NNNYYYYNN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 104611615 sub_11NNNYYYYNN_part25 = true := by
  unfold sub_11NNNYYYYNN_part25
  exact joinAttachSplit sub_11NNNYYYYNN_part27_ok_lit sub_11NNNYYYYNN_part26_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part23 : AttachEnum :=
  (.split 7 sub_11NNNYYYYNN_part24 sub_11NNNYYYYNN_part25)

private theorem sub_11NNNYYYYNN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 104611743 sub_11NNNYYYYNN_part23 = true := by
  unfold sub_11NNNYYYYNN_part23
  exact joinAttachSplit sub_11NNNYYYYNN_part25_ok_lit sub_11NNNYYYYNN_part24_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part21 : AttachEnum :=
  (.split 22 sub_11NNNYYYYNN_part22 sub_11NNNYYYYNN_part23)

private theorem sub_11NNNYYYYNN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 108806047 sub_11NNNYYYYNN_part21 = true := by
  unfold sub_11NNNYYYYNN_part21
  exact joinAttachSplit sub_11NNNYYYYNN_part23_ok_lit sub_11NNNYYYYNN_part22_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part19 : AttachEnum :=
  (.split 6 sub_11NNNYYYYNN_part20 sub_11NNNYYYYNN_part21)

private theorem sub_11NNNYYYYNN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 108806111 sub_11NNNYYYYNN_part19 = true := by
  unfold sub_11NNNYYYYNN_part19
  exact joinAttachSplit sub_11NNNYYYYNN_part21_ok_lit sub_11NNNYYYYNN_part20_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part17 : AttachEnum :=
  (.split 5 sub_11NNNYYYYNN_part18 sub_11NNNYYYYNN_part19)

private theorem sub_11NNNYYYYNN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 108806143 sub_11NNNYYYYNN_part17 = true := by
  unfold sub_11NNNYYYYNN_part17
  exact joinAttachSplit sub_11NNNYYYYNN_part19_ok_lit sub_11NNNYYYYNN_part18_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part15 : AttachEnum :=
  (.split 24 sub_11NNNYYYYNN_part16 sub_11NNNYYYYNN_part17)

private theorem sub_11NNNYYYYNN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 125583359 sub_11NNNYYYYNN_part15 = true := by
  unfold sub_11NNNYYYYNN_part15
  exact joinAttachSplit sub_11NNNYYYYNN_part17_ok_lit sub_11NNNYYYYNN_part16_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part13 : AttachEnum :=
  (.split 23 sub_11NNNYYYYNN_part14 sub_11NNNYYYYNN_part15)

private theorem sub_11NNNYYYYNN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 133971967 sub_11NNNYYYYNN_part13 = true := by
  unfold sub_11NNNYYYYNN_part13
  exact joinAttachSplit sub_11NNNYYYYNN_part15_ok_lit sub_11NNNYYYYNN_part14_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part11 : AttachEnum :=
  (.split 17 sub_11NNNYYYYNN_part12 sub_11NNNYYYYNN_part13)

private theorem sub_11NNNYYYYNN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 134103039 sub_11NNNYYYYNN_part11 = true := by
  unfold sub_11NNNYYYYNN_part11
  exact joinAttachSplit sub_11NNNYYYYNN_part13_ok_lit sub_11NNNYYYYNN_part12_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part9 : AttachEnum :=
  (.split 16 sub_11NNNYYYYNN_part10 sub_11NNNYYYYNN_part11)

private theorem sub_11NNNYYYYNN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 134168575 sub_11NNNYYYYNN_part9 = true := by
  unfold sub_11NNNYYYYNN_part9
  exact joinAttachSplit sub_11NNNYYYYNN_part11_ok_lit sub_11NNNYYYYNN_part10_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part7 : AttachEnum :=
  (.split 15 sub_11NNNYYYYNN_part8 sub_11NNNYYYYNN_part9)

private theorem sub_11NNNYYYYNN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 134201343 sub_11NNNYYYYNN_part7 = true := by
  unfold sub_11NNNYYYYNN_part7
  exact joinAttachSplit sub_11NNNYYYYNN_part9_ok_lit sub_11NNNYYYYNN_part8_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part5 : AttachEnum :=
  (.split 14 sub_11NNNYYYYNN_part6 sub_11NNNYYYYNN_part7)

private theorem sub_11NNNYYYYNN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 134217727 sub_11NNNYYYYNN_part5 = true := by
  unfold sub_11NNNYYYYNN_part5
  exact joinAttachSplit sub_11NNNYYYYNN_part7_ok_lit sub_11NNNYYYYNN_part6_ok_lit (by rfl)

private theorem sub_11NNNYYYYNN_part3_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYYNN_part3_trie [531975] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531975 8 0 (.pin (.branch (some sub_11NNNYYYYNN_part3_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNYYYYNN_part3 : AttachEnum :=
  (.pin (.branch (some sub_11NNNYYYYNN_part3_trie) [] sub_11NNNYYYYNN_part5))

private theorem sub_11NNNYYYYNN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531975 8 0 sub_11NNNYYYYNN_part3 = true := sub_11NNNYYYYNN_part3_branch sub_11NNNYYYYNN_part5 sub_11NNNYYYYNN_part5_ok_lit

private noncomputable def sub_11NNNYYYYNN_part50 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYYNN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531974 7 0 sub_11NNNYYYYNN_part50 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part2 : AttachEnum :=
  (.split 0 sub_11NNNYYYYNN_part3 sub_11NNNYYYYNN_part50)

private theorem sub_11NNNYYYYNN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531974 7 1 sub_11NNNYYYYNN_part2 = true := by
  unfold sub_11NNNYYYYNN_part2
  exact joinAttachSplit sub_11NNNYYYYNN_part50_ok_lit sub_11NNNYYYYNN_part3_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part51 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531972 6 1 sub_11NNNYYYYNN_part51 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN_part1 : AttachEnum :=
  (.split 1 sub_11NNNYYYYNN_part2 sub_11NNNYYYYNN_part51)

private theorem sub_11NNNYYYYNN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531972 6 3 sub_11NNNYYYYNN_part1 = true := by
  unfold sub_11NNNYYYYNN_part1
  exact joinAttachSplit sub_11NNNYYYYNN_part51_ok_lit sub_11NNNYYYYNN_part2_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYNN_part52 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYYNN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531968 5 3 sub_11NNNYYYYNN_part52 = true := by decide +kernel

private noncomputable def sub_11NNNYYYYNN : AttachEnum :=
  (.split 2 sub_11NNNYYYYNN_part1 sub_11NNNYYYYNN_part52)

private theorem sub_11NNNYYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531968 5 7 sub_11NNNYYYYNN = true := by
  unfold sub_11NNNYYYYNN
  exact joinAttachSplit sub_11NNNYYYYNN_part52_ok_lit sub_11NNNYYYYNN_part1_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYYN : AttachEnum :=
  (.split 3 sub_11NNNYYYYNY sub_11NNNYYYYNN)

private theorem sub_11NNNYYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531968 5 15 sub_11NNNYYYYN = true := by
  unfold sub_11NNNYYYYN
  exact joinPieces sub_11NNNYYYYNN_ok_lit sub_11NNNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYY : AttachEnum :=
  (.split 4 sub_11NNNYYYYY sub_11NNNYYYYN)

private theorem sub_11NNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531968 5 31 sub_11NNNYYYY = true := by
  unfold sub_11NNNYYYY
  exact joinPieces sub_11NNNYYYYN_ok_lit sub_11NNNYYYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part1 : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 196159452615640584359222078604967856769849043669219278951)) (.skipNonCanon false 25)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531488 5 29 sub_11NNNYYYN_part1 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part3 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531472 5 14 sub_11NNNYYYN_part3 = true := by decide +kernel

private def sub_11NNNYYYN_part8_trie : Trie := ⟨12243637268496488571962236526754869371809524646434337036070310896006492337557041005420086247493327109181128832564326934330192467011995721551575632954048890439058414031540465124451939663610233921000971387952476291318251863707973691633437975193454741116128645811832732151207634395055448735185852944521562847664745083687788889848495024628281373126661620572724648706460063867323037908816795244648635586949271188915312196366212409502394185147847141590754699493819514177478507021079293343804986987493364424228586480⟩

private noncomputable def sub_11NNNYYYN_part11 : AttachEnum :=
  (.done 7 (.cover [(1,8536064),(1,16851072)]))

private theorem sub_11NNNYYYN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 32768 1 25387136 sub_11NNNYYYN_part11 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part13 : AttachEnum :=
  (.done 7 (.cover [(1,4194880),(1,8388896),(1,524288)]))

private theorem sub_11NNNYYYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 128 1 13108064 sub_11NNNYYYN_part13 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 8388608 1 56688704 sub_11NNNYYYN_part15 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 64 1 17367344 sub_11NNNYYYN_part17 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 65536 1 4604928 sub_11NNNYYYN_part19 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 4194304 1 19927296 sub_11NNNYYYN_part21 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 16777216 1 100679712 sub_11NNNYYYN_part23 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 32 1 34209816 sub_11NNNYYYN_part25 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 16384 1 34615552 sub_11NNNYYYN_part27 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 256 1 2885120 sub_11NNNYYYN_part29 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 131072 1 787969 sub_11NNNYYYN_part31 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part33 : AttachEnum :=
  (.done 7 (.cover [(1,2),(1,524288),(1,17),(1,4096),(1,8192),(1,67108864)]))

private theorem sub_11NNNYYYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 33554432 1 67645459 sub_11NNNYYYN_part33 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part35 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1429919529600443095239473452503115027312932523807072038509390345298639471752076237314973227970874299159389460122032110082802394655785080598836170801567715235770063774955646158818369796724136134222628137033135911574365013799356571164104162226462788215))) (.split 20 (pinCover (nat_lit 21721752006442429467432961146909410270436165679424520203842695616505578831201073855972697227498552353191862511787742969189222427530394455832118114139827668343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268280455680429424849206894263887412539071754580545608984474674513066422539220810785144149730810925733253862091947984558683844210617277069751990911906953694709794497056038239675088075679282928679540323553833453687)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21721752006442429467432961146909410270436165679424520203842832794225815852304560280545268096371032702992421794375194464298038271638866390994001992903827719543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115492643537841782164741119645065386894917607002935268737834418069410599684743508636343906175431736557735754012682133523133259283831741867613465255288080431546566338915602256225897444459126392695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21721752006442429467432961146909410270436165679424520203842695616505578831320534296945409040274559500013802522428930526636268021421918031010889056933787010423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50086950011928805979665454066746232440242474371591019514156006094247296937295927522025753913867454530260198353898476898315771086720857382529480538985001367568848105673794324087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21722590007224732941846352128118307580738846709195337591337869400568136157979710431277768618304268044199010604896023985878787445874934241065649436610177074551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 16 1 1838094 sub_11NNNYYYN_part35 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part37 : AttachEnum :=
  (.split 18 (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268926404582091229552579902556051526558368528709561406995102582396718946529358883042360955365840613946140722946045073368254381745854585743088206567773645536534368807199049815635466277034188711158031839233992296567))) (.split 20 (pinCover (nat_lit 266296336631307436142619515657200661809459953606413788898639343632877196177455517475346810747034365218530792852625213677285300741972782750960950533446300487030053264910365611902712300410045242811493087590859475063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619515657200661809459953606413788898639343632877196177455517475346810747034681528818021259608974292048917529268196282380449678354335222860270551501882484145014654142120982726707073423989868663)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619515657200661809459953606413788898639343632877196177455517475346810747034365218530792852625213677285300741972782750960950533446300487030053264910365611902712300410045242811493087590859475063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619515657200661809459953606413788898639343632877196177455534599354841637186937974816794120310166100720678262894564046204493775696389073223553827326890763535464486224695564177397153405207644279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296336631307436142619515657200661809459953606413788898639343632877196177455517475346810747034365218530792852625213677285300741972782750960950533446300487030053264910365611902712300410045242811493087590859475063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266306610491004413750660808049045704309672424609240971630716918125793234106284052253958130387248769203467887810359870746522469340528243333470504672409134417687116466980884156131020816399842841057427327474754193527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1640714828064109233244834714216782451370349641924552752116254463168216364075449896562881190883627596908785643530537627874745856657918980889208896397462217031792366897186876355169579865114279321080367978703772566616979387478539760155235618637683427959))) (.split 21 (pinCover (nat_lit 50001924466279830085698732421763323984673853416080820482332295565490114647041875198473513273148346208136798282952068571731805019727458556666742728311067424979602757279778145911)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571493559125037305241013244290787559134132424301832449867188398748099910779623848318336365712362450227935905939940537753993562070909035087223)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 308594435574890487805710914076602120575732483881805110652995182512762284654483340830731846421003132334636369456133810266702812418560192224937276861343104075218866401515247211617312132172974744094642436857814648951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511287627053332746673382955195209363561603566978115787805476391682828020546167607972159325590219117269606259285123800938756494603257204851280157949778391435043056564579294708369271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720928086153567665741728035297076849624372393708542608751263794101695087303335237246615669738083426286942675008316530465346485049858927946703167920091632184115032389075778425390967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511287627053332746673382955195209363561603566978115787805476391682828020546167607972159325590219117269606259285123800938756494603257204851280157949778391435043056564579294708369271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001926353289835548204652647748314291615942683761080846026617785180246087591739325821398888085343980447647674859893414987634329741720490220961453320078860470208519208362706551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 512 1 3935246 sub_11NNNYYYN_part37 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part39 : AttachEnum :=
  (.split 21 (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25164203393377275239887844621205599413857710541974428541301364970613775134960246365713566287167219177222670532571252307141011608960669730455551926782652319095))) (.split 20 (pinCover (nat_lit 58040160627146173691012828309519005256389930067976457132629970712788250051315221077514066620586925755555955724588190935913958836087744898637654646124670027855281473023450941047)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133831498635744891525651320624532644587130465364914876027247644940596915084795530417737108688390078897914492650872063286963671545198802024181659628466151467511531913793082743703101279291912619895)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115296583626653681882861895118962403728157835039079289770647947751902878753951980310035923229394208342299695947747668633840003688819632580655242140282087797605484723009574209998905757447718242167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 311871867217779705070208519835755836469605854314069140946168593572571659151086186319060006358437544836283017751887478670729030858164136636230559008855597724802436255384575095853016733363574945237091888312865589367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 58656578895183776533276606462491961138113471430296995846418065897580841577587977895319451723613320633567977409550782490975025366272543635232723004353857202307416835899248477815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265855831374807551370680532760951313207753855235656512079039701318559620715272742933621070256084576596330707307162777759606809836190583677188677840045129058666860629917198911766873578371644028892608913893143218295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585306093719336923567302923953039760952507748968202295877751977666312983245562327353207508650061911854815378231588281813334337075279543729965652348235882085077844262149998415578542670579592583458327013913397367))) (.split 26 (pinCover (nat_lit 58668172505912772895857013463386029418307944738337858582993675308378134801126374710973679706027454806975080587359474947493171433462802300080420017353026943213001680686377076343)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933509425592562401534023174416650488809182960240600308574626485218052020573310500036303429695946068736733239336584514290701821009575123886320904123198490733985008917725394439995630812374436419313580537101224055)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656578895183776536701358986147728413803631882029245929941562795938974304318536165545340920250397347067659809198798562155385612056947652643339330932955662092289713799552173687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115604070272601087524444323565899656214629732993371271942208969486132031360628967879347740133472471530444614587832269329766512082999591968507625002912890184461113037992486322683687694885151901559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719269702048496520086357602813763037457417766601429079261476440783432674483037617496108012485155580377720680807741841295983761758567855447002405480822068753546128975110548563856987157303673842463889954875714480401167455663321844087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933509425592562401534023174416650488809182960240600312268477569916655932909061438591625112561074063074611568194633764539294041305260314113350663244821690301905377503379015957889102151624718380026169310298835063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719269702048496520086357602813763037457417770952577908665534609135875461086679671158551032044716974217966991462722854121067940808129469316543867341072067071063246105456644820325171450951387698517119365418573229993563130123617634679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 8192 1 70785031 sub_11NNNYYYN_part39 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part41 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50579452082801597063514756837891245110308420599595041285210816051388907892365128409524710979134381699269512527721171985752929008945217142579358563804626890358069973139574490743))) (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239767291035504577995087794776674507527352647046614640879628823309612104611886563023464346593107736813084543989377057328224211791347993462268154553149949196533276594885344954487)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58668147974636486955158968770117806131722782606976220688654759655018127370654618978640568653218759417443009759335472298088158045311615312860095429384615082483261380770229388919)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487665840577359700407943450491126378045878786287493799806368803191515358203429037466116259329456431307080040969958097501772532193012272697357519898608447782923509773535472378258787060586448759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 710029599218078169874606007421205687110080480253071924631328119471026572301560043330956923170129607443806207138642909819253666567293375355747613366533148645268023342756473874951919550645665437368704616074599432178879219136282560887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239767291035504577995087794776674507527352647046614640879628823309612104611886563023464346593107736813084543989377057328224211791347993462268154553149949196533276594885344954487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239767291035504577995087794776674507527352647046614640879628823309612104611886563023464346593107736813084543989377057328224211791347993462268154553149949196533276594885344954487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239767291035504577995087794776674507527352647046614640879628823309612104611886563023464346593107736813084543989377057328224211791347993462268154553149949196533276594885344954487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 67108864 1 1841159 sub_11NNNYYYN_part41 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part44 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 115202513301974930942196098444461567207742574709762131579448517700746855979165405520392922294507912164952714496548354354019389103769607638744658879209947580637734549240808442963480122867598755703)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265638909941206480754152249103202447352603633799117771931309345927780647450453754887796239839676826174857817917456933110178643601954014933256381970765348904639692085765884644474207005155050468041204830144119703671))) (.split 20 (pinCover (nat_lit 49961126079116577209826098613598147060231074410971805579614030138534018880438881531028884964721813489613226605856736469617629278266531221648136306264296075484707981849253709431)) (.done 7 .triv)))) (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202513301974930942196098444461567207742574709762131579448517700746855979165395518382194095982579897586517200571190892855401634429499907947370431305320602556046851885087750029762410156966020983))) (.split 20 (pinCover (nat_lit 21828078269080052887542389820730951977191081869766134456871959687225019833442534884069019425322840495582097378396614659111421737466760783389395030581065090423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930941204978539453260779116585175959091366968890215897568250735019615424366968447871075180040250992912799791798950884003303472330239474982987546707208672329889594616557110338520951)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628785062066550459793346758638998976775214216068738470258529540963902154222121916783580011427755567862452035018945548612576333373353289178169244372254556876063726341821018728933183619258648439))) (.split 20 (pinCover (nat_lit 115202513301974930933503062845856786904368732940314281372350893179510189916103006259607056667228792534203244062903392699079081967780071366108837272722297631198914525620543844690617403445029701495)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930933502921646590751979669233840276091116149632811779253948319330084221690013624999733202617051925758578843916297594553581781469573994729659123615037375142661551026698971645020023)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577213166333339937541502725681459411742361991812135822342845100903521929625199845073038707877858628015649768244081792134049839649230627425408442465997536805062263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265638909941206480754152249103202447352603633799117771931309345927780647451941961401432170086636028003416070667494310392458563698607589044898660689959686136202916554765871930842514475960050206471498980469750368375))) (.split 20 (pinCover (nat_lit 115202513301974930933503062845856786904368732940314281372350893179510189916252754812723666693237530531613288119906172570951336873429946908243578725161599906423337572876827368237645346720385664887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930933502921646590751979669233840276091115946841608137341679274540018567636409689767281606626866305493853702604403960821733805662904838710900877775718683791195494041026119180814199)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 49961126079116577213166333339937541502725681459411742362141570690949681069634973786705866552825014490574982975813089678045091751147747827560345036180422437016602712465347774071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734107473739313835402276898028228100572542571841376999358219895480462966478532818537436393688258610542767761454126222970893616591078597898158598724142333292323603138741841897874934096287175346295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202513301974930942196098444461567207742574709762131579448517700746855979165405520392922294507912164952714496548354354019389103769607638744658879118628805923960195405233559708482678925386844023))) (.split 20 (pinCover (nat_lit 50332121681327589121974918665193173733388766825203031189458352991042030519539302862800071036896825996832787067375825065255274438249727929960556703969607991366319823431825163895)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734107148155973342666579538100174189562161372498680311628660368228867132443538591013419040267975944819579992713356759505325694319784384033858847751749995163019126089882267360433098687115312564343)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21828078269080052887542389820730951977191074897938988256457211371982267738939579505274821117258182002284615767742245370610375968668384908492980530193421632887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115202513301974930933503062845856786904368732940314281372350893179510189916103006259607056667228792534203244062903392699079081967779981377578358769266867281321743420515885798857340274786789558135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734107473739313835402276898028228100572542571841376999356913088069384571300265847572353253477098223328404454193780416193037116117446302291153363706958476090611300266917429066336024771725663209591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115206968878376240697760491345875049337205525051414160570315810112968966679722538406592269045600514575409659392546631491547330578172174262165375574377617404260818484581860468422030090476213766007))) (.split 20 (pinCover (nat_lit 50334053979573179195066396156308088365444794555457741560077056714496606199398470309729570263147885672453818309626853055192360841121802289564107713139766944880842085555773703799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21721653806422423794665395127576740240130682993804737571684201015797136782134754214539574689428647162031366151015327791505297230123213033540866680077538100599)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21828916269862356361955780801939849287493755927709805643952385156044825065598755639607180695287980535000302353664769179730066498226059164381018038528051840375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115206968878376240689067455747270269033832521282748613837631213148033710735275915794516448435263224501169528475779072075498833539339047219141847708843073994957290808505334082346774519505546708855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115206968878376240689067455747270269033832521282748613837631213148033710735425664347633058461271962498579572532781851947371088444988922761276589161282376270181713855761617605893802462780902672247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 50335986277818769268157873647423002997500822285712451930695760437951181879257637756659069489398945348074849551877701068068490237083015949413316512100609806728810090363241956983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 262145 2 1580046 sub_11NNNYYYN_part44 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part45 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3305090368604000324896056324842457200705772989537488385844173057280396011199866461529166232687863690716595586585405993739211127581530663308281511191276082168753607983448392473976562482799688705973949897235280578044594611107948359700875030462625041880996503227844266871))) (.split 20 (pinCover (nat_lit 267611460904294325805830789520317383921790674653695440900154343509633076932997754493804830801033620433586717817800386273600922373966454787153696989609924515044215441455641872414803958224431257717595767057135241335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296426928902429109877691040370843369875372282051933008845355849907682840247889967182219326431100014000786884102987395978100640046749548370210981060799798021835644040440285425547381493504035399633944327992969335)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 267611460904294325805830789520317383921790674653695440900154343509633076934485986127042961060607620991267800327726276599952201020748973861826070586048043596417464030810902280488890172366401998317163596567940237431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21667184573920154036543046976352594447809591563646025604607600978742047332909613120173254367779299223524282131070793425764782618246112890285925159384865899895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 265638909941206480734111929315715145157841290929641582702005522183029028347435083827262881250639718602177400527371977003927512129172999336122861957929536574090030130970807308681399787031385245394821429033569421431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 267611460904294325805830789520317383921790674653695440900154343509633076934485986127042961060607630993278528526251613204999102611191483430539317262020283262314300963665763027710553804372832223958284080138726475895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 267621734763991303413876533137414906773507439794257734544017927769052791077561055046034156764172732029570948663753972222841546807122471280540704064033887126647920833598279298219756576714292542642083694105407326327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 262144 1 1580046 sub_11NNNYYYN_part45 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part43 : AttachEnum :=
  (.split 0 sub_11NNNYYYN_part44 sub_11NNNYYYN_part45)

private theorem sub_11NNNYYYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 262144 1 1580047 sub_11NNNYYYN_part43 = true := by
  unfold sub_11NNNYYYN_part43
  exact joinAttachSplit sub_11NNNYYYN_part45_ok_lit sub_11NNNYYYN_part44_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part50 : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (.pin (.leafWt 133686256 1 1 9 128 none none (readWits 64 (nat_lit 66618087530054225663873797000555339062119892037650841778341944305100770361494531294435279358143077115046594350904749796209524317264672563527498766930408202949185446007724562311010223416879295332227202774112781890047803411838241073660870232824735736686101068643533804078249628278836787155776085717527437891474685465295223607282658754143428222307447679671334438114176164277285463124307148151910682201798465701413315161771995808536297175448445433272219878605169683763294455667005915506226821156443493686962011859062985579378408831244325570586994118630069724719988147254525649379963788253283157026089256616169194430534445841473550949272478924370246522082011517279850826046923271585178243268657096968369102919122371505246200299588938661063798740157738510420359196874852048072912798051926818406923984091917949613937547563612891291676646964346982689429249963630080344378666058382727965535003603466947711412875779203733207460643409949059076659750728886474861048866283906377410226674434271193986227104604897711107575755755662404130925794098043532282044507071618703010387808245977287128290179585651020438376338571783640176412901950111509411650755366609758040811487332307780636738325920)) (readWits 49 (nat_lit 51212982825634280035832497351899126940831038359988444048266247306827673652856434627230923110268385111383686657374410661649782972197652133618511140280610419810026061892020581846749934565195752477567965866816945635250774531630096670170613139558795891869652604077738409680694475363699439084251515373433818052936632790575782954187523890043467984786446924498244753885477281480051407689117332846370861118899152273539786436566486406230851354110584489795529925688261453686182737994739113171011931277674559982547457971352543155028536185841966383727114851859565979089559007382028326963889319851110020940707455781680654503700637392638433715146319138276276268153606354230723271957150097631557533447124546900924569925964994247191299635295382005104479994336626368752645987005247404925982899013534977232177888477139121948411291700182104654466933472746013339318401937195721616115848327134580679416577306061787139364)) (.split 15 (.cover [(2,147456),(2,73728)]) (.split 13 .triv (.split 14 .triv (.split 16 .triv (.split 17 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 5 (.cover [(2,144),(1,72),(1,64),(1,524288)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 8 .triv (.split 9 .triv (.split 18 .triv (.split 26 .triv .triv)))))))))))))))))))))) (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 58 (nat_lit 443214283314247923889951348154373103739050020872431013108215514836163468935749527496838652386630808219736809672071473402748788936916750756778646810724639703626706188005999679173344251206428913782035873098139847100142263019728237072742037790035316156012789270329139102811536039070675837088801772867510769135725293847553162751428079149532373499594636431300722498354296563080003207177764526910368800620490605235678350803107356970874466767803851260597806520709216047057658206268821229579814004030130013751664880895954153453743673877385654986461958331854343660163679978417077466007508920213849053190406191727366844690857072874468861921576355345320172406929558761044712402077983762499049173181532828677464117352997264202903729540768031112063690990336795640230683496820612029302566442745477741046005711122645408274845591232065357476489804054724724452430453629126614501582625680902302783937460735715205888765109273252366677899904042643861079842257229290286630237649907545514608150553429022327551712129037933645856263868182568872231638023719036299533188631560248302534921632)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 18 .triv (.split 13 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 269585185696148600824572101046483063263378875314395054181257615814929868010137359322319295964853084816409378491705314006313314807757986884150927545484571904094393855082362175724134875052199442824698396466986616951)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 67 (nat_lit 816735376646572612415745615172108705100104126520051681935222389709985892582669123892579165328592703951445261462474108728159650501802626270133734257759753695284960511135381678227947535845138477838294625600059051948292050654816887005260008496587922664248784500927180762011588904475131826687562281039930990124710652909451794051405537263620123906888931009963616454142076447119217203467096696207398219817515592632815569851263475621882606541614522665601043903752896331173964159109216942089067712950658776549139434534587080812107554257482767622926322543681228762578695652406480636729667930296576509630778103191490590553888263309817696619770869019285868211312194891489887385030673773884824194124792889041027066580373785234375598603176790461358031150297748442343123803765429281189786994438143287004264773005668604357644345291072904231954134107182430864474826035885626516527302873233146309021362393130305909497007102178064477761859813907585969312048960335711442561496315457378284834954450125010574687173238130108530705572546498212554849951359055954760449299535339058950933057327482376486436759730943579218460381810328780280085132450367969982061332753956460793534942148758090933032745884328185034985338947527131631963313753605535457628130720)) (readWits 6 (nat_lit 2349266062296333879475629230613729605395696005893446504901369675504679308021147420820070240629112689861365028)) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 17 (.cover [(1,589824),(2,294912),(1,65536)]) (.split 15 .triv (.split 16 .triv (.split 14 .triv (.split 18 .triv (.split 13 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 613021787099619282838393475680342796877610117136064447786195756600368015657496804884564188103265303025629064454117503237868952328288803795493279405115450584174947343251209331216827516272164782215644446376230432487675108051807897975)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681883563346979211392364932911884452497974684995377096879780821432971188857582957868826899271508118997593264637574272831701049803610133418201354327024047763787105112527851118135159)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372821576021005764246920140083269019314539047622276300906726607440717311506461470953379785070876977045497990938753886878890694208558833782029469066822629402190149904360961218465961334246493915997542664031095762649115589518714551446115301953913620178025968919938784379937611418473621190733179312936856627102969026952052898769605058172998023715051457458313476662565937715054597143543561647425777042316438511071832441272287863002296496932392722842679023675115040837393782641842524556430741368970311806933282622515874112830109451619282529309894197272121712325642402895365337180043354420033383689354899692460041321403141839073871753464858361654895793489368716412592987330985743119361982602036375367306502420502511017446527534534325648344666055352409168100642906785210696750203626908130374962591729509273522936359879681571269538293163709355981367674767632320983609993881836760443669023868660637138426551413416080041913412971625353024031490633586931069365601276098183958678778677313925069015276784091878481074734561594851637700237721436514635366827838859817177889570702713760996409545031769174297380486030822816)) [(4,9,20176252839971)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 265855821341741441042411022244688859922561811657094008546492201414673816204702073734372647416212869405845544370839697784183316765535323148767063273490034110264464848456486783104146145467399381891127462402360084599)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282841679776112314777323264675258978873686742556448573352469239292898466993560194155520414716824853511634561129695977456261902185717476375715155536016145080044583560339948622207853139020947482120472112916553349990775)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1413532002279342558240905098415378535204764570978242834111082793484327884566389777247078679318261631000995712642844509295059471977315411235706721121125126524024486985239346860586025163486988744671498493710183829686512668720158588412684219551842306679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595504763155342261192696428873135606385227153711183412145502381642192757168720609429928257209442631523896474988134227615062729538595636620385300024324670265219480509867323010334845430280333518010027597108414312739271200639011157592530019821728519477962619849845293195377149764929550729749506237915814373308903912232661294684645044449858244407872257949344774150322520824808273809900997450638144447416929722644143621735153391544865902100187989152012686710003888527733063382908657508970460233772357586429458844603549370917549802749041234312683067219471997163902766368531773915441012468621968752860565015795467941629870465034371367476091284382470239068504783933366163870024939187281281568352951387479036730469741927916445646440138971201037814923434314924500107534623291429512593986867558301053374787429234499412722352270059324412932741413893453217631862813969969114634390868757924660424378510322394047959459216261862238980981814884544575062226703975628357198963378327140139894495285132422047254971240005620211801996271672507220783751276991538814004425508220288240046815459260152280168009120)) [(4,9,20141624137763)] (.split 4 .triv (.split 6 .triv (.split 5 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 265855821341741441042411022244688859922561811657094008546706621581889880181306552093581306296583424755427150103172376532348080213468104358094653456469618349948740568564934078447915332910794155150229413578801154167)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681891392780560830876651110285776326699270803828194832270156118988381598902002204226114232692220579052461557575952972366797646020418689115665032118786823743288479342746030315669367)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 135257349642054534624982099517554470740593753482297058492858968256643534540508797606799010328165461180650972542699433961044455097697022313770558101257059755174411453976752805862837969659254278007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282837951799245987105984446908267111572360617466041729288355549322211749378676917469864680279969417094550451889332350457902144551856664936029397735522712216697304067448828886624521460355338174173285352978669588449655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNYYYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 15 4 3677184 sub_11NNNYYYN_part50 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part51 : AttachEnum :=
  (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 67 (nat_lit 816735376646572612363641766281731390769602759960656490164594968842820308041775480531423383798232739058411705798449743490093503166927857002199545670318804815632490442213852046053080389552104242478595036476717735208946984015952348747270248052855098310212169351112843590384872583732189787954347432360153125058832915351075009356692502005127857569009597445241427519956172861891983436399682681113755541885940908610712319320941625292537284335057592717042709691354269722718639653666091300645314719779392669993170125381920260954278341577450966243734764377683100180294645701349111207372680533432973388841795167713867584060580681675396859402304861401125881534653880176719448989646330294232404635612107338294239356274095609831450915418039183160201415474925987121053139590339571411342094851782404851898974725479824690473691113127292511208131452078130719287954092125287909245022899965634923298216195563669448293765380640392301586047893997127779466770204059638406709263637256009041435854079995958112846301337266899275277379391275123996089304951694031689229083215200858145681784853559795663816201562630061697951705024688149747763851345194837269598786866914980830513818346692750061869659730464777409026299861472063196497178278048599492779207822752)) (readWits 6 (nat_lit 13257181700782427395945930357438750354853879805806204776415810410488025434487033500456456243546624717423152420)) (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 14 .triv (.split 13 .triv (.split 17 .triv (.split 18 .triv (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 8816767885990740562735371322384967439675309720547564788312038823899649561442021149669957179289599051953559353889944607506078924427262593025418610034307344998868305905600509569839065646762526741482172470277774077050234758234043481448328624240087323341423621017003826491151446828666326135)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681891392780560830876647195189340402716826777697138552320517194862566256601222974870569963007528684266069154449111655917720324513008454607677735898320198522237416644796685400147831)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115488258801896609556881699325777703214496967020275325995860844167013283357994560298664287479286026999161127301816592800401635457364859319146894805635377086368988157134472272000866075174926026615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101665448012700119942708280008161897063022481707928990890180947597734636159850250276384826907437573721511640756209631744755319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536461957680689907688994464178975329861729168823484895517207357940642049217808633303375805414112508415935692401298394180432245512044224985433463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 7 3 3677184 sub_11NNNYYYN_part51 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part49 : AttachEnum :=
  (.split 3 sub_11NNNYYYN_part50 sub_11NNNYYYN_part51)

private theorem sub_11NNNYYYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 7 3 3677192 sub_11NNNYYYN_part49 = true := by
  unfold sub_11NNNYYYN_part49
  exact joinAttachSplit sub_11NNNYYYN_part51_ok_lit sub_11NNNYYYN_part50_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part52 : AttachEnum :=
  (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 59 (nat_lit 1021982556763816137178677698255725190709156145550502708096282010109568238283981133053874589302054752344123791861250015757867684307239233436480325705098598330087058540876301772470451564215400033274190553517524718459863609070593551117746485039059154625912204973104751366004483661722649110766779245699101078071987071163612886749622042464063370702674000803657938445951837061431830583779163473363100646891283848397111375049494684914101367154231729183674101386452955955836190847658313752060412355368873499145968340590463958257535302498465587023862215467775173961299467080766058651617687418136006944064192749961459523628731849889149945802569783153429124648538151006393969216050678993472356831445196213877789564706565350949574656882702809809126107023829484796203939665091481410451981860580292914135088219415375889776190135350994786585704776978887773692182589437228013924666898031362840197287041210701579350911196641392418288483948477755503317397648129438462664807477040584063726696254324743971386893186299521123071614428963413294907048354794707097987613658814644626671364586405015300571925920)) [(4,9,20145919039523)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139176812302279549689931823615050983599939021668516945216743343967103376734807343084130840183432780026341327410500757528974967251010534337514271746852540030269581804109476923511)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139194219703964039049309988883826942705205717490858339653466702099687980750286648026916678741267332261416963612989556395395750954646092668279439418078979062314542639336590936183)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681883563346979211392364932911884452497974684995377096879780821422817668950284527002958539565204957594515816374177794068584677568512248818775542526047831602526666327550974236821367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282841679776112314777323264675258978873686742556448573352469239292898466993560194181378332284195572892062851811014376070106727013925231222657989877519782671796512142762297408941085860816159627830416472402834022730103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824630093147492493758410638058423883051304372158216164728234153914789129607522683830534366184298957082711492462413507128070391855417379418561754546533075062359671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116628785062066550459834143258792246393592214373926650403781310736815340718228729776361883490437396949927908792720729800338594446177230532067464107288938207070875609630613740208274743899759576951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 3 2 3677192 sub_11NNNYYYN_part52 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part48 : AttachEnum :=
  (.split 2 sub_11NNNYYYN_part49 sub_11NNNYYYN_part52)

private theorem sub_11NNNYYYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 3 2 3677196 sub_11NNNYYYN_part48 = true := by
  unfold sub_11NNNYYYN_part48
  exact joinAttachSplit sub_11NNNYYYN_part52_ok_lit sub_11NNNYYYN_part49_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part53 : AttachEnum :=
  (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 59 (nat_lit 1021982594798615894951958990050555455424513484189891148765566498408353783699554482239925132361696010417477552298364713604563728281388073027142190562627497786475882519243900556091900246530665502708975437795178981331187748574442355749714996392998172626684484532111904386655844106235035426474321818809727380084888229870480859800980708844270151749681936959300616381640758766946761620487264988011673402393849787013190982658218639560006563381815478148482424002196880008165661965532901301404879751715167862311097557707122059123110193759487152421251640089732801972163318363283340542025027658502446226998394680313336492564948409924587055762038786525722591990823228541255746614193958030481548689100901185883496777969149155930698642836495739262707781258905399184347771466227752536571820134641773942543670140520059997912824832959149895347205644981162909980358185592751221085763019957279562265748771466201688292434363329774780378130465093010277957257303878953374123350434302194623214865778783857752483083320776755511395590695881275822979059255449368293555163249075654338966755913001175976022379936)) [(4,9,20145919039523)] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 25 .triv (.split 22 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966608653399228283807261842209353791301686930137292978402658408905794681612785290998203311938176597643877487704055627414061908254990524221047)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139194219703964039049309988883826942705205717490858339653466702099687980750286652430304015488377865358475190921310281238731729003098617262252422959137266778419894030068914063479)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296583626653681883563346979211392364932911884452497974684995377096879780821432971188857582957868826899271508118997593264637574272831701049803610133418201354327024047763787105112527851118135159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282841679786301992063490536944110507708602152933854815460322720492263971338842140543316756795073549454385326807156581461138372106647655630722800419964992257106697097877239675892293468352118444462120245385761202899319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824630093147492493758410638058423883051304372158216164728234153919192516944269794361721759564888727115842653836138989547365513763730568716533368024168302567753335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966611927367603101665448032400822427454924563648247259577899575329356438047410666765332328728755039378217543263943495482305326218957652231799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855821341741441040129717973642955139194219703964039049309988883826942705205743348775907024186082527978662068685266275128843696132712301309532424947872990660311425447403995485144754349412488364253516349586802807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 1 1 3677196 sub_11NNNYYYN_part53 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part47 : AttachEnum :=
  (.split 1 sub_11NNNYYYN_part48 sub_11NNNYYYN_part53)

private theorem sub_11NNNYYYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 1 1 3677198 sub_11NNNYYYN_part47 = true := by
  unfold sub_11NNNYYYN_part47
  exact joinAttachSplit sub_11NNNYYYN_part53_ok_lit sub_11NNNYYYN_part48_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part54 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (.pin (.leafWt 132637680 1 1 8 60 none none (readWits 60 (nat_lit 2356520108503291965213635196839330234985168299501454877165837884780413895801999320987100315733051290344462258028974255712188669016877978240501126671765430080619760553262826291863939988439433938416996847131758742485771127953007649894161443952426324278686093284042922530370911317640972914637228171755490436373662258123925143827654160213745279483828604504209927752461921411182843930550767159619539702388467121117753923856502101701950025439146419944682190307226121734674109976025112425858080827716107286860300428413488590041295865245843096578239300204198775181717115151639314381596412608839234498508987639585781906968177142751881084500132221313412042665250838161638151242029046748881493244789956255557382559383185037285872917830368722413392823435836721201665446051506304250131666807429695213897494696099952411462075154839149038041835772836279111333899747463202312469126288499753402326244942613344859543642761534016660925904403170797586433926628506112968774483062624296810012795146303165323637889085303247555904823766219516450223147450688154235706778225394404552994273015389291834539198846457254949644930464)) [] (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 8 .triv (.split 9 .triv (.split 15 (.cover [(2,147456),(2,73728)]) (.split 16 .triv (.split 17 .triv (.split 14 .triv (.split 13 .triv (.split 18 .triv (.split 23 (.cover [(2,37748736),(2,18874368)]) (.split 24 .triv (.split 22 .triv (.split 25 .triv (.split 21 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 21 (pinCover (nat_lit 50001924466279830085233804452557192875429020613808610672858149383292292163500584349309980619963763943139048068303242313301582177396988831357142562650250122649479230337251804791)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551369825075145144026938854099355578836205740464463593554162947981558846945521938549734388202801226187325328177969934135066641098272904653462986593134584946565140257745304385052595051375578357696631)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 115296587977802511287621151177449775314242553346424129444002354255742873758936439164273819518877225224277531479300160382566519592278805126433715259749407259515943787450904937941941415931516290935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 265855831374807551370110227683746455697805856148233471395574016393262023502010756678374953570376171868209746189535873999741927684095393313484534560795536262218142845202159395919140627545452532234085701957530421367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148900070121036351221694166240427574149504670719723192630716149107667835227766170980013560947062851863813122603628213378915190085033747708791166185848702583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085233804452557192875432294582183428531044339574760928316738217859221283459035415685279069504339037006852273693549323712690893616589545027122856601017842140791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179149800414907364157224014051596681410492047578673351612028895672878978349060587179544179923531067775018444564652434858684915459640347675219855253023853904987767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613022041606072658750682630872011088911811529749113286641109288839594851606744409840555371928739187066019388142869771994758882165129547583647237589396537138506594929896133572250394761811518832962386289958082579174523673949955426679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNYYYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 3677198 sub_11NNNYYYN_part54 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part46 : AttachEnum :=
  (.split 0 sub_11NNNYYYN_part47 sub_11NNNYYYN_part54)

private theorem sub_11NNNYYYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 3677199 sub_11NNNYYYN_part46 = true := by
  unfold sub_11NNNYYYN_part46
  exact joinAttachSplit sub_11NNNYYYN_part54_ok_lit sub_11NNNYYYN_part47_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part42 : AttachEnum :=
  (.split 18 sub_11NNNYYYN_part43 sub_11NNNYYYN_part46)

private theorem sub_11NNNYYYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 3939343 sub_11NNNYYYN_part42 = true := by
  unfold sub_11NNNYYYN_part42
  exact joinAttachSplit sub_11NNNYYYN_part46_ok_lit sub_11NNNYYYN_part43_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part40 : AttachEnum :=
  (.split 26 sub_11NNNYYYN_part41 sub_11NNNYYYN_part42)

private theorem sub_11NNNYYYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 71048207 sub_11NNNYYYN_part40 = true := by
  unfold sub_11NNNYYYN_part40
  exact joinAttachSplit sub_11NNNYYYN_part42_ok_lit sub_11NNNYYYN_part41_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part38 : AttachEnum :=
  (.split 13 sub_11NNNYYYN_part39 sub_11NNNYYYN_part40)

private theorem sub_11NNNYYYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 71056399 sub_11NNNYYYN_part38 = true := by
  unfold sub_11NNNYYYN_part38
  exact joinAttachSplit sub_11NNNYYYN_part40_ok_lit sub_11NNNYYYN_part39_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part36 : AttachEnum :=
  (.split 9 sub_11NNNYYYN_part37 sub_11NNNYYYN_part38)

private theorem sub_11NNNYYYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 71056911 sub_11NNNYYYN_part36 = true := by
  unfold sub_11NNNYYYN_part36
  exact joinAttachSplit sub_11NNNYYYN_part38_ok_lit sub_11NNNYYYN_part37_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part34 : AttachEnum :=
  (.split 4 sub_11NNNYYYN_part35 sub_11NNNYYYN_part36)

private theorem sub_11NNNYYYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 71056927 sub_11NNNYYYN_part34 = true := by
  unfold sub_11NNNYYYN_part34
  exact joinAttachSplit sub_11NNNYYYN_part36_ok_lit sub_11NNNYYYN_part35_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part32 : AttachEnum :=
  (.split 25 sub_11NNNYYYN_part33 sub_11NNNYYYN_part34)

private theorem sub_11NNNYYYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 104611359 sub_11NNNYYYN_part32 = true := by
  unfold sub_11NNNYYYN_part32
  exact joinAttachSplit sub_11NNNYYYN_part34_ok_lit sub_11NNNYYYN_part33_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part30 : AttachEnum :=
  (.split 17 sub_11NNNYYYN_part31 sub_11NNNYYYN_part32)

private theorem sub_11NNNYYYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 104742431 sub_11NNNYYYN_part30 = true := by
  unfold sub_11NNNYYYN_part30
  exact joinAttachSplit sub_11NNNYYYN_part32_ok_lit sub_11NNNYYYN_part31_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part28 : AttachEnum :=
  (.split 8 sub_11NNNYYYN_part29 sub_11NNNYYYN_part30)

private theorem sub_11NNNYYYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 104742687 sub_11NNNYYYN_part28 = true := by
  unfold sub_11NNNYYYN_part28
  exact joinAttachSplit sub_11NNNYYYN_part30_ok_lit sub_11NNNYYYN_part29_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part26 : AttachEnum :=
  (.split 14 sub_11NNNYYYN_part27 sub_11NNNYYYN_part28)

private theorem sub_11NNNYYYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 104759071 sub_11NNNYYYN_part26 = true := by
  unfold sub_11NNNYYYN_part26
  exact joinAttachSplit sub_11NNNYYYN_part28_ok_lit sub_11NNNYYYN_part27_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part24 : AttachEnum :=
  (.split 5 sub_11NNNYYYN_part25 sub_11NNNYYYN_part26)

private theorem sub_11NNNYYYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 104759103 sub_11NNNYYYN_part24 = true := by
  unfold sub_11NNNYYYN_part24
  exact joinAttachSplit sub_11NNNYYYN_part26_ok_lit sub_11NNNYYYN_part25_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part22 : AttachEnum :=
  (.split 24 sub_11NNNYYYN_part23 sub_11NNNYYYN_part24)

private theorem sub_11NNNYYYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 121536319 sub_11NNNYYYN_part22 = true := by
  unfold sub_11NNNYYYN_part22
  exact joinAttachSplit sub_11NNNYYYN_part24_ok_lit sub_11NNNYYYN_part23_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part20 : AttachEnum :=
  (.split 22 sub_11NNNYYYN_part21 sub_11NNNYYYN_part22)

private theorem sub_11NNNYYYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 125730623 sub_11NNNYYYN_part20 = true := by
  unfold sub_11NNNYYYN_part20
  exact joinAttachSplit sub_11NNNYYYN_part22_ok_lit sub_11NNNYYYN_part21_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part18 : AttachEnum :=
  (.split 16 sub_11NNNYYYN_part19 sub_11NNNYYYN_part20)

private theorem sub_11NNNYYYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 125796159 sub_11NNNYYYN_part18 = true := by
  unfold sub_11NNNYYYN_part18
  exact joinAttachSplit sub_11NNNYYYN_part20_ok_lit sub_11NNNYYYN_part19_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part16 : AttachEnum :=
  (.split 6 sub_11NNNYYYN_part17 sub_11NNNYYYN_part18)

private theorem sub_11NNNYYYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 125796223 sub_11NNNYYYN_part16 = true := by
  unfold sub_11NNNYYYN_part16
  exact joinAttachSplit sub_11NNNYYYN_part18_ok_lit sub_11NNNYYYN_part17_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part14 : AttachEnum :=
  (.split 23 sub_11NNNYYYN_part15 sub_11NNNYYYN_part16)

private theorem sub_11NNNYYYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 134184831 sub_11NNNYYYN_part14 = true := by
  unfold sub_11NNNYYYN_part14
  exact joinAttachSplit sub_11NNNYYYN_part16_ok_lit sub_11NNNYYYN_part15_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part12 : AttachEnum :=
  (.split 7 sub_11NNNYYYN_part13 sub_11NNNYYYN_part14)

private theorem sub_11NNNYYYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 134184959 sub_11NNNYYYN_part12 = true := by
  unfold sub_11NNNYYYN_part12
  exact joinAttachSplit sub_11NNNYYYN_part14_ok_lit sub_11NNNYYYN_part13_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part10 : AttachEnum :=
  (.split 15 sub_11NNNYYYN_part11 sub_11NNNYYYN_part12)

private theorem sub_11NNNYYYN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 134217727 sub_11NNNYYYN_part10 = true := by
  unfold sub_11NNNYYYN_part10
  exact joinAttachSplit sub_11NNNYYYN_part12_ok_lit sub_11NNNYYYN_part11_ok_lit (by rfl)

private theorem sub_11NNNYYYN_part8_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNYYYN_part8_trie [531471] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531471 8 0 (.pin (.branch (some sub_11NNNYYYN_part8_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNYYYN_part8 : AttachEnum :=
  (.pin (.branch (some sub_11NNNYYYN_part8_trie) [] sub_11NNNYYYN_part10))

private theorem sub_11NNNYYYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531471 8 0 sub_11NNNYYYN_part8 = true := sub_11NNNYYYN_part8_branch sub_11NNNYYYN_part10 sub_11NNNYYYN_part10_ok_lit

private noncomputable def sub_11NNNYYYN_part55 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNYYYN_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531470 7 0 sub_11NNNYYYN_part55 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part7 : AttachEnum :=
  (.split 0 sub_11NNNYYYN_part8 sub_11NNNYYYN_part55)

private theorem sub_11NNNYYYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531470 7 1 sub_11NNNYYYN_part7 = true := by
  unfold sub_11NNNYYYN_part7
  exact joinAttachSplit sub_11NNNYYYN_part55_ok_lit sub_11NNNYYYN_part8_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part56 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531468 6 1 sub_11NNNYYYN_part56 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part6 : AttachEnum :=
  (.split 1 sub_11NNNYYYN_part7 sub_11NNNYYYN_part56)

private theorem sub_11NNNYYYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531468 6 3 sub_11NNNYYYN_part6 = true := by
  unfold sub_11NNNYYYN_part6
  exact joinAttachSplit sub_11NNNYYYN_part56_ok_lit sub_11NNNYYYN_part7_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part57 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part57_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531464 5 3 sub_11NNNYYYN_part57 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part5 : AttachEnum :=
  (.split 2 sub_11NNNYYYN_part6 sub_11NNNYYYN_part57)

private theorem sub_11NNNYYYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531464 5 7 sub_11NNNYYYN_part5 = true := by
  unfold sub_11NNNYYYN_part5
  exact joinAttachSplit sub_11NNNYYYN_part57_ok_lit sub_11NNNYYYN_part6_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part58 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNYYYN_part58_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531456 4 7 sub_11NNNYYYN_part58 = true := by decide +kernel

private noncomputable def sub_11NNNYYYN_part4 : AttachEnum :=
  (.split 3 sub_11NNNYYYN_part5 sub_11NNNYYYN_part58)

private theorem sub_11NNNYYYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531456 4 15 sub_11NNNYYYN_part4 = true := by
  unfold sub_11NNNYYYN_part4
  exact joinAttachSplit sub_11NNNYYYN_part58_ok_lit sub_11NNNYYYN_part5_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN_part2 : AttachEnum :=
  (.split 4 sub_11NNNYYYN_part3 sub_11NNNYYYN_part4)

private theorem sub_11NNNYYYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531456 4 31 sub_11NNNYYYN_part2 = true := by
  unfold sub_11NNNYYYN_part2
  exact joinAttachSplit sub_11NNNYYYN_part4_ok_lit sub_11NNNYYYN_part3_ok_lit (by rfl)

private noncomputable def sub_11NNNYYYN : AttachEnum :=
  (.split 5 sub_11NNNYYYN_part1 sub_11NNNYYYN_part2)

private theorem sub_11NNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531456 4 63 sub_11NNNYYYN = true := by
  unfold sub_11NNNYYYN
  exact joinAttachSplit sub_11NNNYYYN_part2_ok_lit sub_11NNNYYYN_part1_ok_lit (by rfl)

private noncomputable def sub_11NNNYYY : AttachEnum :=
  (.split 9 sub_11NNNYYYY sub_11NNNYYYN)

private theorem sub_11NNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 531456 4 575 sub_11NNNYYY = true := by
  unfold sub_11NNNYYY
  exact joinPieces sub_11NNNYYYN_ok_lit sub_11NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNYYN : AttachEnum :=
  (.split 9 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 548249948107571437010272669064598298231106961495)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 13 (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 11032049029578830471774367763308209893476585319503729780219633620240599165781841670437291228954637656082291284733003595497309477381529994359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 26 (.split 0 (.split 1 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979666024338582468890414999600093332916021892297671453601362828728340010383521888088868948729215364749735536023523384551202102558978750506420448904019584210765431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50208556545618358194885617648374711226770675349728126855126373492048277853522773971028796767494066886988093013840391019706911469526132490172344005967151101190130313140485883511))) (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128738122159374695853303665621412829978570619645115783950692364548783505364249674133064725730162038164955804750595016702312006562489273637814847680492592105335)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526512577060529213236025968029432422344278179381260398761615060812473773447631764563943171309766606470289179847516399767517403599452073679140400852502997958556988904784657737961189285516955906191312159847643482487)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660218906553157587033856230218848781385590694449124813462891397880663215425555073139536577085091534190306158326098102135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115202744036219688188975244706180803173306847716097875932246195389878774115245374429989973857359605248074966313610156188490984764636509400633230686521275884913687164554151884100278397027452323703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660218906553157587033856230218848781264229674747619293295732543350947509265467790641134899198146056365590966909361391479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115500741454707232324730464480863150137814491596998439480986764768272321102483926094354447898647704567243447915738372350868563891203940383527345357502746109398189281503291837271674944511620089719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50084891344881354227940274955694349854465076484371412651944644057533271069405934092333030506494081100530369245430077494571611275995165916024565611114156073432334292298928031351))) (.split 21 (pinCover (nat_lit 21684877235558536461957680689907688994462759117880011185923772236565744863593989237984163453479548035855094160432100827920904067001748509281138186019205023095)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 50208556545618358194903266913724893108317046959937778402030397083107096234109538921456724157898471820769499991856983283218393969315397875243467858430964096332156995035778844279)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626338944751729674817548080375796592244113228083975003288976170338147511928079321031422846331638434552291763475604553108497597028035158085190412797594042435191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609965646851547373061322845909081305275789987711915176236173832780410502256288515731767331398574123641750145742938706066605175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50208556545618358194903266913724893108317046959937778402030397083107096234109607274084836046904394980860699211519547010766947584055593118068532361116184856729223336680558757495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173686884050815547521735421848892643928862559468678473472959999206048833149974974297192672486515384275034483811379135780885776903794199751128859225193442313242231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178060199034768234941777970099039855854107596696267471294351404219797618076161276058830054762566643149879104787738834820729413201147912697720503422240818807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200769947820367821277242990768782213020090851056117605821155586691159282266769753762179895272770366664335504549235517020221340601116985885896651672709616223202290402191845331502967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183607483289932690983364027581527495729255076928746002335435195741864143900177455698673186718203188220414309124165987271799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50457943727129812432437765176646313112643442440047934407110221267386422844458241966921488432355791958289777053639714507978137941233621757959482744506998169158932794796063917687))) (.split 20 (pinCover (nat_lit 115492639186692952768881561927562022824246384269832113556715305233698774004598678407795003751988752128209068163924398854752636344679883064430104422468893127371128598114421227922156008847605565303)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952768881561927562022824246384269832113556715305233698774004598678407795003751988752128209068163924398854752636344679883064430104422468893127371128598114421227922156008847605565303)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266307894684275469447007741415808657679529318377446231925426986267540957037350980053382390044081500982758082208233109624156442960808430407982459253744087058122125268081085604453164617801664586398121819337100691575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 50086948124918800520235270381039138616404131221947892503102472921675994685964831138670926129782690478147082215414194903740746530545541162610686024122461427345493802242050950775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 265649725713997472327956870966968984472992746553861742021400188815390337372866629820672998120691143609997833585620836917054434823545064760774118244394986610234258113383925309099615599262931241081573071551776688247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 50086948124918800520235270381039138616404131221947892503102472921675994686244606985172700424597746510298487282106446681489154518384411315413907227651815162432659108037593728631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115497094763094262524445956715985510412765925189893723962579260944579671093548934397259390478499981051766076142233482680392836588458805926673091842203750338994656360797938245791818683781493098359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50086948124918800523790851784104910710794515810610116177732928470633676557083297621656059482186190851926123209668905492792884085220307422127893479928069271316505324359247791735))) (.split 21 (pinCover (nat_lit 21684878053918675431888968512939369498694495979888007400551819501265219313486759591311285826816253431983799808605952550298296593945427844154016712668643132791)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496152904395764001622171495531892318744022124442562827522435060833950160637608337360881866629504829271743082570203930140897963174513162730866415097105221495)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1640714828064109233343835223915648762274569896939522558140481155783242704115512524509883016233915739345847601611622590927964782866867570898966831977490141414897188070782375547917509939811081336703124613120273299705703026563246883415879080618982705783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148900057334159154231379469429446030470433969549493975827462378070414300448572307847570801013221117786293621005926254943259889675575785594561834551936943735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830085394698147717091726368447590376919109709535257913504150736724513047053183956491373625291853865857291157380695057896733637563828492088101265859091064189683319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496222193827523232894733478826104805682912624271341154134587839234388800895225428221366415557423139718038309120314641608900631361735260239260467851306600311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831502986893720920931169347334480772496222193827523232894733478826104805682912624271341154134587839234388801016612414808177070303775013132394500405459032586304827345862867235215192566855501687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831507338042550324989339586787272835194028433897820733039763061429791730441271903910515162172998665366574226700018886836059360915163534535410535656531648637715533485477853023913280679306463095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))

private theorem sub_11NNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 530432 3 639 sub_11NNNYYN = true := by decide +kernel

private noncomputable def sub_11NNNYY : AttachEnum :=
  (.split 10 sub_11NNNYYY sub_11NNNYYN)

private theorem sub_11NNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 530432 3 1663 sub_11NNNYY = true := by
  unfold sub_11NNNYY
  exact joinPieces sub_11NNNYYN_ok_lit sub_11NNNYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNYN : AttachEnum :=
  (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160177519705582340280982469576198170546272237315424359)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 17 (.done 7 .triv) (.split 14 (.done 7 (.cover [(1,16850944),(1,4231168),(1,33554432)])) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 13 (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4784388609934387584857819756146739287753460643927154366592637742832850015811679241929897237499396373648778173233858937719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 26 (.split 0 (.split 1 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173752833702512546474462707307444417125641506147272370082434189959563171696446714774735854037380711601231354146034918707171649502442201255314807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50208556545618358194885617648374711226770675349728126855126363490037549654717546622283930344427334146438974317106005488194878859589602212460997582498281253660433130855605601911))) (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128738122159374695853303665621412829978570629798635691249123226013755874920300546023119608536870768150166666122997196833001899225516136926640155022141968025463)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526512577060529213236025968029432422344278179381260398761615060812473773447631764563943171309766606470289179847516386886018925923831803219856360233915608581760984235974218275232909006582358420366676776619193534839)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354580736871181337746928743654496951939860772984348261026520709785460734573647159058988624941442331566674457247676944846004425647429003376788855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464786047819330226442356101368049238304890288094591818273332869486583461212623028992042628328155449207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907787772901128753220673553616807679101458889447279660229060073064885464717695191218337315101564802502100004462528561808881667647921331027562225009345190898308558737311607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (pinCover (nat_lit 115500741454707232324730464480863150137814491596998439480986764773817745116218560477679576470716976856821467599608248100522485538801617156180509598492600866306068090943971529160970700850598184823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50084891344881354227940274955694349854465076484371412651944644057533271069405934092333030506494081100530369245430077494571611275995165916024565611114156073432334292298928031351))) (.split 21 (pinCover (nat_lit 21684877235558536461957680689907688994462599790348636746899960821028141688406126595199479198162965354793257514532529581192389077968782224876589934195109266807)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 1640714774719179803699422918409377064987658714489327982338305643928445306319389728872674732445671208699764555897327008784480901375841329886729157592536557890128713372656644659114646370302528725769368223056667169662102842039667954926755991817973467767)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462027457207440322124019881241169853508932902744274070873797792534634939793650219737519094692132520380684851211703938874323505794078038099319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684877235558536462275630760077444193883663571065401565735449313252635217650711271297196517583147253813857332497760961975206026988167329857565240442982761847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 613021787099619282833348986728402512751069167756697812653636846794734706229467253530529935269675184468560724542899909253777356516091432422066504405890241178981747749080571911011830193019746233629051708117397521374653323593025390967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173686884050815547521735421848892643928862559626288903166142676528742980490569547692144526308925386335280264761547317446581993862718472266648844220700211657311863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775964817362917764050314348877195603504751838603626061321309634989865674959727120206316969674492251514792818033722097235550451642596492115576439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492356434320200769947820367821277242990768782213020090851056117605821155586701312802174068184623644867642326417536225559432042225750206551462489388066027341565372643086491115709533494707423095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 1640714828064109233343835223915648762274755484040163777726873076395212423994454762770569803643995352726908565517604977710994452020335748687878996684381361848446745893528072665123860347512474322606475961079234118175412730856424413305762359587769485943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21668119956362324217301799461301081628841746138554675195758859158189902093150524059091721820190115651269132953154448723726802838032416274308113930907232044407))) (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019539766341493430397526086191078701864080867450585594529875273778056773217958998386392566922878127298029958154856830145274465683468718245751)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614064197256153239966477794288260244771029512264645597747243869452804029295261892766857259881311276911859817051075482723333588329345450533259258989625031709433449699019689302678019329596254565117734801428441153820974676297969109367)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952761546328758610575366985305209334403019540129766400917589213148182569167417311534372286152934230442625351145108834357946746431432665098688237976616584931220271235101196824938359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266307894684275469447502511838412156833232599386513621310522581755737344300592514324863447029119269147460298461990437620173491559772420462023868727223705882732202356708343366402597166988934234432996212340785481847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266307242701693420685103111025892093268919779662568062545932248299983483006279370880998105820930116558922546503904329424765816002624025633151724325698933224100445911915147675889114789386912730627417968221914663031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115492639186692952769499891705408769105607376820466328403822457663753593614057284380540486988984157060508722131401643919331492739382743275149668927018578542747270169114893851809833907927675635575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115497094763094262517112653928814359173905679683781885450528398501277160377139679961355619210409330401771105045126883737264760825655340254729926834405234950933457585716536115925168216350688085879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50086948124918800523790851784104910710794515810610116177216593655896254429355279330626081642402795030109192099436502382682338006581507385720411646911747563760789107069165831799))) (.split 21 (pinCover (nat_lit 21684878053918675431888968512939369498694338369458314217874496807117878718913364639457463416918679511522036758741314935658922930124213854739356429472736806263)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571493559125037305241013075463868760648188505436478496256975222529384417021118426268210956925166018316256238733341753941879531420036207084919)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 9404316758456746183526787512285197411244986154999144604631280093182826355801965341940428616256862807077161987151310665014882192061577036919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148002432253400134077234940252294703891288079257499497693387413364452380048751768908230122541872003047970881724070370164000907424805193590896656663548659319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908115703946571493559125037305241013244290787559133853080975742032463622239082875271797718944099310619619174187251537133293714118658753236041193010365815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148002432253400134077234940252294703891288079257499497693387413364452379927361077031102979750174873997626714722222817551235910568947246741617848426107897463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001924466279830089148002432253400134077234940252294703891288079257499497693387413364452380048748063617913634496526747323116123734792458030971091626775737608099801884764014199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 50001926353289835548203755009880678074660870682609670973668634533812494456170184369955175945482156218128678794761819012257947865338151218029152387223531973804402215536919185015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,512)])))

private theorem sub_11NNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 528384 2 1791 sub_11NNNYN = true := by decide +kernel

private noncomputable def sub_11NNNY : AttachEnum :=
  (.split 11 sub_11NNNYY sub_11NNNYN)

private theorem sub_11NNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 528384 2 3839 sub_11NNNY = true := by
  unfold sub_11NNNY
  exact joinPieces sub_11NNNYN_ok_lit sub_11NNNYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYY : AttachEnum :=
  (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4490281094410140813808315083364684394908394991911015)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.skipNonCanon true 12)) (.skipNonCanon true 12))

private theorem sub_11NNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 528128 5 15 sub_11NNNNYYYY = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527888 5 14 sub_11NNNNYYYNY = true := by decide +kernel

private def sub_11NNNNYYYNNYYYY_trie : Trie := ⟨12242797397195213292103130719199483194877066591268709952280581950947127213280472766118140501969423861831578873660116890985282217166607425736382191785964308726510715560025788442522489818190239430314680506308687535720136164756123535007048636609579672708609567160418953297579216531068899727121009462774792068474629926929540508801832721269001967766401528802113258309669663824115897493206178509490209951809500696235529372617178327549495634301337538775554756815578550854870327082695684868556681404616896225837433328⟩

private noncomputable def sub_11NNNNYYYNNYYYY_part3 : AttachEnum :=
  (.done 7 (.cover [(1,524288),(1,33554504),(1,1179680)]))

private theorem sub_11NNNNYYYNNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 16 1 35258472 sub_11NNNNYYYNNYYYY_part3 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 32 1 17367240 sub_11NNNNYYYNNYYYY_part5 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 64 1 8946048 sub_11NNNNYYYNNYYYY_part7 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 128 1 4997888 sub_11NNNNYYYNNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 256 1 3015168 sub_11NNNNYYYNNYYYY_part11 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part13 : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,33587200),(1,16846848)]))

private theorem sub_11NNNNYYYNNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 16384 1 58830848 sub_11NNNNYYYNNYYYY_part13 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 32768 1 29564928 sub_11NNNNYYYNNYYYY_part15 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 65536 1 12976640 sub_11NNNNYYYNNYYYY_part17 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 8388608 1 56623104 sub_11NNNNYYYNNYYYY_part19 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 4194304 1 19924992 sub_11NNNNYYYNNYYYY_part21 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 16777216 1 100671488 sub_11NNNNYYYNNYYYY_part23 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part25 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 13 (.split 19 (.split 26 (pinCover (nat_lit 4785186493326353418140329832835729605939620246852352097279689350436015910885746195566428102536119287110226678704430449527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNNYYYNNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 33554432 1 67647491 sub_11NNNNYYYNNYYYY_part25 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part27 : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 12 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895593401991497826389890189928527089488399697924569576840264786236423380670326148287250196823749008830639417353857911936321030164717309592951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_11NNNNYYYNNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 8192 1 68687875 sub_11NNNNYYYNNYYYY_part27 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part30 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 612524376399075372842106520429611663310201885581950028691473749924116525102430139611089935609284110725342991380097345025800578915708513367618786209131969791058365018394463720657333772608231275372069840116528512466448458305787398519)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630396461158979826480531195861548821344988685412404123917706986928500231816034909518552216146057169107162814809199732206012553016608492759508667729019261750937463))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861101346440228255385383767668026867576396376677660835091686793272728890660527958480747435178154325688978477972229233002600617561143537694368997490608598121006927349682276727)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290657934691587220108695759277200918246526698036766001290721306845652831159595762514540526698967541669889410529019103095))) (.split 19 (pinCover (nat_lit 116913937600668979219363650298147526005776356877919879697169276171983845687448459217738598740091279895675380132152277051398872722105071239155320637532282202395578617235176150767690249147340818295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164021178533751975553062204703269450249071234443054104368465061285442908478677264527531337358829508665035042476768954231)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228643235249045449903739749957980671842343689759634446803481320978227552319437682140594112747012081843486323989119625743065272840860551744258168080325216119))) (.split 19 (pinCover (nat_lit 116913946303303786800493734025489061463413163754070311104057819301621000838009922354159243071034758769592909858069648073543122450728888321573931999125128455491222893701037831573966804407290955639)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164021178533751975553062204703269450249071234443054104368465061285442908478677264527531337358829508665035042476768954231)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 268927688775362285268326880995609497933485396164938950610564930104956232433864869920254564374816421897708371982854118176133284686835544356823575267984075467118212200759878282623002038396920833754888614339998255223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21881752897088219713660827200205550134059198771883158517192129564595290078084848983786975645420754485674024494683794344260333425011941027264538818838348760439))) (.split 19 (pinCover (nat_lit 612522850256747863582038426608876570945212873327966120553939037713156818314899346228105460403489085002623035474413917374601523380039977949355818355351102460896049552378762760968454591375127735120532916276940221972194446321036298615)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541914547308704642258253922722251664875914297398621519076777117814497371266436001993361853254363214647893596811293129278319111569090399680854876266330328735483767)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461316432585519001998631261513730116488468837407734620412831556023748251829482575833134419719901506132586546206257252215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21774490433648287146368987758921775536407582762187183536903097146683224742349206556927093941227247188769718685617437146302040133404765303397843785460740523383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290657934691587220108704303094974299401454723396872518099224657027023285614249107327494052845602842220745811001851578231))) (.split 19 (pinCover (nat_lit 115203031071689214254977960654452065510731880274911394018728677459824563494075661856764965968819813279229607759337283152521354801453081258242091570013694789072962893475095222051762366990922024823)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164021178533751975553143230230245412306694830194820650717611969521046162003205027582192557959122351324759020226589296503)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631199821317346802268432079011010173770299656455702652630728707646454671514965081393015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137421513651889050297127596459288113504335338901661218278697602015150346503433229536516940729531041655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115202744036219688188973278000274005156007281805275176589317300181814158359581026430573359356213151234476995425199813013316452236544628829581152998243134671951605402495365089287768224446550181751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 268270171787666336911180640936686389137558121526322951684630434916573593193972240688138796191616211808508732040754092373756497516362619755743576143755765491006691321091012389239385942148198839515012296562748491895))) (.split 19 (pinCover (nat_lit 618588900197147168604309859231911186165366757914294889344632455696624365522004568840329942661653285524053071671399379308258291230057293216174890754666115045275252837591836310511772531916528644452884965667838191134169942723105130871)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164021332450187222801851486423135284089475593314927858522171336064774563309587906518244578864695329846317266860146493303)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631199821317346802268432079011010173770299656455702611092353839367833643270994716067703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137421513651889050297127596459288113504335338901661218278697602015108808128564950915488696759165716343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21775277672901139364156551184375501398372105868143034970898795053532196478719244454200799285259716672515193516208911191743244818897402001489476477863846217079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266955137812274440196888160818840171536763689308803179288770812291852603243042770462388987856097037401058793533305704212843175682717521491095861804903639068428064750726397926671377407331649533659642143708477982839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNNYYYNNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 131073 2 790030 sub_11NNNNYYYNNYYYY_part30 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part31 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49963282924181796553341724199027839928565695000911257949051399526739109531590805436627146063310263165561255556201545309885217436801505058989223729827749227988798800531630917239))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416315959717812179371101515207961716795307208903557827955837450855666914185772556126706536408863217522302393666754602330850299886308428151)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549571684308494502162723140687483350683665880073830660512543725403512813634536360862133639943057397288456369144569598290635267651365731606676013434128804415095)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796553341883736861593421437157582224533753157541374456797904887653472266358285473151611192699661270124728318810857226918214375727129960636450655963697904004171383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796553341883736861593421460010409376494086542229646976304848509819051271106738108960286237016313644841018667076264156079419696904896841143475429238853548582700663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49963160299887071296735508558533471791767146899731821450343328420452094927769056384490179185820755790827859894697757522193316913106596619369947574880092926113486032432000140919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796553341883736861593421437157582224533753157541374456797904887662016084131666628079636552806178078628078500181311681571559188680656107271751206820098376836646519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49965215222427386626432523227194204580574884562954488285530127719073397703205902516642015303137715535821647092305495796684347716724740327887624705316098209088852180213328578167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNNYYYNNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 131072 1 790030 sub_11NNNNYYYNNYYYY_part31 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part29 : AttachEnum :=
  (.split 0 sub_11NNNNYYYNNYYYY_part30 sub_11NNNNYYYNNYYYY_part31)

private theorem sub_11NNNNYYYNNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 131072 1 790031 sub_11NNNNYYYNNYYYY_part29 = true := by
  unfold sub_11NNNNYYYNNYYYY_part29
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part31_ok_lit sub_11NNNNYYYNNYYYY_part30_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part34 : AttachEnum :=
  (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 50011463244962362204933407935964860964554261729082583127615140570663400004593611237655423321293061487460813679806347492535260343154038498688562518218528679779370608078835877495)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58668027296523731115419000062863029010223001915996376870613678216803434505580793838121961018647094793339136161426749160350944378122578423116710696850794207458435161422527727223))) (.split 20 (pinCover (nat_lit 58656433683951979666025292685437936250522950039576543667543991933580143878320209725378327442315252731939691767358165014027059057200194640746290180247317281712692193938038261367)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135279260606047418012765743534790189116798370331907324457041172282502033474539867192488821727190009531381857068372268742413099881427553112749845541067779287131742365687051314774906526369365100407))) (.split 20 (pinCover (nat_lit 115888887981148922102395962328070567205175543535642425385855092016837293679894570597057278878041840087082038090206764095618966857583870196317022704676701010973876265595811674350445048140478613367)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58668147974636486955271237922952457986597586804302143969457518843625732683720484280315149218272689684845068737854183210191757138981766887626299887493069474060088574998430746231)) (.done 7 .triv)) (.done 7 .triv)))) (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50011463244962362204498612345750791732172497099689952463008673971407304069707333047491793208833768209724918193789853032657600169800675783875202592157388213633379567197171680887))) (.split 20 (pinCover (nat_lit 58656433683951979666352155569152312898444791124505112133956395314980145482192464238532877698125679735821828891881755971565973553524436145977528294793346072532838132527718008439)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266564065209185171926126086489686914911902862492373399248772851631445345459611440679716815180471162579178336177369865048959192978813226033092810916466447809585617554247560125157874231263461460774866291154572478583)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 311933582631579298604586279128053823067006267871185446029735056578408327587774960600060871267360965822565248360567414780547429093089402202709770090359388079649595443018884076753306860920507770544853558171969587319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21689014839746859326987841572393100038840103740191129743494313665848638487938790387030289755270200180274361966991857397711961862047184068270967543015278839159))) (.split 20 (pinCover (nat_lit 58656433683951979666352155569152312898444791124505112133956395314980145482192464238532877698125679735821828891881755971565973553524436145977528294793346072532838132527718008439)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979666025292685437936252015902697140023615325315652088150971765179035224353512383741022978353494409729235913724008525815342031075649706812388780218471363080554103)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115006810238502994569092075586570790820530751610354934440592074683573712049821094214848186362186545772810147835665473330787751793942543686416066843167549568880784352725242712896952652660989101943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979666352155569152312898444791124505112133956395314980145482192464238532877698125679735821828891881755971565973553524436145977528294793346072532838132527718008439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50011463244962362204933512566874289247791306779470877158939023098270678544762741392416478042284682759482133045590452776742957895719482456631288464058058322399801992257643677303))) (.split 20 (pinCover (nat_lit 25438173132157062612148520751072066094128473138701266893879464736314677363655593806593256775746386708873085242036401337903019305279043145890508537785622005111)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266564065209185171926126086489686914911779214743823686962505670977767805998013171360438215557834125002645635443605242128438434436510977161318574467049197040675276919536894385818326752114581165712401114110469671031)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115888887981148922102395962328070567208714366841151846263731394507914233515239774256744967007697978127519784473604108380311445707630337745195572350816248430416849518474061691183358137666908784503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979666352155569152312898444791124505112133956395314980145482192464238532877698125679735821828891881755971565973553524436145977528294793346072532838132527718008439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979666352155569152312898444791124505112133956395314980145482192464238532877698125679735821828891881755971565973553524436145977528294793346072532838132527718008439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265906548221489223568975390922347121943196004529881487788342103404074634482713969488873132123734687678294461523707903025361500653758159229878854983542620238881972147457591802433422118138991418461133583695301773431))) (.split 20 (pinCover (nat_lit 25438173132157062612148884175979553285815377519762039264424059960968731168957957920055263517899249855247771023809254747363519946438885159250560670675989824887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266564065209185171926126086489686914911779214743823686962505670977767805998013171360438215557834125002645635443920620205450888713247726980606897800538194511109722288483124999850198299709185489414673199516313847927)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012439191607299163904475514220448236041275499121637130950471974927178407190134630371975037734946239469130946007238105785909424971831455778237413204913051073592846318649766360804659274574203690748023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25438173132157062613641473408635546041909796857209273987315685042217558491373248196440797348767708455022644081775777426206223898148674295177602975223278339447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25438173132157062613641473408635546041909796857209273987315685042217558491373248196440797348767708455022644081775777426206223898148674295177602975223278339447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25438173132157062612204512984478187535756306987755922172684458284392922430570449170841882196158080580673658451788213942730010820905863826523393661377670284663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNNYYYNNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 67108865 2 1842182 sub_11NNNNYYYNNYYYY_part34 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part35 : AttachEnum :=
  (.split 1 (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 612546562937156344788906543453519542874336182919588659489129047435097355221313216127593822488213644989883683443928283724391212148614941197541560991373280156957070942906728996740714597815460728937111153060066977258405222652683815287))) (.split 20 (pinCover (nat_lit 50581486303572091147299187845138940906308269171606794782039703898504781940457816089539736835719256950705604178224535511262547897423549893893853613990025243499188105503113021047)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481402699004954923635256221200986957060296398672407698454478448825005078805009585420172963724730868087425094416424845905521954088046846967224879845474374452855)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115777508972922629528899543108751667711533379043194024559472588265535405025115235510477817362490377847899492634067292135436478699907470871267263853617412409224571825962996438167251596327847790455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50702976263074696285738151995253019277551413740841988476402066068454030940197617898523624102414507555186401709722112483443513507343823242736287051876528793638570062769962681975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50702976263074696285738151995253019277551413740841988476402066068454030940197617898523624102414507555186401709722112483443513507343823242736287051876528793638570062769962681975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21988910806362619561542830947041408598426835986938650500769016849603436692866076525815451543460970537814053901154693293446459401626512769901387260118633088375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 12 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21988910806362619560105870522884050092273346117485298686137790091778800632184634847650531872858508854351910404259065472285433180392022621530498498877280224631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNNYYYNNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 67108864 1 1842182 sub_11NNNNYYYNNYYYY_part35 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part33 : AttachEnum :=
  (.split 0 sub_11NNNNYYYNNYYYY_part34 sub_11NNNNYYYNNYYYY_part35)

private theorem sub_11NNNNYYYNNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 67108864 1 1842183 sub_11NNNNYYYNNYYYY_part33 = true := by
  unfold sub_11NNNNYYYNNYYYY_part33
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part35_ok_lit sub_11NNNNYYYNNYYYY_part34_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part37 : AttachEnum :=
  (.split 18 (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265639441978151740433002867318777437303410981923544094899906621938921665201227624151234967910115202061876027493404812922214034199656583357856515764232652364342278388527881880115851498137831605186693722868471171191))) (.split 20 (pinCover (nat_lit 266296958965847688791860309780755970888093157146913707990674003572690148835842954226584737118289250595285960462632190834355317344399316261586110177546179902813719707119874174394773342365689346268126064048388376695)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688808773331413175424864090702388325561622080320296569817859755278649575716508807774679656791264468113730707920829522783628200501568335293842501486770058440174815010883404663332228266226715878164599)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688808773331413175424864090702388325561622080320296569817859755278649575716508807774679656791264747671646170581140765943659831294701765162476111502938205752750524120425252960767392135912752122366071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688791860309780755970888093157146913707990674003572690148835842954226584737118289250595285960462632190834355317344277955241884604657379021048284004000959786891896371664478743868443410872631651666039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115500741454707232324730464480863150137814491596998439480986764768272321102483915940834540600216838698883741612576969273420300494725177267155110259618146683586388305287130576832889967634738775927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266307242701693420685103111025892093269043446661600990535417255876899070538064156849228920215165675461179755341198760686330113209080857724532665925635463367795405695076804496264461382673305203598137500970578544759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 50084891344881354227940274955694349854465076484371412651944644057533271069405934092333030506494081100530369245381123734082488880922575969915806081706363077855050269134231242359))) (.split 21 (pinCover (nat_lit 50001922579269824626178051056569775966608653399228283807241333465426795895805819951052109463522093283368283151648118031011335345779366216202567418967497483670519436045133022839)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 9404316403549609966322842232666723467584159204293499192848796738795607176110571466730087924415913676356689806234128394165313396001165476983)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 49878257378532820655890760823126780769195994347825604667927184292866019857780184788276532050208148977925720418545449919865574147904758050769400581474469127456804168390117885559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557254664991313850842539807559722877213394276846766188035195141432106221668104541415626654441460581257626772922084617171960951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173691012765334185811871024303049554250395430414313004885821675332293562944985050265100020346929880666625207565126810240922132779648027405142590306739789218514551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170069309347991057859898343755338933029039457638379816828998698107545018689685442867818911959782327700411493612243298035380244493974884270739285842794251639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 10916141304991693472625623056410472200325760114292347424622207742655724846793525348144272676343573691575127448445301840504440728174881604727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNNYYYNNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 4096 1 3935239 sub_11NNNNYYYNNYYYY_part37 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502640456064947920630250980657455526805584809441614973652512475185915627445323582390134488030945633974522264362042366683511872541832138907438217186449210758701501137359338638018235060842995452023)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502641012995001668579559982612065389462088682159774497509105842131994663163542308112112950905009311365736407089804034238406031588950697812400841587460668649373328721287694497364181719379574065271))) (.split 20 (pinCover (nat_lit 133827043127328207336418312536822483615519573767273771066126193479439034534671031211828622204036321578950203802495552646105552060899134824115088301975626974743586720244683201496772764939885545335)) (.done 7 .triv)))) (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502641012995001668579559859987770664205913026123637760554337761105409962360669828705346488345063217573870970173650603272995697165066269319697657329703235843471866219583060307845788712022281619575))) (.split 20 (pinCover (nat_lit 58038228358384215111774157496805810039178707922161491668210080037522175255844262796020113543315374380759421656047727842304724632330007642648884904990958351450503345316275750519)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268927688775362285286950893051248491014668758275071451359629279512074073745469034705185985475447417512790591997099930909546860723309310371554253613036618627427269382150714807085250111462984264458306413368421976183)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502641012995001668579559982612065389462088628979963801258894781660467627665226876052572659653087893794104178854879766467043561913736095355379259809435771755104801320819319885416453028707917957239))) (.split 20 (pinCover (nat_lit 266297620824578491858365932815556055831207956241720177189219582336928499053044823139876006150092877396255154781806542922258768527539504194552621192960548322672203916902113447157875866205108006070444727495716505719)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 114632725994484356728755786400505914652807722421559758769779064350470086289092961194767960374153086981693004912300944797342633576976941830035869734926310913922409559061149194921861598796966856567)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 615556638298111270723223692870411867448379328120712299332177152387656247638608004390019896143445698943855924221567844050310278219640973719455426165520720873063604779576470943724540690435750889963015366360509849575751992247966501239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265639441978151740453048120274054737472024322445213421821360380962471946015577195588563824440768294003649359292190418446740813803185872888488922752503944619610490961856168497174411293047351869071547201890644199543))) (.split 20 (pinCover (nat_lit 116913937600668979218497873185362867874940712122069391022530439429262565586076661289648544541421898670610673567737112957866064023620201020509832232822032990890322199991711086328822964992351471479)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620103505004337608327745651393643933240133795913394231461901955984095486385711606038971104430756145978923575694695817659062800498311859244483350622022476886835648020732750489461351937322237275711855132521188830343028309596907309431)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 620103505004337608327745651393643933240133795913394231469598320028094874111495436847259612208438624472203728166744734035012274123012459782105000199169971125242399636292673001217511949895520901555648112649317716434735513489499031927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 614038981206265812526512577060529213236025968029432422336581690914698704863505091064116653635816640909945323379166985199148066104297756943510756525659101436549380503293333262948070436361917335561604897702118886856352278273985677687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502641012995001668579559982612065389462088682159774497509105865195061178860480310085362134607179556550020000065846306506455183141370736139594774033967778623606339335387787274319092192786618845303))) (.split 20 (pinCover (nat_lit 58038228358384215111774210676616506290766057026640724998567503675978200205157884571750806846015445249928464903335095872618277818484454772970202878140542629731658969762330904183)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207336418312536822483615519573767273771066126219337356601905390411640119303522434944756202765125632929462791374465290700253550338546966875201225971044703800240489471634393712887671)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774157496805810039178707922161491668210072611167491755712931816999241036863284848578379154895813674502145832863399718720829515295474783935758256039136396919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215111774210676616506290769330995015542856753693867446836358394907245689806978499403329010508240608601589524653194453119440260699265870510497993772846255878243959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 620103505004337608327745651393643933240133795913394231469598320028094874111495436847259612208438624472203728166744734035012274123012459782105000199169973006411536894097582245872694180883836377141063051708324904341344454546945018231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265640103836882543502641012995001668579559982612065389462088682159774497509105865195061178860480310085362134607179556550020000065846306506455183141370736139594774033967734022115942274141504202882546896064143755383))) (.split 20 (pinCover (nat_lit 115773336148894071764197856423013380713283904709341319469950695042290012627874635870722632334825262311575094021718470109117633585576347359333477353291106355943248446967112723579814408910765361015)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265640103836882543502360104052901384169136057144994794982945864616410908334404581354521700239222284205605479363751818229379527540712990097795933060570530385695584386992498370441464324587093088350219355011068004471)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 266955137812274440198313397112327221658532361206505220998336954570257577072779080829692490927738614129370678103243460937047061633814453792008762286626307450671681101320660678812094749728333743896960465008246982775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 116058488687496500523267468133767738163253259130990775601906564269053250993912235290333078686359215173351207932512808825104851174680021759244641673313295628333182882268323275160522967973909038967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115206929718036776060245856357566501925432927017350792211113308837941825602544999188688175366149526696398433173165636423999888598487214367100023069505288473444886948157999187481449658399421695863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 115773336148894071764197856423013380713283867640750021458562877978864500505960809917495694393451699210025622231324198940898859252437241173611399224435723171359052860571172699405187712031758813047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNNYYYNNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 262145 2 1576462 sub_11NNNNYYYNNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part41 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268937962635059262876372624612707020785202159418491238795371923773179487968378909797292889686709814636848857207861501714130266459549468481009190626604244194191456155547466111623343538299002956368037669222899320951))) (.split 20 (pinCover (nat_lit 49963282924181796549627822037815233805877092441439412586269327696454358717499915895602903440119611784195933235730111822272896892635533606068024112940274894798507840612568467063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 612548066306635290978383284358408443458561296620267228533736911930873680655890417499419759602352102108188400442718302184746910757256871773444867343649739623304822833419452529146363651409913570270735106034121294726907163653479401847)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796549627822037815233805877092441439412586269327696454358717500531660615602514979300342878027669120740388530800290453554426071114173161590407175460206594247165559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796549627768858004537555666008906845861391015913364367368510053424391049977859430633290291408053799423135440531790620268529812942412300394254639339042226221155959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 1426420049770511889680346760394842098350500893232078184133095478570779439336266846739641807622231232178520001998865782036673720716826437903733137313564350103980681374282390403340705118648952697279430161690593894420824694508059568452412072412529560183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 49963282924181796549627822037815233805877092441439412586269327696454358717500531660615602514979302224047164926925649633185982521441869901656529112220597595082069147651693151863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 1412494301708257209080014254218571798816405194118191913070244312729227272251458236816532868337638850923512714119590954667740989671921339956513546083359001770141884970378165150489809895986226116648190517899429590524118075934522022208492183778272283255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNNYYYNNYYYY_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 262144 1 1576462 sub_11NNNNYYYNNYYYY_part41 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part39 : AttachEnum :=
  (.split 0 sub_11NNNNYYYNNYYYY_part40 sub_11NNNNYYYNNYYYY_part41)

private theorem sub_11NNNNYYYNNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 262144 1 1576463 sub_11NNNNYYYNNYYYY_part39 = true := by
  unfold sub_11NNNNYYYNNYYYY_part39
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part41_ok_lit sub_11NNNNYYYNNYYYY_part40_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part44 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 .skipTie (.split 21 .skipTie (pinCover (nat_lit 1419376971194782262226518840907497733392454624211635629801567805292408921715786250946552756455611933177426715359224441424838268915234409771719292240569264719537952096714844553474633215086653055141347426322909731247081779522460616544155364416068520567)))) (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1422872931145780744717896183097696549217231504595531368724499133989060178738811529594389208857326935000619455428720930788280983313922986518924036172044177327062465027943898708380313387353515687592781099454623592223496150036689900896555154301217999479))) (.split 21 (pinCover (nat_lit 50456011428884222359363882965509914201266992323951241481373251520218060234364263246417566329760935209225380393026860790141869384125716764018355317704373777257100217528006739575)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 49961350625936206476373873803575188298570361991993483278838202082263028554304557028295481761217657809944579507493493800519091157438220338485668640560889280064902833682088265335))) (.split 21 (pinCover (nat_lit 21684877235558536461934421850730144617944014231688694026659040031179719547230313934562947851965373345931674509827223923080052558571177480288538786953192015223)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807603256827297907218426497304029907925444485769330019603643809366712191366038813732255671543830592953217598099854921936055721352818302311859575)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1422872931145780744717896183097696549217243256095450483181966951784822645483670731540614823837650199941354716229454735313361373917167448602249934504908823762597077335517365335915811411773288007754695948627332159019665205932074283195159534465257114231))) (.split 21 (pinCover (nat_lit 21684877235558536462205903672552482432468487895235008448164433232172254473537017225213653260056436083321665669060510517772184189185014365426045752111011988855)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903304845049160231017492356827299757995245390378441274832883682614678309275524133321758901623717369087607)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170069309347991057836657854111922621767231959775896550855141301533612640945231417007765718234936624940563361351599357546985814311464052083649850872203314551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1422872931145780744717896183097696549217243256095450483181966664749353119417662203483819866322588836955823669703002823472906767708066761459908676115549652076480630023670852287211272083736198386696493544221902753502373586131575081581850800019136907895))) (.split 21 (pinCover (nat_lit 50001922579269824626124419824849809682962905285202968954183300386815126617413460369887533178838305001477371760740713797948159632071253177583597951680639113109673459430658672247)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 10916140950084557253950245686434549534190238717150849261003763959206464738928460128346214327995760933846602974059045287697359267996640609399)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807603256827297907218426497304029907925444485764992338899349342117880592147159059294781410063388062903545629746901270214735462440918067028690295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 116058488687496500531222612934240701402830261492517335251618956707603259874843914923277379462164577010614927489660330266518366003223153424536836676696677791636262178694833615559425381987098298231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 612522850256747863585954001651199127252013916467892109859931512994102611772182449642483942458257711892541383020641425537486604572932141311386563993897960340475264793018636533853725945849674854570078663349177178076036632057038834039))) (.split 21 (pinCover (nat_lit 50455886947092366136335842622983031916335293486127861807845996798788375570104781842882773301303673508604273762371955554130272970747932933281358873539744935297699038905050859127)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306276646410248699827384614223744787958226906711007646747554662588784361054785968184095435094632826487)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319437293762826502377944446066907699668288594899993408980796397622488223429715265657915340354569539942697113936200199032474027606547243776214647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891516872999107881688706671820563105725486075235395521628423150393889633464915692148597351539934511520560296598667001270184889658914381688671043306358360064859798951804896577455991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21631246003838570178515019469351266073693463694465428281776272592603087272812811401339578257686425313000426631779721314164770480130466664066204375764443465079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1422872931145780744717896183097696549217243256095450483181966951784822645483670731540614823837650199941354716229454735313361373917167448602249934504908823762597077335517365335915811411773288007754695948627332159019665205932074283195159534465257114231))) (.split 21 (pinCover (nat_lit 21828175650739919592197531939201471383623871398412902997381315127240136661815952287192326286955914305016411976203699144429786894902271830354899751635819431287)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306276646410248699827384614223744787958226906711007646747554662588784361054785968184095435094632826487)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807603256827297907218426497304029907925444485769330019603643809366712191366038813732255671543830592953217598099854921936055721352818302311859575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306281509744012615454198192342014255163886069674090101546969888689505080266503007898069134507318052471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306281509744012615454196311172876997253664533350350683860736385760702075809539188054285691826352555639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 133831498635744891516872999107881688705938678434873639114661832496011546570024032995932438908467817924968956558660231616289980133716623972702163068815407228513527474583682379076973112417288521591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_11NNNNYYYNNYYYY_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 3 2 3673612 sub_11NNNNYYYNNYYYY_part44 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part45 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 1422872931145780744717896183097696549217243256095450483181966951784822645483670731540614823837650199941354716229454735313361373917167448602249934504908823762597077335517365335915811411773288007754695948627332159019665205932074283195159534465257114231))) (.split 21 (pinCover (nat_lit 50456011428884222359363882965509914201266992323951241481373251520218060234364263246417566329760935209225380392970711970948160651498665627371768120472765231073813145308874409591)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306276646410248699827384614223744787958226906711007646747554662588784361054785968184095435094632826487)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170907297343807603256827297907218426497304029907925444485769330019603643809366712191366038813732255671543830592953217598099854921936055721352818302311859575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306281509744012615454198192342014255163886069674090101729954515241630922176647792336564093463353755255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306281509744012615454196311172876997253664533350350683860736385760702075809539188054285691826352555639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047660006360208524032061645613276985179584470376722067143309092012330641169524576390034123593217172291435470452295287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040160627146173687205838205867319435646063689596147216104047657601415903306281509744012615454198192342014255058573778005532914849051861346117014868546375960894632883798541943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNNYYYNNYYYY_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 1 1 3673612 sub_11NNNNYYYNNYYYY_part45 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part43 : AttachEnum :=
  (.split 1 sub_11NNNNYYYNNYYYY_part44 sub_11NNNNYYYNNYYYY_part45)

private theorem sub_11NNNNYYYNNYYYY_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 1 1 3673614 sub_11NNNNYYYNNYYYY_part43 = true := by
  unfold sub_11NNNNYYYNNYYYY_part43
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part45_ok_lit sub_11NNNNYYYNNYYYY_part44_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part46 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 .skipTie (pinCover (nat_lit 115207486648090524001982161355923986282519307477345249456590163235564087581702842650420636203056959556208403469819454538552470366125668222635903844238110881233204921538784541837981762675368068983))) (.split 21 (pinCover (nat_lit 50457943727129812432454523274202664327146724325034628547155613446476033278459322550966995924706406812658504691096869039214772739585488112243174957244430568346137033573570446967)) (.done 7 .triv))) (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179146261591601854736344466431259083610299660986574099546425638049358649470856400104665137877405078593553171165497629625179919830302482672075603975459185676781175)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21631246822198709146735102090795564265324915510323805338890566128682690461017276686664860064412750820468377373863621401968481156233153495627680436510662329719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21684878053918675430171153677860231431725204013723037163285313076373266012043890959141236635046529950068584278575205751466063919066350734508215537077181744503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179146261591601854736344466431259083610299660986574099546425638054221983234772026916362087009614374031179810508534742806903091748017237425295474165715917396510327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179146261591601854736344466431259083610299660986574099546425638054221983234772026918243256146872178940424465690765731122378677162956296432483380774656974842496631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 58040162514156179146261591601854736344466431259083610299660986574099546425638054221983234772026918243256146872178940424465690765731122378677162956296432483380774656974842496631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 25170908934064085539730290952167392054046402348040753236537644117332075123474942817364002424584156032508401274073146008352130314215423644967516099405880493431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_11NNNNYYYNNYYYY_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 3673614 sub_11NNNNYYYNNYYYY_part46 = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYYY_part42 : AttachEnum :=
  (.split 0 sub_11NNNNYYYNNYYYY_part43 sub_11NNNNYYYNNYYYY_part46)

private theorem sub_11NNNNYYYNNYYYY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 3673615 sub_11NNNNYYYNNYYYY_part42 = true := by
  unfold sub_11NNNNYYYNNYYYY_part42
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part46_ok_lit sub_11NNNNYYYNNYYYY_part43_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part38 : AttachEnum :=
  (.split 18 sub_11NNNNYYYNNYYYY_part39 sub_11NNNNYYYNNYYYY_part42)

private theorem sub_11NNNNYYYNNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 3935759 sub_11NNNNYYYNNYYYY_part38 = true := by
  unfold sub_11NNNNYYYNNYYYY_part38
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part42_ok_lit sub_11NNNNYYYNNYYYY_part39_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part36 : AttachEnum :=
  (.split 12 sub_11NNNNYYYNNYYYY_part37 sub_11NNNNYYYNNYYYY_part38)

private theorem sub_11NNNNYYYNNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 3939855 sub_11NNNNYYYNNYYYY_part36 = true := by
  unfold sub_11NNNNYYYNNYYYY_part36
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part38_ok_lit sub_11NNNNYYYNNYYYY_part37_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part32 : AttachEnum :=
  (.split 26 sub_11NNNNYYYNNYYYY_part33 sub_11NNNNYYYNNYYYY_part36)

private theorem sub_11NNNNYYYNNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 71048719 sub_11NNNNYYYNNYYYY_part32 = true := by
  unfold sub_11NNNNYYYNNYYYY_part32
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part36_ok_lit sub_11NNNNYYYNNYYYY_part33_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part28 : AttachEnum :=
  (.split 17 sub_11NNNNYYYNNYYYY_part29 sub_11NNNNYYYNNYYYY_part32)

private theorem sub_11NNNNYYYNNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 71179791 sub_11NNNNYYYNNYYYY_part28 = true := by
  unfold sub_11NNNNYYYNNYYYY_part28
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part32_ok_lit sub_11NNNNYYYNNYYYY_part29_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part26 : AttachEnum :=
  (.split 13 sub_11NNNNYYYNNYYYY_part27 sub_11NNNNYYYNNYYYY_part28)

private theorem sub_11NNNNYYYNNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 71187983 sub_11NNNNYYYNNYYYY_part26 = true := by
  unfold sub_11NNNNYYYNNYYYY_part26
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part28_ok_lit sub_11NNNNYYYNNYYYY_part27_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part24 : AttachEnum :=
  (.split 25 sub_11NNNNYYYNNYYYY_part25 sub_11NNNNYYYNNYYYY_part26)

private theorem sub_11NNNNYYYNNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 104742415 sub_11NNNNYYYNNYYYY_part24 = true := by
  unfold sub_11NNNNYYYNNYYYY_part24
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part26_ok_lit sub_11NNNNYYYNNYYYY_part25_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part22 : AttachEnum :=
  (.split 24 sub_11NNNNYYYNNYYYY_part23 sub_11NNNNYYYNNYYYY_part24)

private theorem sub_11NNNNYYYNNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 121519631 sub_11NNNNYYYNNYYYY_part22 = true := by
  unfold sub_11NNNNYYYNNYYYY_part22
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part24_ok_lit sub_11NNNNYYYNNYYYY_part23_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part20 : AttachEnum :=
  (.split 22 sub_11NNNNYYYNNYYYY_part21 sub_11NNNNYYYNNYYYY_part22)

private theorem sub_11NNNNYYYNNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 125713935 sub_11NNNNYYYNNYYYY_part20 = true := by
  unfold sub_11NNNNYYYNNYYYY_part20
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part22_ok_lit sub_11NNNNYYYNNYYYY_part21_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part18 : AttachEnum :=
  (.split 23 sub_11NNNNYYYNNYYYY_part19 sub_11NNNNYYYNNYYYY_part20)

private theorem sub_11NNNNYYYNNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134102543 sub_11NNNNYYYNNYYYY_part18 = true := by
  unfold sub_11NNNNYYYNNYYYY_part18
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part20_ok_lit sub_11NNNNYYYNNYYYY_part19_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part16 : AttachEnum :=
  (.split 16 sub_11NNNNYYYNNYYYY_part17 sub_11NNNNYYYNNYYYY_part18)

private theorem sub_11NNNNYYYNNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134168079 sub_11NNNNYYYNNYYYY_part16 = true := by
  unfold sub_11NNNNYYYNNYYYY_part16
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part18_ok_lit sub_11NNNNYYYNNYYYY_part17_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part14 : AttachEnum :=
  (.split 15 sub_11NNNNYYYNNYYYY_part15 sub_11NNNNYYYNNYYYY_part16)

private theorem sub_11NNNNYYYNNYYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134200847 sub_11NNNNYYYNNYYYY_part14 = true := by
  unfold sub_11NNNNYYYNNYYYY_part14
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part16_ok_lit sub_11NNNNYYYNNYYYY_part15_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part12 : AttachEnum :=
  (.split 14 sub_11NNNNYYYNNYYYY_part13 sub_11NNNNYYYNNYYYY_part14)

private theorem sub_11NNNNYYYNNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217231 sub_11NNNNYYYNNYYYY_part12 = true := by
  unfold sub_11NNNNYYYNNYYYY_part12
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part14_ok_lit sub_11NNNNYYYNNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part10 : AttachEnum :=
  (.split 8 sub_11NNNNYYYNNYYYY_part11 sub_11NNNNYYYNNYYYY_part12)

private theorem sub_11NNNNYYYNNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217487 sub_11NNNNYYYNNYYYY_part10 = true := by
  unfold sub_11NNNNYYYNNYYYY_part10
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part12_ok_lit sub_11NNNNYYYNNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part8 : AttachEnum :=
  (.split 7 sub_11NNNNYYYNNYYYY_part9 sub_11NNNNYYYNNYYYY_part10)

private theorem sub_11NNNNYYYNNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217615 sub_11NNNNYYYNNYYYY_part8 = true := by
  unfold sub_11NNNNYYYNNYYYY_part8
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part10_ok_lit sub_11NNNNYYYNNYYYY_part9_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part6 : AttachEnum :=
  (.split 6 sub_11NNNNYYYNNYYYY_part7 sub_11NNNNYYYNNYYYY_part8)

private theorem sub_11NNNNYYYNNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217679 sub_11NNNNYYYNNYYYY_part6 = true := by
  unfold sub_11NNNNYYYNNYYYY_part6
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part8_ok_lit sub_11NNNNYYYNNYYYY_part7_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part4 : AttachEnum :=
  (.split 5 sub_11NNNNYYYNNYYYY_part5 sub_11NNNNYYYNNYYYY_part6)

private theorem sub_11NNNNYYYNNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217711 sub_11NNNNYYYNNYYYY_part4 = true := by
  unfold sub_11NNNNYYYNNYYYY_part4
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part6_ok_lit sub_11NNNNYYYNNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYYY_part2 : AttachEnum :=
  (.split 4 sub_11NNNNYYYNNYYYY_part3 sub_11NNNNYYYNNYYYY_part4)

private theorem sub_11NNNNYYYNNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217727 sub_11NNNNYYYNNYYYY_part2 = true := by
  unfold sub_11NNNNYYYNNYYYY_part2
  exact joinAttachSplit sub_11NNNNYYYNNYYYY_part4_ok_lit sub_11NNNNYYYNNYYYY_part3_ok_lit (by rfl)

private theorem sub_11NNNNYYYNNYYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_11NNNNYYYNNYYYY_trie [527887] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527887 8 0 (.pin (.branch (some sub_11NNNNYYYNNYYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_11NNNNYYYNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_11NNNNYYYNNYYYY_trie) [] sub_11NNNNYYYNNYYYY_part2))

private theorem sub_11NNNNYYYNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527887 8 0 sub_11NNNNYYYNNYYYY = true := sub_11NNNNYYYNNYYYY_branch sub_11NNNNYYYNNYYYY_part2 sub_11NNNNYYYNNYYYY_part2_ok_lit

private noncomputable def sub_11NNNNYYYNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_11NNNNYYYNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527886 7 0 sub_11NNNNYYYNNYYYN = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYYY : AttachEnum :=
  (.split 0 sub_11NNNNYYYNNYYYY sub_11NNNNYYYNNYYYN)

private theorem sub_11NNNNYYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527886 7 1 sub_11NNNNYYYNNYYY = true := by
  unfold sub_11NNNNYYYNNYYY
  exact joinPieces sub_11NNNNYYYNNYYYN_ok_lit sub_11NNNNYYYNNYYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_11NNNNYYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527884 6 1 sub_11NNNNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNYY : AttachEnum :=
  (.split 1 sub_11NNNNYYYNNYYY sub_11NNNNYYYNNYYN)

private theorem sub_11NNNNYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527884 6 3 sub_11NNNNYYYNNYY = true := by
  unfold sub_11NNNNYYYNNYY
  exact joinPieces sub_11NNNNYYYNNYYN_ok_lit sub_11NNNNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNYN : AttachEnum :=
  (.skipNonCanon true 12)

private theorem sub_11NNNNYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527880 5 3 sub_11NNNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNNY : AttachEnum :=
  (.split 2 sub_11NNNNYYYNNYY sub_11NNNNYYYNNYN)

private theorem sub_11NNNNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527880 5 7 sub_11NNNNYYYNNY = true := by
  unfold sub_11NNNNYYYNNY
  exact joinPieces sub_11NNNNYYYNNYN_ok_lit sub_11NNNNYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_11NNNNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527872 4 7 sub_11NNNNYYYNNN = true := by decide +kernel

private noncomputable def sub_11NNNNYYYNN : AttachEnum :=
  (.split 3 sub_11NNNNYYYNNY sub_11NNNNYYYNNN)

private theorem sub_11NNNNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527872 4 15 sub_11NNNNYYYNN = true := by
  unfold sub_11NNNNYYYNN
  exact joinPieces sub_11NNNNYYYNNN_ok_lit sub_11NNNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYYN : AttachEnum :=
  (.split 4 sub_11NNNNYYYNY sub_11NNNNYYYNN)

private theorem sub_11NNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527872 4 31 sub_11NNNNYYYN = true := by
  unfold sub_11NNNNYYYN
  exact joinPieces sub_11NNNNYYYNN_ok_lit sub_11NNNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYY : AttachEnum :=
  (.split 8 sub_11NNNNYYYY sub_11NNNNYYYN)

private theorem sub_11NNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527872 4 287 sub_11NNNNYYY = true := by
  unfold sub_11NNNNYYY
  exact joinPieces sub_11NNNNYYYN_ok_lit sub_11NNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYYN : AttachEnum :=
  (.split 8 (.split 5 (.skipNonCanon true 12) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196160925854249991722658587184780957184946884264014643303)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.done 7 .triv)) (.done 7 .triv))) (.done 7 (.cover [(1,4),(1,8),(1,17),(1,34)])))

private theorem sub_11NNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527360 3 319 sub_11NNNNYYN = true := by decide +kernel

private noncomputable def sub_11NNNNYY : AttachEnum :=
  (.split 9 sub_11NNNNYYY sub_11NNNNYYN)

private theorem sub_11NNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 527360 3 831 sub_11NNNNYY = true := by
  unfold sub_11NNNNYY
  exact joinPieces sub_11NNNNYYN_ok_lit sub_11NNNNYYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNYN : AttachEnum :=
  (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98079714615612715523899601069730848865453528807108509799)) (.skipNonCanon false 26)) (.skipNonCanon true 12)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11984331311486298908591946623785710842019252260569191)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.done 7 (.cover [(1,2),(1,8),(1,17),(1,68)]))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68),(1,256)])))

private theorem sub_11NNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 526336 2 895 sub_11NNNNYN = true := by decide +kernel

private noncomputable def sub_11NNNNY : AttachEnum :=
  (.split 10 sub_11NNNNYY sub_11NNNNYN)

private theorem sub_11NNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 526336 2 1919 sub_11NNNNY = true := by
  unfold sub_11NNNNY
  exact joinPieces sub_11NNNNYN_ok_lit sub_11NNNNYY_ok_lit (by rfl)

private noncomputable def sub_11NNNNN : AttachEnum :=
  (.skipNonCanon false 8)

private theorem sub_11NNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 2047 sub_11NNNNN = true := by decide +kernel

private noncomputable def sub_11NNNN : AttachEnum :=
  (.split 11 sub_11NNNNY sub_11NNNNN)

private theorem sub_11NNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 4095 sub_11NNNN = true := by
  unfold sub_11NNNN
  exact joinPieces sub_11NNNNN_ok_lit sub_11NNNNY_ok_lit (by rfl)

private noncomputable def sub_11NNN : AttachEnum :=
  (.split 12 sub_11NNNY sub_11NNNN)

private theorem sub_11NNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 8191 sub_11NNN = true := by
  unfold sub_11NNN
  exact joinPieces sub_11NNNN_ok_lit sub_11NNNY_ok_lit (by rfl)

private noncomputable def sub_11NN : AttachEnum :=
  (.split 13 sub_11NNY sub_11NNN)

private theorem sub_11NN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 16383 sub_11NN = true := by
  unfold sub_11NN
  exact joinPieces sub_11NNN_ok_lit sub_11NNY_ok_lit (by rfl)

private noncomputable def sub_11N : AttachEnum :=
  (.split 14 sub_11NY sub_11NN)

private theorem sub_11N_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 32767 sub_11N = true := by
  unfold sub_11N
  exact joinPieces sub_11NN_ok_lit sub_11NY_ok_lit (by rfl)

noncomputable def sub_11 : AttachEnum :=
  (.split 16 sub_11Y sub_11N)

private theorem sub_11_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 524288 1 98303 sub_11 = true := by
  unfold sub_11
  exact joinPieces sub_11N_ok_lit sub_11Y_ok_lit (by rfl)

theorem sub_11_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 524288 1 98303 sub_11 = true := by rw [forb0Lit_eq]; exact sub_11_ok_lit

end CertAttachK12L27
