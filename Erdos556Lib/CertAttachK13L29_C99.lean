module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK11L25_C22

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

private noncomputable def sub_99YY : AttachEnum :=
  (.split 11 (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 44797688619308218920812637159384377450823767)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 4083787094760602033725047441656398741575)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 366225975053759268388453901301845036108831981655)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 50198647679555125550050086631388712624193623)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 196159429962298913303928786657669269696594828886972301415)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2041826630449523741091771691784033796167)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 1684472120387226879090929839766095031093006379778151)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 89207064581197604583871879414300802552430679)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11509976199354881392628093041485157877375565911)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 66223854062891034147952377745182495210768941822574695)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 855965526598942704219421633171710618198278231)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 20)) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 352532930659542312395470189052773857230935)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1496680711670709625439946609883313142842015417040999)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 24846286408411957655703919202190381606599959511143)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 814161643524782787004682894562461401856055842300756071)) (.skipNonCanon false 27)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192253850814072347536987109475093563265774518359)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 383218882871775202361147835599368722434962134326050919)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 383124981409602448370673941438391583916011620850466919)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2283618610097175476279778410318708838341891588183)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 95780989146110051488695956935424471255664152492048487)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 559481445352546408435980395094845645038091763799)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12945584629524691030923149496377821404105015383)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 790242064999667456588204173904846750227728484576460903)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 6177874841557713917789531332711917714422614529784414311)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 91388998300802649759501374266762739396613505111)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5925169503957884049318126941827327528534103)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 383124172183160369387976941992653557637630369237368935)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 730751529175332188924486280786696008429117898839)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 383126077561006428865783589378956505053515375007760487)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 91343875472414855338726250451903813753841385559)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 196165416272433354298200110760832973823793142570577559655)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 23945802307159255564789860224495898312847371444682855)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 115340751052760981747279195424556976388636759)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 6944120519634303341903332233539075455887712802397421671)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 2 (.split 0 (pinCover (nat_lit 784685631523967861312429715284107495850634028975528149095)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 784643703795039323466820210408340950989705853748549779559)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 0 (pinCover (nat_lit 23945973582622090275693833099467462169584981455667303)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 8083930932032869837665847605502255068126424596583)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 748290266672477574098425862066942297853894135382119)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1431431124488367022936012914489094540123701335)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon false 16))))))))

private theorem sub_99YY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 614400 4 2559 sub_99YY = true := by decide +kernel

private noncomputable def sub_99YN : AttachEnum :=
  (.split 11 (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1398050479820728547074280766050853047042135)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 365398059889198290779679189291188449623460085847)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2041860415935488815642006767487625461831)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 269050548676599333354245052609315644972728407)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 179801800565516018829957480467727553187545175)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 585394832623980562418913611820970308641226839)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 95804373533300658089620749978119499337808340911718503)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192431929627109922492563779241469250121304834135)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1471850545264803117771885683251915694841331799)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2192453185014245069529760243098579511901400793175)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192252630413788915360525551929329394043716108375)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 6731606389479767348410834215100765341302555679203000423)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 784637717654108922870195469441457487151046104878085046375)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 731827352497371156420975299471238674176766640215)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 805964403837450091459644646097638723862659159)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 366133636031336237122985261729795722286222278743)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 548868728621770903140938923672192952008895037527)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 27923571284645627860345485213367749811634263)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 1224223923698085988754610714232511433936623008909099111)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 383123989609398572911043875929763963419695965662675047)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2042491285012235406322340930447218311239)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 11972621815956718843721324863380760107395936321273959)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 1498039284193250905898017610804524567347049248325735)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 853003706218801159725645842024211999074811991)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 0 (pinCover (nat_lit 389203745056983406542117981673202416482681215347327079)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 392318858564630091043624013373470959484859795474274058343)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 441361708925110461871167596978852836065540713689454739559)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1462215610647511543605959003982511419091021987927)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 13581175779443814418207497713352405091754377303)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1176956575390890061729869974307685418895132351323979120743)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 3342431159643666281144984710364138773142420655186156248400855159)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 3064993274162661622881718554698747027732819193240944743)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98079714615510275389216786141986522124072834131097616487)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 384620839709510717246126222916341700990883607983882343)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 182776907681054252074898787758685152571314143319)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392701982351255009665106619489466276936313036101438668903)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192275127139261241804764378470257561073973985367)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6920362251786679436629085684433189630767843989352611943)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 383124172139264641152122052933225764903802828909248615)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1177052368153267516294402632075814073774091795887363194983)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 784691593902583478121539065546685178275114080480325599335)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1427007336386654997834329422426841485410391)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 392414639433016997029954229301405088639519449842443157607)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 6129982165699902049634132011391742816481443102088233063)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1176956575390934663560539697702268762575923575900591882343)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 833677574425885509185706229501913552819391671308990808167)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 383126214484706743624890138379201040686086174056448103)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 203534850184761701054271594997528319870869967919382631)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1097230463866340703281406705129318736021104099415)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_99YN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 606208 3 3071 sub_99YN = true := by decide +kernel

private noncomputable def sub_99Y : AttachEnum :=
  (.split 13 sub_99YY sub_99YN)

private theorem sub_99Y_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 606208 3 11263 sub_99Y = true := by
  unfold sub_99Y
  exact joinPieces sub_99YN_ok_lit sub_99YY_ok_lit (by rfl)

private noncomputable def sub_99NY : AttachEnum :=
  (.split 11 (.split 10 (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 34269329448794313430113285784689705031)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 47890486025792715289467151810333787991906844009300071)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 1530401655423585373340143146590426414842904663)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1361256741194224047291834495109256708167)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 91355005428720081289052395931761123107461398615)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 5577228664635327569114816545425204756086871)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 352702855044006598065593065661027652730967)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 6142001650701006916716390475274698538271486253102792807)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 49574233505438585963266127071400829351819926252355687)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 44237750253605524424170954587006585274455)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 5853063115230566838424084211086114981150807)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 11972622943504119547069449635123405656044283684716647)) (.skipNonCanon false 27)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 33564024818323722900943791817403924551)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 7874342989326749865391147395677623316577255511)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 748296688724437831058982464176009645579626361651303)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 114814196229985827091363060348593986577367127)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 187073029130742413178624609616581260483778916122727)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 201405647524093329310711002071626924864045143)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 17970624982141921453876590343855857777223482523975783)) (.skipNonCanon false 26))) (.split 1 (.split 0 (pinCover (nat_lit 183513529339381343234820214768498537677096943703)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 270440775027049313680520898299824915624230999)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 395096506642859111438157718818303309968211507884851303)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 11972621823174193078274950242393949789331762702188647)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1361195732339032502510290676626870501447)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 1496579306814177730804349602000606778434887385874535)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 201764985711492896288507786299595246300299351)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 377621655010412653501548527018090999125724627031)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 6 (.split 5 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 0 (pinCover (nat_lit 11972640686435411211234371989500198812069631617400935)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 292089537186662288428932134837120308378861655)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 52104848391047054937757681218988301088128426404963418215)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17306468539451424449856419434071552581461606487)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))) (.split 10 (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 2230435985176403069239700790153967457000816727)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1427249734650750640477740821268009894213582935)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392318858565232211163996814040554818235578013957740494951)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 47890766287772671394634795689339622140118807933943911)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1717509997890919711250177440931767913722413143)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 432516794576229922209076827691184371750013203241762919)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 1496577817086643714563139606273585792800562591301735)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2042221240951896495680979751904556351559)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 187803253192984400201227587520036767077233969856615)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 6601044399290772358694171750693139002067255383)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192256289132539705607080827531504409592476991575)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 27) (.split 2 (.split 0 (pinCover (nat_lit 48078288825718578482042666837987126298246844753969255)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6601020770340766834050050951229592986953711703)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 192918419756731128656183416756199547296395235950695)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 784650531564510544767390838312967818145689982229364670567)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 6129982164204186173319325119669355729821532057844777063)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 53254220776021672187951235327552928525065172471416619111)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 98127605113914209905660664034303975475673380568417435751)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 432510948563124995764279541682697542987156297053372519)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 766590285499580287166750059513236197627920471)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 25711008708331283622314548015943142025538239500446036274970743)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461501639373625844557050271766414349115418214487)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_99NY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 598016 3 3583 sub_99NY = true := by decide +kernel

private noncomputable def sub_99NNY : AttachEnum :=
  (.split 10 (.split 9 (.split 8 (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32701002542106054714267616653803894866007)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 2193055282845450049063772710440774442579205816407)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192252477956532691858091254130716791772495216727)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 6321545568376431284497950093319829134749883444549058663)) (.skipNonCanon false 26)))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123885224835026688571393822943920799446657212285031)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 407116004749702111149919991164361900769032180601127015)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 784637728713315367805790216866247248145534417547737366631)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1096126261038963638449812101370151728465501487191)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 18219712910754846706533922332679929193335619671)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 392318952545835483617656275307770850283802564433685774439)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1176957323770893865103027386172013027840059337622519021671)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 777872293950855587063444071834016186568790245463)) (.skipNonCanon false 27)) (.split 0 (pinCover (nat_lit 6982223942101605929840305612182533672427585623)) (.skipNonCanon false 26))) (.split 2 (.split 0 (pinCover (nat_lit 365778227432300506386341168003464265209064456279)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461501659652628651421138400616535378163559563351)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 54093111089397844313721254487324127980634125415481447)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192275127512422368186744688895157018348464111703)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 383123902521873287750321051876735959708514257005445223)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 12069163999750879299634481176774328008242217615463)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 784637718021602195559367176220643089897014893656487755879)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1712283260733675202217244654450877755508850775)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 841826655473143241715360870631707555879882475110503)) (.skipNonCanon false 26))) (.split 1 (.split 0 (pinCover (nat_lit 766434842927556311088812579845919967626218121837346919)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461501659652628655223229382367530007743239290967)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 11972628238611000359789840662518787403784972874547303)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 2192454230010748052440392654527192958232294850647)) (.skipNonCanon false 28)) (.done 7 .triv))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2994617033318793718494325634802765510053095921942631)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 784637716923620139216936655316210820027503531499737120871)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 47890502824399317097130097830255121101007096326914151)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 8 (.split 6 (.split 5 (.split 3 (.split 0 (pinCover (nat_lit 24050473191414337773328860662264148852223972000923751)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 375606132652570304920278756998585825875221780365415)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2993155914094158348639906718782943276443475219316839)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1461680065614216896406268872973125829682573869143)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))))

private theorem sub_99NNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591872 3 1919 sub_99NNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991083872649787475269919895717159818624259699703911)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 3114378249963213919665924647091649399909526520308367463)) (.skipNonCanon false 27))) (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 (.cover [(1,9437192),(1,33554464),(1,16777284)])) (.split 5 (.done 7 (.cover [(1,16777280),(1,136),(1,4718592),(1,8388608)])) (.split 3 (.done 7 (.cover [(1,69271552),(1,33554434),(1,16777220)])) (.split 2 (.done 7 (.cover [(1,33554434),(1,589824),(1,4195328),(1,131072)])) (.split 6 (.done 7 (.cover [(1,1),(1,128),(1,2359296),(1,4718592),(1,8388608)])) (.split 11 (.done 7 (.cover [(1,9216),(1,33685504),(1,134221826),(1,67108864)])) (.split 12 (.done 7 (.cover [(1,67117056),(1,16778240),(1,33570817)])) (.split 13 (.done 7 (.cover [(1,276824064),(1,33570817),(1,16809984)])) (.split 14 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,262144),(1,134217728),(1,268435456),(1,1049088),(1,525312)])) (.split 21 (.done 7 (.cover [(1,1),(1,134217856),(1,9437184),(1,268435456),(1,4718592)])) (.split 23 (.done 7 (.cover [(1,1),(1,2),(1,256),(1,65664),(1,4325376)])) (.split 22 (.done 7 (.cover [(1,1),(1,2),(1,256),(1,268435456),(1,65664),(1,1049088)])) (.split 16 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 3313165894525834620993763614186923199723049830039053039039715743619536989850281975891117002161451683013117559913402666973962161834989603433082931784140661597497354773415268489502556016728137817657939923905793519381449501358493767741315626401713224755054759919258766199))) (.split 28 (pinCover (nat_lit 50015450347754355735154345648419726703147557431620945437336529360454037781099356458093049446729601842140703768744597950280849464733975126488978873412134082370731373175245112951)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 1438386145904970260777140763545810130226295690205526792427953106556341329214454448045464606354234499056829585216680038837714839743016143689625953029172243264185398974555511707642038144444670936031144906601026570623794767862212753095769701747647842935)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201052084468445312513097385913396551608509042065776523990860479576601430062452754335553155854253208465397062891210103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965561555010162119537738467841892719198800609341543359197761348346365023035324354562771323497190696246203074707211480332453715019845678060962149087997110483839184421184977766519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308385568371787928057312975533197980919732666955891971886486876040056402425355623212365853300761057791576868819160367121115156900415942765785667472260860023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 50015327723459630478978689612282989748379120088544439633515593874741117782937840735473828288515180436927686015713746288075775678655958896092407404079373306828825741551154234999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622059636294744404524965507223193484319180064475360643546562642509474926330479594302985636429569334655328511853288450185210578719239376633239729543911592817721849750537960402280180054141644885461111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 1 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 58919344800789732590828367613279658024013764814686518546876302333394368057404059140102469548115194679591152258413366456552926815323145208380770975087982402280917401242096109175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 58793677542470442236288508748101460746196246141435010458264327435413853989640570590335114193050689700971834073862145796227374377659957205084751353780526495309084690648022517367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 7 (.split 8 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858759316352210204439710594727424948143113013491623622104681917360270154847399623335960089646262515267030509324448978337910248067019572319895374828524318306588245632947749732473988136810317687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 27 (.split 0 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58793677542470442236288508748101460746016331098498669021055326870301881171394197010033379874942663636239178924905226384448680300065381392560554636816725840881266133778880071287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 264982566783054374486389237306356232698115687517759184462687663365261211974320589617234955682553185854267056448431337807597083097504030621783096780142633822963311996540040138642060883796816015733781310611125307511))) (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775135943746968268882623275956301109574279001958530285197684634118433828562350013108641930639362710342275590691480356984935069185915611847707290836855049681608073649934436471)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397672888284588316507462485486590466822585932642950169462490164235865932215527543337375917572432646363652760865069080363799949658755615164023)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553705288205594009597361970997864518147221301294435528426277370220104241667427659960142419190006945991428041955796773223440556245807559616037664303668305266182224911119839863098641199359721292933473142772763326509656859543927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542477341175088454780189190107639033923575072279556635573795154243657302300543944823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491748008725833064355593980200096625308482950031654632704782125129563320067855976506529970883569813287439248542477341175088454780189190107639033923575072279556635573795154243657302300543944823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323844307261000571346784709417818213023772831005614208006276442640083737832966493440116822197833162042446763443638898075054222835547027610389426133647020916345894033462553232312160537960515447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476563979458213264583671433427432664626200446723446799095712735029014009471212751734603696110325378377376184036554749069043396775962746125433692096144611271583082079706822742904205465618295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622060491778466767638892762772447299602850802858587132791549634539006853737904934945752095783317814866900077672270292465563794908367202862985384929089457572064652162509373806401390427023522614478967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_99NNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591744 6 7 sub_99NNNYYYY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192253175693727248303112230174767919733131968599)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 27117754056156584749661676020645897907621527639)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 3064991812484200134791789323050204835209933987040526439)) (.skipNonCanon false 28)) (.done 7 .triv)))

private theorem sub_99NNNYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591624 6 7 sub_99NNNYYYNY = true := by decide +kernel

private def sub_99NNNYYYNNYYYTrie : Trie := ⟨16424616702786870517136329593075374069235082134808479767877332194693393220009653089691489293598524347564653772338371563076163742813817285508758001350919151699318897098094369717843372554719432366761334587536056557542007317147794063063952369372465549283900169855680678023670129589584140810260748454175550493656708879113138335450905593272432566229409333932431590827270357920879115257545773846797051279798523184011389617623144925698181092449936694766752511131526975560568146201736099059699682713522028227927994631093134010368879718811628885168374208632⟩

private theorem sub_99NNNYYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591623 8 0 (.pin (.branch (some sub_99NNNYYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_99NNNYYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_99NNNYYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_99NNNYYYNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8388624),(1,33554496),(1,16777352)]))

private theorem sub_99NNNYYYNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 32 1 58720472 sub_99NNNYYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,67108868),(1,1040),(1,65536),(1,33685504)]))

private theorem sub_99NNNYYYNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 8 1 100860948 sub_99NNNYYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 16 1 117506116 sub_99NNNYYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 64 1 29884800 sub_99NNNYYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097152),(1,4456448),(1,8912896)]))

private theorem sub_99NNNYYYNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 128 1 15466753 sub_99NNNYYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8392704),(1,16809984),(1,73728),(1,4194304)]))

private theorem sub_99NNNYYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 16384 1 29470720 sub_99NNNYYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 32768 1 15015936 sub_99NNNYYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 8192 1 58726401 sub_99NNNYYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 4096 1 117443586 sub_99NNNYYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 16777216 1 113311744 sub_99NNNYYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 2048 1 235013124 sub_99NNNYYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 67108864 1 437781504 sub_99NNNYYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 33554432 1 143197188 sub_99NNNYYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097154),(1,512),(1,65536),(1,4325376)]))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 8388608 1 6488835 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,1048576),(1,268435456),(1,134217984),(1,4456448),(1,524288)]))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 2097152 1 408682753 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,512),(1,262144),(1,524288),(1,268435456),(1,1049600)]))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 134217728 1 270272001 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 22 (.done 7 .triv) (.split 0 (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 135822832564698040106834393809586629105725939483165202206579082627034183486386645174704146753680763468085247813690602576433136086436039795955458097710484868430806975373264763639131823203714402167))) (.split 28 (pinCover (nat_lit 116753256545735446399902265865951305502658758139412701276556682423275803338510287127288201550285225593972311491472209033354956723265018945493470707260795950832753397678178530348623403277900580727)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 722347562415948305199923078026824838231780467814419201333341508714443615090119446460802009994711088758892268860791314057880315489364687815678598751116231978199874050067394937400957178545402312838436595879926131760415830757668948343)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 135858476632031513551322222578262782194205406363842909775672535618013279162486895436039164852905923087765005404524621413576817439652932288022802634382819786252218740666323921103321671195771012983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 620766788798600149978120481688007967437642948220996790188561993753059207181060703678669072886005010376442006089967302398698077017535864503008172720289545391652693630767835637011903763340456088818809056241573325097123468123683686775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323839955775022402544860813158132880637783460950884923704148670369540991670565934836161451558560934912300740845558346378873325910487109277414528439853591421378566896058268835152061773172442999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269214680408917032644836934317942436534575630534357050435597701121036299028247553259441564724134095678483030205689459819001398197694191079753230904390104638520290895696704516604111221233672969215034873975870326903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542714920945755604725669530112998828826113038435778087524755526723152387454148169598766225197136707001364747927094705103444126092523022617853108991792623793848153152511534265201694168624224679533824196182563975739966414712969517474213626186359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 1048576 1 273548035 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 28 (.done 7 .triv) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (pinCover (nat_lit 267612644766904278224624196244864637292600697213922999823608302174386265467664324943378777275737230211307105948430435397254207253712468375596689724406009876594956090998792018820106693548207072946549884955174439031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 4194304 1 268502791 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117323561622940303917788151217690433408341165470935522982734391823738431758178140640227047884360945309681511330820704131838085290425564991707976261751286650638496624392456604406161438568326891383))) (.split 19 (pinCover (nat_lit 58919222206007881822887316352527108396542224506347139591046230844385647278669392759096238105621583447448114272428794166897570401977566421533466231326764636237659731206976308855)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270529714384308929338598153323645724704185987361123994933193460605555934299088441601044136812753019135385166735720254829319285338036884616894779073723349146794568698784470706979844601734532961169960222274829748343)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135818377056281355917402367435030679726090095729211729566829729473077486777498709913944507471281139020781197870589728285932788402232178372796032929992974770516423496327235672702065170190879164279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303917788268265808255583469882111103430801515719104350971508434948578105399547546126180450753963898870968307070102481872025048406539161494620107066587287958403063545045985144342391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623799050697636047811895767600892394225802672660644807595734630172621204835753722810759115056256973552923984760080916808217670460635998268256591693908497564848514979025123623013267858730913979186659085924525689602373995231299832183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303909396425034578521793807778612143192657504015362966902338208234916482852955599589464858967350854550487477023676681043060921453770466715223091040812334257721642212426155139794807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270898945512112964314979555086848205675930195265922674546248042869807145847329715526884202004776957899126025139125562208406925915894625037663378751333771177027956138775165158635737838739697543059690039554754480247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 268435456 1 919299 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847173402498790475475661659816208009401223258461681596154918812014188717886329408587866223009310706551)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 266955127779208329868618561988865265363854711186139608104738729478945814672528600557592187182479177308888908041943048035841290546993551587412562587493133007835226663752337453757074400703655529575351830124092262519))) (.split 19 (pinCover (nat_lit 3288982613090364526523795868906790565162488642262153340876987395287401131644816248415405518981333750302005676909721816022700507212195115269348125710795932769306919730785715581464675695934309018055345700502947317740038622535259019646096377076358019315234654841435851639)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678124571984465245635234156237772766866504023449125353305428695049456968390284553094797469311474564934017333311905869943050403156879365178786067009575127159))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503127477757694970261604683570167531998081461256811336017343269833008296574578923846251549922166192906584155384079706816500535043830047564817498287799941534107423077126147988094921926056803888615583514329468111735)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329868618561988865265363854952716049286502895486461640604776241331740914236163414793178228745155532063561140566120112525729559621274195169075520966520422685189149285768534531359358837777996295243895)) (.done 7 .triv)) (.done 7 .triv)))) (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50579672855455000438982878047160075652529475066082941823827899992779152903713562025428281143828307033016137097310721774361896201404594072258587462720192835720330371366277154423))) (.split 19 (pinCover (nat_lit 3288982613090364526495828242647865566749798014074243932917369064520874881849162045423601488358388141481235597056022987104786993197589989738934044862716962551739169752127133607089218583566488584787450326391669300771296543052792795158543689503943013018530303624851491703)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329868618561988865265363854952716049286502895486461640604776241331740914236163414793178228745155252241781282339357668579016391785455956094637851882362509382709442552061834849792619264358268413741175)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50579672855455000438982878047160075652529475066082941823828057754718025186296345564553682109469518778065950484353044614208534294626530731012012070622189933527095319779128968823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489876729671210744678065753246979611836007356735407895944237474343366207558648681153153674222509875755062490777101321281197243738988146617124480526120707363135925631163369591))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255382077293323484241820638309315489006197077638368194971966554600778251141266917892278627965839635495388633438460157876410173335309248547659031829555314247555893358477140708338857127788940151)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329868618561988865265363854952716049286502895486461640604776241331740914236163414793178228745155252241781282339357668579016391785455956094637851882362509382709442552061834849792619264358268413741175)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715548669700907458668818723602029437271847764080917432845265835657985308209913658674453577576955304961879530031096482355909722850767929935991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50579672855455000438982878047160075652529475066082941823828057754718025186016847389066859111770543208593372335020684547920095682945871139463198455395762294009515912446683448951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349762283480809343489891825751254417124145193002688770304320095096782925085275503570090711693464699451416969559247604732956391733280044336546137040719941235924244602888274396625664190947330167))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368709812216837840444217368753575817400517630052008285257435555256757490274522573034595937760224506005248255341914963599640133968073329527)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7583877565819804621356751154202341411363362203848248133534870987111524001526553205213398761937879152897913312843415972370624060661788471072009973260929518944579199802638685446019250504489752462276182258028099274810192996663788455014885259088044413978980481686171635359929090928292727927)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698584910742657239868217154945378038904664890800925675207363143041794424091600536902360686969086077917720076491101154044229027240736746929171647321394923869094464730217088544423253913375901852633463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809334425845528827975326383057251130804035935197029399156983644036653323021356440652541430359224844063380221987295016003866769857272053831337966213940540861272066471998823904905335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623137269911025663946716888137253279102966127314206769343476005438417591915087789909214739601882804724822102080983999231315233668190205516621734572737530558834153060404577262003251695224246244450431557758799670325596837368604199287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21774490420849118090212995347903617893103396288945571037287182115791297077799610661845723129160057465401047149321448234941121884725818313065968616131537732983))) (.split 19 (pinCover (nat_lit 3288974619807166830816271124902379233844709226151378302645762652269664278838367775828950597750006376972519654798856084026322318853965096377381760637458271528313373051371767063475899475183787691958862675866666252318209852151654951174857346205036072255499798202827672439)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104228313473351043622443141579473944700970397486304922066464720566051768159048716940726914401675120785058070789441955671060322010961693962130458143907520360966395239010979832458290970237881354359)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21774490420849118090212995347903617893103396288945571037287182115791297077799610661845723129160057465401047149321448234941121884725818313065968616131537732983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21774490420849118090212995347903617893103396288945571037006252835100496481360721443592214222294843381156509027085899909298170660121584353020002274397945136503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21774490420849118090212995347903617893103396288945571037287182115791297077799608780676585871355148220745864918333132759355706945666811125159359675074091746679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419373451315849539167867756919542318250447265866997555943030862678068966303107465990920877961864494764225657183958795390981444829391946783150142726130346971931120662693771089569855480809329076102931051638529561244355141042945673104023671410057087607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242712717688071654349792741522615171897055196770716970172500209085602162564991037961947351733593642719384390810386133515861467842000233589186926396377765934020323662070150687318280013085279835350914426053658743))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503139198688582226217255694811343493996709529067845333582533968742066085871368346387309350648757312987692803446847173402498790475475628517553834585562250874509553324971564915979365677150220998207784070584012901239)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698586336531456807839671818609875217525273031402399415708699227235681514262240606109015936542731690423989090059504936813529248742253681739625860652003297758820057984609023023549120582695390538172791)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329257191780392266277653382133998124608079770405455455099501533280140638885326015819432645532935119106400656878386965949723830583446928381937839562820225143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50579686064525038652373146090551021236614925262584575712269482936602989895633924260688747067503349922609091189892673678678373179925096666068072429213277395021634231892722648695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349792741522615171897296726680395368329990445661578321912628538832487541705086478794315033586188867701056626045813104557379555773084881991677174022301731782171637792957379702648489462953740407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654353691387870176978152687673484014841288334815272897400551555785210557410008484805058161320532389066593476041990004512590839012788500859127127331707273917335468475303283831344989865191271893111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50212313676318185439651233900402985797380300298042776565419966782397106484678986314770847950227642449340884493279492111538532162169095600826349776292064300014961344899025798775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270252986577385049262390493394123274490333120645408297920491092851438466315734217234530552203351993547335633126228218584815035464311949804512892920807297367537547075386119148964214520022102790800079673500239464567))) (.split 19 (pinCover (nat_lit 7584168003241397418586098159183602654050978140244984485728302627477818442215186912143694006111693951852573152380558616485384455375629799931103940541338637814074637084628762518023494229742666214402227733469963538902122742971461070159371072051527050240488849599484909304323434955116383351)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615580305070995837381535213776844313839509859635163558920730996332671106615074656577071123156690412059592269199479294381520380395771083635245671520296362364415823306036503327653910516076626156093253370355171950086179070772167379319)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393203826456118810227016781783836959288980655273864063292216993956795289579438016631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50579431325545322040826959065247589023229816865789404013408674151931622544176607552347906504206707037323366607848343974222973817911949249274806949621678914421939213307793180279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675832163483622982520514940582019732498435802094080429482003458118308630512204709849647245258775935181642958919392293935020175852210688904033277093863819383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252986577385049262390493394123274490333486657109832541675890176660138704378578416525982649753734240132394545350475739790279141393203826456118810227016781783836959288980655273864063292216993956795289579438016631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21774438853758696921646392392151689104249357717316793561766441659397789145607608146349658692307262348583081759868275227220095631036092551790734783174970770807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967174217021362851731810935071560861032766454912461170086208790332258318929632064938465618999673777724387467200363294751668273557928558370638557700780047432517256800846913073909277831305742504233079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 984839 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 269420295 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 273614599 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 274663175 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 408880903 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 410978055 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_99NNNYYYNNYYYPNNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 419366663 sub_99NNNYYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_99NNNYYYNNYYYPNNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 452921095 sub_99NNNYYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_99NNNYYYNNYYYPNNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 520029959 sub_99NNNYYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 11 sub_99NNNYYYNNYYYPNNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 520032007 sub_99NNNYYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_99NNNYYYNNYYYPNNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536809223 sub_99NNNYYYNNYYYPNNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 12 sub_99NNNYYYNNYYYPNNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536813319 sub_99NNNYYYNNYYYPNNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_99NNNYYYNNYYYPNNNNNNNY sub_99NNNYYYNNYYYPNNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536821511 sub_99NNNYYYNNYYYPNNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNNN : AttachEnum :=
  (.split 15 sub_99NNNYYYNNYYYPNNNNNNY sub_99NNNYYYNNYYYPNNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536854279 sub_99NNNYYYNNYYYPNNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNNN : AttachEnum :=
  (.split 14 sub_99NNNYYYNNYYYPNNNNNY sub_99NNNYYYNNYYYPNNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870663 sub_99NNNYYYNNYYYPNNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_99NNNYYYNNYYYPNNNNY sub_99NNNYYYNNYYYPNNNNN)

private theorem sub_99NNNYYYNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870791 sub_99NNNYYYNNYYYPNNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNNN_ok_lit sub_99NNNYYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNNN : AttachEnum :=
  (.split 6 sub_99NNNYYYNNYYYPNNNY sub_99NNNYYYNNYYYPNNNN)

private theorem sub_99NNNYYYNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870855 sub_99NNNYYYNNYYYPNNN = true := by
  unfold sub_99NNNYYYNNYYYPNNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNNN_ok_lit sub_99NNNYYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPNN : AttachEnum :=
  (.split 4 sub_99NNNYYYNNYYYPNNY sub_99NNNYYYNNYYYPNNN)

private theorem sub_99NNNYYYNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870871 sub_99NNNYYYNNYYYPNN = true := by
  unfold sub_99NNNYYYNNYYYPNN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNNN_ok_lit sub_99NNNYYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYPN : AttachEnum :=
  (.split 3 sub_99NNNYYYNNYYYPNY sub_99NNNYYYNNYYYPNN)

private theorem sub_99NNNYYYNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870879 sub_99NNNYYYNNYYYPN = true := by
  unfold sub_99NNNYYYNNYYYPN
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPNN_ok_lit sub_99NNNYYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYYP : AttachEnum :=
  (.split 5 sub_99NNNYYYNNYYYPY sub_99NNNYYYNNYYYPN)

private theorem sub_99NNNYYYNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_99NNNYYYNNYYYTrie [591623] 8 8 0 0 536870911 sub_99NNNYYYNNYYYP = true := by
  unfold sub_99NNNYYYNNYYYP
  exact sub_99NNNYYYNNYYYJoin sub_99NNNYYYNNYYYPN_ok_lit sub_99NNNYYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_99NNNYYYNNYYYTrie) [] sub_99NNNYYYNNYYYP))

private theorem sub_99NNNYYYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591623 8 0 sub_99NNNYYYNNYYY = true := by
  exact sub_99NNNYYYNNYYYPin sub_99NNNYYYNNYYYP sub_99NNNYYYNNYYYP_ok_lit

private noncomputable def sub_99NNNYYYNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_99NNNYYYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591622 7 0 sub_99NNNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNYY : AttachEnum :=
  (.split 0 sub_99NNNYYYNNYYY sub_99NNNYYYNNYYN)

private theorem sub_99NNNYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591622 7 1 sub_99NNNYYYNNYY = true := by
  unfold sub_99NNNYYYNNYY
  exact joinPieces sub_99NNNYYYNNYYN_ok_lit sub_99NNNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591620 6 1 sub_99NNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_99NNNYYYNNY : AttachEnum :=
  (.split 1 sub_99NNNYYYNNYY sub_99NNNYYYNNYN)

private theorem sub_99NNNYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591620 6 3 sub_99NNNYYYNNY = true := by
  unfold sub_99NNNYYYNNY
  exact joinPieces sub_99NNNYYYNNYN_ok_lit sub_99NNNYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_99NNNYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591616 5 3 sub_99NNNYYYNNN = true := by decide +kernel

private noncomputable def sub_99NNNYYYNN : AttachEnum :=
  (.split 2 sub_99NNNYYYNNY sub_99NNNYYYNNN)

private theorem sub_99NNNYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591616 5 7 sub_99NNNYYYNN = true := by
  unfold sub_99NNNYYYNN
  exact joinPieces sub_99NNNYYYNNN_ok_lit sub_99NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYYN : AttachEnum :=
  (.split 3 sub_99NNNYYYNY sub_99NNNYYYNN)

private theorem sub_99NNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591616 5 15 sub_99NNNYYYN = true := by
  unfold sub_99NNNYYYN
  exact joinPieces sub_99NNNYYYNN_ok_lit sub_99NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYY : AttachEnum :=
  (.split 7 sub_99NNNYYYY sub_99NNNYYYN)

private theorem sub_99NNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591616 5 143 sub_99NNNYYY = true := by
  unfold sub_99NNNYYY
  exact joinPieces sub_99NNNYYYN_ok_lit sub_99NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_99NNNYYN : AttachEnum :=
  (.split 7 (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 9578097678568652441361076060880952983527706208311378023)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 (.cover [(1,33554560),(1,16777232),(1,72),(1,67174400)])) (.split 6 (.done 7 (.cover [(1,8388624),(1,33587328),(1,16777472)])) (.split 4 (.done 7 (.cover [(1,1024),(1,134217736),(1,33685504),(1,67174400)])) (.split 7 (.done 7 (.cover [(1,4718592),(1,8388608),(1,16640),(1,16777728)])) (.split 14 (.done 7 (.cover [(1,8392704),(1,16809984),(1,73728),(1,4194304)])) (.split 15 (.done 7 .triv) (.split 13 (.done 7 (.cover [(1,33554434),(1,9441280),(1,16779264)])) (.split 24 (.done 7 .triv) (.split 12 (.done 7 (.cover [(1,2098176),(1,2052),(1,33816576),(1,67108864)])) (.split 8 (.done 7 (.cover [(1,512),(1,65537),(1,2359296),(1,4718592),(1,8388608)])) (.split 11 (.done 7 (.cover [(1,1024),(1,4718600),(1,33685504),(1,67108864),(1,134217728)])) (.split 25 (.done 7 (.cover [(1,1024),(1,67174400),(1,8912904),(1,134217728)])) (.split 26 (.done 7 .triv) (.split 27 (.done 7 .triv) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 115777791725295381520374519770883228090321038645719792123341641599855014194882105985382343761510119035907270837919482904496793448990624696494208459474993158139342529611685093284945582753766770551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 21 (.done 7 (.cover [(1,1),(1,512),(1,9437184),(1,4718592),(1,268435456)])) (.split 23 (.done 7 (.cover [(1,2),(1,512),(1,1024),(1,65537),(1,4325376)])) (.split 16 (.done 7 (.cover [(1,2),(1,4),(1,512),(1,1024),(1,4325376),(1,262144)])) (.split 17 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 11078232462552623745791977373450063811922336131142633966541046358055345580646105525080037557038690646433247070894384650853529257710242038903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 2 (.done 7 (.cover [(1,1),(1,2),(1,512),(1,1024),(1,4456448),(1,524288)])) (.split 22 (.done 7 .triv) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50633653786170399316974503883101267996724146243828178696359644647197754405603000527001046406266787196768927385362603133069734174369671539163646772491573390834313517222532286071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))))) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_99NNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591360 4 159 sub_99NNNYYN = true := by decide +kernel

private noncomputable def sub_99NNNYY : AttachEnum :=
  (.split 8 sub_99NNNYYY sub_99NNNYYN)

private theorem sub_99NNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 591360 4 415 sub_99NNNYY = true := by
  unfold sub_99NNNYY
  exact joinPieces sub_99NNNYYN_ok_lit sub_99NNNYYY_ok_lit (by rfl)

private noncomputable def sub_99NNNYN : AttachEnum :=
  (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 392702175367866250016198005184582399707307079444472070247)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 401770313119446282786438538146806275987720306775)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 6427752248889605824028822953157206721860415106048460795215991)) (.skipNonCanon false 27)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 785020841099710817043611802416948805970665277342221336679)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)])))

private theorem sub_99NNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 590848 3 447 sub_99NNNYN = true := by decide +kernel

private noncomputable def sub_99NNNY : AttachEnum :=
  (.split 9 sub_99NNNYY sub_99NNNYN)

private theorem sub_99NNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 590848 3 959 sub_99NNNY = true := by
  unfold sub_99NNNY
  exact joinPieces sub_99NNNYN_ok_lit sub_99NNNYY_ok_lit (by rfl)

private noncomputable def sub_99NNNN : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 3065739384162395507990383010320978691103894412209619047)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1177052368050505681531614252641592589137517870329901547623)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 11972840495539840933978374224677559510666176478380135)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5710450922958788445792686425889661596686352471)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,2),(1,17),(1,68),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,256)])))

private theorem sub_99NNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 589824 2 1023 sub_99NNNN = true := by decide +kernel

private noncomputable def sub_99NNN : AttachEnum :=
  (.split 10 sub_99NNNY sub_99NNNN)

private theorem sub_99NNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 589824 2 2047 sub_99NNN = true := by
  unfold sub_99NNN
  exact joinPieces sub_99NNNN_ok_lit sub_99NNNY_ok_lit (by rfl)

private noncomputable def sub_99NN : AttachEnum :=
  (.split 11 sub_99NNY sub_99NNN)

private theorem sub_99NN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 589824 2 4095 sub_99NN = true := by
  unfold sub_99NN
  exact joinPieces sub_99NNN_ok_lit sub_99NNY_ok_lit (by rfl)

private noncomputable def sub_99N : AttachEnum :=
  (.split 13 sub_99NY sub_99NN)

private theorem sub_99N_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 589824 2 12287 sub_99N = true := by
  unfold sub_99N
  exact joinPieces sub_99NN_ok_lit sub_99NY_ok_lit (by rfl)

noncomputable def sub_99 : AttachEnum :=
  (.split 14 sub_99Y sub_99N)

private theorem sub_99_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 589824 2 28671 sub_99 = true := by
  unfold sub_99
  exact joinPieces sub_99N_ok_lit sub_99Y_ok_lit (by rfl)

theorem sub_99_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 589824 2 28671 sub_99 = true := by rw [forb0Lit_eq]; exact sub_99_ok_lit

end CertAttachK13L29
