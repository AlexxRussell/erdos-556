module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertCond7K13L29_M15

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

private noncomputable def sub_13Y : AttachEnum :=
  (.split 12 (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 10636420129602715381398149881364152391)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2854495396045764332713737758751968087113531479)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5337681194095987666366948299642044487)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 5338981190912839494368856652289998919)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 16615472322675987071924590272791445575)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18))))) (.split 7 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 31901472547886228911260502748836593735)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2854495388259895343171405270064672058982662231)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.skipNonCanon true 21)) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 33697902383085827830030204983)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 10636420130222894326572224270221901895)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2854495430712114972057167159001468117088338007)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 42837840571039057348446182640779335)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 187571757615532291535517771917099079)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5337681930979832899801924856092622919)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 91250724457555287239159838872276369479)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.skipNonCanon true 3))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 127886272609875475817163883280058875975)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 186756858171646093841526662047650480199)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 3211481663531789132713440517753015141289820247)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 170655222874777907851840782495694520391)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 12934519594707174688517017230923425292608929879)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))) (.skipNonCanon true 6))))) (.split 10 (.split 9 (.split 8 (.split 7 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 703826223788089246302403557138547277895)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365375409348681657844395501041927005956519428183)) (.skipNonCanon false 26)) (.skipNonCanon false 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11417981541647740544419203141765077176858706007)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 3211307308588472604923985044917614220407734359)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365743371653756816782381795870903981361478172759)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 196159429231202433079882406351144688879039100883674792039)) (.skipNonCanon false 19)) (.skipNonCanon false 19))))) (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5708991474650063941087277164637128242678202455)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 1532495546574890542144032583432478912955160912704634983)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2865645768645070883119601751162528602538377303)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 356822998304273856897583079226711167272484951)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365743371653758115807334529684087856950562259031)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18)))))) (.split 8 (.split 7 (.split 5 (.skipNonCanon true 21) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1044108590783195307775544029781135130695)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365732221612140514735617877922992233345131675735)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 351170613762039187960139620553513500743)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854495470981032882608707471586826268079292503)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 185899012241129891860367241855307576599786815575)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365743371644826107401676274652582798717391208535)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon true 2))))) (.split 7 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854496066994476621789418658806055356188459095)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 191562353655577076477903210783206180701638597052334183)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 5708990814067266606963098286840464069215125591)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4)))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 23261489946708281635816247289465733191)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 703826264427056709687410339976318746695)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 1645504753672197216310603011395647579769968981353178419958317175)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 681230646246491888549386706124792856647)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2854495397106311885047129184973254382394212439)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854495385744288603718716397434711107170205783)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 8931449132909894095161296820468590590181769303)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3256553027194530987827227879414350232339476733540434023)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 105415135706456249737815635027603894962985594925441395386529022071)) (.skipNonCanon false 19)) (.skipNonCanon false 19)))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 2854495387426552196422349285098141272473665623)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8563486241307710935808659299153639006658363479)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 1748348788408991623354794735578588400161780002266901270611034231)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 48531102569596397194017692804215996487)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 8608109937287869708936640059458622469825953879)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356828389653024721830738787957784060866068567)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 35079251300351918435002152434862096207503404564583)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.skipNonCanon true 3)))))) (.split 8 (.split 7 (.split 6 (.skipNonCanon true 9) (.split 5 (.skipNonCanon true 9) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11774794146967401764546128427311084887351492695)) (.skipNonCanon false 26)) (.skipNonCanon true 9)) (.split 1 (.split 0 (pinCover (nat_lit 822752475011594200232666752916556762164529865852367827273973879)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 5 (.skipNonCanon true 9) (.skipNonCanon false 12)) (.skipNonCanon false 12))) (.skipNonCanon false 12)))))

private theorem sub_13Y_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1474560 4 6143 sub_13Y = true := by decide +kernel

private noncomputable def sub_13NY : AttachEnum :=
  (.split 11 (.split 10 (.split 9 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 16726239468834248694048836057824923524005975)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 16726239468834307414031443596174139147550807)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5986310714871199917281747206658765524791686089146471)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 365375409332772521129303244881946074294075326551)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365378202370393477477310927118520292474886291543)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon false 17)) (.skipNonCanon false 17))))) (.split 9 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 10425220520474499697254080015695943)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 191416863470836814768083052910025572423)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32699008777771731920294226653474123219031)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 17127015876589853379720913699977847641212321879)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159440922846888883294622052085721798256131359162499175)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 174231218186800005148808282196273936203863)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2860244796431396407532776197315087171442638935)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 11612182543109295051117328705583210102871)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 16)))))) (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 680572522347882274241012695880551563335)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365376106231020972456431348413657469187359440983)) (.skipNonCanon false 26)) (.skipNonCanon false 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 16725729040142335870570530319854494241783895)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 196159429230851196358956324870665186688221781682886279271)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6130017604881048318342660608595604022308075574086598759)) (.skipNonCanon false 26)) (.skipNonCanon false 18)) (.skipNonCanon false 18))))) (.split 7 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11151053836401851644208811652032874743791703)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 12134393661885419868223589316194185511401095255)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2854495757598599468679288633895718007750066263)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 1333122313016383931174958791439876167)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32597321139908780090014724108954566727)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 365376193360018311283276262856198783699268337751)) (.skipNonCanon false 26)) (.skipNonCanon false 20))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 340961300361995296132495603817117843527)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 11418003320429209240224716371102426599701807191)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32752292047048786739016432667888152805463)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 196159429253731760933313358068088813718003169626229375079)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.skipNonCanon true 3))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 85095986037907239154811589368610226247)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2854496429027242333948495748602317462604087383)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 2854670333167083420321048986383289514591518807)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.skipNonCanon true 6))))))

private theorem sub_13NY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445888 4 3839 sub_13NY = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part1 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32675082592444264517089086204919914496087)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 17138122685087821283506993894341972989003038807)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1532495906241319973145839713377607800572672816259989607)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))

private theorem sub_13NNYYYY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445640 8 7 sub_13NNYYYY_part1 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part3 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 3 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457108181484148660354800451651566735243136227091976458825750812869446065770198848600320519641268518086981450846142924407)) (pinCover (nat_lit 58656316606321282995245771804925653232147663556114597075686465903128275525980713474407758601116145267233275325650303115970297002199245426132175474800142671010897395707809039991))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552194010889664340644335203907796121758681697249127990055234831364176719717032430974535031)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833932084121387195067617163591118844372318882715177157612769181315462985881360722505174395147610820521823449522407218697585855319705207)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457108181484148660354800451651566735243136227091976458825750812869446065770198848600320519641268518086981450846142924407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457562553007764603276848993707358893258048348169122713628952017218568854196466884256193910260936076909661756117954528887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261802294228030377408554727428081056016072004695192695005566187675905544764296769408904990133224498564257154633185185704417471883091907574764111175659751031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457108181484148660354800451651566735243132521801659970780405557144591307780920936467290703843239062104184596067358279287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256105208877171843326273171582361315855582622210117071905492024700211116086498082986987161195026964053974352797737714744966252966014712202030599399514968360567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400453372217464034560577606605774129279827507018624313061304043343613467730124317264121436818300230535333816631159368938342150116851517047)) (pinCover (nat_lit 116343636874950099878037389456748045925753573892431283184449947036439441911408135606620630802066940857516367405040940231830094357093940899161738510333267570884130422089023854423239633144428627831))) (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400453372217464034560577606605774129279827507018624313061304043343613467730124317264121436818300230535333816631159368938342150116851517047)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400407945490362982660111986751656476506864725245789034083981025285537896955942902418004519327333124739686426386818508568174584932466886263)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400453372217464034560577606605774129279827507018624313061304043343613467730124317264121436818300230535333816631159368938342150116851517047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400453372217464034560735217035467311957150201165964907634698995197435877732184563045071604999965926752292740903674888923337656886195586679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378855959299666868527535244162478030035275597283150874274136641115072114500529522282485783716815289190960716557669934022323356478384589535802367373674103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697400453372217464034560577606605774129279827507018624312939917085705266834079015895913774104352893283002051672957690792675786600186800965239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297202048045903532964440996401800844615797582362812449743845732064257011963059460625326094880998260999142826205616495411224989771962438123196194737829515646666359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017747132041866043167566683740490174004264772538479696107731981788681096163001278582973685787368854914286472548291639801462592404930393726560199816312429676151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457265943423020942937652409111712042535424687680815589334244520595315895526172873530245683018857027036364322263341926007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668181942687683413878943750952525117547100052800359503411529701772846808675883642227071013713068087853127362442518952082937166537614682655985163063872846824549413991962838647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651217369370273054156962117402285284772598736234385276888424507572189428396087222337905058342210758977597836154610002615071050490348368496247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445636 8 3 sub_13NNYYYY_part3 = true := by decide +kernel

private def sub_13NNYYYY_part6_trie : Trie := ⟨12144745703518594975149619796236376778456448682572869204363071688869523931028607327923588207874036688759806922626442459496701005578632214667322106132414272261654698436020599435065158613456695592433783631671491118135499251088475584451387808050351649971407462782562550565673780682598771074304496381453690212605002651994023162290243916765579034743089026793907444212928396185199550093382493239774896758264807534739566814239105900598369030679670445270536226135732077435315162929146866421769141348602448406193942648⟩

private noncomputable def sub_13NNYYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 8192 1 55296 sub_13NNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 32768 1 212992 sub_13NNYYYY_part11 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 16384 1 69633 sub_13NNYYYY_part13 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 65536 1 131073 sub_13NNYYYY_part15 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 4096 1 264194 sub_13NNYYYY_part17 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 33554432 1 92274689 sub_13NNYYYY_part19 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 8388608 1 23068704 sub_13NNYYYY_part21 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 16777216 1 71303184 sub_13NNYYYY_part23 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 4194304 1 3145792 sub_13NNYYYY_part25 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 16 1 108 sub_13NNYYYY_part27 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 32 1 200 sub_13NNYYYY_part29 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 8 1 262150 sub_13NNYYYY_part31 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part33 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 64 1 1048960 sub_13NNYYYY_part33 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21989083500655794430747629207732085242447771269531031955131023386682764487785546884996583823253809181651337244860857035086150618035156475655119272094106977655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_13NNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 128 1 3670787 sub_13NNYYYY_part35 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part37 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 2097152 1 1573635 sub_13NNYYYY_part37 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part39 : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (pinCover (nat_lit 266297610791512381530095507425317115741051403524539796541135852791179763054803859865007484065478779800595220352193517441131513313123885010391401344873599156839756432011715894764272067893580404144888351698884888695))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552193995475392472459952139265511173368718797839510672269609643456718657643978447062041975)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420939515414454048096420251781589026575506459966784583956959230402318761047025303614847033670030723191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658344265772753232628569612668046285981654837375999076757599718603524718368556023954599779926687471447134050929013655045115408135762108028971278113491257463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277031620331475698866920869982797280854447036494685211463415949712878891775370308214327848789831580422782198049066606620411204709958843779165850490634379616038014405654266383582741371977110467512439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (pinCover (nat_lit 57537563716133759414967111414826400572829987700633535433929968420882964135098646980527180335034159247908407557119819978045110268207276178984717122013968996462648928931577136759))) (.split 26 (pinCover (nat_lit 25443268127214731337323098150119321917372846350741658007093261374598099954263119757591134344720747648616087704771964782383546880663088048715696350906116408695)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769012839223395400139490704650944770816706459202960078625439375756461269563846490533202181448095278427610255946736027485049756049935264183944567)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014373943361750398726617000495567642375125560950193185789566290126415777734093226731541752334686795308013900502053937001892424622384911418743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809384252567153535251248292807052261261981956315613654309322258185126129741930737023426696692273186167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 256 1 68945415 sub_13NNYYYY_part39 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part40 : AttachEnum :=
  (.split 20 (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017747132041866043167755730298606151184859253859297732346204204772570003070587473073989258607758127929794710976733861549365226971083520258757257059791799518839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9380680658744525582766914436461271978322144729251614427487388141608094236864838412345377756592262966968838193100143958921078326966387803255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126754980589593504044057478023848713736195408366103161583091361174152239576098182674597822536278153289818717780197649254598074571583893873022253908759265478263)) (pinCover (nat_lit 21667281137219881772994490145357008791067150971626455112215911352406481905013669783024116006783174707901153563209597015595756764574837460283339567177364931959))) (.split 19 (pinCover (nat_lit 58656333589411332126754980589593504044057478023848713736195408366103161583091361174152239576098182674597822536278153289818717780197649254598074571583893873022253908759265478263)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433154611035551488498664999320047008033175090159424946305423303832821139374667025516360804462316811163415463332224800323680893746859067500014512433724158552950334566815310942986662564015022393591927)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344406726764195716189676689648165316436317811464216854270237023234838430573907492890843746106130226281185027358092054078516503386148401150902848221274279584771664496342385362807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126754980589593504044057478023848713736195408366103161583091361174152239576098182674597822536278153289818717780197649254598074571583893873022253908759265478263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126754980589593504044057478023848713736195565976532854765768683868299580170671577655400108967375456987574810024926477643761486533240769307611175819057215112823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126754980589593504044057478023848713736195408366103161583091361174152239576098182674597822536278153289818717780197649254598074571583893873022253908759265478263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297202055481489555313787653426452475865499217193571947131299543597924145578322497503957349090066809028115380801959874760249052512717390857700278649588158060627575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (pinCover (nat_lit 50703356926438273973117628100048107622553971954006997401766724126458448819871464460654121114681415127650576932633860985883943028730681900092892012821055608521226524117673969271))) (.split 26 (pinCover (nat_lit 25438129723069693014899357779143250788251585835602481614279413006699168820025328668378170047427400603416110106457862951413392125744045633675530584048340764023)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279617195823469126288054280538142188397453563743297488430989008512619858580573697183816284717496159230632260731742416595352363173057898988136050727336650450620500133658030969781891864530913143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25438129723069693014899747050049836517683432783993633290038408508759678598153212909252999622600582938835649508358448369760006987192992834102485757698215445879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882863054437111283872822436222584747942528004875601101140328052521472853708267886859511004165510714889432981535698847351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192390145297205494643742968320210414688151137968821904490649851387817647736492068582899768424692545888620139847809757120480909115607929079944115406467740195940873051440759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_13NNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 69078535 sub_13NNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part38 : AttachEnum :=
  (.split 8 sub_13NNYYYY_part39 sub_13NNYYYY_part40)

private theorem sub_13NNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 69078791 sub_13NNYYYY_part38 = true := by
  unfold sub_13NNYYYY_part38
  exact joinAttachSplit sub_13NNYYYY_part40_ok_lit sub_13NNYYYY_part39_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part36 : AttachEnum :=
  (.split 21 sub_13NNYYYY_part37 sub_13NNYYYY_part38)

private theorem sub_13NNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71175943 sub_13NNYYYY_part36 = true := by
  unfold sub_13NNYYYY_part36
  exact joinAttachSplit sub_13NNYYYY_part38_ok_lit sub_13NNYYYY_part37_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part34 : AttachEnum :=
  (.split 7 sub_13NNYYYY_part35 sub_13NNYYYY_part36)

private theorem sub_13NNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71176071 sub_13NNYYYY_part34 = true := by
  unfold sub_13NNYYYY_part34
  exact joinAttachSplit sub_13NNYYYY_part36_ok_lit sub_13NNYYYY_part35_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part32 : AttachEnum :=
  (.split 6 sub_13NNYYYY_part33 sub_13NNYYYY_part34)

private theorem sub_13NNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71176135 sub_13NNYYYY_part32 = true := by
  unfold sub_13NNYYYY_part32
  exact joinAttachSplit sub_13NNYYYY_part34_ok_lit sub_13NNYYYY_part33_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part30 : AttachEnum :=
  (.split 3 sub_13NNYYYY_part31 sub_13NNYYYY_part32)

private theorem sub_13NNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71176143 sub_13NNYYYY_part30 = true := by
  unfold sub_13NNYYYY_part30
  exact joinAttachSplit sub_13NNYYYY_part32_ok_lit sub_13NNYYYY_part31_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part28 : AttachEnum :=
  (.split 5 sub_13NNYYYY_part29 sub_13NNYYYY_part30)

private theorem sub_13NNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71176175 sub_13NNYYYY_part28 = true := by
  unfold sub_13NNYYYY_part28
  exact joinAttachSplit sub_13NNYYYY_part30_ok_lit sub_13NNYYYY_part29_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part26 : AttachEnum :=
  (.split 4 sub_13NNYYYY_part27 sub_13NNYYYY_part28)

private theorem sub_13NNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 71176191 sub_13NNYYYY_part26 = true := by
  unfold sub_13NNYYYY_part26
  exact joinAttachSplit sub_13NNYYYY_part28_ok_lit sub_13NNYYYY_part27_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part24 : AttachEnum :=
  (.split 22 sub_13NNYYYY_part25 sub_13NNYYYY_part26)

private theorem sub_13NNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 75370495 sub_13NNYYYY_part24 = true := by
  unfold sub_13NNYYYY_part24
  exact joinAttachSplit sub_13NNYYYY_part26_ok_lit sub_13NNYYYY_part25_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part22 : AttachEnum :=
  (.split 24 sub_13NNYYYY_part23 sub_13NNYYYY_part24)

private theorem sub_13NNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 92147711 sub_13NNYYYY_part22 = true := by
  unfold sub_13NNYYYY_part22
  exact joinAttachSplit sub_13NNYYYY_part24_ok_lit sub_13NNYYYY_part23_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part20 : AttachEnum :=
  (.split 23 sub_13NNYYYY_part21 sub_13NNYYYY_part22)

private theorem sub_13NNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 100536319 sub_13NNYYYY_part20 = true := by
  unfold sub_13NNYYYY_part20
  exact joinAttachSplit sub_13NNYYYY_part22_ok_lit sub_13NNYYYY_part21_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part18 : AttachEnum :=
  (.split 25 sub_13NNYYYY_part19 sub_13NNYYYY_part20)

private theorem sub_13NNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134090751 sub_13NNYYYY_part18 = true := by
  unfold sub_13NNYYYY_part18
  exact joinAttachSplit sub_13NNYYYY_part20_ok_lit sub_13NNYYYY_part19_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part16 : AttachEnum :=
  (.split 12 sub_13NNYYYY_part17 sub_13NNYYYY_part18)

private theorem sub_13NNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134094847 sub_13NNYYYY_part16 = true := by
  unfold sub_13NNYYYY_part16
  exact joinAttachSplit sub_13NNYYYY_part18_ok_lit sub_13NNYYYY_part17_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part14 : AttachEnum :=
  (.split 16 sub_13NNYYYY_part15 sub_13NNYYYY_part16)

private theorem sub_13NNYYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134160383 sub_13NNYYYY_part14 = true := by
  unfold sub_13NNYYYY_part14
  exact joinAttachSplit sub_13NNYYYY_part16_ok_lit sub_13NNYYYY_part15_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part12 : AttachEnum :=
  (.split 14 sub_13NNYYYY_part13 sub_13NNYYYY_part14)

private theorem sub_13NNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134176767 sub_13NNYYYY_part12 = true := by
  unfold sub_13NNYYYY_part12
  exact joinAttachSplit sub_13NNYYYY_part14_ok_lit sub_13NNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part10 : AttachEnum :=
  (.split 15 sub_13NNYYYY_part11 sub_13NNYYYY_part12)

private theorem sub_13NNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134209535 sub_13NNYYYY_part10 = true := by
  unfold sub_13NNYYYY_part10
  exact joinAttachSplit sub_13NNYYYY_part12_ok_lit sub_13NNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part8 : AttachEnum :=
  (.split 13 sub_13NNYYYY_part9 sub_13NNYYYY_part10)

private theorem sub_13NNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134217727 sub_13NNYYYY_part8 = true := by
  unfold sub_13NNYYYY_part8
  exact joinAttachSplit sub_13NNYYYY_part10_ok_lit sub_13NNYYYY_part9_ok_lit (by rfl)

private theorem sub_13NNYYYY_part6_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYY_part6_trie [1445635] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445635 9 0 (.pin (.branch (some sub_13NNYYYY_part6_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNYYYY_part6 : AttachEnum :=
  (.pin (.branch (some sub_13NNYYYY_part6_trie) [] sub_13NNYYYY_part8))

private theorem sub_13NNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445635 9 0 sub_13NNYYYY_part6 = true := sub_13NNYYYY_part6_branch sub_13NNYYYY_part8 sub_13NNYYYY_part8_ok_lit

private noncomputable def sub_13NNYYYY_part41 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYYYY_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445634 8 0 sub_13NNYYYY_part41 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part5 : AttachEnum :=
  (.split 0 sub_13NNYYYY_part6 sub_13NNYYYY_part41)

private theorem sub_13NNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445634 8 1 sub_13NNYYYY_part5 = true := by
  unfold sub_13NNYYYY_part5
  exact joinAttachSplit sub_13NNYYYY_part41_ok_lit sub_13NNYYYY_part6_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part42 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYYYY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445632 7 1 sub_13NNYYYY_part42 = true := by decide +kernel

private noncomputable def sub_13NNYYYY_part4 : AttachEnum :=
  (.split 1 sub_13NNYYYY_part5 sub_13NNYYYY_part42)

private theorem sub_13NNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445632 7 3 sub_13NNYYYY_part4 = true := by
  unfold sub_13NNYYYY_part4
  exact joinAttachSplit sub_13NNYYYY_part42_ok_lit sub_13NNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY_part2 : AttachEnum :=
  (.split 2 sub_13NNYYYY_part3 sub_13NNYYYY_part4)

private theorem sub_13NNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445632 7 7 sub_13NNYYYY_part2 = true := by
  unfold sub_13NNYYYY_part2
  exact joinAttachSplit sub_13NNYYYY_part4_ok_lit sub_13NNYYYY_part3_ok_lit (by rfl)

private noncomputable def sub_13NNYYYY : AttachEnum :=
  (.split 3 sub_13NNYYYY_part1 sub_13NNYYYY_part2)

private theorem sub_13NNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445632 7 15 sub_13NNYYYY = true := by
  unfold sub_13NNYYYY
  exact joinAttachSplit sub_13NNYYYY_part2_ok_lit sub_13NNYYYY_part1_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part1 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNYYYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445392 7 14 sub_13NNYYYN_part1 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part5 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367)) (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610528447784255812721459766698723394148518432410823950060650843601610474569682008565323127647360643699597242328854562423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343917861841844925919462487589913691113546656192603964194462723708490184958021251038285652670627698509175)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683230811601784621791080676850840006342548532452587541398214301736620212163040519346679688047894791543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115542650159311905805240021049220843577906932291556385663746089031865997680948151983798058725070585581300727464430870753917622165819986943629222148109031048823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139454255573670734814450743434319186493204751396760875204004919851776644774948468878669680189543416923511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925394930999058282555707732009343124382453429935474399072907074211659517192323532151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (pinCover (nat_lit 4075320416262973284742919611832605196937283459565753405889326408192701911446956825415365712314672306278988955965803463543))) (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324215666712684502501555024752270665799910036635815754027365474063864754815155681934229803833712420419392913346771473571036466931817166332298615)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406433002551950889177790347084505826290014688452513496917660202797109549506419475588019428618303183062391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324215666712684502501555024752270665799910036635815754027365474093507981972757211229052349320096715016970081257053058123590887569030458430784887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130475232394985059268101627102992068499184508380717864812190685506881831431203816537696665889669679240213592374048311303996511326047622464887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26))

private theorem sub_13NNYYYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445390 9 1 sub_13NNYYYN_part5 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part6 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352737204988372551237471056927809789675328734003707481147587773218474824516564134114176655026474014969969186402600027511)) (pinCover (nat_lit 25169964562446873640546450805746153741352737204988372551237471056927809789675328734003707481147587773218474824516564134114176655026474014969969186402600027511))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610519809656752963940940930957929955223784782460354461347500792528833901382310915026299392685348664649525994629458036343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640545656442014402900237036809446379758213690103630486505728105242518223432838928691445782135334158661632844998507705920540527386248234468727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101438270049138287488582424054511167236812817601186459861106487976432401678373661331025110673653149685210104658402572359149211234747876727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352727202977644352712138789561612493698167154008857269612389287076368607600252631617903896729760509942860414749413279095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133826486197274459395798740419030677132072136137372685611223562931267931199536425402776846601602528271245538618539352570302248181527915127236449449329706265139485290507431871853657197869233735543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352737204988372551237471056927809789675328734003707481147587773218474824516564134114176655026474014969969186402600027511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21830589880217521745537568364734482877054854278557179517688621971945037682073842214764320171990738551488476162740657920718930917954387664858783398918690506103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25170070127708130027561234677572025038690467708374069583603126548437979154500573941437661531586949783271289019262935166916792137852110048128816707312019375479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (pinCover (nat_lit 4075320416262973284742919611832605196937283459565753405889326408192701911446956825415365712314672306278988955965803463543))) (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324215666712684502501555024752270665799910036635815754027365474063864754815155681934229803833712420419392913346771473571036466931817166332298615)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 10845234875435372585850542547801255209924160104341136373365984926871654240532356092460995152732625880940761006901306885693051973385920250999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324215666712684502501555024752270665799910036635815754027365474093507981972757211229052349320096715016970081257053058123590887569030458430784887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 10845234875435372585850552549811983408449496709388037963808496376754038174309594991543492820031232453625010683071402345074058526672392619127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668957957144627691528352521041987674977370458837183542439078502489617556147720830610970409844117897663893294592551340233467270895063644906174544616763753847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25))

private theorem sub_13NNYYYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445388 8 1 sub_13NNYYYN_part6 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part4 : AttachEnum :=
  (.split 1 sub_13NNYYYN_part5 sub_13NNYYYN_part6)

private theorem sub_13NNYYYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445388 8 3 sub_13NNYYYN_part4 = true := by
  unfold sub_13NNYYYN_part4
  exact joinAttachSplit sub_13NNYYYN_part6_ok_lit sub_13NNYYYN_part5_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part7 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 8 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,2),(1,1024),(1,2048),(1,524288),(1,131073),(1,1048576)])) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367)) (pinCover (nat_lit 49961226144144350253453109222536126140420922802429189193389405966222696274317064427152407824272802758902029980506871705682516381262989032233040405592847433023689280159135368823))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610528447784255812721459766698723394148518432410823950060650843601610474569682008565323127647360643699597242328854562423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343917861841844925919462487589913691113546656192603964194462723708490184958021251038285652670627698509175)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683230811601784621791080676850840006342548532354699388725405651248598548726860525769955430520045241719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570040422018777049258724090190635640394206894718688394655555138067220078570275669367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115542650159311905805240021049220843577906932291556385663746089031865997680948151983798058725070585581300727464430870753917622165819986943629222148109031048823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350256738748783177339738642730047588785090487194052563812567961185705976184081483887702562046709037390739027000896221083475902319416940608489986188026757261100663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139454255573670734814450743434319186493204751396760875204004919851776644774948468878669680189543416923511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925394930999058282555707732009343124382453429935474399072907074211659517192323532151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (pinCover (nat_lit 116918119127332344564461415001192473790013186207334413299798193569004167038372915794044145722246621347000292848694843802542448752200504023342504853362079563028052207870075946021308225851396458359))) (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925394930999058282555707732009343124382453429935474399072907074211659517192323532151)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 4703370885225036008952901048791879236166646937187310187844478821112871036887556728318880264809678263079640967889199104887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925424574226215884085002554554829508677051007103384680657459628632296730484422018423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251971169910007608693908450177084590762497204111929360347908619339963186959858961028323145487032208458875978347321315620740076229115436130879861375449587624773207491245006934789306207784470391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115487626680237895064626128980186758731873111064030659170567520877681559950913647486768139990258662513474185448127542135552166848184149176077822674859244114737379198638106713188105052829042411383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130475232394985059268101627102992068499184508380717864812190685506881831431203816537696665889669679240213592374048311303996511326047622464887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNYYYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445384 7 3 sub_13NNYYYN_part7 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part3 : AttachEnum :=
  (.split 2 sub_13NNYYYN_part4 sub_13NNYYYN_part7)

private theorem sub_13NNYYYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445384 7 7 sub_13NNYYYN_part3 = true := by
  unfold sub_13NNYYYN_part3
  exact joinAttachSplit sub_13NNYYYN_part7_ok_lit sub_13NNYYYN_part4_ok_lit (by rfl)

private def sub_13NNYYYN_part11_trie : Trie := ⟨12252459197907149617068443057111004717112373163181429860695744981582785333918478702720601112602404126950521805933342631514866230956327606567833014601719036959645115731049654440705303103466494700804827628896580670446599940352631003833617209798167703482179037044694105050233639706910026062169121512630238960203649138113538155923799863754868130919991060391751866787706494671703705711754680402544443858163199303799008617139158621757412656969161244344260452913565782670729587987290007261101823712965560818877985016⟩

private noncomputable def sub_13NNYYYN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 65536 1 180224 sub_13NNYYYN_part14 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 16384 1 45056 sub_13NNYYYN_part16 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 32768 1 139264 sub_13NNYYYN_part18 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 8192 1 6144 sub_13NNYYYN_part20 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 4096 1 264196 sub_13NNYYYN_part22 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 32 1 16777432 sub_13NNYYYN_part24 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 64 1 8389008 sub_13NNYYYN_part26 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 16 1 33816588 sub_13NNYYYN_part28 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 128 1 5243648 sub_13NNYYYN_part30 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 4194304 1 28311552 sub_13NNYYYN_part32 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 8388608 1 52428800 sub_13NNYYYN_part34 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 16777216 1 100663296 sub_13NNYYYN_part36 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part38 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 33554432 1 67108865 sub_13NNYYYN_part38 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266307894684275469467832148354417626570524822022119769924515196887963038837203958060166827872757350030529551070906343657937953697200972183120733677927835080606988841377209858468352411995783054997769055857722853495)) (pinCover (nat_lit 50457943727129812436207773344943307050260646067086872972903101779987348519781362383978304372031244221001420583881424231745032809931296602404052132021537477665135179649220347511))) (.split 19 (pinCover (nat_lit 49963282924181796553340214448191125060968977041559670693274325445935419261050138578877942832427560619453156077084105917068946463888685444721744016680589805923078651394821260919)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 133826207796050536800304929365514651011982507907400160739764336712755648430815466187426555139043632556661610408855507518702372362765338933107413632328523124426000442283905751205373142591976376183)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614064197256153239966476326995721127148523105600989770773135229510868523460203979376119631994745307780456914259651513138175260122247465732164545736114742723237420678066762985963045730487792500962170597584140101104534001198453557623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266307894684275469467832148354417626570524822022119769924515196887963038837203958060166827872757350030529551070906343657937953697200972183120733677927835080606988841377209858468352411995783054997769055857722853495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115492639186692952760682949405612594831952641323623555299382155420225964493014977209859553468275019595316378983037535998334076764307799927714505782520266636937698418318825093650335188812473370487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266307894684275469467832148354417626570524822022119769924515196887963038837203958060166827872757350030529551070906267237083950411793458972000733892802850673182080701685453601331780952665680138639622519255674980471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115487339644768368990052254011700413368148584208825210773334818088810754554776124820484183231890321147724936419279412325559177344472324759613736577305429136924892327074656767247055520648211269495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 8 1 921094 sub_13NNYYYN_part40 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part42 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25115565041536663070092862332719090499782432388485065049814504880134661570354115105245518252777358692353655449509463668672183197595257779302153546717723821431)) (pinCover (nat_lit 25115565041536663070092862332719090499782432388485065049814504880134661570354115105245518252777358692353655449509463668672183197595257779302153546717723821431))) (.split 20 (pinCover (nat_lit 21684877235558536462097214654544706715361598757257010852103929634004049396367962788774347812293927056213966555431351363945119028095446284114029725911140730231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344657708559748417023919507315800496812887818113472185968915226773308838727565667757468145458006341874465321437685867496656587537653247606568228155246656179340919)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57912550073479153508178213509515548492941202358778480521983930774231539516879571186753660999927586344009916879203955270371350047348484008248007947644582371896393156977927325303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703251815224088011263197554607797870751809930761569662842640887828196098344975019388210276190640556139988922540454001371112781781652060200016959433975530034598637122947843703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133831304196680013894493153809154811601528231518991732025273716635978065122684714060085798027208873335856775721679754494892394362185831700357584737437759931838506348346532283925412912692866713463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25115565041536663070092862332719090499782432388485065049814504880134661570354115105245518252777358692353655449509463668672183197595257779302153546717723821431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57912550073479153507799330734207254786152043708654073684443399715775854647766757394052141512336248494883836598762823540614989417259432540574241989003869383543781172820141344375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 2097152 1 1836803 sub_13NNYYYN_part42 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part44 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820593220731620015199033279025754445103741198975675367365650544126714380218040606129763027441686137531983172646062474144410444775229748348791)) (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820593220731620015199033279025754445103741198975675367365650544126714380218040606129763027441686137531983172646062474144410444775229748348791))) (.split 20 (pinCover (nat_lit 116343079944896351928852064054332022400819842604837918227492659845275572957843458825952863906819011863873126450051812723775290772706544181307886490301553941369430850546755162602747850964754499447)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820592426367888264357917578630212452310717418022378044081703320635228896169731947047990334752503732059501840989543706049981002975075382790007)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820593220731620015199033279025754445103741198975675367365650544126714380218040606129763027441686134744390028022031439987273289224680889321335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820593220731620015199033733397278061046663247517731159523665456247791526472843807334112150230112405567639046036682141703233125080501559953271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636893663263525755655075655387877539331820593220731620015199033279025754445103741198975675367365529157169076033584389497708412680109220727796856745878357971411010733674750838769527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187038113884901326490370675957269638800461910034496313680503997442011588323650391073203762461555771908106060994741785377599632249736970779766657249340983498305000531541080542686044953446263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522619161258677991863865763374964937324770987779013891642626118292359808707622004063696927664332823057293817608745985134071682588058152888530322131759864073684599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 256 1 1836551 sub_13NNYYYN_part44 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part46 : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696092420644793284404556225329148356125916680586066754527601491065400956934992600491632476263271918563319487202911443508081552836107283531383)) (pinCover (nat_lit 57914322394324100234412198364333298632730804189624044440494251951583216549800149786962517471924617766001976595189060781695422647476638042607419110835828563697096550048026134135))) (.split 20 (pinCover (nat_lit 133541725247594204203362054734439425937759016863515959039868352757109086736138979762588565906544822020703461226238933085076721570235421130726584461895669688460160863015693482815755053862878775159)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696092420644793284404556225329148356125916680586066754527601491065400956934992600491632476263271918563319487202911443508081552836107283531383)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696093122684759835794233571104519306131246630416853092910139461434065503531524666768866281945907921401012158297209714035424176511167559698039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696092420644793284404556225329148356125916680586066754527601491065400956934992600491632476263271918563319487202911443508081552836107283531383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135279627252124656122547917319856450949507732421355613263893293886106021209074227232031884179748100519518267238234937469738805339705383013799834754986279485768637082054329545800967264356627187575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696092420644793284404556225329148356125916680586066754527601491065400956934992600491632476263271918563319487202911443508081552836107283531383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481407675583425275696092420644793284404556225329148356125916680586066754527601491065400956934992600491632476263271918563319487202911443508081552836107283531383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 67108864 1 1838595 sub_13NNYYYN_part46 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part50 : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269584727160512848543757827629854499403941480186322155386070455368032836417036774449014366318647661068339441643625393605837249042475568196327761618571182231829189132355212382842286458630734810703441781285257807991))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090537651874096928827300885339390957847979149510370848799477664079724985309396597598860435380225084944140384361291712375)) (pinCover (nat_lit 115488218419482278245782272428771149666706522213500981269502292991179234491216051680507020173964525133898940309102925909405555585000690905184631717276912493964792881753668768887758333030117148535)))) (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848543757827629854499403941357562027430129894904897157355849283454231189021116174910191709492413874710121198388515105110170302229692706077421984886622837040635510428825651643877388985821430339930231)) (pinCover (nat_lit 269584727160512848543757827629854499403941357562027430129894904897157355849283454231189021116174910191709492413874710121198388515105110170302229692706077421984886622837040635510428825651643877388985821430339930231))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214971760646553235797765794399723792455160042792625484185370459431406409816105104605915874117778358521721084325758820298899899204202661751)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254564468201116144942197943627045664848535718139731441224431543268410282817348538596917397276854641263001588395263808978610610847047203893443659347305731119232280969261352823)) (pinCover (nat_lit 265640184101411426121869210934658680224672596005319715544429388644909825768072575147451254190048260135898134585237568881374139406903051032947315097938174662833354875323015139333726687122511748057890348720578431095))) (.split 20 (pinCover (nat_lit 266297701089107374479015733813941241604967210498658853892420321340723921167252487627445565313084208629312150560377453940782363696304893733493703345122307976682205011264936389108318678407592941405453477126884296823)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254564468201116144942197943627045664848535718139731441224431543268410282817348538596917397276854641263001588395263808978610610847047203893443659347305731119232280969261352823)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848562092006130563154386729948464711522916730837583249232252788008085521015517375053584851680768556769505016485943423248967227087595336205572894018242485484460117727279639383423529765050655983077495)) (pinCover (nat_lit 269584727160512848543757506329610780742654004091107542014328662131927316039069537255670733024922991560703217729005891037849730636614099160209545195460438178110197993916799165031860063656058301763583807206838044791))) (.split 20 (pinCover (nat_lit 115487897119238559584495037863466214693121425530230825537566164695388483192109654021833329339591739145338124841278312934956626144372485624746499933706892114420616607368160843545182166149319624567)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848562092006130563154386729825840416797660555287112373751685034687867695670314902302708221731538806086020377625416052790941201555669471100763049715732967312712785869646660292490215309090801065199735)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848544042423238468534949333326213312134984026761574872983914132421751985432724011405863865118310251992991745457088137624215524893992242580172670715911718970245577380741430997704054362215425414072439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848543757827629854499403941480186322155386070455368032836417036774449014366318647661068339441643625389268156544748010216502319048666088705807819125154971954876106694664018330588273356085930633529463)) (pinCover (nat_lit 269584727160512848543757827629854499403941480186322155386070455368032836417036774449014366318647661068339441643625389268156544748010216502319048666088705807819125154971954876106694664018330588273356085930633529463))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090537651874096928827300885339390957847946007247997424960505280127596714126042701564037394644116674564058231935993907063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848543757827629854499403941357562027430129894904897157355849283454231189021116174910191709492413874705783517684220639758476293516740223600997974822645453783128774837031039239654958900126075715651703)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254564468201116144942197943627045663360267457945772586678785385770455224637208132581520027840554779338881082699114825347181952209590963060540336783292853321900961183262050167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115251546742044298116161052499393369010061585281297362757842449997594299673312587912978706809507791956921732429152559472880995383002587930264861358452783538552140723793541060824851935947274585975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585379299861555573760613022339435423165118610518949131319948320975413183037295203160570337173155741213081155741847879192811565310130828863040126374461350058989890056323440055565428418441749884461779510226913399)) (pinCover (nat_lit 311870562948578662054562425492247316016390250078069181467333089752664280625816479073114323129300833790925490446220832595840831627586878634760231403062912114174951164397993446186837935938362943360730548155200899191))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090517951171612182182745398989194402430111749144822982336408633383556106804633604208224609010451114279570375035384235895)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269585379299861555573760613022339435423165118610518949131320053886236669570052079074986441634510886244598778188107503370702980930135376065245458197909066812086946161349857165804633948628437697647235703948251826295)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254687121980372791387612626566344702227236961518171254664593216515589913489295201884558561750697311220578539759513147606093308329275268293837226993747789327120137433523685239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628507273648274612967211026765759423094095111188898063122208669704812855302293944472281374732689067538547751178466181848378520414110664147865742172932547014083317693487731258011954385070065527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585379299861555573760613022339435423165118610518949131319948320975413183037295203160570337173155741213081155741847879192811565310130828863040126374461350058989890056323440055565428418441749884461779510226913399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNYYYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 7 3 1969664 sub_13NNYYYN_part50 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part51 : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913738742536001360867061091743839084849555185232730045367967739597755111763388601471543685122880592933824121030458836775845862214579504469708279819419092535391432541861141658577270622038591351)) (pinCover (nat_lit 116913738742536001360867061091743839084849555185232730045367967739597755111763388601471543685122880592933824121030458836775845862214579504469708279819419092535391432541861141658577270622038591351))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090537651874096928827300885339390957847979149510370848799477664079724985309396597598860435380225084944140384361291712375)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913738742536001360867061091743839084849502005422033795156929986638441186371061629787572592441518000316353093283968365934684045492620098455906784623853069596119857353996238567641109063308740471)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913738742536001368566924284727254125978961634675878565226735626144469842489442231239126332276081798539158575001537733102457455943044985159490586246862050687063570137626300283926063813835687799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913738742536001368818243556225979975855973201945768468577017608019654014423278252550904772408573069210239496516468854531782087950953431559972810278736728785129680318910340810262631921490659191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913738742536001360867061091743839084849555185232730045367967739597755111763388601471543685122880592933824121030458836775845862214579504469708279819419092535391432541861141658577270622038591351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938413491925375866611529345703550624718160938290002515998615643598429023372810457619324503017556350526436343240825871709593160397032409475889267249867052209461220169855919523703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 3 2 1969664 sub_13NNYYYN_part51 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part49 : AttachEnum :=
  (.split 2 sub_13NNYYYN_part50 sub_13NNYYYN_part51)

private theorem sub_13NNYYYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 3 2 1969668 sub_13NNYYYN_part49 = true := by
  unfold sub_13NNYYYN_part49
  exact joinAttachSplit sub_13NNYYYN_part51_ok_lit sub_13NNYYYN_part50_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part52 : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 711546609271839892480529160243764928271563072382175444074561822902985981380613907030952922427372092046122141218552674124936798598828729960275675885251358003877276526389527950832312901662315727769958903492597026937573050199334521207)) (pinCover (nat_lit 711543671258438700874546821480415620132557711743727798111537070272071398862916838540387122165620888320805056349103503639399132109422881612214077283778027760026190539458363696653343313269303311690036760523565930331385216976731310455))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090537651874096928827300885339390957847979149510370848799477664079724985309396597598860435380225084944140384361291712375)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 711546609271839892480529160243764928271563072382175444074561700278691256124438356560077441859618771828296796016079923248306849369078046475636815357880899977851744600524423140988010392144143980438101270513506093623117090344416643447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614040692425996133686028278559673849796223525840123814059519178627166207172046346645152867690431626374550903863258205685088735179126502531963179530559420917245318669461931785689687046966857198635841132018935697038331064157183674743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265751973356208129676882003447316787056968229658632922869381503308293374457422869412564422834907175719969127015383362186054287311051185493767351228803460324383623254244679399433790319547427391491617092820005881975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 711546609271839892480529160243764928271563072382175444074561822902985981380613907030952922427372092046122141218552674124936798598828725622594971590786006309868563573907051526822248924279058221034367108880192804507487354844710242679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621562244807847735876030240677154322341905605942607435621123490530784810890695672831928989029056435775044939808563044772812542462278863244096247573608074843661224857760155108469209773503368091694915740909073873344569681655171447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585286027587116263035978426541181125574402448218399528005110026268448132749660119002111172501262826823710903839089864909622129797932152443217572083238393032358407888398344048215485713292701320929191771474298999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 1 1 1969668 sub_13NNYYYN_part52 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part48 : AttachEnum :=
  (.split 1 sub_13NNYYYN_part49 sub_13NNYYYN_part52)

private theorem sub_13NNYYYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 1 1 1969670 sub_13NNYYYN_part48 = true := by
  unfold sub_13NNYYYN_part48
  exact joinAttachSplit sub_13NNYYYN_part52_ok_lit sub_13NNYYYN_part49_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part53 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584094949823841592406110212265807475111630284679626598487376614941227270528152977794179988132043550671864287078786809601922723951637478869273744040469543810392181155436228540214493987778231870697372892238252151)) (pinCover (nat_lit 269584094949823841592406110212265807475111630284679626598487376614941227270528152977794179988132043550671864287078786809601922723951637478869273744040469543810392181155436228540214493987778231870697372892238252151))) (.split 20 (pinCover (nat_lit 115492673995883588001346908747104315653382820116257381779078911046232182353040793641338483655338529808896398936157062975150571092578400526322712405044253809222388198063742102813803059295179245431)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269584094949823841592406110212265807475111507660384901342311826144065746702774832759968834785659292674041915057328103324963062196581179452843741818175364733966089671637264481208356861008687298556241413037320374391)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116633284150293303029818838463999645132424885339503324981184297432142417987333336486826371558105343730271781053603184011037423872459919723013644483199882244152225504410266619192310826462941022071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581486539675087088375464442585163544919065454653089510826672053896694090533706866480211319203621572543036794252537393630498906079455236723669993067578302504260636587688461943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584094949823841592406110212265807475111630284679626598487376614941227270528152977794179988132043550671864287078782471921218429486285784860560791557993119800328203772178721804622699375374009440611677537613973623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584095106590499858018647089236521752923582054092934764839820935075003611683761394901295675818727467029981407930579745665068303241492559375649877678045867811029561459032459002705851601642709915788110526277552247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913464564855005403158513035040501121215018120961225567315956974891363209845329414971861267765985256946837847941073733748851290010041906867966849805149141400235594935532433691133582048487868279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 711546817483918055823545161484126188600994687100208336910531585030846404200296952331854244933913986667543773859573324787001144729211426975662410574754530814090092438972823643117718423840211822844339116181435592709375228289261570423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNYYYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 1969670 sub_13NNYYYN_part53 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part47 : AttachEnum :=
  (.split 0 sub_13NNYYYN_part48 sub_13NNYYYN_part53)

private theorem sub_13NNYYYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 1969671 sub_13NNYYYN_part47 = true := by
  unfold sub_13NNYYYN_part47
  exact joinAttachSplit sub_13NNYYYN_part53_ok_lit sub_13NNYYYN_part48_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part45 : AttachEnum :=
  (.split 26 sub_13NNYYYN_part46 sub_13NNYYYN_part47)

private theorem sub_13NNYYYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 69078535 sub_13NNYYYN_part45 = true := by
  unfold sub_13NNYYYN_part45
  exact joinAttachSplit sub_13NNYYYN_part47_ok_lit sub_13NNYYYN_part46_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part43 : AttachEnum :=
  (.split 8 sub_13NNYYYN_part44 sub_13NNYYYN_part45)

private theorem sub_13NNYYYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 69078791 sub_13NNYYYN_part43 = true := by
  unfold sub_13NNYYYN_part43
  exact joinAttachSplit sub_13NNYYYN_part45_ok_lit sub_13NNYYYN_part44_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part41 : AttachEnum :=
  (.split 21 sub_13NNYYYN_part42 sub_13NNYYYN_part43)

private theorem sub_13NNYYYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 71175943 sub_13NNYYYN_part41 = true := by
  unfold sub_13NNYYYN_part41
  exact joinAttachSplit sub_13NNYYYN_part43_ok_lit sub_13NNYYYN_part42_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part39 : AttachEnum :=
  (.split 3 sub_13NNYYYN_part40 sub_13NNYYYN_part41)

private theorem sub_13NNYYYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 71175951 sub_13NNYYYN_part39 = true := by
  unfold sub_13NNYYYN_part39
  exact joinAttachSplit sub_13NNYYYN_part41_ok_lit sub_13NNYYYN_part40_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part37 : AttachEnum :=
  (.split 25 sub_13NNYYYN_part38 sub_13NNYYYN_part39)

private theorem sub_13NNYYYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 104730383 sub_13NNYYYN_part37 = true := by
  unfold sub_13NNYYYN_part37
  exact joinAttachSplit sub_13NNYYYN_part39_ok_lit sub_13NNYYYN_part38_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part35 : AttachEnum :=
  (.split 24 sub_13NNYYYN_part36 sub_13NNYYYN_part37)

private theorem sub_13NNYYYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 121507599 sub_13NNYYYN_part35 = true := by
  unfold sub_13NNYYYN_part35
  exact joinAttachSplit sub_13NNYYYN_part37_ok_lit sub_13NNYYYN_part36_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part33 : AttachEnum :=
  (.split 23 sub_13NNYYYN_part34 sub_13NNYYYN_part35)

private theorem sub_13NNYYYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 129896207 sub_13NNYYYN_part33 = true := by
  unfold sub_13NNYYYN_part33
  exact joinAttachSplit sub_13NNYYYN_part35_ok_lit sub_13NNYYYN_part34_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part31 : AttachEnum :=
  (.split 22 sub_13NNYYYN_part32 sub_13NNYYYN_part33)

private theorem sub_13NNYYYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134090511 sub_13NNYYYN_part31 = true := by
  unfold sub_13NNYYYN_part31
  exact joinAttachSplit sub_13NNYYYN_part33_ok_lit sub_13NNYYYN_part32_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part29 : AttachEnum :=
  (.split 7 sub_13NNYYYN_part30 sub_13NNYYYN_part31)

private theorem sub_13NNYYYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134090639 sub_13NNYYYN_part29 = true := by
  unfold sub_13NNYYYN_part29
  exact joinAttachSplit sub_13NNYYYN_part31_ok_lit sub_13NNYYYN_part30_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part27 : AttachEnum :=
  (.split 4 sub_13NNYYYN_part28 sub_13NNYYYN_part29)

private theorem sub_13NNYYYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134090655 sub_13NNYYYN_part27 = true := by
  unfold sub_13NNYYYN_part27
  exact joinAttachSplit sub_13NNYYYN_part29_ok_lit sub_13NNYYYN_part28_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part25 : AttachEnum :=
  (.split 6 sub_13NNYYYN_part26 sub_13NNYYYN_part27)

private theorem sub_13NNYYYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134090719 sub_13NNYYYN_part25 = true := by
  unfold sub_13NNYYYN_part25
  exact joinAttachSplit sub_13NNYYYN_part27_ok_lit sub_13NNYYYN_part26_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part23 : AttachEnum :=
  (.split 5 sub_13NNYYYN_part24 sub_13NNYYYN_part25)

private theorem sub_13NNYYYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134090751 sub_13NNYYYN_part23 = true := by
  unfold sub_13NNYYYN_part23
  exact joinAttachSplit sub_13NNYYYN_part25_ok_lit sub_13NNYYYN_part24_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part21 : AttachEnum :=
  (.split 12 sub_13NNYYYN_part22 sub_13NNYYYN_part23)

private theorem sub_13NNYYYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134094847 sub_13NNYYYN_part21 = true := by
  unfold sub_13NNYYYN_part21
  exact joinAttachSplit sub_13NNYYYN_part23_ok_lit sub_13NNYYYN_part22_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part19 : AttachEnum :=
  (.split 13 sub_13NNYYYN_part20 sub_13NNYYYN_part21)

private theorem sub_13NNYYYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134103039 sub_13NNYYYN_part19 = true := by
  unfold sub_13NNYYYN_part19
  exact joinAttachSplit sub_13NNYYYN_part21_ok_lit sub_13NNYYYN_part20_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part17 : AttachEnum :=
  (.split 15 sub_13NNYYYN_part18 sub_13NNYYYN_part19)

private theorem sub_13NNYYYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134135807 sub_13NNYYYN_part17 = true := by
  unfold sub_13NNYYYN_part17
  exact joinAttachSplit sub_13NNYYYN_part19_ok_lit sub_13NNYYYN_part18_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part15 : AttachEnum :=
  (.split 14 sub_13NNYYYN_part16 sub_13NNYYYN_part17)

private theorem sub_13NNYYYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134152191 sub_13NNYYYN_part15 = true := by
  unfold sub_13NNYYYN_part15
  exact joinAttachSplit sub_13NNYYYN_part17_ok_lit sub_13NNYYYN_part16_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part13 : AttachEnum :=
  (.split 16 sub_13NNYYYN_part14 sub_13NNYYYN_part15)

private theorem sub_13NNYYYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134217727 sub_13NNYYYN_part13 = true := by
  unfold sub_13NNYYYN_part13
  exact joinAttachSplit sub_13NNYYYN_part15_ok_lit sub_13NNYYYN_part14_ok_lit (by rfl)

private theorem sub_13NNYYYN_part11_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYYN_part11_trie [1445383] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445383 9 0 (.pin (.branch (some sub_13NNYYYN_part11_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNYYYN_part11 : AttachEnum :=
  (.pin (.branch (some sub_13NNYYYN_part11_trie) [] sub_13NNYYYN_part13))

private theorem sub_13NNYYYN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445383 9 0 sub_13NNYYYN_part11 = true := sub_13NNYYYN_part11_branch sub_13NNYYYN_part13 sub_13NNYYYN_part13_ok_lit

private noncomputable def sub_13NNYYYN_part54 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNYYYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445382 8 0 sub_13NNYYYN_part54 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part10 : AttachEnum :=
  (.split 0 sub_13NNYYYN_part11 sub_13NNYYYN_part54)

private theorem sub_13NNYYYN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445382 8 1 sub_13NNYYYN_part10 = true := by
  unfold sub_13NNYYYN_part10
  exact joinAttachSplit sub_13NNYYYN_part54_ok_lit sub_13NNYYYN_part11_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part55 : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_13NNYYYN_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445380 7 1 sub_13NNYYYN_part55 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part9 : AttachEnum :=
  (.split 1 sub_13NNYYYN_part10 sub_13NNYYYN_part55)

private theorem sub_13NNYYYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445380 7 3 sub_13NNYYYN_part9 = true := by
  unfold sub_13NNYYYN_part9
  exact joinAttachSplit sub_13NNYYYN_part55_ok_lit sub_13NNYYYN_part10_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part56 : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_13NNYYYN_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445376 6 3 sub_13NNYYYN_part56 = true := by decide +kernel

private noncomputable def sub_13NNYYYN_part8 : AttachEnum :=
  (.split 2 sub_13NNYYYN_part9 sub_13NNYYYN_part56)

private theorem sub_13NNYYYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445376 6 7 sub_13NNYYYN_part8 = true := by
  unfold sub_13NNYYYN_part8
  exact joinAttachSplit sub_13NNYYYN_part56_ok_lit sub_13NNYYYN_part9_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN_part2 : AttachEnum :=
  (.split 3 sub_13NNYYYN_part3 sub_13NNYYYN_part8)

private theorem sub_13NNYYYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445376 6 15 sub_13NNYYYN_part2 = true := by
  unfold sub_13NNYYYN_part2
  exact joinAttachSplit sub_13NNYYYN_part8_ok_lit sub_13NNYYYN_part3_ok_lit (by rfl)

private noncomputable def sub_13NNYYYN : AttachEnum :=
  (.split 4 sub_13NNYYYN_part1 sub_13NNYYYN_part2)

private theorem sub_13NNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445376 6 31 sub_13NNYYYN = true := by
  unfold sub_13NNYYYN
  exact joinAttachSplit sub_13NNYYYN_part2_ok_lit sub_13NNYYYN_part1_ok_lit (by rfl)

private noncomputable def sub_13NNYYY : AttachEnum :=
  (.split 8 sub_13NNYYYY sub_13NNYYYN)

private theorem sub_13NNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445376 6 287 sub_13NNYYY = true := by
  unfold sub_13NNYYY
  exact joinPieces sub_13NNYYYN_ok_lit sub_13NNYYYY_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part2 : AttachEnum :=
  (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2854496151052447856800542485033522097096753239)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))

private theorem sub_13NNYYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445152 7 13 sub_13NNYYN_part2 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part4 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17138122693046152811576030704777442357846999127)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 17138122778117393897691054833761776903764967511)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 196159429235115516949316835389389437824561081472512295015)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))

private theorem sub_13NNYYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445128 7 7 sub_13NNYYN_part4 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part6 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 3 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342018096266034338741989131767680722667960108206858187867509281475692062072645610133194359)) (pinCover (nat_lit 58656316606321282995245665383907271309087138894221436137857961195555281908025546262079533883969275074480040855956319983823518896537253435719722464440349844985988590471799309943))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552194010889664340644335203907796121758681697249127990055234831364176719717032430974535031)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342018096266034338741989131767680722667960108206858187867509281475692062072645610133194359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342018096266034338741989131767680722667960108206858187867509281475692062072645610133194359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506760300188396273437155575865516290871120275201069945673159678581429374176858963952050334963889031880199464601002017395529123695002167477879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342017974875342461614846340070551672323793106359305575102512425617745212793837372692432503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309619547341908589235216470784702917751739545561957363627342618191662688837756359700813780652877396625837562992706347841976291269215863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256105102456153461403212646920468154917754117502544078287536857487882891369351212794233926725332980921827574692075722754553799955654919376005690594278958630519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054086355525424245400256840178195892027555608159454500209965697581254900443886889611626177157429611382065854418609440375)) (pinCover (nat_lit 116343636874950099878037389456748045925753573892431283184449947036439441911408135606620630802066940857516367405040940231830094357093940899161738510333267570884130422089023854423239633144428627831))) (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054086355525424245400256840178195892027555608159454500209965697581254900443886889611626177157429611382065854418609440375)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054076353514696046874920235131294301585046039446207824237636043153939464133595792512791440046341339907668242189583058551)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054086355525424245400256840178195892027555608159454500209965697581254900443886889611626177157429611382065854418609440375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228434529511019604018669503270942975225069664843733046092724248622998900541397975733458537735846405583583801259847618420575659722055861077623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054086355525424245400256840178195891906163064061654120708602775850870579000886554359899278626924391230104508652328257143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228599839894075255844054086355525424245400256840178195891906168650521107866558857276230907567978479942078344033483961035119510304488558888567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297202047879858216126972195788322702407607075871561369393961852493590171534638426876890910722030740840523143339080120997884066064322964393438638461533817404589687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017747132041866043167755730298606151184859263861308460544729541377616904661151369600340851917381566005572373745509562381590488475899111263631365772499735479927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457265943423020942937652409111712042535424687680815589334244520595315895526172873530245683018857027036364322263341926007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57914322394324100234848003688822393588044799473219791374139733917594310057510350113660961544674324345393546383033365587360140798613496522715032931219544217103723220638320756343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651406415928389031337556608725114049209596295823321085386574598589556594526099933429190959539428681557725732225578720152142216446535674300023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNYYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445124 7 3 sub_13NNYYN_part6 = true := by decide +kernel

private def sub_13NNYYN_part9_trie : Trie := ⟨12144745703518594975149574266721904234154752849035415780307270877894574355893840997882850880731644698612938273402914071006379759051579039054172015853661627723382031250745740737478527085552088225155486075909009672626894266105292260377957681105065941190749186157573699164834558299093252393929974212100687510871028903392985099693121294992024742252650599805041664579200752066187525847784709340517010976987411000373844830720402655821792303739972505213456494435491625123606708667917810634893468930685680934178566264⟩

private noncomputable def sub_13NNYYN_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 8192 1 55296 sub_13NNYYN_part12 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 32768 1 212992 sub_13NNYYN_part14 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 4096 1 280578 sub_13NNYYN_part16 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 16384 1 65539 sub_13NNYYN_part18 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 65536 1 132097 sub_13NNYYN_part20 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 8 1 262198 sub_13NNYYN_part22 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 32 1 8388816 sub_13NNYYN_part24 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 16 1 16908356 sub_13NNYYN_part26 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 64 1 5243264 sub_13NNYYN_part28 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part30 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 8388608 1 56623104 sub_13NNYYN_part30 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part32 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 4194304 1 19923200 sub_13NNYYN_part32 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part34 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 16777216 1 100665344 sub_13NNYYN_part34 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part36 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 33554432 1 67109889 sub_13NNYYN_part36 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part38 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 19 (.split 20 (.split 21 (pinCover (nat_lit 21989083500655794429073339171104951264009317782083853500124162452443542698408328599361498746357643929025202215170613004732440320964407083801119574456230544759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_13NNYYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 128 1 3670787 sub_13NNYYN_part38 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part40 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 2097152 1 1573635 sub_13NNYYN_part40 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part42 : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266297610791512381530095507425317115741051403524539796541135852791179763054803859865007484065478779800595220352193517507882126703640488622988647397470962171529943731864670011601610566764594569456990353490757159031))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552193995475421420923973234508963148510795345002203618722647027816633261570381975667606903)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517732107304534497937195562573627863856525606144318640037250483908480636991565494735464336725647383988630306993474246016328249569255569783650877717568593903093623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658344265772753232628569612668046285981654837375999076757599718603524718368556023954599779926687471447134050929013655045115408135762108028971278113491257463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277031620331475698866920869982797280854447036494685211463415949712878891775370308214327848789831580422782198049066606620411204709958843779165850490634379616038014405654266383582741371977110467512439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 57537563716133759414967111414826400572829987700633535433929968420882964135098646980527180335034159247908407557119819978045110268207276178984717122013968996462648928931577136759))) (.split 26 (pinCover (nat_lit 311933559600094166306601323094937881332425750392781853290641294662716380727121876290957471597517614854618044555439490718508488480665423240877916689392153784961873667385396466321997396021323705841024872013730351223)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122532290111723293094996610223586244453381239681319236714939636334534034077275735127394266734798484228626671946345476595109851367981089948798633324456818061547179291170882258807)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090017827198782697559961111895417413301806076082475648385714214271762548347117034809347683040842927744617284783982365565863669932920634299044670561185366818752375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090017829030128313943919902921535440626565435817147673430480131223621625678937706033392074519464537464540804713347088430010425681170180708766613238633894606604151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122547917319856450949998067510599365617478127778814172260832131734503182167488745924712791604179554714264878374846213188124922676741839100065367314741121946928718824815536375671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090017829030128313943919902921535440626565435817147673430480131223621625678937706033392074519464537464540804713347088430010065618749047850400691667240173371459447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090017829030128313943919902921535440626565435817147673430480131223621625678937706033392074519464537464540804713347088430010425681170180708766613238633894606604151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNYYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 256 1 68945415 sub_13NNYYN_part42 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part43 : AttachEnum :=
  (.split 20 (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017747132041866043167755730298606151184859253859297732346204204772570003070587473073989258607758127929696822824061052898877205307647340265180532802263949969015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 133541725247594204203362090673116090017829030128313943921863232186857886335710655256621393528866871140908041784835226304196913715112067334002372339029702867731958177487780134169914698695198705527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21667281137219881772994490145357008791067150971626455112215911352406481905135027362039204883648214697265439871390254775543030764704886459896063412498700961143))) (.split 19 (pinCover (nat_lit 58037986828474536713561301848205249877248912695230031542686148831641506333709468156629288512974687936071920529323370202345090591293436703579045102210640865235849444131677472375)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881773156552833119373860265113482684893105402978702671527644757789830037324299638247481122224075472938868882397270934276146485543987713760888183)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50085013939663204991912519311506584599886747215568440565052192377989962269089054122081371292905216747532551635292207626743951913931229997284549903403216367546144275511242196599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50085013939663204991912519311506584599886747215568440564183466947422286857469156742512041431885078279264101857391037524586861330247277487732050272546373406580957609960337376887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311870562948578662055181211426367518214379358148602955435165507781973436973045316866349928934532364782928895470719543358938411637683082199009134847495017494656855548767407779464618157849681396513801665736299055223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50085013939663204991912519311506584599886747215568440564183466947422286857469156742512041431885078279264101857391037524586861330247277487732050272546373406580957609960337376887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50088891892500865329650081887828145717243783121757509089438770968893735560756154938707819490667403804198550087868233050514250353388600465065768031903033255150576331548775745143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 135252296753250500351961899536313840122179036719445554035442548134321335138817413369480859118814894234051013165047517141174121955759481998012935819019086856406403064109919465742954984633220466551))) (.split 26 (pinCover (nat_lit 25438129723069693014899357779143250788251585835602481614279413006699168820025328668378170047427400603416110106457862951413392125744045633675530584048340764023)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279617195823469126288054280538142188397453563743297488430989008512619858580573697183816284717496159230632260731742416595352363173057898988136050727336650450620500133658030969781891864530913143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135252296753250500345054281923875307727605698850180249303204433795653589866058777850401417668813110947751985753631373026382553728769266036160756024621415611394580618657873519914048937743035336567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 710027526572569371400288504564561013496838288561988999339129500189577286425469033192061937275527595613282300397616260408407827286288762064738390275385540892627391402464178067977114880240682120127730932168371769728981449770281732471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882705444007418101195499742075244153369103409794621089608972984195036301232004613474641798308442640483800261474256291447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192390145297205494643742968320210414688151137968821904490649851387817647736492068582899768424692545888620139847809757120480909115607929079944115406467740195940873051440759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_13NNYYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 69078535 sub_13NNYYN_part43 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part41 : AttachEnum :=
  (.split 8 sub_13NNYYN_part42 sub_13NNYYN_part43)

private theorem sub_13NNYYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 69078791 sub_13NNYYN_part41 = true := by
  unfold sub_13NNYYN_part41
  exact joinAttachSplit sub_13NNYYN_part43_ok_lit sub_13NNYYN_part42_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part39 : AttachEnum :=
  (.split 21 sub_13NNYYN_part40 sub_13NNYYN_part41)

private theorem sub_13NNYYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 71175943 sub_13NNYYN_part39 = true := by
  unfold sub_13NNYYN_part39
  exact joinAttachSplit sub_13NNYYN_part41_ok_lit sub_13NNYYN_part40_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part37 : AttachEnum :=
  (.split 7 sub_13NNYYN_part38 sub_13NNYYN_part39)

private theorem sub_13NNYYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 71176071 sub_13NNYYN_part37 = true := by
  unfold sub_13NNYYN_part37
  exact joinAttachSplit sub_13NNYYN_part39_ok_lit sub_13NNYYN_part38_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part35 : AttachEnum :=
  (.split 25 sub_13NNYYN_part36 sub_13NNYYN_part37)

private theorem sub_13NNYYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 104730503 sub_13NNYYN_part35 = true := by
  unfold sub_13NNYYN_part35
  exact joinAttachSplit sub_13NNYYN_part37_ok_lit sub_13NNYYN_part36_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part33 : AttachEnum :=
  (.split 24 sub_13NNYYN_part34 sub_13NNYYN_part35)

private theorem sub_13NNYYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 121507719 sub_13NNYYN_part33 = true := by
  unfold sub_13NNYYN_part33
  exact joinAttachSplit sub_13NNYYN_part35_ok_lit sub_13NNYYN_part34_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part31 : AttachEnum :=
  (.split 22 sub_13NNYYN_part32 sub_13NNYYN_part33)

private theorem sub_13NNYYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 125702023 sub_13NNYYN_part31 = true := by
  unfold sub_13NNYYN_part31
  exact joinAttachSplit sub_13NNYYN_part33_ok_lit sub_13NNYYN_part32_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part29 : AttachEnum :=
  (.split 23 sub_13NNYYN_part30 sub_13NNYYN_part31)

private theorem sub_13NNYYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134090631 sub_13NNYYN_part29 = true := by
  unfold sub_13NNYYN_part29
  exact joinAttachSplit sub_13NNYYN_part31_ok_lit sub_13NNYYN_part30_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part27 : AttachEnum :=
  (.split 6 sub_13NNYYN_part28 sub_13NNYYN_part29)

private theorem sub_13NNYYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134090695 sub_13NNYYN_part27 = true := by
  unfold sub_13NNYYN_part27
  exact joinAttachSplit sub_13NNYYN_part29_ok_lit sub_13NNYYN_part28_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part25 : AttachEnum :=
  (.split 4 sub_13NNYYN_part26 sub_13NNYYN_part27)

private theorem sub_13NNYYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134090711 sub_13NNYYN_part25 = true := by
  unfold sub_13NNYYN_part25
  exact joinAttachSplit sub_13NNYYN_part27_ok_lit sub_13NNYYN_part26_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part23 : AttachEnum :=
  (.split 5 sub_13NNYYN_part24 sub_13NNYYN_part25)

private theorem sub_13NNYYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134090743 sub_13NNYYN_part23 = true := by
  unfold sub_13NNYYN_part23
  exact joinAttachSplit sub_13NNYYN_part25_ok_lit sub_13NNYYN_part24_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part21 : AttachEnum :=
  (.split 3 sub_13NNYYN_part22 sub_13NNYYN_part23)

private theorem sub_13NNYYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134090751 sub_13NNYYN_part21 = true := by
  unfold sub_13NNYYN_part21
  exact joinAttachSplit sub_13NNYYN_part23_ok_lit sub_13NNYYN_part22_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part19 : AttachEnum :=
  (.split 16 sub_13NNYYN_part20 sub_13NNYYN_part21)

private theorem sub_13NNYYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134156287 sub_13NNYYN_part19 = true := by
  unfold sub_13NNYYN_part19
  exact joinAttachSplit sub_13NNYYN_part21_ok_lit sub_13NNYYN_part20_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part17 : AttachEnum :=
  (.split 14 sub_13NNYYN_part18 sub_13NNYYN_part19)

private theorem sub_13NNYYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134172671 sub_13NNYYN_part17 = true := by
  unfold sub_13NNYYN_part17
  exact joinAttachSplit sub_13NNYYN_part19_ok_lit sub_13NNYYN_part18_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part15 : AttachEnum :=
  (.split 12 sub_13NNYYN_part16 sub_13NNYYN_part17)

private theorem sub_13NNYYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134176767 sub_13NNYYN_part15 = true := by
  unfold sub_13NNYYN_part15
  exact joinAttachSplit sub_13NNYYN_part17_ok_lit sub_13NNYYN_part16_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part13 : AttachEnum :=
  (.split 15 sub_13NNYYN_part14 sub_13NNYYN_part15)

private theorem sub_13NNYYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134209535 sub_13NNYYN_part13 = true := by
  unfold sub_13NNYYN_part13
  exact joinAttachSplit sub_13NNYYN_part15_ok_lit sub_13NNYYN_part14_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part11 : AttachEnum :=
  (.split 13 sub_13NNYYN_part12 sub_13NNYYN_part13)

private theorem sub_13NNYYN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134217727 sub_13NNYYN_part11 = true := by
  unfold sub_13NNYYN_part11
  exact joinAttachSplit sub_13NNYYN_part13_ok_lit sub_13NNYYN_part12_ok_lit (by rfl)

private theorem sub_13NNYYN_part9_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNYYN_part9_trie [1445123] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445123 8 0 (.pin (.branch (some sub_13NNYYN_part9_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNYYN_part9 : AttachEnum :=
  (.pin (.branch (some sub_13NNYYN_part9_trie) [] sub_13NNYYN_part11))

private theorem sub_13NNYYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445123 8 0 sub_13NNYYN_part9 = true := sub_13NNYYN_part9_branch sub_13NNYYN_part11 sub_13NNYYN_part11_ok_lit

private noncomputable def sub_13NNYYN_part44 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445122 7 0 sub_13NNYYN_part44 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part8 : AttachEnum :=
  (.split 0 sub_13NNYYN_part9 sub_13NNYYN_part44)

private theorem sub_13NNYYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445122 7 1 sub_13NNYYN_part8 = true := by
  unfold sub_13NNYYN_part8
  exact joinAttachSplit sub_13NNYYN_part44_ok_lit sub_13NNYYN_part9_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part45 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445120 6 1 sub_13NNYYN_part45 = true := by decide +kernel

private noncomputable def sub_13NNYYN_part7 : AttachEnum :=
  (.split 1 sub_13NNYYN_part8 sub_13NNYYN_part45)

private theorem sub_13NNYYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445120 6 3 sub_13NNYYN_part7 = true := by
  unfold sub_13NNYYN_part7
  exact joinAttachSplit sub_13NNYYN_part45_ok_lit sub_13NNYYN_part8_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part5 : AttachEnum :=
  (.split 2 sub_13NNYYN_part6 sub_13NNYYN_part7)

private theorem sub_13NNYYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445120 6 7 sub_13NNYYN_part5 = true := by
  unfold sub_13NNYYN_part5
  exact joinAttachSplit sub_13NNYYN_part7_ok_lit sub_13NNYYN_part6_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part3 : AttachEnum :=
  (.split 3 sub_13NNYYN_part4 sub_13NNYYN_part5)

private theorem sub_13NNYYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445120 6 15 sub_13NNYYN_part3 = true := by
  unfold sub_13NNYYN_part3
  exact joinAttachSplit sub_13NNYYN_part5_ok_lit sub_13NNYYN_part4_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part1 : AttachEnum :=
  (.split 5 sub_13NNYYN_part2 sub_13NNYYN_part3)

private theorem sub_13NNYYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1445120 6 47 sub_13NNYYN_part1 = true := by
  unfold sub_13NNYYN_part1
  exact joinAttachSplit sub_13NNYYN_part3_ok_lit sub_13NNYYN_part2_ok_lit (by rfl)

private noncomputable def sub_13NNYYN_part46 : AttachEnum :=
  (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 94201140766895106732595617610064333512468594775)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 21 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 9404316403549609966292100048994612727610404452333991067897900445060507976250958258962613275770645237647757421898377119550766265831899858039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528081663663361954812869364700851821735683579591643526867886106419624344604418769529564586616133091720875413482098913201178303155738607700352542830575871615633015)) (pinCover (nat_lit 49961109096026528081663663361954812869364700851821735683579591643526867886106419624344604418769529564586616133091720875413482098913201178303155738607700352542830575871615633015))) (.split 20 (pinCover (nat_lit 50703100300448551902622001665193629767700819177106428359664920611745916318946949989178534833742966747553018658672414817015659645156543707107140633151606421274145947524421125751)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528081663663361954812869364700851821735683579591643526867886106419624344604418769529564586616133091720875413482098913201178303155738607700352542830575871615633015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528078326800061490504149710954989905722165050133609783776325458337727250430692821090808075909674743137975714822725927977482517108946707519987715300598222667449975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528081663610182144116619153617317228184488326177311439877678659312354778979763099710870572554753508723619026697865697571391786659779679614113731995007727513437815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961381289146964198126985446023043174139043951115541814409600019879131272429436242311253520631238434540154946610047547787232097627853434558080560367427352945008631071671125623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961109096026528081663663361954812869364700851821735683579591643526867886106419624344604418769529564586616133091720875413482098913201178303155738607700352542830575871615633015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9397003665418717128332953037207184431165875425495096624337782515939649502018401995064954054143216199335254746002398461076235022491273200759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 133827047478477036739975768303254825621227301243003263033353046538064862536052280363711057482284410704026890398766653746735454511966941086161986462984017256008028585075861503250649954400992298871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (pinCover (nat_lit 4075145283962627008550323241179549684452567536767708659711005705631222659668440724176026050410509446020855457416744010615))) (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667177208678903322475632728598170734890205837953563764066008023160797135643367006552968791384167296027019032418570934473774780446400276639163244012642567543)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 25060990154178953531113501403857857248290873798703773015476899319056317353137406743774103628727615677936814584635434148783336931544648419868167933074886362487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50086963220998844192627666318017675233996461664551709694868338578073692529015812729836321504234738986987562024683975499153477695552232061332400459168824186930193946017370736247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58036330379576583197946410564707447831674866141991557459442048790583723051306500368363172871535059688426495858000953965716927747161834588493313837475217022593977455653976868471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130474868975617496094160022724565510406713927099679246861997701370033861268628871906493194931599322408418889845174036703698635567395579692407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21669702732750194130475232394985059268101627102992068499184508380717864812190685506881831431203816537696665889669679240213592374048311303996511326047622464887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon false 17)) (.skipNonCanon false 17))))

private theorem sub_13NNYYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444864 5 63 sub_13NNYYN_part46 = true := by decide +kernel

private noncomputable def sub_13NNYYN : AttachEnum :=
  (.split 8 sub_13NNYYN_part1 sub_13NNYYN_part46)

private theorem sub_13NNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444864 5 319 sub_13NNYYN = true := by
  unfold sub_13NNYYN
  exact joinAttachSplit sub_13NNYYN_part46_ok_lit sub_13NNYYN_part1_ok_lit (by rfl)

private noncomputable def sub_13NNYY : AttachEnum :=
  (.split 9 sub_13NNYYY sub_13NNYYN)

private theorem sub_13NNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444864 5 831 sub_13NNYY = true := by
  unfold sub_13NNYY
  exact joinPieces sub_13NNYYN_ok_lit sub_13NNYYY_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part3 : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 10644209051190214320861524272243474503)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 713623862978714962848031761326137198938095703)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))

private theorem sub_13NNYN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444672 7 11 sub_13NNYN_part3 = true := by decide +kernel

private noncomputable def sub_13NNYN_part5 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 32675415063072847019794503843467489181783)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 17138123366965486045206919712815789596856418391)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 2993159813402730214440436637353017343694258467897447)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))

private theorem sub_13NNYN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444616 7 7 sub_13NNYN_part5 = true := by decide +kernel

private noncomputable def sub_13NNYN_part7 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 3 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457108181484148660354800451651566735243136227091976458825750812869446065770198848600320519641268518086981450846142924407)) (pinCover (nat_lit 58656316606321282995245665383907271309061683119158983950696629222448729866623253905582172837212215947036957363635121953040645463340577278539886834950559248797666703069357999735))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552194010889664340644335203907796121758681697249127990055234831364176719717032430974535031)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833932084121387195067617163591118844372318882715177157612769181315462985881360722505174395147610820521823449522407218697585855319705207)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506899853489577753503467271500804603000997340882825980971339206906895658496810569649939794526911530701008031879791685095873750758207691884151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457562553007764603276848993707358893258048348169122713628952017218568854196466884256193910260936076909661756117954528887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261802294228030377408554727428081056016072004695192695005566187675905544764296769408904990133224498564257154633185185704417471883091907574764111175659751031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261965859866633429985833926533366628457108181484148660354800451651566735243132521801659970780405557144591307780920936467290703843239062104184596067358279287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256105208877171843326273171582361315855582622210117071905492024700211116086498082986987161195026964053974352797737714744966252966014712202030599399514968360567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923430477045522237095647102004831795522697401603588900864456235399146517924697297061751)) (pinCover (nat_lit 50456009541874216900290534289543981571719433425620670867995308558572354515595314228147232971382466679235572832931086471907550142283283181270131277673806605852724012173023512183))) (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923430477045522237095647102004831795522697401603588900864456235399146517924697297061751)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537418813400890664820963170919385630673739963190134011603786840163655413670952573062345617533091639853999894672057714311459838871468775921527811417205957068663)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747545003571154697542184760772747947149834337594490308297536265929541495747130069268408672838615162154579070933106247260784947976008217752211319806439392887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794238583444801490001842031746288502352336019236949747834638048688662039105353309463704882451788784664163528781680538667993805523908235459624123642363971447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923309084501424436716145739083101411201254401268337173965925730178994556578931015878519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923309084501424436716145739083101411201254401268337173965925730178994556578931015878519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135251971169910007608691838667659721526946271731148349199532432031350088419056381589461822715751300533831529696500018851198896793473149888035773163438718544752446708700647682260144272717835863927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517732427408367270699214747669587701230019547061357557316500142361882306950177011738941260404135839047740398468223296042409433126149829902024028407569964384585591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517735553060230351849268049811300721747433185161366074309655638038646223763235268582647498531842205951648288579316711607145877482905821628324815637035172450404215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279617195823469126908054601156054862166087035653008895957852746684172693066314979750932863474978451638849506659263378553794354094190849454784194079696461879156691269273178273477865184997607287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651217369370273054156962117402285284772598736234385276888424507572189428396087222337905058342210758977597836154610002615071050490348368496247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNYN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444612 7 3 sub_13NNYN_part7 = true := by decide +kernel

private def sub_13NNYN_part10_trie : Trie := ⟨12144745703518594975149528737207431689853057015497962356251468996525883617610919415414352673211489897413005737654512139690941590565623429930554950609680044765981468139417885458529881195627010242301648622215800333727061210548854253730181904634837073651262060302884293827524311430126267434850368300576577568759942117521891149106874247396411520477167473282291926745856771962482332131682358644673352380225151295497988435356900489513405626028439462716422521536725181990015646701362315917073307343251526350410920056⟩

private noncomputable def sub_13NNYN_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 16 1 16777324 sub_13NNYN_part13 = true := by decide +kernel

private noncomputable def sub_13NNYN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 32 1 8388808 sub_13NNYN_part15 = true := by decide +kernel

private noncomputable def sub_13NNYN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 8 1 262662 sub_13NNYN_part17 = true := by decide +kernel

private noncomputable def sub_13NNYN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 64 1 5243264 sub_13NNYN_part19 = true := by decide +kernel

private noncomputable def sub_13NNYN_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 8192 1 8443904 sub_13NNYN_part21 = true := by decide +kernel

private noncomputable def sub_13NNYN_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 8388608 1 56623104 sub_13NNYN_part23 = true := by decide +kernel

private noncomputable def sub_13NNYN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 4194304 1 19939328 sub_13NNYN_part25 = true := by decide +kernel

private noncomputable def sub_13NNYN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 16777216 1 100667392 sub_13NNYN_part27 = true := by decide +kernel

private noncomputable def sub_13NNYN_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 33554432 1 67110913 sub_13NNYN_part29 = true := by decide +kernel

private noncomputable def sub_13NNYN_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 4096 1 280578 sub_13NNYN_part31 = true := by decide +kernel

private noncomputable def sub_13NNYN_part33 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 16384 1 98305 sub_13NNYN_part33 = true := by decide +kernel

private noncomputable def sub_13NNYN_part35 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 65536 1 164097 sub_13NNYN_part35 = true := by decide +kernel

private noncomputable def sub_13NNYN_part37 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNYN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 32768 1 2228738 sub_13NNYN_part37 = true := by decide +kernel

private noncomputable def sub_13NNYN_part39 : AttachEnum :=
  (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 19 (.split 20 (pinCover (nat_lit 25170923920017806200011178630604061818355519031818401050042450760251926289862921879196041497095824945013856549555133886613229178546744181353802045606558500215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_13NNYN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 2097152 1 1573763 sub_13NNYN_part39 = true := by decide +kernel

private noncomputable def sub_13NNYN_part41 : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,512),(1,524288),(1,131328),(1,1048576)]))

private theorem sub_13NNYN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 128 1 1704707 sub_13NNYN_part41 = true := by decide +kernel

private noncomputable def sub_13NNYN_part43 : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266297610791512381530095507425317115741051403524539796541135852791179763054803859865007484065478779800595220352193517441131513313123885010391401344873599156839756431966400780520857841827198209604110176030921459831))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552193995475392472459952139265511173368718797839510672269609643456718657643978447062041975)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420742463177246066496605435830681996628683165558840795322703315430612029339866179654905861640134199415)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453946360651583165165927363855200591261840656227932324985114705886661192404759837709459696240573959027543854075404008686744386461211112832732389926840899236933816292540897693861751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658343447412614264391838140445095690162694117992493173420939515414454048096420251781589026575506459966784583956959230402318761047025303614847033670030723191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266297610791512381511757558430771060037359887197847487789658344265772753232628569612668046285981654837375999076757599718603524718368556023954599779926687471447134050929013655045115408135762108028971278113491257463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277031620331475698866920869982797280854447036494685211463415949712878891775370308214327848789831580422782198049066606620411204709958843779165850490634379616038014405654266383582741371977110467512439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 57537563716133759414967111414826400572829987700633535433929968420882964135098646980527180335034159247908407557119819978045110268207276178984717122013968996462648928931577136759))) (.split 26 (pinCover (nat_lit 25443268127214731337322708879212736187951225630149115021777823200148958236371303143488056209356350686396091170035250764380160738923477034484367819101404726647)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769012839223395400139490704650944770816706459202960078625439375756461269563846490533202181448095278427610255946736027485049756049935264183944567)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895598133280560982955161832359823188137443842924530200252625963073917661183441439912600326388951487336050321216200712330618583272845425837431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809384252567153535251248292807052261261981956315613654309322258185126129741930737023426696692273186167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014327037527102787535687386248866166864809187200329945553651522165475630194033204142434955382822842719649600417692262201306403083428477207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNYN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 256 1 68945415 sub_13NNYN_part43 = true := by decide +kernel

private noncomputable def sub_13NNYN_part44 : AttachEnum :=
  (.split 20 (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517732107304534497937195791227129236758355693763148619876495059513607856838507541224448349562465814516504233359402595837152365936840711982562579543014260897613687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25443270018594769014373943361750398726618102347256311899804730906271989738059405214353551236121492587592413355633307610545227385611226132942461568011848713591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017318120407587771389586455343660660237500674562485495583831891688177238905915299179246614910941737154854020397196088544385470043595364955666210858587457848951))) (.split 19 (pinCover (nat_lit 58656333589411332130514294497008295897230281311230093507977489167288997266380978690440697773967501758799538026543871236123527016469956140370020203333737901967632111688371209847)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433154611035551488498664999320047008033175090159424946305423303832821139374667025516360804462316811159077782627930334973811006213136825459601572042273776257880146589897437561032308666233389107972215)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344406726764195716186229299301142064834221786006087034988977621597429514912731571827968949240316936897551820626713918572311670202857984909405336872152620254625109646099412813687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115488179259142813609877104017722865647068079395940842401196628774887736009971709425262729631788742553086840393695958360904758711025973356677464644002134839021477327268748808406652413980781905783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332130514294497008295897230281311230093507977656779729418647583637989634939958983406279366607112518261136331792620961912933685813864717341693427025230686741661303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332130514294497008295897230281311230093507977489167288997266380978690440697773967501758799538026543871236123527016469956140370020203333737901967632111688371209847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297205814795396970105640826229739857245270999274373132966982833215440434036520366823041550805557074746061685611196147067134824458349140082759205538022454323644023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 50703356926438273976995731783297433085539722965148223285688067541343548356377504319894456059702456675120220079285433361211449132232019636291012514854067679079057618134899361399))) (.split 26 (pinCover (nat_lit 25438129723069693014899357779143250788251575833591753415754076401652267229582817218495786113650161704333612439113941264485728223507567979753745855093904967031)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882695441996689902670163137028342562926623484308532015165938152313207249216311093543717342781906923430039862537328395895)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279617195823469126288054280538142188397453563743297488430965945446104161642561721923904384021914369900137694246990223060111736309984739912374552204533156286685430507029536961111019520558237559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 25438129723069693014899747050049836517683432783993633290038408508759678598153212909252999622600582938835649508313133255516592761126610639561707582030252017015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882528132875240171873613017759933622223155732826867471227944079571012879485896673084611000222350865821985909063182321271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882863054437111283872822436222584747942528004875601101140328052521472853708267886859511004165510714889432981535698847351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656333589411332130194142843006510466818739722510817058882695441996689902670163137028342562926623484308532015165938152313207249216311093543717342781906923430039862537328395895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58656192390145297205494643742968320210414688151137968821904480647840659619122399887021681309325944767059799545696812977875291428893422087998155488588870750686435541936123545207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_13NNYN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 69078535 sub_13NNYN_part44 = true := by decide +kernel

private noncomputable def sub_13NNYN_part42 : AttachEnum :=
  (.split 8 sub_13NNYN_part43 sub_13NNYN_part44)

private theorem sub_13NNYN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 69078791 sub_13NNYN_part42 = true := by
  unfold sub_13NNYN_part42
  exact joinAttachSplit sub_13NNYN_part44_ok_lit sub_13NNYN_part43_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part40 : AttachEnum :=
  (.split 7 sub_13NNYN_part41 sub_13NNYN_part42)

private theorem sub_13NNYN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 69078919 sub_13NNYN_part40 = true := by
  unfold sub_13NNYN_part40
  exact joinAttachSplit sub_13NNYN_part42_ok_lit sub_13NNYN_part41_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part38 : AttachEnum :=
  (.split 21 sub_13NNYN_part39 sub_13NNYN_part40)

private theorem sub_13NNYN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 71176071 sub_13NNYN_part38 = true := by
  unfold sub_13NNYN_part38
  exact joinAttachSplit sub_13NNYN_part40_ok_lit sub_13NNYN_part39_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part36 : AttachEnum :=
  (.split 15 sub_13NNYN_part37 sub_13NNYN_part38)

private theorem sub_13NNYN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 71208839 sub_13NNYN_part36 = true := by
  unfold sub_13NNYN_part36
  exact joinAttachSplit sub_13NNYN_part38_ok_lit sub_13NNYN_part37_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part34 : AttachEnum :=
  (.split 16 sub_13NNYN_part35 sub_13NNYN_part36)

private theorem sub_13NNYN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 71274375 sub_13NNYN_part34 = true := by
  unfold sub_13NNYN_part34
  exact joinAttachSplit sub_13NNYN_part36_ok_lit sub_13NNYN_part35_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part32 : AttachEnum :=
  (.split 14 sub_13NNYN_part33 sub_13NNYN_part34)

private theorem sub_13NNYN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 71290759 sub_13NNYN_part32 = true := by
  unfold sub_13NNYN_part32
  exact joinAttachSplit sub_13NNYN_part34_ok_lit sub_13NNYN_part33_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part30 : AttachEnum :=
  (.split 12 sub_13NNYN_part31 sub_13NNYN_part32)

private theorem sub_13NNYN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 71294855 sub_13NNYN_part30 = true := by
  unfold sub_13NNYN_part30
  exact joinAttachSplit sub_13NNYN_part32_ok_lit sub_13NNYN_part31_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part28 : AttachEnum :=
  (.split 25 sub_13NNYN_part29 sub_13NNYN_part30)

private theorem sub_13NNYN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 104849287 sub_13NNYN_part28 = true := by
  unfold sub_13NNYN_part28
  exact joinAttachSplit sub_13NNYN_part30_ok_lit sub_13NNYN_part29_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part26 : AttachEnum :=
  (.split 24 sub_13NNYN_part27 sub_13NNYN_part28)

private theorem sub_13NNYN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 121626503 sub_13NNYN_part26 = true := by
  unfold sub_13NNYN_part26
  exact joinAttachSplit sub_13NNYN_part28_ok_lit sub_13NNYN_part27_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part24 : AttachEnum :=
  (.split 22 sub_13NNYN_part25 sub_13NNYN_part26)

private theorem sub_13NNYN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 125820807 sub_13NNYN_part24 = true := by
  unfold sub_13NNYN_part24
  exact joinAttachSplit sub_13NNYN_part26_ok_lit sub_13NNYN_part25_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part22 : AttachEnum :=
  (.split 23 sub_13NNYN_part23 sub_13NNYN_part24)

private theorem sub_13NNYN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134209415 sub_13NNYN_part22 = true := by
  unfold sub_13NNYN_part22
  exact joinAttachSplit sub_13NNYN_part24_ok_lit sub_13NNYN_part23_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part20 : AttachEnum :=
  (.split 13 sub_13NNYN_part21 sub_13NNYN_part22)

private theorem sub_13NNYN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217607 sub_13NNYN_part20 = true := by
  unfold sub_13NNYN_part20
  exact joinAttachSplit sub_13NNYN_part22_ok_lit sub_13NNYN_part21_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part18 : AttachEnum :=
  (.split 6 sub_13NNYN_part19 sub_13NNYN_part20)

private theorem sub_13NNYN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217671 sub_13NNYN_part18 = true := by
  unfold sub_13NNYN_part18
  exact joinAttachSplit sub_13NNYN_part20_ok_lit sub_13NNYN_part19_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part16 : AttachEnum :=
  (.split 3 sub_13NNYN_part17 sub_13NNYN_part18)

private theorem sub_13NNYN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217679 sub_13NNYN_part16 = true := by
  unfold sub_13NNYN_part16
  exact joinAttachSplit sub_13NNYN_part18_ok_lit sub_13NNYN_part17_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part14 : AttachEnum :=
  (.split 5 sub_13NNYN_part15 sub_13NNYN_part16)

private theorem sub_13NNYN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217711 sub_13NNYN_part14 = true := by
  unfold sub_13NNYN_part14
  exact joinAttachSplit sub_13NNYN_part16_ok_lit sub_13NNYN_part15_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part12 : AttachEnum :=
  (.split 4 sub_13NNYN_part13 sub_13NNYN_part14)

private theorem sub_13NNYN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217727 sub_13NNYN_part12 = true := by
  unfold sub_13NNYN_part12
  exact joinAttachSplit sub_13NNYN_part14_ok_lit sub_13NNYN_part13_ok_lit (by rfl)

private theorem sub_13NNYN_part10_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNYN_part10_trie [1444611] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444611 8 0 (.pin (.branch (some sub_13NNYN_part10_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNYN_part10 : AttachEnum :=
  (.pin (.branch (some sub_13NNYN_part10_trie) [] sub_13NNYN_part12))

private theorem sub_13NNYN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444611 8 0 sub_13NNYN_part10 = true := sub_13NNYN_part10_branch sub_13NNYN_part12 sub_13NNYN_part12_ok_lit

private noncomputable def sub_13NNYN_part45 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444610 7 0 sub_13NNYN_part45 = true := by decide +kernel

private noncomputable def sub_13NNYN_part9 : AttachEnum :=
  (.split 0 sub_13NNYN_part10 sub_13NNYN_part45)

private theorem sub_13NNYN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444610 7 1 sub_13NNYN_part9 = true := by
  unfold sub_13NNYN_part9
  exact joinAttachSplit sub_13NNYN_part45_ok_lit sub_13NNYN_part10_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part46 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNYN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444608 6 1 sub_13NNYN_part46 = true := by decide +kernel

private noncomputable def sub_13NNYN_part8 : AttachEnum :=
  (.split 1 sub_13NNYN_part9 sub_13NNYN_part46)

private theorem sub_13NNYN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444608 6 3 sub_13NNYN_part8 = true := by
  unfold sub_13NNYN_part8
  exact joinAttachSplit sub_13NNYN_part46_ok_lit sub_13NNYN_part9_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part6 : AttachEnum :=
  (.split 2 sub_13NNYN_part7 sub_13NNYN_part8)

private theorem sub_13NNYN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444608 6 7 sub_13NNYN_part6 = true := by
  unfold sub_13NNYN_part6
  exact joinAttachSplit sub_13NNYN_part8_ok_lit sub_13NNYN_part7_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part4 : AttachEnum :=
  (.split 3 sub_13NNYN_part5 sub_13NNYN_part6)

private theorem sub_13NNYN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444608 6 15 sub_13NNYN_part4 = true := by
  unfold sub_13NNYN_part4
  exact joinAttachSplit sub_13NNYN_part6_ok_lit sub_13NNYN_part5_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part2 : AttachEnum :=
  (.split 6 sub_13NNYN_part3 sub_13NNYN_part4)

private theorem sub_13NNYN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444608 6 79 sub_13NNYN_part2 = true := by
  unfold sub_13NNYN_part2
  exact joinAttachSplit sub_13NNYN_part4_ok_lit sub_13NNYN_part3_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part48 : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 350968114189470898612750018600651391047)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 718685352645211266705210594229508069589079)) (.skipNonCanon false 26)) (.skipNonCanon true 21))))

private theorem sub_13NNYN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444416 6 27 sub_13NNYN_part48 = true := by decide +kernel

private noncomputable def sub_13NNYN_part50 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNYN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444368 6 14 sub_13NNYN_part50 = true := by decide +kernel

private noncomputable def sub_13NNYN_part54 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570038540849639791453814845535453409405891419133273455596547950160611137512829683063)) (pinCover (nat_lit 49961226144144350253721256994107969676509770168102929980521179110970939469669767148875266486236027365514649770520227003935531743772763421619224334548518219696802199052302222967))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610528447784255812721459766698723394148518432410823950060650843601610474569682008565323127647360643699597242328854562423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343917861841844925919462485708744553855741746947948781963474408232904770018962243850379043729570252522871)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683230811601784621791080676850840006342548532452587541398214301736620212163040519346679688047894791543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350253721256994107969676509770168102929980521179110970939469669767148875266486236083151577252317285534518582285969277826566561581376739811017480768525460891043447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115542650159311905805240021049220843577906932291556385663746089031865997680948151983798058725070585581300727464430870753917622165819986943629222148109031048823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525683641446775926237570038540849639791453814845535453409405891419133273455596547950160611137512829683063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139454255573670734814450741553150049235399842152105692973016604376191229835889461690763071248485970937207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925393049829921024750798487354160893394137954350059460013899886305050576134877545847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (pinCover (nat_lit 21989907346682121917539445186747156281762764517897595227968830685156220363110629364144839891005945125927031925070616937310209833519947157207193287658581263735))) (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549840774827749766593497427897031021816605850047452746272664743663819731873325812199109903241859131448793890890599155651409971417581091753482284042036225050231)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192154042301264421831313399825107494174586938236623858516845095448367565010436807429996049457801035014387081665522436899087693760749935099862312384514490729546698677487223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21936276114962155633871534264329043621888447362883110549830178936040791582690977538190405305044223730080290110247508627817982860703117394284418211909424645495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549840775658884100629627199580067468276738447289959515775786662868561680803984815466880596802023632395618661907474390845926595917908720540663243276332465981047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044881795536207280754752863848978775244697647138389697056637110097748618870640549187066536141012993501858679348997110142987464770350229582443810985865184887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26))

private theorem sub_13NNYN_part54_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444366 8 1 sub_13NNYN_part54 = true := by decide +kernel

private noncomputable def sub_13NNYN_part55 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 .triv) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58037986828474536713883095799039420262314443153131334576089672714218646629743820277512239471858966639356662584285378133297008911963682581695236484666108875844221653752448353911))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610519809656752963940940930957929955223784782460354461347500792528833901382310915026299392685348664649525994629458036343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640545656442014402900237036809446379758213685765949782211262755372630689710596888278505390684951863591444868080634323966186629604614948849015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101438270049138287488582424054511167236812817601186459861106487976432401678373661331025110673653149685210104658402572359149211234747876727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58037986828474536713883932968687389700597699026396298234573020793271593413642077262270019800698555816541667363489781348156312348841537111862704315470017671331669110686423778935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133826486197274459395798740419030677132072136137372685611223562931267931199536425402776846601602528271245538618539352570302248181527915127236449449329706265139485290507431871853657197869233735543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352737204988372551237466719247105495209978864116173758905547360278083374134269063926199737153092060616071404769314407799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21830589880217521745537568364734482877054854278557179517688621971945037682073842214764320171990738551488476162740657920718930917954387664858783398918690506103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25170070127708130027561234677572025038690467708374069583603122210757274860035224071550127809344909370330897568880640096728815219978728093774918925678733755767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21989907346682121917539445186747156281762764517897595227968830685156220363110629364144839891005945125927031925070616937310209833519947157207193287658581263735))) (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549840774827749766593497427897031021816605850047452746272664743663819731873325812199109903241859131448793890890599155651409971417581091753482284042036225050231)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192154042301264421831313399825107494174586938236623858516845095448367565010436807429996049457801035014387081665522436899087693760749935099862312384514490729546698677487223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21936276114962155633871534264329043621888447362883110549830178936040791582690977538190405305044223730080290110247508627817982860703117394284418211909424645495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 9397049092145818179595747381680342167490230798446195476304699184278078825882705908754949407249957935567969609552717053265593961010849973367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21936281025982055314331050450991909698347499197521828955025746209922523326176542558952582683206836698238749359312967819426657006154018677181734325705462842743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044043794753903806341361888180005482687316620001786587644226272549791151800254173447286276409659132686093980416852513096825048898644974241581583616194971255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668957957144627691528375866173998797411620753903888716880396501545634824398621315537665642848801777688436364279799991828387616811596662202860387205844108663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25))

private theorem sub_13NNYN_part55_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444364 7 1 sub_13NNYN_part55 = true := by decide +kernel

private noncomputable def sub_13NNYN_part53 : AttachEnum :=
  (.split 1 sub_13NNYN_part54 sub_13NNYN_part55)

private theorem sub_13NNYN_part53_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444364 7 3 sub_13NNYN_part53 = true := by
  unfold sub_13NNYN_part53
  exact joinAttachSplit sub_13NNYN_part55_ok_lit sub_13NNYN_part54_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part56 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.done 7 (.cover [(1,2),(1,1024),(1,2048),(1,524288),(1,131073),(1,1048576)])) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202744036219688180898464538746114183242617817186430241834886479786029762213339817729786444666234711227741436883476769720056395206410277252619681918876522632055464542240886732052710350707558263))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843107588224906067011610528447784255812721459766698723394148518432410823950060650843601610474569682008565323127647360643699597242328854562423)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343917861841844925919462485708744553855741746947948781963474408232904770018962243850379043729570252522871)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344657600457557893008674375514607714595281834362374122870004910822796732893955527047453136619184188763025210615730982155504953684262720213080318598656834507441783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350253721256994107969676509770168102929980521179110970939469669767148875266486236083151577252317285534518582285969277826566561581376739811017480768525460891043447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115542650159311905805240021049220843577906932291556385663746089031865997680948151983798058725070585581300727464430870753917622165819986943629222148109031048823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350253146353062975695671069846675740737688753118094540220296570321194822923203047089879746731387172235910209617085386270402001343756650333582063309147724043585143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139454255573670734814450741553150049235399842152105692973016604376191229835889461690763071248485970937207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702589528546188402709925393049829921024750798487354160893394137954350059460013899886305050576134877545847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9536579064144568741819256937982737666449978935047526504369311056601576468316497504251670895968697832873307146613242968085146201614021297271))) (.split 19 (pinCover (nat_lit 49966932558050914895044044625888237842471133571216451942819913862508556090766145477291740082459225916821684977239956012310196382009174654860124328582714019095294663562891429495)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963160299887071293665119622747363674859095490416251776927965909943869513670323892412650911789080709024815966384961508520876587926935013038797581460433831862693641218584282743)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192154042301264421831313399825108988901393714890904228333725397210685643167388464382628752935817395277690277886564949452040975497755300104374759845996563696340331200185975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21936222935151459383660450729735492426635033030796120342382519982116507899468107636451972263745971555792286369343849461771564563468059300487088524351590892919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963160299887071293665119622747363674859095490416251776927965909943869513670323892412650911789112233421110825719165575721545203209848065792122802103993574189939795568128755319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311869812204509070438731789430978726171276473354449463554974004934615399755668028508299932114188421675528190890250666875379453905288361328763629658537556942630657311438535635403085650186023068346914602901441153143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115487626680237895064626128980186758731873111064030659170567520877681559950913637484757411791733325908427283857685030229794970648547299095231237055875773762393569827175776918473025551869204301687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914895044881795536207280754752863848978775244697647138389697056637110097748618870640549187066536141012993501858679348997110142987464770350229582443810985865184887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNYN_part56_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444360 6 3 sub_13NNYN_part56 = true := by decide +kernel

private noncomputable def sub_13NNYN_part52 : AttachEnum :=
  (.split 2 sub_13NNYN_part53 sub_13NNYN_part56)

private theorem sub_13NNYN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444360 6 7 sub_13NNYN_part52 = true := by
  unfold sub_13NNYN_part52
  exact joinAttachSplit sub_13NNYN_part56_ok_lit sub_13NNYN_part53_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part57 : AttachEnum :=
  (.skipNonCanon true 3)

private theorem sub_13NNYN_part57_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444352 5 7 sub_13NNYN_part57 = true := by decide +kernel

private noncomputable def sub_13NNYN_part51 : AttachEnum :=
  (.split 3 sub_13NNYN_part52 sub_13NNYN_part57)

private theorem sub_13NNYN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444352 5 15 sub_13NNYN_part51 = true := by
  unfold sub_13NNYN_part51
  exact joinAttachSplit sub_13NNYN_part57_ok_lit sub_13NNYN_part52_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part49 : AttachEnum :=
  (.split 4 sub_13NNYN_part50 sub_13NNYN_part51)

private theorem sub_13NNYN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444352 5 31 sub_13NNYN_part49 = true := by
  unfold sub_13NNYN_part49
  exact joinAttachSplit sub_13NNYN_part51_ok_lit sub_13NNYN_part50_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part47 : AttachEnum :=
  (.split 6 sub_13NNYN_part48 sub_13NNYN_part49)

private theorem sub_13NNYN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444352 5 95 sub_13NNYN_part47 = true := by
  unfold sub_13NNYN_part47
  exact joinAttachSplit sub_13NNYN_part49_ok_lit sub_13NNYN_part48_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part1 : AttachEnum :=
  (.split 8 sub_13NNYN_part2 sub_13NNYN_part47)

private theorem sub_13NNYN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1444352 5 351 sub_13NNYN_part1 = true := by
  unfold sub_13NNYN_part1
  exact joinAttachSplit sub_13NNYN_part47_ok_lit sub_13NNYN_part2_ok_lit (by rfl)

private noncomputable def sub_13NNYN_part58 : AttachEnum :=
  (.split 8 (.split 6 (.split 5 (.skipNonCanon true 21) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 2990927271358721395590966285395230791)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (pinCover (nat_lit 2787596474874182417548159162619659155603543)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 376793390882691631139334898585166871045016649815)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4281743802630873908529426990358171455077744727)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 50132075888359887046829829957962005087198249047)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 766247870518688881558309253268997290062538501586944103)) (.skipNonCanon false 26)) (.skipNonCanon true 21))) (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 3 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 8 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58656316606321282995245665383907271309061683119158983950696629222448729866623253905582172837212215947036957363635121953040645463340577278539886834950559248797666703069357999735))) (.split 20 (pinCover (nat_lit 21881806064099746907738113188686586201365178538710946152684622130345552194010889664340644335203907796121758681697249127990055234831364176719717032430974535031)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342018096266034338741989131767680722667960108206858187867509281475692062072645610133194359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506899853489577753503467271500804603000997340882825980971339206906895658496810569649939794526911530701008031879791685095873750758207691884151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506760300188396273437155575865516290871120275201069945673159678581429374176858963952050334963889031880199464601002017395529123695002167477879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309264640205690628603473911155042399633239323342017974875342461614846340070551672323793106359305575102512425617745212793837372692432503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654261859438848251506925309619547341908589235216470784702917751739545561957363627342618191662688837756359700813780652877396625837562992706347841976291269215863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703132939093666256105102456153461403212646920468154917754117502544078287536857487882891369351212794233926725332980921827574692075722754553799955654919376005690594278958630519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50456009541874216900290534289543981571719433425620670867995308558572354515595314228147232971382466679235572832931086471907550142283283181270131277673806605852724012173023512183))) (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923430477045522237095647102004831795522697401603588900864456235399146517924697297061751)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537418813400890664820963170919385630673739963190134011603786840163655413670952573062345617533091639853999894672057714311459838871468775921527811417205957068663)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317227104772652615989275762200795607569226322347138019690661741382448874149234977205654112653785270714902065798470003750592061275235989731870327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332126747378958254317228434529511019604018669503270942975225069664843733046092724248622998900541397975733380956645812252628267326803800661482070750483183805073015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656333589411332130514241304410722451823424461052672409461437766926881092770868684800904217783995848650528782492551778293440121563107367091057915057032886874540096765820077687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252296753250500344389198595713632537794237752310467453872070348709842042219571164289758863510059544752470923309084501424436716145739083101411201254401268337173965925730178994556578931015878519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135251971169910007608691838667659721526946271731148349199532432031350088419056381589461822715751300533831529696500018851198896793473149888035773163438718544752446708700647682260144272717835863927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517732427408367270699214747669587701230019547061357557316500142361882306950177011738941260404135839047740398468223296042409433126149829902024028407569964384585591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203026720540384842972265480365517735553060230351849268049811300721747433185161366074309655638038646223763235268582647498531842205951648288579316711607145877482905821628324815637035172450404215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 133541335426300308236584746831506125725537029820523530488691395436526811936229847802649563467641640765720464641692656647683249895258284885067497050686567129398128065478607872912334623415861446519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651406415928389031337556608725114049209596295823321085386574598589556594526099933429190959539428681557725732225578720152142216446535674300023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.skipNonCanon true 2))))) (.split 6 (.split 5 (.skipNonCanon true 21) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 47455986846187991425956258267891038450817695831)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 191254414064907492073020964855637808357893472343)) (.skipNonCanon false 25)) (.skipNonCanon true 21)) (.skipNonCanon true 21))) (.skipNonCanon true 5))))

private theorem sub_13NNYN_part58_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443840 4 383 sub_13NNYN_part58 = true := by decide +kernel

private noncomputable def sub_13NNYN : AttachEnum :=
  (.split 9 sub_13NNYN_part1 sub_13NNYN_part58)

private theorem sub_13NNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443840 4 895 sub_13NNYN = true := by
  unfold sub_13NNYN
  exact joinAttachSplit sub_13NNYN_part58_ok_lit sub_13NNYN_part1_ok_lit (by rfl)

private noncomputable def sub_13NNY : AttachEnum :=
  (.split 10 sub_13NNYY sub_13NNYN)

private theorem sub_13NNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443840 4 1919 sub_13NNY = true := by
  unfold sub_13NNY
  exact joinPieces sub_13NNYN_ok_lit sub_13NNYY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366445845102263636958967893073251410650327351383)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (.pin (.branch none [] (.split 3 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 2 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 25438068487649297645204343573806091931894319286109603837079498494094512257560932129709429388896462185000690091106947423407931113014259108091517792696825087351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 7 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949867898776976002257241571244471644200828736063602578013856600271089647352661462188824358667852140364034659555002595116516682733740170408880256216708905764983)) (pinCover (nat_lit 116913937601006127992624735269971303064263895081187503547739210839346424091372311758252117016914812858656769632837712877810501145079185353482369258831377752835500986205360964431607201638442862455))) (.split 26 (pinCover (nat_lit 58656314719311277539528459575820203322971554422850183905819340554659176194024967697755052597577718624110980796512728094586676482467672752736155268451015116006270418009962579575)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204194446615226730462053079892676101931526826096220001180644798701304095135731270535942681765121090184789522525764990756482420584128856496126746124695024992664733114825912679466871)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949868736777758305731654598800773054319444512712312623030798429827598986869538864427716168765008549593646953295864382881768142620737601063923242685426533206135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297248033525425907052485757310572181493240635175927032069615972794651021535114878412417002042983311678859234883090533069771623174455200051606509360311062635847657647687947878205559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370649611442937486635831586064602560780547132834410658369484654498974025720488655305895800101179677465111346551630023609606423161930563506996855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651571772453407265645832240609634251765284445439262742685038860064383960396470414851711172088021167031559731275412805319040843491978578036343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949867898776976002257241571244471644200828736063602578013856600271089647352661462188824358667852140364034659555002595116516682733740170408880256216708905764983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933582788345956891041937959943009987603529962845838491866133969396817557282891920121663779926216834302398964256566602188138340231663609740659748660047856940807924243484557567795976229256931110485103598900938871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (pinCover (nat_lit 614040461079242618821466221906199272885243395448063967276243583272315008247937336043233882300697694285493675088877250290344932384928379702977574788748308899223981261492404465190546028134467033194419707294851470923894405908782451063))) (.split 26 (pinCover (nat_lit 133541335426300308227669102327083008513469947684755502356562894457598926429994706460113041370688991094653733006667087996297311281141634680005086083787303564777417195581195265251635850884737992567)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469555704791410806359414705825739416446728505574867788004708185223369261417138256702961440054758326023320665137626688672343994715895807592009322856927386388827750704457558067319)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906373296812937898776914227502758250568592021028351796982132934852848862965706944136017824956268202468136072618080185895096034061854861221313467698839096395383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050554885892764198783786564544937320849825772774655557050994109199695063070000824156150412097611276777043423345786596992623173995962370167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265906547907654511480020663440010030392039702623433058652845965428754394987168753193011838115848232082520780720834078370875186199547370322837664952409398988887829045600239740485322226462963701564494352664363599991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon false 20)))

private theorem sub_13NNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443712 7 7 sub_13NNNYYYY = true := by decide +kernel

private noncomputable def sub_13NNNYYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17138122685070845698023418570943775137226293335)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 17138123033495970512096384158874801322565632087)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1532495906241319980517684374885359812398363375472476263)) (.skipNonCanon false 26)) (.skipNonCanon true 21)))

private theorem sub_13NNNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443592 7 7 sub_13NNNYYYNY = true := by decide +kernel

private def sub_13NNNYYYNNY_part2_trie : Trie := ⟨12252249230081830797103507607620836084575682698868372627565814955371380713123361071782641512449239674280969081375097135270550070242464955122348138583052578125294598748382326139129799419984732527266964011227436372379522365263371643874888957915185834508989644056019344023611756847260958749833140390272457089252408976198932662149886141469172724805927637959525063711065584081943923844885954922124755016743133395717430503430364451583186896838896257318048200298249551217953029867692415885025354721280671436494729336⟩

private noncomputable def sub_13NNNYYYNNY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 16 1 108 sub_13NNNYYYNNY_part5 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 32 1 200 sub_13NNNYYYNNY_part7 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 64 1 384 sub_13NNNYYYNNY_part9 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 8 1 263172 sub_13NNNYYYNNY_part11 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 128 1 1048833 sub_13NNNYYYNNY_part13 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 8192 1 16832512 sub_13NNNYYYNNY_part15 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 16384 1 8491008 sub_13NNNYYYNNY_part17 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 32768 1 4390912 sub_13NNNYYYNNY_part19 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 4096 1 33819648 sub_13NNNYYYNNY_part21 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 4194304 1 28311552 sub_13NNNYYYNNY_part23 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 8388608 1 52428800 sub_13NNNYYYNNY_part25 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 16777216 1 100663296 sub_13NNNYYYNNY_part27 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 33554432 1 67108865 sub_13NNNYYYNNY_part29 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part31 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410762652049414503715802702822655612786255370773279165382794368398233483535172474732227712615680387208930515924299614402504767554271042038024251640508331298070647696427000630815538444650888509327479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_13NNNYYYNNY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 65536 1 919046 sub_13NNNYYYNNY_part31 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57912549807863283074540079992370200998866243058041484285680081891095631931800158073301559967217853255801753272562363435085022302805222855399434934970317707649205298638485587575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_13NNNYYYNNY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 2097152 1 1835779 sub_13NNNYYYNNY_part33 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part35 : AttachEnum :=
  (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 133541335426300308236584746831506125721512228294060269202745864646138910479225884213884544966774997225806041039694583582253070987063333884053074486445362095486478118795735205249765480012769724279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517735553949147850797133928467104088699536106028298390993522168120285923882667979061540268417835564430382983311321999634890987311303930750136163469614846460495735)) (pinCover (nat_lit 49961348738926201017478914278756217443120244710318873944718822444632974502200003176824169760194091249670562448124974926049156255392230649695192356778828007145053271848779253367))) (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517735553895968040100883717400693503179231005186722590004582405965439793635533473560859394550838339400892732668628843601027175473261018205071536656930616850450295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517732051984015850896581815466247379678691595081417320122227932356769631548202081538642404358886812216111453612261941515443060612868073406809233595716279062431607)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517735553949147850797133928467104088699536106028298390993522168120285923882667979061540268417835564430382983311321999634890987311303930750136163469614846460495735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046716492293418312648220161009004055476534050516250755656056268506152090796399123977107202429482255596236738164891730386958794788083641171428973587898893010551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632851373743880704583115775252984295388913030088033602840274870129253977866843531714386583198263285338333873308934280863903158922686419854819385274423397780224248257331101646915447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842972265480365517735553949147850797133928467104088699536106028298390993522168120285923882667857674582630071201913321961632963989534227943454029160257281559900914064916409943927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694598536539476164046723035798542944772975851201261789975963619330420411537441481739442278371682161471078438120798213452708580818026388891111117624501986489686551182460913242408823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYYNNY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 2048 1 68027911 sub_13NNNYYYNNY_part35 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part37 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901243913952854364624790314000088198044397411320779938664143874689316200164598152693209159197314880922130655367966437294619100570058247043321863643271487387095782890939154110124542656926107881769335)) (pinCover (nat_lit 265186750533712639786796868334297231419860533315443282669807411377208163667157444303266215310270430238152312671078960265454616377995530636603783845043132523602817224346053434219903073631779333646572340239074920567))) (.split 20 (pinCover (nat_lit 710029599218078169874605164355843024894315055948935313547304872689438130855428941296012400838294551186018153297911459158009245733683651058085390481999315159532553418467765834446177760144348666711124463734116383581829493688489806199)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901262154813146158312793755702695018796957027622022796227152367991440511400846072912009827628656095686319817035051650505169449215513556673678729888822436226308546890393265033273226086031656301431159)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265187649400418012438616569273680282207841581641474868085971677341960275271472932572366573962348479636303198141173258491545917364394227942890620538285069123190819878317944826107838544869508447013678510833176479863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133537269739177520014026555028323183648519799680901838707043134842598515576216218905874977504762641164967459936857480796398957634828554456513003103337979168058753516518565693945382798731003365239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901243913952854364624790314000088198044397411320779938664143874689316200164598152693209159197314880922130655367966315907456563619592843871775232659724116834245510042500660424403354612621574654724471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25443270018594769014373943361750398725993187625638445461311808580032745177939133148780041728219130287784989978075182508666149678550878341228241242461154968951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 719269871211488571434167651864767901243913952854364624790314000088198044397411320779938664143874689316200164598152693209159197314880922130655367966437294619100570058247043321863643271487387095782890939154110124542656926107881769335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 67108864 1 1836803 sub_13NNNYYYNNY_part37 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part41 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471030008904438009183914209023198760046832133934652772742672201883814247909774898785612150992784761543451640845617555816971432581388137056652091013841124591991))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631778655165191984267503743334506479780294393399308523379057055066633520585944532944507099751100548642394269781729394581304104158144729883787681074015897463)) (pinCover (nat_lit 115203026720540384842110592404297445811666779547353680093959437696007467767245239696772694350785976294629816686231078812653106026017648179004296037395567847646782478848981198049010670663067764599)))) (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762874326933695066274541927770751732279463814692939781214941723904199300998142294006500286983733629314989779768554437599813861210166659447)) (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471030008904438009183914226147206790936984706690938774010357154307249625430818067038494040868685958550995488740499487916137466910876255954280550629585523313015))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631778655165191984267503743334506479780294393399308523379057055066633520585945929686583524877707845467400937079617874650494133447448455840894776526142179191)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110111812854104362082407043189125634299363095492368399928778058623305173198091410273320350022969233996085139801155289019955661253030683065149062984077631555959)) (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471029157029880902441558395009398730170073260255536422206855749115861858847694535587910191590657050253074128254671043306778138384138384581829799752452988209527))) (.split 20 (pinCover (nat_lit 115203026720540384842110592404297445811666779547353680093959412536802663314971203882242387436444456307146823546988655691189629246710051947804246852946183458480276145684739752382176681644056905591)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110111812854104362082407060313133665189515825856681535316962633996128840774186588182186697443206011116673311969895839316989255848027285201438470595037023439223)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762811776198563124865944273921415935829123463904838811147323250998620303814837542364121220117304295905980058645326661660676439975266355575)) (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471030008904438009183914163596471658995576109037089438213906813956461524460750448565588461871502653799353109673633058582728457189753028178341413208350623009143))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631778655165191984267503743334506479780294393399308523379057055066633520585940827654190611705755292917539511792451482448274288360115273900990826295231252343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762811776198563124865944273921415935829123463904838811147323250998620303814837542364121220117304295905980058645326661660676439975266355575)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110111812854104362082406997762398533248107090295507550146657226182302646304484827453662208768150195282682777507675554779103321687765348157502955187913037449591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762857202925664176121969171484750464594511391257562260171773471022309425096945286462652392101801530148955450280435539971354245465767938423)) (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471030008904438009183914209023198760046832133934652772742953533260013914578595673284157042066433501113571667706932332438807091055314562007702204137941897316727))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631725475354495734056420208740955284526880061312318315931949785501008865037275599188750226624874050847903681743763431603431731757480767628515381100007130999)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762874326933695066274541927770751732279463814692939781214941723904199300998142294006500286983733629314989779768554437599813861210166659447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110111812854104362082407043189125634299363095492368399928778058623305173198091410273320350022969233996085139801155289019955661253030683065149062984077631555959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762811776198563124865944273921415935829123463904838811147323250998620303814837542364121220117304295905980058645326661660676439975266355575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823669712151289144700572949821659377477882278394849797581048689899561330451616383771740197106759357445200784211018991990727401276215497717198649178068923608562219677527904075215961312390547831)) (pinCover (nat_lit 4075162651916844855093024844626170807927934968411847528701848588463459221770759557155534347249012801601097499664154952567))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631778655165191984267503743334506479780294393399308523379057055066633520585944532944507099751100548642394269781729394581304104158144729883787681074015897463)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1433361733678685290435662415343778931363182177663937858037146609960771978167114806715433147321818151060315146366201849847918061445127247546917802725469152476697255522616874209835696292752969646021327841194781879515109829329975115781585676542200056439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488179259142813601058453966500730566861300127586074059013950815169962318569129264918583599078525773078672104091753471884897875352528753656738939823039994153593088363601675866968661008399206263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 4065075738330531024341910963244752466482064704376495236315075254551603371263145443445608608183371378581853333213183804279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621621138961507715002870737823286973802160746581479803839523013434124042577578415481595959470158895532131718033854630866901441811007974633919071157002415482973202272264461203667363663268225894992014457461623776939551568692115409271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYYNNY_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 7 3 1967872 sub_13NNNYYYNNY_part41 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part42 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620103504642510819829256512058011644939771675909340551728527075824283154006118513464696480352037480307966757339373239541350559049308700617339279830260146954368865319349315198171125150764522515494386035138116004676455129257664842103)) (pinCover (nat_lit 620103504642510819871541605409133758453315312996078250761336805599285291367035857640473020711188832128239853210083404304518581327386391109895965479741291700460124636878196574750382623363765766638263608671412136636371852757761526135))) (.split 20 (pinCover (nat_lit 115202743968167632858455510248102094592852977744708666344591026846518625465127841898090701866848214640681743834448943887844310784209977317215808903180824652658014941029924502127880037069357057911)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50084891315368479732287817052955949062484190712799477378784469851341434336282719446665201126773465781786891629660034927260347865406738864333273524112901341394100850770249320055)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896506770061617411131548796115539775526072623236936961349712605052326221096559799703646326758932982266846810823101824474555285783945150418143232635306235106081960420140694598105250023868279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620103504642510819829256512058011644939771675909340551728527075824283154006118513464696480352037452005247687178269794977937088388265130219089375037076661606261394762727098962658465602804370831815799255605442988250168591225721981303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620103504642510819829256512058011644939771675909340551728527075824283154006118513464696480352037480307966757339373239541350559049308700617339279830260146954368865319349315198171125150764522515494386035138116004676455129257664842103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227957409185524278150441796510470985004205133228557499244291660813759742604559829286683094887438261218797300347909216438383921357527920741250299247789431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNY_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 3 2 1967872 sub_13NNNYYYNNY_part42 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part40 : AttachEnum :=
  (.split 2 sub_13NNNYYYNNY_part41 sub_13NNNYYYNNY_part42)

private theorem sub_13NNNYYYNNY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 3 2 1967876 sub_13NNNYYYNNY_part40 = true := by
  unfold sub_13NNNYYYNNY_part40
  exact joinAttachSplit sub_13NNNYYYNNY_part42_ok_lit sub_13NNNYYYNNY_part41_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part43 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762857202925664176121969171484750464594511391257562260171773471022309425096945286462652392101801530148955450280435539971354245465767938423)) (pinCover (nat_lit 620105008011989766108542541261124123771367623816035932764387894987199112471030008904438009183914209023198760046832133934652772742672201883814247909774898785612150992784761543451640845617555816971432581388137056652091013841124591991))) (.split 20 (pinCover (nat_lit 115203026720540384850054031847763029212631778655165191984267503743334506479780294393399308523379057055066633520585944532944507099751100548642394269781729394581304104158144729883787681074015897463)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762874326933695066274541927770751732279463814692939781214941723904199300998142294006500286983733629314989779768554437599813861210166659447)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110111813672464501050643774661348584895182056211751905832114915878731451849963360861444267806267238301973433056761599359570164631826578993523128400550988614007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762811776198563124865944273921415935829123463904838811147323250998620303814837542364121220117304295905980058645326661660676439975266355575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823986729298233731578165212196975110112664728661468824762857202925664176121969171484750464594511391257562260171773471022309425096945286462652392101801530148955450280435539971354245465767938423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620105008011989766066257447910002010257823669712151289144700572949821659377477882278394849797581048689899561330451616383771740197106759357445200784211018991990727401276215497717198649178068923608562219677527904075215961312390547831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265659418311391873821003887201373118411111763059252064588066106100198959827305511118111761744788761094956752726666139153110101955810010871408365612119829273804744263560321269587578768500594095457197622940490336375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNY_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 1 1 1967876 sub_13NNNYYYNNY_part43 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part39 : AttachEnum :=
  (.split 1 sub_13NNNYYYNNY_part40 sub_13NNNYYYNNY_part43)

private theorem sub_13NNNYYYNNY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 1 1 1967878 sub_13NNNYYYNNY_part39 = true := by
  unfold sub_13NNNYYYNNY_part39
  exact joinAttachSplit sub_13NNNYYYNNY_part43_ok_lit sub_13NNNYYYNNY_part40_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part44 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201463803003100468757669167208253517753145060747170082782757581868589090758800736350577687211012154859760470909548140620956168597917057352643324788400395048765691907318342131145643738962856311)) (pinCover (nat_lit 620128697919549684246154366281905841002898920996864391960256199028447128030034740484701598536808164791418686833887509344678989350482695963005921133602818042049395048714306310980698028809947766846654297197584554701084051981995084151))) (.split 20 (pinCover (nat_lit 115207482296941694605618424749176511342094728996817220975134796155556617180340099230548755879853638819471424155352737285758781788187698754803056883480869821274447775962518750807507137129589245815)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201463803003100460846964631554350507703111981563972977271761378888767955100441309121619516253396781418401437886246054072450563951004138978269803421762128408286919902284376899718583404813355383)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201463803003100460845030475811629467759236310284109747109335318955243762469452067990391830368765613743940714816061053370236283379892574586398185168694682592734205429359145192245335957173176695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201463803003100468757669167208253517753145060747170082782712155141488039502775838787243158445624227507037021885097920597267047315809313254112152803903160805790300272209463820467838248461273463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201463803003100468757669167208253517753145060747170082782757581868589090758800736350577687211007160112731649992368165152718450831766260305789044510023795252740369343711524021968856646465620343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620128697919549684203868650596243474823201146785856155881880076904832937785118362610480551055600949068842486245088447948637567419723260121047398994948793661589374144777187268607189581864667788508372461304410706235007359585585465719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628232483498780687683795786187410872868721046576134699881414505633513081639949453827782622698507355924210193520745874098513701596179545195761120362574522951807602005949701173056454418838325111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620100543494434276740726900610258808909897230713698137788935568583583740878583938090022330840103676826547831122924949034269740863885667804689771721567542524381283389801636903467457488048625700100616706155517157397312538452390054263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNY_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 1967878 sub_13NNNYYYNNY_part44 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part38 : AttachEnum :=
  (.split 0 sub_13NNNYYYNNY_part39 sub_13NNNYYYNNY_part44)

private theorem sub_13NNNYYYNNY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 1967879 sub_13NNNYYYNNY_part38 = true := by
  unfold sub_13NNNYYYNNY_part38
  exact joinAttachSplit sub_13NNNYYYNNY_part44_ok_lit sub_13NNNYYYNNY_part39_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part36 : AttachEnum :=
  (.split 26 sub_13NNNYYYNNY_part37 sub_13NNNYYYNNY_part38)

private theorem sub_13NNNYYYNNY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 69076743 sub_13NNNYYYNNY_part36 = true := by
  unfold sub_13NNNYYYNNY_part36
  exact joinAttachSplit sub_13NNNYYYNNY_part38_ok_lit sub_13NNNYYYNNY_part37_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part34 : AttachEnum :=
  (.split 11 sub_13NNNYYYNNY_part35 sub_13NNNYYYNNY_part36)

private theorem sub_13NNNYYYNNY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 69078791 sub_13NNNYYYNNY_part34 = true := by
  unfold sub_13NNNYYYNNY_part34
  exact joinAttachSplit sub_13NNNYYYNNY_part36_ok_lit sub_13NNNYYYNNY_part35_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part32 : AttachEnum :=
  (.split 21 sub_13NNNYYYNNY_part33 sub_13NNNYYYNNY_part34)

private theorem sub_13NNNYYYNNY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 71175943 sub_13NNNYYYNNY_part32 = true := by
  unfold sub_13NNNYYYNNY_part32
  exact joinAttachSplit sub_13NNNYYYNNY_part34_ok_lit sub_13NNNYYYNNY_part33_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part30 : AttachEnum :=
  (.split 16 sub_13NNNYYYNNY_part31 sub_13NNNYYYNNY_part32)

private theorem sub_13NNNYYYNNY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 71241479 sub_13NNNYYYNNY_part30 = true := by
  unfold sub_13NNNYYYNNY_part30
  exact joinAttachSplit sub_13NNNYYYNNY_part32_ok_lit sub_13NNNYYYNNY_part31_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part28 : AttachEnum :=
  (.split 25 sub_13NNNYYYNNY_part29 sub_13NNNYYYNNY_part30)

private theorem sub_13NNNYYYNNY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 104795911 sub_13NNNYYYNNY_part28 = true := by
  unfold sub_13NNNYYYNNY_part28
  exact joinAttachSplit sub_13NNNYYYNNY_part30_ok_lit sub_13NNNYYYNNY_part29_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part26 : AttachEnum :=
  (.split 24 sub_13NNNYYYNNY_part27 sub_13NNNYYYNNY_part28)

private theorem sub_13NNNYYYNNY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 121573127 sub_13NNNYYYNNY_part26 = true := by
  unfold sub_13NNNYYYNNY_part26
  exact joinAttachSplit sub_13NNNYYYNNY_part28_ok_lit sub_13NNNYYYNNY_part27_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part24 : AttachEnum :=
  (.split 23 sub_13NNNYYYNNY_part25 sub_13NNNYYYNNY_part26)

private theorem sub_13NNNYYYNNY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 129961735 sub_13NNNYYYNNY_part24 = true := by
  unfold sub_13NNNYYYNNY_part24
  exact joinAttachSplit sub_13NNNYYYNNY_part26_ok_lit sub_13NNNYYYNNY_part25_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part22 : AttachEnum :=
  (.split 22 sub_13NNNYYYNNY_part23 sub_13NNNYYYNNY_part24)

private theorem sub_13NNNYYYNNY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134156039 sub_13NNNYYYNNY_part22 = true := by
  unfold sub_13NNNYYYNNY_part22
  exact joinAttachSplit sub_13NNNYYYNNY_part24_ok_lit sub_13NNNYYYNNY_part23_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part20 : AttachEnum :=
  (.split 12 sub_13NNNYYYNNY_part21 sub_13NNNYYYNNY_part22)

private theorem sub_13NNNYYYNNY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134160135 sub_13NNNYYYNNY_part20 = true := by
  unfold sub_13NNNYYYNNY_part20
  exact joinAttachSplit sub_13NNNYYYNNY_part22_ok_lit sub_13NNNYYYNNY_part21_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part18 : AttachEnum :=
  (.split 15 sub_13NNNYYYNNY_part19 sub_13NNNYYYNNY_part20)

private theorem sub_13NNNYYYNNY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134192903 sub_13NNNYYYNNY_part18 = true := by
  unfold sub_13NNNYYYNNY_part18
  exact joinAttachSplit sub_13NNNYYYNNY_part20_ok_lit sub_13NNNYYYNNY_part19_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part16 : AttachEnum :=
  (.split 14 sub_13NNNYYYNNY_part17 sub_13NNNYYYNNY_part18)

private theorem sub_13NNNYYYNNY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134209287 sub_13NNNYYYNNY_part16 = true := by
  unfold sub_13NNNYYYNNY_part16
  exact joinAttachSplit sub_13NNNYYYNNY_part18_ok_lit sub_13NNNYYYNNY_part17_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part14 : AttachEnum :=
  (.split 13 sub_13NNNYYYNNY_part15 sub_13NNNYYYNNY_part16)

private theorem sub_13NNNYYYNNY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217479 sub_13NNNYYYNNY_part14 = true := by
  unfold sub_13NNNYYYNNY_part14
  exact joinAttachSplit sub_13NNNYYYNNY_part16_ok_lit sub_13NNNYYYNNY_part15_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part12 : AttachEnum :=
  (.split 7 sub_13NNNYYYNNY_part13 sub_13NNNYYYNNY_part14)

private theorem sub_13NNNYYYNNY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217607 sub_13NNNYYYNNY_part12 = true := by
  unfold sub_13NNNYYYNNY_part12
  exact joinAttachSplit sub_13NNNYYYNNY_part14_ok_lit sub_13NNNYYYNNY_part13_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part10 : AttachEnum :=
  (.split 3 sub_13NNNYYYNNY_part11 sub_13NNNYYYNNY_part12)

private theorem sub_13NNNYYYNNY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217615 sub_13NNNYYYNNY_part10 = true := by
  unfold sub_13NNNYYYNNY_part10
  exact joinAttachSplit sub_13NNNYYYNNY_part12_ok_lit sub_13NNNYYYNNY_part11_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part8 : AttachEnum :=
  (.split 6 sub_13NNNYYYNNY_part9 sub_13NNNYYYNNY_part10)

private theorem sub_13NNNYYYNNY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217679 sub_13NNNYYYNNY_part8 = true := by
  unfold sub_13NNNYYYNNY_part8
  exact joinAttachSplit sub_13NNNYYYNNY_part10_ok_lit sub_13NNNYYYNNY_part9_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part6 : AttachEnum :=
  (.split 5 sub_13NNNYYYNNY_part7 sub_13NNNYYYNNY_part8)

private theorem sub_13NNNYYYNNY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217711 sub_13NNNYYYNNY_part6 = true := by
  unfold sub_13NNNYYYNNY_part6
  exact joinAttachSplit sub_13NNNYYYNNY_part8_ok_lit sub_13NNNYYYNNY_part7_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part4 : AttachEnum :=
  (.split 4 sub_13NNNYYYNNY_part5 sub_13NNNYYYNNY_part6)

private theorem sub_13NNNYYYNNY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217727 sub_13NNNYYYNNY_part4 = true := by
  unfold sub_13NNNYYYNNY_part4
  exact joinAttachSplit sub_13NNNYYYNNY_part6_ok_lit sub_13NNNYYYNNY_part5_ok_lit (by rfl)

private theorem sub_13NNNYYYNNY_part2_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNY_part2_trie [1443591] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443591 9 0 (.pin (.branch (some sub_13NNNYYYNNY_part2_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNNYYYNNY_part2 : AttachEnum :=
  (.pin (.branch (some sub_13NNNYYYNNY_part2_trie) [] sub_13NNNYYYNNY_part4))

private theorem sub_13NNNYYYNNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443591 9 0 sub_13NNNYYYNNY_part2 = true := sub_13NNNYYYNNY_part2_branch sub_13NNNYYYNNY_part4 sub_13NNNYYYNNY_part4_ok_lit

private noncomputable def sub_13NNNYYYNNY_part45 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNNYYYNNY_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443590 8 0 sub_13NNNYYYNNY_part45 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY_part1 : AttachEnum :=
  (.split 0 sub_13NNNYYYNNY_part2 sub_13NNNYYYNNY_part45)

private theorem sub_13NNNYYYNNY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443590 8 1 sub_13NNNYYYNNY_part1 = true := by
  unfold sub_13NNNYYYNNY_part1
  exact joinAttachSplit sub_13NNNYYYNNY_part45_ok_lit sub_13NNNYYYNNY_part2_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNY_part46 : AttachEnum :=
  (.skipNonCanon true 21)

private theorem sub_13NNNYYYNNY_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443588 7 1 sub_13NNNYYYNNY_part46 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNY : AttachEnum :=
  (.split 1 sub_13NNNYYYNNY_part1 sub_13NNNYYYNNY_part46)

private theorem sub_13NNNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443588 7 3 sub_13NNNYYYNNY = true := by
  unfold sub_13NNNYYYNNY
  exact joinAttachSplit sub_13NNNYYYNNY_part46_ok_lit sub_13NNNYYYNNY_part1_ok_lit (by rfl)

private def sub_13NNNYYYNNN_part2_trie : Trie := ⟨12144640719605935565167049274384397420756930826257559028797117832659476568455381174480278722692023052393561828777265534579621041739402466548471551013076204137764748343974810488512519540443678950404537271427867272173795839055725085996345591155033399891491931081277967183662435197469044186135005790080374240100486367200695863815967713693321630634692358759034464510762104472559317542349371959735602365229168925511586283617615423779161864738832717132236922265181504354208142712069500132257336154778862751980761144⟩

private noncomputable def sub_13NNNYYYNNN_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 16 1 16793708 sub_13NNNYYYNNN_part5 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 32 1 8397000 sub_13NNNYYYNNN_part7 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 8 1 295942 sub_13NNNYYYNNN_part9 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 8192 1 16832512 sub_13NNNYYYNNN_part11 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 32768 1 4407296 sub_13NNNYYYNNN_part13 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 16384 1 8458241 sub_13NNNYYYNNN_part15 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 8388608 1 56623104 sub_13NNNYYYNNN_part17 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 4194304 1 19923008 sub_13NNNYYYNNN_part19 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 16777216 1 100663808 sub_13NNNYYYNNN_part21 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 33554432 1 67113217 sub_13NNNYYYNNN_part23 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 64 1 1053057 sub_13NNNYYYNNN_part25 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYYNNN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 4096 1 265218 sub_13NNNYYYNNN_part27 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part29 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50456009541874216900612282642034473675484653812394551145035579679462118518003219936382607654216985829884463006929979161827829177774434375110666722623941657989859849380236101239))) (.split 19 (pinCover (nat_lit 311870552915512551725481403029613966061605696353542210324577364861850957572835707533046606154109440134858356614800095693422130839983064005951904674715482037840200712725840437767525776852703581079473606353112074359)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 135252292402101670940080185805189487182954756125329304887711855581853787150939007115660171830921766229742246182046235627414492246172567720338967508575927301568514953296363701738981724284738144119)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311870552915512551725481403029613966061605696353542210324577364861850957572835707533046606153461672076450666178718096479686877370175608278628085057539235175605454799096208224530602860209623926825975286567492192375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311870552915512551725446324725498284893591008997046257510810861063165031144522474480081160926030951119185283864265934429359491060344399950502253745238460535986056326650493113756173604540698535445945237908382877815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1422866476617695208780834936799122068704784427688422908608828664252524953116922124403446059356215240421807578211625865526882512088372856080586990025572924897906443494880550936631794450292500474498230599396157036987725964378814491605632651631159937655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311870552915512551725446324725498284893591008997046257510810861063165031144522474480081160926030951119185283864265938767040195354809716444224690508253702881336667343123723758974742406721813022709515113643871111287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 719122825894728022568218300126335411196791348483830344253104771739716731266728866284098458191737522107887809790705966012419227782458583855605434821987893155075286723860039733445798915685811535307732210565141593837803907681852393847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 65536 1 919047 sub_13NNNYYYNNN_part29 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part31 : AttachEnum :=
  (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 25169964562446873639081871136629766765445365142241452578585936539826400503064794364035362939344958633502644423549774261198739498416629423389541745648378316151))) (.split 20 (pinCover (nat_lit 116913963707561955643011244935882065840660919254613646892419055037150985618151195843017085465746248563857773563516915606033526672906978401174428746668422178651382673891151364863080650221650511735)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344657763865434300593604045356671011244047980443855764587700966262460821461566376498566668271293959626682197504674208869851189792387348983572195947649740447417975)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170870727420232753142723628953816159756681658304605141810076231235934671089796821110148455586085867136868271287191823762519005660679103914327922413861864823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25170870727420232753142723628953816159756681658304605141810012019038259416128294587418370401833042039483222764775634731109174771490935645701767701486285358455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115296667520893456016701975523259586696968415695170265554642354845891778204795382340603677577653133024186655277673620052449521092239028562451032299983819672027512293242290872815223788556211390327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 267621695414782741301318884791590244228668525928475516537032798574087019295448038202698711884568561973659528750019736165330056403992523478349688884608840370150267633544184389304423671358036601090918681225198045303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50332100924217529072361631309331587737884163693473286523043944693212470885402931658571899428236498548465682286828997935716660010960227539614234165577574695392087600992333858423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 2097152 1 1835907 sub_13NNNYYYNNN_part31 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 265649234759238353580131052619976174473009188936212563141213515860566162111983395438147087075281158243920737385161517975037649429130713344828372680858992192413174334979520966206039873725167078275999050893639092343))) (.split 26 (pinCover (nat_lit 25438121539468303332532432327820330558858654935623941877307369163738818522010650010849376034109004627691783579368154246997309480502943470424159856824481744247)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25116406980417444895598126521247159810316976751384449374396745451886386363665489835254314707404262323770536807930577929062598843081632015503385458414218446199)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122547917319856450949561354753332585428055913667742730741849382641952355121427972651029534515755152152893275598655863399407326627932354844961532167898867880772767334976096634743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213267926283880303320746590466813673387700078468273201589027974109190274239583887461757861183941744509821088995863995929928386584077886250405439465282198386730018015610743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 268926384515959008913266350025836231584042151656548659354269662739277602284553036295071760103726252264274828254550637765502098242541832070827130474606926227144842641955436926433026826013094796700476563948768397431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270018594769014373943361750398725993177621222772957836052949605663987176357904501697268668066953294522760189930348240231676850850386732065752041130624375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122547917319856450949561354753332585428055913667742730741849382641952355121427972651029534515755152152893275598655863399407326627932354844961532167898867880772767334976096634743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 128 1 68944643 sub_13NNNYYYNNN_part33 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part35 : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017478914278756217442934193411170894142406594637747115943535101176507260665843134361899256436725307715445939622018467343914557088936552766854360879664713696887))) (.split 19 (pinCover (nat_lit 711543648123763349391990559286197346207305047175433447856288992981688322935367859982257637132184278816218921407100396560604365885197613864130535651565627570834259726799627198582051211199919653274563228499322354107326761044072073591)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 711543648123763349391990559286197346188966497731378280270953842409602871439433953426329171144297612855931816693366513103797619387712743423219509114301055270342104863044742487856297473044011124286492138832606804437369049224691911031)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614040484213917970346307579177329181258566301101732355613675817820288265178865189294472268491883219956096291279223345727861129610158073498504728988919859904257997446744774210748469117002656383097948267050856659099663273560572823927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614040484213917970346307579177329181258566301101732355613675817820288265178865189294472268491883219956096291279223158263209044382405320905829712154491027498305966313403017150080951290177538557913943207473263125584286266733766248823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614040484213917970346307579177329181258566301101732355613675817820288265178865189294472268491883219956096291279223345727861129610158073498504728988919859904257997446744774210748469117002656383097948267050856659099663273560572823927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614088027777369191848492950407718605424591939750518484559342422725627661287940308000557939967807709896595190057393766203675421189470430886271128240467637071219242388742327211286296151115043189025005339125589806896211402336195971447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 266297701089107374497353683420955795268314525941981940878737198566327357676301547534127077382221593798151056491983922198963321232536397799225170409351644308605936420143945875651149993321532594615682074847234623607))) (.split 26 (pinCover (nat_lit 133541335426300308236584863237078282370958300133777043374570386430649502495913568299754423406089718820162601848597436939968708221359955496506862642612401264145295785886741165472583185197070419831)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 311869812204509070457053157039322426120578386654590739318751934589302564828046650542762973398008930792855954041528525321348931534315583633787042956594872163809977203951702203291692441074518250882821430014189635703)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246468968074637509667442737817268726356016090021922147195481109240706515426136767370074554764830103018469348910629180681370252971859269331718936015423493550534597506318044540307575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311869812204509070457053157039322426120578386654590739318751934589302564828046650542762973398008930792855954041528525321348931534315583633787042956594872163809977203951702203291692441074518250882821430014189635703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311869812204509070457053157039322426120578386654590739318751934589302564828046650542762973398008743328203868813775772728673914700007960475371444321375389772004882144710233431594563088844273025521816570813745596535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311869812204509070457053157039322426127772480349550832217838603112314089289977467572347939904091467028778757730178316012254233260933545008069092909510859634095353057609132632937250347352880608214467136931353725047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311869812204509070457053157039322426120578386654590739318751934589302564828046650542762973398008930792855954041528525321348931534315583633787042956594872163809977203951702203291692441074518250882821430014189635703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYYNNN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 2048 1 68027911 sub_13NNNYYYNNN_part35 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part38 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 265640093803816433154611031200405024003656190590345885993007258041535603373897467364873718536765861311887897393646438277812428769893389944115968009982409038478749046417940136698888328536102751046221883759177762935)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269583901502877545128772155450933299234903781390230378609907086410188097560787410256745828225733574427499041568778852709655553188658532905152336459781644175708322251343710041094966990164977292276422248707229091959))) (.split 20 (pinCover (nat_lit 115203026720540384842110469780002720555491123511216943139191333606356251267434758316757048088669642313227815614952556951403934192605939453024049854248005634388133894580805502165115903904542885751)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269583901502877545110442830301777684654646448618784049150360875147951319924823613800072003944479689627245383970979615250409168505782290665473127875375465602032883717224292027702673295935588857532299713294332201079))) (.split 20 (pinCover (nat_lit 115203026720540384842110592404297445811666779547353680093959412536802663314971203882242387436444456307146823546988657087931705671836659244629253520244071938549466174974043478339283777096183187319)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976819193503595864607633805936340450299352985542010310074548367906547306929257771307832333910218880775662999879219356394139651367107321556607902765797952841713527)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 614040484213917970346307577765072976858708592918551636945659209011834937200934077050206117215967387555591438126393938800848148581801906794186347786599415939080748559631913468955463150623759646293410518753548747545210074358013233527))) (.split 20 (pinCover (nat_lit 115203026720540384842110592404297445811666779547353680093959437696007467767245239696772694350785981289376845507148255082831027255738453720326295559684666535309777985614558560175390602976780355447)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 618588877062471817122411103992322750246388519005104581915162721747606893725502040456346327878764380052702021637345179289564796176101313030403676125271530646075491054379970867911331399803775148692478590159600597282085648764664678775)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488179259142813601058453966500730567023883928020504084062333778909109532933385558607361977061222796419742868958556266440165495091572666235431902225330913897362354545602206439362536593025009527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269583901502877545110442830301777684654646448618784049150360875147951319924823983241770204047268764188861261357160543954113579826040052152330354251197787149023835364467746565394943203475875103523077565795942926455))) (.split 20 (pinCover (nat_lit 115203026720540384842110592404297445811666726367542983843748354161413916571991825364685704143338874019811220851599591251107663295784179775081666396933866964534125458301227779860022253233682515831)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976819193503595864607633806305782148499455774319936366290608554474219788381129614294202926262169215066228838456646856729174556721057598951356694313126573311526775)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976819193503595864607633805936340450299352985553072885056446231943197916332374264441582748988596630694642623271524673786039502979198729318599517264559579352663927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488179259142813601058453966500730567023883928020504084062333778909109532933545778404080091268075650369504482093276894988759880702370531115743700971795513815419334682810584663685796494142736247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 21720912368939848056639141868150516838718537542069087645459518124054618410004395136720591915489091894401583915727787197716576883448524139827898428251773797751))) (.split 20 (pinCover (nat_lit 612524353264400021358882478820307727010487162430791378505005791318668797633856926510948594959714985555600021289163788342529117511288564108873255233280890561544602888981951416319735181889736737549495076072409750041299592248407624055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 621618154676963230122714536140592972791085837787232618664075456110549668206083289562665922891099375154780607569378127295638377132506191015859911583230595295154974682674737982928323217144375062402201452657244715528866843365238442359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976819193503595864607633805936340450299352985553072885056446231943197916332374264441582748988596630694642623271524673786039502979198729318599517264559579352663927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667281137219881772971228057005397198248098779953354822571487951333479216488218154764443599045485715458642160068682059647876331908209203909786394218650994039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1419376917849852832574527862571370216600048349848122559498579871200816535373356293014360898012755285131579271153825967154594672845699042878167720064319584610273318473264506130067592307894011088914346454714728184985210074036040088033745245300010781303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269585255927611373134056721553747604849664357170827619515822906296768901774310901056447655903616179018566737064235193943843369629228028873882067734569899515341377470110645851516479754136779454554751375135950899319))) (.split 20 (pinCover (nat_lit 115203026720540384842110592404297445811666779547353680093959437696007467767245239696772694350785981289376845507148260184863420168910406272876156984971832927511997830701891742115294553207691282295)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 621621277767767233589146972457688472494787478883361585651881691535304872226829237804745816823265697839600844230512737303814909421729448066081331962764183802189447401025201355664160043899853862632882753421844959614310876524223400311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913968058710785047156401766150345701191751951125268407329083586227161570970002286261586029914734013748566305877120917569679322465014058385152147115775898710206970832593664092514214170189760375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115488179259142813601058453966500730567023883928020504084062333778909109532933545778404080091268075650369504482093276663401047711940422915314607088594493970243795035607931267832274568265298216823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913968058710785047156401766150345701191751951125268407329452673018225455798137407183190531719766638091798491284646952746814889079639292436744505837310992613227663717377417731846743319192274807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269594245594037295024355727875425023902780152666080497914802236068053684294147020758852432165916149492001969065438451197339043094248959455617392450852187456121320734718382673044871691249636152611044867432462157943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYYNNN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 5 2 1967874 sub_13NNNYYYNNN_part38 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part39 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 269583901502877545110442560407193462771345852096674418756189354222550569562426819840092710966505172936112373099404821343739085681754607174074053996705098246459170020056735125278226428631943260250807707898005817463))) (.split 20 (pinCover (nat_lit 115202187038113884901203068850026648535384210665638748016467668616376057090855292334436705201429515423225494745473205348195636302938167010372664207685480907059815748276891321960411757750967601015)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976822640148439229071556318724638813168080867470011202687651076312302332479549796007067673797017286008529481759429146995922389411972801050440496166085977068144503)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976819209425610728373647653459910177091607333548765916437964025407206954725077740005585013634338414743235651075817383447900059059622318085625414345310349332318071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487339576716313668102216926035489769399546035253894082911771175629182521843556655717930164368893156959079632047438904623482581120258507758541246449777533381085440253013291241623142654813407095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116913380670615231269440221344440976822640148439229071556318724638813168081525797682194606219545240794599426251918952431731082720552119702849330967892680382334867807234961705083957239443276957559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269583901502877545126781388514376780267703954769394943749308209827813227818465141860363271036932676125061839952340074189145036108434738302103650181440719171177144123434340562050953134460252087594111330724965517431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116917866705058346853411792712953965177597474417982237464115773932759453366950020343983206317569140291846604169667217560291131938615412505746201106308364429642765777847453218012486379779392538487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 4 1 1967874 sub_13NNNYYYNNN_part39 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part37 : AttachEnum :=
  (.split 0 sub_13NNNYYYNNN_part38 sub_13NNNYYYNNN_part39)

private theorem sub_13NNNYYYNNN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 4 1 1967875 sub_13NNNYYYNNN_part37 = true := by
  unfold sub_13NNNYYYNNN_part37
  exact joinAttachSplit sub_13NNNYYYNNN_part39_ok_lit sub_13NNNYYYNNN_part38_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part44 : AttachEnum :=
  (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 60 (nat_lit 2356531947968122493486466106327358935975573782339482845228122569879925184899377882566878728179686889493380842120968911946064697228153903412713143852277323412697634855000061768850995896986720356538484073061493602975542235161066495277851783144375937459107992619133979400881289794888545765321474578946147524359261240667858111954202529191555745084759275078526055829101436243160269156864729529632527653109388234903772992965445829892881941594267671091623443120974136036581794591477160084444165418919667865830909834093510025481950708330813841524802066832281061566194276044568514705466090298004934403396815540572756115473756342102661623542658638346473935260141976680931741682165342895168146639329836687684572390371550231672730175335307864021706359308095316285354007452986948487689203660541542592122085104380286588564818895809309604518453929247943656328148073824962427333470781818481747792820809412772990246178541684163769868657787058826203796730602380441031313904988641300383558905558899506800678068904162459079270487694860135051132072465907245026068607044349792535929850958832641937345569926651251218293722176)) [] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))))) (.split 20 (.split 26 .skipTie (.pin (.leafWt 132774140 1 1 9 128 none none (readWits 62 (nat_lit 12529472952803164467586094902934502555567793112028542503576205419293912202102452716910739392156394630711621764960429484618249483551975641534036721727914364449147504766381462453436950521351994827036656929710160240253491000813150779415649136075478673495156589686210408193748486021987198166486659507300249391949206372999712436083655546696832080113234207498094643456811960541337240742118820027805638748222282542060273711698904697267585038583414332847400955484575398604940135098005687590067523900353018927127264776906333740413076504799087095837379277243939221861668805250262756692932725487780199132022826002050004397360736473145103210166195168975141634824501865686266218024457125860522529071315873171003453370251798639428145201684894009920011863263052955464050127596254233443253704129526136581796005764481780076325646890274069407907050418219537136380014967468718664249778422645440546907082475983654255370442779450687016043240801282168240404228876734830578249440099479608424937121507451043980933839656695675423665909386766657283735356403777721202748793519743149821858241172969155498524437217390579600864339692823078702395527681591208580500425792)) (readWits 37 (nat_lit 2292416373315358455087432177626264699254836385371119296820682582854706331508510679080365376546892692265928730080355697212913296845106574957573725293762362793725197542086354763085336460693245710303563299149953324350078758306754011887367030015121574239638180450011549876883720368010124621643347312627207570004915143723043712943569670854051690689025820244270481550031164343798417876670304548998751458376177440669447279976604801507228206435838968903646702518380602356688355038063594900521031841885923284667659804973732750898016951100712420381014146074941625725116610977986124512186019909996779445324018401309645177621770693865067563117756764177505579572099196181661319454245281352930)) (.split 4 (.cover [(2,72),(2,36)]) (.split 5 .triv (.split 3 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 15 .triv (.split 14 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 .triv (.split 23 .triv (.split 24 .triv (.split 25 .triv (.split 26 .triv (.split 21 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 49876084346447751170382736565239242253507288725122303745186598547778673338938173114407196401506428391525475627992629761331219238985897471370197854306647171517767010655721752183)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 60 (nat_lit 2356531947968122493486466193639037065249135927566718367298284091073131654708578600110434022232934539037122064275675769538375559017450097048593930624334641043066295765627315666542387502065841785299450354798569038006824873377944492016632959171845615299306235217381494686834910175453155501270526339707186474607334423345823371088400456977976047422546504917240498487877270487181626384317143932264464738110259900124115387924327761385402616551374154646386793665115355087880040817800035495640595049392055794970550008750853626272053819359467621835931592299369984453459342772219580589169406066707298280657054168537256760336961889017115299907890133159272546564470160264181447595358529306571368416884317711139453144614431799197517089212756837710046368217500550400144912985135498930289067702387063642641384726574352904041281992442789805134860698039393380225732337648235630638212738373675723136484977080673921252894345586669162807465606112209347446454373927484191628918535929047424457996827271275944825996682168080844823050773134737475273065762257560310348972452897783991990596119978994298223078699363264723212045376)) [] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 311933378994955715971599913077350027119395470804451120650808412146643206234620339365968453087524222665677438916220231498181573912587561748421239440753437196432395894725152104697197610882877078129912459379266029687)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446608293866847849594467804184292376885040403133860345321725624148645392069559260520953931423334952989850662837382356593161288146565752833123937300917116798583)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 61 (nat_lit 5433792718211023631436982574370631105829720013818017649253560380675857823986523321702626487481788959039597149593856510562225612640150904152519996411050610404006782829692287269290706267742451299164674467462225069236600810237648262388029510409902941741164535971035437844994128680583132338512027980251732456380354853983215919358394804713927798776052786104607522516311040776629757586175048007242048697149729945426218585509396487419388346930880817224869379896317512418160503295950391631788076935376929320601775558016205997687826237164436038809521675545722622003019994557750564372046500302473284633252655602784063566873065653014959824650050947990015162011436044820732374001743616457109303454778368075056953310658766103870774542449219450780822704332624190784508022580677201174945945259133318740171785812222470934924038925014011975342321755788342240612973405531736074966733743181846075568052297003006151180749945734621037831562725744688773463666227867803890786106163520130854357743726476147849829365061244611465065050271829723154175218575172284270280183464130519483081257123415729541633153874339864967203976027474941162629368896)) [] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 719269401295924360455849177125375941490105917791275699500139714103479745809485965624206188873720877788017207903496249362775059733871380862909088072675330665325607963342792979332057408134424298257735558497787672656082754850326448503)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885804182497718837448846765925109030929640321991237627907577096042272975026695963127317522010079558715479551144303372154059941091702163255345944814831942305547418661568972663)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885804182497718837448846765925109030929640321991237628460624116757088009012763264221168810682575394435183869324233767885821120172148334917010378908688487116213715579053344631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 60 (nat_lit 2356531947968122493486466193639037065249135927566718367298284091073131654708578600110434022232934539037122064278134381979878756382431735643090059722863462192746323579599850405918351179745090362607471453691662658959847211914527001599289768856763082177499443004737112795709499571205390128547677705767728801436905773848220466673686694644945010524795394100601106081408909408998073823065559181285808740953262383293117800577470371498525950409204147666384124499611945512878900661357193432556986864799879355134761834938120011056898346442529278351028278862071440486445669922461961030722356830055520470306257873335898653694684831978366198695407484533246660463305851810996121966219015850141394490566862037228390406393055331843845990786632784479491640280723199803021521324649462528323608375936118813539988636476824890173841465842612383463192710249840327997160988062813707014286191480975536805671140897548209812368106645809448279268046706136221811374541580631606319734589300614400900060693710719147045811283803647168770323929157135349701063745305215822314877777011355940639195196657746294010212768717100569911102528)) [(2,7,15679084893203)] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 135279617195823469118251613144410279169358572677707556935703840162230818923969048075192360828983044002973867507234264545404341535488941506900298967079439710558590179759186177691967139854952826743)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446608293866847849594467827596715274041201077413989716225924415965920056542954421260483510133197276100553423786926241736515885600937138191215697824774905464439)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145843827550412068317149276778006722911560403707087039961406985804094831381135733217764377528287946874829841761919096741840329368517522105632375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279538870830081167885681528718462191056225326722251592877355323095956754878621521768489075682144845193475549199146145774885335204423703068713728050442272019007223188535888424690975426020968311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYYNNN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 771 4 69075968 sub_13NNNYYYNNN_part44 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part45 : AttachEnum :=
  (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 60 (nat_lit 2356531947968122493486466193639037065249135927566718367298284091073131654708578600110434022232934539037122064275675769538375559017450097048593930624334641043066295765627315666542387502065841785299450354798569038006824873377944492016632959171845724701650405958904341781173271158784784841939954277499794890212875859649077554244155584364714911960570697652317375571029134529956221436546518533630537364536628762917000992827546579429664968991616303727964712099165879889199721389952898651641513192429138237721306605288936218578330433060885011865528081845733587229378387812031237305537855739922918725914560071957476186126449880823174686191946409094776833102737199934103915860797604049139392176387224415427822045374234412784702670031832000714308586656520580182745804402169118046863351342784726997153884912483803530903624293724508989776814927928272533988820438068098622376304373355299374812694223005280648684085826503676664153009284074977862452801356330263631251003765276486971864484333840706376261607898731948712439208468286553039564655027459874603410200098896212928872041047475089522440649637682855596610030656)) [] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 58668147974636486955158895452881197341096264201519904328029575372455087234478989949276146059175665493380009980343939558182701712341414836394713977128698657546857675490412988023)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25443253395920770417546499770829644615663660435722593254481353768597763272938353212208436807496385705657901725650534127817099024441491253082167586553188058487)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114511476183728587930523328222558851420462786710981861162280561479505567302202868330965529679073299012075644583865551823645179806851072117774933045494777471663309372509613262711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715973917334449801618120235097479679961739784831392198249319470905409281674281505259460048358647644561197571711498224316695777171869130655327871108373579225679383172066581747611875133871884121213047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114511476183728587926714675250376378908675747247256762919188904742924636536963745234119090205212617250263569439529747899363876874444035926333117515617521036076624313760432064375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 259 3 69075968 sub_13NNNYYYNNN_part45 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part43 : AttachEnum :=
  (.split 9 sub_13NNNYYYNNN_part44 sub_13NNNYYYNNN_part45)

private theorem sub_13NNNYYYNNN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 259 3 69076480 sub_13NNNYYYNNN_part43 = true := by
  unfold sub_13NNNYYYNNN_part43
  exact joinAttachSplit sub_13NNNYYYNNN_part45_ok_lit sub_13NNNYYYNNN_part44_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part46 : AttachEnum :=
  (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 62 (nat_lit 12529439896634239414367508120562193752469886959302910369852833634540868374110246173192391120205635755084739414854608897039746618696085074699480997510554680376717272458069494209026066718514668653701838705321077955762232067774564837047889962151193880861659866367576148424791087312027860232283675469269579137437692027750910186658224466629658701501614784774857410973675698306696446615831047813159952077542538616505379343646270098197630551310130006963172316288925196295109572933188182583970792997219138721347442517349430582665323645853961247113658725103630777509997955774526134404339126360270156010424451912229232019203266828956339139896982956614647325962641847841729440276846102259132091071519510232244030276094562856655816467756835020392437395951189675483389212172421823761348688506869490983779167196755972313113914921546476764854309148300593418627212282867720435481022925758707561520248858452224201072982450112308953409219210017628672837569350003497082401910953070335639500342614124728532010215159186655898389837574328434153251121978702519911470103553404975737484263261103154018056178187908474121433596877108739737999489563531926492847017024)) [] (.split 4 (.cover [(2,72),(2,36)]) (.split 5 .triv (.split 3 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 21 .triv (.split 24 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 719269401295924360414445954741812529599384338617388319858625797813674790142070140889569487660336443931959912532196187869693357388217103536032691640623269170515336993823172123292290645317604367367390596494039940226524463837296855415)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 719269401295924360413789336620821953873530710947559198514212384567586433228221585696807389750298631386381260780203066353502084638917488733844143735712340387395537377535206436108293108982053681782839780197269625570228905913577703799)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122298517405423348254010208749394461220482627455408489219959404629291199966446588625241064508585148096749404232589064885083388432028297208358857217279313396455393358568433452919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1658522320719526247677837401777005592745867495723984325658715501410508743660268675793359532649314361763628325778153132648361610121679807357971273924065436322576884276967994640882423971604674806092003673573211648985661578917309840002765873970314021495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122298517405423348254010208749394461220482264030501002028272500248230427595893239600060715235821745731530416128499012374266717651380039314980886588253880383324882799976988608375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933582788345956888724503533775211764987497580893592744573716148338496640972172707714462404036455784353223440161382055995890420485915228420878945808474114931921321536454651287930924894099461765539151268801480823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 3 2 69076480 sub_13NNNYYYNNN_part46 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part42 : AttachEnum :=
  (.split 8 sub_13NNNYYYNNN_part43 sub_13NNNYYYNNN_part46)

private theorem sub_13NNNYYYNNN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 3 2 69076736 sub_13NNNYYYNNN_part42 = true := by
  unfold sub_13NNNYYYNNN_part42
  exact joinAttachSplit sub_13NNNYYYNNN_part46_ok_lit sub_13NNNYYYNNN_part43_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part47 : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 61 (nat_lit 5433792718211023631436982574370631105829720013818017649253560380675857823986523321702626487481788959039597149593856510562225612640150904152519996411050610404006782829692287269290706267742451299164674467462225069236600810242360131870641968761049640708725559388151213967627613504322860574044753758896414980893011563426743999794281215775541411187800962482137213024817821129515253042279674484871841168840509073141333764627405232839844598638628928093875410317980486817033399676653664590774300686668755619071176879662770618118748623226977332113425204387415861508270749057381723324249358978574765266462623712140518479691974791925747073321187023558287747873192618762272681186327266880210958108679274607519399752073964832714943050515825766843739675702077342531337269432441856728030315896223053130538636226570699175271194177694398242512006756525481860511193016495321869239156619954160077478092509878463935133002758341416082091955549294834329927809693034138073014978896845448195495973686334771385664290278621380304058254433084228759108771611092963784958637972603648374908659720535445589133635083973580752681274565523074525849717824)) [(2,7,15679084893203)] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 2 .triv (.split 7 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 15 .triv (.split 14 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 58668147974636486958590575657265482135299051272030183236577225453150112725046989910553048694528360461478037116976003330964551423600978329027514554821155405070708555736819041911)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446608293866847849594467827596715274041201077413989716225924415965920056542954421260483510133197276100553423786926241736515885600937138191215697824774905464439)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145845478926917834274030869896664449935648772798488716897743924516268520196628216225504500072790126773795351586043441357371620828446188466407031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719269401295924360461192786996445846699315674352061408484731788301099265528190155253218932650734944479347122649544618522505089583273232087298002656319383259162078109669181734515264133446718019396402209548901107989260654160686221687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145843827186987160829957589873471745703942601586250665741836415355919406682828922090178257818314543916665090864534103366359577105584013176800887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933378994955715953644517436179956567531017973016567006430716830143625524596409798712486296123274412072227135710512255404811937671865868176361438766569326194953642409252451718142400555256054783926309316322265207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204202357186292148753816819283224096455909593981643333385600316033375270364182676386688282181426982278989878929746857888395461572134712113820646225186733800546854616950900954040183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 1 1 69076736 sub_13NNNYYYNNN_part47 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part41 : AttachEnum :=
  (.split 1 sub_13NNNYYYNNN_part42 sub_13NNNYYYNNN_part47)

private theorem sub_13NNNYYYNNN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 1 1 69076738 sub_13NNNYYYNNN_part41 = true := by
  unfold sub_13NNNYYYNNN_part41
  exact joinAttachSplit sub_13NNNYYYNNN_part47_ok_lit sub_13NNNYYYNNN_part42_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part48 : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (.pin (.leafWt 132249852 1 1 8 60 none none (readWits 59 (nat_lit 1021977954701616616085188084595831178661844277408939711188948571691167888530328517251187053830180666664001959462660605629626310271648970420227311145496318205517635533926355409012614573716553400570754176915646718560406184115170017355387927555487049457063349391160628539821245862194691432804655433705677740791193620123447512174546235706131501338313718756496051102882428514636410231773268833842802847076244921580180404482537248187711462389122268158734393921496925929432192520022551900290572231782181133957875290572843361305498894700803320251184708039104790044727495190087250941179035464695642182152148502659177805307605327363314775357249842480064427500140741439094668288755744248473959439008407753326695526810832349942489569445990185052171800316920819863423279351936544986211802997568456049994980702107050215905803998684483352394657316970675312063264578461180787137082593785228842918756688244411399786857028822481110259194542354297292694687096554769252767860530380141378388596599944133724480498239311540692263125423989322296620494382768918193512681218172607546697057478737299065509776448)) [(2,7,15679084893203)] (.split 3 (.cover [(2,36),(1,18),(1,16)]) (.split 4 .triv (.split 5 .triv (.split 6 .triv (.split 7 .triv (.split 2 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 25 .triv (.split 26 .triv (.split 21 .triv .triv))))))))))))))))))))) (.split 26 (pinCover (nat_lit 135279617195823469118251613144410279169358572677707556935703840162230818923969048075192360828983044002973867507234264545404341535488941506900298967079439710558590179759186177691967139854952826743)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446608293866847849594467827596715274041201077413989716225924415965920056542954421260483510133197276100553423786926241736515885600937138191215697824774905464439)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145845478926917834274030869896664449935648772798488716897743924516268520196628216225504500072790172445721518176110598037834242301849782028666487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279573680020716400351151002040011666585276065469265507420791043961722868308726717430520405505674220552863692682532291796834447380780789376737420874263016597814388292945477974342683949908690807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145843827186987160829957589873471745703942601586250665741836415355919406682828922090178257818314589588591257454601260046822198578987606739060343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656114511476183728587930523328222558851420462786710981861162280403869075874119525613989446300973505797577085863791996760482867296869115004087215128342322930157654742994092950620023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627252124656122298517405423348254010208749394461220482264030501002028272500248230427595893244397687846698803376110973701470266457282685078413393096813218872907692717585935493203114488563575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186303913121054355356714126145845478926917834274030869896664449935648772730136088785854918622751656155010082956599497005559681176129694431822340689165644399317835784980087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYYNNN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 69076738 sub_13NNNYYYNNN_part48 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part40 : AttachEnum :=
  (.split 0 sub_13NNNYYYNNN_part41 sub_13NNNYYYNNN_part48)

private theorem sub_13NNNYYYNNN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 69076739 sub_13NNNYYYNNN_part40 = true := by
  unfold sub_13NNNYYYNNN_part40
  exact joinAttachSplit sub_13NNNYYYNNN_part48_ok_lit sub_13NNNYYYNNN_part41_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part36 : AttachEnum :=
  (.split 2 sub_13NNNYYYNNN_part37 sub_13NNNYYYNNN_part40)

private theorem sub_13NNNYYYNNN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 69076743 sub_13NNNYYYNNN_part36 = true := by
  unfold sub_13NNNYYYNNN_part36
  exact joinAttachSplit sub_13NNNYYYNNN_part40_ok_lit sub_13NNNYYYNNN_part37_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part34 : AttachEnum :=
  (.split 11 sub_13NNNYYYNNN_part35 sub_13NNNYYYNNN_part36)

private theorem sub_13NNNYYYNNN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 69078791 sub_13NNNYYYNNN_part34 = true := by
  unfold sub_13NNNYYYNNN_part34
  exact joinAttachSplit sub_13NNNYYYNNN_part36_ok_lit sub_13NNNYYYNNN_part35_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part32 : AttachEnum :=
  (.split 7 sub_13NNNYYYNNN_part33 sub_13NNNYYYNNN_part34)

private theorem sub_13NNNYYYNNN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 69078919 sub_13NNNYYYNNN_part32 = true := by
  unfold sub_13NNNYYYNNN_part32
  exact joinAttachSplit sub_13NNNYYYNNN_part34_ok_lit sub_13NNNYYYNNN_part33_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part30 : AttachEnum :=
  (.split 21 sub_13NNNYYYNNN_part31 sub_13NNNYYYNNN_part32)

private theorem sub_13NNNYYYNNN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 71176071 sub_13NNNYYYNNN_part30 = true := by
  unfold sub_13NNNYYYNNN_part30
  exact joinAttachSplit sub_13NNNYYYNNN_part32_ok_lit sub_13NNNYYYNNN_part31_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part28 : AttachEnum :=
  (.split 16 sub_13NNNYYYNNN_part29 sub_13NNNYYYNNN_part30)

private theorem sub_13NNNYYYNNN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 71241607 sub_13NNNYYYNNN_part28 = true := by
  unfold sub_13NNNYYYNNN_part28
  exact joinAttachSplit sub_13NNNYYYNNN_part30_ok_lit sub_13NNNYYYNNN_part29_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part26 : AttachEnum :=
  (.split 12 sub_13NNNYYYNNN_part27 sub_13NNNYYYNNN_part28)

private theorem sub_13NNNYYYNNN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 71245703 sub_13NNNYYYNNN_part26 = true := by
  unfold sub_13NNNYYYNNN_part26
  exact joinAttachSplit sub_13NNNYYYNNN_part28_ok_lit sub_13NNNYYYNNN_part27_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part24 : AttachEnum :=
  (.split 6 sub_13NNNYYYNNN_part25 sub_13NNNYYYNNN_part26)

private theorem sub_13NNNYYYNNN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 71245767 sub_13NNNYYYNNN_part24 = true := by
  unfold sub_13NNNYYYNNN_part24
  exact joinAttachSplit sub_13NNNYYYNNN_part26_ok_lit sub_13NNNYYYNNN_part25_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part22 : AttachEnum :=
  (.split 25 sub_13NNNYYYNNN_part23 sub_13NNNYYYNNN_part24)

private theorem sub_13NNNYYYNNN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 104800199 sub_13NNNYYYNNN_part22 = true := by
  unfold sub_13NNNYYYNNN_part22
  exact joinAttachSplit sub_13NNNYYYNNN_part24_ok_lit sub_13NNNYYYNNN_part23_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part20 : AttachEnum :=
  (.split 24 sub_13NNNYYYNNN_part21 sub_13NNNYYYNNN_part22)

private theorem sub_13NNNYYYNNN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 121577415 sub_13NNNYYYNNN_part20 = true := by
  unfold sub_13NNNYYYNNN_part20
  exact joinAttachSplit sub_13NNNYYYNNN_part22_ok_lit sub_13NNNYYYNNN_part21_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part18 : AttachEnum :=
  (.split 22 sub_13NNNYYYNNN_part19 sub_13NNNYYYNNN_part20)

private theorem sub_13NNNYYYNNN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 125771719 sub_13NNNYYYNNN_part18 = true := by
  unfold sub_13NNNYYYNNN_part18
  exact joinAttachSplit sub_13NNNYYYNNN_part20_ok_lit sub_13NNNYYYNNN_part19_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part16 : AttachEnum :=
  (.split 23 sub_13NNNYYYNNN_part17 sub_13NNNYYYNNN_part18)

private theorem sub_13NNNYYYNNN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134160327 sub_13NNNYYYNNN_part16 = true := by
  unfold sub_13NNNYYYNNN_part16
  exact joinAttachSplit sub_13NNNYYYNNN_part18_ok_lit sub_13NNNYYYNNN_part17_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part14 : AttachEnum :=
  (.split 14 sub_13NNNYYYNNN_part15 sub_13NNNYYYNNN_part16)

private theorem sub_13NNNYYYNNN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134176711 sub_13NNNYYYNNN_part14 = true := by
  unfold sub_13NNNYYYNNN_part14
  exact joinAttachSplit sub_13NNNYYYNNN_part16_ok_lit sub_13NNNYYYNNN_part15_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part12 : AttachEnum :=
  (.split 15 sub_13NNNYYYNNN_part13 sub_13NNNYYYNNN_part14)

private theorem sub_13NNNYYYNNN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134209479 sub_13NNNYYYNNN_part12 = true := by
  unfold sub_13NNNYYYNNN_part12
  exact joinAttachSplit sub_13NNNYYYNNN_part14_ok_lit sub_13NNNYYYNNN_part13_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part10 : AttachEnum :=
  (.split 13 sub_13NNNYYYNNN_part11 sub_13NNNYYYNNN_part12)

private theorem sub_13NNNYYYNNN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134217671 sub_13NNNYYYNNN_part10 = true := by
  unfold sub_13NNNYYYNNN_part10
  exact joinAttachSplit sub_13NNNYYYNNN_part12_ok_lit sub_13NNNYYYNNN_part11_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part8 : AttachEnum :=
  (.split 3 sub_13NNNYYYNNN_part9 sub_13NNNYYYNNN_part10)

private theorem sub_13NNNYYYNNN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134217679 sub_13NNNYYYNNN_part8 = true := by
  unfold sub_13NNNYYYNNN_part8
  exact joinAttachSplit sub_13NNNYYYNNN_part10_ok_lit sub_13NNNYYYNNN_part9_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part6 : AttachEnum :=
  (.split 5 sub_13NNNYYYNNN_part7 sub_13NNNYYYNNN_part8)

private theorem sub_13NNNYYYNNN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134217711 sub_13NNNYYYNNN_part6 = true := by
  unfold sub_13NNNYYYNNN_part6
  exact joinAttachSplit sub_13NNNYYYNNN_part8_ok_lit sub_13NNNYYYNNN_part7_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part4 : AttachEnum :=
  (.split 4 sub_13NNNYYYNNN_part5 sub_13NNNYYYNNN_part6)

private theorem sub_13NNNYYYNNN_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134217727 sub_13NNNYYYNNN_part4 = true := by
  unfold sub_13NNNYYYNNN_part4
  exact joinAttachSplit sub_13NNNYYYNNN_part6_ok_lit sub_13NNNYYYNNN_part5_ok_lit (by rfl)

private theorem sub_13NNNYYYNNN_part2_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYYNNN_part2_trie [1443587] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443587 8 0 (.pin (.branch (some sub_13NNNYYYNNN_part2_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNNYYYNNN_part2 : AttachEnum :=
  (.pin (.branch (some sub_13NNNYYYNNN_part2_trie) [] sub_13NNNYYYNNN_part4))

private theorem sub_13NNNYYYNNN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443587 8 0 sub_13NNNYYYNNN_part2 = true := sub_13NNNYYYNNN_part2_branch sub_13NNNYYYNNN_part4 sub_13NNNYYYNNN_part4_ok_lit

private noncomputable def sub_13NNNYYYNNN_part49 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNNYYYNNN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443586 7 0 sub_13NNNYYYNNN_part49 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN_part1 : AttachEnum :=
  (.split 0 sub_13NNNYYYNNN_part2 sub_13NNNYYYNNN_part49)

private theorem sub_13NNNYYYNNN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443586 7 1 sub_13NNNYYYNNN_part1 = true := by
  unfold sub_13NNNYYYNNN_part1
  exact joinAttachSplit sub_13NNNYYYNNN_part49_ok_lit sub_13NNNYYYNNN_part2_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNNN_part50 : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_13NNNYYYNNN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443584 6 1 sub_13NNNYYYNNN_part50 = true := by decide +kernel

private noncomputable def sub_13NNNYYYNNN : AttachEnum :=
  (.split 1 sub_13NNNYYYNNN_part1 sub_13NNNYYYNNN_part50)

private theorem sub_13NNNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443584 6 3 sub_13NNNYYYNNN = true := by
  unfold sub_13NNNYYYNNN
  exact joinAttachSplit sub_13NNNYYYNNN_part50_ok_lit sub_13NNNYYYNNN_part1_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYNN : AttachEnum :=
  (.split 2 sub_13NNNYYYNNY sub_13NNNYYYNNN)

private theorem sub_13NNNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443584 6 7 sub_13NNNYYYNN = true := by
  unfold sub_13NNNYYYNN
  exact joinPieces sub_13NNNYYYNNN_ok_lit sub_13NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYYN : AttachEnum :=
  (.split 3 sub_13NNNYYYNY sub_13NNNYYYNN)

private theorem sub_13NNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443584 6 15 sub_13NNNYYYN = true := by
  unfold sub_13NNNYYYN
  exact joinPieces sub_13NNNYYYNN_ok_lit sub_13NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYY : AttachEnum :=
  (.split 7 sub_13NNNYYYY sub_13NNNYYYN)

private theorem sub_13NNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443584 6 143 sub_13NNNYYY = true := by
  unfold sub_13NNNYYY
  exact joinPieces sub_13NNNYYYN_ok_lit sub_13NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366445845134188555957132843060987665773726203991)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 2 (.done 7 .triv) (.split 3 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 58656192390145297205327039609922862630274351784714216431516320096278684997352938922301621731882001524456559680757931044833088942716826120188087059137153846449466588486807651959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 7 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 21989067709179540506792127366192556395474685092231517750166158195340127469961397175168699762707644206991016430736571254135862294754285394263841394562223834487))) (.split 26 (pinCover (nat_lit 10892141785917240442192207555808324026779198586445248944847974926378534443734970999669936388332429175345965316284007760367938165085034775671)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204194446615226730462053079892676101931526826096220001180644798701304095135731270535942681765120968797626985575299587584935789600581485943276473276256531306943545070521379452422007)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949868736777758305731654598800773054319444512712312623030798429827598986869417477265179218299605378047015969748493830031495294182243915342735198380893306161271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297248033525425907052485757310572181493240635175927032069615972794651021535114878412417002042983190291696697932625129898224992190907829498756236511872568950126469603383414651160695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443216825997195569109227234895128614354837395022716423986533037373624931274574826721389159439419305007253918636398579986560892256185405974021816199767721335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370651571772453407265645832240609634251765284445439262742685038860064383960396470414851711172088021167031559731275412805319040843491978578036343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949867898776976002257241571244471644200828736063602578013856600271089647352540075026287408202448968817403676007632042266243834295246484687692211912175678720119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 115006810238502994569845770081955014788137873340902670581645253522481443439330078403195132832259649823803463463267561762596446218683830362396690145947048062759179396376851096387946873209262507895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 614040461079242618821466221906199272885243395448063967276243583272315008247937336043233882300697694285493675088877250290344932384648488573401847923106051919470174039653434161965119573976257958327186559287265899399959246825780218231))) (.split 26 (pinCover (nat_lit 135279612844739994466562098592514975714535168314822019569301422995241370353671564657839743474557794623593559356498761680896975177013432467242266286099178855867216031942584754847190123826963351415)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 50135251010968342447096953763426212667575654886278978246712919558980809318557809292982033689497617853231939213341964981809354645790626229634900799172808340188448212821315094135)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 10892141785917240442192207555808324026779198586445248944847974926378534443734970999669936388332429175345965316284007760367938165085034775671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415957831971293108261727995755795204192217171576383278886525915155651916430919732518070687594649408739721873115114920799034276242771090796795797702581010630775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265906547907654511480020663440010030392039702623433058652845965428754394987168753193011838115848232082520780720834078370875186199547370322837664952409398988887829045600239740485322226462963701564494352664363599991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338415689579351663202414050191460985277007096724573054471767619158851074097152695795618678165570665346441256799518016042309401114680033132967575216542975757191287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon false 20))))

private theorem sub_13NNNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443456 6 23 sub_13NNNYYNY = true := by decide +kernel

private noncomputable def sub_13NNNYYNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443344 6 14 sub_13NNNYYNNY = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNY_part2 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 4723871122949467971051896519127990733494263402374139044669979369749604248861175061731184774963930037976074428955741979511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525368276316969584690785261411342204894389625164710553955982197080420952020598092695143512887331152528759)) (pinCover (nat_lit 25438123176188581267488230563565617966064039689630685311495544451699237199337836827413172523486120461259034932364958206178365352648908916613778818808032724343))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843105432861650739496974115408135939987307345348890231360066097414754819656268732334269934424399395912645395293151340739478031154096791094903)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343602496712038584372677708579237118958677557267123882510050713894192448583963788595361945479388575368567)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202744036219688187982059978262650193317407674124664903843133657993332356251438687501301177308736808923029999569024037903759639869561598319699441212798453706756537004416572108221739294701782903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525368276316969584690785261411342204894389625164710553955982197080420952020598092695143512887331152528759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907817257432522724373115352296691026492637190975207291438695709909103723942783214134271871500810497901120643873009169210790475520580383876608133332401432459848278239217527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525368276316969584690785261411342204894389625164612665803309388429932930357161912701566788629803302978935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139138890443864393267665964423642614338335652471280793519592910037478908400891006435745972998304293782903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702274163416382061163140615920322486127686608806529261439970443615637738025015444631287952325953200391543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545255663142720983049155275810638044648293323119150462652145450120510427563435370018770164870696236053399632168515471223)) (pinCover (nat_lit 9536602127211084438716921258897394245228151687725213365757458556676898745223697077442399506162933525992423707002755211072882618264454169719))) (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545263241006583583086020381478079179446089942153479151410839951162534156705848821417124447485013200309331283882675472247)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 25438068385255945193394865808582363915377123243758577521475112285052075997508130306245624321357156401882575708793943883449248122591386274982918519411693520247)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115215902130833820063700537337883875867581862774806433736556535310135528891865872726165092892087542154413773193705149030959730297371598120143976149963474128501722952753303327232441953540238215031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545255663142720983049155275810638044648293323119150462652145450120510427563435370018770164870696236053399632168515471223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549571630323122836002065322556450995268479332430254214955778478831098380127215401202433790253310161795746976213200175361933121548334719730189500281676649137783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251971169910007608693908450177084590762497204111929360347908619339963186958904520516269790690720097670655855259854165352676745577480026559353116969877872669107261554116100753068740618590816119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545255663142720983049155275810638044648293323119150462652145450120510427563435370018770164870696236053399632168515471223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482992179287092096660174685397635785847395788729502400205922883004307282617287244223529176873090559366011475068658482848585712486268053428694132879576467319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26))

private theorem sub_13NNNYYNNNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443342 8 1 sub_13NNNYYNNNY_part2 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNY_part3 : AttachEnum :=
  (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 16 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 10892473408996588117073746216993002663152049669375382256331842042098480049844562707924137732644705138811955172219070809831659398373553800311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 58656318493331288457639110375812752659052051600997403727592733867399989595809646541401918055287505332650107310662584519405098806635443462511413249132954990825623774094426310263))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843105432861650739496974106770008437138526826513149437921141363764804350167555582283197157851212024819106371558189328760427959906397394568823)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640545656442014402900237026807435651559688357836264289209750943662523373221303730205303675918417847159136572240210992415513418614595047720311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57663283393178666120930883794643530611482074610884303299666262965849801427980404271616528365572609287857010098745840617402851174287200623994112681739634404692538281201544267383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352727202977644352712138789561612493698167154008857269612389287076368607600252631617903896729760509942860414749413279095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296958965847688791859752918688923524857661984487082338335582515279233871372141403689347534342557559298214734915737876219501582842749726135451235257989619060551843329840739124267839165851582393856115790529824887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25169964562446873640546450805746153741352727202977644352712138789561612493698167154008857269612389287076368607600252631617903896729760509942860414749413279095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49966917460099773033436172564674944504529718340895169982093230469960173729451475318644908227676415327737615401521241699789264725308871680944019758024005533552566601664679708279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25170070127708130027561234677572025038690457706363341385077794281071781858523412361442811320051751297129182802346623664420519379555396543101707935658832627063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9536602127211084438716921258897394245228151687725213365757458556676898745223697077442399506162933525992423707002755211072882618264454169719))) (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545263241006583583086020381478079179446089942153479151410839951162534156705848821417124447485013200309331283882675472247)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 25438068385255945193394865808582363915377123243758577521475112285052075997508130306245624321357156401882575708793943883449206584216517996361890275441328194935)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115215902130833820063700537337883875867581862774806433736556535310135528891865872726165092892087542154413773193705149030959730297371598120143976149963474128501722952753303327232441953540238215031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49966932558050914894723939949206946721057132178890238099474896949071290755282686614393064830691972277072666620218467186024913269707592902177483585973765384820775891463313753719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58037866091189816916388605977118267021906736524419081485414039835329878815086694648276236968243904865681178266026362476240788896988698170696730949211825776017392769905046259319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 58656192390145297205386483771349892669672968472077212274430602279190357925666027586732764496393643723895356201839567765941076495354736739619544871443134301050920939171730359927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545255663142720983049155275810638044648293323119150462652145450120510427563435370018770164870696236053399632168515471223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668957957144627691528352521041987674977349214357808690458702714986725696263988292151311002035697820594608896059635910637415973968968916263396653755926644087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 25))

private theorem sub_13NNNYYNNNY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443340 7 1 sub_13NNNYYNNNY_part3 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNY_part1 : AttachEnum :=
  (.split 1 sub_13NNNYYNNNY_part2 sub_13NNNYYNNNY_part3)

private theorem sub_13NNNYYNNNY_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443340 7 3 sub_13NNNYYNNNY_part1 = true := by
  unfold sub_13NNNYYNNNY_part1
  exact joinAttachSplit sub_13NNNYYNNNY_part3_ok_lit sub_13NNNYYNNNY_part2_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNY_part4 : AttachEnum :=
  (.split 1 (.split 0 (.pin (.branch none [] (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 7 (.done 7 .triv) (.split 8 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 16 (.done 7 (.cover [(1,4),(1,512),(1,1024),(1,262144),(1,9),(1,131072)])) (.split 3 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50705151504309095117909156596836883850564500312680047877331050415698980652610045825569121364493581953599094789302848668157663458006186422700677888303594747625153903994581026423))) (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545263241006583583086020381478079179446088060984341893605930706507351925717533345831709508426006012402722342825229485943)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49839495099150067326180900089292450395863933951988941365410973372857602623704597811193471683669685572090256110187667904164312757153495079952309487754492047693939576471302768247)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49843511037430849158440869353149503279390942298628438832760519300773125945019126613376669127001640853454967643078628780474114195594360170368598077077166598166395531931704100471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482154191278983690140187339909721531545255663142720983049155275810638044648291441950013204847236205465328196575119894433355225811689048146790691111069484919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963160299887071293395974286986099047297218466799778768668851050238568693662139854949350235019696087805167019200785731194677277947317106213233493470985575809587859854865925751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 614037546200516778740325239158641024764200121482896337031005200745047999859707238451252261894303008168716157647829837003303409948365417694833753008025901816064606126751078377063034448598318126952246337998346521008624664280918722935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971507632293349172874482992179287092096660174685397635785847395788729502400205922883004307282617287244223529176873090559366011475068658482848585712486268053428694132879576467319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 26 (.done 7 .triv) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135251971169910007608693908450177084590401429738761042801949069213249068581670697344645735794832149326174715258194052155298362149710588089847511951567074760530606489738045431160391656192528156535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 25443270018594769014373943361750398726628348275757405336905975899943708949542970655486841668973835857367396561966770937159776413152707159001097193325635110263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 311870482684049779417582744252339101005050524543919013977155262951275460846962424517462213327474816746178935717469658265993992612400090027159901427242098133582457635170345460251851874603196460132999530834787108983))) (.split 20 (pinCover (nat_lit 50703217348566374077750769066890988843105432861650739496974115408135939987307345348890231360066097414754819656268732334269934424399395912645395293151340739478031154096791094903)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549367821673788343602496712038584372677708579237118958677557267123882510050713894192448583963788595361945479388575368567)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116914021562895453938666389161041784208618601891004961938356970667230007999893042799214487345343316227559352447469623256782354982538014730504304544289758935824714783469292288493735987442771691383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21667227970208354579101507109199136495549712322027271525368276316969584690785261411342204894389625164710553955982197080420952020598092695143512887331152528759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487896574822116939973907817257432522724373115352296691026492637190975207291438695709909103723942783214134271871500810497901120643873009169210790475520580383876608133332401432459848278239217527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961226144144350253146353062975695671067691312485410174116715056902632669681543382061332759407180254925152999593083066374928998527239233524414482684080307088217202741785200247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668015209461206796888729124049579061567112384636369139138890443864393267665964423642614338335652471280793519592910037478908400891006435745972998304293782903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21668066776551627965455629149908950359771337938578809702274163416382061163140615920322486127686608806529261439970443615637738025015444631287952325953200391543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon true 21))

private theorem sub_13NNNYYNNNY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443336 6 3 sub_13NNNYYNNNY_part4 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNY : AttachEnum :=
  (.split 2 sub_13NNNYYNNNY_part1 sub_13NNNYYNNNY_part4)

private theorem sub_13NNNYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443336 6 7 sub_13NNNYYNNNY = true := by
  unfold sub_13NNNYYNNNY
  exact joinAttachSplit sub_13NNNYYNNNY_part4_ok_lit sub_13NNNYYNNNY_part1_ok_lit (by rfl)

private def sub_13NNNYYNNNN_part3_trie : Trie := ⟨12252249230081830797103484131464936178920120784700623205787042653849971235607402220852453211563470613065485413172877543241311087218003934450032030722599260994609323625890398982703069894703834630719663452942149848775647403948701380743411623759131841527880183999476559939115748481090491775545874790626817039504135057307532170344670579875511645839228459588561263115977430185386934545041019511333080445016117242375131645667851166317966807944721814711186651993093815386801876530332423274137589064882554145366732920⟩

private noncomputable def sub_13NNNYYNNNN_part6 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 32 1 16793816 sub_13NNNYYNNNN_part6 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part8 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 64 1 8397200 sub_13NNNYYNNNN_part8 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part10 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 128 1 5243649 sub_13NNNYYNNNN_part10 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part12 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 8192 1 16832512 sub_13NNNYYNNNN_part12 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part14 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 16384 1 8491008 sub_13NNNYYNNNN_part14 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part16 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 32768 1 4390928 sub_13NNNYYNNNN_part16 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part18 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 4194304 1 28311552 sub_13NNNYYNNNN_part18 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part20 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 8388608 1 52428800 sub_13NNNYYNNNN_part20 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part22 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 16777216 1 100664320 sub_13NNNYYNNNN_part22 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part24 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 16 1 33817612 sub_13NNNYYNNNN_part24 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part26 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 33554432 1 67113473 sub_13NNNYYNNNN_part26 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part28 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_13NNNYYNNNN_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 4096 1 265220 sub_13NNNYYNNNN_part28 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part30 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21882644883242189350226149924567597419727971643805422729028630041028635414097158310930561936357186923442377759039201228275092883925070599752763024278523741559))) (.split 19 (pinCover (nat_lit 135251970625493564979576997711930519978404642135567111752466882704374073226521887769110741154143488447095549881049399839224474036789703440255691603324923761578896870686036474309363250827562649463)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564979576997711930519978404642135567111752466882704374073226521887769110741154143488447095549881049399839224474036789703440255691603324923761578896870686036474309363250827562649463)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564979576997711930519978404642135567111752467180784031129773146986445260234003453395473388166747248393128560114484042702007836683140773268071498931284844701080584683132320568379255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311869812047591714412845479336719425496992093059302179049041942682018123620692206012818903069996584524378333244429188157267435021222764565742986343592613705807268080698166519186214883511013553144891704660208978039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913419831291844678973356213454044997824966933610372978901616637970875014464694641274162027801556807135532275404707691426927975735840937838017021230081899135886345550419120805982908821851866999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971521158381068303386116676247475136754916909338752475601761524168486523408856711373772168983433735959167827067527431705664300395837230198746364157659439305562616740621180798839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 135251970625493564971631422353354446142621268577748398446965143218355876412121502238326660411272202892212878311089881764528632127211059311763828808565046469433493895004192056604494770497121224567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 65536 1 919054 sub_13NNNYYNNNN_part30 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part32 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21989907346682121919174425605289435501848015820899918596635631554492152614266357136696099127876748249187599548555652377233711245155762894668636600264724841847))) (.split 19 (pinCover (nat_lit 133826207796050536800304929365514651015428261352934216019794316884569068305425347638057359935379904274562931463871204911394507318367542881011908421148201482682099422149142755430175898528821675895)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49839617723444792582356556125429187350632038041640157865211367839286935055337210026748019138505389715515414153425382162783503944766426029812026568311695649032083601134717372023)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 116913380670615231269314593211527455485325550549317945130340894272433634902301075891059614150521389388713222896512225167523145724849532834447936891881458703184795551743827058659770975670967076727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 133826207796050536800304929365514651015428314532744912270005400419162619500678761970144350142827011544128556119419873845150264191493769378806399009186167445659971794549806717685448198502830442359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49839617723444792582356556125429187350632037331825885429290074651454462789131072391088707732955532577272507355065536983813972748020774617580789392840818516122903427077965743735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 133826208340466979437491205522342562731708657545577857940213121698592861156092410827517898950468576365988573930031436568552927732224013199900423929580925423895723830292233770291726248010351773559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 25061971568789125330369624732372249981488392174568133647150252997255515388197496141801344562619748832973210697689292067838316244052345649677508535586435171703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 8 1 921094 sub_13NNNYYNNNN_part32 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part34 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50455768011964538502097757133873210396521305230494329727613893393228998298753671697373243639579648421101614441176168414322385191747779085630728903887207653270359891630867285623))) (.split 20 (pinCover (nat_lit 116913937600668979218662234821225346218808597279955529535050691995673121688275363416528018181798709323160314756174815671027296085432818625386690009574275173830706325703274010161065055743570937719)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50455768011964538505528482468563787608817787140263660005286569601508227034790828121913277319214651999144972993056442638475666511431796138487590689320552232977037410974443964023)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58040076302643551140010516360821176009762633520490501066743292609272817412480810434109152323512688614910354073610176679429151484097314391462901585313506587928720010816697534071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50455768011964538502135360901597200351082555263224109048188917938202277411675338894015899468844422009864745708371396490269323522090301703300784721371074087820978973518410745463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50001958962596633480628637512281105041437631465368479613300600596566520673889262556864112101185643282434517461612871652193917193856369495496571396592993770802682673883622475383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50459645964802198839872984713339156838062307939590748305367424949903251506514199728814653357254681058183738220022311347270964871779789863779737102373990179535704462256531244663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116057927406293923169817206466321708541820870521453283911676779724003297686461112665866982668253547920307038194970385965248259894441943842006502736844996627188152956579121701290108944427605231479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 2097152 1 1836803 sub_13NNNYYNNNN_part34 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part36 : AttachEnum :=
  (.split 8 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 614037523065841427254482033660870746503939662665490752156732168747427228033218430509138284582990214373415305922437963782863193279296791233564514794138322383383660806368935053542699012568134770810744770033642769340767311747527084407))) (.split 20 (pinCover (nat_lit 115006810238502994561053701913967255784522608029496206045541329857866525370678132667632768978113426552530327041156602002881012747180360461661995699339395006571214899404511935853652050760170538871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57912559183599630902451462245011379785783761124770454427870695995106748568574400212111101473077284336403465523477274927936124571509243240887303170019662154642391834842234947191)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135279627252124656122547917319856450946185062644160741635334392563730618612727855948646158171717481859352874668610452434359307044483062358770032133528440535508403236429832204282586643602041014135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628232483498780696386981830295207105739212457649485933325449746953568934672030343540974454631161895610791273157498862945663818046464553743493660475189685788896367619464994079660949264430860151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58668186303913121057840607489662827668090506609536968017393789717178905939364116805117372676579231631131854033610595702681350445775631187342706479788475004780599400280641111671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135279627252124656122547917319856450946185062644160741635331485164470721079232619668828497229301075396535550512875751214557967156310797989642210907752889018974229416475600834201849171542335883127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 719269817743020284232131673378815637361438334114014591511081321438330128205598407167108188831630211425230462367811664269779545557315633245830626092753372161107228125209995961712777264628688005695893441897232727085129687748217014647))) (.split 20 (pinCover (nat_lit 133541725247594204203362054734439425933822035384430971917872391869679534935317204424453718165033211065389709861407327740857211347353745750119525574874925678645340296308961411290139484653863110519)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843480907914370649705613668438859835397634158248566676930095880472148139107119610093050348391724169719173056641732027013200242199771616022579696733029729911)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135279538870830081166880782867867177129409292031807921694824962350333854710769584788897850595048296767026210318538417276952998493476253897606092962188080553934567994249261845728435118700471912311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843480907914370649705613668438859835397634158248566676930095880472148139107119610093050348391724169719173056641732027013200242199771616022579696733029729911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135279627252124656122547917319856450945968078582587084791955365566714846194249900534857114273907196759868389816394029745674072086177163228715204864082372628884946788965255711907643177496453121911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843480907914370649705613668438859835397634158248566676930095880472148139107119610093050348391724169719173056641732027012965270484950980346350626545286579831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589481843480907914370649705613668438859835397634158248566676930095880472148139107119610093050348391724169719173056641732027012965270484950980346350626545286579831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYNNNN_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 67108864 1 1838851 sub_13NNNYYNNNN_part36 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part39 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 115202469790486636893048781216740144372729712006294097409244300718397144435956931968023949056452931591765876618467815961371269200979881786620532050143226952831076588586744419787648737559731767159)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296326598241325812923601555645842060491070113179123627239252015302932000689702696147053046540707797502556755562171972970071435777396388184989758463782477015970632646558233651363763057420123083238235826307532919))) (.split 20 (pinCover (nat_lit 115202469790486636900744788363243488157971095774500181773750322428696252044595191076171720783943617142164647001744216807484529974878543508540143766077459870458271973693484270808986715030847227767)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636892925011970336891889417549805276138969286826087861687785045984440863292175532488486388308515112186217959925699156097931740125038535149030758896526906035582548070176727117137783))) (.split 20 (pinCover (nat_lit 49961107209016522619162992039924050756673020538269172051398306552380570752351197933293339766645262005036954751258291724535283070770307282195977583823231188384148029082621183607)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115211446554432510316077410051751465677184617983114725104877447712219562977348867765285536279547258158215018121722694806430239942859569998756268285655670375678317640815047478928205130811767326583)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296326598241325812923601555645842060491070113179123627239252015302932000689702696147053046540717799513284954366981515113882319992047591903759488258693461449102371576689336295564111781651906326981447519031068791))) (.split 20 (pinCover (nat_lit 115202469790486636893048781216740144372729712006294097409244300718397144435956931968023949056452923047948103237312893490805625046829623578109736600726767084705358288466521700410302194907121452919)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857283092705292604461697435492730203332075024476567465994610212110540013928532725264429699109906646769292125107708655748459786423774690216055)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115211446554432510316077410051751465677184617983114725104877470420378942456326237995975090321199384842276391158497602060909625333677192994689029804795090361872614976150281724184031506716059305847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296326598241325812923601555645842060491070113179123627239252015302932000689702696147053046540717799513284954087504240336268731754557968179839969998980963158076849562869736147636521354133628110347007479494281335))) (.split 20 (pinCover (nat_lit 115202469790486636900744788363243488157971095774500181773750322428696252044595191076171720783943617142164647001744215410742453549751936211715137098779571390389081944404180544851879619578720946039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857283092705292604461697435492730203331795547201789852406372722486816094410273012766138673587892827169144197517281137470243151983735153428599)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115211446554432510316077410051751465677184617983114725104877470420378942456326237995975090321199384842276391158497602060909625333677192994689029804795090361872614976150281724184031506716059305847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857283092705292604461697445494740931530600356743933663290587373690534864140067923750571805326822958271788397866005369253486895195427876964471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266296326598241325812923601555645842060491070113179123627239252015302932000689702696147053046540717799513284954087504240336268731754557968179839969998980963145816908619968822575216436475116489500462294761843263607))) (.split 20 (pinCover (nat_lit 612521392116323478270342593669469089210147788295575596039761336348381134697010350797341663715251455823832489233036389424527621095163695070678904797223746710606207118306383760059593922652734145506193860961947268285676905621898660215)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21720807622038730637861776647697585212418369938007699586869532850104603012224028229517688071735188553413132413046749685014206202992082721774746658730856744311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415874129956262806717563233176428806210961015530974589818267352053772820892907234241143394494432264643650425714348475417379838488935815458924337475139535004228658311207228301322739429157888721191218195868490960820742785028105145232112514069015104119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857283092705292604461697445494740931530600360030308248342729790500453514599178623512826122507859001744508998409941955598665278608859413416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325812924158485699590009800072067788986283743124733462455857283092705292604461697445494740931530320879469156049702349884066810944621808211252268519863866237758068050190698833836660376042670689159287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266295674615659277048533357391280449723137429186543699395808601008800414180638057046636543173934436514817111648097872612152690780343555202260191567058122013411512602205737566840073504388377259893790293600589908087))) (.split 20 (pinCover (nat_lit 115202187038113884909146266763582553538192399610944773552851943358210392783361963982708694710689199140589581717095322834297122396154022444871874152499403350350717538438953010776524032965482645367)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277048533909970185368268388262788710775448670420064516918477670053215535783934110141382949850976244301704064812594711721403379328876986057559923925046887981143783405089772522352434199595395953264759)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115211446554432510316077410051751465677184617983114725104877470420378942456326237995975090321199384842276391158497602060909625333677192994689029804795090361872614976150281724184031506716059305847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277048533909970185368268388262788710775448670420064516918477670053215535783934110151384960579175049111246208623478926372607098098606780968544357056785818112246427605438496754135677942807088676800631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277048533909970185368268388262788710775448670420064516918477670053215535783934110151384960579174769633971431009890688882983374179088521256046066031263804292646279677848069235857461308367049140013175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49964985161854182957327998870913209550999147278132699587636846707595874002810638470014152881095548986786546096615848823779294327380577333161038184146581671662415565187016885879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYNNNN_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 257 2 1967622 sub_13NNNYYNNNN_part39 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116343079944896351936803336739844244250627228615815509460734678216225892250347573643742815792806790244441522176619799264798351613322667428254776219535331754069703520867024432688757772838670239607))) (.split 20 (pinCover (nat_lit 115202469790486636900744788363243488157971095774500181773750322428696252044595191076171720783943608598346873620589292940176809395601678003204341649363111522263363644283957825474533076926110631799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116343079944896351936803336739844244250627228615815509460734678216225892250347573643742815792806790244441522176619799264798351613322667428254776219535331754069703520867024432688757772838670239607)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21988978753754677011995726937361691358096260915699041610803836906884886789860731054866902279106731243674834026538874424216436508371175864574826027126517728631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116343079944896351936803336739844244250627228615815509460734678216225892250347562278149475695131695198619774539979244894263208045225685450493873603246202597830851619998962873477861871219780945783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116343079944896351936803336739844244250627228615815509460734678216225892250347573643742815792806785249694493355702619289330113895556516631207921939256955154273678198303417614579580985746173003639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1412378170005264324218581616098367242779439063959476490168500181182475168309205307918331467484152797991534163501279216375232611928716528237133364300713906338840153802822157039737750995762261593293782180868444867923708894599802815162229992302061881975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116342797192523599937257188607201980975626633815087881345268661657639382622590981201143741404097767892674654491672398789772999339295662595998841071494873859593922022070333482711796142375379732343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 256 1 1967622 sub_13NNNYYNNNN_part40 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part38 : AttachEnum :=
  (.split 0 sub_13NNNYYNNNN_part39 sub_13NNNYYNNNN_part40)

private theorem sub_13NNNYYNNNN_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 256 1 1967623 sub_13NNNYYNNNN_part38 = true := by
  unfold sub_13NNNYYNNNN_part38
  exact joinAttachSplit sub_13NNNYYNNNN_part40_ok_lit sub_13NNNYYNNNN_part39_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part45 : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 115488218419482278245782272428771149666706522213500981269502292991179234491216031979804535427319969647548743753685058509040007718537621874488462838772149500574157055383894798223188323704209672055)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927769039891167925938643656648230451881953201528324494536889540573249349325678084321791990161271508736238596003921531016342361050345262409787560140099437283005177003038199764157754438327165660464876114650859639))) (.split 20 (pinCover (nat_lit 621621347173585878349822189463583606984298488265203145105138244792666642484707581683456891426818830339919721064367011663533152182642291684516658663972126826438837354721918354756042295113527319426772749366936017188670393546032810359)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 612524561476478184706470278471967338908976360660818609183179841643999639454695360317323828377985093328572267287257168184065508811560218855726275431131884717416019585287925205810478319322004094913917433097358330515783460631459465591))) (.split 20 (pinCover (nat_lit 621621347173585878346534704856542380638550124901542973160419064470151776924286974730865878102328996023152781117582605516796062394947260570683144303287420466783689147670682490542935996269339705608308290896080925559996481265333700983)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254564468201116144942197943627045665060340710949193798980310675184992335995369732606927459201413751516037216463489772863181803777463060077360671511675600347620381685304264567)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595356920874227663543567773955616510936056983610000488022074058553932979873601877032049395500580750459998742533948739006032066569520787829369035090082212497802686674992325586647637655168073741044774241302990753625469110877318577748868841200109297231762425170498181397959023521050748520338845997193444199710104612917463104714340268383539347993255125122722330060535537723705394183750271354384513507097433715741537594416686630118961693739967995198693444697823012544807884707185714935667786211409140868957496525869717759671772968809004899182381137910659122882756892990478273125604476463316068324448584393766762103118616867519339078804605374738250446437416391705414247426048360479000063139504268478887687412851621297089349958606776369015029431876917357794975885812563567046753652050955186805993306319270594375452096256089190709204772756144771428078850018268942916784949776483430428851953772423818393590945904777868904586139920344120368162821902058578923807421386308832976028507998618411391745431923303410041684047597210821788350224868011378412026011241801046788257505362097947545756626848992)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv))))))))))))))))))))) (.split 20 (.pin (.leafWt 132774392 1 1 9 128 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952190560566810808569779127768609874704858493239887609643496153897235922549295105847195738811848903604707272465889434217719494383770317685598082182285834829828708670638848879040133443818221462866036551508022666416824594062455073935463555708237030638524952861672277639692392062632575324412133078084084704900053069725405183422083177823903545500725459379306567406505668825724285425332698680871640434222378399759623510069485690297771746887430355894139661998410680391538743891414135730326667453411416943711644615420372278646491470519329059405895410904961717372952932465918178769556871380538243984684262537132263917234005038407912698025133467858046496863885250659578267103558356867563731917932169756651798267188668888730766931791063497893582903153177406529226921160875731710335955027665861818742896896713718221782534151863608992935971928068000505934699620931159601188542895924231533791947304417996726156800662986399756864546075962599461337338962136472318125081437908605692206717914647990181840091259901015613090135410471501112614652865263621103058607494239164555986318920928)) (readWits 37 (nat_lit 597342160360566365276077055646198988663361323357171640642751168327702638477810271710920975310073143663713717526793945502632322249441385543428269885251202110332598179263028450180495313967679692248408260639278190899577543832891063274297873997465913875440273071142164973826276590293487054642484467106066006720373751070032165583455899874815487701353923612365766656857508436448013463597145530760990591683592328726899574740955694273762238415291290871664080193872692135544241885800867842091983777024739825859533610525904968081999121401805345377099274641293526565717353125439737698282380070554466755617327950157169029315823496709658629366396960528111200243606317853570311085578475564291)) (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 .triv (.split 23 .triv (.split 24 .triv (.split 25 .triv (.split 26 .triv (.split 21 .triv .triv)))))))))))))))))))) (.done 7 .triv))) (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 60 (nat_lit 2356531334052182595356920961539341672841336100843746458127145131193694491883259271476535167655124592837933981588704648108411454671142299847781527125356586919022530203753136811289713430680070209521877793701002666618880005346944407953650968659944435424416558554915244001876734110530099899651993132604714515793715226372520079466783018134405369420889941057958218555831826153353951269900340805574223810338765873528536250634903411781549412360991664456477454642013073106373708567891435106475173338504454197168865956720809550375520567691722751893296896768906559383115370920099276159791792127625238141294526545386204275506398829302459915930628085943803055467256009061320598012579047285951844224419455004490300208235837557205557053962741454587700058980739101710768511559860528397162966364691533860635128628421626370009757664263908679627660057540872946183852274489661732040796823596801841132328139886469733384611565773721505806812529880271298882934122783186423261228555632197732672993651719215190770020777405946536010860682329237609425141492128473219608464248996806256929917528465052050350480205370370643201101024)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952190559549014560430553159688719767320242673640662527688745778334247371161664029634338934056890188785543341598851772944534412311025348223088204689393857134500003700811812249616744566634792340117557098332986626606756517236047210045140951261563746682393040034109655006723055428509625938982096830471298599707924055526069158421455958742992823977680775368770374548015779948906697527091547378682638807865447292864586006137309136852086168885430259264594551792831870418771961973202599827414337011164724305050923247613779541290674988984900665007764781853198247094776680031123285987702884221797481534741385499022767804566807292185208844875803137990403719160199176474446134189749652897733538360517990618476080161511607427152765574877079286843063818615709337163399398880521390362065594991150595019335591415422126823366479825324216331769580104164400196399295387259809419815734041937187417184301795704843774438933794223952952224735689109712794032406116958048732511694787423537931588930168722683285819389809628293873153042012406875423062432233611433959424661657884550191534316719328)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268927769039891167925938643656648230451881953201528324494536889540573249349325678084321791990161271508736238596003921531016342361050345262409787560140099437283005177003038199764157754438327165660464876114650859639))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090517951171612182182745398989194402430078606882449558497436249431427835621279708173401568274342703899488222610086430583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254687121980372791387612626566344702227213898451655557726621097488798256394462105589767781550350755473588193410926965024665844627611219384022448476531864085287817212596586359)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254564468201116144942197943627045665060340710949193798980310675184992335995369732606927459201413751516037216463489772863181803777463060077360671511675600347620381685304264567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 59 (nat_lit 1021982556763816137114561367173265861112038026972213500493853540609975228838799569031660696558080975484992707977350750977163269714500401489395534353419374318612162736778391390153410280889543505995048271099290840522228322502138600569211906818278379957996388503598584061041535055632209825440401535047405788285134245843906069758724521331823118693553020268538901595899659374649801421005840772597341862600084390127005682409337480167270938814597726526893358133620454745671757062249192122091475659119419854914544184770180513984314491804325480634527035617736170916220934169904637775027723226194769451827844507422885702390261432686361840294152617403789132678095174798066883829816235596840524666481875525094632806753442780899017586803766769791421219296055750300699945745361208504225581079823968865004379374238366243973897422601580124738250171610826307385103385019558504266385206634932551733225590094040381021697598801802424620125579032072123283625675258412842082634556034855219630230720433711903939913159309622209343248837845008448881676727734234246643370695655678345843198846330462933271710944)) [(3,8,17912736850971)] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 12 .triv (.split 11 .triv (.split 16 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_13NNNYYNNNN_part45_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 519 4 1969152 sub_13NNNYYNNNN_part45 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part46 : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116628828573891993273512678374993278286008303880063061588602285747825626599791327124655050235086317312442182035342724614462992630718636723907983023169227904718542912530493794771107229958016337783))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090517951171612182182745398989194402430111749144822982336408633383556106804633604208224609010451114279570375035384235895)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268927769039891167906174890906220501081764936855551768035397125786725954782275787932454470333173035614786375697444793852057845667043120370484283074396812350200308362641051931144676485763323724818503489798225004663)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116628828573891993274254687121980372791387612626566344702227213898451655557726591243266406211319045154267201670081611465053157520239127949117635593720668095303493959079894604595410466237313189751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952190559549014560430553159688719767320242673640662527688745778334247371161664029634338934056890188785543341598851772944534412311025348223088204689393867999331310510093931461328747939763770527135338045037648804916557270758592137483094109153551039206152471636710306785911947596201194446686365749207958587387000140626984782177837214621409448537806692118439078196560419669417057045406801244341577852620512586256901534284909306288961823337086447893131670237227941248341795477037227522569831419756407783134610645745590603473508538298041812186114783951294810921464776735991156643526844655869621852548284305412413583067805842512595981043757944244651141850921046674694621333902479238082000367032983249589173685968280022122284132273195314839607744809106634578524380183144884652323952373112711136238191749061339521806364523186525705264999466502517877848763656533271120296999572928563340072054036567881734846067507919544129778404909664295072824990385350794404263048024787453491522685108234083960688423245686119478695968774528866392521252459617286993179378279506525882072721001696)) [(3,8,17908441949211)] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 8 .triv (.split 3 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 21 .triv (.split 24 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50579691725701270002508602708059803155196114347213624454821809661991133689244434410512839537337263908362324776900176957617563649537957597376819585552209305304066700142763574903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part46_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 7 3 1969152 sub_13NNNYYNNNN_part46 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part44 : AttachEnum :=
  (.split 9 sub_13NNNYYNNNN_part45 sub_13NNNYYNNNN_part46)

private theorem sub_13NNNYYNNNN_part44_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 7 3 1969664 sub_13NNNYYNNNN_part44 = true := by
  unfold sub_13NNNYYNNNN_part44
  exact joinAttachSplit sub_13NNNYYNNNN_part46_ok_lit sub_13NNNYYNNNN_part45_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part47 : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 617072954325032031524858978628552122759588188995198434460476722580647809208141772501255173018654907913838483211433241064137525467207094184725611373156658448425045133941948954810061884354114518180596309273295202827049820463254735223))) (.split 20 (pinCover (nat_lit 3288983720135657947610987595100256336489890338382842373677213256274264358920195634543727146153864223866271428434841720289744415541074949666040390519627061897626934870771177583588693949426556629677883652383433245017714466075297976378831017778025532319365705259115613047)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 269585185696148600824763735839311659617521216040823333772581169198338661117268592963883855251825990097891691441276326712128941305294475617408264099681304229456940475365094897977181609845110623601737329934178977911)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848561512503345297139025043030301334108925830967821376762479166633066923990386005601428970934640929567168634799050002088263485908619371935377523381131591977838317395165220135713876169691506850990199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 61 (nat_lit 5433791302617245372480675131958486165606541939897627952190559549014560430553159688719767320242673640662527688745778334247371161664029634338934056890188785543341598851772944534412311025348223088204689393867999331310510093931461328747939763770527135338045037648804916557270758592137483094109153551039228910575130102249612841344500421280156144290283416033613685917976464999169148837968705660136594360287851586605250177599575833302298497673285894998565178686013138070849110557086127276783020330184280056249107031561096009644512423608290844195809570447371782777623237702784487270356965385074000253402684543230488138818576006952733556035274888858354216012238165772994476660241879630554976250318093996407489001270386340767469322843772343931954539532849215075435684476180377207111005667350042701393595662449140342189978756468816202675450236495350307495160433136607193720525705727350430277218221726434802017290322282783222334608940361002190233422942118847273779431438994341663409272818551089838460337944003899866599600780787973511510064163919069136085708025318209321636281868927069406843893898945142669908238577105712184929815776)) [(3,8,17912736850971)] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 4 .triv (.split 3 .triv (.split 7 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269585185696148600824763735839311659617521216040823333772581169198338661117268592963883855251825990097891691441276326712128941305294475617408264099681304229456940475365094897977181609845110623601737329934178977911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116343676035289564515302893945998928750965051658653975554870040919354139186144378901532802793717684042197958227292038179428250567923003197311468278353222491533268642930444717815726273318225184631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part47_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 3 2 1969664 sub_13NNNYYNNNN_part47 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part43 : AttachEnum :=
  (.split 2 sub_13NNNYYNNNN_part44 sub_13NNNYYNNNN_part47)

private theorem sub_13NNNYYNNNN_part43_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 3 2 1969668 sub_13NNNYYNNNN_part43 = true := by
  unfold sub_13NNNYYNNNN_part43
  exact joinAttachSplit sub_13NNNYYNNNN_part47_ok_lit sub_13NNNYYNNNN_part44_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part48 : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135251971169910007608564676415276514066437997500614795504591517996986150546830775894955393783997641890788755935703544676971168932822864719641239959833192881038185504268408887795018178077437200247))) (.split 20 (pinCover (nat_lit 115488218419482278245782513958680828064863279196195771373214955335351285264090517951171612182182745398989194402430111749144822982336408633383556106804633604208224609010451114279570375035384235895)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654267673121119920719502099168445208215792503910358665961156649701977888631481034552301622528618021441299186498659781792180526843392599764374439724049466918519)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115203065880879849487449119553033522126804893752771352918264201765195644482841925431906194235544744439725147790539366387474917057610767078206676810916041343096384346616917973503270318475420370807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 60 (nat_lit 2356532035670399621790686941081850692735964474241428640037018228198765535112195647058133858600487703194481900210533211757047538166163729371528151465412928219074492764379709320402814908805168015545445667574245085940179535969734658123799381272067641122071563509517153288441885013690440322619411389963310504965058696760119690437629042763445734717384131852978842635116472872538504532474089393053765226522716905359745492193014706571285690583731647585664969199066530148564825798485292584472331019177768545798740920006370795270759838510827821239067697211771417042713815156219668855532439337717412633317651581759645246276741677776328864542029267048882675486322067758184828120713872654529859619550939390115770387045988151744028006999187926963086656830720498200540063250219284884434017157709081834553720146821760378814986358598586099310744916528947156263387084285799218210690822241141700798825140917612041482341888559536123537808040512694030515043584389954673250199202417849694574301289907925937210100913641942427825891488257577409895113519168568759399040646538660374877759403755091278924477454583974255563640032)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374469003344654267673121119920719502099168445208215792503910358665961156649701977888631481034552301622528618021441299186498659781792180526843392599764374439724049466918519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269584727160512848544042101938224816288045850118097521612284968338767463536165229985368900482187191974072283849880108056666098989656049863476178797828774926584585563034051080471078515267380520615724506428526889079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703356926438273973546676316224981688191583730692047791537028212901135719779975912004532129184585288725418163513284904669183317982775838133274169768012225066324138649974998647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part48_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 1 1 1969668 sub_13NNNYYNNNN_part48 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part42 : AttachEnum :=
  (.split 1 sub_13NNNYYNNNN_part43 sub_13NNNYYNNNN_part48)

private theorem sub_13NNNYYNNNN_part42_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 1 1 1969670 sub_13NNNYYNNNN_part42 = true := by
  unfold sub_13NNNYYNNNN_part42
  exact joinAttachSplit sub_13NNNYYNNNN_part48_ok_lit sub_13NNNYYNNNN_part43_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part49 : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268938042899588145533979931697344443548036255851912720622971572370263964244179791466385390856778886019879109487235135174202709582478405288510414471600427881859590344564055122687776972887835359271016972820622346359))) (.split 20 (pinCover (nat_lit 115492673995883588001346908747104315653382820116257381779078911046232182353040773940635998908693974322546202380739195574785023226115331495626543526539490815831752371693968132149233049969271768951)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116633284150293303029818838493484176522694643986305887063794871522803125604025044661031113269566118321115601545680976891788524501171116059162583012715903479508331177734765785685062881941939029879)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116633284150293303029818838463999645132424885339503324981396102424951880345089215618742953611283364924281791115527743121290459500528145686898215676130298100336142516574636488420698927178983933815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.pin (.leafWt 132250104 1 1 8 60 none none (readWits 60 (nat_lit 2356520108503291965065788096695813131914437147215400856423475539705649051813437478614394008255635098152138489574935956724520523850159939324413719692675675669648652969728901247999047932479320025989341555968254075036628606737560567114413467314428534613082573546537551126050335759326983061307942315175012833526028173835364570231925764574300631906609009438626526382010193046384800380849824133041136903879473564664294832661375170813194044783120906273941974111628278887673836889675127021667449393405410424299149982366671643326321854017448861582265444633549874957846314865297424409606207141639679920632855902896954496131846957542479550653768401144375912212944671365375105760672221983348453221450861948616746912991026662168661781076580337558882911029765966298789120062473090557134618369358173706741186502758620686322666215850206631153682738944042873280199701248386864855574406077166682461420420154340950474042266528120894296361441099000320392386947425949835055529337768662094559718079145582675330246184805209107294468225076150574212287081897952347126434967437532885399212127161578874642855910374969286247582944)) [] (.split 5 (.cover [(2,144),(2,72)]) (.split 6 .triv (.split 7 .triv (.split 4 .triv (.split 3 .triv (.split 8 .triv (.split 13 (.cover [(2,36864),(2,18432)]) (.split 14 .triv (.split 15 .triv (.split 16 .triv (.split 12 .triv (.split 11 .triv (.split 22 (.cover [(2,18874368),(1,9437184),(1,8388608)]) (.split 23 .triv (.split 24 .triv (.split 21 .triv (.split 25 .triv (.split 26 .triv .triv)))))))))))))))))))) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116633284150293303029818838493484176522694643986305887063794871522803125604025044661031113269566118321115601545680976891788524501171116059162583012715903479508331177734765785685062881941939029879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50581624023946860075600080199174717787252142077468334825440355775016016186426347515923110058020822148993575227282323618246288611218533576543394786445862898976745455191809328759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269595539820374461070372302019227121634053601985997296452787015709052443662850351561316823837230097001933070482118684753696415719830160040559513833560115583932889123361117540439365585389317150934758420927981291639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50705065207883967933568340271220584055910776571834776721974478823069159801529734491266003601989314133876853398113009927320736446895416742943042324738389836355589558257372628599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_13NNNYYNNNN_part49_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 1969670 sub_13NNNYYNNNN_part49 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part41 : AttachEnum :=
  (.split 0 sub_13NNNYYNNNN_part42 sub_13NNNYYNNNN_part49)

private theorem sub_13NNNYYNNNN_part41_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 1969671 sub_13NNNYYNNNN_part41 = true := by
  unfold sub_13NNNYYNNNN_part41
  exact joinAttachSplit sub_13NNNYYNNNN_part49_ok_lit sub_13NNNYYNNNN_part42_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part37 : AttachEnum :=
  (.split 8 sub_13NNNYYNNNN_part38 sub_13NNNYYNNNN_part41)

private theorem sub_13NNNYYNNNN_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 1969927 sub_13NNNYYNNNN_part37 = true := by
  unfold sub_13NNNYYNNNN_part37
  exact joinAttachSplit sub_13NNNYYNNNN_part41_ok_lit sub_13NNNYYNNNN_part38_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part35 : AttachEnum :=
  (.split 26 sub_13NNNYYNNNN_part36 sub_13NNNYYNNNN_part37)

private theorem sub_13NNNYYNNNN_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 69078791 sub_13NNNYYNNNN_part35 = true := by
  unfold sub_13NNNYYNNNN_part35
  exact joinAttachSplit sub_13NNNYYNNNN_part37_ok_lit sub_13NNNYYNNNN_part36_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part33 : AttachEnum :=
  (.split 21 sub_13NNNYYNNNN_part34 sub_13NNNYYNNNN_part35)

private theorem sub_13NNNYYNNNN_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 71175943 sub_13NNNYYNNNN_part33 = true := by
  unfold sub_13NNNYYNNNN_part33
  exact joinAttachSplit sub_13NNNYYNNNN_part35_ok_lit sub_13NNNYYNNNN_part34_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part31 : AttachEnum :=
  (.split 3 sub_13NNNYYNNNN_part32 sub_13NNNYYNNNN_part33)

private theorem sub_13NNNYYNNNN_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 71175951 sub_13NNNYYNNNN_part31 = true := by
  unfold sub_13NNNYYNNNN_part31
  exact joinAttachSplit sub_13NNNYYNNNN_part33_ok_lit sub_13NNNYYNNNN_part32_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part29 : AttachEnum :=
  (.split 16 sub_13NNNYYNNNN_part30 sub_13NNNYYNNNN_part31)

private theorem sub_13NNNYYNNNN_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 71241487 sub_13NNNYYNNNN_part29 = true := by
  unfold sub_13NNNYYNNNN_part29
  exact joinAttachSplit sub_13NNNYYNNNN_part31_ok_lit sub_13NNNYYNNNN_part30_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part27 : AttachEnum :=
  (.split 12 sub_13NNNYYNNNN_part28 sub_13NNNYYNNNN_part29)

private theorem sub_13NNNYYNNNN_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 71245583 sub_13NNNYYNNNN_part27 = true := by
  unfold sub_13NNNYYNNNN_part27
  exact joinAttachSplit sub_13NNNYYNNNN_part29_ok_lit sub_13NNNYYNNNN_part28_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part25 : AttachEnum :=
  (.split 25 sub_13NNNYYNNNN_part26 sub_13NNNYYNNNN_part27)

private theorem sub_13NNNYYNNNN_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 104800015 sub_13NNNYYNNNN_part25 = true := by
  unfold sub_13NNNYYNNNN_part25
  exact joinAttachSplit sub_13NNNYYNNNN_part27_ok_lit sub_13NNNYYNNNN_part26_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part23 : AttachEnum :=
  (.split 4 sub_13NNNYYNNNN_part24 sub_13NNNYYNNNN_part25)

private theorem sub_13NNNYYNNNN_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 104800031 sub_13NNNYYNNNN_part23 = true := by
  unfold sub_13NNNYYNNNN_part23
  exact joinAttachSplit sub_13NNNYYNNNN_part25_ok_lit sub_13NNNYYNNNN_part24_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part21 : AttachEnum :=
  (.split 24 sub_13NNNYYNNNN_part22 sub_13NNNYYNNNN_part23)

private theorem sub_13NNNYYNNNN_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 121577247 sub_13NNNYYNNNN_part21 = true := by
  unfold sub_13NNNYYNNNN_part21
  exact joinAttachSplit sub_13NNNYYNNNN_part23_ok_lit sub_13NNNYYNNNN_part22_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part19 : AttachEnum :=
  (.split 23 sub_13NNNYYNNNN_part20 sub_13NNNYYNNNN_part21)

private theorem sub_13NNNYYNNNN_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 129965855 sub_13NNNYYNNNN_part19 = true := by
  unfold sub_13NNNYYNNNN_part19
  exact joinAttachSplit sub_13NNNYYNNNN_part21_ok_lit sub_13NNNYYNNNN_part20_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part17 : AttachEnum :=
  (.split 22 sub_13NNNYYNNNN_part18 sub_13NNNYYNNNN_part19)

private theorem sub_13NNNYYNNNN_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134160159 sub_13NNNYYNNNN_part17 = true := by
  unfold sub_13NNNYYNNNN_part17
  exact joinAttachSplit sub_13NNNYYNNNN_part19_ok_lit sub_13NNNYYNNNN_part18_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part15 : AttachEnum :=
  (.split 15 sub_13NNNYYNNNN_part16 sub_13NNNYYNNNN_part17)

private theorem sub_13NNNYYNNNN_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134192927 sub_13NNNYYNNNN_part15 = true := by
  unfold sub_13NNNYYNNNN_part15
  exact joinAttachSplit sub_13NNNYYNNNN_part17_ok_lit sub_13NNNYYNNNN_part16_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part13 : AttachEnum :=
  (.split 14 sub_13NNNYYNNNN_part14 sub_13NNNYYNNNN_part15)

private theorem sub_13NNNYYNNNN_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134209311 sub_13NNNYYNNNN_part13 = true := by
  unfold sub_13NNNYYNNNN_part13
  exact joinAttachSplit sub_13NNNYYNNNN_part15_ok_lit sub_13NNNYYNNNN_part14_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part11 : AttachEnum :=
  (.split 13 sub_13NNNYYNNNN_part12 sub_13NNNYYNNNN_part13)

private theorem sub_13NNNYYNNNN_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134217503 sub_13NNNYYNNNN_part11 = true := by
  unfold sub_13NNNYYNNNN_part11
  exact joinAttachSplit sub_13NNNYYNNNN_part13_ok_lit sub_13NNNYYNNNN_part12_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part9 : AttachEnum :=
  (.split 7 sub_13NNNYYNNNN_part10 sub_13NNNYYNNNN_part11)

private theorem sub_13NNNYYNNNN_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134217631 sub_13NNNYYNNNN_part9 = true := by
  unfold sub_13NNNYYNNNN_part9
  exact joinAttachSplit sub_13NNNYYNNNN_part11_ok_lit sub_13NNNYYNNNN_part10_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part7 : AttachEnum :=
  (.split 6 sub_13NNNYYNNNN_part8 sub_13NNNYYNNNN_part9)

private theorem sub_13NNNYYNNNN_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134217695 sub_13NNNYYNNNN_part7 = true := by
  unfold sub_13NNNYYNNNN_part7
  exact joinAttachSplit sub_13NNNYYNNNN_part9_ok_lit sub_13NNNYYNNNN_part8_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part5 : AttachEnum :=
  (.split 5 sub_13NNNYYNNNN_part6 sub_13NNNYYNNNN_part7)

private theorem sub_13NNNYYNNNN_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134217727 sub_13NNNYYNNNN_part5 = true := by
  unfold sub_13NNNYYNNNN_part5
  exact joinAttachSplit sub_13NNNYYNNNN_part7_ok_lit sub_13NNNYYNNNN_part6_ok_lit (by rfl)

private theorem sub_13NNNYYNNNN_part3_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_13NNNYYNNNN_part3_trie [1443335] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443335 8 0 (.pin (.branch (some sub_13NNNYYNNNN_part3_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_13NNNYYNNNN_part3 : AttachEnum :=
  (.pin (.branch (some sub_13NNNYYNNNN_part3_trie) [] sub_13NNNYYNNNN_part5))

private theorem sub_13NNNYYNNNN_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443335 8 0 sub_13NNNYYNNNN_part3 = true := sub_13NNNYYNNNN_part3_branch sub_13NNNYYNNNN_part5 sub_13NNNYYNNNN_part5_ok_lit

private noncomputable def sub_13NNNYYNNNN_part50 : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_13NNNYYNNNN_part50_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443334 7 0 sub_13NNNYYNNNN_part50 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part2 : AttachEnum :=
  (.split 0 sub_13NNNYYNNNN_part3 sub_13NNNYYNNNN_part50)

private theorem sub_13NNNYYNNNN_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443334 7 1 sub_13NNNYYNNNN_part2 = true := by
  unfold sub_13NNNYYNNNN_part2
  exact joinAttachSplit sub_13NNNYYNNNN_part50_ok_lit sub_13NNNYYNNNN_part3_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part51 : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_13NNNYYNNNN_part51_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443332 6 1 sub_13NNNYYNNNN_part51 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN_part1 : AttachEnum :=
  (.split 1 sub_13NNNYYNNNN_part2 sub_13NNNYYNNNN_part51)

private theorem sub_13NNNYYNNNN_part1_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443332 6 3 sub_13NNNYYNNNN_part1 = true := by
  unfold sub_13NNNYYNNNN_part1
  exact joinAttachSplit sub_13NNNYYNNNN_part51_ok_lit sub_13NNNYYNNNN_part2_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNNN_part52 : AttachEnum :=
  (.skipNonCanon false 18)

private theorem sub_13NNNYYNNNN_part52_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 3 sub_13NNNYYNNNN_part52 = true := by decide +kernel

private noncomputable def sub_13NNNYYNNNN : AttachEnum :=
  (.split 2 sub_13NNNYYNNNN_part1 sub_13NNNYYNNNN_part52)

private theorem sub_13NNNYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 7 sub_13NNNYYNNNN = true := by
  unfold sub_13NNNYYNNNN
  exact joinAttachSplit sub_13NNNYYNNNN_part52_ok_lit sub_13NNNYYNNNN_part1_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNNN : AttachEnum :=
  (.split 3 sub_13NNNYYNNNY sub_13NNNYYNNNN)

private theorem sub_13NNNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 15 sub_13NNNYYNNN = true := by
  unfold sub_13NNNYYNNN
  exact joinPieces sub_13NNNYYNNNN_ok_lit sub_13NNNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYNN : AttachEnum :=
  (.split 4 sub_13NNNYYNNY sub_13NNNYYNNN)

private theorem sub_13NNNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 31 sub_13NNNYYNN = true := by
  unfold sub_13NNNYYNN
  exact joinPieces sub_13NNNYYNNN_ok_lit sub_13NNNYYNNY_ok_lit (by rfl)

private noncomputable def sub_13NNNYYN : AttachEnum :=
  (.split 7 sub_13NNNYYNY sub_13NNNYYNN)

private theorem sub_13NNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 159 sub_13NNNYYN = true := by
  unfold sub_13NNNYYN
  exact joinPieces sub_13NNNYYNN_ok_lit sub_13NNNYYNY_ok_lit (by rfl)

private noncomputable def sub_13NNNYY : AttachEnum :=
  (.split 8 sub_13NNNYYY sub_13NNNYYN)

private theorem sub_13NNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1443328 5 415 sub_13NNNYY = true := by
  unfold sub_13NNNYY
  exact joinPieces sub_13NNNYYN_ok_lit sub_13NNNYYY_ok_lit (by rfl)

private noncomputable def sub_13NNNYN : AttachEnum :=
  (.split 8 (.split 7 (.split 5 (.skipNonCanon true 21) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 366445845237836617925359774722548040816560373847)) (.skipNonCanon false 26)) (.skipNonCanon true 21)) (.split 1 (.split 0 (.pin (.branch none [] (.split 3 (.done 7 .triv) (.split 4 (.done 7 .triv) (.split 5 (.done 7 .triv) (.split 6 (.done 7 .triv) (.split 2 (.done 7 .triv) (.split 15 (.done 7 .triv) (.split 13 (.done 7 .triv) (.split 22 (.done 7 .triv) (.split 24 (.done 7 .triv) (.split 23 (.done 7 .triv) (.split 12 (.done 7 .triv) (.split 25 (.done 7 .triv) (.split 14 (.done 7 .triv) (.split 21 (.done 7 .triv) (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135251971169910007617383301962923525387523768355460302958941332120180522233274910813862699119576174161194601501495635887838523693281667912767423401907345464560526299127908209524597750629695817591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 16 (.done 7 (.cover [(1,1),(1,2),(1,512),(1,262144),(1,1152),(1,131072)])) (.split 7 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913937601006127992624735269971303064263895081187503547739210839346424091372311758252117016914812858656769632837712877810501145079185353482369258831377752835500986205360964431607201638442862455))) (.split 26 (pinCover (nat_lit 311870462617917558775938342360473861270995116332023518867069456881115969800799424164152241466065589454149279171482096359948357347805541805028234622287218668453075619000244518606477622351447583703744243142372165751)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204194446615226730462053079892676101931526826096220001180644798701304095135731270535942681765121090184789522525764990756482420584128856496126746124695024992664733114825912679466871)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949868736777758305731654598800773054319444512712312623030798429827598986869538864427716168765008549593646953295864382881768142620737601063923242685426533206135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4785347227728676642249994114368512723322839288835953908885968867508660846449288832540668772311692383105289267019606393719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843480907914370649611442937486635831586064602560780547132834410658369484654498974025720488655305895800101179677465111346551630023609606423161930563506996855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 266564064895350459835429284314762139853482547565588439415372475628688607235244565395398788024508555072142702498825481894441924051817776989661226558377509463154025948567519807484591408786574332476963798207499405431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297475062740297247996900948587208949867898776976002257241571244471644200828736063602578013856600271089647352661462188824358667852140364034659555002595116516682733740170408880256216708905764983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 133537269739177520022818623196310942648597257815628714301782797352690545191466627691364043349324492109360172527421359606061179852458238330595228610031010505882852235376405912433996643535303542647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115488174907993984197865852004111172570804503599564966837372941522609561681259988549482986824159206128065559511328724395769211557552016209662541844311598532004487276157585924528427666408206829431))) (.split 26 (pinCover (nat_lit 307925354733795576204478042536332037390484479518914134579189050277452231205346587957054068883679523296061795740738600601441847566127180846590030642666550510353120041665724842445916100835163952120873139117259032695)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469555704791410806359414705825739416446728505574867788004708185223369261417138256702961440054758355666547822739155983494889481100190405169177233138511938943248387917749656553591)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906373296812937898776914227502758250568592021028351796982132934852848862965706944136017824956268202468136072618080185895096034061854861221313467698839096395383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338419443765572048304973413447865822106746760141741263248814309036605901326727142705586547167581953903345666668737608587267636347942562501004626734554386282383479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57914322394324100231035105092497021740396275893473664278023418321394678234499533011937794455957685618092995650480895061925278723694757831859019426457447308679036759064510072439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338419443765572048304973413811290729593938447203732753714367539703527601885131497874433841539472829262906020533247395558657844366404290602079623503972114389076087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265906547907654511480020663440010030392039702623433058656600151649139497546532009597848667855511649250729557767523956125702415773994280290706666963697955893297698265192784698720555488992331738616012364074888792183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307925354733795576204477774123357246469592193673516338419443765572048304973413447865822106746760141741263248814309036605901326727142705586547167581953903345666668737608587267636347942562501004626734554386282383479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))))))))))))))))) (.skipNonCanon false 26)) (.skipNonCanon false 10)))) (.skipNonCanon false 10)) (.skipNonCanon false 10))

private theorem sub_13NNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1442816 4 447 sub_13NNNYN = true := by decide +kernel

private noncomputable def sub_13NNNY : AttachEnum :=
  (.split 9 sub_13NNNYY sub_13NNNYN)

private theorem sub_13NNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1442816 4 959 sub_13NNNY = true := by
  unfold sub_13NNNY
  exact joinPieces sub_13NNNYN_ok_lit sub_13NNNYY_ok_lit (by rfl)

private noncomputable def sub_13NNNN : AttachEnum :=
  (.skipNonCanon false 10)

private theorem sub_13NNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1441792 3 1023 sub_13NNNN = true := by decide +kernel

private noncomputable def sub_13NNN : AttachEnum :=
  (.split 10 sub_13NNNY sub_13NNNN)

private theorem sub_13NNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1441792 3 2047 sub_13NNN = true := by
  unfold sub_13NNN
  exact joinPieces sub_13NNNN_ok_lit sub_13NNNY_ok_lit (by rfl)

private noncomputable def sub_13NN : AttachEnum :=
  (.split 11 sub_13NNY sub_13NNN)

private theorem sub_13NN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1441792 3 4095 sub_13NN = true := by
  unfold sub_13NN
  exact joinPieces sub_13NNN_ok_lit sub_13NNY_ok_lit (by rfl)

private noncomputable def sub_13N : AttachEnum :=
  (.split 12 sub_13NY sub_13NN)

private theorem sub_13N_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1441792 3 8191 sub_13N = true := by
  unfold sub_13N
  exact joinPieces sub_13NN_ok_lit sub_13NY_ok_lit (by rfl)

noncomputable def sub_13 : AttachEnum :=
  (.split 15 sub_13Y sub_13N)

private theorem sub_13_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 1441792 3 40959 sub_13 = true := by
  unfold sub_13
  exact joinPieces sub_13N_ok_lit sub_13Y_ok_lit (by rfl)

theorem sub_13_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 1441792 3 40959 sub_13 = true := by rw [forb0Lit_eq]; exact sub_13_ok_lit

end CertAttachK12L27
