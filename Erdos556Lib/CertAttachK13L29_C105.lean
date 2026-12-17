module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C85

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

private noncomputable def sub_105YY : AttachEnum :=
  (.split 11 (.split 9 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 2042226432996292927474025398824797274183)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 184876090702419587072933011757554936700272727)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1404994378223625766742535775691187159111)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 6447006081247907218229173352344491480265719895)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 560195439598397583895213206217954488854767992919)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730757091498477030804305156741835870618554728535)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6920222493557933942798725866659838616546889717904375911)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 548074265903302885877976307923968981584610066519)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 188934876671058022371052381957750455222816276567)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 25099295258928959248929814386609371622932567)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 67957797306643721264142315218934956103)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392319606750887971038825075945945890030730735755261444199)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 36104949294593379187053263601632741159812987988476007)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 187254947460446988490941234611610290441206060023911)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 365576117401411102159764913502514131717509414999)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23617887045551231483457738850709551457594245207)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 784661663262385005863991458610111142053938931969202520167)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 179801122221788168198041973183061996300992599)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 23020663273165872820757646933835148621210255447)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4083784966751578018928869896770356248647)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 383124617416861096118624064443774238786586854748586087)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 188533714004641267518454944065176449003714559148135)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23790161483302551533500166773161761559806039)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 196165416295306862789042486922233473420868031841827094631)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 2 (.split 0 (.pin (.leafUnw 7 none [] (.split 3 (.cover [(1,546),(1,2164736),(1,75513856),(1,262144)]) (.split 16 (.cover [(1,134218016),(1,279552),(1,37748736),(1,2)]) (.split 1 (.cover [(1,8192),(1,2097216),(1,262144),(1,9437184),(1,2304),(1,301989888)]) (.split 18 (.cover [(1,64),(1,134225920),(1,301989888),(1,2304),(1,9437184)]) (.cover [(1,100663297),(1,13107200),(1,612),(1,268437648),(1,134254848),(1,156672),(1,19922944)]))))))) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11972621609195878239508768455275702587359088723361895)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1497308618429009918506308712099448585110578622693479)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1225996433058220316846086615815393915186796731007012175975)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730750819754089228215002817414855046484367310935)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))))

private theorem sub_105YY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 675840 4 2815 sub_105YY = true := by decide +kernel

private noncomputable def sub_105YN : AttachEnum :=
  (.split 11 (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 2042051192977256930750869993491907805255)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2789635346534960269057847330287919676194903)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1361136020929880207317353810298330939463)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 401472112619386207060791850583962692530208855)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 176266768480740744496293128933679644606551)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730934799847255583349948365082385832339442761815)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2192431580702164960889700457247965835689216639063)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 50178041006506281700447315594525745475027031)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 766247770508406808354082072443657771251116822503817319)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2112659399853359093665350986261761718485079)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 95792689097227960785879598695350728719928215663018087)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 766259850746979172893046967572953819573855357352607847)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730946647117457244076728444804101220621500547159)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 50874939127806864275459223493677133874135127)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 182741367876713343351486425884879182193045471319)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 53064400591478343449091731746901758702518359)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 49063990354214863958470866630028408186554710301436608615)) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 92195718819733941154995511729061959)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 822349039554284909188797403739351875136287408215)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 23956934856944665137690006359223958398402519080370279)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 378404968176323256324374049216702339919043887191)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 570899089335729565139676043973693897906080251991)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 12020120980769012463170858385452604166828210302025831)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 46011623356399546451352437390842601874128983)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 4305437620391726103323042107647604959404556375)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8741893138717194751427480835621083698754158679)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 95780998427399401619240972181788331554761923218309223)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1471850544766019618513671374716087049132769367)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 25875136889185071582538081677483487893144010839)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11849313082323064025426906445520426487251031)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 95780974585115258782551536359405462721677240586928231)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 393180887203503221840747447268264919039583019660069109863)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192525988608096674590317628058241696615416987735)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 1639453226805764360046964108095828592536256599)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1177028411139355215612815770729268609620139059647759777895)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 108021319117857096074892434727036948988887127)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 135232297063312657743430462853727804870164567)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 2192520065108962992732765746560183998433335640151)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 114184308749025356270159151064036792140442303828328551)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2192447675003346672474699919421321054661042503767)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 23945975199261123875909218304796215887086730552606823)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 392319070379786882760848251101854707207679250359713267815)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 730795421244486903004668413233547872612821368919)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_105YN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 671744 3 3071 sub_105YN = true := by decide +kernel

private noncomputable def sub_105Y : AttachEnum :=
  (.split 12 sub_105YY sub_105YN)

private theorem sub_105Y_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 671744 3 7167 sub_105Y = true := by
  unfold sub_105Y
  exact joinPieces sub_105YN_ok_lit sub_105YY_ok_lit (by rfl)

private noncomputable def sub_105NY : AttachEnum :=
  (.split 11 (.split 10 (.split 9 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127015869019487413529388605657111967715819607)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 5859654781693945577908177366903116694437333303399)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 374161925374444984362189561030326552618329176014951)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 766247781851339798122576882911828253677391953427169383)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 6896232126328124437235131379316707798684977342558765159)) (.skipNonCanon false 28)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 784637717654845663947723671333095602589217490900390772839)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 957809731015582187352357301017149486464178409792602215)) (.skipNonCanon false 27)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 23037225164218974415733641237559608683693867095)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 19168260419101165827219453222335992079893034754954494055)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 6992010905948391267599823812412393818002092373360771175)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 74338008545709863328694211934820637335174759784500953191)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 9 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1461546240185609751264800106229325703944157003863)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 766247782046320232091019360222990280743139179263230055)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127017273774692246959889865732107254845407319)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 784736678852997672637407260134080658221130579494615122023)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 191561959913746114495142583217878019775299793094443111)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 957856516105810421317096300024984589459924061140287591)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 732580884457747959650219415501247796986974830679)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1176956996310364547918763559629709873699310444622949449831)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 784649689562054577797960464678500328356797790060944556135)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))))) (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11808418819333507581814877817330487528212398167)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 152838031620334028792610934572655606688428893898211431)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 3064993274254020485925652343786145453653253691826962535)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 108515471054848982949101468303846369226784768087)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 7279354983758239697906504033641532009424829412529930343)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 3472062402207297453732620878725785635228616867841048679)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991082535160927486748410975089114094179829475704935)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 27) (.split 2 (.split 0 (.pin (.leafUnw 7 none [] (.split 3 (.cover [(1,34),(1,8929792),(1,2099200),(1,67174400),(1,262144)]) (.split 5 (.cover [(1,67108865),(1,2101248),(1,147456),(1,8912896),(1,16777216),(1,128)]) (.split 14 (.cover [(1,37748992),(1,150994944),(1,65537),(1,1052672)]) (.split 7 (.cover [(1,4608),(1,134348800),(1,33587201),(1,4718592),(1,16777216)]) (.split 9 (.cover [(1,1179648),(1,4229120),(1,262144),(1,33554432),(1,134217730)]) (.split 15 (.cover [(1,139264),(1,75497476),(1,285212688),(1,2097152)]) (.split 24 (.cover [(1,4096),(1,131072),(1,67108865),(1,4),(1,4195328),(1,524288)]) (.split 12 (.cover [(1,4718592),(1,100663297),(1,134217732),(1,131072),(1,1024)]) (.cover [(1,301989889),(1,9961472),(1,204800),(1,2359300),(1,274),(1,134218816),(1,71305216)]))))))))))) (.skipNonCanon false 27)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12521938016809846688875306761918670127132311639)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 26617265274580982451725452593125118027864438428099431044743287)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 790193584882825265860902061113883363773655234392359015)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 28) (.split 1 (.split 0 (pinCover (nat_lit 92816769727776777265259187503285189978480640087)) (.skipNonCanon false 28)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6129982711722497863965865250820836303170323060220756071)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1616895222819694256953083652006305010794692695)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 28) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17929844227115377529266647412051063927392501847)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_105NY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659456 3 3839 sub_105NY = true := by decide +kernel

private noncomputable def sub_105NNYYYYY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 13153518221834764087301639297350869561503369920615)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 1497310970514537080003724379133705588188758335815783)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 13884448185721207455929419556408807986873096994919)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_105NNYYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659208 7 7 sub_105NNYYYYY = true := by decide +kernel

private def sub_105NNYYYYNYYYTrie : Trie := ⟨16424116564346833405677752549725389721881009692968411989972740250117485787815015740824155826343682557788172797929407167499026430293500076443643667656785568182375928260553068380123102103387676246996204524719178538963874831863978584852640291267753259542865560541329886582228309978196160581046358450530900438116915633975599685517440381013704795647040125665707696481044412789368601783923424623956798720689060903467212948078551905836352189988768553394727199861551454762755420316534056749241579379720992017593257195591134119779148104507750415080829808888⟩

private theorem sub_105NNYYYYNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659207 9 0 (.pin (.branch (some sub_105NNYYYYNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYYNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYYNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYYNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 4096 1 234907648 sub_105NNYYYYNYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 16384 1 58826752 sub_105NNYYYYNYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 65536 1 12746753 sub_105NNYYYYNYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 32768 1 29499392 sub_105NNYYYYNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 8192 1 117443584 sub_105NNYYYYNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33685504),(1,67108900),(1,524304)]))

private theorem sub_105NNYYYYNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 8 1 101318708 sub_105NNYYYYNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 16 1 117440612 sub_105NNYYYYNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 32 1 58720448 sub_105NNYYYYNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 64 1 29360512 sub_105NNYYYYNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 128 1 15204608 sub_105NNYYYYNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 16777216 1 113377280 sub_105NNYYYYNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 4194304 1 279970049 sub_105NNYYYYNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 33554432 1 210241540 sub_105NNYYYYNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 67108864 1 404228096 sub_105NNYYYYNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 8388608 1 2228995 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,524288),(1,1048576),(1,134217730),(1,512),(1,268435712)]))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 2097152 1 404226819 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,1024),(1,262144),(1,524288),(1,268435456),(1,1050624)]))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 134217728 1 270273537 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 28 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 21744322034658899378812299729310793249417166770618200597803587535415334545173017619515890767423955875393525567229686071119694874081005026272893282083597321591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 22042699759259645758535439684493768723473355327048501427898899938917075037638902006994331628194436426558074478600784548083673233233238740250974797936483960183)) (pinCover (nat_lit 22042699759259645758535413056180179174392162778915317784838141479338315307133978572760692368836794710367337761541370936411673966876306992826964610606875870583))) (.split 19 (pinCover (nat_lit 1429864797702848280072917845520823967076935094321003686024336779351893207737158844524403651420075626962169639661655464320024779698261420053858260231378709357539074740142104209723869135048996250325163217861344194223214264395622948087179740469139278455)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228812441087971492598151989061525782281023511358628288045304680065441209930216328813755766826858105789860930812393683220089031933922139673260904239303556714268279)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 22042699759259645758535439684493768723473355327048501427898899938917075037638902006994331628194436426558074478600784548083673233233238740250974797936483960183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228812493029085151156067658512289687144179327200180025735246886497291739348302527168634970401028071556303369366439977281127075106824697300149966332777426999903863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50826882519790503560141896262872006913239343278902315699682443181065323101413657302807531656861421743834472202867018738703571820937573065135805559488196035334662013343941330551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 22042699759259645758535439684493768723473355327048501427898899938917075037638902006994331628194436426558074478600784548083673233233238740250974797936483960183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 22043537760041949232948467240795178842089131975758546444840729495426414554516304245886141725350845656170368219462572313335133120230669395293961266654111401335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 1048576 1 269223687 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723927903763671028872576394937904482676908870619345536911268245549536042065293362333765913597959063044333452543919991)) (pinCover (nat_lit 117323561622940303908901764231630505907074541084735035074133393473821591037609925347607854574448586550737857480505831561170240067588078320206106613243615319651786554989858134934950280880011609975))) (.split 19 (pinCover (nat_lit 265927095470437290838499091564313018615533424690989730479626884637809349682415968206990236342207007741666666856749882273242496360173618676113815068015549024591401116305029501095424253157355637011156044941323929719)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117323839955775022393656424510218424624801821094168506710675711393472747858412329722348761599384851145791748662124748384436100095528447091344635318645655632392472992907918608943979736038378112887)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908778099030893501936148704482561194283425607704170907905217076462937580745351545043147761740595193081579562567503244549245727534939490530591104861635089976477965494733398083447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723925498819366086579048230828246121580872172575113510666571651898103474781189450316920098476862148539186114187495287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723927903763671308695557764205696225584987241738496874029395930877119410141871703607418240617263531434384744348387191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723927903763671028872576394937904482676908870619345536911268245549536042065293362333765913597959063044333452543919991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117207196758771665710745077985202746769909328837666983881717101893850592453733898757520712113578365330468451790170232996912982501345402025980440598264579166493223574398721100645462902488020027255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 268435456 1 921091 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503984183060283918466446725068202355419853872501100431064017763273463848673437422851475323251001758644076688456538019206161438064199871221829320423899220478327))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954168741099402722743824013543059158981182916444654551250244612487536160069799296982371687142216208908026811084930832879324951839829920887)) (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954168741099402722743824013543059158981182916444654551250244612487536160069799296982371687142216208908026811084930832879324951839829920887)))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880539024904299322182268389520069078875004372517422390635791506760511625064681760844388281054103406967)) (pinCover (nat_lit 3272860343463362728641216684203081521894778052585925677015872097217525873077085190004606947964349885427721761291160576376959666466897746283815845566176928222898879724553594786953303292049899121260165386065186010727166306446215761060450222293886497799169067552952879991))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200976551569944159326006526785644582764613027752688385099174747116376444942147264690105984992437914766074774387245261259382120820285138230118095214084021194146178400992220736508233353381890640689026734830219955319)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366187201631024695687517757082135100412550538755116920771995063860620121269340456982590816297692905945914729623431888068624612784603726396424729324711119223)) (pinCover (nat_lit 3272860343463362728641216684203081521894778052585925677015872097217525873077085190004606947964349885427721761291155540943303463497238989078888089830624885490453414615159467622359655523217268308086442724032630218376119078570843959425250374139383494774417619105058720631))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476972335171084339756383841332701517880628826887329617639330237441345028777901935687558529887302618668032944806358776389570962517955081810617351139062981768007987565307882376700646589948170831692661140511230329630893896207176305783)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384851047316114288803063902002946988587944215437072671104495391985267506142752251952962177309578977236264648926426171290436222179761913219298443953820602244873627543414256336897911)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149627460108793727370395486121351715236324638553481745724377970683743446029289750918562601515847584119)) (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503984123435985462920706334945141588595264627242499412709286851708668343078625342246016536451437537879658388477691893867049675892402733434862180550184673020279))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752631278001861603541496859932945952920619961749728082772360228073299877073471225830048891493430882632293075289490133455954136249069508236917944218483602367633580482023196983186667686452530295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149627460108793727370128440615548154760629027969305459236891366781608312478473751865444351860615481719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366127577332569149947127634021368275823305280154098566041083499065114526457230179800936954458394851462706274500919148523291870592930828423382827870693427575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880539024904299322182476091580138514800545402971781724570503309795505617826427537885702475230395042167)) (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503984183060283918466446725068202355419853872501100431064017763273463848673437422851475323251001758644076688456538019206161438064199871221829320423899220478327))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954168741099402722743824013543059158981182916444654551250244612487536160069799296982371687142216208908026811084930832879324951839829920887)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880539024904299322182268389520069078875004372517422390635791506760511625064681760844388281054103406967)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366187201631024695687517757082135100412550538755116920772059276058295376230840809505231612245827488944378005146673505136553907895339996702376009194841639287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149627460108793727370395486121351715236324638553481745724377970683743446029289750918562601515847584119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880607377532411211188369608444180132933814307974848955016100975452659838927095743862131603583076469111)) (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619635403225607635485956258929419931699446749418741847849990592095385690309004235408472651343956411323402919114550631969548539510344502604955603489080449727299582112236636535))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954532166006889914430728394603831529534518600180098979877096037362441486792840403044490579331062034773368048420293668513752320145982229623)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880607377532411211188161906384110697008273277520489621081389172417665846165349966820817409406784833911)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366187201631024695687517757082135100413516965162274420625101452531562403356432050112947004513378321611553509421360874749966358590997086080183577136106899831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149695812736905616376289002985393333369593543556548976169975636340897667129957956894991729868529011063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880675730160523100194263125308221751067083212977916185461698641109814060027763949838560731935757896055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891318577935644138383154885241685716750248296519688575481517115133905255382727125745598063244126783863)) (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022676562089925267419506451984688353754756345037148707197479714205158028288024230029986517974302426975281078572394192975791923319410414175419691399728696789549576660976208247))) (.split 19 (pinCover (nat_lit 7583859134563622549533172443581802566119588211732735862724026297409012783805633962690087469399836049015406558994173965834177693533821992982385846909586867427502192934192895212606604877637489356190317304719855631340329360105049811799774306542122592771000802173131307802939705421002706039)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891318577935644138382947183181616280824707266065329241546805312098911262620981348704283869067835148663)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761046784245186723284427536363570833384489870356713762832428147464669936674709233004366888347426610058140820758198956036890276345556881307410879129980373964282877684483702779349367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548163467854140626795329728325052981955465705541531764160407013140138543571074279782898917186027532101388596635391776022143083585589338778458189529579325815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891318577935644138383154885241685716750248296519688575481517115133905255382727125745598063244126783863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50827003256929008380415400576607518210478741849545182664058140692476213567124904774293519880435413818037616267851035882502034168557262367731428702745606565918390372033758627447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326375826121670063538477177478540589440811513860993437486459761308423196590377339255)) (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831597514339632373503136481549061753712816662398421914289716168412732073663210451842753022581322586016854799739690418583447321408327410226925883859903445252041145259202775415))) (.split 19 (pinCover (nat_lit 7583877565819804621397057566290510474971925660740560290009766153126580197495151081467326866760276207204178582751907911750869248361003724201089678538362165586637106853350335030847121987647453736664623420343782761923777788856226500592516133942470315323321336603001173073280445837214223479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326168124061600627612936147024181255506099710825999444724713984267109002414085704055)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891810643901112759392980885140622896167982953609351278201594848394206067417930417442242239524470413240191524122365035624680452673594493740092134112432444635949819145450684693416311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771666544290691583402518615922388202440837000997373178756613515385792295150796924803500393967663524516582399928297147672894800161065241039397042646357388102007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326375826121670063538477177478540589440811513860993437486459761308423196590377339255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178279938548620331060859076049517032415765994199385939867486026225395740613314106212063619887257960331566516807354990373084742772358308966875590436254599683867818990773012855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615601174444135246175014589400669189697154147546245361335897451533352271489340563953388629326673311280826751235018880000935876808889058729861258828189685006546135295968559894877097745312931693369859033702251816413525239058687134071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 1 1 921350 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136544070374775032686089905813133645723478531501548909411120521364132658047501610905944028639396901930615618525472442213841042394277429246036121926092291703959151518555350567543)) (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442807868416646022121226662987664937770700326145579812295201333741599968286673587906579399344025411510974603630305692192595421164126192587792903946296011465419217783791054297019375914396116650615))) (.split 19 (pinCover (nat_lit 7584168003241397418642384278546468476577286982834477961425945405628393381274195483080465342404209960039911032981313323620598093357488156358250408177835741433013596370742259096239098211134235804785774947928990719474180808212914820996404161784217441618508909582692156904638772818215439479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136544070374775032686089905813133645723478531501548909411119416698702090953148387154553282250033017928407833771084693115980736850920148681841799875463566032173093523788237703799)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016439952527122835479299893742100675090123359614188411734485228396287041020539057798353008590291078543112849333758054163799065583191262604982586649430495783037029465964559491935745620737159739279991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136543934748000390661947559632265891457565264174692550695292626594218742970383274938094656794217715858503660003952714545765366308772044108113886693415748293096637449905206004343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136544070374775032686089905813133645723478531501548909411120521364132658047501610905944028639396901930615618525472442213841042394277429246036121926092291703959151518555350567543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272986300616747528292786590919533969520504273687601088991721759568221583479877945318555453087518698710302404775272069578844686199835075126904190850020516647383851430088495757638197049061009880676339103683174088582057382668226268875376277584849201921205532205137857399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419370089907261289125103411297043383641885623374446598190937914716312465857133075902713983082615746244831737062218026414682577357517308797168172408892227272757142221749346001126044319129282234062047915752908230162173866049229123589371586612000524919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419366623373257995710859712886017139339449079803064153359200345340271077560223107694262740991767337432786185827495689559116208539064302174713309239546504168155872543669573573539971483984618231089597542523488462847534507117981533983255591403804756599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 921350 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 921351 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 269356807 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 270405383 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 404623111 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 406720263 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYYNYYYPNNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 415108871 sub_105NNYYYYNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYYNYYYPNNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 482217735 sub_105NNYYYYNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYYNYYYPNNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 515772167 sub_105NNYYYYNYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYYNYYYPNNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 519966471 sub_105NNYYYYNYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYYNYYYPNNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743687 sub_105NNYYYYNYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYYYNYYYPNNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743815 sub_105NNYYYYNYYYPNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYYYNYYYPNNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743879 sub_105NNYYYYNYYYPNNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYYYNYYYPNNNNNNNY sub_105NNYYYYNYYYPNNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743911 sub_105NNYYYYNYYYPNNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYYNYYYPNNNNNNY sub_105NNYYYYNYYYPNNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743927 sub_105NNYYYYNYYYPNNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNNN : AttachEnum :=
  (.split 3 sub_105NNYYYYNYYYPNNNNNY sub_105NNYYYYNYYYPNNNNNN)

private theorem sub_105NNYYYYNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536743935 sub_105NNYYYYNYYYPNNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNNN : AttachEnum :=
  (.split 13 sub_105NNYYYYNYYYPNNNNY sub_105NNYYYYNYYYPNNNNN)

private theorem sub_105NNYYYYNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536752127 sub_105NNYYYYNYYYPNNNN = true := by
  unfold sub_105NNYYYYNYYYPNNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNNN_ok_lit sub_105NNYYYYNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNNN : AttachEnum :=
  (.split 15 sub_105NNYYYYNYYYPNNNY sub_105NNYYYYNYYYPNNNN)

private theorem sub_105NNYYYYNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536784895 sub_105NNYYYYNYYYPNNN = true := by
  unfold sub_105NNYYYYNYYYPNNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNNN_ok_lit sub_105NNYYYYNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPNN : AttachEnum :=
  (.split 16 sub_105NNYYYYNYYYPNNY sub_105NNYYYYNYYYPNNN)

private theorem sub_105NNYYYYNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536850431 sub_105NNYYYYNYYYPNN = true := by
  unfold sub_105NNYYYYNYYYPNN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNNN_ok_lit sub_105NNYYYYNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYPN : AttachEnum :=
  (.split 14 sub_105NNYYYYNYYYPNY sub_105NNYYYYNYYYPNN)

private theorem sub_105NNYYYYNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536866815 sub_105NNYYYYNYYYPN = true := by
  unfold sub_105NNYYYYNYYYPN
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPNN_ok_lit sub_105NNYYYYNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYYP : AttachEnum :=
  (.split 12 sub_105NNYYYYNYYYPY sub_105NNYYYYNYYYPN)

private theorem sub_105NNYYYYNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYYYTrie [659207] 9 9 0 0 536870911 sub_105NNYYYYNYYYP = true := by
  unfold sub_105NNYYYYNYYYP
  exact sub_105NNYYYYNYYYJoin sub_105NNYYYYNYYYPN_ok_lit sub_105NNYYYYNYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYYNYYYTrie) [] sub_105NNYYYYNYYYP))

private theorem sub_105NNYYYYNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659207 9 0 sub_105NNYYYYNYYY = true := by
  exact sub_105NNYYYYNYYYPin sub_105NNYYYYNYYYP sub_105NNYYYYNYYYP_ok_lit

private noncomputable def sub_105NNYYYYNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYYNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659206 8 0 sub_105NNYYYYNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYY : AttachEnum :=
  (.split 0 sub_105NNYYYYNYYY sub_105NNYYYYNYYN)

private theorem sub_105NNYYYYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659206 8 1 sub_105NNYYYYNYY = true := by
  unfold sub_105NNYYYYNYY
  exact joinPieces sub_105NNYYYYNYYN_ok_lit sub_105NNYYYYNYYY_ok_lit (by rfl)

private def sub_105NNYYYYNYNYTrie : Trie := ⟨16412684828574556572338848701725747496645068165195434209296287337494960972741716374001197624188264727537765927134308361263198948841795821649551489195604709742640031806576426482992538030901873025606198204798068443163163229142109903096276961363196272741221505430367099619566337496663734055597244339647757875117175440110417169466908002604063501936257045126252028474939257781901589152886056138126720107333219565833496791874494430854605479806588039455932134134397843618116444414413178961570694460168696217443219752395244230028222172070363267123522871544⟩

private theorem sub_105NNYYYYNYNYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659205 8 0 (.pin (.branch (some sub_105NNYYYYNYNYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYYNYNYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYYNYNYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYYNYNYPY : AttachEnum :=
  (.done 7 (.cover [(1,288),(1,2097216),(1,8912896),(1,4194304)]))

private theorem sub_105NNYYYYNYNYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 128 1 15204704 sub_105NNYYYYNYNYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNY : AttachEnum :=
  (.done 7 (.cover [(1,18432),(1,33554433),(1,134225920),(1,67108864)]))

private theorem sub_105NNYYYYNYNYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 4096 1 234907649 sub_105NNYYYYNYNYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777224),(1,8912912),(1,35651648)]))

private theorem sub_105NNYYYYNYNYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 32 1 61341784 sub_105NNYYYYNYNYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNY : AttachEnum :=
  (.done 7 (.cover [(1,4194816),(1,272),(1,9437184),(1,16777216)]))

private theorem sub_105NNYYYYNYNYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 64 1 30409488 sub_105NNYYYYNYNYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,67108868),(1,17825800),(1,37748736)]))

private theorem sub_105NNYYYYNYNYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 16 1 122683404 sub_105NNYYYYNYNYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8912896),(1,35782656),(1,67108868)]))

private theorem sub_105NNYYYYNYNYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 8 1 111804420 sub_105NNYYYYNYNYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33587200),(1,67126272),(1,16779264),(1,268435456)]))

private theorem sub_105NNYYYYNYNYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 8192 1 385928192 sub_105NNYYYYNYNYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16842752),(1,142606336),(1,33587201)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 16384 1 193036289 sub_105NNYYYYNYNYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,4325376),(1,75497472),(1,285278208)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 32768 1 365101056 sub_105NNYYYYNYNYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 16777216 1 113377284 sub_105NNYYYYNYNYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554433),(1,142606340),(1,4325376)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 65536 1 180486149 sub_105NNYYYYNYNYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,268435712),(1,9437184),(1,2097156)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 4194304 1 279970053 sub_105NNYYYYNYNYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554433),(1,2),(1,256),(1,512),(1,2228224)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 8388608 1 35783427 sub_105NNYYYYNYNYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524288),(1,67109888),(1,262144),(1,134217732)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 33554432 1 202116100 sub_105NNYYYYNYNYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 67108864 1 404359168 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,524288),(1,1048576),(1,134217730),(1,512),(1,268435712)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 2097152 1 404226819 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,1024),(1,262144),(1,524288),(1,268435456),(1,1050624)]))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 134217728 1 270273537 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 28 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 25061932876276718438852957717944206402281024276000991584384301199353396030647941610173781286707153308950984906258262926771414831662218013156571862448239936887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50826882519790503560141950248243673075391608935467780351422099448676772638458107826424065387846010014073791524983407550261255033560236193598479399373243530683357841612770182775))) (.split 19 (pinCover (nat_lit 21668971255281290140813810819954418811521610037331226232926521829270253907354878788948742068268562308877124746306692693293985541924471382612611577943792616823)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198811738384634172236677945375291118907904360297477939554794819583852184692240191520745397037061960091441210480500777345822900620524106131371333305815926591250747468226432888748708662527199095)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50826882519790503560141950248243673075391635563781369900503291996809956281518866286002825118350933448307430784341049266451991750619649805270478665730175278107368028942378272375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 117198811738384634163417680723039701412512694082959452434802002602923401250464019266899594858934962290430648780769173656924593994576642996166985008676434662911309846507405755249944278191305721719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 117198811738384634172236553463583434895879759270869478237176979192915982873321024705780097503429883629566940028342090061500656182415127960414706126293374615453852837305883003715828862150619236215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50830881209912883691337474990022149564197881581656868448206186236555151844863242525507937500413871975828917388812449294774242960460168229774727505824407134793949202581950760567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 117203550067158695919399592446449707868149550865504915152652787951094121535381002715667302144269693049890344463461569716684735847760220590514046494288421735197913915741559222526416862639564588919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 1048576 1 269223687 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117323561622940303908901764231630505907074541084735035074133393473821591037599818733384851890410682764278958302188547673979118227062241582091296470378224966198434242287485012242388637396947765111))) (.split 19 (pinCover (nat_lit 265927095470437290838499091564313018615533424690989730479626779890908232262106875045783196001259484320093132221945251341770334254069638307195288505786405169282234332387432117286106043229206449378015886433789151351)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117323844306923851797714592862661211228443874756611526270237105233719058513393342547432940648946465015333210522374746202122790585047131938587701365465385370440288790379560734384192823104425822071)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50880984158131532762342210288709261480313243705698182592852169545393464706068013071829759087182047506322899399312384998198983516660951473311633989084492293136140870284697142903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723925498819366086579048230828246121580872172575113510666571651898103474781189450316920098476862148539186114187495287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723927903763671308695557764205696225584987241738496874029395930877119410141871703607418240617263531434384744348387191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265927095470437290859065356114742016454104865580304323767102051574990331750547175978588128363632014386543616376952925544854445955550827606486037718392461910996699999613408518157209212039464583904447039477434091639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117207196758771665710745077985202746769909328837666983881717101893850592453733898757520712113578365330468451790170232996912982501345402025980440598264579166493223574398721100645462902488020027255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 268435456 1 921091 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 618587373692992870884751999170054387789320808099443749694959347087132964354503932885405862199604317488873473337747483028887006398720829633554288926943648268299229529796004030471228810329606776036622038738265232954677805296888318327)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419373451315849539167891608769829696765953588106037993863308786377187082200470479921613745818681814659433257213302847716791665884493230936656276382909323901514497102858010106563290051418874433697647422931495614174355372852262149944504360630684945015))) (.split 19 (pinCover (nat_lit 618587373692992870886067033145446284502467900569395212473395598437071495155297548871800884495801556566038755208730485717492281131591820154531633310166105454108036254714388598339659985791084595133649826731671486288367200067838806391)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3272852350180165032961718031613840445794026756621651500129054920646913472915152106628563952723517814613107790038477974531925278904735192870952490975938048520449594023901978699545175910827837675539278387717598497518701159423504864516955000938641327102940219828345572215))) (.split 19 (pinCover (nat_lit 7583859134563622549533299261770415582175033146726363162339548164644128122831412444200461705351181380990155833186411222733152282397839694207516586962320773222808975184773759932824514108917442628721360234357957687497658804650917878030304449195055920178316634094743318878926163090373872759)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859448794514627868444123306783433179723317058002185245234156086223093016073615547062836625174404905602351617904389086878128175447776439562093643838599780181864292476277804500855)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670913387026008432805192282443588309479832491502534489130242820465578651900937775818576889294825350939863025231938758806129011670828398036005207825976582563022375309808318561192311))) (.split 19 (pinCover (nat_lit 7583859134563622549533299261770415582175033146726363162339573562876804054413618925510487922793424628387635857550096323704486994924624680601630860011529567184691168436281905384969167058050515078117607503508233799683490585996039882545007036590391374343601909133251707922709363351578217591)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104232799507794159197474107275468154177369030513228312544098445507049417459608900915944577267860466811363629784501853322630656439648172320627084061109207138795760946906723940555991837877383923831)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670912148594633066164352399300707158175968607102903214813963770450534383417618720798713747655733986665905147841996867371536247315985683545601477965695162263497457542687620894099831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670913387026008432805192283341213390238852644920213851307186025487485962964309448559698194139937040422707375828835479436123042264548105949109571048035377131464385436150750736091511))) (.split 19 (pinCover (nat_lit 7583859134563622549533299261770415582175033146726363162339573562876804054413618925510487922793429400981184111892538308868275792786722359408177841867426421251787428833588997860980280350773286715917554102510670023524378470288360513588710712884126694396302938298295736087762548156269071479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104232799507794159197474107275468154177369030513228312544098445507049417459608900915944577267860603648033118467804006753708707926580514056385547534177281871148762057857906762841227683886078298231)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670912148594633066164352400198332238934988760520582576990906975472441694480990393604047250176100637678773743946751811213403341281457191087723342687619462103320779522337662669752695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670913387267538342483590439200571004269936204164878661181015694951550018977692638594328329745474095993103130047202557592887906764096430520108841893530209119338431691859649735756151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419373451315849539167866278855699454252944792988852887035418075742452103635914272641544067099487791335273288589511890499144496838767584750942679404068708697342641041050151459596087345008809768732682557801677889798871963467540400707421987878430378615))) (.split 19 (pinCover (nat_lit 7583859134563622549533164584846444597070670907006848252729256875454913907108446658727279397828534942090252218946040947424133307903691284036599088417965399416217922058007733037455465183480791054135529402646682597559924232012790994201713236415108115585264182429787781136720744628345113719)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006922434230600681767727255523670780721590554230504549361892924864535238296919012672489492744219566400382006558809560860899320776897688574103252020448024448757953602687933746750618126819121414449397765298925013367)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049045372490369153557887068230291639878399004357129191134473925305412375452604885157497641865094602926539093507146623763494913920582938922374657595953408181061600311809896549654212475684727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419373451315849539167866278855699454252944792988852887035418593512166386948697689641651487259127811113855125656332873697091430217547749442759195376220664888787001988292491498347964088106044328953433435372202643937908844097218226389429455026177772151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419373451315849539167866278855699454252944792988852887035418593512166386948699759424168850323213181091445636410052735946073252359095197020412714534247627452917377158401386217437179441836442654644794100664119786469795243906197207512203793997295585911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623135766541546717709726296376422663680206654153827748073686489725053281063871994913309378399103852534199673101362618967261962522235783067466137488624033222729825092416230621909926040596477911377655689368574846042578511513948719479))) (.split 19 (pinCover (nat_lit 7583859134563622549533299261770415582175033146726363162339573562876804054413618925510487922793429400981184111892538308868275792786722413393549508029578668109939381982509391058881524076351106951623411972143579035425554388111885671015761192275320092432048617278301908166621140190746905719)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266954475796626281104232799507794159197474107275468154177368976527856646381946198648897464310688507718043333542003020841563758694726020669112945169857841146212736605286448433541388463676825625647693128957061433463)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670912148594633066164352400198332238934988760520582576990906975472441694480990393539835052500845676178421221305955863078820342818181667846106274758324351367050473571057792539232631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670913387143056550627367411160228477387651272466040837801342167696828589293028379112924794952445759792321291636576936660232555567480560142706166311540565561451331358294901711767927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006933419329772233851372909401079670913387143056550627367412057853558146671425883720199978285372718735900356400051854046099797557449275165642233473657290226586161200268055810529533599360129893341484637333886667127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50826882696721535536515706745520854858814519467362621010388444445861301601487289929964976129444015933994025377233796309446849602141682100746826396468653097991889256516503602807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3289235275027566884714863723249465405509606667450755309513586840936364986320208970706412601381054120477598773594688276619746939225818443920918320505670354114606410603224369131466972078296258928004451704394601178446859523778716382398798908113675310106651905565058075511))) (.split 19 (pinCover (nat_lit 7640223298649517615529794449669862601968954205498737412182441510767137897245097194947167923668881147780817628501019925115326890742928722226491691809932172554606973179592621147037665844073622038833101415325850891076014366303241692751730939759934325826807820594810356341725841895491570807)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 3289235275027566884714863723249465405509606667450755309513597124672210718213457071493473307532886210280809633184284059764296057383313908398770001887683442566759580439481659993610086778726259009873544989062997772521503056568375225155606766293957201843322673936068184951)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3289235275027566884714863723249465405509606667450755309513597124672210718213452611633975223702911692016647175017557340822976002901818753279021863506064919748773901981797944360161782669400403911774605362276531731750159513086211272477563131020916890303445977043451972471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3289235275027566884714863723249465405509606667450755309513597124672210718213452611633975223702909773163171516419492845150031573961332867280497177049188308641145853962258586675472690403139671500296563533551468973778748544894881969395776178667221715757272960257330187127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3289235275027566884714863776594394835154017014175761023441706530369967818996859973436898589130122438289495460752152348357313072353602382269588678145998261958324697343176433917780361709823320285034029938835771636437868029497991314728885342535207534229481647783650462583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3289235398032599487058266638211814334700119485796891767271642084529166882557915645773524781702053565619024586123129667347438844997912642382989160167505416682501403109904009131993944330727161857349237352402396710586947531157231998649489346026768057128496344591875378039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3289219530863874861801917446135238999136854712185399941892831651030141588557067776245746468432396944985917788593827588783379141130446207253032295687638199033787871414168838741313167129938965833197924691574369063382544909384890425094462800334755899729879989523426511735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419431543057588788458327392438630460363893239082821036427633408095984079256125753337071760627554683896871007289384211573009234299732798166055668353610624039338074195360881498245827204063121569828738356636893290605271366473388186830405286331511540343))) (.split 19 (pinCover (nat_lit 7584168003241397418642526840898773515545678194942331667414217975305903558279426081170994687362323979398781780067756988983197393103838549635570847930903526941541550998124706891843975484349961943874802794329292365065625136436254985432967758087932150258750053233719112262803312905153940599)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7639931137309517965746584448801001175054675073058304260122320092933816570361711410613140006353115388289543802397237460190917086343633338383665944623549505311060238040625672420727787733443810383307343083755713817126319418684636612770048260361897593343298364022088714785206143771566869623)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458327392438630460363893239082821036424778066802173536434792832450081912980213971939702929479411274118450286552117008612484859300663755641212804323109353104715989231199533964622483840836664862215519547241825825556650109095134169719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458327392438630460363893239082821036427634252061507353271443025097407213518801917383557086451748142006101816708351836853695011979968487466458127359272905164154066043889643527801200719112925933299940276098082182907666821840600894071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458327392438630460363893239082821036427634252061507353271443160724181855542944263564424840717661409332958175424179731623608927057086823434307499204452091236266024565409371195876876804618311071222175508774625593770180890490745457271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272986300616747528292844688397295888306097902747114202347060603901835938704999443287171697569042282583611307111201365238273281044843494212988808634210037254308442996237313568709363236376647228699304830687376816663818535310984987872479217192440867773081689340319959927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419370089907261289125103411297043383641885623374446598190937914716312465857133075902713983082615746244831737062218026414682577357517308797168172408892227272757142221749346001126044319129282234062047915752908230162173866049229123589371586612000524919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3297296409841067783634849755471556486808225539551506586231530018161334448945581127949430590364448992713978576557033706653678858232251268116175923957934165405066993057017254690821113411297696540613988644359194549573067333314188146003797142546164433390820688941506694007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 921351 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 269356807 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 270405383 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 404623111 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 406720263 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYYNYNYPNNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 473829127 sub_105NNYYYYNYNYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYYNYNYPNNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 507383559 sub_105NNYYYYNYNYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYYNYNYPNNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 515772167 sub_105NNYYYYNYNYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYYNYNYPNNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 519966471 sub_105NNYYYYNYNYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNYYYYNYNYPNNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 520032007 sub_105NNYYYYNYNYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYYNYNYPNNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536809223 sub_105NNYYYYNYNYPNNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNNN : AttachEnum :=
  (.split 15 sub_105NNYYYYNYNYPNNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536841991 sub_105NNYYYYNYNYPNNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNNN : AttachEnum :=
  (.split 14 sub_105NNYYYYNYNYPNNNNNNNY sub_105NNYYYYNYNYPNNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536858375 sub_105NNYYYYNYNYPNNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNNN : AttachEnum :=
  (.split 13 sub_105NNYYYYNYNYPNNNNNNY sub_105NNYYYYNYNYPNNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536866567 sub_105NNYYYYNYNYPNNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNNN : AttachEnum :=
  (.split 3 sub_105NNYYYYNYNYPNNNNNY sub_105NNYYYYNYNYPNNNNNN)

private theorem sub_105NNYYYYNYNYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536866575 sub_105NNYYYYNYNYPNNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYYNYNYPNNNNY sub_105NNYYYYNYNYPNNNNN)

private theorem sub_105NNYYYYNYNYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536866591 sub_105NNYYYYNYNYPNNNN = true := by
  unfold sub_105NNYYYYNYNYPNNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNNN_ok_lit sub_105NNYYYYNYNYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNNN : AttachEnum :=
  (.split 6 sub_105NNYYYYNYNYPNNNY sub_105NNYYYYNYNYPNNNN)

private theorem sub_105NNYYYYNYNYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536866655 sub_105NNYYYYNYNYPNNN = true := by
  unfold sub_105NNYYYYNYNYPNNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNNN_ok_lit sub_105NNYYYYNYNYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPNN : AttachEnum :=
  (.split 5 sub_105NNYYYYNYNYPNNY sub_105NNYYYYNYNYPNNN)

private theorem sub_105NNYYYYNYNYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536866687 sub_105NNYYYYNYNYPNN = true := by
  unfold sub_105NNYYYYNYNYPNN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNNN_ok_lit sub_105NNYYYYNYNYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYPN : AttachEnum :=
  (.split 12 sub_105NNYYYYNYNYPNY sub_105NNYYYYNYNYPNN)

private theorem sub_105NNYYYYNYNYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536870783 sub_105NNYYYYNYNYPN = true := by
  unfold sub_105NNYYYYNYNYPN
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPNN_ok_lit sub_105NNYYYYNYNYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNYP : AttachEnum :=
  (.split 7 sub_105NNYYYYNYNYPY sub_105NNYYYYNYNYPN)

private theorem sub_105NNYYYYNYNYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNYNYTrie [659205] 8 8 0 0 536870911 sub_105NNYYYYNYNYP = true := by
  unfold sub_105NNYYYYNYNYP
  exact sub_105NNYYYYNYNYJoin sub_105NNYYYYNYNYPN_ok_lit sub_105NNYYYYNYNYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNYNY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYYNYNYTrie) [] sub_105NNYYYYNYNYP))

private theorem sub_105NNYYYYNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659205 8 0 sub_105NNYYYYNYNY = true := by
  exact sub_105NNYYYYNYNYPin sub_105NNYYYYNYNYP sub_105NNYYYYNYNYP_ok_lit

private noncomputable def sub_105NNYYYYNYNN : AttachEnum :=
  (.skipNonCanon false 27)

private theorem sub_105NNYYYYNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659204 7 0 sub_105NNYYYYNYNN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNYN : AttachEnum :=
  (.split 0 sub_105NNYYYYNYNY sub_105NNYYYYNYNN)

private theorem sub_105NNYYYYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659204 7 1 sub_105NNYYYYNYN = true := by
  unfold sub_105NNYYYYNYN
  exact joinPieces sub_105NNYYYYNYNN_ok_lit sub_105NNYYYYNYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNY : AttachEnum :=
  (.split 1 sub_105NNYYYYNYY sub_105NNYYYYNYN)

private theorem sub_105NNYYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659204 7 3 sub_105NNYYYYNY = true := by
  unfold sub_105NNYYYYNY
  exact joinPieces sub_105NNYYYYNYN_ok_lit sub_105NNYYYYNYY_ok_lit (by rfl)

private def sub_105NNYYYYNNYYTrie : Trie := ⟨16405754338762613742127138243875964397595778613983066429761211234519776812898882345034486735169567399313124594816181489876194018916297677387655731955780002835650024317547994815986759851135199413898292214486175413463883442169897547691445844114496684160664576492359259351837335772739418427519828841482893755468854855097442994766932050743149246162005627616065087455588777472433086990969698744124880366825011969038210290919929657972486505689869323684847545205481375511665991547522046662705090716905802292565212937535377812289142264970564477157810131064⟩

private theorem sub_105NNYYYYNNYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659203 8 0 (.pin (.branch (some sub_105NNYYYYNNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYYNNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYYNNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYYNNYYPY : AttachEnum :=
  (.done 7 (.cover [(1,18432),(1,33554434),(1,134225920),(1,67108864)]))

private theorem sub_105NNYYYYNNYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 4096 1 234907650 sub_105NNYYYYNNYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 16384 1 58826752 sub_105NNYYYYNNYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 65536 1 281182209 sub_105NNYYYYNNYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 32768 1 29499393 sub_105NNYYYYNNYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 8192 1 117443585 sub_105NNYYYYNNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777220),(1,33554496),(1,8388616),(1,67108896)]))

private theorem sub_105NNYYYYNNYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 16 1 125829228 sub_105NNYYYYNNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388616),(1,16777344),(1,33554496),(1,4194304)]))

private theorem sub_105NNYYYYNNYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 32 1 62914760 sub_105NNYYYYNNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,17301504),(1,67108868),(1,33685504),(1,2)]))

private theorem sub_105NNYYYYNNYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 8 1 118095878 sub_105NNYYYYNNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 16777216 1 113377344 sub_105NNYYYYNNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 64 1 15204736 sub_105NNYYYYNNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 33554432 1 210241540 sub_105NNYYYYNNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,2097152),(1,268435584),(1,9437184)]))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 4194304 1 279970177 sub_105NNYYYYNNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,256),(1,512),(1,131200),(1,2097152)]))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 8388608 1 2229123 sub_105NNYYYYNNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,262144),(1,524288),(1,134217728),(1,268435456),(1,1050624)]))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 67108864 1 404491264 sub_105NNYYYYNNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 21 (.split 0 (.split 1 (.split 8 (.split 9 (.split 19 (.split 20 (pinCover (nat_lit 618585892779719922551972463601895676529628955247554926038754254803571397647384887665015791088285218253550860697272036396807034471141224616733966588441585964308648766294814647433569052319233998936886828113560350047872249211921107319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 623137385582609831004214207114325382169093844976588005522075145223866442462542041739821047406202580808050937950176387864459262596988221730638533895527533681880693172787075566199859421758301487829552045689481369117356315957351549303))) (.split 20 (pinCover (nat_lit 623134285628273769372990672842189986069778506531796549594643772813007081846230331494185375277835528877495431024777832846299556191673605222774733854141922322446542896898947012603040139411447786115783253464921769820603622633029568887)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296316565175215485224595715185678351455054473518405125640919294216915102538951966820570394225560779435168045892918198444179992769524441059330599047732334081618686680084087811189405772343722830766047628414486647)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134285628273769372990672842189986069778506531796549594643772813007081846230230147592674816846326750046009782612454447684381446708957189472768542312115278875554639521196421847069885881072652123273287638341114509249529103210318199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134285628273769372990672842189986069778506531796549594643772813007081846230230147592674816846326750046009782612454450089325751926707740331390867673605789436194870886433656418615460240301399956527612149054250650754486200318101879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134285628273769372990672842189986069778506531796549594643772813007081846230230147592674816846326750046009782612454447684381446709094026142257225614328053399340251003692737735350311501922185343415539378594158806289430590845159799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 7639896557658139651164680754493847146420102945869447792304887915707081268784063529990881490411915811163102932858164068449934008483618176819951513045560985209607667579314453645231267256016312961915142691063591777876053410779823351253740432437562531802322211487431375124908317463724493943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269583260337948386896786817860532580714438500940263109375373495619178773552093033235833687907237354452586825517007803338870285707118739080439681176987007554397048961614481942531966100374790102543776213850976487543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 128 1 3933955 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 8 (.split 9 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50509988821536391283825671610372320836209373708225852844022873001554388826544374779870539190111322809225490988232155827540705146466933496473675979099586487489287440282518947447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 2097152 1 404226819 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 20 (.split 0 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58903764321528083649385283392867133009676362267668638275535365012704293562707644615004925907329039333007539090942429892319271422737808007788316906837829009713922829913835112055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 624653609072621776274612951623877735871593917864852654703285222371452443672926579667598427103626161817614584702347224099986679188772383758779392608890909346587989913367975536906919388792148834701262624947041997381840304922525043063))) (.split 28 (pinCover (nat_lit 722349296770353977849670453604042691183164579671927440267628373910331028841834616586797919594162127804278141477873082090445614070982583962795406723271320918222151332004210040681769519730881658594753125119724354166097759633161128311)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 722349296770353977801681987205327271902219252146331823162348098056326849323339106568035004894603599890547725293049335511770358773029994436919841617910975316602264067935378620068000071587792794758019787159968883582864145175852222839)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1438386679354264557221244462142620784379625430329894203972224459080080357436353160008283035501947251370131095462294332603941696509460724547498446093806399959464161694739836445246579832249254455712504330281376169649683513740770118734337221579623631479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1662070993838209122350702351902143823411575665823243640119586188166992462611255164632764639805374383535458522837594175282306428934469832867684454174266884384610370825737085942894002557303357623627821301389726405442048167369947685576150042578252925559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722349296770353977849670453604042691183164579671927440267628373910331028841834616586797919594162128524814847496527184290340771994759652472622943104235966607153772658367146542185112582154230544884181687952322368343033005985363462519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665624076168348674231281246362357234730526510388583396592528153077925876648329961719132915357310546603396347543172658267247897298927355639166031245518726869871034172588541003787377140178912690924754772958909946363512211140803040675211282095733344887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722349296770353977849670453604042691183164579671927440267628373910331028841834616586797919594162128524814847496527184290340771994759652472622943104235966607153772658367146542185112582154230544884181687952322368343033005985363462519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 134217728 1 270405121 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199094490757386163835199545036225738686539123142148548559748127427690791656952854866466784696365668209428391595475569321496128760055844119908928735181211569194611469357070226555699336156612471))) (.split 19 (pinCover (nat_lit 614040484213917970347624557792461947688614633149654839645276430861126636672838498669903863511272849307367099259003941334069584454297170501755850365676588706106938366220684929248150972181069768504994025961367370886342947291057949047)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 58903888537704069445847756514255616488731036683929406436083207627609001630887966285274692463299344274312353207986031628195391075163805116942104442413326873457212324793187108471)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 25545489568169102020705229936649139011917776459115097408356019725775367444959346979988424882072824433163953826211860224914573523136719524052325466064135718263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 25545489568169102020705229936649139011917776459115097408637141860704265661764568714123625336758515739372480531847779203766902866212662806760513710203136443767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135823119600167566164643947020168138947864685439329146497010665135575258896603647731110050761272981699459539688232589750984589739973823562395099405160994177897211060157499815628322364828794554231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 270240776541834967193407426796563379880502845991642257741443794805339372412823143925325598199523440314809060482827269410882776119764947176341812756172301491727643595503210695708327752902659800402857058987106961527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7565271463131434039032414037065013510508370005143203116508703255682772285695116917057674397965723685759275481374037971684842168486006195755559371518539850695910985190075490088666374496154599823734631903864643457769606445370151562871541375391348984120849974542680729105251927706963283063))) (.split 28 (pinCover (nat_lit 1665620084528208791419376955394268185521240724507939968046498339123127701661898046795112601268397193061884505201456312237297416180644429843270401089464392747699497502849593518540789582287171313369937650427257604255265706886761334434258783020771707511)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 116753257158203944358203807249548581341639731433388780919060484096908061304192576722225785170035286488045756918269508063089407219276550273118397348335559688945059258275431087977082693366443018103)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7647754148647865909288424951172175889373106573719812381521619512646909957394180388841359489641500971481550588038082958941095511198649768049324318860316023662021896941602355626742788793038226034825038860065683061155274454291436779953551897840809355102234056299468266958035035710815800439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722158049303656219393758466164227857876597958931967558210707476335857418734524539010518737021964344134232165053820396722595962837984809715549092109366835543118772502085490263727433275955054330243701679785798823195495500036083812727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 269872198808869185382174065817166041163237233832834245493616687530653310952528045676887841767808028521849704143476737220697845157212366429371494214275384197026801207937206709543709875775059056835644084889489377399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 620766792055041246066849436351625508719068375267756345806472357605439455821120848195215615669965625219296282372572824602141038010228328886417748599820017984240367250806845918957766256204255260362184393649044121858796413310962502007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1437290680326480806546754324416496977995864649079508831405902284787227501701200072789554807703485775962208433975182228404919524980136424421484867395379382716698205382965987087063678926223497239930165049845608225334432800108875120466863041907823610487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 1048576 1 269223687 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288982613090364526499324202598864049248757673427484516566417268046491302964585763419170838462339868932873455220027334034677825225859388800618919373362836940124012650566788940677790758887398574449529558584359227368540183989176645774784700981400947593152247383039413111)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1426368837751849797575476025803696648808991228291066181128403851837741577449272344059845610279141142763879930187877399909043372798354235094195984225543290251366721547458028147175431814476272363257149261068694028683935616296022522870320518931677776503))) (.split 19 (pinCover (nat_lit 7583877565819804621397040961091590235651615223340752092605267098712276261501877678478766452451015308697204449833383686015543305883949417555959032147496661885993717836124262538471748776887035997378462570743041348700701955187219445153890529895586820200797050827828514080867232009901575287)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 17615812100740984346396890964877572392962009934198295111627293882322198034452256201644221749780888350829166262579858412607469529614020331821702763504297844071131625338934735140812796608878300241032107460832814242697222200099826724812717253538623186250782603811427632937908299930259652631258240019826543991))) (.split 19 (pinCover (nat_lit 7583877565819804621397040961091590235655111183291750575104223341053805515221527003376331161769879578675846424509502697004516762456138424443573730114590357097921910851268424544334269034596157797627447272675045882838636899087359053986602818909555146479762689847100712478166396510342220919)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433173230530436910491507683930988628537849094735327847128571652467916586638096782665159402858118315229893236955338047816404861021320999182972798871392487955212261564400383559519934575657179158939767)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618588877062471817123068620980018698586335944068712285885161821923492246545621080052880040110010633089225247820363716888334615738975759597558684287074674772744761001653503129222998047099684592218722351761093829679031391444680771959))) (.split 19 (pinCover (nat_lit 7583877565819804621397040961091590235655111183291750575104225049378921528666120997806844858911850031234802490930665850075387540833315907332229960142368110112312910771878574693152139668701539676114679177439311452345566139231105043007350045026832700301126423920685106065462847065104583799)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698586335944068712285885161821923492246545029522019248660118355561077878872401532212495807507768127926506388904963759327044026247330067640850059326915145608443770092292253261059242140876791729424759)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243922726897331793537770323680743971615625992560715822619025454574477638846179332660790620560562586395792671181908560656174368753667912149016727721978505157001501908675034822229095084486524078896288975859552553335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618588877062471817123068620980018698586335944068712285885161821923492246545621080052880040110010633089225247820363716888334615738975759597558684287074674772744761001653503129222998047099684592218722351761093829679031391444680771959))) (.split 19 (pinCover (nat_lit 7583877565819804621397040961091590235655111183291750575104225049378921528666120997806844858911850348251949435517543442337762856565950689782496579169549918625339013617548927480865149936189291709927040653400065931377148163051834831752803787950565306841519654523592741961601131218481974391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698586335944068712285885161821923492246545029522019248660118355584140945388098470214469056691470298163146854724558646706484736912329866715791287950296530856127045294887817683671240342020838262376823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3288982613090364526506316122500861014248186513190427399617451180754181110555541930443466945710626815571641635585568489514322962047691861164233167156922589122595648502921356606413439921269614290956787813446741638950159755686867581110843658139548614462479156238476708727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243922726897331793537770323680743971624813930492205740406197802691127814462198171068832254006227552053484042965245756916124105569303480079106019992137342532884804721868098391123967473325131128336718285189008656759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1426368837751849797575476025803696648808991228291066181128403851837741577449276208273536813045613612729427322150826375776141446563224949898456289012043969842734184843902767851586949971841982859288081779458947251195048621985729789582607279947317316215))) (.split 19 (pinCover (nat_lit 7583877565819804621397040961091590235655111183291750575104225049378921528666120997806844858911850348251949435517543442337762856565950689782496579169550282050246500809235831861925922306742635937480258463181839826817697643925134146325718129555871000832579191979178296973375042177244597367)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1426368837751849797575476025803696648808991228291066181128403851837741577449272344059845610279141142763879930187877399909043372798354392704625677408220544592885950253025529582165212606345063704035032198804762059243740319467869836878886897348340419191)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243922726897331793537770323680743971615625992560715822619030646963994343330754930619012059109182796850881905344492033855919308441931703649002425423381818540431856720724467353428353074130411658674511586522617678199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272860343463362728641209856260489978437749117850189662677908758258661726089061113735156508737959779208845205225417662068170918454838688246545513523020329466330993426737062807012456501480222775992128178359721997459180238664329006139312449247353690480323236262566234999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272860343463362728641209856260489978437749117850189662677908758258661726089061430752303453324837371471220520958052444518437537482020496759571616368690682254044003694224819178505522271906354886969264268146877777035329585276638784450177940249188647244387574283881745271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618588877062471817123068620980018698586336531456807839662878002345201615427619328408140700883533779980094973820387534359151515662140431913168698279419989093995685565885407213622991057879950520084161979784822423985714860575597201783))) (.split 19 (pinCover (nat_lit 7583877565819804621397057566290510474971925660740560290009766153126580197495151081467326866760276207204178582751907911750869248361003724201089678538362165586637106853350335030847121987367686433980622506683649200338016876314232931354903595520060030645818433193870157363461682694281759863)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618588877062471817123068620980018698586336531456807839662878002345201615427027770374509320891878731031815114098494031939873591393462844006282511932146913633326323446719583261653252372432984345868542534377082430503734819329690634615)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891810643901112759392984487485723295220695666250475468072416909991223487418690457946796872705602529804006112616737281589905056169533935659972030859432326306336043471936550720964983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771666544290691583402518615922388202440837000997373178756613515385792295150796924803500393967663524516582399928297147672894800161065241039397042646357388102007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326375826121670063538477177478540589440811513860993437486459761308423196590377339255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272860343463362728641264854882731941824816591331080722558706032646232633782051449566293208778867761440924684825888763261627545343211247400580131308026646634839289240884589107141093755967714349806712825382137903273408454974698755503195555437416526196526702766227786615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618584412544916327797527147994607646703554567528078347616816139370351536813419796690644390869511939686836535598842036996904325517770618159153308850469770700341090878926659422083509631925839832640172779034916494860918056760711383415))) (.split 19 (pinCover (nat_lit 7583822830993837382437711427454552847708612594278257691580054507698166737879613879337314399827192203975119418965124757238596410174684973774726103904588603661680136366884150930735726245816263600528124503909987294238644828458734613746221478156368750006396454454220959363420216346540510327)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 3288958875643474807913805899698556731516350580998776569000775688605820237422952824936343669534910185268143933031126775391324750748517969764753776233035118569108830869552669836027190540247566771228412994492331256892407953741778379811955256637007269953113727436807801719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272836606016473010048709927934780532577178393139669058280313427785190868584634575774685209418071507071760173508729800895473568312222290081536852519851874201627148128145728396074091740476429154456948115679568971378172703926426015337677425576649010561554135401219296119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419366623373257995710835861035729760823942757564023715458967201356590831515439637658290770985378082618589911360537154596055191596521517650199933330969764907888455912000231563832404629399232593103399293709013972179985538399302979465262501549048400503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419366623373257995710835861035729760823942757564023715458967201356590831515453299372784543521154905231785943729951423140584652076368798670317710769768685718044344783822509648120445623499122278294093924945916607508027968349406960735622574519121152631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3273113128405597689182241944988779172268513914306136325078096051580121322130621246713471358961241988459347341584524892594843175228724513685865999067230676106650220750070198804692181473898718066925697990823000151475715192559185290902028893332849789998604621587132517239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419366623373257995710859712886017139339449079803064153359200345340271077560223107694262740991767337432786185827495689559116208539064302174713309239546504168155872543669573573539971483984618231089597542523488462847534507117981533983255591403804756599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 4 1 921347 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 7583880118492455339285169141871701300603078090328553812960115315950105087823580217002713501570973123114521039049112970439252462853800876260931690934598431500999459576647982594138485764693437504114510011379283950583901182978568575367725121635449933331088228150235922200439607760997452919)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 214392901231832644226234760185919401987018275737131143835853625567724191490814386182684339925076053203970619554418671209659189685930964093851629965902165550022131316456539470682906281198440234074344154701223454681701787877674891091440910399110497060814644655277288947868055114013973310910520028578095888731051276127706896579959368029637504412350281035614261367))) (.split 28 (pinCover (nat_lit 17505988344347606370787386368304308570666583451812064823903178721547857641355448978156722943930054411959057478014940564507326795908078165214516370843855269522380930682179231076187902711788536227751948715685707974988488128233610210163715824691433880522862187124148364920485287153485519099841089871135640951)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583880118492455339285169141871701300603084918271145356417147211833917645250084725305687342075082408116960317696375030771861553823923634062252067920253734226935658907262252288052642977223789635336927831723605977376671201463089413975519833869014033849978062887300838446139675685939186807))) (.split 28 (pinCover (nat_lit 8855976609985424664990491810441341755323573296706202486829212770795861497286019553961784076341592488432173776744889715228630818692473054657646687424164916065878186137692852581475968270373113033066045326946045436327669974134679468134466855006679621010903692802970842074823881065014758519)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 40662531930407271015400745320829844397415769596367397183195905383559972928915992031982037445582251807816536499894941378380320308729869116222972980425429255996294044133491352590038733346140204798290824464491050070287891403915756896020325565580364032682886639890402569231782156132384568725554766658556575987615566419540577911)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583859174487474220836322112074813265908918906430114200050003039213261792115545137461196541494682013578995757014381853156475787689260373455431318154104421247352935795667779189365612862989819486622677159400165461996676084238559429370392305122445675658197786226728411785320963242708831351))) (.split 28 (pinCover (nat_lit 3316684665039618252325841202741508799725743093816257513687180365501519451598500613362489050333894439578485252272938879394896033635804396658596810319422613602994022191743386977317418395424705107056616277433364743005335068052690390252735883622693338747362746297449909111)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 8855955386786132541349416424924095184242978875435915051415611282660737787730386893144890167006769642330098206654917797325388027107034020739393433076358774951103455404905884642140173266345801946587144082231101250604576245361169603801511882672763212974239702530038854639185481638882053239)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3300570246443238628826494966310794267432409719373805495570143352942510249907651173885277331833088092381524817393808924805527408411772923184860484502000702874752877852917879549390028580025270827946461122615807705098154693398863796862530641238135394548686859245944310647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583880118492455339285169141871701300603084918271145356417147211833917645250084725305687342075082408116960317696375030771861553823923738809153185339031832053265680660681477689898223560500214048146752233211714046031536363406298878558842254189750735734902820050293532126691733077359725687))) (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799166553615786061081847007988698783124555148388105447082126674892287960780514472910484447105443037028353050406619426168984755669235313102769289249314841212113247046221474186196784549107933891254422919891933989751)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 8855976609985424664974369540814339957444490071953491926061976262735797049476252074427163475283210461168531861078902669768550812918781280782108953191147982400202478249507518130344005466757845691415694338669831995937195686258504200738732812487310655079514710574695244506994237176455629943)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665624076168348674122143507543510982549098910695939978361590217983640011781970344299776775645420703966899244235446316326659265744532075004438003533222468995600835107251855599273533337097055628192567021131679065487409310900796681480452871476056492663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7647754148647865908740259932825377027324486140875183198737406374704811099264479127150721981759626906552350302197526801009407370185355972655961367893246007302827951077960512768412672171060862413005775612822062219518459748122757742009799961444818538844396372369093050634902592134507138167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583880118492455339285169141871701300603084918271145356417147211833917645250084725305687342075081851186906569747065664663047287513087453072162134423957675610296861972839782643287853967287715547919717340520709003270486317343556802133133877229995048347810096275070183059745910420391726199))) (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799166553615786061081847007988698783124555148388105447082126674892287960780514472910484447105443037028353050406619426168984755669235313102769289249314841212113247046221474186196784549107933891254422919891933989751)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 3840667632010804088688719184353061504163255806384250394389611702051968403161709105312472103981501661970447644121822832396262249371470013188518763123325027746152139052138636600135377413202064742640982585504152746916863806602840505944956911416734698816940995172282927991)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 8855976609985424664998551592189952983339501168109398265915465749307793086940932027629084337065541926684511497246976550270585256980310288385425939436978282060475405976212890488765996906000053760721841345217694341128716978165733088977101061577768895272620439883461874136299574701993299063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840658427915292243401092291557119380227976798200946839827801891720739288814921830261521378993871916775194942314623892855985207398898466169937234982070628310506633777384382949603357451118815357845090645411660778109132159579035564263353404631743931482354352195059583863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799167363597152645166845532946284150871647360093908385781444705225215099682923839688902056992291505488937599518272611320973877283970735479473568402976785981447517666984118815531725956468979273278533244544646122359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583880118492455339285169141871701300603084918271145356417145571827347320874687705828540181052711191068382287563005313276058704173571754455977843321578385665347300486574767180118149224230476274704578753550806664874907711746974987857393350380916705071904755284087970104809849519415102583))) (.split 28 (pinCover (nat_lit 313175323221030670147875448707762984071159158052610388893226354578991713910180954534484941798508105891823350572598241992333028837671791038145732829681510859070126037252966911735407843124616067591967143028765296759)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 1665624076168348674128208031341582778264741999476306182301941730795135249823134661418234851539109392972068085325826902836500698314007851617391118329219571476168494390036174879564823188532434248677322716168601274072699757790009068753087311420431010423)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7517661392354876756188303920011460087903503625852027760213966830086036796082221660093030290071446102566825833093562893992649213516761874069405424182708288863754508209153186524855462469930995379596489919694135402198248473939350761247999759285615398229164986738874772546092233988497476727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 611670006357933552468773629338858423083359947835388170102003492942253326255048371339528519035029256885800178492327498942111692475217197874671524295152557249875825081668260567665355451682730288646640056384461028291694168147449416055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313176607414301725863621870217267207496965087510449885389169432306544152472401780754966327160419667052205797071502112536317716995738706445161064552780492964738803061109246491295183815828774690173811459355604224119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313176607414301725863621870217267207496965087510449885389169274379832338803412644820769855263647482936116615735026275383296313516242666052186470632175472490328345148671415077954263842083591383530823396590313080951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3288983720135657947590012368847693169979873369035046243136708598722854990545096490734237742713348513649920153356306638307190208202364682081536062534729777418013726395082868005340308794999226743373149840288210363631551510049292109958992431930301716720978545849340791671))) (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799166553615786061081847007988698783124555148388105447082126674892287960780514472910484447105443037028353050406619421831304051374769965114050892784877710043828037826827494591594222570293559124807134079316094356343)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 3840667632010804088688719184353061504163255806384250394389611702051968403161709105312472103981501661970447644121822832396262249371470013188518763123325027746152139052138645143953150794356987213206626739654410955427659256019300374070675211536957418194287537824893242231)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7629187660491117850526540099761109310360695276594477853062347185502618233388167137137623857773148781253967239374915375701186993694637747482052476096983122277227718928834811030598292219054314171956066439014082006072241031652825326340546680475204343517781097981311101737239257658575359095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665620084528208791419376955394268185522380655316299358046671198408586340896925415353205382253916425327091969240196274619838835527228134116868942731916592133916291385264224651862338661204721931172202024760841982642588528057040370851532523039793678967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799167363597152645166845532946284150871647360093908385781444705225215099682923839688902056992291505488937599518272606983293172989505387490755171938539654813162308447590139220929163977654604506831244403968806488951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067046498736853546365043684643780799167363597152645166845532946284150871647360093908385781444705225215099682923839688902056992291505488937599518272606983293172989505387490755171938539654813162308447590139220929163977654604506831244403968806488951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 216199191485321086925054479976480404829752791392207040114790608696743092065811815221125740177246697760327246399863539854126928916929783891372527998734448849747423560309471476478579672372974934925931531357301639449909441524960483096237945103487383989322458312991883432903596510844209902776584685209929423483483775486764476624530896364055628664070099796768657527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 1 1 269356802 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7586203617865197717248923338737805625192668190223428728643011898761216687351133271608231244331767040285875178065081072772969718265363907965537962939972467155075698792230461246834709113102187930905077965520261375815712985480774914689768988135691107593836738416307118062831888107512663159))) (.split 28 (pinCover (nat_lit 3292510464694627400814067473258172290701647817484689492224041799197842867349105576828745213806541826403560394762783875283481773836329727507364571549420314951319785327634917290622452201734423855484498258418394008224759526649010862571153419144841682611889815157278509943)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 47086448160036078471687923613290018584954599913377194171519692795724791959813767790314314360175472166879227446299732366721377797772673974916800406571932921494300768805047553231347660401297517765851313081787374321304099279913271127395909261915719035010083481240381728288926509143619655698655956428317150097617652239408041591)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627401041304870072256407617708102974940534953586426220209694081369934965470655644344609952177894099539824943124794984361229900037723274848316493287236050845016640749013622776244222093019647460238374389418509780417047004815248324997113011953489766365989751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3322227802252310829919467218056422562069097614727333109382992472286943664484370170542664520061632918889253615068905712130259498591440478567254609105788055676626423600079155373514026121617177849412015290515828999609792573099795057244832766020408203746859836703118723959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067473258172290701647817484689492224042609179209451434104101786330581553634038109363333462101905616408912738739094285782181436268783411904334439288102442611573816469849937479093900125684033283884905400933404039124642303916520618796994588775287671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067473258172290701647817484689492224042609179209451434104101786330581553634038109363333462101905616408912738739094285782181436268783411904334439288102442611573816469849937479093900125684033283884905400933404039124642303916520618796994588775287671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313176607414301725863621870217267207496965087510449885389169432306544152472401780754966327160419667052205797071502112536317716995738706445161064552780492964738803061109246491295183815828774690173811459355604224119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3292510464694627400814067473258172290701647817484689492224042609179209451434104101786330581553634038109363333462101905616408912738739094285782181436268783411904334439286249627302739934309372919535334407323699613715225932993817265238208565433959172864397810008223648631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 269356802 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 269356803 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 2 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 269356807 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 270405383 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 404623111 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 406720263 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYYYNNYYPNNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 406720391 sub_105NNYYYYNNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYYNNYYPNNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 473829255 sub_105NNYYYYNNYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYYNNYYPNNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 482217863 sub_105NNYYYYNNYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYYNNYYPNNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 486412167 sub_105NNYYYYNNYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYYNNYYPNNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 519966599 sub_105NNYYYYNNYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYYYNNYYPNNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 519966663 sub_105NNYYYYNNYYPNNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYYNNYYPNNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536743879 sub_105NNYYYYNNYYPNNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNNN : AttachEnum :=
  (.split 3 sub_105NNYYYYNNYYPNNNNNNNY sub_105NNYYYYNNYYPNNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536743887 sub_105NNYYYYNNYYPNNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYYYNNYYPNNNNNNY sub_105NNYYYYNNYYPNNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536743919 sub_105NNYYYYNNYYPNNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYYNNYYPNNNNNY sub_105NNYYYYNNYYPNNNNNN)

private theorem sub_105NNYYYYNNYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536743935 sub_105NNYYYYNNYYPNNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNNN : AttachEnum :=
  (.split 13 sub_105NNYYYYNNYYPNNNNY sub_105NNYYYYNNYYPNNNNN)

private theorem sub_105NNYYYYNNYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536752127 sub_105NNYYYYNNYYPNNNN = true := by
  unfold sub_105NNYYYYNNYYPNNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNNN_ok_lit sub_105NNYYYYNNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNNN : AttachEnum :=
  (.split 15 sub_105NNYYYYNNYYPNNNY sub_105NNYYYYNNYYPNNNN)

private theorem sub_105NNYYYYNNYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536784895 sub_105NNYYYYNNYYPNNN = true := by
  unfold sub_105NNYYYYNNYYPNNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNNN_ok_lit sub_105NNYYYYNNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPNN : AttachEnum :=
  (.split 16 sub_105NNYYYYNNYYPNNY sub_105NNYYYYNNYYPNNN)

private theorem sub_105NNYYYYNNYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536850431 sub_105NNYYYYNNYYPNN = true := by
  unfold sub_105NNYYYYNNYYPNN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNNN_ok_lit sub_105NNYYYYNNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYPN : AttachEnum :=
  (.split 14 sub_105NNYYYYNNYYPNY sub_105NNYYYYNNYYPNN)

private theorem sub_105NNYYYYNNYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536866815 sub_105NNYYYYNNYYPN = true := by
  unfold sub_105NNYYYYNNYYPN
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPNN_ok_lit sub_105NNYYYYNNYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYYP : AttachEnum :=
  (.split 12 sub_105NNYYYYNNYYPY sub_105NNYYYYNNYYPN)

private theorem sub_105NNYYYYNNYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYYNNYYTrie [659203] 8 8 0 0 536870911 sub_105NNYYYYNNYYP = true := by
  unfold sub_105NNYYYYNNYYP
  exact sub_105NNYYYYNNYYJoin sub_105NNYYYYNNYYPN_ok_lit sub_105NNYYYYNNYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYYNNYYTrie) [] sub_105NNYYYYNNYYP))

private theorem sub_105NNYYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659203 8 0 sub_105NNYYYYNNYY = true := by
  exact sub_105NNYYYYNNYYPin sub_105NNYYYYNNYYP sub_105NNYYYYNNYYP_ok_lit

private noncomputable def sub_105NNYYYYNNYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659202 7 0 sub_105NNYYYYNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNNY : AttachEnum :=
  (.split 0 sub_105NNYYYYNNYY sub_105NNYYYYNNYN)

private theorem sub_105NNYYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659202 7 1 sub_105NNYYYYNNY = true := by
  unfold sub_105NNYYYYNNY
  exact joinPieces sub_105NNYYYYNNYN_ok_lit sub_105NNYYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYNNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_105NNYYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659200 6 1 sub_105NNYYYYNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYYNN : AttachEnum :=
  (.split 1 sub_105NNYYYYNNY sub_105NNYYYYNNN)

private theorem sub_105NNYYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659200 6 3 sub_105NNYYYYNN = true := by
  unfold sub_105NNYYYYNN
  exact joinPieces sub_105NNYYYYNNN_ok_lit sub_105NNYYYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYYN : AttachEnum :=
  (.split 2 sub_105NNYYYYNY sub_105NNYYYYNN)

private theorem sub_105NNYYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659200 6 7 sub_105NNYYYYN = true := by
  unfold sub_105NNYYYYN
  exact joinPieces sub_105NNYYYYNN_ok_lit sub_105NNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYY : AttachEnum :=
  (.split 3 sub_105NNYYYYY sub_105NNYYYYN)

private theorem sub_105NNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 659200 6 15 sub_105NNYYYY = true := by
  unfold sub_105NNYYYY
  exact joinPieces sub_105NNYYYYN_ok_lit sub_105NNYYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNY : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658960 6 14 sub_105NNYYYNY = true := by decide +kernel

private def sub_105NNYYYNNYYYYTrie : Trie := ⟨16460839899134826221369475257797570976889023745627323060767952083102372857816533619031348959071378548646140158657529092845738438978983883855057782933135050962001980666443324973556426248722388402451620648668992431122770081965296969720840997451861544974285829424348326168190390599484774435601604314853391361086439527878335195717167547878696571096647383680500938790911600979538009215237364386642189114866997445174384815354493888282839137824400438132361128261113983271818445312925487879393674340620660181302578554577145483416318521572216030997491347952⟩

private theorem sub_105NNYYYNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658959 9 0 (.pin (.branch (some sub_105NNYYYNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 65536 1 12763648 sub_105NNYYYNNYYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 16384 1 58765312 sub_105NNYYYNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 32768 1 29499392 sub_105NNYYYNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 8192 1 117446656 sub_105NNYYYNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 4096 1 235407360 sub_105NNYYYNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33685504),(1,134217800),(1,32),(1,67108864)]))

private theorem sub_105NNYYYNNYYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 16 1 235012200 sub_105NNYYYNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 32 1 117440712 sub_105NNYYYNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 64 1 58720640 sub_105NNYYYNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 128 1 29360896 sub_105NNYYYNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 16777216 1 113377280 sub_105NNYYYNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 256 1 15335936 sub_105NNYYYNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 4194304 1 279970305 sub_105NNYYYNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 33554432 1 210241544 sub_105NNYYYNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 8388608 1 2229763 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 67108864 1 404228104 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,524288),(1,1048576),(1,268435456),(1,2099200)]))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 134217728 1 272107523 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,1024),(1,524288),(1,1048576),(1,268435968)]))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 2097152 1 270009859 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158367688791702739263531310353659410024453720531857116544788069257745120090401324423393364228920895867100922117990701607971756201021959554639819811868711847543)) (pinCover (nat_lit 50880984187644407254545578572745563146795907786094565253165105757642017477382809974857381650942888900600958313998776372180285885985561593343294577560753422437449748694764357239))) (.split 20 (pinCover (nat_lit 722349042287132521146828005742943338288315576037707894591632743856889944210019720542726163972472949616074461980291348440568335920217124902226200641621158961786748738338454177471798090217463898637461103638336055147400947459520727415)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25491827277611089035871619823846059108634879127427809443450041455922407818216760686128605042818359705744820432612123922058586503833914509566570306926836712823)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 622282920109944887378086592635557977692142216304572918814598978658382250043590292462619813845618271586212653974535309019028222591195990956488827138553756137117930397368838861879463532704336741069785132339035788630031087085241764215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512155157447423532704175538545380708350088458789335502737162886921437577011964083589956751893507525456056209121598467792329855282319007947271067955111627190437495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158367688791702739263531310353659410024453720531857116544788064394411356174774510845275094761820548995806396849889204409214423547208199146863020614079546132087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158851298508231308087894744889797754847154537157713192057370605936291361236677717969801385242852390406330719432450630307508653197654503780197592972572251129463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9513320224967024365888245038080809026223095755043982679945318949538101581245053320555942691439990078575749777185728205066410723427350479991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 268435456 1 1838087 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640225396783097085240018728936834947289943475176971096674337879319128320325142340139178269653569957121777579718442113631863)) (pinCover (nat_lit 270899577879719327291598475427540811075195785205992443645273705329718962189538214266945533637948660558238231741030383986426153000263440456323103474763609014644596853672700240170587870744641336599030200740384868471))) (.split 19 (pinCover (nat_lit 1415877492199166827486520806132590000526978837762796335290831310023964196667437421643458470969347504325490233731281384556877331783911453890083077254649225181877552198418592595695658034180992080033236817038460764520850554935103114940888930442850404983)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640224449877202831366070665876256436596860233611373446213609500041891889660546006269170846073300087191828014831538793416311)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400992060504858958834180395231004014661228416689585860110676732244566515369648798124413503035892383782797827020142632335314408791144366981964626262218815324032954798517341488482167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 623135766903373506166575609339262520515202940952081465676084511516430465936597888741157864651317011190973990784257046209415807061078604678645710772026744178162333495329243631176026764936665322049406745604079209501423201164301764983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 50826882549303378051861761840387591162028773468646053646897999340863766404990562525598570772985638434059601387149947077479678088958292032591080267060042783895543151130840204919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640175455968850290402413521936302195168799515446630231398907440887261260555328281281492900039567224534078481970489164105335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400992060504858958834183466465420804761270923324287603971243782093494382373977220978201814084929664804145525521027414711250975282187825631449202028633508491346389902106978298169207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 1048576 1 790023 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559569152215229943343002275014813560566659966987273397601143218272186148351356929381913368090886409485539174741690059453451954967434113359153904725617757587712044143616105449335))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768225859090251365403923330590480048276116309851816051885206730311355652875253290371959)) (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768225859090251365403923330590480048276116309851816051885206730311355652875253290371959)))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776395547438384806534832010255472062327448565894764557305719)) (pinCover (nat_lit 117199098841906215559569152215229943343002955894445020284025021932936737776653778911064641851899220101239829615009094907547743022627475730724136722681707212614598015483601538977106245030920652663))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107978710365850441134892883556737091401718195721556207281275430762618927188063433481392320302381276938254614270970787164685367037260752707881924457937552487643854989966314379416258427503690119165354658243680406391)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (pinCover (nat_lit 117199098841906215559569152215229943343002275014813560566659966987273397601143218272186148351356925044232663796421061496820778277252928285166745748040133764551342746803382821264755303040265815927))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540708041774571337663386000128607799689515183658422126276435405410212850956570960125184768347106070573058114271219313236135760698943864280177468056729385958513457681194229680387282787401992581831504135685953118959583040863437065079)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973940626882133957934187701559215799596475948326633305519124425157834036844057232476096699966008609254007002612434807)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (pinCover (nat_lit 117199098841906215559569152215229943343002275014813560566659966987273397601143218272186148351356929381913368090886409485539174741690059453451954967434113359153904725617757587712044143616105449335))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850638988049094370240646664828800768135021198861091092909910476619756714485498063614007697646190158551851648579311809991909747112961243097570073594052516552087546550574082570674732486663850691447)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656243338430906453205754593814809773660972608110338218990826940229448276657687561001277054188717672311)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886428103862286403579856771590908549350297915914169030244205388512244954773861468030035262271075124316023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (pinCover (nat_lit 117199098841906215559569152215229943343002275014813560566659966987273397601143218272186148351356929381913368090886409485539174741690059453451954967434113359153904725617757587712044143616105449335))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870700957293225224374090566783671413260053049301118578007632985691914884796629905052962617721615545807111422662315866367426786212052994935)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776395547438384806534832010255472062327448565894764557305719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330279530397914459961276592011138390877259150220843037981435917089123995213213323509947568642490965193649179872241474388908831544997644151)) (pinCover (nat_lit 117198811806436689493560746782729711084116568065419250994976088650538102387678521077486839855524954056807768403696107219234435157252054810569677653929683277925453067950251591256938916109802866551))) (.split 19 (pinCover (nat_lit 3288974621730968018200971519617802646536504679146159782667170996765562577873510567071735792141612246859123313127474412651907316158144103607206903618708788425286096646456561541409559917552880063121347821891753452411621890377357969482025997034556400872585321515964173175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330279530397914459961265832454514692824272351006011060480800316228466653660099133513270124880376453603558597804556330993460667258254722935)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330279530397914459961276592011138390877254812540138743516092063383427743597588342304107277301158920818742382536904349252277888481492010871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330279530397914459961276592011138390877259150220843037981435917089123995213213323509947568642490965193649179872241474388908831544997644151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381332462176338540818176498010149425779793298697132682097537073974008053458545321439959723564464972844656389188722627127068646029183115396983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (pinCover (nat_lit 117199098841906215559569152215229943343002275014813560566659966987273397601143218272186148351356929381913368090886409485539174741690059453451954967434113359153904725617757587712044143616105449335))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768225859090251365403923330590480048276116309851816051885206730311355652875253290371959)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776395547438384806534832010255472062327448565894764557305719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330279530397914459961276592011138390877259150220843037981435917089123995213213323509947568642490965193649179872241474388908831544997644151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186031431917166290605142632614312251871164975602201865761001894287252317338474251057519617924670752631)) (pinCover (nat_lit 117199098841906215559569154102239948802058027592440838507243602729630773870920564726741143309833726338504091656319813934759623413910006462661931951048194207019056205416484367925549702489475975031))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768104471927714414938520159043849064728745757001543203446713044590167608570720063327095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203309481708818147133044632702334313104507031753654910318050785605524421998887382697161735270789107662071453637927831415)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186027094236461996139794643895915787434033807316992646367022299684690338524099484610230777348831119223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186031431917166290605142632614312251871164975602201865761001894287252317338474251057519617924670752631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186031431917166290605142632614312251871164975602201865761001894287252317338474251057519617924670752631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568275017944022276617027871625426635239724429233999863445651456107454598374567313675044595502199563516003943373785004440321196953689412130549835533146102799861623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569167311309987015449134442175057477683243805992219831644745423150406554523610128052231248638973777157452957410794040072040751059567829343312675929561712552058530038264432503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 1 1 921102 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907493375189525757595170621572086136819065069274662883967470841281080229745694187384087081619231364194938036102786722352594329307788151415)) (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420987954407078951856701697401153210318100898453064062331875627815843210254435839092987968744020817291162715227203490920913575949194608527738713848367732863095871958992683076215))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805824440405018666780289658646371754449364275022858616006608353953820359351327710446396712004117745131727788196400091400914852750587883391964525425605400619842613820997794125901390399335904565701304063779482372983)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907447948462424705694715003728696682571438892548729195432657391936251334943842426965285600438555355498125382969534133456824376352429902455)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644663990260420995990570159737449097068849985153916436624002663540572369359735764666927888640484459613676960902744314404101166682520337670385550685711174263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907493375189525757595170621572086136819065069274662883967470841281080229745694187384087081619231364194938036102786722352594329307788151415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907493375189525757595328232001779319496315073113187295069624287552464557177354359876760799961319800152180760460259269913871867148611160695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514616490289836712528254890918442238498017899371891947189598320350530514784301686293615993298119330587737567569090570119835497342281477326285526136674912887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144083821973612844159798259334294816591599861993683449433143115199558704088363602931820971086005431188129138196986094757363505273742231929870450993970155170766919457846821918579153197077039984411575216357050999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436966021365246586472229982189171374636787353222175286570036390096956670449339265420137489903559338571821951028084037538290104915166570403252667649610922900537076975213526040055276458894425666300076852085122877877761638562157036534323675504479111799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 921102 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 921103 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 1969679 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 270405135 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 272502287 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 406720015 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 473828879 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYNNYYYYPNNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 482217487 sub_105NNYYYNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYNNYYYYPNNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 515771919 sub_105NNYYYNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYNNYYYYPNNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 519966223 sub_105NNYYYNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_105NNYYYNNYYYYPNNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 519966479 sub_105NNYYYNNYYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYNNYYYYPNNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536743695 sub_105NNYYYNNYYYYPNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYYNNYYYYPNNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536743823 sub_105NNYYYNNYYYYPNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYYNNYYYYPNNNNNNNY sub_105NNYYYNNYYYYPNNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536743887 sub_105NNYYYNNYYYYPNNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYYNNYYYYPNNNNNNY sub_105NNYYYNNYYYYPNNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536743919 sub_105NNYYYNNYYYYPNNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYNNYYYYPNNNNNY sub_105NNYYYNNYYYYPNNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536743935 sub_105NNYYYNNYYYYPNNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNNN : AttachEnum :=
  (.split 12 sub_105NNYYYNNYYYYPNNNNY sub_105NNYYYNNYYYYPNNNNN)

private theorem sub_105NNYYYNNYYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536748031 sub_105NNYYYNNYYYYPNNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNNN_ok_lit sub_105NNYYYNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNNN : AttachEnum :=
  (.split 13 sub_105NNYYYNNYYYYPNNNY sub_105NNYYYNNYYYYPNNNN)

private theorem sub_105NNYYYNNYYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536756223 sub_105NNYYYNNYYYYPNNN = true := by
  unfold sub_105NNYYYNNYYYYPNNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNNN_ok_lit sub_105NNYYYNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPNN : AttachEnum :=
  (.split 15 sub_105NNYYYNNYYYYPNNY sub_105NNYYYNNYYYYPNNN)

private theorem sub_105NNYYYNNYYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536788991 sub_105NNYYYNNYYYYPNN = true := by
  unfold sub_105NNYYYNNYYYYPNN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNNN_ok_lit sub_105NNYYYNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYPN : AttachEnum :=
  (.split 14 sub_105NNYYYNNYYYYPNY sub_105NNYYYNNYYYYPNN)

private theorem sub_105NNYYYNNYYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536805375 sub_105NNYYYNNYYYYPN = true := by
  unfold sub_105NNYYYNNYYYYPN
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPNN_ok_lit sub_105NNYYYNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYYP : AttachEnum :=
  (.split 16 sub_105NNYYYNNYYYYPY sub_105NNYYYNNYYYYPN)

private theorem sub_105NNYYYNNYYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYYYTrie [658959] 9 9 0 0 536870911 sub_105NNYYYNNYYYYP = true := by
  unfold sub_105NNYYYNNYYYYP
  exact sub_105NNYYYNNYYYYJoin sub_105NNYYYNNYYYYPN_ok_lit sub_105NNYYYNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYNNYYYYTrie) [] sub_105NNYYYNNYYYYP))

private theorem sub_105NNYYYNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658959 9 0 sub_105NNYYYNNYYYY = true := by
  exact sub_105NNYYYNNYYYYPin sub_105NNYYYNNYYYYP sub_105NNYYYNNYYYYP_ok_lit

private noncomputable def sub_105NNYYYNNYYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658958 8 0 sub_105NNYYYNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYY : AttachEnum :=
  (.split 0 sub_105NNYYYNNYYYY sub_105NNYYYNNYYYN)

private theorem sub_105NNYYYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658958 8 1 sub_105NNYYYNNYYY = true := by
  unfold sub_105NNYYYNNYYY
  exact joinPieces sub_105NNYYYNNYYYN_ok_lit sub_105NNYYYNNYYYY_ok_lit (by rfl)

private def sub_105NNYYYNNYYNYTrie : Trie := ⟨16458553551980370854701694488197642531841727936546164268810695738491259330033497327471257520575296870536554786258369839796128481000551194079664354790170652102305338019826918051260527606091401912269693312809137810748537593256730449401541118595032137841499049941644732702110659474251988321548150196501970627688837622650307630789568787158180983356879455704022998112682581649834738231546151018451595858230116990778702755291143628524722937553138522154217723062027118987375840375412439389160264132691141720833542459641167012524456126591132551462627959280⟩

private theorem sub_105NNYYYNNYYNYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658957 8 0 (.pin (.branch (some sub_105NNYYYNNYYNYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYNNYYNYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYNNYYNYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYNNYYNYPY : AttachEnum :=
  (.done 7 (.cover [(1,8388640),(1,33554560),(1,16777488)]))

private theorem sub_105NNYYYNNYYNYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 64 1 58720688 sub_105NNYYYNNYYNYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 128 1 29360928 sub_105NNYYYNNYYNYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 32 1 117964824 sub_105NNYYYNNYYNYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 16 1 236060680 sub_105NNYYYNNYYNYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,2097156),(1,4325376),(1,8912896)]))

private theorem sub_105NNYYYNNYYNYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 256 1 15335940 sub_105NNYYYNNYYNYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,18432),(1,33554433),(1,134225920),(1,524288),(1,67108864)]))

private theorem sub_105NNYYYNNYYNYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 4096 1 235431937 sub_105NNYYYNNYYNYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,67125248),(1,16779264),(1,302022656)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 8192 1 385927168 sub_105NNYYYNNYYNYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 16384 1 193036288 sub_105NNYYYNNYYNYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 32768 1 96665600 sub_105NNYYYNNYYNYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 16777216 1 113377280 sub_105NNYYYNNYYNYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 65536 1 46268932 sub_105NNYYYNNYYNYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,268435968),(1,9437184),(1,2097156)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 4194304 1 279970309 sub_105NNYYYNNYYNYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8),(1,1024),(1,33554433),(1,2),(1,512),(1,2228224)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 8388608 1 35784203 sub_105NNYYYNNYYNYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524288),(1,134217736),(1,67108868),(1,1024),(1,262144)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 33554432 1 202116108 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524288),(1,1048584),(1,134348800),(1,268435456)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 67108864 1 404359176 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,524288),(1,1048576),(1,268435456),(1,2099200)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 134217728 1 272107523 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,1024),(1,524288),(1,268435968),(1,1048584)]))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 2097152 1 270009867 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 270529714541226285383091153325183613202615604434371238684865295931173627980727590619785912386495684593935169078979781979257040138881005045875744843691618245052158070871523654475717327947857819659270546144644827255))) (.split 20 (pinCover (nat_lit 722349065421807872629384277970227722563597968266419131518397152905518784234995891170226036470021765191537199632066707127762646063915780583522821383877813094857980109024903510768443206019718593699910599154598073630753799773502835063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25491827277611089035871619823846059108634879127427809443450041455922407818216760686128605042818359705744820432612123922058586503833914509566570306926836712823)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 313186129117828389883703703717327523149047823873093164276865729185279448852515521111699322752941555471177784157952266366807304990503858155926102301727283586896153379339656584450001183829001585212839761254877235319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116753256613787501729550552272564799926464078533323131616584383373247667514811972345883373356498493391764305454624955723173389087649846447271485960539626118808078068758933168942099600417492305783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 116753256613787501729550552272564799929674319901493166704577148346198727450806903542237752738399636348598649665315876611696590341944939386868761211961038198167219296959185044737165102869848000375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 20420442736699706114333618718709609066918043072466379129195132336386711869828936378772872519042405632387747543265940816946043638728484102266072344815848848757193369463332862078790477594862918921279869879651906552717255521310833538186811119446568849530941151254160127155951934025573298574805102040888642935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117488424204537202082488593728269685356112669420400011081670990828732767008935631221494815598400867545805506690116023858670093967714918031246763278656955212197458565013992409224802022341869569911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 268435456 1 1838087 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117483964276649914148984698665221931425491859505864326073633540621663023108820455384523422139150773508882323810730268766559587190012889912201588806795398587577589497424324999991023489397568309111))) (.split 19 (pinCover (nat_lit 313186129117828389883423324321065454777182690263619984721440913760960858624403992194446478479321245883184301917223794652197651720381416752220727656318459335097202515337932128079207170520934078764433056166707267703)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 116343354190629403224906040272139025026354422128057764794487247351343177828860525795391785888985751170803460924350162613472446499641338834234116397143164178791140223999016166077797147219772770167)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 3313158026171470715017848376771369246537660788446630978363362619536719407300318169282273622235974673815826335315793095517214999898276407985708281842898320377560959570267013783005157368092874713012407209335185613925240437786026886157414156608301864131927734354130832247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 623135766903373506166575609339262520515202940952081465676084511516430465936597730008885081070386711933219116933817883227512372206192223636092460286116854166133661614256910145889039063907618743866686044249115914372385350036663372151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 623135766903373506166575609339262520515202940952081465676068811836198374118781579963826663445703331608554111928602666232931505353203459834761790225705008587887414353463222979271249545403778822600028881209130202718200876224184650103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 50708908664521796858219199284242418003710202798151584955621683395693448899158013836023013366402330809085867621974345625754060633521982726763023195220592605288874733403024459383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 1426420049770511889680346760394842098393446975691181906900590036238897662060354138544417301437186472998650125151377561559829590889718227867701548722341596428657498310349867977566237193566082244024934072111505063071158192560366095120910206071007677047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 1048576 1 790023 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 7584168286871691942818280457399089083795195296853271377277674986157375650833983036451967887322131453629372316002074845822849328545179241798492295567480748659116779251641420561828867757440748750344443462896711615358875643243595438631211702602514831153234535320002192623602700239655406711)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117203554418307525315133424379358705675346002777587590260707845997865008247177767930657476250760771613813442114178812507630154132005414362791924395193833815701232462432732092431259877333462484855))) (.split 19 (pinCover (nat_lit 117203554418307525315011815988318237461828106538490615583493489471432353748403012008144349626753141623609142770084581117614936391886184823066890101310950307943349246374914128893801341492944439159)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117203554418307525315133424379358705675345321897956130543411406720126951433136200194003512180010300747318262606818147812667923382870530543205009429821090255306175844527117912327489690455623403383))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499634554110273908223616664868655283292599864325487009921829548130723598565562421928923497875403155366629505636976499512156003299810551493196552720821213565021338801559009267191237542328642149879574051175217341053266247475327404919)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270252996610451159592086124743305342238641508118176239450527853257310817470352768638359522308757799855011343108758116622713044692583236864080837883550875995010519825502021732047180775132105736680454772225228212343)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117203554418307525315133424379358705675345321897956130543342791052201668071667196532222359052165434286461810104704520438462531045545037235489363063537877032000863659129343013400846859742120839031))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805823146178681500734843111722967034285514649102058311095779016770124563454098860673321897180969093703814750548509147151094266886302370358430843715893488430056565581980117190382551579017448302193551465611745299319)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517726498376407063369578677033179264905642335175058661057355877658928502506149908479001558138578077559)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705671415984537933711634852199299935458036391319271275726634688787569571575806214753676994246057270130400842524367687599720190484954910161008483705718445263882103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117203554418307525315133424379358705675345321897956130543342791052201668071667196532222359052165434286461810104704520438462531045545037235489363063537877032000863659129343013400846859742120839031))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805823146178681500734847884316515288627956634265847108957876854308944328890926377423080518620402253542790071066671644059000681780996470489740952962131441860960171300908204782609032846993041180499416412502837169015)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517730836057111357834926665751575729342773503460267880451335472261490481320524674926290398714417710967)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270252996610451159592086124743305342247703877356368846846855187548774218381099105513779980347202000138552327777239488740080239629161331943096564567772958526461250319894770366000953886219891084320963809238911617143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517739379874884738989849136317219883506195748429632978250684719269059771051332896532816775177315616631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198811806436689493560626045444991286996664606909791980791620303244262157645366451323703805240856550899265521515941034629849986704465969186369054774458352265495605574477434332570984892928690039))) (.split 19 (pinCover (nat_lit 3288974621730968018200971519617802646536528369053719700804782199451804042438892499721841968626408571315167517753629257162171422884250421296479447846356502792636238923495361796226225591583085005150545889329529374693510510297346792583214590313557847900035577544352729975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560626045444991286997503413253065367145811183104074229928121965848002340593153100494566774646347261918894670502202237157273871687916792526122427765659095858014523865225561975)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560626045444991283066435260733403435735824722456594359007810776139479013554427616679374997557317094187301630343878994499838004056545645310443737424335351866045799686093211511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560626045444991286997503413253065367145811183104074229928121965848002340593161644312340155801269732484538824665624482126638969487266039533691717496467317464540900328123467639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560626045444991286997503413253065367147993829044700588143343383986289729509201191224179215356907789403468287997732598576414965309747918996431726346852970144278097966241220471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117203554418307525315133424379358705675345321897956130543342791052201668071667196532222359052165434286461810104704520438462531045545037235489363063537877032000863659129343013400846859742120839031))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805823146178681500734847884316515288627956634265847108957876854308944328890926013998173031428715349161729298696118299831447463971214696594300403481258142546387256959302899088617973309537455625487642501544074546039)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517730836057111357834926665751575729342773503460267880451335472261490481320524674926290398714417710967)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705671415984537933711634852199299935458036391319271275726634689266556264663221885477383883918783175759210235932925789772214772913944770876027552929459746020329335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517739379874884738989849136317219883506195748429632978250684719269059771051332896532816775177315616631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117203554418307525315133424379358705675346160704299403929696981932061480143949952046746657587517739379874884738989849136317219883506195748429632978250684719269059771051332896532816775177315616631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560626045444991286997503413253065367145811183104074229928121965848002340593161644312340155801269732484538824665624482126638969487266039533691717496467317464540900328123467639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 268290719507060292128697916970449406278891201727444426066377935566271098889197066825709348552782250553948482880829433876478582285131607847719719457839109761471651955065290814513338496649151132045112434632237844599))) (.split 19 (pinCover (nat_lit 17531431472369089288094139211359583479634547720356141729958603116323295849041437994952736518764763439412185765178339206780971276927206665357386115171020499785341442728698707512992983668936673710513643927837494132966430412387546024669712281547990043591215178285506455789785559176122307337871965622787706231)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 268290719507060292128697916970449406278891201727444426066377935566271098889197021398982247500881794936105093426581807699752648596596557024591954064836639680533582663673515602347961280359617655102126259761117726839)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268290719507060292128697916970449406278891201727444426066377935566271098887703415376638047772525905119734586082586940515867074648251603928065088705285743780819461404887751871677381454253728594613335857509541415031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268290719507060292128697916970449406278891067958166915009087973691793489953447394247025153010671129125448606205854240336014973576092919323986685585635847928850055781165740299132212137811438641809628449965780043895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268290719507060292128697612802592783915243260963587003251064185473521183914371544353635837051274817919972928959160936643093099710941512299963489997282827309220491747936665534294226484271409600198806905294427326583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268299770154938755187049480579637812921891240952126285445973319922922082372100033733203111409507402960408619373813412567996671684550284100019332046222601392683309866786940471032001135948021096879029142378790324343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268289435313789236412950938530891434903789796402714197425565303626175600904871411613649065469538796040407866918748693822237554172520860660496769600651384654466214510795174697893132530489539509026396823903420876919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436911396157510630596011245875760394115155641874941646167947507809534731338547965516229264960777240385387344515713708109398041521892868832669733165708760756740793741015908113188023729785340007929086757631732274030634842719467058290393331602644077175))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805824440405018666780289658646371754449364275022858616006608353953820359351327710446396712004117745131727788196400091400914852750587883391964525425605400619842613820997794125901390399335904565701304063779482372983)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381520376695486048502020624187696374471325188314065103924643677091386697692507486428244648852820764566589544046135849050565587927445486327905098367687630083422857511159531666737015)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623160982953260933566895921103747161246802524372014122135503820396917774484275435021899406316869328791792121129087163795747076068260235549288971027891417437864266475435531536924599497977863813649225499096221768117254588455455885687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115155641874941646167947507809534731338549899671971986000720264182110101003520303031523504947612411638398609048091986733027487880962561663306388732327543274399597890056355110486859030454520917547115701917749152375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115155641874941646167947507809534731338549899671971986000720264182110101003520303031523504947612569248828302230769236736866012292064715109577773059759203446892271608398443546444101754811993465108393239758572161655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664257415391718466867140028232674406507093947372453170559590159474523970910141064547252421428515258916198414858462519984103355511779392508318924495879968417603248376006214316411756491694015672520806898746635913847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144083821973612844159798259334294816591599861993683449433143115199558704088363602931820971086005431188129138196986094757363505273742231929870450993970155170766919457846821918579153197077039984411575216357050999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436966021365246586472229982189171374636809907348885118573837431290682155787770710303707718581909227671991532844344552404161859878299201546373993278695945195450014909473160381663158174591353450619011715461508784251744693731002324958427147766290647671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 921103 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 1969679 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 270405135 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 272502287 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 406720015 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 473828879 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYNNYYNYPNNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 507383311 sub_105NNYYYNNYYNYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYNNYYNYPNNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 515771919 sub_105NNYYYNNYYNYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYNNYYNYPNNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 519966223 sub_105NNYYYNNYYNYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNYYYNNYYNYPNNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 520031759 sub_105NNYYYNNYYNYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYNNYYNYPNNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536808975 sub_105NNYYYNNYYNYPNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNNN : AttachEnum :=
  (.split 15 sub_105NNYYYNNYYNYPNNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536841743 sub_105NNYYYNNYYNYPNNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNNN : AttachEnum :=
  (.split 14 sub_105NNYYYNNYYNYPNNNNNNNY sub_105NNYYYNNYYNYPNNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536858127 sub_105NNYYYNNYYNYPNNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNNN : AttachEnum :=
  (.split 13 sub_105NNYYYNNYYNYPNNNNNNY sub_105NNYYYNNYYNYPNNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536866319 sub_105NNYYYNNYYNYPNNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNNN : AttachEnum :=
  (.split 12 sub_105NNYYYNNYYNYPNNNNNY sub_105NNYYYNNYYNYPNNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870415 sub_105NNYYYNNYYNYPNNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNNN : AttachEnum :=
  (.split 8 sub_105NNYYYNNYYNYPNNNNY sub_105NNYYYNNYYNYPNNNNN)

private theorem sub_105NNYYYNNYYNYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870671 sub_105NNYYYNNYYNYPNNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNNN_ok_lit sub_105NNYYYNNYYNYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNNN : AttachEnum :=
  (.split 4 sub_105NNYYYNNYYNYPNNNY sub_105NNYYYNNYYNYPNNNN)

private theorem sub_105NNYYYNNYYNYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870687 sub_105NNYYYNNYYNYPNNN = true := by
  unfold sub_105NNYYYNNYYNYPNNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNNN_ok_lit sub_105NNYYYNNYYNYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPNN : AttachEnum :=
  (.split 5 sub_105NNYYYNNYYNYPNNY sub_105NNYYYNNYYNYPNNN)

private theorem sub_105NNYYYNNYYNYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870719 sub_105NNYYYNNYYNYPNN = true := by
  unfold sub_105NNYYYNNYYNYPNN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNNN_ok_lit sub_105NNYYYNNYYNYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYPN : AttachEnum :=
  (.split 7 sub_105NNYYYNNYYNYPNY sub_105NNYYYNNYYNYPNN)

private theorem sub_105NNYYYNNYYNYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870847 sub_105NNYYYNNYYNYPN = true := by
  unfold sub_105NNYYYNNYYNYPN
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPNN_ok_lit sub_105NNYYYNNYYNYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNYP : AttachEnum :=
  (.split 6 sub_105NNYYYNNYYNYPY sub_105NNYYYNNYYNYPN)

private theorem sub_105NNYYYNNYYNYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYYNYTrie [658957] 8 8 0 0 536870911 sub_105NNYYYNNYYNYP = true := by
  unfold sub_105NNYYYNNYYNYP
  exact sub_105NNYYYNNYYNYJoin sub_105NNYYYNNYYNYPN_ok_lit sub_105NNYYYNNYYNYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYYNY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYNNYYNYTrie) [] sub_105NNYYYNNYYNYP))

private theorem sub_105NNYYYNNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658957 8 0 sub_105NNYYYNNYYNY = true := by
  exact sub_105NNYYYNNYYNYPin sub_105NNYYYNNYYNYP sub_105NNYYYNNYYNYP_ok_lit

private noncomputable def sub_105NNYYYNNYYNN : AttachEnum :=
  (.skipNonCanon false 27)

private theorem sub_105NNYYYNNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658956 7 0 sub_105NNYYYNNYYNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYYN : AttachEnum :=
  (.split 0 sub_105NNYYYNNYYNY sub_105NNYYYNNYYNN)

private theorem sub_105NNYYYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658956 7 1 sub_105NNYYYNNYYN = true := by
  unfold sub_105NNYYYNNYYN
  exact joinPieces sub_105NNYYYNNYYNN_ok_lit sub_105NNYYYNNYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYY : AttachEnum :=
  (.split 1 sub_105NNYYYNNYYY sub_105NNYYYNNYYN)

private theorem sub_105NNYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658956 7 3 sub_105NNYYYNNYY = true := by
  unfold sub_105NNYYYNNYY
  exact joinPieces sub_105NNYYYNNYYN_ok_lit sub_105NNYYYNNYYY_ok_lit (by rfl)

private def sub_105NNYYYNNYNYYTrie : Trie := ⟨16442549121899183288027229100998143416511516461319257336405791790693642484097264592411471217664558089226168345935087615644875783152647430457133943643107291123295612773082799641791023014355159457648972969017717274902235477030035980420014002534769310898266768877998890927637476002595846181904781385499072843016682728501013894494169368725589874376957254140359601960772557001327522829123078714949752006840605650642325857225106011338224763678579021095160265772774398252051846921677955135055791957115245805680803729714796316421199613787357799387393774064⟩

private theorem sub_105NNYYYNNYNYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658955 8 0 (.pin (.branch (some sub_105NNYYYNNYNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYNNYNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYNNYNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYNNYNYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,33587200),(1,16846848)]))

private theorem sub_105NNYYYNNYNYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 16384 1 58830848 sub_105NNYYYNNYNYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,532480),(1,33554434),(1,67108864),(1,134217728)]))

private theorem sub_105NNYYYNNYNYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 4096 1 235415554 sub_105NNYYYNNYNYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 8192 1 117475329 sub_105NNYYYNNYNYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 32768 1 29556737 sub_105NNYYYNNYNYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 65536 1 281149960 sub_105NNYYYNNYNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777232),(1,33554560),(1,4194376),(1,67108864)]))

private theorem sub_105NNYYYNNYNYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 32 1 121635032 sub_105NNYYYNNYNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554434),(1,142606344),(1,67240000)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 16 1 243400778 sub_105NNYYYNNYNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8912896),(1,16777472),(1,35651712)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 64 1 61342080 sub_105NNYYYNNYNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777728),(1,4456448),(1,9437184),(1,256)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 128 1 30671616 sub_105NNYYYNNYNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 256 1 15335936 sub_105NNYYYNNYNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 16777216 1 113377288 sub_105NNYYYNNYNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 4194304 1 279970305 sub_105NNYYYNNYNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 33554432 1 210241544 sub_105NNYYYNNYNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 8388608 1 2229763 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,524288),(1,1048576),(1,134218752),(1,268435968)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 2097152 1 404227587 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524288),(1,134218752),(1,262144),(1,1048584),(1,268435456)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 67108864 1 404491272 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,2048),(1,524288),(1,1179648),(1,268435456)]))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 134217728 1 270141443 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 270529714541226285383091153325183613202615604434371238684865295931173627980797367137318545516051386857370216553500008247155019014629780349357802601428995007709844439171433377563878474051874540712476441841360963703))) (.split 20 (pinCover (nat_lit 1665623489369991516112710486759366996482777011902180235647326798998158504510261351587383861650087721327213398016259245883190614024252842822376887452096139948997834584145415416252793230717784729446513975904589559547994090809068547853739689998242024055)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 25491827277611089035871619823846059108634879127427809443450041455922407818216760686128605042818359705744820432612123922058586503833914509566570306926836712823)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 616218396311873091615852290998237633829075220502374457086359407685085869352514772646662535860616686557679255196878527190750789119405208526228178909754175133220522429805169719203171739549328614459834288826602781255073584021144340855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512155157447423532704175538545380708350088458789335502737162886921437577011964083589956751893507525456056209121598467792329855282319007947271067955111627190437495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 269214680565834388669083825745939824370953775672375123011656316723801505699224060530606486580654811434374131176106904212378560133050493513279063078906977760189920303952736271021359212242986979442042694565962713207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158851298508231308087894744889797754847154537157713192057370532786036117884690194073494058282951676592909291439991975143613512657114998371610553441082069747319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9513320224967024365888245038080809026223095755043982679945318949538101581245053320555942691439990078575749777185728205066410723427350479991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 268435456 1 1838087 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50950426927756333953082193924780899132760994616268262046433487710254319409085148974718205761811396316902291530722317424588174025208220901672174759744349696204585216281193743991))) (.split 19 (pinCover (nat_lit 1415877492199166827486520806132590000526978837762796335290831310023964196667437421643458470969347504325490233731281384556877331783911453890083077254649225181877552198418592595695658034180992080033236817038460764520850554935103114940888930442850404983)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50090462161526151336892535564782944067205110284232040313118191481319269861312170803240383572620817207739732910385097346535613532479917428277202025788097396227995277955039299191)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400992060504858958834180395231004014661228416689585860110676732244566515369648798124413503035892383782797827020142632335314408791144366981964626262218815324032954798517341488482167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 623135766903373506166575609339262520515202940952081465676084511516430465936597888741157864651317011190973990784257046209415807061078604678645710772026744178162333495329243631176026764936665322049406765886488775374161762154391341431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689492942300071419060894457129365509942229919473990982277248319420286064137924218305896760274549064271070276167704823687997623675829352115450981021979791265686005774365294656030583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640225396783097085239997613711041809964498078444596549844004659532197300875002897307204755158382770184863375065637622711927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640225879471808868878105319687097670313567805493245950699576434925860188745520397516537591520389821390159120105019871921783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 1048576 1 790023 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768225857209082228146118421345824866045127994376230636946147723123449043934195844385655)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559568910685320264944846239599086300643909757709293589866280416512875139389944263083492934935666673169195534880275109975227195707938915433015915171043380222887135510772243826551))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107978710365850441134892883556737091401718195721556207281275430762618927188063433481392320302381276938254614270970787164685367037260750826712787200132643242988672758977998903830843488444682931258745717186234420087)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559568910685320264944846239599086300643909757709293589866280427272431763087997241338889993532012386299490548067677965956713077702284570076480287452990842646905237132406376433527))) (.split 19 (pinCover (nat_lit 1426368891096779227216854133764341816337882872043554192972840154825646701495764385885118428016935769567805422626719736526342034622933809645836578342369149204265996986875800330410738582913319010958477573210245935939502302389353302898298659296462768759)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551468112238326323024263301587083489338403293352533047705892740556608622315764248579434719759830389398097072539938391927)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559568910685320264944846239599086300643909757709293589866280427272431763087997237001209289237547067953999309204770129610973354867185188059045635755761020434878585505122635286391))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850638988049094370240646664828800768135021198861091092909910476619756714485498063614007697646190158551851648579311808110740609855156333852914891363064201076502131611515075382768123545606404705143)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551477055786746433793467586990455804460701353709994509862185849215244950958342836595380723031131244944895002857543108471)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551487815343370131565328110845952931111718350803734086499129155273936976172904408610887220234911713978880219743949752183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559568910685320264944846246145967412389803609487077194632832113027499810314692099382300222746987991004481890334062000403819423747135052793396314483358010073897760464193232897911))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870700957293225224374090566783671413260053049301118578007631104522777626991720660397780386733300070221696483603308678460817845154607008631)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551477055786746433793471924671160098926049342428390974299317017500454171427042718507822033473724971755358785026919565175)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551487815343370131846454386205287781961336954570651851415300039211922394720457348185471305098816388340343167144286029687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568910685320264944846356838462043849301495522961158900551487815343370131846458723885992076426684943289048315852431207497131614114436942788033283913191154787632007720125663095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436853251905157722378212487450864972981323093923169396194049939891080596716591621614548947817357676769900085308291487292099301002491259881016546411981668545942359040790504245067083139641481183405650402468070372178593841098193844127255653189300587127))) (.split 19 (pinCover (nat_lit 3288974621730968018200971519617802646536504679146159782667170996765562577873510567071735792141612246859123313127474412651907316158144103607206903618708788425286096646456561541409559917552880063121347821891753452411621890377357969482025997034556400872585321515964173175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560505252820032685960649889067734277617617186225863687086779861087437937961496599565560411735747076123651389861312374618176856847892349969491044178000014937078615927080159095)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560505252820032685960649889067734277617617186225863687086790620644061636014479061099688094771038823278612479798801583409014009268674817184674828910348033195895837150317447031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560505252820032685960649889067734277617617186225863687086790620644061636014483398780392389236382676984308731414426564614854300610006861559581626245685158332526780213823080311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560505252820032685960649889067734277619799832166490045302012038782349024930522945692231448792020733903238194746534681064630296432488741022321635096070811012263977851940833143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242722750754181984045149913023686971556936735395519589267111425957198693411668442978701246971856407958636396137711524202539427157645549508351667083547297354518445073386946408744676671689685600907128053783660663))) (.split 19 (pinCover (nat_lit 40520469466904835467819762958976451577823232433299226152543518622639218316852611828001660525425285331014728377305628098493485129371074064501045760189535596642206151089452635306965643970486361891214919601143082815013994234784934442000204858299433169515820164546732612327855333561070402735206559890813015820939799954155638391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045149913023686971557178265305197987424707214995262183478090722646376424955001876734576985799588030583492818742524150737024792008137135954628146870451999425085563886751598379460239483661781111)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045149913023686971557178265305197987424707214995262183478521667010564092129097893850011686352792369056064710188027487467855768843492569189881627818678737311008342220235884789259094820153002103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045149913023686971557178265305197987424707214995262183478521667010564092129097893850011686352792369056064710188027487467855768843492569189881627818678737311008342220235884789259094820153002103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984044837178973516459089469835769179893896935550567544507082141834301991694513051824049486867471458602052662868150825985528057932777578559275859063493315239544375517692383616909731728938631235703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436853251905157722381247895575380225812743977228535238469975302421776399524620047190805087566472829354015764540295352682275189151254501510586038599356947852831597384134402835887812544727246636869968201528435933328951754154098472885912543430338218615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559569154102239948802058749159408368688206055795823016908932259698353834801336814046921167746190843988815812003696699724818147953931135027979506486416125743175124742610921523063))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706708821747900768104471927714414938520159043849064728745757001543203446713044590167608570720063327095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7602465560806139327943517676369623752500379556654912289798972697417121954882707504358707337587038200558577752424131677593088761779970250098542008040956935167790038642789936538690622599074975683422393896865439560046447786658294604672044194949747197237765067938991381255367229204036914295)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186027094236461996139794643895915787434033807316992646367022299684690338524099484610230777348831119223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186031431917166290605142632614312251871164975602201865761001894287252317338474251057519617924670752631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186031431917166290605142632614312251871164975602201865761001894287252317338474251057519617924670752631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568275017944022276617027871625426635239724429233999863445651456107454598374567313675044595502199563516003943373785004440321196953689412130549835533146102799861623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045149913023686971557178265305197987424707214995262183478521667010564092129097893850011686352792369056064710188027490634094027048273155189248371409649982453872985714615326031773545845947959415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 623159479583781987329883417165722652275266868429131009223043090074164887771762847824288349883023591377965679547303078863738326014440923318297376907491919800346183557771760425652603667118692053813293026392639893377800700931941140855))) (.split 19 (pinCover (nat_lit 3289100699965584232814808240970027565597625638911873766198924185371252326061651209829957439924462074639413316268599036682038683281327025207032732096885891633480251969674546048243651763640226120693582749529293183255386312086825548291938065689969996520822436423456000887)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514616490289836712528209464191341186597562281528502492941972143624596826249490317587890581521654087460072961249258799868059804937913972433978215370364881527)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514559282674290902611331675466365577971697262953722246994535914616440000176568690318567135218296120108464321713447758774035588650900176647539389703646153335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514616490289836712528254890918442238498017899371891947189598320350530514784303766932719476323505847878874442429934808564872458071166561329748168325723130487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514616490289836712528254890918442238498175509801585129866848324189054925886457213204103803755166020371548160772023244522115182428639108891025706166546139767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337181769005243331746664245847305684323213656965862121727589533936263302857455514616490289836712528254890918442238498017899371891947189598320350530514784301686293615993298119330587737567569090570119835497342281477326285526136674912887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270241438557483126268298171473465715587501397792930250586941671531195232591243007115304423346514321085393869743309774688399998208558846947697479855070123168800878477406821524487683106874383097513438225154742225015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436966021365246586472229982189171374636787353222175286570036390096956670449339265420137489903559338571821951028084037538290104915166570403252667649610922900537076975213526040055276458894425666300076852085122877877761638562157036534323675504479111799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 921103 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 1969679 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 270405135 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 404622863 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 471731727 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 473828879 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYNNYNYYPNNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 482217487 sub_105NNYYYNNYNYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYNNYNYYPNNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 515771919 sub_105NNYYYNNYNYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYNNYNYYPNNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 519966223 sub_105NNYYYNNYNYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYNNYNYYPNNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743439 sub_105NNYYYNNYNYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNNN : AttachEnum :=
  (.split 8 sub_105NNYYYNNYNYYPNNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743695 sub_105NNYYYNNYNYYPNNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYYNNYNYYPNNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743823 sub_105NNYYYNNYNYYPNNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYYNNYNYYPNNNNNNNY sub_105NNYYYNNYNYYPNNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743887 sub_105NNYYYNNYNYYPNNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYNNYNYYPNNNNNNY sub_105NNYYYNNYNYYPNNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743903 sub_105NNYYYNNYNYYPNNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYYNNYNYYPNNNNNY sub_105NNYYYNNYNYYPNNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536743935 sub_105NNYYYNNYNYYPNNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNNN : AttachEnum :=
  (.split 16 sub_105NNYYYNNYNYYPNNNNY sub_105NNYYYNNYNYYPNNNNN)

private theorem sub_105NNYYYNNYNYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536809471 sub_105NNYYYNNYNYYPNNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNNN_ok_lit sub_105NNYYYNNYNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNNN : AttachEnum :=
  (.split 15 sub_105NNYYYNNYNYYPNNNY sub_105NNYYYNNYNYYPNNNN)

private theorem sub_105NNYYYNNYNYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536842239 sub_105NNYYYNNYNYYPNNN = true := by
  unfold sub_105NNYYYNNYNYYPNNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNNN_ok_lit sub_105NNYYYNNYNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPNN : AttachEnum :=
  (.split 13 sub_105NNYYYNNYNYYPNNY sub_105NNYYYNNYNYYPNNN)

private theorem sub_105NNYYYNNYNYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536850431 sub_105NNYYYNNYNYYPNN = true := by
  unfold sub_105NNYYYNNYNYYPNN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNNN_ok_lit sub_105NNYYYNNYNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYPN : AttachEnum :=
  (.split 12 sub_105NNYYYNNYNYYPNY sub_105NNYYYNNYNYYPNN)

private theorem sub_105NNYYYNNYNYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536854527 sub_105NNYYYNNYNYYPN = true := by
  unfold sub_105NNYYYNNYNYYPN
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPNN_ok_lit sub_105NNYYYNNYNYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYYP : AttachEnum :=
  (.split 14 sub_105NNYYYNNYNYYPY sub_105NNYYYNNYNYYPN)

private theorem sub_105NNYYYNNYNYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNYNYYTrie [658955] 8 8 0 0 536870911 sub_105NNYYYNNYNYYP = true := by
  unfold sub_105NNYYYNNYNYYP
  exact sub_105NNYYYNNYNYYJoin sub_105NNYYYNNYNYYPN_ok_lit sub_105NNYYYNNYNYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYNNYNYYTrie) [] sub_105NNYYYNNYNYYP))

private theorem sub_105NNYYYNNYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658955 8 0 sub_105NNYYYNNYNYY = true := by
  exact sub_105NNYYYNNYNYYPin sub_105NNYYYNNYNYYP sub_105NNYYYNNYNYYP_ok_lit

private noncomputable def sub_105NNYYYNNYNYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYNNYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658954 7 0 sub_105NNYYYNNYNYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYNY : AttachEnum :=
  (.split 0 sub_105NNYYYNNYNYY sub_105NNYYYNNYNYN)

private theorem sub_105NNYYYNNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658954 7 1 sub_105NNYYYNNYNY = true := by
  unfold sub_105NNYYYNNYNY
  exact joinPieces sub_105NNYYYNNYNYN_ok_lit sub_105NNYYYNNYNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNYNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_105NNYYYNNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658952 6 1 sub_105NNYYYNNYNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNYN : AttachEnum :=
  (.split 1 sub_105NNYYYNNYNY sub_105NNYYYNNYNN)

private theorem sub_105NNYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658952 6 3 sub_105NNYYYNNYN = true := by
  unfold sub_105NNYYYNNYN
  exact joinPieces sub_105NNYYYNNYNN_ok_lit sub_105NNYYYNNYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNY : AttachEnum :=
  (.split 2 sub_105NNYYYNNYY sub_105NNYYYNNYN)

private theorem sub_105NNYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658952 6 7 sub_105NNYYYNNY = true := by
  unfold sub_105NNYYYNNY
  exact joinPieces sub_105NNYYYNNYN_ok_lit sub_105NNYYYNNYY_ok_lit (by rfl)

private def sub_105NNYYYNNNYYYTrie : Trie := ⟨7059237503317205023799720940740576554722064725247327330679752333320433225168321812255474036031574479644552966844837548896050217024312718713409278246418575735776011690913181618673580650298203901659763791732557890444168725947045081316591507464340949512264759184231423815285562914705232624002288396214962459417816620260073499701833696498684034201820373413380847302350461832404109368142632401863573938432419823385270427688535923225477819007855235530023691151666036811362482504228681350319037070831097958782432541597212790852312482165984513011350565104⟩

private theorem sub_105NNYYYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658951 8 0 (.pin (.branch (some sub_105NNYYYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYYNNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,4210688),(1,16846848),(1,8396800),(1,131072)]))

private theorem sub_105NNYYYNNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 32768 1 29585408 sub_105NNYYYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,33554432),(1,532480),(1,67125252),(1,134217728)]))

private theorem sub_105NNYYYNNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 4096 1 235431940 sub_105NNYYYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNY : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,16844800),(1,33685504)]))

private theorem sub_105NNYYYNNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 16384 1 58927104 sub_105NNYYYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16844800),(1,33554434),(1,67109888)]))

private theorem sub_105NNYYYNNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 8192 1 117509122 sub_105NNYYYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 65536 1 13238785 sub_105NNYYYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,134348832),(1,16777224),(1,33554560),(1,67108932)]))

private theorem sub_105NNYYYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 16 1 251789548 sub_105NNYYYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,67108932),(1,8388616),(1,33554560),(1,16777472)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 32 1 125829580 sub_105NNYYYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,4194312),(1,8388608),(1,33554560),(1,16777728),(1,256)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 64 1 62915464 sub_105NNYYYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2097152),(1,4194304),(1,16777472),(1,512),(1,8912896)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 128 1 31982336 sub_105NNYYYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,142606336),(1,35782656),(1,71303168)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 16777216 1 249692160 sub_105NNYYYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554433),(1,512),(1,8912896),(1,1048576),(1,2097152),(1,268435712)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 4194304 1 314049281 sub_105NNYYYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,524288),(1,67108868),(1,268435464),(1,134217728)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 33554432 1 478677004 sub_105NNYYYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,8390656),(1,524288),(1,1048584),(1,134217728),(1,268435456)]))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 67108864 1 412616713 sub_105NNYYYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 17 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 20 (pinCover (nat_lit 309930006923081697506084301194436463526748554675141505926301543002607968471494549891926956002182567839519613634708442469335025545723933149804759133098881177256047767002204042059522773386786272529536764763217922167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 20 (.split 21 (pinCover (nat_lit 50129452317529845859261393149666424907914425231448261908705779514031105491834122133542835668504576887940541971739374299796410942654627954087309134166570723823762499128349754999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 8388608 1 3278595 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 1426368891096779227326418214645390839404670724464667333884844761810712768828601122270542763700721824572905873373779049955669593997689512567565816914327153598174305852454774483144100575250856126627124567616721803271190193013369468708115329269470595703)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436856770949774674719792509562349413593501436599394835739658874056747249713684344890359369909209844623727351160953240104275208471804504464918711102948905423340784369779832823917314208548690217772019387722038554083803658754813578300087286951700400759))) (.split 19 (pinCover (nat_lit 3288982736095397128839238038897735469041751799433042083943736675231043090389804265511496329143364500768956533185654813831721282333817080793040442251262521243329497883404448311572191222587204128131633854291270295142122808441386598597206083424815510093792975384554244983)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1429864851047777709714295953481469134603175458983083229499666440290050355012249808119867257307011674828675769460703067729345840337704494882601664288056791143014379411055472886480442115226955720298706132202099829405018517626956294399082510603361978999))) (.split 19 (pinCover (nat_lit 1426368891096779227216854133764341816337882872043554192972840154825646701495764385885118428016935769567805422626719736526342034622933809645836578342369149204265996986875802211579875840718228255613659804198561411524917241448360490804907600353908755063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973940626882133957934187701559215799596475948326633292355087966588185653933771402001484630185316644193565353664644983)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556638298111270726480273284821123199103784598607189581782191717313406245186358637871797310111159529867363682778506852320561712552428042986956584916855846951955391393681695600176954130864761539248536058353101904091206390346090871))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850638988049094370240646664828800768135021198861091092909910476619756714485498063614007697646190153754224517116330179612466461771193798189151712832039459053849560231135245368064122083526350736247)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764810368399379424359014007285980249761680994755362240111037161551857695929901872276957595634647392446128698304238986825789572560330691671518828455224444146034550829271749822327)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556638298111270726480273284821123199103784598607189572718060423800621483349220358180419826419905851115074588145813324004582973172766922184466824196330536122975813371604306725424042883916524611096068568622004002101107624741374327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559569152215229943343003003128662202493516271831249245405706598998866887069554875133740673395713807962164180235875775734817249858120502135384354749992845263952794724329627780983))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870700957293225224374090566783671413260048251673987115026002606248629543029184996634601855708558047569125103223478663756816383074553039735)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776395547438384806534832010255472062327448565894764557305719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115200922761648446014370031165989064246655592012431664776826512803703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764810368399379424359014007285980249761680994755362240111037161551857695930181763000819922647593312875702536588612898867847670109779036593188691772205000309179944066112080119671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559569152215229943343002941790848454673529009871755285536567541180083342598591958746957349290373681405491323614756016223260460877530013611456982897375895418527032199133627877239))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706704024120769305244228710808080062155885682061687514103252353578065565767893108745042472115790416759)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045115103833051739091860251448188803880355455178840103780016410814143785863480597227649081373404234619876203327901605440194645652421768502289678674827261260274324762242873366377369475201697911)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115200922761648446014370031165989064246655592012431664776826512803703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764810368399379424359014007285980249761680994755362240111037161551857695930181763000819922647714557352925580434114722859635616250634876611561922515993937815644359222866771773303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709234475326442725171738183393863579651217966392224882146921046422100837539747470844014059051300226935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559568789948035545147726281349644205555631879180289394533659920283255614540089640975958592314866323794688017301022455153298190899869474187835148952886302272321446430075255981943))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870337532385738032687186185722899042706704024120769305244223124348626316305631181681650525125658965859620810910856464855636676279559785335)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568789948035545147726453379952584835117027175667318670518342130326095130153929905112853772163750558189353670214797206813314449701860498928621065839505825132385921542416041847)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568789948035545147726453379952584835117027175667318670518352889882718828206912366646981455199038170331614547317616192066213025687085130085675057023035510115484803604371539831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984044279772555381202242505049620178131239840235906927585849665981277466757503249891023659335295147591981695324667004400390606264051102812905097693151601130873401826557684763017883025317219600503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559568789948035545147726453379952584835117027175667318670518352889882718828206916704327685749664386159050011011767911396809991893463975010518711647907190968527834085829158963063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569167311309987015449134442175057477683243805992219831644745423150406554523610128052231248638973777157452957410794040072040751059567829343312675929561712552058530038264432503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3272986423621780130636196333824474442168046026769473561087729396682228447825879690120882942861603881771891584537829235228474765045317917665656881033522767406052335375171867544463740771883514687827448334802667838903451388343996567047602119485501600732191868370900290423))) (.split 19 (pinCover (nat_lit 17658593333141691847864484009101590602240354431635455798896761237630954075149125872078844211310510701268407259653182128532527489250867020980073469593822985570428857687945392615720111203652957882963329513407941181882899043164578997564367905801233251154752091736022602038576401460266372600051557495355739511)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805884189109279549584172822530229366971311063892262940812124951199595000140237816195735260231648209742078944884346483210294073279223967058551)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17658598565197146486960363581405570556438748353383646330906586743193275040102255313967442991483086220204919475559830882946045388717329736038712491931508304521792519494567069327699753448387031134389620530281817251031715375006982474149577828219854841633983992525586142454064902251099185383023739008838798711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381520374519770883228090321038645719792124743764692992941558847931953333846636299943219088309125720366939280384798059089901428486281262779880062611106908913050226027474060733122423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623160982953260933566884353017713017593319462001461443225640031932210521008327583251325065629514786900633251130881738043420363886491098389623009540359224014569291390489891180389310389627003840062247627649913531716365188459264018807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623160982953260933566884363050779127923014814821813685621241743231382531561116005168648657527695657128375546344372572853036406887869019415105710161665465761990924010208872325630503843171021720617978463159651294927545221075734432119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623132805755296963080665791981512907936731571600232351681661292412429077066782905632027101846614253460881869697246339136153654480101306643044085837685509922144550064929810514004497827657749386733224863467357008610011681223391381879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 8 1 921095 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 11 (.split 0 (.split 1 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117199133651096850791292285172557901704906440156796305514943142031871577997969798976119264093586957805498852660946841848490702947187484330672651365827073678323363710171329950965478261052201240439))) (.split 28 (pinCover (nat_lit 3316693869135130097616960650646666681574268772949579873263600071165609100552286781689671827128375856861581558977343392594512713067011102802438892966524116814081436184564246833662929364003679054637183036418365410849232179017743550271211652329739575721481095232883133303)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 623800785052041720418257295693266466394844147845203952304108167409413392922095193923235930425747089569723729473802679214055824426823867849308631374053201825933131984969374290103658343858200766505006532515049180531488710654683122039)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674128208031341582778266057033451698079037014541922420291344043265768010941124503533854306108823817167479029573806093455389994451389847068106669045134007678162462613186629836844269536168240669844223854673665194090355319027588703586935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858802827840504244950285083554994493687618489790131962695662550618130093459494874963319826798655563982180430086674611504036543713971422400354888472734276360799310354438406848587539353303058295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665568864995744644664126254737992264451925156945867863573375229257960393685149310342203375213003782799957672663913910408775085372244865168490510299500594492999880670835885887988246233539272432001973782746241815719592354617879212613514075289229331063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 267242881602154983569718056010389983945674513057581576152860985780061219448200474333304486947574609455482845702642027268885126830108734184840711167419874916563669704009789779599556605940968723893785158026037102711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 10 (.split 18 (.split 19 (.split 20 (.split 21 (.split 28 .skipTie (pinCover (nat_lit 308583780621107525093124457530777474246244873419750305581579363306107944024926958623752419010139596424719812911576926676140249074277741948851204686984020881779691661618252989041447540651120099111274552431168850039))) (.split 28 (pinCover (nat_lit 313268319996648070174600195663008912641703146959261533110318553896465287790194419684960883624516769922832975717261013345653960388908180173267534051743305257605087038236773335571605971366604684595327350681841436791)) (.done 7 .triv))) (.split 21 (.split 28 (pinCover (nat_lit 313268319996648070156314306644356347546889280003048367277453648090438141242525550580529070225573460152667300106396036558889604085269807892373114569676853528562640677734986022907909079670870816404429887410063673463)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 312528894307038248541152959340716503953168031513260074368521331983063273594295931786196758968159092410707214319590353510034411062009874253115187171236997757468250815131510497185636581806589995794261164805694490743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 1662070993838209122350702351902143823453092430805469764793417265892915469228336089167854178749763317049834751310227642212761578321154666292798863772434066908959516005533841150902107396515138907700760156923149138112774923117232552168226302248531069559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 135537802468873387150069836823662118762234920760719395276036737454705824836873136528676668857098248109158980909069802246092374927371478565437756128019231399812438632615865021847288458618636207991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 722347565672389401333292182886700528680274756438844526075111248027277766261822042285735523732312285230833205186893444381638123290848330840206208832688542179872163287483835236445037454571032454719766971050309272185257194437711628663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 10 (.split 18 (.split 19 (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 21577584493255480855447636624817455111341369522375580682952287703310294326532476411733426755035319601898793853875090433333836915426133291594009859838131635575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 134217728 1 272370691 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 8 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 135542448812580555174652406018431683177717611810682270525613230644021256375763417846865561634828428959279677336991131820682045230438712408123715852738705098045148766367544692814098916714259679095))) (.split 20 (pinCover (nat_lit 722181738849747867139013213666724339287663222424888150622350700493218600144611790506199279479058635125684509354980440912336362099469334331875515859611067273211676901256685961656594499061008543892945847577327605507442129646266157431)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 17487147357545563979393266193459073227428197930419404779440969772774015487202277099334740703436085609899900360394292222339530694977923449717012196039071661144328482411291916547681543753747977614333375979748893858197877694602002382314358072553340708906240733113478643069122809683226267510024531869851585911)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 615553654015359376199654145500684956933108540127393922999666319440552811218073821105998305761149687202330621769240402489654161944026445738379284429901918951559261885922346316566972474855941477730042957296772313080283135739827915127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 621618177813431171961888447138005300794759232480842924726360564197327280515660353643659289158855995870373727581833101105826193135322778294273673054431898394809474860495163002212073055240198819894975151990298274459609069326455867767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266974462319849880883620430209683561959398470487738338315841229184765090132993371116515316757898965233893532771559209301524851285448625757591000741335789666786589022103825376254358466386928727879835085366037645431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620102046863913223021330592686613344703148606764756513837678475257689707752208730967090474587299989020766515260729318317798609454300144135116858159960985841916046650919539920670283318773581139472672208241628396883195513478169758071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3321219176375381113022757287042617139678230783911487384895527265265828108291658006982388415274956734789377607248152661862597532909629192565569584171380267011172394684100092345587279221904026132010948708099675644284624609861795618598196898584170272362741919931631209335))) (.split 28 (pinCover (nat_lit 270530356176130099607695976995872264217380809135214036163835195827286165459657038154793980956000304685428372903415817638864571773936480366604727418498843484545602774305376591463535920927249450632503008775069763703)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665620084528208791428473741091375879207906319209613333408658060669859668825317460636662282533558218734457707141493023725281572778699124680017357014893959800307213128127930777089507195212673824454067671966695523918617708347821343313205130135075293815)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270530356176130099605410392551375630262991621854166116000404520327526615904835510145955579875506843368767263113603588755699064355323800026303115354375741611140916516611600766589787841998906702466721571386698500215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 268557164833477288686380977722487455259716743578183439282403767063025948839123624676404202163792123635507343357709308814188580694682209851125253383474483894253433422959024515628850085806204935731100035180657641591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722181738849747867142279610819744984010868783818339253359813024500059010414137011108499841023719413807612035761866857088667266032201819909826189651731514007282200227286952691817074862341696115753754871670523625136801732649534097783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3300562395412616454450253937939796721564920317469525102089488957499274220369687343555784867116317271438928545638460641035199741962856151491140529205176125628873351133456399497551530742541836255989459819406017765116647168361379203837001464096257329549111087901203106679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1440841317995828903936988501749929186777993265023214493551298848317003719486571129280425851304716297861048674915515423742033258874779697300585762834767799966322396073131793831045697722218879742928295063857783456850827483803199526583410996511498635895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 2097152 1 270272259 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301611433291724563066532160114726734206603777975508519544674586338691982755337569180603278062688015151686323108573611311521598666170935444831164263693941139981327634988812937225797190866698279700788562758109340918963650753109700273921962452929305798724677263323303031))))) (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 3272844599299670705728270407088855115522026097320570309343625201015305738424879144386639421408477736639223586917689458619837895890536775220454539248777391491684283801622863665161297098971725204462213697956020648807112371635435673819086686724716278866548024916876790647)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301611433291724563070028120065725216705561728642153786708915337280228277803860177541072490842197808803006967480179553830381341792425959211736107598324575113876079231377065665832916885989898547107775252059546603232327842601423114893862812648656557661072942742391753847))) (.split 20 (pinCover (nat_lit 614037523065841427259086047132489358571280086374992516015421688398522630585807568900461756225811604415639448399739237576800658863213204950205672869801994649944676799634882915925920420976406194079717426288997038760837271022408894839)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160290133900163490374867296349908268239669266206883756407383996053190702385576483695980031192776146684129775454907861119119852123384412759993907169849758412835312007405226717337992045753081319197303)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7658230117444269600143013148772431228551031465910589232952329375612335385135981002592872613632823135134698564590469229339372711372032490009742226129001816070769557146453743645711483099974969160196086107411903784743509487006257817717053223046582819495447694584751954806515812822042545271))) (.split 20 (pinCover (nat_lit 623134308762949120902436748844400282749466802694111894609566258297515442820588976251369588115995587698331444987514600852483237237111407793292535173646216033343043149220251749529391894722795307877305428900265696751366182499098626423)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3280922218223294252539430917045910353651687405712450134772611991718980891593406843656883126049965003101268038956629752200512497835344718996809848702937640064893781152210087568522513003225410798866199788802182696505161011130156782047241188223572352468548753322575924087))) (.split 20 (pinCover (nat_lit 58903764321528083648932650168012135011855629173425268975468600601021016157017615979663507420702033170483987244714076139360526440252580688931244619381343541938978372300754323063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1415874129956262806728174673208245133079284157966326337007269762609117761164100292486247614272499455068096367866164805422820931779065165486968015095414919998825522225166742047409992122099164668822269780293102866346459782134430519175031290895692532343)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 618585915914395274034528735829180060785997683793603999318535370862424308921190796488861894005458944793845206654034713737662534885598400923037873455012797705578639647242741046792474095182078312481567819005199166580573729707275127159)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301611433291724563070028120065725216705561728642153786708916621473499333500425870208697095734164117841910681471559445792152624493235479620156939469142344047193433755067394958899480066597862000976211800816216835936229879734360107974457877842745705593022075308916345975))) (.split 20 (pinCover (nat_lit 115487622329089065660815673994495789437457309608105312340203604733417300764977484597318269522169746099523950981188368317338380645084451383368408905747057964239055354975784982364145094661476255607)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160269518232193823652567375206358333271381906406565884140627277168083311416986396122388653862664978892515304998616542062348202446409081718990934628206037346318926512095870276206011351032362751822455))) (.split 20 (pinCover (nat_lit 117483690099306066965524734273558409791028277666655327516322744130136137409709588199242095339064022188799079998140104017543560600486150353081507405113812080058338966756504601070141081659340228471)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620102046863913222974429794250814198413812566383670986304241217024673822875497302872716371443009981688853536833490988477260562150045933902787612661734091183890678555520151771440845072690690292478753152155659910455562641397699381623)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160290704174642239007226528680672123480458636584300814206393814902783966085158371690304407410550271801593375877549919120505482612406856820949579224952806679657460113873866636549392371223361831373431))) (.split 20 (pinCover (nat_lit 270241428524417015937462178040999101100967715734446450529812684132214712013576993868865650787191930307535665102302233021275004779421988630452705644392575778228069243931778037834218840614153525833641039211298621559)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120855546945069474370345345738701429724423633926554106755185265205026041390533039831023319503235713355778634707323115453077620881517206251524347076645137263698919409960526364267886458017390122334151789159653020600695)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58903764321528083648932650168012135011855584866450571561800843023221929096621004695191427298258399046395453210446154075576834303996993014381589331532043682406042774037087848055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 618585915914395274034528735829180060785997683793603999318535370862424308921190796488861894005459351116799618488942592084530346681703629332928137919421825103138260659452371470811813842966401698182222637159781446479151094245735598455)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301611433291724563070028120065725216705561728642153786708916621473499333500426187225844040321041710104285997204194228242419243520417288133183042314812696834906444022555146992711841542558616480007793824636946624681683622658092714514851108445653341489160359462293736567))) (.split 20 (pinCover (nat_lit 115487622329089065660815673994495789437457309608105312340203604733417300764977484597318269522169741696136614234077837129945000055314418252207035180264638669117147041786487010750667459433970861943)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160269518232193823652567375343842605044372901137053142040223354030158339938875940790499981816144240370910540133597861747792814508810158348505534056730149528515937471079124672805577083098717921806967))) (.split 20 (pinCover (nat_lit 1436849889662253701613801850970301943932137998055661905439238223747770304630682650753264856868768252422550906867511174824594074549954116073362355209404237710807349132556157779394267658555492789657760041275861117763656839996854050084397225183695407735)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 17615728390408385717308863110992787402934714784955867172616898850974675289319291063968061503604430532988869335091471093762752404354849816287997558393566931450370386305200834401308499450938070198920136359026041142592565002852376985483116725401088806591087307274365278859402341822835820806729336308399410551)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160290704174642239007226528818156395253449631314788072105989891764858994607047916506478982479763996293487727519125391924769923017552506956928013127463629822643182003498729181429874688353577554479735))) (.split 20 (pinCover (nat_lit 1436849889662253701613801850970301943932137998055661905439238223747770304630682650753264856868287199951443981490294912814590608366136334688477869370528877126173117784623443480282274601974858039849805565125497808465307717459404580948380885205319223927)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120855546945069474370345345738701429724423633926554106755185265205026041390533046691678788582109186857817425179635184857495813113613453245713876503977861171275585429211705810809034074581183866725393530075970446887287)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58903764321528083648932650168012135011855584866450571561152619513660900331320060632087430265140350790601863200227437478084373184892574467706059778677439950570289243370338584183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 615553654015359376155385410133035267168923792564536636011181334437597070461237487179526877760954346177630413375442052666604314176089314794402950064731300071788306286076525162789906477901721896721561887525263711042343692299718429047))) (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820229820840940507013416662318572345414041079757054872395980248294997853095753976972849949593401869732511066752597417449209143721783744820283911232938915291793271)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268926394549025119223169697923152883517911619630360008394517326664599000539111683267929646581652740231548130930942448992538158832284415046355252301600984459671649308377746908146836816901238620440293314816333383799)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614037523065841427258428500358666733121606078931639475833832145356358029583700617703067458086849026022388453546520576724795206015058869038175227777401533270540230395146367043969484447203567871117113324907965872881351381388377524599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115536420879422804279872121847069047612082033637146086338470406644132503674419731905102708410579626163728561760343015303320053679040800115739342305276641839562269970630607084438255211661587711863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 263 4 1969664 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 1426362009809258254118444129919884091382489288374634452055787139959726523770321787650715560301443131631594006145466784283172732206670596141668372862445273382477355776893047644306321890561284776362633344944436890031384806397996717966317518575177894519)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301611433291724563070028120065725216705561728642153786708916621473499333500426187225844040321041710104285997204194228242419243520417288133183042314812686832895715823750052154582142343257768519195483916994297514844161123243988725059715431803722818196654433152008719479))) (.split 20 (pinCover (nat_lit 1415874129956262806618801915000821828782672360512789908198055640828777255893221646799074919602901920566527919313463766042827530621569456110143735899834027460617488442390828872785982647400179820987228929132373420038750512932632201668895728477217032823)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3272844599299670705728270407088855115522026097320570309343625201015305738424879144386639421408474013829319040615197245565254796502238237370154910624134038441941597013562542828802957649073960175173925967495826065868544750149242401934243353486239007370208491684288334711))) (.split 20 (pinCover (nat_lit 270898945512112964296605038448706980981525896023411763576243830074250239930029381084244056077768933330346992520409692292528194132887891016258250624352077274957897866522510027385753027427946742638811572070156339319)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325814920274118878413473938897253163955623703416167845777799967839490882561390774872169189038972995421311069269504222371369512817438677744170730500481817401820209796118122828865851175678288968878199)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419370089907261289125079559446756005126379301135406160290704174642239007226528818156395253449631314788072105989891764858994607048785251610252566521227401688517832117912107343923845119250363945269468147994106988226121297022324003474554389639364938359))) (.split 20 (pinCover (nat_lit 116628232483498780688669463984048098399030241832132824711260506324042559189307819683168021117336287564855938715965930667048164766830848893742270273382440665601768207657463950220382601344232720247)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120855546945069474370345345738701429724423633926554106755185265205026041390533046691678788582108542557878744980976556425010002539838755149928724533684414562589631335865503693960590049488402992583311139566895148632439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120855659466865621184127441704089242024683780787346902318473818643521815476605974945454753225517375088958551424641199034325613509614556169023880876617443330098784769727385705049380404297048011719159108297794364442999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3272844599299670705728270407088855115522026097320570309392476658303587934862589877248602821614467364352872415052678422505775335616425180974553937459413925885689897707697382308551037853313718127889351665359172694312604188933674737234803939248554626245582290640257485687))) (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820233806423947038534362872094549059082272497385733242261938675073193502443990078115137227957591494724801152827560356058446710146121386092925613344594447150155639)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614037523065841427259086047132489358591606393216656444992564436280370129941131020620228118405859831787083177068732256264891824844644263749566872729195336775901186991457508674403906114633074802619547431011663792943951651058724964727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120854889428081778421967588121464800337384460758728702553773247016170320236906328208709716907315623478955860700140531479420882960038923922188449431518340198683831358042836301927050843900193033385149483054182240422263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58903764321528083649308074519431937646020526552128327359161034359008982303584900617134496873648672459779383596177994921352972760213272635527940083232217330942600945942825338487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3272844599299670705728270407088855115522026097320570309392476658303587934862590194265749766201344956615247730785313204956041954643606989487580040305084278673402907975185138680044103623739820595639330153617033651343267151251386938377759148665837028589009415369474509687))) (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820229874472172226979700028594351708389752161790809758132884586727900194711948740730646596234031933937911441497824854428957698853869345772377946605227753295382391)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325814920274118878413482754127617209620540144117132850647500196299605357347022864722020165140843333697535199769590565969285927721819815308838411562568212649329087067075350940520063189432517830183031)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623134308762949120855546945069474370325059326403685990638739368331880691675936862906103062234436917500645782759742029758570138199292925165715825240731549414240361913864763684710176614007806940799225332651509579537058638876417526135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25545435697989957365072427876186654150945092629104769798199593570051398045361274943263545622172352541140658267723633447982231364132043025941156683741418554743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820233806423947038534362868779068560618673776592909455007575969283997256485130771090145183018559881307861406130518965519838150439271216966948213628059975609288567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 259 3 1969664 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 259 3 1969668 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 1426358543275254960704201889287455443931591132122874045062847130125331895705963682389710708138792632824111340541794386319989095472657178214091058374991341562757469811929814598473518720289354494067674959806077197105608050573675603800334547364845521527)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583822830993837382437728032653473087025427071727067406485406092185346061607745994104483239577032546855131569686285409444716415727909140601862074748457983665123536656868289053284780768678444589356587760420304249917535823289515370076687609171372352454170506690049315748562438626432519287))) (.split 20 (pinCover (nat_lit 266295674615659277050530025603364191732312724933264787937966458404513268003858622029733085469454138414370402865611086663183801637172839498361999983965587590225667512240247901118722208343026421876494791998407510135)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419366623373257995710838984126533764290375193881119215141482060321877943895237830925785742049479829491623758886775234221048887023942055527251799888130018779246233803437451446109234249765745798112156789784095384211383638351718286281869235210146089591))) (.split 20 (pinCover (nat_lit 1436846423128250408199559610337873296481239771572438726138430744170909979799226575829451316171462491678828039819363832250671774531691886830238548722395157437215711134192212484803946015167711128612709665590164050096724781308694066438656998013817391735)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 17615685890825167260222397684003544107587457597689851666700707710274253226484425692125955447491184248839145044609016557706136024456710151623529944789920882423328358801172200719734606864653980961253313379212293598867200859446644785352351268192053246192099866968302700617770485326144793103654557003137224055)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583822830993837382421605763026471289149839806925355328204998418128918031920641469194305454135182587511276857908757148067312761243203194092633178423417468782713883349222198877677122717443469225252930145842461841171795328383558261697134789085479139954555375668773809385486554919299255415))) (.split 20 (pinCover (nat_lit 270240776541834967173071646773112127367957507480002030331136886156039807117622618926747151999864910796704529800109908664292356074686390760329347851241022695487424246194914640997184958297283412482203299528064436343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1440342383079248890704582084802590359454493390323345519404670234381570014775820393302575596139780517695289771800978484033810058369019019877074333741567733824635763256489271969875276912467157469790466676679173555432390412724085143133053285912147069559)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277030243287722279965211720684158690088161615265878066624781770929432254256774526520893976326516865473941642154948802988204227649077108414905892910524511082156440678420699188146650793595488458442871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419366623373257995710838984126533764290375193881119215162668285522666050546005162600906881074538163276633385179187768041936371426184923868140100276940072633598436837582148628509415776672160428079562924038521515509772328837365312094526713718907669111))) (.split 20 (pinCover (nat_lit 117198254808330886214108437238520160353866435561004171990784752238061847320485894043550476770649324299534576600516424792599387510557605650012471986174833523219211466197822088401870557965053921143)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277050530025603364191732312724933264787937966458404513268003858622029733085469454138414370402865611086663183801637172839498361999983965587590225667512240247901118722208343026421876494791998407510135)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614036019696362481021427564506676367803553768111681793822835657396218921040005276748656247352698436543662406347102852446627897138205619442982981030438256824488126129846757180783884397111336399761892110095427000076442095098036029815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 270240776541834967173071646773112127367957507480002030331136886156039807117622618926747151999863806174520025824954058515076278775756281482370737875318442928110410964359517511755248874037182410679188540667827652727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1419366623373257995710838984126533764290375193881119215162668285522666050545989826839236885745988703390109232872811870739961185909973259535647774895661075485906215995305735784821071537176631463441849694374472509651685410184469720136763462192986655351))) (.split 20 (pinCover (nat_lit 50826640989880825158160458139607815340165282592696243884533197527493493257387474853872515531244667631231680897491091748829476959180087925285828614649210566191292336679437796983)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277050530025603364191732312724933264787937966458404513268003858622029733085469454128260850495567180225198211432081121967608307117177256857605014806139838067770428829545316163133051187450349031590007)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 614036019696362481021427564506676367803553768111681793822835657396218921040005276748656247352698436543662406347102862448638625336730951710349178326294031241946025875978784120295007066657095051985316429898454783915506562217995733367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 270240776541834967173071646773112127367957507480002030331136886156039807117622618926747151999864910796704529800109908664292356074686390760329347851241022695487424246194914640997184958297283412482203299528064436343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50826640989880825158108570205759953674730243052803153285013730234183908260679965414724477361668556561911816716520996716303669178721292602017130684460085058016019752261807834743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3273097384241905666269302869231650316863663320851556969289429791509347236387997400005030090585126786486271742385250641235550763570817790679907779135904866689184652690799934118301180429480497286617170489008403787078752905412057541046676118920287860420826813497533336439))) (.split 20 (pinCover (nat_lit 117207479511144417702467387409895410620448952678044285395237224827238713377540274378963585583982460821836295216659705929859879436671703610023689730386332113488517777763078261701960562177131218807)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 623181852326400342357752935033776401220550249875163389882541670354289327267758810659539260831130972010591322029998869369355513222651791179120634557519264837950261481671177742194710887696429694972705974528909624803115694183378651511)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623181852326400342357752935033776401202834935080588319789213587326858728903166956622855055838101788214801871962485059142474811903846508126231887228080695522098479045755608735541629653471888306529859944983706516078047677914334955895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415983757949679913405604275323152190556963003423948274201752536504542203553230179765685857123358493637047161459421029703861872223974131941709352925557156325006177128433715556031671852847185427472917108067848372313768186248007021826578470492286028407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117207483862293247106525557649348202683146758918114582895378938929343936703577840834815505229315082451722521783036083704552506207624329935955153966257588208847191817935537814108145261039256668023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117207479511144417702467387409895410620448952678044285395233909346740249778819481555176331221276671625590336357473797672959457558975885037525719727873386976229146900852086645033172312405924448119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 257 2 1969668 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 257 2 1969670 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 1436849889662253701618350243818855790756331260404445620506840070487043817983576548508451547871675442977793901865832517098575743428704497741312357788231192106571821241806545248424076948497432368794734562564604482645609132307049289200571892126582508151)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 7583841262250019454301595689128032540157081842951498810332836424432434880311672280429707607981347294162607311954370028532796303759475755021138495347742999755315957311149298466004668631012084360042525848522722765865160772591146478290143401136147929585986635719377155504623937541041032311))) (.split 20 (pinCover (nat_lit 115487622329089065660815673994495789437550327835444463143798078872119776912207881890689382303647085241716737750874861002473753262420107847604656434859954662182264346152672025711124917152610060151)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 266953843585937274152871583549307293979799172243674339106880543042741147912291924425183923779763761594407891862962634470047531851030581136879805719136735397405635743294013688738804205104067750636125675198445324407))) (.split 20 (pinCover (nat_lit 266296326598241325814635108662602683422124210787170690181626754031186810995761063890585722712537362978061404095333725914426447088563445616353722877228678299080508731721543498653629303172078083530694200798126606455)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 3313150273367175200403247954695612699421652030010794655805286348338349626985052639285584432928777142075254830125564220459999059083567562827866378451339854725119642099773934667221190507586890110077014184649011823682120772024032725656967106509561269560557948257287342967)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3313150273367175200428164305794745014173662316008230474609540919070005984715286822287345933074162118507852331442152836793629312641734035719422935313182138927024348107434557713809498759795666245254015696445199399770681799665224886744120649742088974041475757725016656759))) (.split 20 (pinCover (nat_lit 49961107209016522623145837599013533972937008137755081744769524031673432862695866067602651751714126352656208092429826953043948749992354239760014613320051776889562033397162378871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 624650439712467069799393105417284198077934235440043577040249494279843216834250332466013189938346588985118081230268103326375595823196190232089323850437680200696959127993328573859175862766212337237094495985849441329577631631623653751)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377456348024645846285862723833604911535475603288446961038613826196546378324917012545945940998587893025534433390423506103029179810533910184375289449868480024542376770891697420705679227004091076642935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 117198537560703638206201740378267615680822941957170214560519427335727629470828180830621252430574528427616890140285168898706961964913882332398921704063267670299011387205017304220471308792955078519))) (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820229929836868198734160168881246619802435768428388383956033403782625530412760020217007570754703296320947411762583669779759775826850538410289867418483612775417719)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620102046863913222974429794250814198413812566383670986304241217024673822872066578356373641337874382768874399371734551062733837790572068552424501387656798718437394806323970304196691073269668828679047097896551691217196071467516234103)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325814635108662602683422124110837660626857726555471814039796779566713387822332605102884557067459722215106501736904091651478947487884388378845027083176506801275696822222087538239189003936582102222967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202469790486636901861601967772143313637701187212432842441435295966341327181491601875255751063331170225897404522417570702263932545675263941879831141309199279706316296581365847316018428765603703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 270241428524417015938602783843922837959434337787205941746498046816896389943833380757254655903012557323467120428659980133072895163973517471255688387296447870698070675498361641565359998761737995711895770766894631031))) (.split 20 (pinCover (nat_lit 50826763614175550414284269588087070437854869480187993473535721303211478375200894127415143708534388082552784790996253544657613568984297188535654347125720852838684014770793285239)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620102046863913222974429794250814198413812566383670986304241217024673822872066578356373641337874382768874399371734551062733837790572064149037164640546267531044014216553937173035317347787249533557138784707253719603718436240010840439)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266296326598241325814635108662602683422124110837660626857726555471814039796384241059278877008400902823920447317861851132235660380401480367338022275689802780863296333421541879650879652418991498187751385856731580535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522623145837599013533972937008137755081744769524031673432862695866067602651751714126352656208092429826953043948749992354239760014613320051776889562033397162378871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117198537560703638205707081462475820229929793522008354353144702284387262589261431151388064753751739523740140574939038738674212771458650119327266860048400598749187237223105844494699276723847497591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 3313150273367175200413735834548608146816494938334918864227376239425424130453259820229250792867510999853328188223988523648123702229653530570104092577210635682955936298936914401341126590958415556632347995490766187899436854927244804662944432499303092110947420772859710327))) (.split 20 (pinCover (nat_lit 50826763614175550418160856666926870640580930613038453536558716729958568045131592307986560066977850623465716256624516846109610949717175645919805398507261469598996104071369786999)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 267611360573633222508877217805306665926057553412947367342586340249234469707061022383266490254630205506497093951307514101433142389430421707638170602179872980039925024727007381392213088196598404114935646105524308087)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117198537560703638214526214573516412213684396257437746351876828446594597954828069685177990566006543482888114480027925960634005200682184477666675641130904294976407143086089015209247152525973981047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 620102046863913223021320318983678240707817332287482978139175792855838746171212349258146863494461290222363812631262291706970592322997699424469473877245548781055272600830045021398120930853903846232398292577409358792054934294841264503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58903905520794118577617729845037137318330870353456450776542408992041150491335879109266200001257585160533405079910147398418491844213482829271416974501561122098940456338171954807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50826763614175550418160856666926870640577615132539989937837923906171313682425803111740601207670825631420777225011099906362913908326637037360098548338135492199279569599828919927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 270240776541834967174212257335497025608371882378530516682498956906463173155539170059897483707668615610637165751935361406227239141869446383539106300937853820766489263643306638059832726130382915386516303024031991927))) (.split 20 (pinCover (nat_lit 50826640989880825158108613551950333483086765390536776973725239923195832113084555151266113816338684849093298814691786724760496864719754408401181231320993886365380534006456059511)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 614036019696362481022085111280498993254933964499888822630023378046940181563378335180607655141899070234963436203089278870567727126684586424776594901825326735900477936521156291200258197065470131926957970392708781341837311353600674167)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 266295674615659277050244860147088461680712424182877141278830344839787542845952356278541198796177868716114969943539019351452582953855562216737880464083680762877410244256367668424400365736265413282852898516656261239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49960984584721797366970181562876797018168904048103865244959042651657786600579527091453621859518423119196722116125360133146832045727811459625541497515324810416258552632825153143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 117198254808330886214108437238520160353975441322316209177478219124250186828215050726959291812998994648250426278171004842917418273371979741336145841647078082264404139415914186258144857980977874807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50826640989880825158108570205759953676062586428304237127218242686199940833432512049475841631257506580196756882854115896676001141098375247374541618005689440992661327117528139383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 268947013282937725935013265853334748575104427155889324268581821525778664666652673412661196469549643814263713469464224040143161369490799133741937653068799291118614915959024577115537110441684879589266672364209375351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 256 1 1969670 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 256 1 1969671 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800669232735508991734371033519391140499703004741119924151292740956944127066747675290203167480643687953077304357638088823315383858859005151340893450882729074514956153054812919220808372764251823846123076214103621439472372888541663089256954943416176818188099938824454378341438502702446936105034794583691115165760550635283943287))))) (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 7639643252560575886485959875496747247239760249018189644162300803655475748647538576915317629543452131610287918788011640092795241161032689420774022925585027802609980502226911591177121843043187719990979036516227502636639736331370342422518099911827672661578554397715012054735068472391240823)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1426369317856214664481772311566932950779470975216702089099474132162378022191404500377564822550914936464049109966821580517864156254683519730334220497799045796481480267139169557120949854430276036396369732022473969798269432457417631080359608784657844855))) (.split 28 (pinCover (nat_lit 17548848688635213616765447911267560023108844865811256787295934611038954812035451790121844147114491805761519620998821504619923028902287736587346083047196335083381946952511414495001537928542024990757988306803999736976291155478040311552358691004403657220039009682901727889647397604441645119368740306359422327)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800669232735508991734371033519391140499703004741119924151292740956944127066747675290203167480643687953077304357638088823315383858859009611200391534712703109719299254425226123365604513002191837167763565537940119454373738879130281838356475136058140243358181442381198261279691627346644531054831389786297160843390111963496320887)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 623137478123103827287204427571153231725779906686616495015281689990693392343829205456393413107877386840372701958564127893624606016340175817731818483561578007388378473901570911675005654188943188127828092496004426926353160687424375159))) (.split 28 (pinCover (nat_lit 135858802827840504245321265089180003960973276286042207649207991951567860075556069843073922188158767878905536286465071159959690749725723068268273593871354642413886143111679024418043830002526455671)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 722159780401620795813882683433633712630148155973724641693126732665511288497970267532038691518630376040943415452324476773102730695494774424784431770098333410554877758740833446853186833582620755250972247394141797921186620153484544375))) (.split 28 (pinCover (nat_lit 7592012237779037485228908810473836305439825534584583423921765530489471508651060017881362106563708748034441624463790118503260838103708924323317192188769849742673521300687850265403858778725084917516362278917428024420812481435966456740908242672952152630635673220262060661644793504946719863)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1438386092555907399202714655661369104669213566074868016043619881653786376310307429750435320460764775313600920028435973725289307959962696709611565872719101899212735366512116870078044768551550113894966664990869262803639242052945703676139125704213138039)) (.done 7 .triv)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661496974088133304768173987563915653096973393505758071702323792065398923625892612334011516710969504963573063221840638289389955717136493428425437845177486493013286989166910464586739437580910231489725675979908800281036902137992539492106537137921745053814371194863677318478853619650999209033422415080696518390311666643782530236358866233200503)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7658210019911634950423942838965515788050357884382196632015799013356408359494157753830175643531220424985435300264166176467990486528987659242000335694703114917374577451631565633160910049925814665852364666669363718512068767542296894880594075455325071428895862673242767000028851738981698679))) (.split 28 (pinCover (nat_lit 270529715796565133740175763491896436235893840256463001766565112583685018537217405503042715345151402311804743820227597130311430918902964806214525039050079535817471160295951183106641307345151833269829454103935453303)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1426365378726688440707858167796523005728767955571797244395151989225973153274324393454985904713467382857587154063530701052542918388805186204777601901684088512612505385642115747193293959022115980024293998189944756711065681664108071933768121187651816055))) (.split 28 (pinCover (nat_lit 3840658427915292243397596331606120897732051109433337470548910946674937426426399727742007757729679678063588911366997054988647046143420571177659651147145391303656113064431849411516115746289170803916803618318724259256379776065194574228283268740932814962403857312004967287)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347565672389401338624605926566883933320889209833658121571422467404535807833290541933555854222601881979759724377700627216234492568938927025875329262542498559317297747542967673219152513267797220931097051729703889973856761241209207)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17572909348928292920658508877891259852601539238402062268100737008633282982239574709002770069071240056221851200759482395004668609070430609281787909465327506710553439157425495922588753148492428891659667986607359239877222744871209405182825334519010279554733842681265002028629038020330917220898153299375623543))) (.split 28 (pinCover (nat_lit 620766792055041246069480144681974267975319026229468164833274059082741388693523310874665793008624913509215914982506917620915527651696199001869972457021616702076905538061823434672347737187289793401280342134770716725611553573831182711)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1438382687714124674619869167241992960631345766149959482772952418979269279591836857355023250711705413356293731825900166393229626665245024296293111004032442199546564527357670109960230900729211266005781917380856254454540824814087425359873779351540992631)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 623799053954077143950596655121069474079186833404548011846778194738209576172649403559593326685818476687533471059297299400219892138255302220814146820392631978315479336194907163560416425333286065155639128933355082258885443218362337655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800669232735508991734371033519391140499703004741119924151292740956944127066747675290203167480643687953077304357638088823315383858859009611200391534712703351249208932823382880348299303105904544938662717362715061043584205088240683766522859473338006932807825600981836780593586376559804643385711596546106065795542116250029133687)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297044854949158846555773147403109340624219714837119421743920365862728845875982730579475694577416540152854132690778190472724719143518773655523259584058062576315182610945513183960715676320646153585859057646361257735443128381588481372511833402921259647159196465337207671))) (.split 28 (pinCover (nat_lit 270530466540634725356589866459415242970057314007493136013128743704095741115833568655395919004312495911859590963443291893606887731630379280007910141987856314547410645654242733633938616901699180362394771215465318519)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3288983720135657947842813971969846137349500424841007948437607260006851745793438188062428445730367543510716523169112639647171759214633111821368057266650202025763404664220402569722570829612764219882956444387034933667399590040984763477660619338074794401734619345109388151))) (.split 28 (pinCover (nat_lit 17548848688635213616765447911267560023108844865811256787295934611038954812035451790121844147114491805761519620998821504619923028902287736587346083047196335083381946952511414495001537928542024990757988306803999736976291155478040311552358691004403657220039009682901727889647397604441645119368740306359422327)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977802339504193023220278430060132461129822478528376663625944998374845869069040429783084688289274162969768492495229705629983403077503870643001179190013220826424191498633556970197630702211445198238087902420276020840823)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17615817986803370815358846861116655354146208946106803557642264339534437003672322963482354129465347956094865553556235060284777226231933905730703527637334918901086256906371407383914253199404324926230489415890061888534502500281779898155228062214261280865070726680298818141924994465870330063105836869030645111))) (.split 28 (pinCover (nat_lit 1665624076168348674231304681425227425814331029130781989522889585475709364343914363609795250607638997949374157015960634459744675578319299411220469415503905309484702593589165272422536344234233252149195910860717593909337537854147309811828335277941787255)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1438386092555907399202714655661369104715814612755143177689439881019767120811820855645935979422086574574841323316693713397641447040825803794559718523283378720736391804756347117963509268704006048474523725214787221955591190559780774516855006617819679351)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 265927847626763086854855270819588012778628960061954572579926999674078538519485114819243630080977122846372171009133677913468708476104126612403066962954774695672531837770293112127466809942298399634728947120425994359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1422869418775689958208900217129877738517102057492216514569712051711944935750320917997430281648779987228731341280935318663952385429495157088300507572183357470572172832786700077170918886766298501208575512884100016996052681270256830578394870426062293623))) (.split 28 (pinCover (nat_lit 3840658427915292243401092291557119380337139703180627859609545860768355346103897987178308383452543559050677882376166255090557163108180732407102936539780755077882299920919769210986597186887295063589680565335567562703537789026757392015502887661980626509333334349933185911)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1438386092555907399202714655661369104716471848821272167404214857841610070847931445766487091357441957564472828487043444243705817396384124350027379936486988829179101932332595877895644217051772722317794780727246729243065751188785121806714766157474171511)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665620084528208791428475217706118998973453093758195119911358457511027784460753132472811873296097987561653043295537603124951094181031660002309186950192969205260549328521936374460022502274378596320577192528292878079470682292279226463964022764256889463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 8855973490030207804869760981176877750053335219832273482245223785373152255583943837824606505764843731467147288757341577232165026080383152647953813921009898147722947446860371199465702330732330170390084554905891284418504450255479797847659101814898430078301179609627420224550388973138087031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 519 4 270404608 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800669232735508991734371033519391140499703004741119924151292740956944127066747675290203167480643687953077304357638088823315383858859009611200391534712703351249208932823383718349081606580317572494964127481330826781228447307223997326211194752641063260778945761411600321140447518173609268853460996745701793644881850684724481911)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297044854949158846555773147403109340624219714837119421743920365862728845875982730579475694577416172283655467102741945758056815008697927751340322921639160289107639892659330613454165352703428602862180133749403172529187311566136151859023487369158954279797618428017642359))) (.split 28 (pinCover (nat_lit 3292510464694627401041304443312820970462425144097492011668261083084406696249414408810979481912736088685766441844306167521697311554555831944551548475522830881986323978814053552772640185658698388991158890786857813837570169624792518382944104000206834248597253846879832951)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1426369317856214664481772311566932950779472259409973144815220553671882245617210429835404319046858068176973214691194683296642090764154046177696047717237359432190370355065909082466722441659322632643267500508181597537689968801656014241807424109106432631))) (.split 28 (pinCover (nat_lit 8855976609985424664990491810441341755546823649374341844364576227112242801445667427886675877374545756866720359069951789717199393259500193831113229145949419609697521085889892187457808181296660754043351831845778385775581141986652939183546204453537552100244273756977540265237601575999376503)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661791013741700473971417423851926565409540252540798561944412204911384149386470232469372471039087662699080697827703784015432494966954455022850536807047085057478483374897639778714295384220849464739959)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17487236953940549077368899098158780450233798088955559414312107012246359862568069070664589518887949334235650864604484895495758758277831402309544822133557439135674454470625290080416577792617674590956835513094802810239245288114292472236504852597400461274955256689874792057092305870385392383970375784201325943))) (.split 28 (pinCover (nat_lit 1665624076168348674231304681425227425814331029130781989522889585475709364343914502951564154565486112743022201942201091282945360642226144633626653220016132491901498324541999257872570115085906668706351515967168027341411108646615677199252199188944980599)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674122143507543510982501850180861087656721528333399196192887304132051394856685103634798826456238543307820395890342279169849909180690872677881409865922087571372609914305057045901499371003724560138484508655210762653196951370040205118071)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 268557915577546880284010536128236201537459259099976708706639608717656485245069842858292284065344057621741080858183284212418608480347902839937020284367431293214044865793459921640693224299083004357550743901383755895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297035771934878416216371715418144482576748807311788594871176033904771302299819429043785165039440487704882392283076766725247140184825090865092146973486501057915254030229859196497842502596934798885049866529631621459978594490794461616160451289714964803670865905099213687))) (.split 28 (pinCover (nat_lit 722347565672389401334021346633130279586562263289016375449567205062633326015449189055687724753016853237845836047752275921072273691193751899049104438962523828212221596383647583971706265365659912696420898476131362221960298779759479159)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 117323562235408801875826932562557321277549000157112642040416215475510762683358272113636804213387148896132140639514673793814138026488162396124051861123194254458124066793460030301218667643605157751)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347565672389401376010171177383267163857874362277123028214698906178908278112546640135019586464567502155257573531857959535908915957509660774778568041101010421271868627951088352536350057027031524297497141581582338720015170412808567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 620766792055041246066849436351625508719068375267756345807836624055061816027447830277170273103683174159282432406261803510476432112985430484494675567098369245176709979971593978783621565245619409956574473715626432445014021121399327095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297044854949158846555773147403109340624219714837119421743921650055999901591729152088979918003222101741494963598684086568665339986931643945837051326496337567894489152372389516561809330138362772604730799191581560957694867952264137703902405503232861109073697840082455415))) (.split 28 (pinCover (nat_lit 722349296770353977801024470227429090166387375661060696508149155871357018413024802143195452786598870176107824057986517471255441732398674116608133506495971766302578393786587623505076765345072283665771392487370895140465662740796672375)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977849588263980561859247516462865908028292728875275863412689515921859292774705694562155254870031983399426741948206007233855178890087709106226506381475833904728277598853633389754633559780206817045939662456028485716343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117323887818749294611186495901366470105464547858253861044127381147889842413933750940418578459016767865572230494349168273609819359827051968355788786609526701770388558713770748616572276904173045623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268319996648070174640572959125290776494777183472762809310242963788530764063898170765179058397023696784613854800580267104088148040606499009438264673192263951238893896190610393747331365994386632281156120266934391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 7 3 270404608 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 9 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 7 3 270405120 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800669232735508991734371033519391140499703004741119924151292740956944127066747675290203167480643687953077304357638088823315383858859009611200391534712703351249208932823382880348299303105904544938662717362715061043584205088240679428842155178872655238799112648499360357338665561842356627450225533760579908737224852965121068919)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7658230963916616068880849773516047653100361505595296245160142199962348955930427756581949631233521914811855234803018562560754726056584791590468988421669125855603186785013915720104198055048936037047088706973285553746505229471253637990857488503145891470051374107897015471765845797407689847))) (.split 28 (pinCover (nat_lit 1431394172653910434304647484416228860502596504098674873191346912205830831238145369632801523593715544744325320332331379085898039959953755123339821052176883341464933473612994369788101753868758880929596938139906763400373580829416367031874803856247622263)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17530097298228156323477071784289390843438885358538055680803994645923479700275518771021788620682341672118531633113883582668518201873562769041850020093068924855131555789749966527608795184248810968276738540083221336659418696362631679308011879357189406374647597611438979732609594127781485547689760636849622391))) (.split 28 (pinCover (nat_lit 8855976051570700661958906885311388781528019086993371571058078078440095415942397439463515435426125589101757028378905575989942373222318325008341187227070687605826901913595530068027644527083095081144921440135226787951318968790944367384020724418650015954729739305279586777647371477486931063)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177578084939472307875241903561021689879231987396671977557369735481427896771484076997630167744674419433925320518770513673809373270465160083996788424651841930871)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7528116984424334792707603661531533946322676556129085518464957680778967087340515061287036324420405862356209609494319528590047565886699337928073583014081133926175583313410289772477944996178125435161118035554169028603705076187967917567648447280100226413516054602863004583457177044719373431))) (.split 28 (pinCover (nat_lit 3840667389837021323903629712675790444969406385152572458379706953780121949505481346725681009172817701316660600089370033938655305420260461876741654030182054543869129447222613423476541474617606679049944354724723723651043581668040494122746208269233588384646858265825708919)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3292510464694627400793091873591103116678602672729489169813301345089454383819733839164352382571141110939739957555699545328542592445752553479782011339772538505429454842031958496738469014049607424534218874395376273515685997089084024924825466859182354323242232327749766007)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674122143507543510982503822712061156901312573995169333700325159643422944345030969180436262660196767754496422360375453934896078742217696949114862912146074366663861301523236397300463473497007735763200904225307155530795870981792888719991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3305096906748379315154165347819000521710130020533739210677438729475145557673597635780868367758634987661782768757569953843191414895694958635950213827614920461248370738283392813268093722385275793957708433510121154249799036633522292514800288894509450708515206137952340855))) (.split 28 (pinCover (nat_lit 1431394172653910434303133231277854187164573717403065295794704267480408855345127532476922280255691752052293172223590762185304721406401979365255591708587462074686625290447320878134395876105517480276634873559921064153886038619171075278995647426831059575)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3840658427915292243401095696398902105010571706382973121615393281418290071156435744246695060788564897592679061590291116334146716370132089697836650893025421017293519549056368437567148829414841006578413469530491768138011481284942840609198668760123065247849425938472831863)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313186130373167238219080881636679387392611712896351735752287212902499036441143713246778291771980268693615948777608131453611831707689023625461130801944928611962945278308873735842381056250253545886921276988317632631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 216198591514963094984813027794443531629179151231978585781253119435125576415541268773877918243736980707754159819993331618844183012743881644986475031588056421347472436175999872549790130099390974648801872617508666450531911165369607866518546434834510977817701805291083110845256878298550122658756755981764078751630921351738965531001713861959312362517350051373715575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7658230963916616068880849773516047653100361505595296245160142199962348955930427756581949631233521914811855234803022430872240168136470839183914501397282315699854113636452991329551221621290055722254279690889431073988385023020461684789773536436080061886226991281291228958101814774431091831))) (.split 28 (pinCover (nat_lit 1431394172653910434304650445564305403591135105056242455275939307901488642328274651660730148979964959914633083092524278444086855707665291771906255647595375706709995357228263641798711371311806172513409955178258577547636885646857182654107189076558088823)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088702702437358698276240433437835119721089429211492722702806635221959017418378330131936880348953477674328445393739995223920164915213970262873233135622280140512060938381812370438943814423941106994891338297945418724717694624593151436933356557436914830199)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 620768523153005822534510076923822501034725689708412286264210249733274388579702609199772683984347090005064387728547731131364330322375161247710434948402501349045626745412760264059752287554408327082682581418400183609323416432521972087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088681727264451064539157356974445702566982026576408541463377265112771010694938849738563610478561295304088620302764025267946436167774741291078720792484468781472984576167380203886989011776764506874569151910740005706203896893792766121374792307789576342391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431390767812127709522079616224348521772445152582884489152795377172895776935423212178224664427672200193922557464644118079598112734590796512243528243891875734094367544030921928821935889312553228063345453934261404754762114992814952860323058338635975287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297044854949158846555773147403109340619671321988565574873394466549525213878357828242416737299119338012157554937356096374212289022585176638139552658896970726555360962516510435872031742442641090369723520883221577355864646198395096242489643620685773299215724045413387127))) (.split 28 (pinCover (nat_lit 620768268669784365873563983228646381979160035841715210422340041046237976201998426488016493849850295213441833493453245928386326111251076940854408539494408888784537510619528860557086276312356953018494505371604883495503275353004312951)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240038757397219533661693773689150888726346599161060906093427355913115857968673189875827916728795954386515503347097561906971621252443601846239107192313664768337346491778618094327634908109395918044525075442946298724529313501743735)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977802997021180719168614515668844924179679377419404636356736488901938733839156798444975451266236145956062536139798249735392080667570050613161800962395337821781441637674107623539740929760928827075985167522561138166135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 20420491755894879697535801903889185648106165322314219566411912000014432235415752121491140312203408715514609761289127784919297714704603262280418438321739672681280803735737568709850214389985245168212789222237560869602250092538203929440998959684996684618001764806945889527446635630565364711823216938543287671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50015328018588375397349526809427941561152991666045820690048265040707243664820116414178099203678837773218724224040024740886623349343404155164699376561315909570503423000733681271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088702702437358698276240433437835119721089429211492722702806635221959017418378330131936880348953477674328445393739995223920164915213970253326050558174066988974027302200027175074827085844815788021145359416013637592671623251241211636458238076005995055991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 3 2 270405120 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 3 2 270405124 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93661753746842064800965717395061731735966293323714368083167020697377669466613858146043872538118742392878938435093836145707898820915041551117526266134967603389309244384487147149552933635097100047387509995576670344873624613359337043148608896565621970931415464164742001200397291200421002587700307116210962866298100647553125848333202755099561847)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270900299936069380177189343597180673901156517378795502265058094548108474690111170100980006450844164664383616870655322252262237393102350377368330108905553243624142424455501230469696026255653528132328916884051265655))) (.split 28 (pinCover (nat_lit 270530466540634725356589866459415242970057314007493136013128743704095741115833568655395919004311244878923594600645060231213083122993822775314797911444537831122552963185419275591183660891513845505570800317946398839)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 266297701089107374497920415503136134279612999699918730401359791550931216548503446629346932632394130918945321234122519409300740756412481274711544566893215793616896265666054362440768929692441028133388190785831766135))) (.split 28 (pinCover (nat_lit 7592012237779037485228908810473836305439825534584583423921765530489471508651060936500364987785933154747557493693642441623985466623683325158777917472329267880194090721095841122129013845885590902241312804588908668431896370644039605838207665697292640711532316985258053630025054329321819255)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563720953883358842141422106656562759120292140068843340243763700150424703785564355814084898267426402315453004915248747800780301515867563497236145555744015764160083996102785894519)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 93889638424986335390740313189138028314652142575866801006110638961952411361872612047428292632460425746254758342544151785898410601543598098895900692456518845253992106404211935977625243246441824258699432319343878276045046005853037041642381678091916628556197031360380033148927495245664329717227001625323962340434318437384207354658600845434752887))) (.split 28 (pinCover (nat_lit 722349296770353977806284606119198910421348109128829415953900802096254048490191475520705817718707049045405863048051673639337934249251551544474741653342761015633848620059290177665968514914670022819533944141032666945305149665976715639)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771949178119981809840576224172869153525528076308809558206923795257109017852778325540876789712167547512376530947197907331963358065139260256254569212319172951595621173674295514201947947639775692919)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088685223224402063021765689367449441557212402507609642767317235050642567057199126218632173667230272394392980805358026565842056237340657629123763304450847145744107925914542753453135486331067580108051799771988179863656349598765366445755307420313689787255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 40336623155205298462360183646601338400976165011891372170682377264485179601780679310503874465413674904379180669702911586874746572530307875306041009394769039192281581907672429569833014905216548322644194178773697977178588765716998562898445989574493146655264486583739951726817069712268416384927798658648053473841887961018863223))) (.split 28 (pinCover (nat_lit 3316684665039618252553078599555592916641804925327070321070525281243442425154154199902079321340992315678860052624283214486602926042461942461918288332351764946661449065012751462614567766063217947240004217787467681982730302004036511418714625360353068162970275056813411191)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 268557164833477288688091771872692132305125664104919805352939548872774463365849631430480885665873404199289663437551165077055495787500327888418964207897902479243847243619927353600016223180561613324740299617753761911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 622282923004559195054009528263733389307829776252013786458822366510622031128297777149787303552164379588479563355368840451723117643030130659019867179039029829244371730258099442557173475842644363812779871135029804874265766258937039223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840658427915292243401092291557119380231009060099982737709864756491700069558942179153637973744760730722660210984764304668568481669743038171153481639936823122481071952024188246204729179437305920720766033781109484162916865598772954029485053716231424898330293365251640183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270900299936069380177189343597180673901156758908705180663214851530803264793823832445152057223718650635750693625799164110492797640388797965157741089345632544826167793059065187548783123737742062047958987571863816311))) (.split 28 (pinCover (nat_lit 270530466540634725356589866459415242970057466348056446558452762165676410207722832377015690404278420648663712694766292361842044938708685157473883117178561291718825618327207262873492783822485101232014853488664381559)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177417191245111576653374892926714073924256643715875350720654007953469345143359849125925989747689016399098723449774914593450231841177584809899363062492567242359)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977803654538168415116972232213976803042050677693493341913357445270583591212350683482270389880889081430909060203878750027828153798172022784931443493531025162003022537935796467613884263226944441009268306098216263354743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977802997021180719168615010266375199998042824873190958401088981513839483874485596383552344090856101510942260794820187968339917688251526910673576515959208685853456761927175782561891765277128487829778330613499826669943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347565672389401338624605926566883933244950320440467688088745366189173286001688367530180433570344503975297353804234205701723742418838818100705944915772073416167699526050920183661479618284135822199246631264727865590522541262244215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270909289602495302069484210128372663571503199803004490222615817142608929968814119432780970476421934522196280537886423660793545699943780996044142178630986952337607726967420929279066300729832050557568685783347431543))) (.split 28 (pinCover (nat_lit 722349296770353977801024470227429090166387696961304415169436631966571631784759943747292271707531807130075325644371409255484042200520171965182825315479000595765803519347084377717755764348320385312009875400296096212763749462967454071)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177631716171192274157591013523683495386443097354738086042992294068486225639026563777020270671329161340779427970205692634441458487071567124349709679807667897975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858802827840504245073934687705996019580092802306450955720286915608149230835026444201674022075050554359063981756892377714668794714018421628482274556213713476243605528868347797314063198222288759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135818377668749853885050175506238407858563727468593936696150642338729285046589358547226982815304009828179998779464686099299250416756664854257325482498954501686881911199868759866700021993333458807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 40223993855459115616089318011678287900051747928584359262715290130150362369973624176491213597057666084683835376986401090372313607962584980943148063828498661535476254992203625549763943979219754516131259974090456724031916899055139740778435845697853835564174342046251866996451766748330383530212316315417544090012301657845599863))) (.split 28 (pinCover (nat_lit 1431394172653910434304650445564305403591227569793515253748310900267754560193645984829979403478054698336847315270389996717256351296153207425459573708061215875479471475508637052910990137055627688087797846459051077426119751832000516986348257522225515127)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240038757397219533661693773689150888726346599161060906093427355913115857968673189875827916728795954386515503347107109089549069466141960904770401024657163797398870683248831864844360404671853221349667232728394585276037565872933495)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177578084939472307875241903561021689879231987396671977557369735481427896771362897337683320489976311645112741661462143863711896803063342243753204613163304289911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269872839188434151230335420838500655233481956004571035571303425133247511377536340876741926734646186706393827504329840544905433190977905441496513711624211127290250146194354443228203657775735193990320938180405495927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269872198808869185381888913278563612403044996379260475197947233134023352899390608799470085658406831507706897468580847860291377558212397969032658195855446532861419121810005018653918765969883019435694822296154933367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088702702437358698276240433437835119721089429211492722702806635221959017418378329996310105706929335328147577639474081956593308556498142378256839127843592666009183936092684056256886738709130109312026523584842213717485352054943471314896149830436146187127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240038757397219533661693773689150888726346599161060906093427355913115857968673189875827916728795954386515503347097561906971621252443601846239107192313664768337346491778618094327634908109395918044525075442946298724529313501743735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 1 1 270405124 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 1 1 270405126 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93665314499269997184686940556938625915170373945780993877416571364692431215579329136288809288572872469154082358737451551187937688211217543303178047181232152406522940130778007832011724168197826414533386903500173830969583905211165108843390166918255360704972314131451387653258751149172551567254305811678419187190026122415092996944823844866101111)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297170812102543646207343054119561788249945935938794833719767993276083908946610831423340352520749281407409977968102073695813293695700225542406684417122902062625517569226097200134071442848093070293911384260076384536384181326634749464318419026825279035151165861761911671))) (.split 28 (pinCover (nat_lit 270530466540634725356589866459415242970057314007493136013128682468675345746210851885218348272388041888694069209093197592610107293365889251930253630270818500048300636637254092445949039245257602360464033168264267895)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1426423943063950620357967357972784013163503693913244347024363495441809752836333611804197303762180118143750789845620743712499468791994409796109215044554891869815250353791936635077877283499108104993706547419069958413092725859491172126536485605225007735))) (.split 28 (pinCover (nat_lit 17548848688635213616765448194897854547324904771394708816828085173343195756748656572022568670487998126330094561262971482347314332777535508351429987667481486714736315031591265055819791421966123309604107298849592750272478530779150217651470472506770362966412425786918389994127854005246953845698062230965718391)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661770523415426969666054703561662020670898933544028659523461174780688224603139184969109313865409367470851506999844967697446225782254765426746347747099918977502963844779352881034941132028653822085239)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1665187081174373701855543875160221939674234362428331064861211586632144930593754136998521482845175603666797408510104497689832262013759013168377926731151674555719291538735279561539571175987896158061079408965900181400395773280885449963427595578566249079))) (.split 28 (pinCover (nat_lit 1434890719403266074823867053744777567261612184735890184164047083892857897374846220418224235762665103607825917663926631348877603425578591030541885120571973410505581586336486710636016401619749998397661581821683275960730159435452435732563101157618354807)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 117323844306923851805484145812066859840791801692866877786599364174901490752983265436564029680187687173390258769880352815398700669707726569099757531284280254073180767924214904000194059809158334327)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 265927847626763086854855270819588012778628960061954572579927052853889234769696198353837181276230527176448433018055392506102276813175197058877513294778417577097265907282721514344315671044410778609720180605264660599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 614062696781288601400786919006647637469372211267253837228862886085669630338220860859631383767743936663230715668028365082518300510197392076160738321417663413827950630099597550663726390547879148929921942885841292085682791715615803767))) (.split 28 (pinCover (nat_lit 624675613427914243946375854340523767234868485933822170584113384147877379909906122567223747481380508962665073311961193951352605508003083218134587547494054725431933531504282863524326640275906725140033367967447594594995111552992217463)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 623800553703495615241356967544295278535298115858965660711836020829915556554584360959865079008686310030582656023077906950351574868924407206135388249360735776833572175480767938749514458807158042876179071444802858096097585692972484983)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3313284119796496428691808456091989054517205242293379591713465875784098140285139504897003796058095275308398471101779701243024279734780307594929924310263169097594691001212605039494260324031932918875337138119923868939920480981011431005554416340199246009554278187505617783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624675613427914243945718337352827818860252123404501038137514579012304120686174955157106474849314593397906329323726730458742921742707666848741400567919055101286023154419716400403710735469471360045046855852652243775684705941772634487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297170812102543646207343054119561788249945935938794833719770028213424556278771030317022889945021324688225697699759041604888119523797439015595452739360955684993236444656026299032382586100676787203188058329220553576448221087780409103263669139868059723519630214909397879))) (.split 28 (pinCover (nat_lit 270530466540634725356589866459415242970057466348056446558452700930256014838100115606838119672355217658434187303214429723239069109080751634089338836004841960644573291779042079728258162176228858086908086338982250615)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177417191245111576653374892926714073924256643715875350720654007953469345143359849125925989747689016399098723449774914593450231841177584809899363062492567242359)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349296770353977802339504193023220278430617062514877771787530331273488601494669664771313328594115972108581953442990217512923015150143209980380398122453017745318604628645355893158235673368974913747082091397218654658236501285996919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088932999385928163061290851702477939773533797407387937941484501019673706802745020152009980693102186348745474233150853156981999218588876613494397186987678315271512796919056156589928001954263474656533491213040423408936945294235097772866262080893185428343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3316692639075273029293269629178792542633643659580266232374754101754558734880567294183684327297156992566501412568617273174306089711787867737050764244758930766732153879259596808252091162005300787068182558918032540243550908916513445526706712067496695407343381206782708599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3297170812102543646207343054119561788249945935938794833719770028213424556278771030317022889945020956819027032111722796890220215388976593111412516076942053397785693726369843728525832262483459236479509134432262468370192404272328079589775323106105754356158052177589832567))) (.split 28 (pinCover (nat_lit 722349296770353977801024470227429090166387696961304415169436631966571631784759943747292271707531807130075325644371409255484042200520171965182825315479000595765803519347084377717755764348320385312009875400296096212763749462967454071)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661791014298630527719366715380435148348460295535119011492583833356048044409766205815232528548424024198660332449907641768971032354607687860703057624064524489862186319892422911928072615872057946736759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431394759452267592220296298910294352124008765355362717929385323874191774317701406707543487894979334007386247787972424144170425189166755420995615683287500113598045224919513969884041722407318767864360127239570354168922094986313170242141386338264681079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270909862870903907560016368409773328211374386906821944954013489605745231251564604227165746378945059964690659217297390020895429309137446774642179574893870564961569834598134541094024057581960786840229583730803542135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17530767001326350125370722692089630625750433321050540143316804870233953812473757528145866907878325925928800296549212896577919750204149268568455160099923424574723512686854817414853116874093948360664059198328564232809850544087965561845302273131876359578691763183760684277184211359507522818780335367177506167))) (.split 28 (pinCover (nat_lit 1431394225998839863949060792289311117519244510753999556059346669704412007755485156403668756316396558834266660983560967903081324787839132522320362519855554988044042676449872695062895600004215990826997743096153372923998701925927674567312947993899174519)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240061892072571016217955967907424834313381656371226033197956752927158726514368237609088958136190987435054438563783504219334537024455298288783842849833383818522242827634262802690159650745370090638554286714153105823364638269049463)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177578084939472307875241903561021689879231987396671977557369735481427896771484076997630167744674419433925320518770513673809373270465160083996788424651841930871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665187081174373701743563390833665083232784483019584930775666300576964485077159750738025565938808430653344239596462073684438437258970960324803803250728635781572447020094647864993963921535251973766652777650006961738568368567376106102739693728619825783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 20420485215774885669452623985400335217463722561614742283430731014024584176097108788853205167327253052908568707063990541320645329805552154009173222671782920066726530423008558606201699366181599933133523539769428067808146625476587498940173378556033950357564942568040182188913562410642617217479132730400705911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667632010804088702702490703627705884843784560125435017538617190479803590042583761940783805540636679818956289915924880087673088066213978982576237189803545066132431425511938166805097401614190401281717709744404882785087664759531982001378693509178167366882928942975863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240061892072571016217955967907424834313381656371226033197956752927158726514368237609088958136190987435054438563773957036757088810756939230252549017489884789460718636164049032173434154182912787333412129428704819271856385897859703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270909289602495302069524310315984451371582735915725829387782370217477190886619751142779966781436130497990401297719845354906049763928280820255069194104341062884590000797906632070626837036647697126631751890395793527))) (.split 28 (pinCover (nat_lit 1438386679354264557219728331193102835392393894046611557049084415691852020625778076443241691944835143099964541898496893301153717607804590387312224098150245767298045099600967540499502598185423437851723118629529128437390221105241193623767506577263757943)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 135858802827840504244702939087337739201007123097168491743218514196663565494992620960440490485063294176523540590714892685620670855708249655175476354615657290702623086305887462513897494053609080695)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563720953883358842141422211403463876539066906078511213425845718985182621098772006375004457088560350758780613090755119638217207006545737206555023046946090825344555995698438473847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349250499210684489834455788502796784641538279103999470772295294227241548850684118806030955908851692645460403628979519334610823831821999357720444319387996951355564745290231444568549279183108314173041494826805925350200504333109623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 20420490447830340308450031223500607553074538352887823631209242044463490112764669416917872746352492666392401693626555564076583331646060422611954519640610918988840563798341370124977863424717291278212088979231970683836110361089110361013923602394839121091901684245174912169361075661340663530749916912403352951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919363670889787177417191245111576653374892926714073924256643715875350720654007953469345143359849125925989747689016399098723449774914593450231841177584809899363062492567242359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313269070740717661771093720504174523563473623483727589289697383754894716343872885184264147930792583534309189131091872279277745936030957680494233270398755066181677867604449531794754407993440327484324662062186825847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665624076168348674131240246969475382876668053521653616399009662114052547050034191929039501674879928619475177289395351251823365920297204818777525575921823462333260933502115034042392026691447695516317926021513635734842313745463510095509322866813897335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 270405126 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 270405127 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 270405383 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 272502535 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 406720263 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 406720271 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYYNNNYYYPNNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 415108879 sub_105NNYYYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYYNNNYYYPNNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 482217743 sub_105NNYYYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYYNNNYYYPNNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 515772175 sub_105NNYYYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYYNNNYYYPNNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 519966479 sub_105NNYYYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYYNNNYYYPNNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536743695 sub_105NNYYYNNNYYYPNNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYYNNNYYYPNNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536743823 sub_105NNYYYNNNYYYPNNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYYNNNYYYPNNNNNNNY sub_105NNYYYNNNYYYPNNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536743887 sub_105NNYYYNNNYYYPNNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYYNNNYYYPNNNNNNY sub_105NNYYYNNNYYYPNNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536743919 sub_105NNYYYNNNYYYPNNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYYNNNYYYPNNNNNY sub_105NNYYYNNNYYYPNNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536743935 sub_105NNYYYNNNYYYPNNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNNN : AttachEnum :=
  (.split 16 sub_105NNYYYNNNYYYPNNNNY sub_105NNYYYNNNYYYPNNNNN)

private theorem sub_105NNYYYNNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536809471 sub_105NNYYYNNNYYYPNNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNNN_ok_lit sub_105NNYYYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNNN : AttachEnum :=
  (.split 13 sub_105NNYYYNNNYYYPNNNY sub_105NNYYYNNNYYYPNNNN)

private theorem sub_105NNYYYNNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536817663 sub_105NNYYYNNNYYYPNNN = true := by
  unfold sub_105NNYYYNNNYYYPNNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNNN_ok_lit sub_105NNYYYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPNN : AttachEnum :=
  (.split 14 sub_105NNYYYNNNYYYPNNY sub_105NNYYYNNNYYYPNNN)

private theorem sub_105NNYYYNNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536834047 sub_105NNYYYNNNYYYPNN = true := by
  unfold sub_105NNYYYNNNYYYPNN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNNN_ok_lit sub_105NNYYYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYPN : AttachEnum :=
  (.split 12 sub_105NNYYYNNNYYYPNY sub_105NNYYYNNNYYYPNN)

private theorem sub_105NNYYYNNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536838143 sub_105NNYYYNNNYYYPN = true := by
  unfold sub_105NNYYYNNNYYYPN
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPNN_ok_lit sub_105NNYYYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYYP : AttachEnum :=
  (.split 15 sub_105NNYYYNNNYYYPY sub_105NNYYYNNNYYYPN)

private theorem sub_105NNYYYNNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYYNNNYYYTrie [658951] 8 8 0 0 536870911 sub_105NNYYYNNNYYYP = true := by
  unfold sub_105NNYYYNNNYYYP
  exact sub_105NNYYYNNNYYYJoin sub_105NNYYYNNNYYYPN_ok_lit sub_105NNYYYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYYNNNYYYTrie) [] sub_105NNYYYNNNYYYP))

private theorem sub_105NNYYYNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658951 8 0 sub_105NNYYYNNNYYY = true := by
  exact sub_105NNYYYNNNYYYPin sub_105NNYYYNNNYYYP sub_105NNYYYNNNYYYP_ok_lit

private noncomputable def sub_105NNYYYNNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYYNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658950 7 0 sub_105NNYYYNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNYY : AttachEnum :=
  (.split 0 sub_105NNYYYNNNYYY sub_105NNYYYNNNYYN)

private theorem sub_105NNYYYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658950 7 1 sub_105NNYYYNNNYY = true := by
  unfold sub_105NNYYYNNNYY
  exact joinPieces sub_105NNYYYNNNYYN_ok_lit sub_105NNYYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_105NNYYYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658948 6 1 sub_105NNYYYNNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNNY : AttachEnum :=
  (.split 1 sub_105NNYYYNNNYY sub_105NNYYYNNNYN)

private theorem sub_105NNYYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658948 6 3 sub_105NNYYYNNNY = true := by
  unfold sub_105NNYYYNNNY
  exact joinPieces sub_105NNYYYNNNYN_ok_lit sub_105NNYYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658944 5 3 sub_105NNYYYNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYYNNN : AttachEnum :=
  (.split 2 sub_105NNYYYNNNY sub_105NNYYYNNNN)

private theorem sub_105NNYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658944 5 7 sub_105NNYYYNNN = true := by
  unfold sub_105NNYYYNNN
  exact joinPieces sub_105NNYYYNNNN_ok_lit sub_105NNYYYNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYNN : AttachEnum :=
  (.split 3 sub_105NNYYYNNY sub_105NNYYYNNN)

private theorem sub_105NNYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658944 5 15 sub_105NNYYYNN = true := by
  unfold sub_105NNYYYNN
  exact joinPieces sub_105NNYYYNNN_ok_lit sub_105NNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYYN : AttachEnum :=
  (.split 4 sub_105NNYYYNY sub_105NNYYYNN)

private theorem sub_105NNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658944 5 31 sub_105NNYYYN = true := by
  unfold sub_105NNYYYN
  exact joinPieces sub_105NNYYYNN_ok_lit sub_105NNYYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYY : AttachEnum :=
  (.split 8 sub_105NNYYYY sub_105NNYYYN)

private theorem sub_105NNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658944 5 287 sub_105NNYYY = true := by
  unfold sub_105NNYYY
  exact joinPieces sub_105NNYYYN_ok_lit sub_105NNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYY : AttachEnum :=
  (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 392414639433374577151376337346506604618712179539863666791)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 287344010043496346921358766263845734475121275682422887)) (.skipNonCanon false 27)) (.skipNonCanon true 20)))

private theorem sub_105NNYYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658720 6 13 sub_105NNYYNYY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 13884625154160156212600717170582733704534139338855)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392419129166047645761959376799190811805013167737692749927)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 13884402539121278410629583992026158173217949220967)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_105NNYYNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658696 6 7 sub_105NNYYNYNY = true := by decide +kernel

private def sub_105NNYYNYNNYYYTrie : Trie := ⟨16424116564346833405677752549725389721881009692968411989972740250117485787815015740207115845051898214844064511495371715801276770201208760057248498168076357384183070615413316635414810116700665163325911216515524002662304282102843496843768952004463551134620235630331344637415892909931064479308218603325268949755994947308057083636384301553940917898642863097613205920829478092568377998456014641778760030009432975387334808222550234982550192608685932911371702598527916114720411872562468623712819491651403010709960412608332786693104223150883980707402674424⟩

private theorem sub_105NNYYNYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658695 8 0 (.pin (.branch (some sub_105NNYYNYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYNYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYNYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYNYNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33685504),(1,67108900),(1,524304)]))

private theorem sub_105NNYYNYNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 8 1 101318708 sub_105NNYYNYNNYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,34603008),(1,67125248),(1,2048),(1,134225920)]))

private theorem sub_105NNYYNYNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 4096 1 235956224 sub_105NNYYNYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNY : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,16842752),(1,33587264)]))

private theorem sub_105NNYYNYNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 16384 1 58826816 sub_105NNYYNYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388624),(1,16777344),(1,288),(1,4194304)]))

private theorem sub_105NNYYNYNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 64 1 29360560 sub_105NNYYNYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33882112),(1,16777220),(1,67108896)]))

private theorem sub_105NNYYNYNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 16 1 117768228 sub_105NNYYNYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 32 1 58884224 sub_105NNYYNYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 32768 1 29564928 sub_105NNYYNYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 65536 1 12715009 sub_105NNYYNYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8448),(1,2098176),(1,4718592),(1,8388608)]))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 128 1 15213824 sub_105NNYYNYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 8192 1 117967872 sub_105NNYYNYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 16777216 1 113377536 sub_105NNYYNYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 33554432 1 210241540 sub_105NNYYNYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 67108864 1 404228096 sub_105NNYYNYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,268435712),(1,9437184),(1,2098176)]))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 4194304 1 279971073 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,256),(1,512),(1,2048),(1,2228224)]))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 8388608 1 2231043 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,524288),(1,268435456),(1,2098176),(1,1050624),(1,262144)]))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 134217728 1 272370689 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,512),(1,524288),(1,268435712),(1,1050624)]))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 2097152 1 270011139 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 28 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135858754964866232036061303999129401976233042209894835586819453297635592461401096729067735094477085982839425289023018412994399658962563771272896606678215236281493756253056616350336122347382769527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 22042699759259645758535413056180179174392162778915317784838141479338315307133978572760692368836794710367337761541370936411673966876306992826964610606875870583))) (.split 19 (pinCover (nat_lit 620105008011989766062969679401652836214151344428493556174092036152982210696754336082312198057698105296514682749280601664122281813975183903716063574818854592921638801557801869439257994737691517846462112791929611545300791028469139831)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228812441087971492598151989061886229341259217290373481889243280946887946750015184968527929172338006559875662143388879892882570079074800530685886703641323354785399)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071673544096821581825038783751721165974252565877191993238286021442406022488266770441715607509870312044225521157492877303008339977097503332328973105875710061792953347007141699649785817632658922473591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071653209156480557072484880600277131959471454584546276885375168463443152273064229321626729211301428998563065428087884246488896373366983695151802142277935165075947458123870155815505392439534646528119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50826882519790503560141896262872006913239343278902315699682443181065323101413657302807531656861421743834472202867018738703571820937573065135805559488196035334662013343941330551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 22042699759259645758535439684493768723473355327048501427898899938917075037638902006994331628194436426558074478600784548083673233233238740250974797936483960183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 117203550067158695910582650146654433491020636114636237757554586184774177503897341073868818299488490519432517471786433052973572417976641921051213380365833639109210549702950815713957648227529459575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 1048576 1 269223687 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117323561622940303908901764231630505907074541084735035074133393473821591037609925347607854574728418075924898653403632466879845771546159833856743261733554188950868225852547604360049661532327905143))) (.split 19 (pinCover (nat_lit 265927095470437290838499091564313018615533424690989730479626884637809349682415968206990236342207007741666666856749882273242496360173618676113815068015549024591401116305029501095424253157355637011156044941323929719)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117323839955775022393532759309481420657855593984374878245198948354380034340543911220059850175113266747291209376183666706430398829794779430361565250989039950176068080700151523969199893608360642423)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268557163421221084287690694259019327747459968938255595678427573956519166023526801208285140188502109498601397975852308363238810525695530364729055917359145118015004613436723127183864915811347728704549641828467738743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 22066109424978697079199303703474436751050934480335839953079178915202463083679495331259190511505878534076342701342928709566546033607504730433790307312553428343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1438382680205282738180038715109913504443880043143351162245725155884967849113914774602465533209754517368495961618562258266566633860942689410406331457307556029107422729707585172737473379850545094804466857694966757650435427136259674022040301504194939511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209723927903763671308704101581979077380477814580225049494992781896186184532004162661415436776287428488143714104860215159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117207196758771665710745077985202746769909328837666983881717101893850592453733898757520712113858196855655492963068033902622588205303483539631077246754518035792305245261410570070562283140336322423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 268435456 1 921091 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555348426644680947802285307854936765510335196702587803676944337528512588075423115209450027012122830753470714465423286244614629862606568317358713629672213623)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3272860343463362728641216684203081521894778052585925677015872097217525873077085190004606947964349885427721761291160576376959666466897746283815845566176928222898879724553594786953303292049928764487322987594480833272652690740813338228360503878439052219806280845051366263))) (.split 19 (pinCover (nat_lit 1426368837751849797575476025803696648805704937579701017550324453516980598843932819793013208301725784924658785981839701023073019525751934813042204210556633954851546857152856718508214487182821191038427547441213480967649070708354771648079254402795833975)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3272860343463362728641216684203081521894778052585925677015872097217525873077085190004606947964349885427721761291155540943303463497238989078888089830624885490453414615159467622359655523217268308086442724032630218376119078570843959425250374139383494774417619105058720631))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476972335171084339756383841332701517880628826887329617639330237441345028777901935687558529887302618668032944806358776389570962517955081810617351139062981768007987565307882376700646589948170831692661140511230329630893896207176305783)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384851047316114288803063902002946988587944215437072671104495391985267506142752251952962177309578977232559358609938125945180497325003923941386310924004804215417644746559477552252791)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503984123435985462920706334945141588595264627242499412709286920061296454967631235762880578069570806784661455708137491532706830113503401640838609678537354447223))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752631278001861603541496859932945952920565976378061920620476794828833919839982408989577536189192303716151112114668636177868003191393041687365523934803411364084520612385561650704831953639050359)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149695812736905616376021957479589772893897932972372689682489032438762533579141957841873480213296908663)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366127577332569149947127634021368275823305280154098566041083499065114526457230179800936954458394851462706274500919148523291870592930828423382827870693427575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710220776913550948717653191028575486774625706848600229518083281649863586070813537914326393879517198564694018977844322727416918991411686785839859337290836516660319136428034690538275275470510033527))) (.split 19 (pinCover (nat_lit 3288982613090364526523795868906790565162488642262153340925160768115207538940933515227834527266182146807201086980558098820461841600816400044949404595675539583267108431535386370933268829320659984112381422134918662197887556838703406727620491245817399728515362134403058551)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962192983185349431129579566759753374676646849160714492918902101903920743437595444274849485632726498536666867663913799770127996911407829277214082433450578017714103542300084855)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962192983185349431129579566759753374676671659009137485970265609554040455750634008037538308865711945303346199167162040834216837420267384508727898870289426211398374567407323767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962055498913576440134849079501853778599809583980615596425587496215358777963754587094694289987881154996646106699266876779904629093114321067817725719441481804189556439727540855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619635403225607635485956258929419931699446749418741847849990592095385690309004235408472651343956411323402919114550631969548539510344502604955603489080449727299582112236636535))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555348426644680947802285307854936765510335196702587803676935793710739206920500644643805872861864621922023817442076149778759451095070478169496573454406126711)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236901819048724095300027867077955660888234698340206402452100665075308866969925290900675127381408459397624094374062087358729562448758416247048167544547134332799351)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366187201631024695687517757082135100413516965162274420625101452531562403356432050112947004513378321611553509421360874749966358590997086080183577136106899831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368139113213866489464149695812736905616376289002985393333369593543556548976169975636340897667129957956894991729868529011063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809334549510729564979293226232652683930712742988098931748617993439100745009393128320266899599179449397531394056258631401921823804848378580924379445536775832767678888152677829118071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022676562089925267419506451984688353754756345037148707197479714205158028288092582658098406980195943839322696705663097978859153765008079832573912500396902765978705013657635191))) (.split 19 (pinCover (nat_lit 7583859134563622549533172443581802566119588211732735862724026297409012783805633962690087469399836049015406558994173965834177693533821938997014180747434983994257726976959406395766133522333250777274175341545034134062243227047373345250221886258442401767451742303493672470457869688189226103)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891386930563756027388840700045657898957976171068396471992402977756065483721649554680712997420516575607)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618587373692992870886067033145446284503893941663294130082060594340639199749729237647663181568136243932538458088805516239582255847580714204233272002875086039513033966027217375466348256412448651311418160111625889305803585326819117431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548163467854140626795329728325052981955465705541531764160475365768250432576967796646940535319296437104455827080989441679297304686257544754887317882260752759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419373451315849539167867756919542318250447265866997555963075912288091058030683090454428449388781395885269743397460681810060782639400489155407984783343360584581468752679010984781709978525371055403647316433754016634247685168911880799322592794217351799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199090139271407977696960320494105124120796102258721236722248396044651469503100219840583351489502734240894174477834674737579263381547279449578580741864909711806416133694809385307728952101832567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178038408638941932904102093354726928703103650027335166993000054858318985750538354771612971142204720226751253008568231477991474739874205332808036809698283627485767659598449015))) (.split 19 (pinCover (nat_lit 7583877565819804621397167779280203251710556118285377874719748624939152881136494757941003847740061767567620811931111460915816751192696316444925584820061570584862113182502989926951646631868422668950314466095630816461323698238175947160617383634491579633680572763876546506400686458339331191)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178279938548620331060859076049517032415765994199385939867486026225395740613314106212063619887050258271497080881813959918725408837646505931881597674508822642553624814481377655)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881480990342007058702540286106234701833157943896338907114847551678092513004842504701792540272529968228808869977200171233588344150517379689221582840364293762582218160944732407662967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178279938548620331067509902497248577508902910017115693540284883818765668700843288721155099357806937710290420932402329476944081628694468000682314015035877772487268757783775607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108702394570182807351568228776884220504649358496182810902957556311735248040834996359102747343226956445987902920353165722109663775393829969920924866234806238133992520385953403174485751767103976752874137623864383114967030920972919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178279938548620331060859076049517032415765994199385939867486026225395740613314106212063619887257960331566516807354990373084742772358308966875590436254599683867818990773012855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615601174444135246175012593967923559505803360200028460814447179119813646820409770513632890084596421758314506590343268731798699584049269886113315482220190367283248636160386108152888710918233244490482438041843091038282915883508107639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442807868416646022121226662987664937770700326145579812295201333741599968286673587906579399344025411510974603630305721835822578765655487410338390330590609042587128065375606851440013127688215136887))) (.split 19 (pinCover (nat_lit 7584168003241397418642384278546468476577286982834477961425945405628393381274195483080465342404209960039911032981313323620598093357488156358250408177836104857921083562429163477299870581687580032338992757710764614914730289086214135569318503389523135609568447038277711916412683776978062455)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136544070374775032686089905813133645723478531501548909411119416698702090953148387154553282250033047571634991372613987938526223235214746259009710157048118586593730737080336190071)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016439952527122835479299893742100675090123359614188411734485228396287041020539057798353008590291078543112849333758054163799065583191262604982586649430495783037029465964559491935745620737159739279991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136543934748000390661947559632265891457565264174692550695292626594218742970383274938094656794217745501730817605482009368310852693066641685281796975000300847517274663197304490615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7546992580529317053852604482507867664863076389582261724309541568279707314916513536171588400093444470279350588928251141673387623003994654094747254103557316771570505874261494060919757867896672562351141529661715433915387055794510875688861417350414485288894628091981704742578107628516871287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3272986300616747528292786590919533969520504273687601088991721759568221583479877945318555453087518698710302404775272069578844686199835075126904190850020516647383851430088495757638197049061009880676339103683174088582057382668226268875376277584849201921205532205137857399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419370089907261289125076760241406922415734535537366495825221620437445564611965691332405460305581253827673369357886913814613083890974833303600401672215208106081765749470419878850659485732346091136620484429138600229052774329348097842810717475476933239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419366623373257995710859712886017139339449079803064153359200345340271077560222985069968015735591681396649448872727585469464992039253820794697662977430165192006842651473899983307643109209446233737967222553543259880971672897807121930589323931566017143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 921351 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 269356807 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 270405383 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 272502535 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 406720263 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 415108871 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYNYNNYYYPNNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 419303175 sub_105NNYYNYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYNYNNYYYPNNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 486412039 sub_105NNYYNYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYNYNNYYYPNNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 519966471 sub_105NNYYNYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYNYNNYYYPNNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536743687 sub_105NNYYNYNNYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 13 sub_105NNYYNYNNYYYPNNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536751879 sub_105NNYYNYNNYYYPNNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYNYNNYYYPNNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536752007 sub_105NNYYNYNNYYYPNNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNYYNYNNYYYPNNNNNNNY sub_105NNYYNYNNYYYPNNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536817543 sub_105NNYYNYNNYYYPNNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNNN : AttachEnum :=
  (.split 15 sub_105NNYYNYNNYYYPNNNNNNY sub_105NNYYNYNNYYYPNNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536850311 sub_105NNYYNYNNYYYPNNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYNYNNYYYPNNNNNY sub_105NNYYNYNNYYYPNNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536850343 sub_105NNYYNYNNYYYPNNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNNN : AttachEnum :=
  (.split 4 sub_105NNYYNYNNYYYPNNNNY sub_105NNYYNYNNYYYPNNNNN)

private theorem sub_105NNYYNYNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536850359 sub_105NNYYNYNNYYYPNNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNNN_ok_lit sub_105NNYYNYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNNN : AttachEnum :=
  (.split 6 sub_105NNYYNYNNYYYPNNNY sub_105NNYYNYNNYYYPNNNN)

private theorem sub_105NNYYNYNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536850423 sub_105NNYYNYNNYYYPNNN = true := by
  unfold sub_105NNYYNYNNYYYPNNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNNN_ok_lit sub_105NNYYNYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPNN : AttachEnum :=
  (.split 14 sub_105NNYYNYNNYYYPNNY sub_105NNYYNYNNYYYPNNN)

private theorem sub_105NNYYNYNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536866807 sub_105NNYYNYNNYYYPNN = true := by
  unfold sub_105NNYYNYNNYYYPNN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNNN_ok_lit sub_105NNYYNYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYPN : AttachEnum :=
  (.split 12 sub_105NNYYNYNNYYYPNY sub_105NNYYNYNNYYYPNN)

private theorem sub_105NNYYNYNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536870903 sub_105NNYYNYNNYYYPN = true := by
  unfold sub_105NNYYNYNNYYYPN
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPNN_ok_lit sub_105NNYYNYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYYP : AttachEnum :=
  (.split 3 sub_105NNYYNYNNYYYPY sub_105NNYYNYNNYYYPN)

private theorem sub_105NNYYNYNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNYNNYYYTrie [658695] 8 8 0 0 536870911 sub_105NNYYNYNNYYYP = true := by
  unfold sub_105NNYYNYNNYYYP
  exact sub_105NNYYNYNNYYYJoin sub_105NNYYNYNNYYYPN_ok_lit sub_105NNYYNYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYNYNNYYYTrie) [] sub_105NNYYNYNNYYYP))

private theorem sub_105NNYYNYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658695 8 0 sub_105NNYYNYNNYYY = true := by
  exact sub_105NNYYNYNNYYYPin sub_105NNYYNYNNYYYP sub_105NNYYNYNNYYYP_ok_lit

private noncomputable def sub_105NNYYNYNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYNYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658694 7 0 sub_105NNYYNYNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNYY : AttachEnum :=
  (.split 0 sub_105NNYYNYNNYYY sub_105NNYYNYNNYYN)

private theorem sub_105NNYYNYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658694 7 1 sub_105NNYYNYNNYY = true := by
  unfold sub_105NNYYNYNNYY
  exact joinPieces sub_105NNYYNYNNYYN_ok_lit sub_105NNYYNYNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_105NNYYNYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658692 6 1 sub_105NNYYNYNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYNYNNY : AttachEnum :=
  (.split 1 sub_105NNYYNYNNYY sub_105NNYYNYNNYN)

private theorem sub_105NNYYNYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658692 6 3 sub_105NNYYNYNNY = true := by
  unfold sub_105NNYYNYNNY
  exact joinPieces sub_105NNYYNYNNYN_ok_lit sub_105NNYYNYNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658688 5 3 sub_105NNYYNYNNN = true := by decide +kernel

private noncomputable def sub_105NNYYNYNN : AttachEnum :=
  (.split 2 sub_105NNYYNYNNY sub_105NNYYNYNNN)

private theorem sub_105NNYYNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658688 5 7 sub_105NNYYNYNN = true := by
  unfold sub_105NNYYNYNN
  exact joinPieces sub_105NNYYNYNNN_ok_lit sub_105NNYYNYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNYN : AttachEnum :=
  (.split 3 sub_105NNYYNYNY sub_105NNYYNYNN)

private theorem sub_105NNYYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658688 5 15 sub_105NNYYNYN = true := by
  unfold sub_105NNYYNYN
  exact joinPieces sub_105NNYYNYNN_ok_lit sub_105NNYYNYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNY : AttachEnum :=
  (.split 5 sub_105NNYYNYY sub_105NNYYNYN)

private theorem sub_105NNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658688 5 47 sub_105NNYYNY = true := by
  unfold sub_105NNYYNY
  exact joinPieces sub_105NNYYNYN_ok_lit sub_105NNYYNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 27) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 210624608445808666631241545909956711030030236049811234213234475127)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv)))

private theorem sub_105NNYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658464 5 29 sub_105NNYYNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNY : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658448 5 14 sub_105NNYYNNNY = true := by decide +kernel

private def sub_105NNYYNNNNYYYYTrie : Trie := ⟨16460839899134826221369474773644728805685957450175002271886417199533476459126063686377070886688873141465590415191845810483988039337305850825258149689803779645038784718803437658861245307480591569847050688352162882726280781326469816519940383380643564602994437859345503801137027380989836086289141768784977248981444687733521031761171946537039592898390214854610161087015292677335103031770129123353232776568023701323192060945309851268601170663591278374438111164918211256161957010006322778489800033613967096485725846458149686854875594135105393238105780720⟩

private theorem sub_105NNYYNNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658447 8 0 (.pin (.branch (some sub_105NNYYNNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYYNNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYYNNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYYNNNNYYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,33587200),(1,16846848)]))

private theorem sub_105NNYYNNNNYYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 16384 1 58830848 sub_105NNYYNNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNYYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 32768 1 29564928 sub_105NNYYNNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNYYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 65536 1 12715520 sub_105NNYYNNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16779264),(1,524288),(1,33554436),(1,67108864),(1,4096)]))

private theorem sub_105NNYYNNNNYYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 8192 1 117970948 sub_105NNYYNNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524288),(1,67108864),(1,34603008),(1,134217736)]))

private theorem sub_105NNYYNNNNYYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 4096 1 236455944 sub_105NNYYNNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777232),(1,33554688),(1,8388640),(1,67108992)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 64 1 125829552 sub_105NNYYNNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388640),(1,16777728),(1,33554688),(1,4194304)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 128 1 62915360 sub_105NNYYNNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777232),(1,33685504),(1,67108864),(1,134217736)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 32 1 251789336 sub_105NNYYNNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 16777216 1 113377536 sub_105NNYYNNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,1024),(1,2228224),(1,8912896),(1,4194304)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 256 1 15336960 sub_105NNYYNNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,1024),(1,2097152),(1,268435968),(1,9437184)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 4194304 1 279971329 sub_105NNYYNNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,75497472),(1,134217736),(1,524304)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 33554432 1 210241560 sub_105NNYYNNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,512),(1,1024),(1,2048),(1,2228224)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 8388608 1 2231811 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,524304),(1,134217736),(1,1048576),(1,268435456)]))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 67108864 1 404228120 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 27 (.done 7 .triv) (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 17 (.split 18 (pinCover (nat_lit 618612613239382438227764888983941033641606254558171591453541272791478997900799049050495856981754361819502490120658924301628887895332670866997585174626307280254754950100625390969139094959979398693721359243001006172137216786794875255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 16 1 134614030 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 11 (.split 19 (.split 20 (.split 21 (.split 28 (pinCover (nat_lit 722349296770353977849670556909072275964345250055554377516748356098559741398612472318094469802918851346888648233481682241934238895343342312104332671585570711765171557329462409358161649056830728274626677150778848007348102883844360567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 134217728 1 272107523 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 9 (.split 0 (.split 1 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 135827605770316438912431908302462067707100237468351613145694220253743603606333711982537409748292200032373513531039540094680421383211419818964766166040752696238070271694989053537185777428134627191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 10 (.split 11 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 20420491755894879696216077517569894781860037522271538617771814421711722944122195726798422271836458117582837059102779565161257242495809965892743816481347116078706187035862880679233627251881239104978573415904321004911494424391909763266185769229745012092483534053760425234632900793584634215080797591618784631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 2097152 1 270011907 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1665624076168348674131240293240618676149146735233446096040592869385965521890171093066457970952640426701714052227411986134580987199987716703280057420493996697796194381711509526929161256078370539323772808195678661095650877306133033474225257255234898551))) (.split 20 (pinCover (nat_lit 313268960376213036004266687388028202486537656545595050078097494125382762738989562414122893013829114522460762196571134608840044875548455362198874913727980326631113264098200860485359558714594581032973674501797578871)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 616220130304451975716121825269807359135994156280479753024009395851555328578036656726420783200660104525807333490026606182132040952567991186019097947405849438376476809216268287595766065567119693040851925907582175479797874813984573815)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623800530568820263802113986501743981269733779019533736502272311293185175499597805861519544745861572751007102421177238740746063282181048411656423477933694986018834520750203513551101306524596758173997009164752634810944901033327855991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 623800785052041720418257295693266466394553731729815761584384891475303017432247654970892543894053565377815881398258577123790849046401325642645979156419965486739247855721464561109367059604837294853563478569994286608778272300105533815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115612972587134722057813751911590609508410661928245871250678264412457531568835052932807493620832788658725024549479362868293695001704320679030270975277849008487949391041621208344935275205092181879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1417410919648273662328888015391364154627643475951823921095735971672351246296669927808711725426481721245359153740900991490167872648167847179979175819314191334706705442104308216315252541176526718901993260423560504532858963937963165109855977730002127479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1420906879599272144727970608410366292322002157876480097477801248368838424411190000285493387558682501887057782987461317282004384060479184102276309462026462647327553090000435205693492739820232713215032501875767372535361362607657178593353314011929643639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 268435456 1 1838087 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117484242677873836745589207595075171082575286735804553479092450020800574436898746882463771941413545712647819392736863745841991297948178514457658906069203800796747449813903448905883914269425665911))) (.split 19 (pinCover (nat_lit 3297028126745206004871070486143770523446841680239096258694012155908472543550462328867238278621671700978142862833490707838493986870540840324283373783547471046149769647306655475822202457617739210268897283464204859792398477012635962112371892039756533521300347735556426615)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 312529344533091490573659706833959903272707483444878644827641954101976742255034385219732491890173824041514815036187440894595758850304195260237196624800114286468162015086195323517312477874841435733462327400636418167)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400984240491002785870206356944949654738151837441971666662049030695837409697622473101763283636212372576016285040868859629157674284983690902922294301582820574992580532612939547477879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 3297044854949158846555773147403109340729282851367616538281803847047500058932214616958338172752796917772688769761829179540303768065339683702910343088794833937442747840451587825379025313598678460157281684109226200102855690352911245052305740010520142430325334224184544119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467609786412812632999896628157134840384891413114633843124880751276728696651822864657032778928307704865096591816577398721966022337985561198818168425308945170719915932903271595837303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400984112945669548657669437548061427851761164222740603608992617488857288024105461442738493576994595467384243925540398315934647734068592680887526153596592382248647914260546903410551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266296336631307436144615618440623379801001523029745819708905305165514535316188246040470906895247821206296677817428117139638412616800140810161276990262645657425466876041911255194567619836700712578524730058844735607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 1048576 1 790023 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3288966991931705105926284933840917519211973870580027245070916498315808587271877906215993463830976471939690267823379442164865731593849566905657648668207652665735646219932330713975945450372767479958415180806997979199677509522134594942194590521094301266188890830328040311)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198541911852467610260150260620080686499083176285496427431561337859280857322559783463298907076693713464092995719352262640094978942646652935728821527001279462419952398783339145411768055208413047))) (.split 19 (pinCover (nat_lit 1436849943007183131262760613678536856163709363424850886252524194052267135745297605720557402563936466132853600344749795716459264285611314268359622115437347576824868945218713120649093640014288629619098799408683818918927626445504115790465735124254198391)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198541911852467610260150260620080686498402296654036710066506392195940681811999144584805406534398656456927177131318851913130233568099207378337846885427831399164683718564621433060826064553576311))) (.split 19 (pinCover (nat_lit 3288966991931705105929780893791916001710930112921556498790564539020102240855842402853415037538241315211326709007914933162689315439331652634681902957858535411073624263735820227891557090568212548527512719956734353190283440319687607538712865640354515331070336162100939639)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754813025539189135407799925822596509853831040678589620690046636749932882138124080298033615147808777559530026900195191)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270241438557483126268298693594328828304963496188314068818277257997708044888843701763990094783761885528887807487721158847000692171046001258573637000059944275587336708967734046309349851607732888405500048979759532151))) (.split 19 (pinCover (nat_lit 3288966991931705105929780893791916001710931821246672512235158533450615938016966207244087281502452574629914626186365171898595640002136058681380503172137285788945561210982114499565737613150636581923802151723747770373074246970211577794755280528483967046219781962514566007)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094743899552480243833716950655169833916011948907161729976143530321930317836121007077270213572869361169582577213005432695)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754659109103941605577474510666960567028946000901306613086836380622343050682579092776710776649830203567794099412076407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618589085274549980464760037050186260368771001721704597958391640541144238780644764421691323640103512483407459308569654749342473293241061071687942530487942557194115706818183557485047011944926795311408977528487659403813799450840795511))) (.split 19 (pinCover (nat_lit 7583880118492455339285169141871701300350939249395758388422813499233132447269944677361620547602238420573837365068905839864761699962578857657186850022401501295293705562696333995032261706600801995013348076176661810531828623807455636979365970737847400953152109797122681025724654019322842231)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 618589085274549980464760037050186260368775461581202681788365917275397018545783165525460222510619474056266215920829132217906951323595155112774150102996273343607250386605997195188816644819351760841720897413034171259278266355223234935)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17615811446683376788446673530418715548658237176146960623930286419327070275512156182268699785358188347031255117086228479702548083695701609710313745691403581997431057168852678949781879390006491470671347746235196500094770754680783458910729104720073553749909011742560466971497440049139483970108441044327599479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618589085274549980464760037050186260368775461581202681788365779791125245558219995061924354385679326074191477515735950923580477812786421690642581835137408201612581436874451665092468529005625740041293193472501718983711250150488934775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198541911852467610260150260620080686498402296654036710066506392195940681811999144584805406534402994137631471596664759992423214979843858372410191418563187556689701804054303876887024451344992119))) (.split 19 (pinCover (nat_lit 3288966991931705105929780893791916001710931821246672512235158533450615938016966524261234226089330166892289941919000059095763376448095919594009526719326398207140855309067803304489620246013813790210537635977105278072187556631824746833367952134268418901832828902578326391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094743899552480243833721288335874128381357856986454711387888181316002662369256363234795231658359043613408775599796848503)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754659109103941886703749870001811416649604141415801325377390106839814790038830449979016390707061872225996823034136439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754659109103941886708087550706105881993457847112052941002371312680106131370874824885813726044187008856939886539769719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1426369317856214664372137092641790339668115384292068895399666537867700883405834758610234587209895150954897917596490958301518020153920721748915395476078012295299939037503560666245814185200998727525301112131331345507424775327427975115741773020666137207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198541911852467610260150260620080686498402296654036710066506392195940681811999144584805406534402994137631471596666840631526698005230375663547066279407426001726662532939387880349666640393209719))) (.split 19 (pinCover (nat_lit 3288966991931705105929780893791916001710931821246672512235158533450615938016966524261234226089330166892289941919000059095763376448095919594009526719326408360660762607498664769461989802064683799096283184880926018627866698045689401937845676102124519820531229494508260215)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094743899552480243833721288335874128381359937625558194413274698607139537230100601679832192387244127616871417788845066103)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467609641586501191608325780289146735184385516069761548714562381938520426109917765624823837983580748062332155441454569353648098222623255150428418152957949994728842841387215748204407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754659109103941886708087550706105881995538486215535966388888603816980992215113269922774454929271012319582075587987319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618589085274549980464760037050186260368775461581202681788365917275397018549214725549182253981756233575947100457181094353454305492940068867455369384789469099667762484461519443255132358170655247198314503830496176972405018921031305591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610260150260620080686499241102997310096420697272055752754094754659109103941886708087550706105881993457847112052941002371312680106131370874824885813726044187008856939886539769719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117202997488253777365824545049043568275017105215933343641517434546775427652146478485339147116103802361185299933028348427379916844627744008294240745152476872373794538219025750707025872856653301623))) (.split 19 (pinCover (nat_lit 3289092949085089905581412253658695948669858333582375082795390482383934477335793170861402023404966219610916762383065982836184769257045278370524275887706699358887326801194196385198527162474186427852194318946635047712125292551479762426202423602171058212502759260187265911)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568275017944022276617027871625426635239724429223240306821953403120655383542589813041524373948341035788331237833216103170048051900068073330490443547624005105158007)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1412432848557929709637176909628323272894281584597954257788730925681168852644848487027506886662640918474930334572576349737921315872428133057588822390257221407840981858169241464840648127005392636235683683124418411871448309081419065714844987119918713463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568275017944022276617027871625426635239724429233999863445651456107454598374567313677125234605682588902521234510659865284559641990650141015633838995788291848079223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618589085274549980464760037050186260368775461581202681788365917275397018549214725549182253981756233575947100457181094353454305492940081748953847060409772671813841368975565959737194885802284502592085779490902610033595365065585985911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568275017944022276617027871625426635239724429233999863445651456107454598374567313675044595502199563516003943373785004440321196953689412130549835533146102799861623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198254876382941544251759924199892100059554774621224049405975460111373203023320533223451482458259574126850590853347492860712204188945625358197357169713051067064224767223452940502196812164171639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117198541911852467610259908730710402284464996437973373086589517354059370171048368448733460621727124979248354883057943710686280280751590411614239131558112517728946109843062580045002047643039369079))) (.split 19 (pinCover (nat_lit 3288966991931705105929780893791916001710955511154232430372771030363194568627790231241196868395534132105345653593886403250903513634603933731505751522376676308439087567496515732892404424017209234391806588107105508216538110398014266705657320849266611587428770369913228151)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610259908730710402284464996437973373086589517354059370171048526210672332904309908518373755848699155455736093667793913251460877224780049176482370717745059677851766996055891183479)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467609641586501191608325780234355802548311147505729329464861453781498026299877099709367516546659205974977180006826142883163666590756167420368294664009800109034825511879529196423031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610259908730710402284464996437973373086589517354059370171048526210672332904309908518373755848699155455736093667793913251460877224780049176482370717745059677851766996055891183479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618612775182109898602382797789395758257940648205107985039558322468161312068441137257732275277782860799714568985675337477497495163884152873369978710818281999544801356286575684667878481342582699667525341221827528684610383905180223863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50579431325545322040879648367644273381924198102388523863166676122144312811973486554019365538605236168830055374436282867682654375185864070405894819019173108831364898879624513143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198541911852467610259910617720407743520749015600651027173153096416746440825872665227327862786705474964479414132559904956542340013860260670854208394130024347522197543786458065272554929261709175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824180894839164616808881321898246537685732400196537951875205201181845739258142693334951744594309943357357416141668608379662281855669301962484902079435284259900101184204113783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 921103 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 1969679 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 270405135 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 272502287 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 406720015 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 4 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 406720031 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 473828895 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYYNNNNYYYYPNNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 482217503 sub_105NNYYNNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYYNNNNYYYYPNNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 515771935 sub_105NNYYNNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYYNNNNYYYYPNNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 519966239 sub_105NNYYNNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 8 sub_105NNYYNNNNYYYYPNNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 519966495 sub_105NNYYNNNNYYYYPNNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYYNNNNYYYYPNNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536743711 sub_105NNYYNNNNYYYYPNNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 5 sub_105NNYYNNNNYYYYPNNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536743743 sub_105NNYYNNNNYYYYPNNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNNN : AttachEnum :=
  (.split 7 sub_105NNYYNNNNYYYYPNNNNNNY sub_105NNYYNNNNYYYYPNNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536743871 sub_105NNYYNNNNYYYYPNNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNNN : AttachEnum :=
  (.split 6 sub_105NNYYNNNNYYYYPNNNNNY sub_105NNYYNNNNYYYYPNNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536743935 sub_105NNYYNNNNYYYYPNNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNNN : AttachEnum :=
  (.split 12 sub_105NNYYNNNNYYYYPNNNNY sub_105NNYYNNNNYYYYPNNNNN)

private theorem sub_105NNYYNNNNYYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536748031 sub_105NNYYNNNNYYYYPNNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNNN : AttachEnum :=
  (.split 13 sub_105NNYYNNNNYYYYPNNNY sub_105NNYYNNNNYYYYPNNNN)

private theorem sub_105NNYYNNNNYYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536756223 sub_105NNYYNNNNYYYYPNNN = true := by
  unfold sub_105NNYYNNNNYYYYPNNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNNN_ok_lit sub_105NNYYNNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPNN : AttachEnum :=
  (.split 16 sub_105NNYYNNNNYYYYPNNY sub_105NNYYNNNNYYYYPNNN)

private theorem sub_105NNYYNNNNYYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536821759 sub_105NNYYNNNNYYYYPNN = true := by
  unfold sub_105NNYYNNNNYYYYPNN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNNN_ok_lit sub_105NNYYNNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYPN : AttachEnum :=
  (.split 15 sub_105NNYYNNNNYYYYPNY sub_105NNYYNNNNYYYYPNN)

private theorem sub_105NNYYNNNNYYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536854527 sub_105NNYYNNNNYYYYPN = true := by
  unfold sub_105NNYYNNNNYYYYPN
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPNN_ok_lit sub_105NNYYNNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYYP : AttachEnum :=
  (.split 14 sub_105NNYYNNNNYYYYPY sub_105NNYYNNNNYYYYPN)

private theorem sub_105NNYYNNNNYYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYYNNNNYYYYTrie [658447] 8 8 0 0 536870911 sub_105NNYYNNNNYYYYP = true := by
  unfold sub_105NNYYNNNNYYYYP
  exact sub_105NNYYNNNNYYYYJoin sub_105NNYYNNNNYYYYPN_ok_lit sub_105NNYYNNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYYNNNNYYYYTrie) [] sub_105NNYYNNNNYYYYP))

private theorem sub_105NNYYNNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658447 8 0 sub_105NNYYNNNNYYYY = true := by
  exact sub_105NNYYNNNNYYYYPin sub_105NNYYNNNNYYYYP sub_105NNYYNNNNYYYYP_ok_lit

private noncomputable def sub_105NNYYNNNNYYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYYNNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658446 7 0 sub_105NNYYNNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYYY : AttachEnum :=
  (.split 0 sub_105NNYYNNNNYYYY sub_105NNYYNNNNYYYN)

private theorem sub_105NNYYNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658446 7 1 sub_105NNYYNNNNYYY = true := by
  unfold sub_105NNYYNNNNYYY
  exact joinPieces sub_105NNYYNNNNYYYN_ok_lit sub_105NNYYNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658444 6 1 sub_105NNYYNNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNYY : AttachEnum :=
  (.split 1 sub_105NNYYNNNNYYY sub_105NNYYNNNNYYN)

private theorem sub_105NNYYNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658444 6 3 sub_105NNYYNNNNYY = true := by
  unfold sub_105NNYYNNNNYY
  exact joinPieces sub_105NNYYNNNNYYN_ok_lit sub_105NNYYNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658440 5 3 sub_105NNYYNNNNYN = true := by decide +kernel

private noncomputable def sub_105NNYYNNNNY : AttachEnum :=
  (.split 2 sub_105NNYYNNNNYY sub_105NNYYNNNNYN)

private theorem sub_105NNYYNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658440 5 7 sub_105NNYYNNNNY = true := by
  unfold sub_105NNYYNNNNY
  exact joinPieces sub_105NNYYNNNNYN_ok_lit sub_105NNYYNNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYYNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 7 sub_105NNYYNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYYNNNN : AttachEnum :=
  (.split 3 sub_105NNYYNNNNY sub_105NNYYNNNNN)

private theorem sub_105NNYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 15 sub_105NNYYNNNN = true := by
  unfold sub_105NNYYNNNN
  exact joinPieces sub_105NNYYNNNNN_ok_lit sub_105NNYYNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNNN : AttachEnum :=
  (.split 4 sub_105NNYYNNNY sub_105NNYYNNNN)

private theorem sub_105NNYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 31 sub_105NNYYNNN = true := by
  unfold sub_105NNYYNNN
  exact joinPieces sub_105NNYYNNNN_ok_lit sub_105NNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYNN : AttachEnum :=
  (.split 5 sub_105NNYYNNY sub_105NNYYNNN)

private theorem sub_105NNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 63 sub_105NNYYNN = true := by
  unfold sub_105NNYYNN
  exact joinPieces sub_105NNYYNNN_ok_lit sub_105NNYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYYN : AttachEnum :=
  (.split 8 sub_105NNYYNY sub_105NNYYNN)

private theorem sub_105NNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 319 sub_105NNYYN = true := by
  unfold sub_105NNYYN
  exact joinPieces sub_105NNYYNN_ok_lit sub_105NNYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYY : AttachEnum :=
  (.split 9 sub_105NNYYY sub_105NNYYN)

private theorem sub_105NNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658432 4 831 sub_105NNYY = true := by
  unfold sub_105NNYY
  exact joinPieces sub_105NNYYN_ok_lit sub_105NNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYY : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 392318858463196542583465862617620212997668633697481588839)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 4489738951078194501166060371672270330343728208871527)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_105NNYNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658240 6 11 sub_105NNYNYYY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 13884803560121744457467008421703543755245140050023)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392345050033045378860947845663275966503026513571849699431)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 392319618442804037657371463719985264319302370087173029991)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_105NNYNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658184 6 7 sub_105NNYNYYNY = true := by decide +kernel

private def sub_105NNYNYYNNYYYTrie : Trie := ⟨16424116564346833405677752549725389721881009692968411989972740250117485787815015735887835976009407815840897118201845786627032260529940266491582159784716961024617732058662969636189287480615934943459162729549134284427124755587150862684880183935268049256040688186492679216589227694201099889457572609217740642596995140993937583261945468993975837051450625777359452598748770801800660678150676342182296838540822512981629170465600423077504315975419856167858855820738704905605170882924710799469014821955727023490064013889169723689582963114299176314426421496⟩

private theorem sub_105NNYNYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658183 8 0 (.pin (.branch (some sub_105NNYNYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYNYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYNYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYNYYNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33554496),(1,16777224),(1,67108900)]))

private theorem sub_105NNYNYYNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 16 1 117440620 sub_105NNYNYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 32 1 58720456 sub_105NNYNYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 8 1 101319172 sub_105NNYNYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 64 1 29491584 sub_105NNYNYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 128 1 15270144 sub_105NNYNYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 65536 1 12763137 sub_105NNYNYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8396800),(1,18878464),(1,33587200)]))

private theorem sub_105NNYNYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 16384 1 60862464 sub_105NNYNYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,33554944),(1,67108864),(1,134225920)]))

private theorem sub_105NNYNYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 4096 1 243280384 sub_105NNYNYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16778240),(1,34816),(1,37748736),(1,67108864)]))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 8192 1 121670656 sub_105NNYNYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 32768 1 29491458 sub_105NNYNYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 16777216 1 113379328 sub_105NNYNYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 4194304 1 279970049 sub_105NNYNYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 33554432 1 210241540 sub_105NNYNYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 67108864 1 404228096 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 8388608 1 2228995 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,524288),(1,1048576),(1,134217730),(1,512),(1,268435712)]))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 2097152 1 404226819 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,1024),(1,262144),(1,524288),(1,268435456),(1,1050624)]))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 134217728 1 270273537 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 28 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 21744322034658899378812299729310793249417166770618200597803587535415334545173017619515890767423955875393525567229686071119694874081005026272893282083597321591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 50827005144085228812493029085151156067658512289687144178709553719108243916889144166513312934760118616945469741935756664065922486763123918330510811234484145225964507485434873463))) (.split 19 (pinCover (nat_lit 1429864797702848280072917845520823967076935094321003686024336779351893207737158844524403651420075626962169639661655464320024779698261408839774099233609155188266955072025174767344094633834379973419385832954554278988610902855403059062228311884073470583)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199094490757386154768994545521353343424319283522991201415787765743786323114976212837219782639968183052948962820119318907270451984559682381776993265140254962601030419538584120992596513663813495)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228812493029085151156067658512289687144178709555265287693084121666598939747076883310094744117069147015319005680563361922977827177469959133115143914644022890661495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228816317606284380410030159739653432586400313773376825602543635615440498382951602182129404511858912511484937729517681037194944116420138075822230303279338574906999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 117198811738384634163417680723039701412512640097587786271225492600658058568024862091180036520965714223316659840463177237399837844276970713840636353335381099615249869279743320498516058315604690807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50827005144085228812493029085151156067658512289687144178709555265287693084121666598939747076883310094744117069147015319005680563361922977827177469959133115143914644022890661495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50828937442330818885584506576266070701209994375246246131517071634496257044545518377095548844539672966746721357161460462965626398596713164169464877813011651093417056580918118007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 1048576 1 269223687 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117323561622940303908901764231630505907074541084735035074133393473821591037609915343192182070980956417526846231702255598986106761118798791730626128660637695808845253648201320966684734604727289719))) (.split 19 (pinCover (nat_lit 265927095470437290838499091564313018615533424690989730479626884637809349682415968206990236342207007741666666856749877935561792065708241568843656258612825413416002318855377385762303202380512739363390700574260856951)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117323839955775022393656424510218424624801821094168506710675711393472747858412329722348761599384783335506132148388764961769307005196429162845564686212591272351988148367082033258078598659597469559)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908778099030893501936148704482561194283425607704170907905217076462937580745351545043147761740595222724806720169032539371791213919234088107759015143219642530898602708025496569719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50880984158131532762342210288709261478635729481186257519352183214225777231786235472200801600503470936171279809402883245300870227747623631812321563731293757699758494259780060791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209713923488091167281347040720517312830662167197868586872826125904014309436166292158634680589463999345887069446829770615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209713923488091167561242443183926655679100946686486039067631739770069051459087669519392464571941145094778787177259599735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117207196758771665710745077985202746769909328837666983881717101893850592453733888753105039610110735197257440541366657034728849194876122497504960113681601542650282273057064286677197356212735706999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 268435456 1 921091 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 1436856664255782383493375400207105519798452748253731727855830414491117220536678210310098779251375905356594610157664112735560771360450100392806210206270214538992742574193772903287273774597074756257530960409741305501739981947539828218748926942272555639)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 3272860343463362728641216684203081521894778052585925677015872097217525873077085190004606947964349885427721761291160576376959666466897746283815845566176928222898879724553594786953303292049899121260165386065186010727166306446215761060450222293886497799169067552952879991))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200976551569944159326006526785644582764613027752688385099174747116376444942147264690105984992437914766074774387245261259382120820285138230118095214084021194146178400992220736508233353381890640689026734830219955319)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503769663988693381508405190911703002435917820554561289874358911702841107383925075423103034366080304655216445983230436630340102239568598448010435782153731639671))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476972335171084339756383841332701517880628826887329617639330237441345028777901935687558529887302618668032944806358776389570962517955081810617351139062981768007987565307882376700646589948170831692661140511230329630893896207176305783)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433173230834604767113879776106981578700698777948514255545192916757384879503696949982954110447656526409867797797934194848331435749025042993181397277620790440416172482343333342915551923796585648228471)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710220776913550948725604231648798518106934915868706289776576730375456091794527089394980402102978038675614630571955339497117277113623050613743695210585458587218811668423925908053625135778608253559))) (.split 19 (pinCover (nat_lit 1436856664255782383493375400207105519798452748253731727855830414491117220544629494347183908344327471023322763567555478979889172004349442354971759326436396487717614392343491246043616443399020740589761510559448240729044374235445258078485048873267497591)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696674913233603408380763438788586865813633170095574753220216632453582557928966898435555195461079743683924791290865325123047544146917653255098968565473640271573521259908371457837687)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696674913233603408380763438788586865813633170120384601643209683817090208048679211409501047074795440134408355001175662247771705024440349308227589820186207927098337207063866853886583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619618420135558503984183060283918466446725068202355419853872501100431064017763273463848673437422851475323251001758644076688456538019206161438064199871221829320423899220478327))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954168741099402722743824013543059158981182916444654551250244612487536160069799296982371687142216208908026811084930832879324951839829920887)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880539024904299322182268389520069078875004372517422390635791506760511625064681760844388281054103406967)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366187201631024695687517757082135100412550538755116920772059276058295376230840809505231612245827488944378005146673505136553907895339996702376009194841639287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696674913233603408380763438788586865813633170120384601643209683817090208048679211413904434411542550665595748381765432280902866398165831727522711645422647643255213538883687454149239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619635403225607635485956258929419931699446749418741847849990592095385690308999897727768356878608422605006454677419463684339320116364908002393624674705683280010741536397003127))) (.split 19 (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190419089122308261685555402412016347109954509102940374217492726421354647827364273415896506003834823769313289934372802075850558132823952060540357434320200891558841846738937449591)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880603039851706916722813917665714232571142109235280401687409577815103867350975200373528568830945200503)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50208679140400208958804327348565876481621093338373501250674142741707600689499917696234756009367810154042515315665164332352018889369211267851770333366687141351683787874500216439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696674913233603408380763438788586865813633170120384601643210332050601624801832574197865745976689459345798881825286632788330328975056860877880393564608503793448593872065416189774455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140940042978708570159387412374406192728358472467507818880675730160523100194263125308221751067083212977916185461698641109814060027763949838560731935757896055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022676562089925267419506451984688353754756345037148707197479714205158028288024230029986517974302426975281078572394192975791923319410414175419691399728696789549576660976208247))) (.split 19 (pinCover (nat_lit 7583859134563622549533172443581802566119588211732735862724026297409012783805633962690087469399836049015406558994173965834177693533821992982385846909586867427502192934192895212606604877637489356190317304719855631340329360105049811799774306542122592771000802173131307802939705421002706039)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891318577935644138382947183181616280824707266065329241546805312098911262620981348704283869067835148663)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761046784245186723284427536363570833384489870356713762832428147464669936674709233004366888347426610058140820758198956036890276345556881307410879129980373964282877684483702779349367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419373451315849539167867756919542318250447265866997555963075912288091058038634131074651480721090604905375803655954130535653288363114040636061993006804200695502080346790027754482068100736734883307483189728376087192740217164803098314672453102315571831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761048022793610207747442548223092152596172535719851385819806544710964142550118891318577935644138383154885241685716750248296519688575481517115133905255382727125745598063244126783863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50827003256929008380415400576607518210478741849545182664058140692476213567124904774293519880435413818037616267851035882502034168557262367731428702745606565918390372033758627447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831597514339632373503136481549061753712816662398421914289716168412732073663210451842753022581322586016854799739690418583447321408327410226925883859903445252041145259202775415))) (.split 19 (pinCover (nat_lit 7583877565819804621397057566290510474971925660740560290009766153126580197495151081467326866760276207204178582751907911750869248361003724201089678538362165586637106853350335030847121987647453736664623420343782761923777788856226500592516133942470315323321336603001173073280445837214223479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326168124061600627612936147024181255506099710825999444724713984267109002414085704055)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891810643901112759392980885140622896167982953609351278201594848394206067417930417442242239524470413240191524122365035624680452673594493740092134112432444635949819145450684693416311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419376917849852832582108656125219479842239043840340336329330579244075852564644939382506680843258653920998640923021885615941415756200551856116546952119607266122505635326899135896245370442978919431318760554242140796667632025543564857370173194226961015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687164202139779808828525986203283203671326375826121670063538477177478540589440811513860993437486459761308423196590377339255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615556615163435919243933070988491543453679081463905881490178279938548620331060859076049517032415765994199385939867486026225395740613309768531359325421909971613170052370223822087875523378378714364313611621879833236578978414933379447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615601174444135246175014589400669189697154147546245361335897451533352271489340563953388629326673311280826751235018880000935876808889058729861258828189685006546135295968559894877097745312931693369859033702251816413525239058687134071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 7546992580529317053852604482507867664863076389582261724309537080989303262567908103964416749152680673698417150656002157715826403268027152863052234462658641830746071349790870347505374678289870938318083685614877811117099973678776040589900037019276305967610845632605244264814099539436309623))) (.split 19 (pinCover (nat_lit 7584168003241397418642384278546468476577286982834477961425945405628393381274195483080465342404209960039911032981313323620598093357488156358250408177835741433013596370742259096239098211134235804785774947928990719474180808212914820996404161784217441618508909582692156904638772818215439479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 7546992580529317053852604482507867664863076389582261724309541568279707314916513536171588400093444470279350588928239530783377639425419907329576210176323098869931595041634700933882755766913746014091776476325101497821281560843045624545082440656411823898728253962890060704382917022323379319)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7546992580529317053852604482507867664863076389582261724309541568279707314916513536171588400093444470279350588928251019049092897747818944878799820898578129147325738179197587589260497700280653438903159485118983102790916479705878606769744122722136384818244004201227110995415444824483499127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296144493180613217767799997443278071530481032569871456690090483238920261673340331325137882195682652972547967707063460004809290637663302125015917936679376037955136894784679558318711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7546992580529317053852604482507867664863076389582261724309541568279707314916513536171588400093444470279350588928251019049092897747818944878799820898578129147325738179197598348817121398333627290912881334354166955357395795889393169268856714555477032011783200828381307891913186735928446071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615580305070995837381535213776844313818898677840354371527096091805917148609134785021726091580875353049176251199052650921928963991674534194689152102466898293691702904424148094886840792652701312281685108924782669882694117390880934263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7546665839537939089511958455441736767411262461807136279204705364973337154302227291359324476138979139275809101131692153897016793713068192248607697194219728275592904163937173070355638299452026425102117804885350957185684451399439384232622292484669803259696529380058099758033025327405010039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 7546647408281757017648058449604565052049846936019668754079008416556792597029092137599740752113169796231331527715817511872668467228793142757245114902782499233123812665980413174336260533876197517331010801377283304830940112222938464616286952106754318891296700156003565723716435440357149815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 921351 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 269356807 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 270405383 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 404623111 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 406720263 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 415108871 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYNYYNNYYYPNNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 482217735 sub_105NNYNYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYNYYNNYYYPNNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 515772167 sub_105NNYNYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYNYYNNYYYPNNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 519966471 sub_105NNYNYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYNYYNNYYYPNNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536743687 sub_105NNYNYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 15 sub_105NNYNYYNNYYYPNNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536776455 sub_105NNYNYYNNYYYPNNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 13 sub_105NNYNYYNNYYYPNNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536784647 sub_105NNYNYYNNYYYPNNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 12 sub_105NNYNYYNNYYYPNNNNNNNY sub_105NNYNYYNNYYYPNNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536788743 sub_105NNYNYYNNYYYPNNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_105NNYNYYNNYYYPNNNNNNY sub_105NNYNYYNNYYYPNNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536805127 sub_105NNYNYYNNYYYPNNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNNN : AttachEnum :=
  (.split 16 sub_105NNYNYYNNYYYPNNNNNY sub_105NNYNYYNNYYYPNNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870663 sub_105NNYNYYNNYYYPNNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_105NNYNYYNNYYYPNNNNY sub_105NNYNYYNNYYYPNNNNN)

private theorem sub_105NNYNYYNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870791 sub_105NNYNYYNNYYYPNNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNNN_ok_lit sub_105NNYNYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNNN : AttachEnum :=
  (.split 6 sub_105NNYNYYNNYYYPNNNY sub_105NNYNYYNNYYYPNNNN)

private theorem sub_105NNYNYYNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870855 sub_105NNYNYYNNYYYPNNN = true := by
  unfold sub_105NNYNYYNNYYYPNNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNNN_ok_lit sub_105NNYNYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPNN : AttachEnum :=
  (.split 3 sub_105NNYNYYNNYYYPNNY sub_105NNYNYYNNYYYPNNN)

private theorem sub_105NNYNYYNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870863 sub_105NNYNYYNNYYYPNN = true := by
  unfold sub_105NNYNYYNNYYYPNN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNNN_ok_lit sub_105NNYNYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYPN : AttachEnum :=
  (.split 5 sub_105NNYNYYNNYYYPNY sub_105NNYNYYNNYYYPNN)

private theorem sub_105NNYNYYNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870895 sub_105NNYNYYNNYYYPN = true := by
  unfold sub_105NNYNYYNNYYYPN
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPNN_ok_lit sub_105NNYNYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYYP : AttachEnum :=
  (.split 4 sub_105NNYNYYNNYYYPY sub_105NNYNYYNNYYYPN)

private theorem sub_105NNYNYYNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYYNNYYYTrie [658183] 8 8 0 0 536870911 sub_105NNYNYYNNYYYP = true := by
  unfold sub_105NNYNYYNNYYYP
  exact sub_105NNYNYYNNYYYJoin sub_105NNYNYYNNYYYPN_ok_lit sub_105NNYNYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYNYYNNYYYTrie) [] sub_105NNYNYYNNYYYP))

private theorem sub_105NNYNYYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658183 8 0 sub_105NNYNYYNNYYY = true := by
  exact sub_105NNYNYYNNYYYPin sub_105NNYNYYNNYYYP sub_105NNYNYYNNYYYP_ok_lit

private noncomputable def sub_105NNYNYYNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYNYYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658182 7 0 sub_105NNYNYYNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNYY : AttachEnum :=
  (.split 0 sub_105NNYNYYNNYYY sub_105NNYNYYNNYYN)

private theorem sub_105NNYNYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658182 7 1 sub_105NNYNYYNNYY = true := by
  unfold sub_105NNYNYYNNYY
  exact joinPieces sub_105NNYNYYNNYYN_ok_lit sub_105NNYNYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658180 6 1 sub_105NNYNYYNNYN = true := by decide +kernel

private noncomputable def sub_105NNYNYYNNY : AttachEnum :=
  (.split 1 sub_105NNYNYYNNYY sub_105NNYNYYNNYN)

private theorem sub_105NNYNYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658180 6 3 sub_105NNYNYYNNY = true := by
  unfold sub_105NNYNYYNNY
  exact joinPieces sub_105NNYNYYNNYN_ok_lit sub_105NNYNYYNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658176 5 3 sub_105NNYNYYNNN = true := by decide +kernel

private noncomputable def sub_105NNYNYYNN : AttachEnum :=
  (.split 2 sub_105NNYNYYNNY sub_105NNYNYYNNN)

private theorem sub_105NNYNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658176 5 7 sub_105NNYNYYNN = true := by
  unfold sub_105NNYNYYNN
  exact joinPieces sub_105NNYNYYNNN_ok_lit sub_105NNYNYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYYN : AttachEnum :=
  (.split 3 sub_105NNYNYYNY sub_105NNYNYYNN)

private theorem sub_105NNYNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658176 5 15 sub_105NNYNYYN = true := by
  unfold sub_105NNYNYYN
  exact joinPieces sub_105NNYNYYNN_ok_lit sub_105NNYNYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYY : AttachEnum :=
  (.split 6 sub_105NNYNYYY sub_105NNYNYYN)

private theorem sub_105NNYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 658176 5 79 sub_105NNYNYY = true := by
  unfold sub_105NNYNYY
  exact joinPieces sub_105NNYNYYN_ok_lit sub_105NNYNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 28) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 392417632589852871700192657384795074063329894562081734759)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)))

private theorem sub_105NNYNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657984 5 27 sub_105NNYNYNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNY : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYNYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657936 5 14 sub_105NNYNYNNY = true := by decide +kernel

private def sub_105NNYNYNNNYYYYTrie : Trie := ⟨16460839899134826221369475136759360434088257184887231945973816160760623019291477721512650315117826613176547295441714056546924938068543024459307833861976449644881947847068710825475974863941101844355635965679904576870555281643580948360903264974182438167473859351601282779122740942528854482157705125121532629787535713476855977303704859172777885155197934783137872219972127952789986322867256663382057324622411412233238833157660774112390059864413059855786386002538516569066578371458063240600370779462157477851999757887182772836394759525577651344224940528⟩

private theorem sub_105NNYNYNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657935 8 0 (.pin (.branch (some sub_105NNYNYNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNYNYNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNYNYNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNYNYNNNYYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,72),(1,33685504),(1,134217760),(1,67108864)]))

private theorem sub_105NNYNYNNNYYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 16 1 235012200 sub_105NNYNYNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,16842760),(1,33554564),(1,67108928)]))

private theorem sub_105NNYNYNNNYYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 32 1 117506252 sub_105NNYNYNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388608),(1,16777472),(1,33587328),(1,131072)]))

private theorem sub_105NNYNYNNNYYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 64 1 58884480 sub_105NNYNYNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388608),(1,16896),(1,4194304),(1,16843008)]))

private theorem sub_105NNYNYNNNYYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 128 1 29442816 sub_105NNYNYNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 65536 1 12763648 sub_105NNYNYNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33280),(1,8912896),(1,2228224),(1,4194304)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 256 1 15368704 sub_105NNYNYNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 32768 1 29515776 sub_105NNYNYNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 16384 1 60829696 sub_105NNYNYNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2048),(1,71303168),(1,17829888),(1,33554432)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 8192 1 122689536 sub_105NNYNYNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8912896),(1,35651584),(1,134217728),(1,2048),(1,67108864)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 4096 1 245893120 sub_105NNYNYNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,33554944),(1,71434240)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 16777216 1 113379840 sub_105NNYNYNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 33554432 1 210241544 sub_105NNYNYNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 67108864 1 404228104 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,268435968),(1,9437184),(1,2099200)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 4194304 1 279972353 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 8388608 1 2229763 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,524288),(1,1048576),(1,134218752),(1,268435968)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 2097152 1 404227587 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,2048),(1,524288),(1,1048584),(1,268435456)]))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 134217728 1 270010379 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 117323561690992359238550048780746869367143903597679194374143192528675226282665850037039003723953929492555827480244664684160818027212378658722964019181800158231891953974601584412443594782971791223))) (.split 20 (pinCover (nat_lit 722349042287132521146828005742943338288315576037707894591632743856889944206058641930728096995450035600031627547985405663376796062167436372636261314658968946093580174456940619994550834703372793363038376222418116188302941688944396663)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 115612646459377786693604332139403348316758527794485346526357156384150452388917762965595398405481417303356021069302800636296192039952376435690508509943431381096364439192023213505295370078158325623)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1665183082859707653428313813346981939074334159194633134910727441157061765846951357965282316893407950428057500941949875792182276223698413575538607902833607692253329798263843903200486679606222937987777281165190609875844401522814094648944464939650124407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1434886721088600026293540318713217567586642958455894553983663592029979156382686193990829100913012169054357504291493252988626983708350100735879819199384292128391084551117934231381848525013825836465811848054572889698208288988187645592800282387011603063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158367688791702739263531310353659410024453720531857116544788064394411356174774510845275094761820548995806396849889204409214423547208818116882663304214848210551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58919342913633512158851298508231308087894744889797754847154537157713192057370605936291361236677717969801385242852390406330719432450630307508653197655122750217235662707553207927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50952481905783103062520235503743600508272758669110799927610115160930680074715968487520800635143217989444259162291653031895215488125576785370177875169634417031400326989287261815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 268435456 1 1838087 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270899577879719327291598475427540811075195785205992443645273705329718962189538214266945533637948660558238231741030383986426153000263438575153966216958699769989414622684384764585172931685634148692421259682938882167))) (.split 19 (pinCover (nat_lit 268927026916631482220445186122208631939072266280628621363519893497191638801112457033214474872842229475035682487218475907160964357483958866660666277337351482380095997796957517367757374662408079344359673428674938999)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640224449877202831366070665876256436596860233611373446213609500041891889660546006269170846073300087191828014831538793416311)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 618587374054819659391132268678516064377937647403418366736239693280769284063659993708050648734077231962670810723316243856894970196037306579973469280484447008123704499030248717942511615686024560953979169823096878003945211557363911031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 25545435595596604914731144415180546030561537766861839284303059492561600159414642611934488277296874205102431103065611391886552916296090477838145754175338775927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 50826882549303378051861761840387591162028773468646053646897999340863766404990562525598570772985638434059601387149947077479678088958292032591080267060042783895543151130840204919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58780236634374625773217942448812583625579839602395115640175129533906743039289447405048162381097666692054379612005971715943674692051922255780443760346595862572463968311800039031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135537997723299400992060504858958834183466465420804761270923324287603971243782093494382373977220978201814084929664804145525521027414711250975282187825631449202028633508491346389902106978298169207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 1048576 1 790023 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 3313166140535899825670098735855295998930620483533402707788086015045732959272269478241948457310479537204067201548558539299019365295850252544491639205807629646419093957169545550364275555929025731264881397803440599222504663294458282900249259297245298606760350072345463671)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242722750754181984045115103833051730769563130425338305215066212518383047141344632772900983317648423198194313309160124006546159857793529078613520704885207772540737190766317519971879866635708195214020238766049399))) (.split 19 (pinCover (nat_lit 618588900197147168604309859231911186165651353522843570162473825002711006691148093827154255774681842332946411144125215295509099969379459554576324090417980859112037550414594144299014850454263036875356128147507028378742173423859927415)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764810368399379424362784015455162454357396189218387032727822533910275067735873643927472274884242872835504206683246765705654549171837950682490451484139001093026523987391343036279))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540708041774571337663386000128607799689515183658422126276435405410212850956570960125184768347106070573058114271219313236135760698943864280177468056729385958513457681194229680387282787401992581831504135685953118959583040863437065079)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973940626882133957934187701559215799596475948326633305519124425157834036844057232476096699966008609254007002612434807)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 268270171787666336912606394927063725342370124589628033721190953120000453366047658942343681600748317545950727940079266883828942382316487951558828558971563501227909447609412246527498601813318541633550262352334751863))) (.split 19 (pinCover (nat_lit 3321227275349400724607892368256152038076130698080353621797784491806304657970771804262539592749014182247422161237459674920515546328277837920223679665614442522982933237772877829279748920640149159633636279885918065770097311822254741238766592337476088684647342936045914999)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 268270171787666336912606394927063725342370124589628033721190953120000453366047658942343681600748475307889600222662050422954343347957699696608641946013886341074547540831348905280923209715315639440315210765186566263)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 618588900197147168607597424103481295130637282499706420436714407141670344393185834756848921386032446315069733487518828321356518286230551450368941641010735003807699653708809410409081976494391383015473216991524217143097276199815285111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242722750754181984045115103833051730769563130425338305215066212518383047141390059500002035218114800598207465890890831488873295587938712485373367825763833615209631264649909255740899811255395470548542228593182839))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870700957293225224374090566783671413260053049301118578007632985691914884796629905052962617721615545807111422662315866367426786212052994935)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776320356015532028289212843974163915835807367144780619384695)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1426368891096779227224434742240788267720938694481250331312071057653308568513377910910938233291964744283091564561413632684759168102440301570780147585499347868967369177890431392455156998194114221727187798675366812092802075652238558476310779071558781559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773049113424545698801962966879192100020983887774341460716985836929346728277081360078092999589507156135751515612397280085716636093625537252581078690837991695859654263424185820261036689837852535))) (.split 19 (pinCover (nat_lit 3288974621730968018200971519617802646536504679146159782667170996765562577873510567071735792141612246859123313127474412651907316158144080544140387921770786452036912944286316357125966941510607795072196269471715125217689443870247995249015382934463623917674848108919393143)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698801962966879192100128246351214274029340030378091038724883283852993374765712865751228862659902250879063129818626070296114304213313282012377411003875442053906140953447364626295)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698801962966879192100128246351214274029340030378091038724883283852993374765432957872980375494008633713247396839807109574831627566333945307112512028196459324246740617976465131383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268269509928935533863013793524683094375252870736233418157031529656971580263483328652181279198532126984845641059873832671887670758642684436748797731135229328640358795937486434623727151345411998620666159382867937399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698801962966879192100128246351214274029340030378091038724883283852993374765712865751228862659902249026842456581916404503434264058872129229738449102200794780603458415918524204919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242722750754181984045115103833051730769563130425338305215066212518383047141390059500002035218114800598207465890890831488873295587938712485373367825763833615209631264649909255740899811255395470548542228593182839))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870314469319222335749184212473715340536463637464307792183586822202213851503292263286115829609199877583041271106637534400742401846245591927)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425963027153823188656247676111610747671102582533206238098103776395547438384806534832010255472062327448565894764557305719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268270171787666336912606394927063725342370124589628033721190953120000453366047658942343681600748475307889600222662050422954343347957699696608641946013886341074547540831348905280923209715315639440315210765186566263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014157867133209673425973786710446886709230137645738430706390194675467115214086798107015662752941451819538858725372704396725218475460593527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698801962966879192100128246351214274029340030378091038724883283852993374765712865751228862659902250879063129818626070296114304213313282012377411003875442053906140953447364626295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242722750754181984045119454981881134827731482868124908857119874961402606702783899746312690199127625682386515452504701030335155837937030002490498171860090083393924912363765308970310354114145062944216688888973431))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524257091176083867656086058258829355870314469319222335749184212473715340536463637464307792062199659665263386100120716655132282238647027310192832612951813212698097313018547063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203309481708818147133044632702334313104507031753654910318050785605524421998887382697161735270789107662071453637927831415)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186027094236461996139794643895915787434033807316992646367022299684690338524099484610230777348831119223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268270171787666336912606399278212554746428292942070820324833006782443472925609052782589992255729488132973779272223664292495805208086310851588808610956811050911748287108509911061304181764488667844666580692255311991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948802058866398784111893597793609490585943203320241265441845186027094236461996139794643895915787434033807316992646367022299684690338524099484610230777348831119223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633571065761233193049291029570740981218893668598289178806555368641323454779640062328182501202766115193018869917466922400283117969993285944325438671893708244869955225378978308097911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559572790377891488763473656440145489689256581809726769562775798380413004760140997136732938313040884551813121935626350974924600705270680558936913771281076507307772210794086860663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420986010639525230153097706513537971602090973923001317253229044421394248182845151822592626098388832324052171683531800881318557425326668226408641225572595405382393295396291021431))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805824440405018666780289658646371754449364275022858616006608353953820359351327687383330196307179743158478604494229846216631259774545611123915373873185362292648681374490684151668379785235811788746393590372437592951)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907447948462424705694705001717968484046102287501827604990147823223004658971512772537970164128264258399290645858445861982426764123403520631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644663990260420995990570159737449097068849985153916436623998325859868074894387775948531424203353291328467741508764719801539187868145571223096710109871540855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630597500679498498588509167907291072981261879008276466581502976022531856266698814315091108760384595865506300837227619300358756564741363891190924217863147818661772894476044709589581760335250844483784645414216118807123204806569448508023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907470312123010060657326258752595617326069888829594319027352019503313004757316032682828353454209825919170146360166492958961393741566380663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528775998171222293470542289302353687653634280006318441172902993000262428745901415770467391175241042508078549869918746505153891736497323347575356430166644959298884785305977685879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144083821973612844159798259334294816591599861993683449433143115199558704088340539865305274147993455928217237501404305426868938788960395167472222601602173549519036640445750586733801985895991555103489580285889143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436966021365246586472229982189171374636787353222175286570036390096956670449339265420137489903559338571821951028084014475223589218228558427992755748915341111206582408728744203292878230502057684678828969267721806545916287350975988105015589868407949943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 921103 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 1969679 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 28 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 270405135 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 404622863 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 406720015 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 415108623 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 419302927 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNYNYNNNYYYYPNNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 486411791 sub_105NNYNYNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNYNYNNNYYYYPNNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 519966223 sub_105NNYNYNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNYNYNNNYYYYPNNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536743439 sub_105NNYNYNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 12 sub_105NNYNYNNNYYYYPNNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536747535 sub_105NNYNYNNNYYYYPNNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 13 sub_105NNYNYNNNYYYYPNNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536755727 sub_105NNYNYNNNYYYYPNNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 14 sub_105NNYNYNNNYYYYPNNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536772111 sub_105NNYNYNNNYYYYPNNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNNN : AttachEnum :=
  (.split 15 sub_105NNYNYNNNYYYYPNNNNNNY sub_105NNYNYNNNYYYYPNNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536804879 sub_105NNYNYNNNYYYYPNNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNNN : AttachEnum :=
  (.split 8 sub_105NNYNYNNNYYYYPNNNNNY sub_105NNYNYNNNYYYYPNNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536805135 sub_105NNYNYNNNYYYYPNNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNNN : AttachEnum :=
  (.split 16 sub_105NNYNYNNNYYYYPNNNNY sub_105NNYNYNNNYYYYPNNNNN)

private theorem sub_105NNYNYNNNYYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870671 sub_105NNYNYNNNYYYYPNNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNNN : AttachEnum :=
  (.split 7 sub_105NNYNYNNNYYYYPNNNY sub_105NNYNYNNNYYYYPNNNN)

private theorem sub_105NNYNYNNNYYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870799 sub_105NNYNYNNNYYYYPNNN = true := by
  unfold sub_105NNYNYNNNYYYYPNNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNNN_ok_lit sub_105NNYNYNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPNN : AttachEnum :=
  (.split 6 sub_105NNYNYNNNYYYYPNNY sub_105NNYNYNNNYYYYPNNN)

private theorem sub_105NNYNYNNNYYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870863 sub_105NNYNYNNNYYYYPNN = true := by
  unfold sub_105NNYNYNNNYYYYPNN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNNN_ok_lit sub_105NNYNYNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYPN : AttachEnum :=
  (.split 5 sub_105NNYNYNNNYYYYPNY sub_105NNYNYNNNYYYYPNN)

private theorem sub_105NNYNYNNNYYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870895 sub_105NNYNYNNNYYYYPN = true := by
  unfold sub_105NNYNYNNNYYYYPN
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPNN_ok_lit sub_105NNYNYNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYYP : AttachEnum :=
  (.split 4 sub_105NNYNYNNNYYYYPY sub_105NNYNYNNNYYYYPN)

private theorem sub_105NNYNYNNNYYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNYNYNNNYYYYTrie [657935] 8 8 0 0 536870911 sub_105NNYNYNNNYYYYP = true := by
  unfold sub_105NNYNYNNNYYYYP
  exact sub_105NNYNYNNNYYYYJoin sub_105NNYNYNNNYYYYPN_ok_lit sub_105NNYNYNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNYNYNNNYYYYTrie) [] sub_105NNYNYNNNYYYYP))

private theorem sub_105NNYNYNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657935 8 0 sub_105NNYNYNNNYYYY = true := by
  exact sub_105NNYNYNNNYYYYPin sub_105NNYNYNNNYYYYP sub_105NNYNYNNNYYYYP_ok_lit

private noncomputable def sub_105NNYNYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNYNYNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657934 7 0 sub_105NNYNYNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYYY : AttachEnum :=
  (.split 0 sub_105NNYNYNNNYYYY sub_105NNYNYNNNYYYN)

private theorem sub_105NNYNYNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657934 7 1 sub_105NNYNYNNNYYY = true := by
  unfold sub_105NNYNYNNNYYY
  exact joinPieces sub_105NNYNYNNNYYYN_ok_lit sub_105NNYNYNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657932 6 1 sub_105NNYNYNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNYY : AttachEnum :=
  (.split 1 sub_105NNYNYNNNYYY sub_105NNYNYNNNYYN)

private theorem sub_105NNYNYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657932 6 3 sub_105NNYNYNNNYY = true := by
  unfold sub_105NNYNYNNNYY
  exact joinPieces sub_105NNYNYNNNYYN_ok_lit sub_105NNYNYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657928 5 3 sub_105NNYNYNNNYN = true := by decide +kernel

private noncomputable def sub_105NNYNYNNNY : AttachEnum :=
  (.split 2 sub_105NNYNYNNNYY sub_105NNYNYNNNYN)

private theorem sub_105NNYNYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657928 5 7 sub_105NNYNYNNNY = true := by
  unfold sub_105NNYNYNNNY
  exact joinPieces sub_105NNYNYNNNYN_ok_lit sub_105NNYNYNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNYNYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657920 4 7 sub_105NNYNYNNNN = true := by decide +kernel

private noncomputable def sub_105NNYNYNNN : AttachEnum :=
  (.split 3 sub_105NNYNYNNNY sub_105NNYNYNNNN)

private theorem sub_105NNYNYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657920 4 15 sub_105NNYNYNNN = true := by
  unfold sub_105NNYNYNNN
  exact joinPieces sub_105NNYNYNNNN_ok_lit sub_105NNYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYNN : AttachEnum :=
  (.split 4 sub_105NNYNYNNY sub_105NNYNYNNN)

private theorem sub_105NNYNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657920 4 31 sub_105NNYNYNN = true := by
  unfold sub_105NNYNYNN
  exact joinPieces sub_105NNYNYNNN_ok_lit sub_105NNYNYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNYN : AttachEnum :=
  (.split 6 sub_105NNYNYNY sub_105NNYNYNN)

private theorem sub_105NNYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657920 4 95 sub_105NNYNYN = true := by
  unfold sub_105NNYNYN
  exact joinPieces sub_105NNYNYNN_ok_lit sub_105NNYNYNY_ok_lit (by rfl)

private noncomputable def sub_105NNYNY : AttachEnum :=
  (.split 8 sub_105NNYNYY sub_105NNYNYN)

private theorem sub_105NNYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657920 4 351 sub_105NNYNY = true := by
  unfold sub_105NNYNY
  exact joinPieces sub_105NNYNYN_ok_lit sub_105NNYNYY_ok_lit (by rfl)

private noncomputable def sub_105NNYNN : AttachEnum :=
  (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 392319232606228893483316377974132924087773718088809381991)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 392416375698483491959405716552139763388592153464158552167)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 13884358242116559759703410050420551858276866195559)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))

private theorem sub_105NNYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657408 3 383 sub_105NNYNN = true := by decide +kernel

private noncomputable def sub_105NNYN : AttachEnum :=
  (.split 9 sub_105NNYNY sub_105NNYNN)

private theorem sub_105NNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657408 3 895 sub_105NNYN = true := by
  unfold sub_105NNYN
  exact joinPieces sub_105NNYNN_ok_lit sub_105NNYNY_ok_lit (by rfl)

private noncomputable def sub_105NNY : AttachEnum :=
  (.split 10 sub_105NNYY sub_105NNYN)

private theorem sub_105NNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657408 3 1919 sub_105NNY = true := by
  unfold sub_105NNY
  exact joinPieces sub_105NNYN_ok_lit sub_105NNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYY : AttachEnum :=
  (.split 1 (.split 0 (pinCover (nat_lit 784637717654177229624033133093218498570463101215521833063)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 392318864313578960489828955117530215551621332451677241447)) (.skipNonCanon false 27)))

private theorem sub_105NNNYYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657284 7 3 sub_105NNNYYYYY = true := by decide +kernel

private def sub_105NNNYYYYNYYTrie : Trie := ⟨16405718614588325377022954169350965515641916309831764956622845117860585416726040809239879911094192157042862737033366520840604971699619228333254464873748120910854948320033134443980779840508626196838928632002607908676074067069019372316014883090874036543754056198425133923410189466793018570742275592953755503934007954943850709797888278411282381202477377912443199291108423320917576273735711251301486786305757354589145160188277201686246971954003091725387569645455742142216261925866277657046607649963891170519719852018713214096558532505594886165228441660⟩

private theorem sub_105NNNYYYYNYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657283 8 0 (.pin (.branch (some sub_105NNNYYYYNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNNYYYYNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNNYYYYNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNNYYYYNYYPY : AttachEnum :=
  (.done 7 (.cover [(1,8388616),(1,33554464),(1,16777284)]))

private theorem sub_105NNNYYYYNYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 16 1 58720364 sub_105NNNYYYYNYYPY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 32 1 29360328 sub_105NNNYYYYNYYPNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 8 1 117964806 sub_105NNNYYYYNYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 4 1 35259394 sub_105NNNYYYYNYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 64 1 15204481 sub_105NNNYYYYNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554432),(1,67125248),(1,16779264),(1,9216),(1,134217728)]))

private theorem sub_105NNNYYYYNYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 4096 1 251685888 sub_105NNNYYYYNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388608),(1,33587200),(1,16842752),(1,4202496)]))

private theorem sub_105NNNYYYYNYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 16384 1 63021056 sub_105NNNYYYYNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,16777217),(1,33587200),(1,67108864)]))

private theorem sub_105NNNYYYYNYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 8192 1 125863937 sub_105NNNYYYYNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 16777216 1 113410048 sub_105NNNYYYYNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 32768 1 14876673 sub_105NNNYYYYNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 33554432 1 210242560 sub_105NNNYYYYNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,65664),(1,2097152),(1,276824064),(1,1048576)]))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 4194304 1 280035457 sub_105NNNYYYYNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,256),(1,65664),(1,2228224)]))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 8388608 1 2294147 sub_105NNNYYYYNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 40619295676078283243306557174272168022678282686891316295983036379918992470615952989466176873142186739270545769214872277563039656280102133031589395635408630831295027627901727520591865511728384292171970582880950463578356087987552247189515418993861995466894314532581163671422024740147421611503993967088986220386765072570322551))) (.split 28 (pinCover (nat_lit 1438386145904970260769560108798220385570750379050738938838622236262372112560593691071168494681009295644879253845060435250555305349011451576986373233799809192174339046654377543016065740097429560974360910948597097567838724855195583593625054932763937399)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 623800553705288205589406988481942881856284051985345071571304148642268388748686757588237183088114322696424695505303319568643411836778354914551541803828458763971163077083086127147412821022709550721422398771911967219071171499340925303)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 25544553380153279802493171838259077749939201052084468445312513097385913396551608509042065776523168108200915998408984968168373789886502548767263835372338283895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 1438386145904970260769560108798220385570750379050738938838618150587266239424470859558665695766022382863831604541415764258142527589780230388122298169928705297905636437329994995382218344753679963113159753957658036773692205251456054207943998437117397623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622058495684589994809937775152926837017400330734976805590447041810134748584685403499234809288920384859300973708055731812748685198577611443172392050843186536249007196509652309426264875031123688949879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 49980577551384998552160628610139054883240646641222110637729945540597372610812107576160459309215214776358038475510261314090688945492354947400416897006257465376750281665166968439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 623800553705288205589406988481942881856283730685101352910016672547053775376944964352131662710147085503081062211578660063017916120684184613930220693944151307847796865507540559570527899500607835407268762093948963306312997059241970039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 65536 1 268830467 sub_105NNNYYYYNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 27 (.done 7 .triv) (.split 0 (.split 1 (.split 7 (.split 8 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 622284422755770256653451021952640911918965879030477197770824441190082563571105430176935332703057926121567862707859212138303341047860952585448151416702688929961483685372838312374858393777655779847243765139977613247062572072071399799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 2097152 1 404226435 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,262144),(1,134217728),(1,268435456),(1,1049600),(1,526336)]))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 67108864 1 404491776 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 .skipTie (pinCover (nat_lit 3313165894525834620993763614186923199723049830039053039039715743619536989850281975891117002161451543700861530447758920451551249519169187958969265289897100102018070469695190994800706310073665954265007753868600653393183908509737853392542099200387984257100729021546957687))) (.split 28 (pinCover (nat_lit 623800553705288205589406988481942881835673457922542250797781569800384989188484466325242218121904177065158166020341909481482278185617089609647431691463497107302413827597080785206675744819061677613006182065084888061832013441797458295)) (.done 7 .triv))) (.split 18 (.split 28 (pinCover (nat_lit 9406860694018857660207490956854768538518881136052631181986813758863848216308103378948861890067045927605052486470489154380883677511128712311)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 270530366209973622079026663017817042698737691684174173083947286017365958977058186800388374938641456639518233394340317172801241635690163761131653582927164187818659960652257387854156030390924235518057353766857345143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397626370606233227754425006362880146496197489593153742661896731672196465703993026776168126161908423487588375894569317632362573511753617442423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 50881106752913383526689969024236607397626370606233227754425006362880146496197489593153742661896731672196465703993026776168126161908423487588375894569317632362573511753617442423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 28 (pinCover (nat_lit 22066162591990224273231136342806922124220720949035959021126433938875067676349099699104514025052099166212353284556360248503828408575958525514285921768305132919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 117202736831221526551984670659786066930262140601702313272462517111967769494262243194396450870668248453984100466416164283921528947934646071005762224087341317372518618141195458769090334290627528567))) (.split 28 (pinCover (nat_lit 313268318427474509709179312444071974324847360141123598079083700056027371104330482577475990476909127526548927953234605385148399797170425872135785311971771084773923867415351575853063699179411709007456838952984316023)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 22105569547893650797826811013730724923652111071863484256064154946303381258798344873941589787211148026487353005266522717505249135458378971589124251464495138167)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 720808388955923850224802170932502403424158299567978991025461194077074501252385977928965754335499340011539486608183018516724242877580876335649830383013473710820479462568390548683797517471746705690765442895614352098739642937425332599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 25497693167983466741184993378339077694108322436786274812343072553518179267562053284003490625098775033062437901967557598277436009229479457218508418824144487799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 25497693167983466741184993378339077694108322436786274812343620043074855898859688342227611380706130881326810660165458115433649640975192302409770042915505636727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 117487890055116450497506191510143172718724140249467483419840274760250880231220811583554441186374828022879440234461144647293989819780118848899882609353671069213406200269510108147290165969738598263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 27 (.split 28 (pinCover (nat_lit 312600808658410416039912943158526454992794075815669471999225001347192269731080554266285696680051452104836450971593778199867221614880827111665808727621581957857526969179684418803702355307975620081761322384360999031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 2048 1 403048195 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 27 (.split 0 (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1662070985495051415194955661384762664828942060322161881893623344162225662739405115393567171177539988747747534431729418971560125624236104474631431608720176054212585430213246649191881635648084726341997047104261728452473101140236185508131020131961866871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7658228127613670826712189582877557504206759710457531524654636587085533603288550349089731717548589170792543067260596031805395486229812572301783062195816936918411040004424578415180921747657131287216524416801779115072568725500713031220944051428493252480191378673774317025185231998190554231))) (.split 28 (pinCover (nat_lit 270530366209973622059351142205802096214632580031928916630576597695128848804568843855520605265011165481341268227118941548306435458934985687840002408154233811399191153504744967765082481291892421182900972817713006711)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 269215332234581725364413229723457426932362633238454091111635767523517154408309783864625397505649787431267858988124710298748160112957585877812390726385058372502371478627214021626611970457099191537450049771259037815)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622059351142205802096214632580031928916630576597695128848804568843855520605265011165481341268227118941548306435458934985687840002408154233811399191153504744967765082481291892421182900972817713006711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840666401960478065268605061658356411233502341667199263750528594044652318369954078920724368771228179353017071710290387624388657068486849014331778392695267734082730677794514905396096465846676413576868719159684939386632799588929656457703794877513906958575101785707973495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7629184540535900990380619700283677356525097261800622186140505134577949750064954832191451551499397008143889037243343220792002217676092836459163250489362545910490077790958047552681412110318597638376124420087534144049752195531970816148946060898689131399967302692547679826582852857561091191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1438382679370966967361382391963863533835495753318087426754135387342054559318363048604431920434810052899484360948329857397110539734225133618873495328051205835104166951655135498054828925525122692023476766699584043409664484595580081529873920801915865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530366209973622059351142205802096214632580031928916630576597695128848804568843855520605265011165481341268227118941548306435458934985687840002408154233811399191153504744967765082481291892421182900972817713006711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 1048576 1 403440515 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 270251111382984485947174113914695397774743657751179266635310051778661938423269163936566045125138048031204718485362394458383914539131296770412195555775485367302207832310014522193143638795462843078538563063225911415))) (.split 28 (pinCover (nat_lit 3840658408677280369819726676303705806298043128600875934951442802986136523844193972236815333772592635221551317773024146908365469232913533509435253265456636815054488392207477253517343073046077327603812095692623601355792909875170468645674285346843373832481540545679199095)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 622259877601230971644315248397739489165496011210548513106816232125771924098978089469000235581301117915717656073326927441986631327969243223310323381948452151568880185771621417317900803353226223247807791071047338973139156556979898743)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3832474762720679226966491845009129466863132072037084769039254983226799938008517634309917209088905872089371838296759463726131331804507595995803441407729249535493415026603465133653955250213782102424383133854135211133481452488268785213855592275320170455096743740844870519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619227615702195073810539320535339123945898927915900195271823148774183719436693637963031944729584618469191203453853239466542630939542466405778270618154916340045622808307478056903376251407775671322471346201410351810623699335304972663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840658408677280369571515013418876479154741909682693286317676610068538002020724979130440174439963485816682848176579498657488464793963905492643723530246553985608827183462416251241919608552063703508829103250298888576848383482327408775348238061442349673755082300207532919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 268547170482935582890300473746399521205057350738068767773498060362240178526695965906897072283061519222961600109553875596924315484488162259614534448960017212297338645729509774489906160707434767728572315432749959287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619227615702195073763198097579079317236533380825020422098693747553835857509614498284049926950418311283239352185276231686041570386623137817940793787154554110352709488895392068112314467684380877895172994274544472954800017669282597239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 134217728 1 269354753 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 7 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 3313166632546499189913362264747520741179183817473052273594517789729646610131048055198341362881534948754547373780290141260780279964196794094078321046532776784375399032656105578125106098665763162168794671711155283212242875378176051006458458863742523149834864971882826615)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7639640416257630644317299684858257098128316449433038005269810455116432259511699011532364511083416711034310302977780016430078854511540428508076861983595831240120068146606350784787620958121932779200037074260921003713721571238250611062163985761936366649300362911275390853393146233712020599))) (.split 28 (pinCover (nat_lit 40563704213313361779017269373494974839729101679902488431717075130839731312077681099376171194072964999349647478558038792591404214116581223052970019382503822739746235465899434673679629348933772499848242950728104572674642471071124721557930750127868730734117316672476713825171458262649566304814747389333888582256095201648447095)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313166632546499189913362264747520741179183817473052273594519073922917665846795033637899334256649880166996732929305531682770210911874250804024373287249103504438137938448424714749878269914505339608640064249798913455244613497791824308703303713750054117275830497204898679))) (.split 28 (pinCover (nat_lit 1438386145904970260775624632596292181285737114796196706440840534556140657496792681993242927467419908772553651597413213902673604910572211573981972271074289908870618124661976128395526997192503563558441444632367877588745387981294440242178729261364742775)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 3840666278945914417780836142911743719641745931693681435044972238346936975017948023209452114912204619025868072590616805136892070524383378730432880207006640498124926520057954454484317440557196569831879561450189689515135181388783417126103717843120767383253792524813208439)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313166632546499189913362264747520741179183817473052273594519073922917665846795033637899334256649880166996732932737091706492242383011010323705257823601065639985492107793351350929575227328004667815231046619367678003622854480724566059068185791618492891592929207567649655))) (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958983765973356760638600955240311023799068777069472331789869044135979595131952365662301389531058490873730527379932890116363229340388744903087068753959351105975105784363098480335719684941684148599)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 40563704213313361779017269373494974839729101679902488431717075399766491636690848037173011004910057989546264422183342840020085035378187398834814936084053398537477983156319322411206189011408504775868907947580288992580687898380604288213237466752065873588214098472440370407200236957121229353389881364297045306006834877804580471)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328394535884613179091157604575991199531281256913878138736836108584913545927688414494879481369453342295547560505059163087061401747149097665779331833777046217146313788140611835725363662190923743942721200991542737963639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313166632546499189913362264747520741179183817473052273594519073922917665846795033637899334256649880166996732932737091706492242383011010323705257823601065639985492107793351350929575227328004667815231046619367678003622854480724566059068185791618492891592929207567649655))) (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958698615338353935640589668703889575031576333966850642356325973688878239592578762779808511214103504491577288886748022125984098289216899124452284623489765688975988469024764320467838990448515615095)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 40563704213313361779017269373494974839729101679902488431717075399766491636690848037173011004910057989546264422183343580888005872709398823332126840856814069643634932626352476410007857237548163814359307194628450011734781703414690396103932018062742230097597591840009950040938090114214147553823916274008245669369155695898267255)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328443757195363805575218460796066562915261322760686485067471377029676858648896689325809878897210130711376695329952494507118559079694408000014253379411504044757181643308884269999189587887076782948532738479371694967415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297707778042878396720936769282520003129992435127359999385750819506799762409004907682801546205239467831239527030013154576652654674335265326213638603923523959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313166632546499189913362264747520741179183817473052273594519073922917665846795033637899334256649880166996732932737091706492242383011010323705257823601065793901927355042059607122465099110785430935338254423927044547351255787107444995161745072059750034179419811490171767))) (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958698615338353935640589668703889575031576333966850642356325973688878239592578763092291496022493110795184240211956470966428164151664491201540177549736305316575100305643770851554854003659591911799)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 40563704213313361779017269373494974839729101679902488431717075399766491636690848037173011004910058013042060558635713155504591439851902646415391387461939075009538997403965145015179376454419218640312148205695969507180065450666950176680927349199712371132474101960122660905285977584470045361619412470738836777477286409749925495)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328443757195363805575218460796066562915261322760686485067471377029676858648896689325809878897210130711376695329952494507118559079694407998133084242153699135512526461077895954523604172948017775760626129538314248981111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297707778042878396720936769282520003129992747610344807775357123113751087617453748126867408652831544919132453276552782175764491293341796413228651814999820663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297812524943995814012987676428784292020179532172623672680185291707255202630500920887851676378767662761056265353589933783803611347567280329607511990786591095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313158033857144419422782068661881135824893255217072359231940361110917852211310272908721404574415456612074243511168792526448949303005805933932342767014258370602546914740505842146736706126694028874551239327182313955617161792385526040716666907455528862263720002091879287))) (.split 28 (pinCover (nat_lit 1665623542719054377687136594643808022039859888032247452024499481288574110051892086300469368223358710187147722805431248685747367527935610892484116094860484283267965434974116604797985600799153594158682398259980057956860777459696128939845903791868676727)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 17591702492853502565105095866184153393395806323731178126434351958222485951635463712917303773279423806598191932947158487274754022130053470586137861725146286768155401483221547316284700588342859690837428421363889509615027042849422380119820674300955690066854266772607879359881939536880322631049965500218477943)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377681072070845736226277625586394927108140942133038189805191674246767319199666153942786914784234651187826024620945603411123958710235220575343463948328830560309495186017033639504833939839075091311059224554154460068118234522679745055351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 8855973773682479422829891524556495436546995071706754576352443751453883496632167476938131260557974022048126437294946144259144677438439204847045760306517963510494177127853422615543591039381484366749031069628105308815916507126738312485769978933342124878889747699311355454824442282044296311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840666401960478065261613141756359446241650940995512583301810889876924114158593046332237965704529897535015350149916142116222761500005710950908734622180034427682905185009160902023237590858387438894398657113036931659662329394277131628991549317243206517978991038858267511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1438386145904970260775624632596292181285737114796196706462186875375505997095180042084765294404609696573273669969098242797970489586339982225972033502161657479524464661519081114701470573026161183180798089655606563070333376893122189513215762958360513143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 7 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 17530680726009640093038744411672515090568576765215003118383718194282649606380534069130498047146750043468988553374177376798866432848967939964545952472550538111696713970396039364766823205216734412693615806262847953216437625613199315890639735931081364364451106297356269815640168635721385340322657539195473271))) (.split 28 (pinCover (nat_lit 1665620076185051084263797568314271680944294523135069811450970704190799352632367945035336270355032072871904177578943792172404699103598879307993053980495484558034208684343365306303621802048703128549758744667038440411279723654513986399278738231437888119)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 1438382679370966967365932265045428385058963513353107946344494721373421751290404289376400789398153224507936013763615435539263665002344692119605827337184017739958719171208633649673003376763215893354067005464731393746181049972653141771256184592535128695)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722347562054121516739775194085606963421773039454602352363803960886126873835442588223058940273687721909905774481919846367351577305925366124537040610356953478448149307282556381757744960548043908795256582453018815892013892723619989879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665620076185051084263797568314271680986273063943477067137344229184945198784371924552730896498623277812231879220689917999110281192919208953236952691313446731820977630460994720218793152757007575119951261786037623853461831672659200283107711466529688183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 3840658408677280369568072184206879183445127222459807844076927423889308825864462597500261214170566112079029227810053865190471847482676247260855423273919595730070405527977716388285519536176762094536008228149236565373830319540003891369812530974879812976307198656573410167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665620076185051084263797568314271680986273063943477067137344229184945198784371924552730896498623277812231879220689894936043765495981206979987768989143206936393837888721594510166603546042331619922566154893322532491841557627032069249653243866239273591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50509988526407646357989978440785751601327198866624759350235807358311468855387042611304470366195395613912256527946855312399959771974928402911423041063092847324940469021593568887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 1 1 269354882 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 7 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313150888382807167000409159690702791349402927471960891633159011856844524928529857137234434428326507940181965597838301205697728172077993626963422705574440934255903715621145613198052217868328499247393214351667921414662877748611570950095701521032490119141918990016842615))) (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958698615338353935640589668703889575031576333966850642356325973688878239592578763092291496022493106457503535917491122977709767687227360033254968330342325721972538326829396085107565163083752278391)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 40563704213313361779017273951543497648921732058231935732052194052455855567241179448008362971174509499116693699391000038068313852937656712764693274832979643698017609887055427093863881927405365428558317360238256097519065452246773773214077822979027146614016560364793990191341589211530070767421704207129745533839594298884492919)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542719054377678039808946700328443757195363805575218460796066562915261322760686485067471377029676858648896689325809878897210130711376695329952494507118559079694408000014253379411504044757181643308884269999189587887076782948532738479371694967415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297654598232182146509853234688968807876578415523354600328245515867422137603436825652714071089473878839432645844607224595330140078303067710667511265151420791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297812524943995814012987676428784292020179532172623672680180954026550908165152932169455211941636494475847045959610339181241632533192513882318671414946957687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 619252160856734358767731262253952623958699009442744605681776896378338836963297812524943995814012987676428784292020179844655608481069787257633502233373601772613521074389228571563739972206149966780353469152199044969333684626023254391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1438386145904970260775624632596292181285737114796196706462186875375505997095180042084765294404609696573273669969098242797970489586339982225972033502161661817205168955984429103419867037463292351466007309049586157672895355707496955960504603534200146551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7658483985383885309359632893551664718281168209541969433622109663331671131646194558574722040484039668649533769249794871226478787798601959117893103930657113520706071895135210834837877487737067928903119066887054495059700215444250988270392013254211293180884488023982418056563097064557513847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 269354882 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 269354883 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 403572611 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 404621187 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 11 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 404623235 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 471732099 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNNYYYYNYYPNNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 473829251 sub_105NNNYYYYNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNNYYYYNYYPNNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 473894787 sub_105NNNYYYYNYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNNYYYYNYYPNNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 482283395 sub_105NNNYYYYNYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNNYYYYNYYPNNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 486477699 sub_105NNNYYYYNYYPNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNNYYYYNYYPNNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 520032131 sub_105NNNYYYYNYYPNNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNNN : AttachEnum :=
  (.split 15 sub_105NNNYYYYNYYPNNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 520064899 sub_105NNNYYYYNYYPNNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNNYYYYNYYPNNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536842115 sub_105NNNYYYYNYYPNNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_105NNNYYYYNYYPNNNNNNNY sub_105NNNYYYYNYYPNNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536850307 sub_105NNNYYYYNYYPNNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNNN : AttachEnum :=
  (.split 14 sub_105NNNYYYYNYYPNNNNNNY sub_105NNNYYYYNYYPNNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536866691 sub_105NNNYYYYNYYPNNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNNN : AttachEnum :=
  (.split 12 sub_105NNNYYYYNYYPNNNNNY sub_105NNNYYYYNYYPNNNNNN)

private theorem sub_105NNNYYYYNYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870787 sub_105NNNYYYYNYYPNNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNNN : AttachEnum :=
  (.split 6 sub_105NNNYYYYNYYPNNNNY sub_105NNNYYYYNYYPNNNNN)

private theorem sub_105NNNYYYYNYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870851 sub_105NNNYYYYNYYPNNNN = true := by
  unfold sub_105NNNYYYYNYYPNNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNNN_ok_lit sub_105NNNYYYYNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNNN : AttachEnum :=
  (.split 2 sub_105NNNYYYYNYYPNNNY sub_105NNNYYYYNYYPNNNN)

private theorem sub_105NNNYYYYNYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870855 sub_105NNNYYYYNYYPNNN = true := by
  unfold sub_105NNNYYYYNYYPNNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNNN_ok_lit sub_105NNNYYYYNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPNN : AttachEnum :=
  (.split 3 sub_105NNNYYYYNYYPNNY sub_105NNNYYYYNYYPNNN)

private theorem sub_105NNNYYYYNYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870863 sub_105NNNYYYYNYYPNN = true := by
  unfold sub_105NNNYYYYNYYPNN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNNN_ok_lit sub_105NNNYYYYNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYPN : AttachEnum :=
  (.split 5 sub_105NNNYYYYNYYPNY sub_105NNNYYYYNYYPNN)

private theorem sub_105NNNYYYYNYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870895 sub_105NNNYYYYNYYPN = true := by
  unfold sub_105NNNYYYYNYYPN
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPNN_ok_lit sub_105NNNYYYYNYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYYP : AttachEnum :=
  (.split 4 sub_105NNNYYYYNYYPY sub_105NNNYYYYNYYPN)

private theorem sub_105NNNYYYYNYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYYNYYTrie [657283] 8 8 0 0 536870911 sub_105NNNYYYYNYYP = true := by
  unfold sub_105NNNYYYYNYYP
  exact sub_105NNNYYYYNYYJoin sub_105NNNYYYYNYYPN_ok_lit sub_105NNNYYYYNYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNYY : AttachEnum :=
  (.pin (.branch (some sub_105NNNYYYYNYYTrie) [] sub_105NNNYYYYNYYP))

private theorem sub_105NNNYYYYNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657283 8 0 sub_105NNNYYYYNYY = true := by
  exact sub_105NNNYYYYNYYPin sub_105NNNYYYYNYYP sub_105NNNYYYYNYYP_ok_lit

private noncomputable def sub_105NNNYYYYNYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNNYYYYNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657282 7 0 sub_105NNNYYYYNYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYYNY : AttachEnum :=
  (.split 0 sub_105NNNYYYYNYY sub_105NNNYYYYNYN)

private theorem sub_105NNNYYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657282 7 1 sub_105NNNYYYYNY = true := by
  unfold sub_105NNNYYYYNY
  exact joinPieces sub_105NNNYYYYNYN_ok_lit sub_105NNNYYYYNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYYNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_105NNNYYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657280 6 1 sub_105NNNYYYYNN = true := by decide +kernel

private noncomputable def sub_105NNNYYYYN : AttachEnum :=
  (.split 1 sub_105NNNYYYYNY sub_105NNNYYYYNN)

private theorem sub_105NNNYYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657280 6 3 sub_105NNNYYYYN = true := by
  unfold sub_105NNNYYYYN
  exact joinPieces sub_105NNNYYYYNN_ok_lit sub_105NNNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYY : AttachEnum :=
  (.split 2 sub_105NNNYYYYY sub_105NNNYYYYN)

private theorem sub_105NNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657280 6 7 sub_105NNNYYYY = true := by
  unfold sub_105NNNYYYY
  exact joinPieces sub_105NNNYYYYN_ok_lit sub_105NNNYYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3070977403945539037191879442472994677019256549396185191)) (.skipNonCanon false 28)) (.split 0 (pinCover (nat_lit 3166783941091840828350675092390284985661674297462292583)) (.skipNonCanon false 27))) (.split 1 (.split 0 (pinCover (nat_lit 392415025286898902039982599595132733140727439315456688231)) (.skipNonCanon false 28)) (.skipNonCanon true 20)))

private theorem sub_105NNNYYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657160 6 7 sub_105NNNYYYNY = true := by decide +kernel

private def sub_105NNNYYYNNYYYTrie : Trie := ⟨7059166054968628293591353033766999876415873238424906613991291990215064582417052224132715353710571554736071713566991494855763006029624218053537755681989248814534225402969013944077911419577351053700209964778865454979168480953477606607121166655319358823752950370913372071566743092577438950336696739517110887101246063730330963742799531302797414192003772769847976245803287055865921422487420172197379733002440745787696232463296121605100591277273896639987079262637967117614193977131324125042659733144613192401321009195311349685809705171783064464513888376⟩

private theorem sub_105NNNYYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657159 8 0 (.pin (.branch (some sub_105NNNYYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNNYYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNNYYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNNYYYNNYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,67108896),(1,16777352),(1,33554496),(1,4)]))

private theorem sub_105NNNYYYNNYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 16 1 117440748 sub_105NNNYYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNY : AttachEnum :=
  (.done 7 (.cover [(1,4194336),(1,8388616),(1,16777344),(1,256)]))

private theorem sub_105NNNYYYNNYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 64 1 29360552 sub_105NNNYYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNY : AttachEnum :=
  (.done 7 (.cover [(1,67108868),(1,1056),(1,524288),(1,33685504)]))

private theorem sub_105NNNYYYNNYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 8 1 101319716 sub_105NNNYYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYNNYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 32 1 58720644 sub_105NNNYYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,256),(1,8912896),(1,2228224),(1,4194304)]))

private theorem sub_105NNNYYYNNYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 128 1 15335681 sub_105NNNYYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,134225920),(1,33587200),(1,16779264),(1,67125248),(1,1024)]))

private theorem sub_105NNNYYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 4096 1 251718656 sub_105NNNYYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8388608),(1,2113536),(1,16842752),(1,4333568)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 32768 1 31678464 sub_105NNNYYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33619968),(1,67125248),(1,8389632),(1,16779264)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 8192 1 125914112 sub_105NNNYYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8390656),(1,4325376),(1,16842752),(1,33554432)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 16384 1 63113216 sub_105NNNYYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,142606336),(1,35782656),(1,71303168)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 16777216 1 249692160 sub_105NNNYYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554433),(1,256),(1,8912896),(1,1114112),(1,2097152),(1,268435456)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 4194304 1 314114305 sub_105NNNYYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8389632),(1,2048),(1,524288),(1,67108868),(1,268435456),(1,134217728)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 33554432 1 478678020 sub_105NNNYYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,8389632),(1,524288),(1,1050624),(1,134217728),(1,268435456)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 67108864 1 412617729 sub_105NNNYYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,256),(1,512),(1,2228224),(1,1114112)]))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 8388608 1 3343107 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 7658232386486625793879552788307117738764632863187036566600841615147397155031993191388368513097620108708421816296843621667978167345432716766053477572940893167717348377008752028297289033703943150246008387354669524845739225430040611885062502504492804456180209813245377606564405463399009399)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360752200046936637755318321573457124951895386227483828457406604791045956912668520241931063023928898734836630696158450036600592408027231367410447353639549702849050838532753000311))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503128761950966025977351105079671755423887388798185538658597274878495182059916356071653856287934873630328759456226141526730083231577549744463766110954063188393808141913400726511807682995589206088556356251788249975)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360752200046936637755318321573457124951895386227483828456759791019238581669290919208667050467669316466048155963928219278871989709796050635099040663888495848998028587876626270071))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248755964740889200081600662918066032354346073737170512043919696164175476227706910172113734240384375174696944249951280862549425851242133624412193934193953413478959294514017898620079660177632480814804867878145308972519840003008236407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349348574674367460371822034595205680576101525677650619013289781480313258520407681149657516941767728478292668218230375800132641202628645685367)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360752200046936637755318321573457124951895386227483828457406604791045956912668520241931063023929136108619567194359068357119860218238330570879011916795830590896267060448514869111))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503128761950966025977350792345621584911419680368649520565069503214067464383519953175878768193380825587279050935174562575443088413498075974474816722468110851285853131080927254512164244367644161254118516963221703543)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715549347874865095500899768202418915739781089649758848535885864707600286959848827989086460946983722264666206834514078129301700997547427432567)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834822735941769715549347874865095500899768202418915739781089649758848535885627333817350461648209668567193136772623061197642271357797241254484775631665563767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 624653725106402282468133305650455973289303953067309131184888093512678790242734089577243551491154236070708515703388014026130899610131086701226451135928910374357869112315505185068384934294339799685423255007413818170142642250644195703))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503128761950966025977351105079671755423887388798185538658597274878495182059916356071653856287934873630328759456226141526730083231577549744463766110954063188720601544293724282755237664666045601910175322210002537335)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071654349762283480809343490118259580889142834881554679255349348551611300944674884032621956496873931280493367026037247746586047043466188261142982852305471717707528222167286563911224946951137362774135)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3313166017530867223326688939605426096646249015337646324632229085801050606806959730401625851946803567219470562934767437065571665986580340468061567449123207020053716308160386982830009217371812551374765887682077578943988353911098263256454626123690854509573018096075606903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242712717688071652924003941954643725924885128373208522418024121959109643361835719285211052449829593059664544089014498332648148185293800297553749774100011900612351718183585157341689204139472727126771861757102199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 270242060735106022889959513767966587593014036249749764491151148070736509134371481892324040268226749872887100253740171970501088021067178292440009477757179960971863544069492645876731435591744975990149529819253639287))) (.split 19 (pinCover (nat_lit 3288974619807166830819767084853377716346699646954520658758617956213540269457720972128665486155600309083569841475173404746563409584941603135884369711019630549879526588863668163649278021262787168957603751648956736859933384016994246006567318319857144896026822615679634295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571963499504992367455969117260473520577382936823409041409110520228882018821664020596424758710935452334863179569256339943594599205453760631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909792579343572639571963499504992367455969117260473520577382936823409041409108869312162260572438434659802053913460851984451584521379441267992999749954898039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242060735106022889959513767966587602078307123005547340909733760606087005772736700002627496533702724473708684256946908931638564004956373732973960062192539506100953715830035239837232696677781065438172208473639031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117198811738384634163294015522302697441793060950894086508660770821457476383950063281117169100169149890137401732680965191699295772549140927729262058962346231275684855772628504684262545873284106103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773331797745242360752213256006675968708589616848070535980836423985462345848029972930921622006098938066127981911236468837604950631713082177013604538164357668175705926271658109776686076641609591))) (.split 19 (pinCover (nat_lit 3288982613090364526499324202598864049248757650293156650503128761950966025977351105079671755423887388798185538658597221698684485809705272537060305092681459298241769248779034257164458576028847668445635813988864306647189282692080867499112269858816833453201903852481678199)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 268927738939915424795815411195122851337322838310969546311518206838588950062029448944020495073473588458171795742958589646832459047122870227044841345054197243322737620098225030484927914835896985741406710986128820343)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623137269911025663946716958368716051410833597056672466113058995233010564377011531206289240830449166364765269981256851258503011982723474480726939267942414020172590367137989496453764441375527660293140483687037281447707495687244024183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268927738939915424795815411195122851337324529079305457986452089346226771115959786773801744552601871951119556468335897444292939402183972988679466434481147915444075572884529140765975675105563608314716945986372569207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623137269911025663946725948035141973303128463587864455783405436127309873936412443638284209755228369817800632038706720812861608687364174108140017405157343722784577788844554416442231040817559737785253341974564244105430772154565724535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 268927738939915424795815124159653325271314432878469314052632499889194640490345641193217105364183382695846183615715765480682815008748192423006774492277451330602467481451314295109748296849438169363555289317952260215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618612566970031735260691381719228196475501130692617589136230561915519536093969590255808965453849385243189774531525136792905294977660442141467390609203728331408288069305050819962745361634992436996772844137308602932250848581751867767))) (.split 19 (pinCover (nat_lit 7584168003241397418586098159183602654050978140244984485728302627477818442215186912143694006111689429990283123590664498898035192549720218805447671686402142512911277992768675907725334691462905111736308194959606771901888840154736047292846474349530967310989674389379630213953316163726871671)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 17487900770976356410319179552033621259971003549889663062899812328986265408059991793073643451170350884800038463202149968629231589424551783859011941388244257332622922053968530484943351323237617671466620492920625589112594102255313755918188144460330905246941494290779970414160634703000062307900161507933621623)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1426423462959585753451694762117107629330635149673849903639281873985687362200060975389534158921443828514381903322407194072778534099014677893726083410937515735726456846563680744496594166530705409880489983319691689185424134510482372263253638551681174135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17487900770976356410319179552033621259971003549889663062899812328986265408059991793073643451170350884800038463202149968629231589424551783859011941388244257332622922053968530484943351323237617671466620492920621251431889807789965767199791680023199736961732274896800375811598655888625295860611320932093988215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 620128697919549684199277406165470437369258933728391293397742891268043727322303310600141511810682477660818252472593515392577148080657207837555223411807313433436891905091942830851089605948290764884350221496552401023943614625365625207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 615553654015359376152096551035127992159356912897022212296312311679919998875746606218703282275424608467213980449618486739352161831039139670954707702360256479913993683840920116439347059601844603822083810114947125678686974998724741495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 17487104857962345522306800766469829932104996827653412536550338763623584443990389454400844516279216110761417399706441583905287510754760718270492578912624747546390119893612529818002692616377831273941481833932164885122096173668316009915608106524560962981769601231599691085181114722150158715180074610626989431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 65536 1 919303 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 8 (.split 0 (.split 1 (.split 9 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 267611992784322229460233664976977663568162135106070400941396963972647171284628138794608859470224897924181946256080995565642920553389215729662118400457015231270363798619898031210882553249663793493366967874446559351))) (.split 28 (pinCover (nat_lit 3316692516070240426953408969455009802724301253452788867898468471682394334780758786119787763843850503708451037212514780281889917961350940581633146573963719301772635590297347209580691449957362803756969858779810729254599722082449271195187794431404190047287711496563329911)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270529714384308929340594499426697444493087383714461505010979151153323519877218509011828411091623666276415675981845394677055077139051159229455166662667136396111522021990342387833727538929985466505436800600358652023)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840667266831988721560219969770849972427802570948138485265562513017378218311346596826771250223459810228085611792129972890429540223724964524028413082622557430292933840518401374470433493257474181455078542644595514023268628687398720767683314992973924571238007960939072375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117038409084337875150815784581245060241937110343683101777334516239427354183373270840862572395989454410096903621698865533789658437331712026061462882770655241134173523337027943841625686438350817143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 7629166397367974055018036959948762037739815459720558443649233524993464801984002047891067028499335288251854967543009372009906178881139877943256951621975070386332323288717123059900059958240819177034173305428295630051907885488045190947211708117185023054284078709437525103816894552659266679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117483690099306066965029833827856935938152942919503831422023386083579050569063889788599706180077090581330392505554957782797107903417077159705530494910135014359248138792702154082048353191888684919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 .skipTie (pinCover (nat_lit 116343354122577347895394929763032463871988487714237848872584057896069011190545038409211192848842974941258551973419377036012449591976550352936383393774891212098176750485629176737077098010860652407))) (.split 28 (pinCover (nat_lit 3308623512911906666936228492913054769313589603815631649642309378158004439844161194788635248107986883870303216963100134145004667449356510039048083171114099635669770182259322650734221107491570117475926377004975127147748837341386817866369326283593749342978387452778515319)) (.done 7 .triv))) (.split 27 (.split 28 (pinCover (nat_lit 21850769423837465806966416009910622276223236759200802605130751619092906855666331019812775060893263974134509236687633163322021962266833052755466549999726232951)) (.done 7 .triv)) (.done 7 .triv))) (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 25545435582797435856995007406535104605153108938900800915792275802898874970565763160203702387684686878553011935656116788480868641650347907059599509665059243383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 722347562415948305241922246189799124151452783812873306285117145529031805907729893441497713537770246880774431170805353350906859637180009980118672375749631085615813195268818888671481298697379525425387861975180194694677992965389420919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 58919222206007881826855259288618815375237258594021890367049908065848073869486739462667660330627721673169793912957651834335078129254667391999657966357697589284116232671735121527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 722347562415948305198536398704955343369924339032137301519410628027941434516590026060812931055572152274334535974064233654545910173997439176722875187748018580572772446382808264824200796188445184334990558535460268109521929941487192439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 18 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 22097854974314377463486500152290945705320789878611545186702205561971712490251386276412915824251671178938095013108704423691938525814466394291487536440084071799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2097152 1 404488963 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 11 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 116913659199782205405208035901430126261545785067773161276525587193230173237579505295416522120455757557004473101193581657610642309539705682350337643323338885457057076661199286253680070572980701047))) (.split 28 (pinCover (nat_lit 1665620077019366855088493245841117583672736567239689399664802705706220203735748187918806280926915831130103562970199981398729266092320614917520069096604149507079213093115380420231259501124003464907895616452545718455713272904090412505912117931976952439)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 1662070986329367185813195860760148412962747453160590372124699654134270417547085711728696050351337154254981498371370492206111736837385478686789374568751920913872376286145715352762840041338267433912100306079127232863786736831361844161983705295872854647)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 116463770329025611304576668455797316807761129253288269636429687342452439794625245055390898401584709880864918776813829283856782572066931285030003905790545191794688460411292353537462271658609084279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50954184440625391196573866584505233665224541743076927400959010294191383673581606175181428896559564162573575617594056019572685362734280437648784858640458297317634679184065824375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 25497693180782635797564458969623574473417182183801821220447056222893223405359926092555436107281529697886169634466878267550921688637742614543546211779104474487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50508109122632959726406932782822675063218666030102322136049953025753610117500307269841125732979699636208405451357362803579169391413298306399424243236167013717971963693007898231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7658209979987783279607861925603121614459655791370411227434027185409150363778310029224424557493549590727882968203070265185498864325774125268543745315808381833347993240197233115629905168786598198189440395139601308915990375296520314702361609868694457008647384730672449535978403066199280759))) (.split 28 (pinCover (nat_lit 3321456219210778353028097124492599173576442404919916231427347086115713277081405709424944630747410102066544964009945248513778896277967572890075682815602045372697998062166105263067250540684796148956164496885597952362450411012313085181234064090883187077988974276748905335)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665620077019366855085295781746154627074130020681125999395573157037723081834584582325880970244926177268368877392729186434094666674244501644221212342485238537028966611321883181859264940164095482665797696012135764200003087070128061552628334922319268471)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1662070986329367185803034777261015207477888034506216413256969301423040424871330044145370973408680915615530413674651762063050288383645840953255885182679234145448145356774369313853373479608094570897293475311772932835455875413765609487576002311280921207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431337629564284586405614386780153721299396470162778171046342260254003115190595045896992435007508781385385316950522525522489290929029206691625670453287614879193156709387359446196105826348163264338291046166260422888126522732219925353845546219093887607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 720808389681370017493805476740281704717939364484002034417543137481693582904645707721635732016174258019869578120786681928533766552257130248218570008597217655268268186705834457709330651016686629057898184380972604201812962331478460791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3832474764644480414361682520064346657446023111171311616540512526160007167896530488033900660687122415830483618203334078320970087690738952766393866807284750105414574897067825821717677685435366954901539050790827218353514882892470056064716856112913951072833218763299162999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1440452011072665997484451435279316648752226483847400088087866864020531748340322059000671045807818697883847553317043913685738520219675333822627933937097926888830272277434931386642411752254267823453825546495095419432974417548633013264142607335285131895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 134217728 1 270274051 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 3288982613090364526523795868906790565269020484378841817548501293462306295592577345889405230806476500744493016686235352055473330699653395163740075158422029658115440642894775449616306805856503254679133183936426448679919215753967472011595062628882602201251784734517234551))))) (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 3288982613090364526506316122500861014248189474338503942706648492585172239325822634217293209152793622500140185918163190228409991581076842605712060627673097423912485866599287895618151959418731780134972900093324141888424140035196122082356697073180009345154611877880859511)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583877565819804621397056705255282258564561500454978498978016092829555086036734516435136808580917908740403820506259332800088711003554130185478800087900912001754106941319159071149657999678918660078303087438297559245445798054925701872662979670777854141585907268943885621244509978639207543))) (.split 28 (pinCover (nat_lit 267242791304559990602459841466880337757799863319781534791969900236876201974512612295727087197073634703231708591267837807363852511143114172178828786914735277952612936505343992820160058348844122260985785230671218807)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1426368837751849797575476025803696648808992512484337236844150273347245800875082120748286260413282062105466336631107701837219005764886346451455308119732528402843385667876039435770174041803113207527136332573077671479519291137677452294814795639017900663)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752631278001861603541364948152565862483042393662264477186282397561267508679123138744210618661371225736674121236376687536200759212015302558606232508307841401897795362918907997386224351071177847))) (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056131054900960709766912859370915574939851146806103018602594634834287617439429109642998608120178496173784630502269370238327)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195050619859950045236902140880418680253024418997289313639368138178471649664708663440779983216552476739225384860714703398512116102647976489776484392499354322711237260799591360039287))) (.split 28 (pinCover (nat_lit 3292509357649333979723379360354272599715457004048755634054620578016002702432257147969538890763438631812527982779177566027191767310522336217088712401994613992454523171235533828483771553474121853257924082224381472948519948216398726004887922630005809919518005968427879287)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 115327780888192828662000666402257859878724385064083135141805314525508467366650045613656431634222389540463748762634440375298657034282883399532232546146170876669961018845541550946670926368224839543)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1426368837751849797575476025803696648808992512484337236844150273347245800865894424346706021021254049050844856145845624198644843913855686825077495330853736054920145619743605874805989046995166609122276607995862465982873077311526802876261682315428301431)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583877565819804621397056705255282258568057460405976981476974043496200353200977835763215215041752948295148806190418957210527881595117824843928883504368090910587370354349475926457220886149123259549035597197131166567782783032745091304059975432040447942291025965826543893524508504448568439))) (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056131054900960709766912859370915574939851146806103018602594634834287617439429109642998608120178496173784630502269370238327)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313166017530867223337176766109358682562632281928005188430492586813106665581939621960996957600861006783150596208571105478837705202935438123899958323414205577502630272112540206004723192404864064744747974311075010904243477592486422628756641371461719201718161086337321847))) (.split 28 (pinCover (nat_lit 3292509357649333979723379360354272599715457004048755634054620578016002702432257147969538890763438631812527982779177566027191767310522336217088712401994613992454523171235533828483771553474625573748048938661022747880302716086254012510741501648551046175870229100544723831)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50015452234764361190249027170764391531239915118131594456727052596141930368542543114778790699338871654316653223934373253249196149957910490621330207725829364952399754340323296887)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615556615163435919243924011090602849253516745190248195041431922018555319111366127577332569149947127634021368275823324980856583312685643388802647828985654733992415984921229047660302596775210925336376764748508425724535645384791886199))) (.split 28 (pinCover (nat_lit 9569672923168804513808181714932258051017622643469037516359975009303030237431486342996155150891574764349447151075823687460746959842911192183)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 117038696119807401215711206981278482654858453383781400786596521859522172168404239789075573645630994472794603910419416843036299782000853753328541433157050192805016131421867295855295721659785545591)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202485672003914602248177956740108554467032938026223879396749936403996131338991531881773658975218439901045666920990871992057126631351193876441105514771468054172965542684569721440375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 40322809508371381230835279775783325196193012491321184347694706228109965790387936875609140578576470626597483842302151653931128785513150880646525149825679171684146864258569458031945168768988753996460773250671874559043543356635842609011711130012358446768747361801247234307036793264390693189701822537881081174811335005840281207)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7658193813874484433047552132645181510140069504341294148722225936112482022784992196651056781369133831377953241815204908071719414215698724801132019455262859588501786931438257894654638140740796704348632520466791169953279880494108078251615079234903135191958021606878103493211173506830044279))) (.split 28 (pinCover (nat_lit 50881108639923388985316673384887843643748921124982530951429298961847368468080295981593934590867252994125912424200975386159801860517136024053693670304627250769335239312794977911)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962192983185349431129579566759753376076177213956436194898579189236672985037308751318442328259873439030574677207727795774204691324683272136837064315566899629498673206122842743))) (.split 28 (pinCover (nat_lit 623800576839963557074593328660011059560192013092578377038202516194597931545494205942140627996434338271151112630275167772145045402401720898995577319120087298127405609716359082059666429970974594261152853600893549383877239311614609783)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268980443122668803265200883460019848631176107921403064661295177891322853683557885951639390663775231519172063346964157470829362772864576526766129191509230794158607275603269481517686159947463249188965422492551287)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962055498913576440134849079501853779999315138927914305353911077908719505775830356083307346940397520599760942297075322698808028148175314708486950561938345181268714748583152247))) (.split 28 (pinCover (nat_lit 117323848658409829983814184824791745353589208514078098891989469386154678691149423205311915391348225819784673739105015224806980564350335694442494321746808686252000809333395837333951235378601527159)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268980443122668804976116115074592402341716686942025840795363497589588498474765219965344192417939704225101129652056188129512981513985924691890143924266795345425511653850649539390487255945212303428722307994224759)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50015452234764361190279036940685807659942556593667597704037109387777353682176475101447898389567898262975200401254652958317543610623955495783017715018024295239921546175047075447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419376917849852832582108494182492019464345208480812418710221333843604696666962192983185349431129579566759753374424822429306524537180834938494821936418140007917926888484820069760080288515982409736162835894585493355269439091067823929962800763858651767))) (.split 28 (pinCover (nat_lit 623800576839963557074593328660011059560192013092578377029316242309387593823542995360832723429002690284420814251967254504085658286937853542641458665736819546282601935679660160378445466065530858605684134430365446618796993453991004535)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268980443122668804976116115074592402341716686942025840795363497589588498474765219965344192417939704225101129652056188129512981513950666509569335798935004900480046328140908386481907448959082690071950766228375671)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50881108639923388985370304616607809925692344152321493560472090008201408656826415180538181069816832201089647112335429681291002551462385246873437814442032708477284042006868854391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530376243039732388191041761495881728498548629182183714954338530119063124551191990368861252801015010843878839619564152112914982731724653658214193940139517096203082458939268728209341731667471633031770375044335735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2055 4 269354752 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 3288974619807166830826759004755374681346131470999867950962137034865164434040661364195476229302180904780208577220058101109351513274136923794349055119940588698570692026573428608425287100434220628214533462051211171057062206146044950591747281799227327204728539751241026423)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583859134563622549533172443581802566119588211732735862724026297409012783805633962690087469418989957777176484486531315666414373386323712875787917065515761315931636159819971863113677919765724432161962487203819445291535752801813664301818552791753631560312179017218181700492209573004315767))) (.split 28 (pinCover (nat_lit 22066109424978697079199303703474436751049977269410187838425623282199181137448518783799921472092605957251528355594058483959509405455024336523306890070629549431)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3313158024247669527657623114897875643074813512482839951662878135854923357727011781442190145158835871170170591769324702638090559480668497264225801700729186336209643292546397517252394482045954296458703558856869690967203911315894125973441892159889915522586695731700763511))) (.split 28 (pinCover (nat_lit 3316692516070240426702082223603664409259149262439960839323432058750391319671333425759658300823125103443386676181213553977740566612437916422683510785575350229018166074667617378716403683507130971013507663291679134811574006747902152187515588082084823724310806067663342455)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50015327752972504967220932842865843084155969422156261634279404676811001978425478904774637898046075479759606984382464816724011589198957132931946549442544929708277167617453852279)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761046784245186723284431138813418133554621361050237555623951727841624878773896733160078760015446575862288918211002856486340019573600459730334395133631393985887351957018222850148727))) (.split 28 (pinCover (nat_lit 50880984158131532766142435445349823029656153589705703326774708390701795046873919084977935794268008313545682661073756778572693473393303398212015310723158769306996413465928926839)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268318584391865755383227677224435369216057401047178018203622131584385347259442063849631583074831905677338038083203436028503512613105027825721097902343030322196680201977552236847482747098773982853110935014606967)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202485671879432810391954928645780655918585854080527904063927488756076800410601414817563654822417147104871109874751320083620652967973434513153435324184499273076631487441651540559991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615555111793956973006923075238612483935464151617917761046784245186723284431138813418133554621361050237555623951727841624878773896733160078760015446575862317866675023951729791994715677006893027341586668778345801955883421751455713655))) (.split 28 (pinCover (nat_lit 117323561622940303917664486842508159817541525134360987046875887640993985905141421219897926454213882841792500285696282869996679548316953592578494919425007902208106449105708700971659716241823893367)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 135858476632031513542294542216864771035714344818050173614809531688571506029909957529307296366866195212776165229663729557672616089543069630308980502354013795700607352678175410233335921526089975671)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202485671879432810391954928645780655918585854080527904063927488756076800410601414817563654822417147104871109874751320083620652967973434513153435324184499273076631487441651540559991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323839955775022402419316179133567782327241324144666814791386949804460587048825184755182801210806424467826521381347848241305620764994387297243171484940951167190705661151732747690061380047865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1440783653112803578033773610226143757857070245026682625288476391672367939499123519640227840049217885417520502473290542664100373482164171798797851219725638093696007958882806327483251049144953986676530218948022446840572080649496042405818236443593673335))) (.split 28 (pinCover (nat_lit 623799050697636047811238250613196445846120549354858399529864049326114267212719493269400505669485295877873316074072331563999882706628476214259093278590652197998547210553568148651214555827616543649914122484388232807270821417497659767)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 117323561622940303908901764231630505907074542746179561529109514890809742289209722208397211510409116160171573100808961381440835506123254029832955618804418072061617724560479943040655619323599521655)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 265927095470437290859065356114742016445096783788638674027507302337729882834424740279910366592177758355740958843490554936993571063233564797206742642919797612353408042990784912076744890739748953252873055351051782263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7647754108724014237348429911115222391262906390150572422668769293238548053629055664168944931399774906322585194985329891492426893344683321968594295737394727565344499213959785656815735136125958816696873112245795426483049411874665989198929814531569637837380313383418497371838216329356250231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7647754108724014237348429911115222391262906390150572422668769293238548053665701962532833692501453203246294038614946001572906658357883003315693056077826947608902444726638275174789990380484195121851752179269426976210831595578708306442648091665794290351017690947792951044362266674091658359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2051 3 269354752 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2051 3 269354756 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1426368837751849797575476025803696648808992582715800009152017743089711497644294099842490334282801015526731479918373793431415072259322190118767609129377975581222290017019935465021389102495699726309040439454107963411977294999680219734738662220215552631)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7583877565819804621397057566290510474971925660740560290009766153126580197495151081467326866760276207204178582751907779839088868270566146633002214932776087756125074484955986943761283714815394079769004466290669316004024411819172294914204422232294554357585551483896884087480002501832871031))) (.split 28 (pinCover (nat_lit 9383602209748449502394254758554449157564010061723389280618127502041534755192543438411874361850599393394226313791988841121865868119587947639)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771659893464243851857425479006570472687163267397562984073039799523157626496432778908830913187555705631170978444245698120528783631600562943638925450144830261623))) (.split 28 (pinCover (nat_lit 3292509357649333979723379360354272599715457004048755634054620578016002702432257147969538890763438631812527982779177566027191767310522336217088712401994613992454523171235533828483771553474121853257924082224381472948519948216398726004887922630005809919518005968427879287)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 21690744788310599255810624795359587360079922063348247414134169999823899540040127877901952867559215971101107137129253674145394251842794920619218829243293369719)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891819831839044249310771666544290691583402518615922388202440836066255156354001127328705666717975903535588269706527606294000729197117036746082597584347941089998768859094088132659575))) (.split 28 (pinCover (nat_lit 22066163410350363241537643977627869651677993526170432685620382404930596565715853823431293882758135288953187163612094510475551871524418374615937355123142165879)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 58919342913633512154889345237505369863142182272781044937698558456465448051777855823884630222342167335484855722569346420342846369933626366309032586105649505384319750155301815927)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202485672003914602248177903077805197284993234931191072207145166022129395393593180929375123068621690941397804623554905030956334303239302074927713726871313136574516989500097361938551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615556615163435919243924081322065621561384214932713891810643901112759392980885140622896167982953609351278201594848413906769902677062002131977057772941635073992734333223381586585361440491644468513626756205678436114396240459321641335))) (.split 28 (pinCover (nat_lit 22066163410350363241537643977627869652402813198794234858287392350873597811248304515860505774271138929711873246926225528168583409740389008918148645162253026679)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 58919342913633512154889345237505369863142182272781044937698558456465448051777855823884630222342167335484855722569346420342846369933626366309032586105649505384319750155301815927)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 722349042287132521146828005742943338286319516970125700868971625157918131232512508682399851440039322435695160305874695276403354987906100006957381971885677035245384573961146497019832506246766920983474130539320723329917548071119030647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 22066163410350363243022926145392324317275100839188520722622633547028760944987967564407580264766764578289147450502911539492438051429657495113569581350525338999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419376917849852832582129384884702854891312929762285274525862082131627131621602719276734921515498410241452825763941857528634454598626095687378038080694197908790688806718257518996631434919098438030767660322105034459462579713612856228371918727810714231))) (.split 28 (pinCover (nat_lit 117323848658409829983814184824791745353589208514078098891964013306104144772783332243533365511511707990000523007622398093596041741508095771390394211230921259241010271076672820618043352403866552183)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268980443122668823796174960133423214174497485856105044845359300252109168839411615590915362175919732339774815099448943454772576571811387580652317020985676754441903345936155942612794278749006677312039326297884791)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 50881108639923388985370304616607809927397212814096412571456046538179615060450285175825847160695803132272216205258368272272703217909016420520735561800612006368959481293253969527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530376243039732388191041761495881728498548629182183714954338530119063124551191990368861252801015010843878839619564152112914982731730240117667939790394017476240071436532656446654096588704115522437566211274967159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 270530376243039732388191041761495881728498548629182183714954338530119063124551191990368861252801015010843878839619564152112914982731724653658214193940139517096203082458939268728209341731667471633031770375044335735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 615601174444135246175014589400669189697154147546245361334658903109867808477931154279369587775498641666996555380202010661672100586730900230685630136382392410222660582074797938376982770291144912631087409713510578019884194037410498935))) (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202494558267244425049832250535479985592355643018721782019184356231649210359648858764854631614039505840356980429187084856022264440305672938097189168486539396587187143605808265431159)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 135858754964866232026925537294715685782788295934112806918490303258166188196224622717673172976626835956387853423388806087798909082703672648372097944716031453273776530603332041982175482880477890423)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202485671879432810391954875037462670402708303232353248827471638767407965708928921447971588275593354740615966212929284098300983106623431697525038144881669578668527190003870757161079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323839955775022402419316179133567782327241324144666814791386949804460587048825184755182801210806424467826521381347848241305620764994387297243171484940951167190705661151732747690061380047865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117323839955775022402419316179133567782327241324144666814791386949804460587048825184755182801210806424467826521381347848241305620764994387297243171484940951167190705661151732747690061380047865719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 7647754108724014237348429911115222391262906390150572422668769293238548053629055664168944931399774906322585194985329891492426893344683321968594295737394727565344499213959785656815735136125958816696873112245795426483049411874665989198929814531569637837380313383418497371838216329356250231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2049 2 269354756 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2049 2 269354758 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 28 .skipTie (pinCover (nat_lit 1426423462959585753451694762117107629330635149673849903618670692190878174823435419021582199727334188137592403600688803262125108868680542821346501459032836547711705173759820362014218562299102801950325304942545252708666248563029745744244829341912468087)))) (.split 19 (.split 28 .skipTie (pinCover (nat_lit 7584168003241397418642384278546468476577286982834477961425945405628393381274195483080465342404209960039911032981313323620598093357488102372878742015683494574861643221821865898337854485276644454498641793817472856189901040131680831363141950478771688498182012137246247183036483474029022327))) (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056131054900960709766912859370915574939851146806103018602594634834287617439429109642998608120178496173784630502269370238327)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136544070374775032686089905813133645723476376132742827137745044223374332669244696531832937479570774204065273238935948901580464999731898059443272581763593412292959761733595499127))) (.split 28 (pinCover (nat_lit 3292509357649333979723379413699202029359867350773761347982729321855029000166071908370081625223532007183863830771036990917819635159483286916924940531540087914929061471577018821901305399112442551241741614970464110749995933144604630738689908345041088294040833258492070775)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 21690744788310599255810624795359587360078847100630893264950842545967320383226195326620210345319992598589872137202616095742526413638287896928176914374223725943)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016442808712382169296136543934748000390661947559632265891457563108805886468421918254118890984686479588653055016318220820122879495936241101499650303676977773080317921378530150439663792528426403433079))) (.split 28 (pinCover (nat_lit 9569672923168804513808181714932258051017622643469037516359975009303030237431486342996155150891574764349447151075823687460746959842911192183)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 135858763667501039609168728536315887308788245092335521363863205079137911678176866334752426517846817257108246701525612670551343493527941134993374762366903805531997938655886492875030716550545147767)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553703495615236754358664267162527185185613319201484045444509027160154791154219048405289659615769533981093867777670336573507592467126182835136788349373484687982505135261465715193989432732490236624694936753465131682888088619383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419431543057588788458300579440266538759848315886213016439952527122835479299893742100675090123359614188411734485228465126191018747118938252992078848050301984784515987632831266052894420805636530950759908365452887524310673019099472924379140354157906551))) (.split 28 (pinCover (nat_lit 9569672923168804513808181714932258051017622643469037516359975009303030237431486342996155150891574764349447151075823687460746959842911192183)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 50757443439186385014546754298538807955780786499477407949525738341396250978035838050237022972775605892631300149984618134753276728706497016450183097230810168201148307110109644407)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800553703495615237411875651963110863724703737468569749540568901396086238336545015039448305623127750996618239764586610794955007591402072286205339855245992525074677804038124535941238041505675561003458354027621641525389672437057911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 4069488760619619601569269834518229547374797315268231229882465990441819030533042704791905691735167405969751224877949649783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3272986300616747528292786590919533969520504273687601088991721759568221583498492493778856587784668335434798755542106829461635293530367612041630689943604519035179626645625507566659139598089292610804074314965249475343655614435429571867867578848531473299082713490679991159))) (.split 28 (pinCover (nat_lit 117323848658409829983814186711801750812644961091705376832573105128512054960926769659866910349825022776375397304538419674027429236570282703652471305360889534117152289132122617547456794251972052855)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 313268980443122668804976116115074592402341716686942025840795363497589588498474765219965344192417939704225101129652056188129512981513985924691890143924266795345425511582121696538497232700530837585379774341929240695)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 21690744788310599257271868810384646144062753409450202259078869391056419105451337621442329222292271508501717587597786495784133952780681100514433866166708995447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056021016206246466974297180845097761288828227140177963300920791879725675734002391972418042418796467460769991481020201305463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056131054900960709767192062715813990290140982186766740880625916447464881581516320093539334203198996622958874111068221212023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 3272844599299670705728325405711097078909093570801461369266689302071175815205543247530188719420182361925401355098401184681155584451038953543509863229735723335644322206937687513904710065998918645280061205186978094263589288006784935179886949095773689819657102125741706103))) (.split 28 (pinCover (nat_lit 50826763614175550418106275693096012552026174546756360059361907254576591577923706205811803412752573596326691212042562551652108425102221346878777889529427489785865145556597474935)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 624650439712467069799393105417284198075653019482710125154400767150753733728989413193847794843514737346190128072249101029268800298510752966289388689589066705462588745797066755752555987232407956953352090734665307836938893341445327223)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1665623542714920945745841695031875924974548663864230115131794962596659727324977262209713077098751224107918257018249622387089438438297971179595016700641398325466588398215060698073584324743595576338996153982632377318553099386507200648068062140639480439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117198537560703638214400528474609941764720506620427952378866270661261057468009352578771055449831570889681536754953684332279981114322411607079847801162882181032128384093554073554247112614591334263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 58919344800643517614028791880580745469644028239864006204547693701977459683329143640636621737831925972417338756769581051242355201698844429453920467491150501750943961307989804663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 1436956051121667514983381693707499119765014015821275100667838782769307932353278510667614676934130940748230435022195381419753224379436303365107385576861470263906029626216833799960674550951177648632692127767107162171754891573371954865756176425787853431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 .skipTie (pinCover (nat_lit 1419366623373257995710859712886017139339449079803064153359200345340271077560223107694262740991767337432786185827493534190310126265689929699385550955642817883116232067672677837915807416273005184974534910729217435051569192232383680550410669925002185335))) (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287055377215718411509216909858221341057693540048134935488654329048450381115198264260541554044317018054252479228597064473773431)) (.done 7 .triv))) (.split 19 (.split 28 (pinCover (nat_lit 58919346687799738045915410680425656845085280131164791324375475661883428900619872825859628044900587141126515146528837632710928824013343610534719220634968222653894916785368729207)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 623800715646223075614648194023795080146294431013790357373829457112492672358570169355802278346630982426104255159687398188675358924702027984074213876746091329092864286667176076349482175745936740792088786567359567702579221419191241079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 9569672923168804513808181714932258051022410399995994724805876253838045745451766821897898521044487893361251681013672735557723902179920839799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 9569672923168804513804065302396714596751061711966479030921199668841897942485764550547035071757244824277739056515544968915507151759510602871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 22066163410350363241351573974049287056021016206246466974297180845097761288828227140177963300920791879725675734002391972418042418796467460769991481020201305463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 28 (pinCover (nat_lit 117207475159995588307098788116749085209983357877248727364690254422827738660892721387707225950738483813675172232996343552707423431891341556742086644764604350789224427274512855125341993480556382071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2048 1 269354758 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 2048 1 269354759 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258527742356367996563241014228429823200428864755349348439016479818459996482072314027110962449897870340427301696551496638058375925666612718851403325287446976010658598301106876395625232466432609267158883137440040998103961280894341364038903984110319545160481494057529700435591671813989691124418432940133005969080249160306807))))) (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 93205953094877887496354653868845848429135111411540430335127664294492630749629900363477611223562340626955073884727169253112901061757083746111575250812596289650191726619076969128361514376768847545947631763177021808220888111273634055546746789414380843385577181098416618695866641579073555368694551054406731164294739577608668232785782251650027383)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270242712717688071653209156480557072484880600277131959471293675916361503153982695118828894476493349307834996232781838083712215742467078913470592216439707983158044435249990118959921381203288944100921703012349511799))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901526566956140651198758145194922357236584314453629525198429019818015344166725346605539601179256566172776598627070610537677514796052573930305062849695606706149602211343380260578929785617922639290127751241009783)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258527742356367996563241014228429823200428864755349348439016479818459996482072314027110962449897870340427301696551496638058375943951748945668949348351765657234573089097018464279799132692433455563793656515810029817938429247149159342556523098683576490450155542424387326087562371887109788906377690603511793192839528635699319)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 614040484213917970347624557792461947688035341863476359199028475667749481303357454155994061804574507279361409147164220671276226511549667568700067678515857572186377820480214381826342574775974973660996173236262309405292900713418000759))) (.split 28 (pinCover (nat_lit 1438386199249899690420035002455973246701005391568200197199985159130235154114009046808810242715180506734333979432049167796036272532947804621087695437256919401873011098543988455234495564159884644509284233197335329672235349175158527326094854390742125175)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17572951756453377101688312016497247994044143640808898476517456930295866207443912110567811625582508610689041669203311515233462612475406672651514384505866871760798327136037567373519481841297342872750475487532356707749838789571409772238576571696631220957057626948093477778453121472747527046905712163358248311))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901548345707348695704771352636983413444452406241617886738226239409566788802713864066617455924204471185027593012294575720619564136905440327722486061026419122049939589607164553770698694033548569985051537787849335)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1431394279347902725417570708274128865592844131789247182345706110751183241659165324450790879452088926823776791509323217127002853715422637410829931679671144316495915575199509413464289194682074124537192139070010547201872968997322023207640039993595923063)) (.done 7 .triv)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258527742356367996563241014228429823200428864755349348439016479818459996482072314027110962449897870340427301696551496638058375925666612718851403325287446976010658598301945682738898618820595186407900793672312693965014310070525681486557370777793820936910300554561289765751920085877767428542206709796324870628658473395556471)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3321227152344368122267978531957280618283136572074796054421121307383111652857827485516027684780472802396454540423380766237854126708209760730991499608791800881425959086426847595278953637889154440520272064347156733134475572302794019309113336850019927213065856871932693367))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189605253312835602668127415693117448673637472453515750156129453078767011064671728658878747849308018663267680190486316159892583849618118108919230329227053431)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1440352677555843727580404591030917469319009568830537080780285916279546889055250866854337188237472187370778400038756609442286484290565504586242389286525611501855960615735270185032637833561071676753446099907618570711428469363151111931527739217372252791))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901548345707348695704771352636983413444452406241617886738226239409566788802668437339516404023729152639153392120112912644489320184224590617345724796105628007079579904168162466322219191006989009645089256522123895)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972457377776221793398708999433339604940607116273626081506565927001412021684242755718112835340144749043308721860658394607046766113702079374623478770441897938171663075900978904434551)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 40520467958867523730540452106531841606065900648165712810060657717477547340066362778138956452410705782864208283047427847356718830102164032788327315617177920082110101707727598225142758575594050554586553912758825159999107047146856099687615652525421845948722524707420379029924275062711235770603172434530863174238618290509385335))) (.split 28 (pinCover (nat_lit 1665623596063983807331546964503489087450525565957288937082333539551752323219564785428817929816940791422090534152372951965100622255357472863250168364623216991857985254251513214731520863074939543091148037069588130217006220639636081641409736377463605879)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270530376243039732389046499377303168005527690468351014964875873204871312491241589884437077151362069205554340934011055334629076743483611965890293248661675344746814936359332127983306788198100558452077408513424492663)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1438386199249899690418518871506455297756501734299604053911975258280168100004089897705343618263016331282466967024430796412335282958218434977150569968630112424426135093745839610694509312959451918556428878974335160604280713793276196947004999436071864951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258527742356367996563241014228429823200428864755349348439016479818459996482072314027110962449897870340427301696551496638058375943951748945668949348351765657234573089097018464279799132692433455563793656515810029817938429247149159342556523098683576490450155542424387326087562371887109788906377690603511793192839528635699319)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7639640699887925168509176309006239033169630001613770936951436832773002688914316118007035216947491467697034193134972475825658150998571548086314643425974906896221172626679821929038754230959545258260318891449668862766253996703888257679643431776873276119393499757401102679585397518013369463))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189605253312835602668127415693117448673637472453515750156129453078767010943281092419323963162738832108565987207957097325638628632782257769489299246059882871)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 623137269911025663944086830220313008145684842329592787038706482442578416923783333644229613350271302517811358176002477988983824292701743539582325445801440227910175554181710733210929795399709766162473029804410885836914464127053728119))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901548345707348695704771352636983413444452406241617886738226239409566788802713864066617455924204471185027593012294575720619564136903559158585228256117174466867708601291688968355759635026360663376110480341863031)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668804405811037869734884438203160601818252659107276883791207742377115167373108567815680493314094567782625763454821763053977362764445787934419607494615659005709577064296016834276551183986987644225655)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1415880957898854350185205130829867560541903595391895530615746247785424926251926108943536384544990472613504018028559054426843548204396615732443530540482203788173059342207774766442544151229204961152596084525970946456453882287058881960843259418319587959))) (.split 28 (pinCover (nat_lit 1665623596063983807331546964503489087450525565957288937082333539551752323219565026958727608215097621722021933047067241020816145770972565701043047119502206361846956667641295731827306249601064929344494072159081765495728728258465021555702921355881745015)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 58919346687799738046076304375585555694576110510219035542432516235198390855945223062757062709013319479745146586254334722006736326575342274752342598621876750950407622150493046391)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668802694895806255162331415323858288852222611429670165031371084319881468763236690730361911294321522352552951923343592645807972023805099483094608751196715435966862545295186687849973714145967017560183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7658228411243965350928249611466042135864477637804820016230122117033544573854761569754893499631398047932156857419983679275360096945910005343903525164888329030219792700578412515955666960132339218863435730376745860230752462767564868288445038237045234610619596166057922157504967331522350199))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189678570549444393646506016779339703947422301353561668820659915997881238483306251869176341283885717673799704797298333815567910989758195886133827426610317687)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668804976116115074592402712712289153037756851712609204416988536001527642367879494853434595685797119055213622546362110080015949894890248335696625942362178676085657179195470898737091227392337333389431)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858763667501039608921398134841879367355669383077382555918792594909761884430083945365658327258160483940235590473008933289205745679202186851918614739202604806582896080330230192941504348516517751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668803550353422062448616716767306743264478497370666428933923134997344824770750135287200188810583172376482136504831749640901170554539378183336282571742699692795774473555371201671977884827246841104503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 263 4 270403072 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258527742356367996563241014228429823200428864755349348439016479818459996482072314027110962449897870340427301696551496638058375943951748945668949348351765657234573089097018464279799132692433455563793656515799876298031130816279150552413585892885510579606706638090937879575982563969198840265598745488047607742100447864819831)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 50085013939663204992019879156605993607089967396981813306979462465980539214970246388710298822303332900978195313059863044231206465188522540870656521524280176811098008840859354743))) (.split 28 (pinCover (nat_lit 3840666524965510667608518897957227831134141741951708840278732673765108230129810472648421062867065784773732771836434850296544374707770340641751505501515304541340225072973621760982632029534106197290645386800638951778877973398621700016380775784944590198776622710611053431)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270242712717688071653209156480557072484880600277131959471293675916361503153982695118828894476493362188219513878917165908608059082300778774536330215861481799645169912625222933794584148489272150123206367952432531575))) (.split 28 (pinCover (nat_lit 7629185107818467132017721758586458808603336622336204189147280163985330453812586179309152696369842943072599630759959779401196202171187951779450710543356930736297952844538864084969220480016138620699663592772140660014481247126587066971314430444585068865517031938220878000585021972544490615)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 620768314940927659191503626878263042536573043534329846007735787706315656407878754899762491076689932490533321953683360104431127644641370959756115761545495880676059573456608008220352406267580952719706786909266519031098560427987044727)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 614040484213917970347624557792461947688035341863476359199028475667749481303357454155994061804574507279361409147164220671276226511549667568700067678515857572186377820480214381826342574775974973660996173236262309405292900713418000759))) (.split 28 (pinCover (nat_lit 1665623596063983807331546964503489087450525565957288937062698882872022869273888731532183027718162824764213286720610768838517861219451218574788053170033691099442503939850040631262785127957607600112738389036265851520319333297749398432421994903877454455)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313268960376213036004266687388028202486537656545595050081951248936127149328846102784252283154250246455897709897691804754347364684210257899629625745650705385200489634349078726745853200309629368060999641544366753911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1661688615709639084969906579360622359708463753469118825530049498935134206979655022840845613726148484760017741073761475674267405200850331967069655633868206642863726041096084613753614465770731071638100877301565445935773504949454716427408138143511087735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1436856717604845245076898270652186297120764286199809276040050726721213448774361492498289462056622091119939969991952409119163042588891351543579932849315427741336499410759106409909686004452292447457949451502019992783377906708468367990363838330287753847))) (.split 28 (pinCover (nat_lit 722349088558275814463278156073639451922990562388028782442581510288473036795776601444009273144329819642963413055877846602236102916285937398133138516854544996645890895189903829048352917509317870651612824933672628941940548522962651511)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50757443439186385014707647993698706805363903304583232476804706215203559915513305450990239059386887462234323051636059619340543349673939520381408912077128505660480160176995829367)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858763667501039609168728536315887312749414347638140149145678560453142747665480952540924134954758692034218343568201326864430874726361879677408157876739663280273744696698746794296637505731037047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 622284399619302314814297038048414750972977570891945663402288466320639466795779921772979519506465548411573134945199947281271690924759596950591559719817206309104727620053707690943077978863907731379415598826254338492178411810811152759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313166017530867223323192979654427614249345651985021865663586804161776477532976777676088213465194656500765381125825063548408721409398706795340278670392016219994528258007663514586182310365658912725368960509122122539022213132803894525438459361193866069126360561106291575))) (.split 28 (pinCover (nat_lit 108573926022846557800308164754726708709731311975958208803140865092682081233515457827286490212914280384997258990626015663428457396840845202291356595966999925177667552587211702520256410219583059087685314896241301708690993306844904515134179944361846680706274806257468374655314539312485916550988361677143350213135250471105826931086749645566119799)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665623596063983807323966309755899342747075171922942558876433745521749254558710477943686127529522138790066620181964573009095232431216152126113180849528837508957845903411478466313068939407686746133546874416199993915737746091676264093780114987371465335)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665623489369991516209552519049275215978802593999529874091816039619125121571821757023935007998227589469805397374070970040090508166254813639821446670499170480713816505254458485726963989745923948239010641493764626024499946821637372597615759875109816951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665623596063983807323966309755899342794991722401112250234790811765739328349167475886487824619352410027537741091279405806598611263971928688380624283254350579215201809664867973611232626604818980047920850413896645468614575697011350162849320911588297335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858763667501039608550402532630867455238662584451479912835659525851386227366608866058516618053152101677477380587118058260683526900527939815826482205072275284729685909836998908874539024040068983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 7 3 270403072 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 8 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 7 3 270403328 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215968706901561229526488147586800248578715389209073258977801814523484233013203307382950887887880065664907180011640814774211206117512530296224275081017755727730970790372786411016891645737291054033781167110634512974583012553890686951381912009560251054426433349916384154839892403104165067136221735526309545999433884589767876815392641652492947727422850451608965239)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1429861331168844986669290001768031966566821648462497711146179947825515365663912877620657475738969903107071617127320750019231763707026245468341740995756993310808176988244056778255744356348310263623935880520887655467964096430178382730668346715167787639))) (.split 28 (pinCover (nat_lit 1665620077019366854979355507022271331450542663331372482138378502784154114980393915453719436761435617622655512672962408159391461701342055757627738179051847837953897669905372252907170172302524479339808861141362332718855886861080772199197752165581523575)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313158024247669527643635861908941281239167057301282265558802004340975246569542913384648867407403530446059017869354397697510956521271336606647581959702693769264998606821305426268370106746014213016774163222961582750366330869057417936873762465786495936992199252397525879))) (.split 28 (pinCover (nat_lit 40662435464780308180431018210555433569976161493264907766547943261993953718835927889915947615687086707401478862293704125014638879464550143059349173673959082407419153325556371252237963192400845465669291681398836540002740418100501187781658927859285341951062626796396569651218546313900910968847666462565858404819448360594312823)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347562415948305245210282924259157306705324620757739546700809168116981686803542010319739839509431087122406149424808040282598668024709696247613620693053685457898445821449458880289532596977389128477784868890834830374338898707876215)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3264791215366664134259187738262348907475691389564364744852171786435327843675019867137725820599780801051703863138558326719682694642403634805944311090979888214646886376397520180167906962327803901879727032425304690328082587330342385006231281730598680366547996346177227639))) (.split 28 (pinCover (nat_lit 8855955346862280870022075481721947739662770513005624653831383608752910186283604855782579859676898800359327507611162003740423657979459800693465601210633956796327910767694011615797870762217909768539438889483734633932225658111045753823501043681689821527785004200182477682577827908236676215)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 20420442726471024526759980156482041564419941701336232384784348149475796850712064220371807388829104150070012102511756361164673076685473092992188574260139775195468138045172225782501520418147011321677226649346294150264094592037493540038937291244733871337131680748669856707833305015132933912449118539797958007)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 20420442726471024526759980156482041564427993979918826119135673563084721069668045021956459734201009182729260324714714923962841153388323581252644600980782200638384929010954104497512098497025240487679642497212531248557098869330332877341951208147416573662492507613310983254068377895645578520912091892562267511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1440349211021840434161613980686402916838710703731421563492729819148370401148669002089257390792570266591262255284474271635338342306032460363259937208126881015942904626016695448746947267044584047227412424403217583779910764400358702108436189803985570423))) (.split 28 (pinCover (nat_lit 135858476632031513542418207417601775002630415215194644119530172070162950347948716417158209765086876858788887098528638929951591215784168304101327604880469430812010729058555002240679079112052574071)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665620077019366855088518415258393447317932381849776945959543004082161819505944202833856441422806835121683929698746748242321248906747437342132073186101991510077118205169425137972562730628579278085071004627823145125445157181675048220678347581966256759)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347562415948305246607425944904635058255129764062642108348817673841137979635839663839525943235167608383017432862380571010560425224592952098608606418301891934628182187183196626967419587330727314232344975529022449125404180355221879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665620077019366855088327419018476049433016638730523788782852159095444865186684765018945339800433126006057255791026630348124254311034188537179674755686483943047928778301231176356314864847737694742587194897365724898813306377388131358489720037663902327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313158024247669527636643942006944316349370221170767830331180687749885422427350433004895843707339885874351656774000577866976733473242064886988526465157721462804321892798146557255643050439001499135762359108496011070062362691860584124429435583049288683191059221880966007))) (.split 28 (pinCover (nat_lit 135858476632031513542418207417601775002630415215194644119530172070162950347948728691506011011600096437077814779222420021342842988662074332824227909728687600997912177544161792447516006719989221239)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 8855955346862280869989830942467944144162868104879299019322004462204307430634582053378953785211899930001996643769475100491005718409741213688222210759928962189132649895652676042393033508514122622448836960028200047520542506192673192323695350408812973149934243795732128727636428240492563575)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347562415948305245210282924259157306705594515341961430001574748264101331417184998176931187780606737567292121770212809465916765456293551660478714627659729757121211370631863831691582879646735717655626955244699925044158229266827639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 7647754108724014237928840473916309839251954712884947934050559822338495932096271563329848621144794285619614599468445042111508356860314606547508195310597618020220870430686589900449473824273956550806347769869390460103452912414623914812962246928418450507808930488126600799383841963997596791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840658410601081557200548740448402635659077938218145598085214161585808253847354346461040356145092031943436975630064876967153851089740585893917059537462760740364253860656672713120454064688305161076536951080086630563548037317070193806409108665699804464727125969144515447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313158024247669527650627781810938246237082958634572799881358348676673244281718863426096223453388164461220824393667891848088874374301148854184308180936847762473478516095592558197249046770636557707342225619758517924517994105618600398433386589134230097376243693325519735))) (.split 28 (pinCover (nat_lit 1665620077019366854988452292719379025043255214624444256886159219479372398247578182324793391504772386254624592743186251764776083044078728927918959983188530907479172753715804610594744390364923426522375949069435833592916265842871460761493954301922511479)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 1665620077019366854986936161769861076106486253594758638695334436802886658500097361306734800412129711209458634996935345665417064305526124499480691757079560814181980817451951813566920436717829600583472547385874053026400557408827405815573378749585427063)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753256545735446390947785491975094056209693318629620842206718239471145509570891724394387939460690955698202371948002856439668203276207169519318857606149656207549827551926684770642856077486458743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 108573696633390971940025839313799050811090459895297065756248605584087791323039100561429211417878623671854268523434216499907972343209185919410576032421656765189516319558832893930281831050476256621637373906505214718990134398941793102389915755789321375383312618361572340247251315540624817936363862638138055142851652402577920678122532488614121335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665620077019366854986936161769861076106097054293419376989122186911453075444614489965843169763062090560701998782456844114670163419743159228296943639271357405862996874285184235528273342858870819254406532625639916466926632460660469706918652400422357623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840658410601081556970252378677295008522763975327740320967070643801529448613691997261630200934393300362074974159886401998346410296501362997686476178739024411481545348535529210060806505643108329653969448478406047274619347224723984351212647092751440453580778276777888631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 3 2 270403328 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 3 2 270403332 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215969227944935397080458414759565320540258538298617550157218389993278926094332562304241022315149784631895981238763557218286783830102127454216387609483747227740150286873440741270697102444513543101064837860320263122326017425993000517523156648222581864229184461741192962837962601681585953685328067110861746767060765074845505168733185374862576599882653185861488759)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313166017530867223316201059752430649143358464692598355501756982379684330193158118322861426807565930184156985378825544896541068495203096648536837874834635262786377712152644008503239634889073231868717814920421843997332275525234076998155520920153090426482970742219672439))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189605253312835602668127415693117448673637472453515750156129453078767011064671728658878747849308018663267680190486316159892583849618118108919230329227053431)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270242712717688071653209156480557072484880600277131959471293675916361503153982695118828894476493362188219513878917174452425832463455668102839600946172767624203837090858328905885479407873386459120470758179745040503))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901548345707348695704771352636983413444452406241617886738226239409566788802713864066617455924204471185027593012294575720619564136905440327722486061026419122049939589607164553770698694033548569985051537787849335)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50633778238449381043830466443909738551926519245473560404587246816829382764475630722825076495519700440008040950583888809409837745600426402994107780786039179422820450438269109879)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 614040484213917970347624557792461947688035341863476359199028475667749481303357454155994061804574507279361409147164220671276226511549667568700067678515857572186377820480214381826342574775974973660996173236262309405292900713418000759))) (.split 28 (pinCover (nat_lit 1665623596063983807331546964503489087450525565957288937082333539551752323219565026958727608215097621722021933047063992910358895283505755937865092284663811202841222152760064339318619038961165054813760391563960394875593582860377176621695927316604652151)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50881108639923388985423935848327776210949499074463705326020667570683104683664374208879118773034326413397764958715691436010766102792308448721508897454242447197656576567660250743)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 312528892894782044120510998182413843984298806225568060100847132677885895832230145550680716851132467843086230847816886090148165155438798770092489355508482971947181315079089450261133302129906567933114295924762347639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3321227152344368122267978531957280618283136734017523514799015142742639570476937287846552588619513510130162703159706181902833024627363297731196447715030774371610701006273026372612977969831338332746244573250429680750510680513839051388538483559508939900668572732643150711))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189678570549444393646506016779339703947422301353561668820659915997881238483311806210884143592669874888654725270118940822010388441793419040982096165598660983)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 115612933426795257421272829337921040716144957430512636111744270161838895343045345917718941795389782087606517234790359472328624850275555431681706887586696389691977842321134246848765368602824017783)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972457377776221793398708999433339604940607116273626081506565927001412021684242755718112835340144749043308721860658394607046766113702079374623478770441897938171663075900978904434551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270530376243039732389046499377303168005527690468351014964875873204871312491241589884437077151362069205554340934011055334629076743483611965890293248661675344746814936359332127983306788198100558452077408513424492663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7639640699887925168509176309006239033169630001613770936951436882991383911388032294881359128223834295076932884790041633105080519659263622578626463096612503172447508389269039707936205023214723816108796691801177475074084297373999315097525664226681144833911608356910196023844069767040273527))) (.split 28 (pinCover (nat_lit 619252183991409710254890133328199013913375244855216300179528457176027227430189678570549444393646506016779339703947422301353561668820659915997881238361921169971329358906100688333953032287589721987756433224957558701552165082431490423)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972465895228305475375413299815733028957364329121445532580197496388153016878834653156414699960452092209765734228365537875290073155951365008894977096628507714159559083513447527221111)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858763667501039608179406930419855543357005796141508426620593003941052781851205773665784482274630351050318227618411968969030710382278569876124667891157033735252542942556967859135349192467154807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117323848658409829975528620149607614246438710668630006974654103560418520836522105759451985836809208179226175349924035417291488571507367531660281223655561236241474415658689060725455905329966483319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269215342267647835674183714182252092904534881826800870598172816633882061913603891862782890986364250824974828339470414061576809175130751109683655888455723784427142444899372772490333581233285729988492738364949137527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 623137269911025663944086830220313008124779596911363176958212383176752481697881212040060758901719082555549375558425660217487514031941068520776345562854239135869963918956801558694574285945081638622400940613987095292287470621168830839))) (.split 28 (pinCover (nat_lit 623800576839963557074593328660011059539661039015904973673401416170052665343560152902944206007129290925180156311618508804773108299330198869692046542042233099905979794254091375171805132859968005303133581714980730199928365271399532919)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 313268960376213036003126085936253295040130823519510858757107181570793715493959452166182172709999632544893204697870023852128172698123736430058666393381915145289474179896069963727632605346249211582951511723721885815)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 720642562858728483250880533853281028357076939322788026288454059267644955346767979793575807897660377753033743996282717744049219805122684407139953644548056530614145856221333429449835069530227168432684334205178218281517996452825008503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50881108639923388985423935848327776210949931338521190725768701849716637412664136430432934744746074526661186065348409073680384951669337987710431579798825863800887367868175353463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431394279347902725525026489320815634588528142135502735561620643731228414064292329502129188855349146956599881450722392751919081667697252390427203706736083212007956289809116010635711711721617657177180736254925235249650019994665860605689597320236173943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972457130445820319390771528864873645237129309346510365807021370395094863113897495968202639579719536132467555685136054620825959497573539681944268144604959313546374000659444853114743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313402935304377558600979875167449097637631663124353412724303294256548958260861269500764222215293027973621633739293880504762706606355269887180730705635818077734583008797919527278962129472942255391570153648520672420896669288305285851881539404696314216061151803075005303))) (.split 28 (pinCover (nat_lit 3840658410601081557200989147793002269049909947463115439723053532957667531104510911048629414186941984290768054453991052751972044343052676526366770812933595866621314436253009020644503591924016538344879429987806597513105579485213281067662995775600972515184255019554245495)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3316684647725407565874022125313910808446970817037582265492162122367921975915359557399365542727326353281162680908537344246315610726239137335072588623625899368475967033550984405055044838946879957875726660760729343390650774672966596109545361577025776111813102480533883767)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1431390760303285773075992167439536752082931635378423843952547910047863881694233780208408384511396402689456473627558293404950116949752045809323644772923319134041535139103755365688785879821531088239107000388263620975820834314092021522969139491346844279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3265028273581385576965165235124782298190514969150294755044629804414050540603466532503674825810646468386205288689571151655516232802610846731442010058961941672525936401749677822194857820422129750860363691079230714015738831809081281949616049256016581920949844267286858615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 614702265000528354215803348635385621411062495850101582276291351966321822792493416870825473402001545414395906788962450532040929740136001378705905958398824016985025923411875958410019081685595997219828987963995557955785946198143338871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 616218395950046303156361924044715707356507354452123252535247325801119334513113614542893314104250781202176676058373661653851575403380117381584439750851881530089819252254945710672389470404380858279148649471724860889033725566998677879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722349042287132521144197296000338374609421393398199548505720174779852808332305448420326226717616829447389556320180175368693605969757510257990699841522762058933030086538473132800325763852951521038462447200354969062782776860302379383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 1 1 270403332 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 1 1 270403334 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 215977438481028885655728768138142988523824737714367784090807717878632990617795277183674642139601884529114916060637881942336919050272138638943319686447595742176585961052833533585987148656248509307965660837612575301883705600107389098321005250420275540218231435404190702384941735433477465092972912683943921413031132234061307237444445739881387060383412157658697847)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313291974684252022967832419619210596102284977028300926061988931313002869511984764923029224123201982902783805842891468636962461304152455425051587043214926261012941905848175624239776995298573950055156533268906384160338226680544858531765285350892977768318369941259619191))) (.split 28 (pinCover (nat_lit 619252183991409710254890143361265124243070597675568542575130168475199237982978027170636427500848997643435412662164472282069558751534050478561467632370943119307668969097583986449947518029101773883533700943908435740736476237795953015)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270252986577385049261254900097654595336597363530684247656116553738083133972579643921904181969784280565121576005247596462451006972948458732474433450784682893207473795548280204553576503167283524346739461617177593975))) (.split 28 (pinCover (nat_lit 1438386199249899690413970478657901450933901548345707348695704771352636983413444452406241617886738226239409566788802713864066617455924204471185027593012294575720619564136905440327722486061026419122049939589607164553770698694033548569985051537787849335)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50633778238449381043830466443909738551926519245473560404587246816829382764475630722825076495519700440008040950583888809409837745600426402994107780786039179422820450438269109879)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 614064174121477888485237044671974467987488997635766987176569724249819645208217746529497170562573834671813649928761151157393154772032409164560959181236685795996238521758418216997954969034509851180425591979074185243230599181193251191))) (.split 28 (pinCover (nat_lit 1665623596063983807331546964503489087450525565957288937082333539551752323219565026958727608215097621722021933047063992910358895283505755937865092284663811202841222152760060634028302550915819799088905633574682482742563767062347720638899072537820007031)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50881108639923388985423935848327776210949184885936894278730165584729424870159069140074650509322183643289367980064808739028067161837512700526964466560904809259069302925977192055)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 312528892894782044120510998182413843984296873927322470027756493187553284674587145376727416599129698378771393367576802541247234151632639063062732514237400285205895336271023324212988172435654173320625154814559389815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3264925165803246629590321643177492890296471756430062606763030338840922511701452434985678311586041814061859911729388890585950297613468915457397910629399846194336731673495253713619352500425179329050457114339740729935779771760680774516703106666129311336053532941462604663))) (.split 28 (pinCover (nat_lit 619252183991409710254890143361265124243070597675568542575130168475199237982978100487873036291827376244521634917438257110969604670198580941480581859789583196859674364840945842675334563108734398545651505536083736672799342074167560567)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 115612933426795257421272829337921040716144957430512636111744270161838895343045335764199034496958920622634147678739487582273742043566825446470845515184516259002085179294270958023458026953448097655)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972457377776221793398708999433339604940607116273626081506565926991258501776944324856647862970588698171418666977851685877061555252329677194492788877778871074882837768559329528514423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270530376243039732389046499377303168005527690468351014964875873204871312491241589884437077151362069205554340934011055334629076743483611965890293248661675344746814936359332127983306788198100558452077408513424492663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7639931137309517965754645583614502073743327910607806358479669968857296291650663352979499829838647605246518407420719510948976932360962444357670215014783720621749249777736100330078269575084583923195831433025870894144456080332133108498844027118017230712322309241833515523912807441759276151))) (.split 28 (pinCover (nat_lit 619252183991409710254890143361265124243070597675568542575130168475199237982978100487873036291827376244521634917438257110969604670198580941480581859668192560620119580154376656120632870126205179711397550319247876333369410991000390007)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 266585274316864042265803640645992008258708248420905598160392866894992188804182339535257821269224658741072673601503236719685315679105542539147064043432636109832828827542509299759761786021125096355320379833079433335)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135858763667501039608179406930419855543356167795359204952207565447639642663235429124955739465332800794540978710741009730077220613225869340263830927029369268483792655945126312816148880474839713655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919346687799738046076304375585555694576137138532625091513708715996510108297409045516524248971161002090591485861537425148733598834790927363403182431094515684714324851493439095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668804976116115074592402712712289153037756851817356105534407314053927245288581013623218597876926147853449706437075063374635259931157389693400790463301318736778845291299500638841876009496773395679351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 623160959818585582081709590959522506032279000583848101861880278845214231426654670074069628350732962787751221099686726271777287477101607982574261238995330506955335645436790667222670144816097797730411908692414093161229581515066771831))) (.split 28 (pinCover (nat_lit 3840666524965510667605022938006229348533603040802390769326587405604534640677079746547896338289420549554864430240523241598042908551940642063637010457171275218328353154793616170487493327770357091266830225740471481546270006704066496897200554546096942490669575330996489079)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 50881106752767168553346360519594834602392008362244539432885063723666293663306129341241717721558619443273326666942117125699706814701537806689575806682024851602158361288464664183)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 720642562858728483250880533853281028357072483746386716532889666366231473217305029451923778906793085340811633295725584857849873054030081996683008748549779393086204381818766806029118374271238569925767938317818635668347349109935442295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269872849221500261580240920671885741735511857192552567661559557875700306365660522669221766906527974185070436167688631832531618330394400908061644628892299524163702495979584470807729585734963232972140908817803184247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117038696119807401224846973685692198844509675633699879092004508243476566129641116487365012106466334741051127692320895539289083526200678680153631976379809216592882206836562715954437507058540545911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268980443122668823796179311282252625633168452707076613346543372522321620233283808864231130522401041536091487595015089787378808451022927017567822412614933024422493550695406913835874319493252447520611707986643063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 7583841262250019454253229003261590794000715336559133714120615561924463614375566445008414404906723996634060434737002993752577428208184208864910063419030919214536581466334947898354971365453970540942576798944332371608437306455292179867648616849110364997918426021418115920338839253902494839))) (.split 28 (pinCover (nat_lit 7658192107674180183852454095554933745574568335060299803735141439437143664307673891744859814518588272113327888289679511426244529867773917877214954759742350366818948253504167726480701280230276252144566055918466828799259090714161516639847214722027255147300998494535095582768975223508765815)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 270530366209196209916766510921127921260336095928189473031708245368827647023072146425389953815895204372769410141705543361238104157964322234909193419975366308317741427753430462668685054514389868142969413184172329079)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1440345849613252184120340456384536955846033032252010692781767152274618125278545231892028506024943167212075388727013447566356851584022701245996184371464108300914800204479449919200145786875766554736057281186784170178731504526060494721897011275356965495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 8855975767940406137682876793330365233371242824648166694882043611599551329044859427336625471607962835396392809183976611778512936197156127880113291562691824946073358052851580571031954572412528480676899642583777255094578952588565335649082666052291387621957524268504745099478075543814147191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 115202469790486636900745029893153166559628031347451989289858145387748568917184358945555545721818571617652487606236700914021219804260876243388240105686504976993343628759104542021285102393584060279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624650439712467069798735588429588249737126705941022814718346028950594950091107163613071700928576953596136495053517671114212447816133212351103859341307625406848629133299286706706780978269302585478623513187822214911048785222131845495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1440452011072665997482339647291698291688194277015897486586859685308958342720561777491412796754382512945963705018966828035137007068230405586841168418648818819328644042834872836662979551891110883088980739865150920919775987421014132466613617577314290295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 3313142280083977504723690836950126366411522532500947524884424737312504222884361217774290129857292628362443134608285445021705394557089914291852217839303572264297987602492682825685662803731159103349511105215039875274174240819653733255648045000010468528838137402077809527))) (.split 28 (pinCover (nat_lit 619252183991409710254890213592727896550938067418034239344342147569403311852497053909138179579093467838717701411874100778281905679844028119859486208933482931401205913578877617182093427979042602611139325196115960095520063434149857655)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 21690744788310599257319115850604282895637961723454072241219163178282171813123342342857618692252847477907615377612986360538119442900648498248037150108297463159)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50633778238449381043830466443909738551926519245473560404587246816829382764475630722825076495519700440008040950583888809409837745600426402994107780786039179422820450438269109879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 50881108639923388985423935848327776210949931338521190725768701849716637412664136430432934744746074497712722044253165621705242875122175294763978542414465949196960964339569788535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 115612933426795257421272829337921040716144957430512636111744270161838895343045335764199034496958920622634147678739487582273742043566825446470845515184516259002085179294270958023458026953448097655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753543581204972465895228305475375413299815733028957364329121445532580197496388153016878834653156414699960452092209765734228365537875290073155951365008894977096628507714159559083513447527221111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269594245594037295045260973293654633983525460317800475813937875431353841157951394790624500566312680379433784701871394886322323879896924910779475213015527895950744017045280047715480210651675628418441620738131691639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270262037225263512319610111015238928432701652729262491679129751307226015233947258581923586979335314998648349482598764827974718688875669205731326359596507287555119692941872195148469762352788141354505803179992877175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 270403334 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 270403335 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 11 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 270405383 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 404623111 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 406720263 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 406785799 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNNYYYNNYYYPNNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 415174407 sub_105NNNYYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNNYYYNNYYYPNNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 482283271 sub_105NNNYYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNNYYYNNYYYPNNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 515837703 sub_105NNNYYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNNYYYNNYYYPNNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 520032007 sub_105NNNYYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNNYYYNNYYYPNNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536809223 sub_105NNNYYYNNYYYPNNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 14 sub_105NNNYYYNNYYYPNNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536825607 sub_105NNNYYYNNYYYPNNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_105NNNYYYNNYYYPNNNNNNNY sub_105NNNYYYNNYYYPNNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536833799 sub_105NNNYYYNNYYYPNNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNNN : AttachEnum :=
  (.split 15 sub_105NNNYYYNNYYYPNNNNNNY sub_105NNNYYYNNYYYPNNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536866567 sub_105NNNYYYNNYYYPNNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNNN : AttachEnum :=
  (.split 12 sub_105NNNYYYNNYYYPNNNNNY sub_105NNNYYYNNYYYPNNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870663 sub_105NNNYYYNNYYYPNNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_105NNNYYYNNYYYPNNNNY sub_105NNNYYYNNYYYPNNNNN)

private theorem sub_105NNNYYYNNYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870791 sub_105NNNYYYNNYYYPNNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNNN_ok_lit sub_105NNNYYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNNN : AttachEnum :=
  (.split 5 sub_105NNNYYYNNYYYPNNNY sub_105NNNYYYNNYYYPNNNN)

private theorem sub_105NNNYYYNNYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870823 sub_105NNNYYYNNYYYPNNN = true := by
  unfold sub_105NNNYYYNNYYYPNNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNNN_ok_lit sub_105NNNYYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPNN : AttachEnum :=
  (.split 3 sub_105NNNYYYNNYYYPNNY sub_105NNNYYYNNYYYPNNN)

private theorem sub_105NNNYYYNNYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870831 sub_105NNNYYYNNYYYPNN = true := by
  unfold sub_105NNNYYYNNYYYPNN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNNN_ok_lit sub_105NNNYYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYPN : AttachEnum :=
  (.split 6 sub_105NNNYYYNNYYYPNY sub_105NNNYYYNNYYYPNN)

private theorem sub_105NNNYYYNNYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870895 sub_105NNNYYYNNYYYPN = true := by
  unfold sub_105NNNYYYNNYYYPN
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPNN_ok_lit sub_105NNNYYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYYP : AttachEnum :=
  (.split 4 sub_105NNNYYYNNYYYPY sub_105NNNYYYNNYYYPN)

private theorem sub_105NNNYYYNNYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYYNNYYYTrie [657159] 8 8 0 0 536870911 sub_105NNNYYYNNYYYP = true := by
  unfold sub_105NNNYYYNNYYYP
  exact sub_105NNNYYYNNYYYJoin sub_105NNNYYYNNYYYPN_ok_lit sub_105NNNYYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNNYYYNNYYYTrie) [] sub_105NNNYYYNNYYYP))

private theorem sub_105NNNYYYNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657159 8 0 sub_105NNNYYYNNYYY = true := by
  exact sub_105NNNYYYNNYYYPin sub_105NNNYYYNNYYYP sub_105NNNYYYNNYYYP_ok_lit

private noncomputable def sub_105NNNYYYNNYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNNYYYNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657158 7 0 sub_105NNNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNYY : AttachEnum :=
  (.split 0 sub_105NNNYYYNNYYY sub_105NNNYYYNNYYN)

private theorem sub_105NNNYYYNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657158 7 1 sub_105NNNYYYNNYY = true := by
  unfold sub_105NNNYYYNNYY
  exact joinPieces sub_105NNNYYYNNYYN_ok_lit sub_105NNNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657156 6 1 sub_105NNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNNY : AttachEnum :=
  (.split 1 sub_105NNNYYYNNYY sub_105NNNYYYNNYN)

private theorem sub_105NNNYYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657156 6 3 sub_105NNNYYYNNY = true := by
  unfold sub_105NNNYYYNNY
  exact joinPieces sub_105NNNYYYNNYN_ok_lit sub_105NNNYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657152 5 3 sub_105NNNYYYNNN = true := by decide +kernel

private noncomputable def sub_105NNNYYYNN : AttachEnum :=
  (.split 2 sub_105NNNYYYNNY sub_105NNNYYYNNN)

private theorem sub_105NNNYYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657152 5 7 sub_105NNNYYYNN = true := by
  unfold sub_105NNNYYYNN
  exact joinPieces sub_105NNNYYYNNN_ok_lit sub_105NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYYN : AttachEnum :=
  (.split 3 sub_105NNNYYYNY sub_105NNNYYYNN)

private theorem sub_105NNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657152 5 15 sub_105NNNYYYN = true := by
  unfold sub_105NNNYYYN
  exact joinPieces sub_105NNNYYYNN_ok_lit sub_105NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYY : AttachEnum :=
  (.split 7 sub_105NNNYYYY sub_105NNNYYYN)

private theorem sub_105NNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657152 5 143 sub_105NNNYYY = true := by
  unfold sub_105NNNYYY
  exact joinPieces sub_105NNNYYYN_ok_lit sub_105NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 28) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 411376923979991786084407312850795188108592444269116688661741687)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 657024 5 23 sub_105NNNYYNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNY : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNNYYNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656912 5 14 sub_105NNNYYNNY = true := by decide +kernel

private def sub_105NNNYYNNNYYYYTrie : Trie := ⟨16460697002437672760952738959697575449073575316401462113789355575023577414523164695411659890791828221092307643256057197202606272612590421022222347336062282874259060355034665409242227529495389249894517210975157252180068401893495870550552986536646111964815419709844360549934087870268070633759674665636576519602643315042653427884509337383573010434651660792063963053875429490301178123544743826854883148359796847609761089236933660129924166592371294843048376415965531546466783720572272008272289875806638321642294485437624728557783734107035919853201518832⟩

private theorem sub_105NNNYYNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870911 e = true) :
    checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656911 8 0 (.pin (.branch (some sub_105NNNYYNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_105NNNYYNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_105NNNYYNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_105NNNYYNNNYYYYPY : AttachEnum :=
  (.done 7 (.cover [(1,33554560),(1,16777232),(1,72),(1,67108864)]))

private theorem sub_105NNNYYNNNYYYYPY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 32 1 117440728 sub_105NNNYYNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYYYPNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 64 1 58720656 sub_105NNNYYNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYYYPNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 16 1 235013128 sub_105NNNYYNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYYYPNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 128 1 29491968 sub_105NNNYYNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,65537),(1,8912896),(1,2228224),(1,4194304)]))

private theorem sub_105NNNYYNNNYYYYPNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 256 1 15401473 sub_105NNNYYNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16779264),(1,33587200),(1,8392704),(1,67125248)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 8192 1 125884416 sub_105NNNYYNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,8392704),(1,16842752),(1,33587200),(1,4194304)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 16384 1 63016960 sub_105NNNYYNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33554432),(1,67108864),(1,16778240),(1,2048),(1,524288),(1,134217728)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 4096 1 252185600 sub_105NNNYYNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 16777216 1 113410048 sub_105NNNYYNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 32768 1 14877184 sub_105NNNYYNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,512),(1,65537),(1,2097152),(1,9437184),(1,268435456)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 4194304 1 280035841 sub_105NNNYYNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,8390656),(1,524288),(1,67108864),(1,134217736)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 33554432 1 210242568 sub_105NNNYYNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,2),(1,512),(1,1024),(1,65537),(1,2228224)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 8388608 1 2295299 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 17 (.split 18 (pinCover (nat_lit 117203554418307525315011815988318237462257148080919687618591738678001707113316850004630371869636354005291860805443732191504292645510227988393865059060897433796762776314863581321823583468512282487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 65536 1 394766 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,1024),(1,2048),(1,524288),(1,1048584),(1,134217728),(1,268435456)]))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 67108864 1 404229128 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 9 (.split 0 (.split 1 (.split 10 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 117323839955775022402546793111432965944342640241305639342685528398572209078368042189497525032439091643991542636022354465445412864889747646970037880905636118962563576749478271745369811548483159927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 10 (.split 19 (.split 20 (.split 27 (.split 28 (pinCover (nat_lit 313268318741309221799871894000654917540529298115738113313553823401877377802279351768581243943281949480336093451502958815303881694771199852115449727917352181318193473494044851926444177172375166690953510607923447927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 2097152 1 404227587 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 720808390043196805953295843693803631151863772903491201285445619212916281598337750082965070354090824416213029330589038859112287088420589412038366006876982108936558486390402079977870821525440225195843858664731646294645641066691234167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 134217728 1 270011395 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 7639640983518219692749419742035226361854965020128968316665651085171074857086938728206951614171685751541230049526947010567772488047562386705227095566193644237537318185626067617193004991507496234891653248935865098454083027302957680580931432288520701459056368911303355257265427785813331063)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 117199098841906215559569152215229943343002996581781090747622371421927695229824538499902858406003172754159511721835935389371932766302489607869764849924292066189545300929765292466938311722992338807))) (.split 19 (pinCover (nat_lit 3288982736095397128839238038897735469041751799433042083943736675231043090389804265511496329143364500768956533182223244064347727639600312809416178528803194944365643257868930873005176834091058027294758444267812659591949073881136708052533633547235416124621569253893475191)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1436856770949774674719792509562349413593501436599394835739373721518144820954731018125650948727737833355037362295308765093920755469600290016644091094384057190405574011429090441902835385057998380344760998926684363584889371663578796611866216703941872247))) (.split 19 (pinCover (nat_lit 3313166140535899825656114896051302068931756418967785741246713138749387565819000303661079556399836776816301062973653239742834429430909843904054229231532486053328055672157059730923981187571138771054937359356357438804932609711636666975120149582208693224024173486880590711)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436856770949774674719792509562349413593501436599394835739373721518144820954732952281393669767680857151760118783115360016046218895319990584311839259350066705817669117016955737071013774642524486661910224573243858794538167300629753675353535431898761847)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343641226098929282713881925719631954935240854964427744264314688728599791533548660942806847349358345720666469406869809395899951539870741474595050365970240753504059284070266370893970533254236023))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850638988049094370240646532917020388041152117592817954193615539494681023066915364264529769000792835833365155325683144483161573866784162862707624315605946596976362076529925952617708622091184507767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014109235595264264095599042814465449852381595337736885114310471244377724111089757521022659173634622549035555567331318926118213663149066103)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436856770949774674719792509562349413593501436599394835739373721518144820954732952281393669767680857151760118783115360016046218895319990584311839259350066705817669117016955737071013774642524486661910224573243858794538167300629753675353535431898761847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343641226098929282713881925719631954935240854964427744266475380275266054904642631046755606480108476769719448359535442608718072546262919847981660097207440237312480363711308454009279630074251127))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524125179395703773786900043084573220797279517913509163747259461150206111862716506167990137066813244799175443383002563840344130841893220586932039899488222663166479882158869367)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953016269927141930527466693012918414208983131726386789864066738730674259346916863615375141458693772618564279413490691472962017300844207212407)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3288982736095397128867205611811731037810030395344025812971681954354166712305315627632163429542861813632034522322847246111745879425124085353571025483197429243913117790013394297466643417711423707478804802863057280520334492752265386132020677504109804811882986812911651703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953016269927141930527466693012918414208983144607885267539687009189958299965504252992171146127504212081292559692425288958786652684072657160055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343641226098929282713881925719631954935240854964427744264314688728599791533548660942806847349358345720666469407107183178836449740489061993862860577069444222068622440351154418110192449016104823))) (.split 19 (pinCover (nat_lit 1426368891096779227216854133764341816337883612911475030304051579322958606268525298521185055885125518594785217727877160565721784887884668716179644091699666763212779808642343418811485936503118395383737451138668807916453130446719218729895435689536785015)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014109235595264264095599042814465449852381595337736885114310471244377724111089757521022659173634622549035555567331318926118213663149066103)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436856770949774674719792509562349413593501436599394835739373721518144820954732952281393669767680857151760118783115360016046218895319990584311839259350066705817669117016955737071013774642524486661910224573243858794538167300629753675353535431898761847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953014109235595264264095599042814465449852394476836214560734580930528418342698479134317027327984074085277315834501928804750753596891599013751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569152215229943343003113821156833953016269927141930527466693012918414208983144607885267539687009189958299965504252992171146127504212081292559692425288958786652684072657160055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 268270171787666336912606399278212554746428292942070820328816813374968161593540142865535665998516155100902207240512719295670472050825310794580839965960955779598187938430177362183920875177000962974087239399159957623))) (.split 19 (pinCover (nat_lit 3288982736095397128842733998848733951540709750099687351107979994559121496850639305066241314827524125179395703773786900043084573220797348007707125912585717052242779268280587867177516801522511799656205425201721104822094511159126353243906868639147867325802601711334853495)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045119454981881143150028603890975411289945119872640283564375144220516286011479636502739181754247980658632135236554007572194461224856746755679495700492894115376872858005635100201667426681686135)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436856770949774674719792509562349413593501446632460946069069074338497063350334663580565680320469279069083710681296230243788514108810825393927882260727987731300369738201839965182853530487628907817606515041306466245330845901234350119126476807240616567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569154102239948798127852231636116124339983421063153717028910817084465875415724714116900962158016947280488101901842783786144095055044117804054809448182504604560138421123745655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 270242722750754181984045119454981881143150028603890975411289945119872640283566535835767182549382573606606687940885010993206162789809252726286116702618019981405802964031070352858901009715963274960736137836189780087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 117199098841906215559569167311309987011518120275027061708425433617564787605470335998969430584753303410251965920191846210654491549636562603600800749365294577274700228980262778192490109477271439223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618612590104707086745208626789722759696019215149812596930697005709056707814242972224088297578588859436668332432074968067144447969094938456537044558319301975053981874622498817884551828469661530503675796628311709243729797758697146743))) (.split 19 (pinCover (nat_lit 3289108693248781928494365358715513898499659952342949839805824440405018666780289658646371754449364275022858616003176745506733566821840798752230132252410624085333506694806016761795182893922483859817139793406313769564799103691821872204124986822052209857341592316024982391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907424885395909008756713030479512980401193708265136219390147750104163284323185779252085343720346177796550205713160468454697681029623253623)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502513894140361777194903086375036481465304761861527195371512041187835077111791257218324342762279851685810730121168098955084352281448298402489699809395991116762896405508678402108232011165096856455799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907493375189525757595170621572086136819065069274662883967233467498143731545075866864819271408132160726373472946505834305378107392026282615)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144073788907502514464445438982052420989888562821672896644721197875966805907493375189525757595140918858873191649172977877564738106856498419349189109677181741334956593078070236902909465643592166410485837092424311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 1436911396157510630596011245875760394115144083821973612844159798259334294816591599861993683449433143115199558704088363602931820971086005431188129138196986094757363505273504858146933952793351834651499109246747618450014590040796151937195353300595182199)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 623184672860820851704496197947709599439752920465909863782736329375949365874346782543473702459045356618022976572632583097387868065488950224456047829681072839163956256987602678756699448986838968033936237572672221409380716686622132599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 8 1 921095 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 116343354190629403216705476493219399696049533905570118172580506937925210082243342898617194720084730431706759058300919138679215456869149266501899972957163149555448624040315975105681821592173348727))) (.split 19 (pinCover (nat_lit 1426365372052162274873759461980231753934014338515666359227348529312622820615753460960521441355732480154559753013855956323115096545328714634040428166858906671693363882261083893966317807133510054883814928577112683278106043999064602317764850863850916471)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 1436853251905157722376697837778239351189632162203586164681000424413793799050054376927581024113234326085971330369476097759946782187314453159883642046838910552855677136994954408733861210649376142502138715090442305186659420489048434384668433790638688887)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330301484791874554805393280488853322609570310686570522238932584283158648323527564161153122216269919346298436782023857049584878718976853879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381332462176338540818176487250592802081740320441735623501191360843713040271129301422015271921736407915361542294705384011085483965900035000183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330301484791874554805393280488853322609570310686570522238932584283158648323527564161153122216269919346298436782023857049584878718976853879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 117202997488253777365824545049043568271087663109009807314248860980838202419526322872764019938187983216179513691485075605759098754497066607073360988452251099335958434457848054938923377719661102967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 1436907929623507337183259942235548887295269964677258118534209453484141468997568806628885505901637999719005410294337593826243904863086091282286643307124763383270798439588782055403270037007896566969165035479269730136040604470875931320466507463386008183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 131072 1 790023 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 28 .skipTie (pinCover (nat_lit 117198811806436689493560746782729711084117406871762524381330301484791874554805393280488853322609557429188092846618662124999118029736138187365148453405830456618018157847426371224949495490526906231)))) (.split 20 (.split 28 .skipTie (pinCover (nat_lit 624651897852891455111737445454285415209269308525147500772352291048771875157745335033020872880111053516064136251871593627098772854422705979481242577414007287509771753438499259015180263066207205398912339520345010850048276996232317303))) (.split 28 (pinCover (nat_lit 270529714541226285383091153325183613194720318422203944082004861063903475791055905464053466378961648481089732039000980843974859882756598404125335381967680190265840165223368438776270943394776275192437572340788234359)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 1429861332003160757377265805495430867917958806782036413550733804029984578996016984642985888423714361204954611860523738864453259502569262592217014922455897966020629948643241034301294779084317189740239244838637873330370619544164798627244630946511653495))) (.split 28 (pinCover (nat_lit 269214680565834388670224714165132202552978742181100259697002889605999570568449904507892985917659613758475240902873079654430941137420448799268490062543424982803963505043250798466589982685141864572663924948973652087)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093703385173982392598213342130399149220696579030448123945132817072230471098936085756563362741345950875263514469620919828424376701888475202932443190013617425991385273340295265166922180430193942435842808484722748164471)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 17487188578523625737685916814105347866433238008447709848946289377136494082270211593604214464544065836509825438487722590057302428094950770199183271419779979163624814785399326367912682920885643090187997088604317620259876445981837892538679002773675066942051158947225681716987962360165956122931483805149760887))) (.split 28 (pinCover (nat_lit 313268318741309221799876227678762323869007940933990286203487956976207318249858235543901604880955817343671042955916897728329121662680483915220811883760336179753400869148031426407804622937611775098700759584765773943)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093662043512931130558132857320809566434430260391541977197048695906391698594536486829174136520495739412726304806167904413590936879560850701329201437069954834826766089448788002169411420149848180713018553863041645218167)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 313268318741309221818660651159122488825892244247886030966680825322751503566381246519658166524260835508484432082387337042599801490603692094545460263411928746404940397520860845239634090620523275037173916365978863735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 270242060892023378953646561272135965731522413273748088582807119162680121292426542271275335198826544351291696437653865602593926757015352688690738136081639744937623060617346532383396334995948874624878020325954095223))) (.split 28 (pinCover (nat_lit 116753582745913875467573726057777152235243932546380920549503043688638897948460129766020899902790454251333609424284962279012943016855641986058988396000494537304382206768216061952196455932674443127)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 3840658412524882744347960853490721456319741680055492529683187548726232895574425876292194729630695957901723968729711441548707608548804333529134606659453850060474515784681600876644850287346035400678098387065409905908401970606756569152120699811155554349609317328956427127)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135822832632750095428405557122780247300556221341940616928210556222535581855155216689672125931894284063751554859130133163904707300226494321274730430179284451454817060466221821921823799760952493943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093660728478955738661418528918359604080247716052930334498115137718401878090302124345727377785381335640329429596141329943352655799561027309907163310067023578736303354580697068221864342705681799188928594153874678483319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 135822832632750095435363674444674429489160614294982089895866227081745043998986471343320464853383764442934697787313849106369946162353619806934342873693817593543817790939058286361863613754889013111))) (.split 28 (pinCover (nat_lit 270529714541226285383091153325183613202615604434371238681013117564710933890394034757572405915356641514104437321412189880449496533964101356801404067226937808160222892846824050187261749945948907753024787360712493175)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722349042287132521146828005742943338288315576037707894591632743856889944210019720542726163972470794252819134465654935400920020094802463137739753874330126043939717727057604736175940674775842703649692648756260801705328776955117439351)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093706014961483124559326950515075589221133710995417369305111653642152215998982079667081869275662354990191146724479963978329291761315556103593438431875562679592376174646544642733480184514826273049625458681835661035895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 7647754113159997756428689527677854779093343262607181393220685194318516730501646012572499943841163032522531232245684667624372403768105908715738875522068472445821464736765801040078701626580128214563927989329564353921087227208151647929658583385693703776824233882453172816444475031529983095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269214680565834388689289556410895448932047968100582522211077297363908636864089139422808213158233607587853915733879048372780369585598551262285740071167454708463998781014824562048018735598995317184956488029831694455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117198811806436689501884838012699798355955876605419290796495653529997639614418148595888483428060204026159572678230718059846766891561985659064387199677178722682242375005758533415709262830155925367))) (.split 28 (pinCover (nat_lit 265927095627354646882167861599510208371593018158866364697540653262169640353902787803988766481209580741863688087321287275478008369952345862198553552652611854086779021857796539080217535972845066098111510904218847351)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093662043512931130558132251411029331819884724273928048253164088625945256252398523644637577999060344405520062713942683593584607917863573830306014551189082325263757121251413785851860362723384243163823653458119680592247)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 1665620077853682625704010231427378675504092958312474396052443201004333578575219017754260480615480601132465838272502592951226761916757245093462448175232157446790655052837633927066364896608858600958844054696789891713545451748028264434110190325749516919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3840658412524882744351456813441719938818699630722137796847429583861040246319799646876037920647257732892359739681117565676667532429698299664476402666414851890936010415862456144551873682899774254735655932546606158816236315128038678009247801645073503908465764818323901303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919342913633512154996553728372805324602075350211482912233104345314873559515082015139873548582551900164302661184982936471451648829394917873689078703184575535717229954112947831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269214680565834388669083825745939824370953775672375123015040898477527310847923613659227780178993950347189076648688196815317709956512628710187312999280678635763916032827381842413715627368268175670807234786807253111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117202997488253777374148634392003650087800661178306105502453363683877588609108759549185795730162255373946380642129552738132696423692341330287836432425047230820395404746920828648828018514587617143))) (.split 28 (pinCover (nat_lit 50509988585433395346250621800721041150886173624499813706594096469457168338743242879115750050127207242021476466068464407987005644392497585709796676728935658377191823365370283639)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 722347562777775093662043512931130558132857320809566434430384056742714201019412194246327663940576974404360822745126904181669722250287697261804225005893325313327342159668107400708080725298364820331490872509219864368362195421164472695)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135822832632750095428407489421025837373646860832273228085853985422051918662305275295864886791402150839372974922205745394424677794514445379827001967047522958752237892538398638137276074114580481911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 270529714541226285383091153325183613202615604434371238684867861526221589546482941732039997078932403719048515358437271417902857137374177729972013674830611168825806686070948703814727087143412422080236545463516530807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116753256613787501729550550385554794467301063492255921108919347825214163752356756657470239092625200439680110725906720019908733713852700512120244004900804747668650080278291604455700606332386674551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 269214680565834388689329934251428269704522364094148740358837630186249730428023136379506895930660772101073227826701648414525829865305369541440715737076371406922732024485577076938897136812009491685367602066033346679)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919342913633512154996553728372805324602075350211482912233104345314873559515082015139873548703701660422607167641753695063745294198594092154858298585604111228086488318679189111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 .skipTie (pinCover (nat_lit 117203271665934773331859256182321608986852283002845472277912754147391833768492387899283998361976224187071821896096480416804785280010749111478329873826086012631458655454370487790707473112607295351))) (.split 28 (pinCover (nat_lit 116753582745913875467573726057777152235243932546380920549503043688638897948460129766020899902790454251333609424284962279012943016855641986058988396000494537304382206768216061952196455932674443127)) (.done 7 .triv))) (.split 20 (.split 28 (pinCover (nat_lit 58919344800643517614427778082188794750338307119665799204572264979432366170799769957260741995372256075622510148589802848917554381400649261007531100101303357304089928789517141623)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 135823158760507030801289193207662070027685368376717984327171372401190023807495120912461579283504220679762342472819014430472188639154222360968093997732279022746203596196628311949830899045218125687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 624675610533299936314784578469150287839333849183735859039785257605743725873809122120855694128710109586270663399454933631291444122535271666239191192985201081680056593555295951956897426831665319129669406149743015619774888711542671735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116632966588729915813971181935830800431812099025219397815864875154992997410625998029936736464665549939835248826304057174387402160560302806525123838964173946355861175894354881970852130406688884599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 3321345239219587828583462570328444134729652845441797669353472310981980624027870436887609477280713855350524787991000807472152392159730000954385515473583987675915534934493036421412059478670893075494921130025156689589437137986317351325280046160678572315166518917913906039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 58919344800643517614028792698940884437671118510668455605588773377743395937175844680412395111121227277010890627447049781709249832531444813127529954689207202621355002013584459383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 28 (pinCover (nat_lit 116632692411048919856260703467891877854142623481152138952186531093681312020217160381762010603963686600428609768309840501719775308738091878336371830366670864868249151842752864258185074887692388215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 270274055 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 270405127 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 270405135 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 27 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 404622863 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 406720015 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 473828879 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 473894415 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_105NNNYYNNNYYYYPNNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 482283023 sub_105NNNYYNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_105NNNYYNNNYYYYPNNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 515837455 sub_105NNNYYNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_105NNNYYNNNYYYYPNNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 520031759 sub_105NNNYYNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 15 sub_105NNNYYNNNYYYYPNNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 520064527 sub_105NNNYYNNNYYYYPNNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_105NNNYYNNNYYYYPNNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536841743 sub_105NNNYYNNNYYYYPNNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 12 sub_105NNNYYNNNYYYYPNNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536845839 sub_105NNNYYNNNYYYYPNNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_105NNNYYNNNYYYYPNNNNNNY sub_105NNNYYNNNYYYYPNNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536862223 sub_105NNNYYNNNYYYYPNNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNNN : AttachEnum :=
  (.split 13 sub_105NNNYYNNNYYYYPNNNNNY sub_105NNNYYNNNYYYYPNNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870415 sub_105NNNYYNNNYYYYPNNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNNN : AttachEnum :=
  (.split 8 sub_105NNNYYNNNYYYYPNNNNY sub_105NNNYYNNNYYYYPNNNNN)

private theorem sub_105NNNYYNNNYYYYPNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870671 sub_105NNNYYNNNYYYYPNNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNNN : AttachEnum :=
  (.split 7 sub_105NNNYYNNNYYYYPNNNY sub_105NNNYYNNNYYYYPNNNN)

private theorem sub_105NNNYYNNNYYYYPNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870799 sub_105NNNYYNNNYYYYPNNN = true := by
  unfold sub_105NNNYYNNNYYYYPNNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNNN_ok_lit sub_105NNNYYNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPNN : AttachEnum :=
  (.split 4 sub_105NNNYYNNNYYYYPNNY sub_105NNNYYNNNYYYYPNNN)

private theorem sub_105NNNYYNNNYYYYPNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870815 sub_105NNNYYNNNYYYYPNN = true := by
  unfold sub_105NNNYYNNNYYYYPNN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNNN_ok_lit sub_105NNNYYNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYPN : AttachEnum :=
  (.split 6 sub_105NNNYYNNNYYYYPNY sub_105NNNYYNNNYYYYPNN)

private theorem sub_105NNNYYNNNYYYYPN_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870879 sub_105NNNYYNNNYYYYPN = true := by
  unfold sub_105NNNYYNNNYYYYPN
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPNN_ok_lit sub_105NNNYYNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYYP : AttachEnum :=
  (.split 5 sub_105NNNYYNNNYYYYPY sub_105NNNYYNNNYYYYPN)

private theorem sub_105NNNYYNNNYYYYP_ok_lit : checkAttachEnum 13 1 7 22 15 76 sub_105NNNYYNNNYYYYTrie [656911] 8 8 0 0 536870911 sub_105NNNYYNNNYYYYP = true := by
  unfold sub_105NNNYYNNNYYYYP
  exact sub_105NNNYYNNNYYYYJoin sub_105NNNYYNNNYYYYPN_ok_lit sub_105NNNYYNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_105NNNYYNNNYYYYTrie) [] sub_105NNNYYNNNYYYYP))

private theorem sub_105NNNYYNNNYYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656911 8 0 sub_105NNNYYNNNYYYY = true := by
  exact sub_105NNNYYNNNYYYYPin sub_105NNNYYNNNYYYYP sub_105NNNYYNNNYYYYP_ok_lit

private noncomputable def sub_105NNNYYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 28)

private theorem sub_105NNNYYNNNYYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656910 7 0 sub_105NNNYYNNNYYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYYY : AttachEnum :=
  (.split 0 sub_105NNNYYNNNYYYY sub_105NNNYYNNNYYYN)

private theorem sub_105NNNYYNNNYYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656910 7 1 sub_105NNNYYNNNYYY = true := by
  unfold sub_105NNNYYNNNYYY
  exact joinPieces sub_105NNNYYNNNYYYN_ok_lit sub_105NNNYYNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656908 6 1 sub_105NNNYYNNNYYN = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNYY : AttachEnum :=
  (.split 1 sub_105NNNYYNNNYYY sub_105NNNYYNNNYYN)

private theorem sub_105NNNYYNNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656908 6 3 sub_105NNNYYNNNYY = true := by
  unfold sub_105NNNYYNNNYY
  exact joinPieces sub_105NNNYYNNNYYN_ok_lit sub_105NNNYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656904 5 3 sub_105NNNYYNNNYN = true := by decide +kernel

private noncomputable def sub_105NNNYYNNNY : AttachEnum :=
  (.split 2 sub_105NNNYYNNNYY sub_105NNNYYNNNYN)

private theorem sub_105NNNYYNNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656904 5 7 sub_105NNNYYNNNY = true := by
  unfold sub_105NNNYYNNNY
  exact joinPieces sub_105NNNYYNNNYN_ok_lit sub_105NNNYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_105NNNYYNNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656896 4 7 sub_105NNNYYNNNN = true := by decide +kernel

private noncomputable def sub_105NNNYYNNN : AttachEnum :=
  (.split 3 sub_105NNNYYNNNY sub_105NNNYYNNNN)

private theorem sub_105NNNYYNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656896 4 15 sub_105NNNYYNNN = true := by
  unfold sub_105NNNYYNNN
  exact joinPieces sub_105NNNYYNNNN_ok_lit sub_105NNNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYNN : AttachEnum :=
  (.split 4 sub_105NNNYYNNY sub_105NNNYYNNN)

private theorem sub_105NNNYYNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656896 4 31 sub_105NNNYYNN = true := by
  unfold sub_105NNNYYNN
  exact joinPieces sub_105NNNYYNNN_ok_lit sub_105NNNYYNNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYYN : AttachEnum :=
  (.split 7 sub_105NNNYYNY sub_105NNNYYNN)

private theorem sub_105NNNYYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656896 4 159 sub_105NNNYYN = true := by
  unfold sub_105NNNYYN
  exact joinPieces sub_105NNNYYNN_ok_lit sub_105NNNYYNY_ok_lit (by rfl)

private noncomputable def sub_105NNNYY : AttachEnum :=
  (.split 8 sub_105NNNYYY sub_105NNNYYN)

private theorem sub_105NNNYY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656896 4 415 sub_105NNNYY = true := by
  unfold sub_105NNNYY
  exact joinPieces sub_105NNNYYN_ok_lit sub_105NNNYYY_ok_lit (by rfl)

private noncomputable def sub_105NNNYN : AttachEnum :=
  (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 803665373132373533583905523738954063927309033509816683724919)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 784781389477488023950370000159700611197298726045991043175)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 3298240336706599437774277550494740610868910923716062455662116983)) (.skipNonCanon false 27)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 588575752313759976455092360999086754072046202286442020967)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)])))

private theorem sub_105NNNYN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656384 3 447 sub_105NNNYN = true := by decide +kernel

private noncomputable def sub_105NNNY : AttachEnum :=
  (.split 9 sub_105NNNYY sub_105NNNYN)

private theorem sub_105NNNY_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 656384 3 959 sub_105NNNY = true := by
  unfold sub_105NNNY
  exact joinPieces sub_105NNNYN_ok_lit sub_105NNNYY_ok_lit (by rfl)

private noncomputable def sub_105NNNN : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 392510420769652260321740376219079249793559558594811330663)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 109322009956495372950374482972184199066244335428030247001587831)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 392319244299806158687871749917776820097688457359612117095)) (.skipNonCanon false 28)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 392366760656471568688866347415533317524493520654641922151)) (.skipNonCanon false 28)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,2),(1,17),(1,68),(1,136)]))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136),(1,256)])))

private theorem sub_105NNNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 655360 2 1023 sub_105NNNN = true := by decide +kernel

private noncomputable def sub_105NNN : AttachEnum :=
  (.split 10 sub_105NNNY sub_105NNNN)

private theorem sub_105NNN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 655360 2 2047 sub_105NNN = true := by
  unfold sub_105NNN
  exact joinPieces sub_105NNNN_ok_lit sub_105NNNY_ok_lit (by rfl)

private noncomputable def sub_105NN : AttachEnum :=
  (.split 11 sub_105NNY sub_105NNN)

private theorem sub_105NN_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 655360 2 4095 sub_105NN = true := by
  unfold sub_105NN
  exact joinPieces sub_105NNN_ok_lit sub_105NNY_ok_lit (by rfl)

private noncomputable def sub_105N : AttachEnum :=
  (.split 12 sub_105NY sub_105NN)

private theorem sub_105N_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 655360 2 8191 sub_105N = true := by
  unfold sub_105N
  exact joinPieces sub_105NN_ok_lit sub_105NY_ok_lit (by rfl)

noncomputable def sub_105 : AttachEnum :=
  (.split 14 sub_105Y sub_105N)

private theorem sub_105_ok_lit : checkAttachEnum 13 1 7 22 15 76 forb0Lit [] 0 29 655360 2 24575 sub_105 = true := by
  unfold sub_105
  exact joinPieces sub_105N_ok_lit sub_105Y_ok_lit (by rfl)

theorem sub_105_ok : checkAttachEnum 13 1 7 22 15 76 (buildForb0 29 1) [] 0 29 655360 2 24575 sub_105 = true := by rw [forb0Lit_eq]; exact sub_105_ok_lit

end CertAttachK13L29
