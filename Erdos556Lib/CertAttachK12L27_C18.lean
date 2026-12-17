module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertAttachK12L27_C14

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

private noncomputable def sub_18YY : AttachEnum :=
  (.split 11 (.split 9 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 3987684682502206374664841367862706247)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1430035287196728190352764252685277715224526935)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3987726572530784958097988159187451975)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 408072994864590632083052327167683199047)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 376793434773462430573267065753949897708923781207)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 182693279903256604532191989248864127348635074647)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2993338086953690363584509931955731037270565713936487)) (.skipNonCanon false 18)) (.skipNonCanon false 18)))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 174261272958826168893326744191284478023)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2831532806273984458214640574768799111250007)) (.skipNonCanon false 26)) (.skipNonCanon true 20))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 67874840983622364009985467143606566983)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 67874029687470331700535081004251021383)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 45697014506354472095632017765070775184407986263)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 388216948115493592040620587322228907492889395287)) (.skipNonCanon false 16)) (.skipNonCanon false 16))) (.skipNonCanon false 16)))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 340615323020155966127192717461507866695)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812944089792644450983061164863843917299799)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 98079901690848923652596350278650641165594148288835551335)) (.skipNonCanon false 26)) (.skipNonCanon true 20))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 696902321870761552026219418177016495800407)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 10914376746942092382743879647377107779671)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 681935541535009132135584183144669184071)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 109700563417184515056442380826843766325335)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 365376128352547639900198202411762272117545042007)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 24263254417613547899352555032755425446063374423)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.skipNonCanon true 2)))))) (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 3032901390868582835980785135641578610255003735)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 13164036471982071102754790034921097782110975082517907282258821239)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 548453377045465465238934739551835258370342977623)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 137205335206810788984425506392027197660010184791)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 374284557039581334495196201586616812611402662674535)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon false 15)))))))

private theorem sub_18YY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 675840 4 2815 sub_18YY = true := by decide +kernel

private noncomputable def sub_18YN : AttachEnum :=
  (.split 11 (.split 9 (.split 8 (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 342943419441023840330342693610612916295)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 195406941252018463555107222053672124487)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2658456159929792936254504982897229895)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 25276103088061955533718616234958454855)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 385572176332682276809218594938732740679)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 5575194607348257434548416840150007323557975)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 1611228845993887482129185186231835676918218839)) (.skipNonCanon false 26)) (.skipNonCanon false 19))))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 340815875801962569348946479353334136903)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 8363289897662901588665060353022809186959447)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 47852228769918821410182414445288357959)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 91350826893496664442398166207231527602331582551)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 22835974065502040432545361375250527975838384215)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 92949527898563381179063148496808796592191766615)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))))) (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 510614367353010896842211248474893647943)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 67925668257586925992609937829839175751)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 1422872559403237889931423792266477639)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 187073661914792125453635891286755574769785274826855)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 2668841598076598403262563570158010439)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 408166618784155762538263807681710522439)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11150713550201347490359908659032642224717911)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1432822969726093230055248171634435274597990487)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 89202984912264958831709839695878959576318039)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 91343939829749274975126547228102173207558160471)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.skipNonCanon true 4)))))) (.split 9 (.split 8 (.split 7 (.split 6 (.split 1 (.split 0 (pinCover (nat_lit 90432937283328254745461119973501370439)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 4281743759025305774675326019204024262083149911)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 188931913497409555139806081140649946095088107607)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 46652828532044728898124213706306027591)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2855214233422999286099475473234522048260407383)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 7975367975036020434433000870546309191)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 2854495397416591229030882588636833517999816791)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 1427248075953285717430423206486498776409243735)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1427247783094174492680424415004592342635118679)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 351924145562087150989438190107037728839)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 548419925938558836832775901524378543864799232087)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 1427258932847412383558680702398593424935157847)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11022041740449148588169603816723769786455)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 8 (.split 7 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 1 (.split 0 (pinCover (nat_lit 5932347012899874124203601515982641252607262807)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 12131605728709463894036733420651562148674666583)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 8741893160624176962133774409437174044177727575)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 279918954499004661037541105997867222495392890967)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 22880914065657088176251067924716873593699434583)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 135583284824894980972433934841324896327)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_18YN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 671744 3 3071 sub_18YN = true := by decide +kernel

private noncomputable def sub_18Y : AttachEnum :=
  (.split 12 sub_18YY sub_18YN)

private theorem sub_18Y_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 671744 3 7167 sub_18Y = true := by
  unfold sub_18Y
  exact joinPieces sub_18YN_ok_lit sub_18YY_ok_lit (by rfl)

private noncomputable def sub_18NY : AttachEnum :=
  (.split 11 (.split 10 (.split 9 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127015868614546253636538739226803364288266327)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 6129982169529401683950590340626014028058946950059262055)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 17127016209229219302012954670035617139109396567)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991093149825613766018130312064184901497239934861415)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 9194973793259209383100961644457773636213576155507196007)) (.skipNonCanon false 18)) (.skipNonCanon false 18))))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 46780897623823346031932015752391390831831202922599)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 46768055193097123503259732245818228460324906860647)) (.skipNonCanon false 25)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365378202403042822810226082677875165443771072599)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 6129982169930815777722929467960471340453182787559620711)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 766247771180019414931326069882769100327780214815850599)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3160772418460175458376902336840300694172461482794549351)) (.skipNonCanon false 26)) (.skipNonCanon false 17)) (.skipNonCanon false 17)))))) (.split 9 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 361581209208295754784537137600000950343)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 2993156814649738256021035892642733144863928476696679)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127015869943774246949201311011938362853425239)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 2993223861349842746316102466766021220581831262339175)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 199814720536306639497728626740566013986852569175)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 11709853738362356994262969759691220174286772764775)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 6 (.split 5 (.skipNonCanon true 20) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 182687715555471339331684439965456409059568648279)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 46964298952336095615882403006636122420344929714279)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 291158573549476570905343016345411144887279026263)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.skipNonCanon false 16))))))) (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17483784407149656811962409269862918118517506135)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 748312421351821000517251056088227626437507617587303)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 5986328903916481205026891850624393354526309805916263)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127015870141020363681216248337894083183771735)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 6129982164283108340622516884621422922174990440845017191)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 196159441111600423456257271084139451932082890951538770023)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3064991093517722235082693254713117758989065293487145063)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))))) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 25) (.split 2 (.split 0 (pinCover (nat_lit 1864048229420423956227460475492037613187631697225008728731811959)) (.skipNonCanon false 25)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12499568406884233076919686600969757177281511511)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))) (.split 5 (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 46768788330420491018257546278356880714289624645735)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 365422804063497990608785502274915683339824267351)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))) (.split 9 (.split 7 (.split 6 (.split 4 (.skipNonCanon false 26) (.split 1 (.split 0 (pinCover (nat_lit 696923542786954033074795445074017928020055)) (.skipNonCanon false 26)) (.skipNonCanon true 20))) (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 6428189995570748081699612151871950641546330199)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))) (.split 6 (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 342961613692274619571528719178817667143)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 4 (.skipNonCanon false 26) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 17127015870026850996685756662113308649715728471)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.done 7 (.cover [(1,17),(1,34),(1,68),(1,136)])))))

private theorem sub_18NY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659456 3 3839 sub_18NY = true := by decide +kernel

private noncomputable def sub_18NNYYYYY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12057391295917370402868978717605067756742111133799)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1496577693353084385680961864245638705531153358520423)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 11692031219023882482364956697316956200869140889703)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_18NNYYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659208 7 7 sub_18NNYYYYY = true := by decide +kernel

private def sub_18NNYYYYNYYYTrie : Trie := ⟨12144955671343913795079088465351097033480604721213339533600666292816031115407511030835673164193250148704836606396498085776365066867052182729123720738792594652726079541143667591384581525361642470972893121860516505386197760594683963946784043082147408472874144008118528157206704763927446310763848791942682448875597727680910529362166011287664588519593736595813513829965309753595115368592183828546802878168045829703243976613779540698881873819399483273065073993813798630421178262709978464041031814056038113405366520⟩

private theorem sub_18NNYYYYNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659207 9 0 (.pin (.branch (some sub_18NNYYYYNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNYYYYNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNYYYYNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNYYYYNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 4096 1 33581056 sub_18NNYYYYNYYYPY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 16384 1 8495104 sub_18NNYYYYNYYYPNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 65536 1 163841 sub_18NNYYYYNYYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 32768 1 4333568 sub_18NNYYYYNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 8192 1 16780288 sub_18NNYYYYNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 8 1 655412 sub_18NNYYYYNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 16 1 16777316 sub_18NNYYYYNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 32 1 8388800 sub_18NNYYYYNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 64 1 4194688 sub_18NNYYYYNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 128 1 2621696 sub_18NNYYYYNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 4194304 1 28311552 sub_18NNYYYYNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 8388608 1 52428800 sub_18NNYYYYNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 16777216 1 100663296 sub_18NNYYYYNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 2097152 1 1573635 sub_18NNYYYYNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 33554432 1 67898369 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 719125784148190258023089132174441338204855686695621145877432347175320657925683715498763273573280222965531714395681314032910644337994123681100131389850734855357901185620865925886721028808581943167639103944941552386453489583626717559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046710785032165025358868817499491332161433211427759050333216163388009480716876190500202244159274108719720834957383240910642359836236562526617224025231653537399)) (pinCover (nat_lit 49837683538189197046710776811264983997326027496800916844391583370609776438474221913120814890092165325936404622214298480080236374653447621495136249374220825089542997493345879671))) (.split 19 (pinCover (nat_lit 49837683538189197050477429765914171943190508947555039398998680820586873454496081645773194784035661008866143767877945342210609303554593250144765284087045377905322510435644278391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956083896703325723777644308845300851583487636080322322549056449364190357205711143605101401492205789691472805329734418492114075909985254511966370354766795669388904942168158793566071)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956083896964017896121635396100115958613343412935799716556439451564172857642132854252062433517539730178393278245836844182610779815780649956763444873272845423197224478233533711845239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606905932677015562484036613338115330898128728588422520764207964436922125313703494572398365184125450238337825278985958108275023039998199424288631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384390221069788347028923135474180558244588051702324763611027484496724010377165237561021659725633196384447445941960109641250022337903216187941259044419276938612767020412804552692159054438377767766135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046710785032165025358868817499491332161433211427759050333216163388009480716876186794911927671228763463995980199393962998509330020438533070634427170452868892279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 57788882720145516639388661806389371753550220101462699627544061151564757039790137710757764317626682158658818716904020421622673450284348061895107764361119467394976997163071112823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 1048576 1 67897095 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960151748593656030524971473611153269828229121344702804841344533771326756552430611788613970691663477367818774576694903)) (pinCover (nat_lit 49887798014712483737936221571771876555461082580903791062439383463807634083448634110929321846135165862200368064489257246452028482114471567499142236243813527328743857365070186103))) (.split 19 (pinCover (nat_lit 135279260537995362674474420815446166770638144949426441687374849040790781370526643187247511750167519810472355859884134568828394527794818182701434399422068993664891899538268177373926928170034399095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313999388186567652061138494175748415546411326206088068777725143623350251059369037897450061992616133551369158362691152010763062836827773688747548704025633823907555408530176259219483064887564896631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115033430297289580486488089392840496809841360790684582826493791319519991652714877034190410209981344805804579724365970098281856104642452011665854350316888370363429062989946288472394652186369918839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960154153537961248267453063395578632676174654860617864164063315527043840733894241313526568224533931493814332963227255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960151748593656030524971473611153269857872348502304334136167079257711051150007779698895555244217898005032066675181175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960151748593656030524971473611153269828229121344702804841344533771326756552430611788613970691663477367818774576694903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841197336822453729806724947014217597387096090536674750890651321916771369968926965387369917032831632651393694382747429718936112276255243579545099815013492802326217255627589239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 67108864 1 921091 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923398002700754147833922590446309929199516778807402202487179188468768113160877871575426497473433616946889656211364063922014222077239794846382564875917246999102387391412373367))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272315429630373631647521214801662703927565586096944542674325125393632001252416462089231823124354242173043483252798523767)) (pinCover (nat_lit 621621138961507715002870737823286973802160737204438754904382292620727639995368160222940961550243700877180726877802191975040569463119131134494845923241158211422723157505502027002637988907640556486934309734441584849027037232651831671)))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (pinCover (nat_lit 115203026720540384850923398002700754147833922590446309929199516778807402202487179188468768113160877871575426497473433616946889656211364063922014222077239794846382564875917246999102387391412373367))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682823335950615076202215879036187697303927005245968727617845367498407261133237349428651393097573392133679312341180558664653048546453358967)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390810997193356654292632553802899306467993131316593654714825896136936215182503905399)) (pinCover (nat_lit 265640093803816433172945098893446848839276633725458817098106540143178732663009928167363991919426964193447677831720399345262261040795484898562252002483402264680196351221724195823759900491108548977022467273658009719))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682761134571864593371840111084499430475427383755297508446890844248742684668815467251417578497525978135219830633856572992258331448792058231)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390810997193356654292632553802899306467993131316593654714825896136936215182503905399)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (pinCover (nat_lit 115203026720540384850923398002700754147833922590446309929199516778807402202487179188468768113160877871575426497473433616946889656211364063922014222077239794846382564875917246999102387391412373367))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272129323713508412199412374233756894626603556157973499098487838676871197323283665229207645697920270814877738116030925175)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390810997193356654292632553802899306467993131316593654714825896136936215182503905399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (pinCover (nat_lit 115203026720540384850923398002700754147833922590446309929199516778807402202487179188468768113160877871575426497473433645895353677306607515897156298624402487792835602260277161603028790920017938295))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272315429630373631647521214801662703927565586096944542674325125393632001252416462089231823124354242173043483252798523767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953838786279717266352313259833598729140919833431686889526712916916390926268929268953422839638685976695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146097125864039307736852876458807892181421792256814106444870190257136691720931518252919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006892499031287543891149798971478691960850464640513307477142263235959)) (pinCover (nat_lit 21667281137219881774651997845306709606130929116831927559173638134275491483956174043658762566512385253125730914924638344857972604433130284034633193326190986615))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681684006768472115832148036260717362461339264357526793965524352210959260543959350889027678326100894139472853949690953075063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006892499031287543891149798971478691960850464640513307477142263235959)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006836243746073252241949279478715192076488847363978170250901467104631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006892499031287543891149798971478691960850464640513307477142263235959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758193405614108971974171183482315417122465900126170165667379676356783647661166668899829841914757842295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191502284647727357992753213498917827125714218523015378764574599975843885403929642871)) (pinCover (nat_lit 115202743968167632859324876403039819528055172441519235546148867787103074095392884972905214006496643981481789343902235293881793968078146397511610699544364199268453371448136587936685229314259093367))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719717630383940852715926089463593349432098131204899010961682810472783761948045801855389412044939812528447257146701038939774717889747764329137756745262260864075428950124389634127377084728973724023)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191502284647727357992753213498917827125714218523015378764574599975843885403929642871)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798201953267448335398323227826541358778423808567678354300094677626872975474331779916119852953264893634372301014917744147284725598216849527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191502284647727357992753213498917827125714218523015378764574599975843885403929642871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191502313596191379087996665474059903672876911469468416148934514579770288932535207799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524440933130853136344971610439422288957112298722161156590019480153492560044402586501059908032124947529894495235547910100014313307544184620407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (pinCover (nat_lit 115203026720540384850923398002700754147833922590446309929199516778807402202487179188468768113160877871575426497473433616946889656211364063922014222077239794846382564875917246999102387391412373367))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272315429630373631647521214801662703927565586096944542674325125393632001252416462089231823124354242173043483252798523767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583698858099911546190891497193855455378274596982231714823989830836343749789482237248223880745179649852455203710237739127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445718963315413237349373241390609937196558684392023945409817176996064250751927212212684151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115211407389778586994312772738347857111721563783903802716553917760465772861920051922456162293240174920386820792211166068741373545534656432132458029617947189137587649724280726150275956339581192055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 1 1 921350 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375)) (pinCover (nat_lit 115207482296941694606487666422322380054268832589571456635135473778113620421203932031585989625377455352334402323522254887716571907868029829726173547650082188781867923908817021832034599965946349431))) (.split 19 (pinCover (nat_lit 621644828869067633140493498562496471691325933273371807668837726148430415059687100745297915385709433785066434173766558553673563302591592339217794354336071208537588041939989594599460838803436747031641569057249704841261647313608116599)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410780986943864196809884738006032207485813401900365129889818469665597249987914830988895659966996533397764063194012224660336644683103875255997136338465209687632887367591923495870356726162929112123511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877307618089536826407766624169195406934038109976796341052390709102404714463037303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185249065067634170994815001445997635482140530139611794391384567075629407108026050640744061562536590512240843243263181407819864615164880796452215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636901614654561090619020989422977319436006390530038692367699485251578821017115178326331173264804186038034469857029014655674848754805597624431588441734711972326215233960543115609975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915500624388565230248559893751714679143655502728549914545953036197728412072743957055927428076352272681023892351634093229788663170582775671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 921350 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 921351 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 68030215 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 69078791 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNYYYYNYYYPNNNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 102633223 sub_18NNYYYYNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNYYYYNYYYPNNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 104730375 sub_18NNYYYYNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNYYYYNYYYPNNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 121507591 sub_18NNYYYYNYYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNYYYYNYYYPNNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 129896199 sub_18NNYYYYNYYYPNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNYYYYNYYYPNNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090503 sub_18NNYYYYNYYYPNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNNN : AttachEnum :=
  (.split 7 sub_18NNYYYYNYYYPNNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090631 sub_18NNYYYYNYYYPNNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNNN : AttachEnum :=
  (.split 6 sub_18NNYYYYNYYYPNNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090695 sub_18NNYYYYNYYYPNNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNNN : AttachEnum :=
  (.split 5 sub_18NNYYYYNYYYPNNNNNNNY sub_18NNYYYYNYYYPNNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090727 sub_18NNYYYYNYYYPNNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNNN : AttachEnum :=
  (.split 4 sub_18NNYYYYNYYYPNNNNNNY sub_18NNYYYYNYYYPNNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090743 sub_18NNYYYYNYYYPNNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNNN : AttachEnum :=
  (.split 3 sub_18NNYYYYNYYYPNNNNNY sub_18NNYYYYNYYYPNNNNNN)

private theorem sub_18NNYYYYNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134090751 sub_18NNYYYYNYYYPNNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNNN : AttachEnum :=
  (.split 13 sub_18NNYYYYNYYYPNNNNY sub_18NNYYYYNYYYPNNNNN)

private theorem sub_18NNYYYYNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134098943 sub_18NNYYYYNYYYPNNNN = true := by
  unfold sub_18NNYYYYNYYYPNNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNNN_ok_lit sub_18NNYYYYNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNNN : AttachEnum :=
  (.split 15 sub_18NNYYYYNYYYPNNNY sub_18NNYYYYNYYYPNNNN)

private theorem sub_18NNYYYYNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134131711 sub_18NNYYYYNYYYPNNN = true := by
  unfold sub_18NNYYYYNYYYPNNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNNN_ok_lit sub_18NNYYYYNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPNN : AttachEnum :=
  (.split 16 sub_18NNYYYYNYYYPNNY sub_18NNYYYYNYYYPNNN)

private theorem sub_18NNYYYYNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134197247 sub_18NNYYYYNYYYPNN = true := by
  unfold sub_18NNYYYYNYYYPNN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNNN_ok_lit sub_18NNYYYYNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYPN : AttachEnum :=
  (.split 14 sub_18NNYYYYNYYYPNY sub_18NNYYYYNYYYPNN)

private theorem sub_18NNYYYYNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134213631 sub_18NNYYYYNYYYPN = true := by
  unfold sub_18NNYYYYNYYYPN
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPNN_ok_lit sub_18NNYYYYNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYYP : AttachEnum :=
  (.split 12 sub_18NNYYYYNYYYPY sub_18NNYYYYNYYYPN)

private theorem sub_18NNYYYYNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYYYTrie [659207] 9 9 0 0 134217727 sub_18NNYYYYNYYYP = true := by
  unfold sub_18NNYYYYNYYYP
  exact sub_18NNYYYYNYYYJoin sub_18NNYYYYNYYYPN_ok_lit sub_18NNYYYYNYYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYYNYYYTrie) [] sub_18NNYYYYNYYYP))

private theorem sub_18NNYYYYNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659207 9 0 sub_18NNYYYYNYYY = true := by
  exact sub_18NNYYYYNYYYPin sub_18NNYYYYNYYYP sub_18NNYYYYNYYYP_ok_lit

private noncomputable def sub_18NNYYYYNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYYNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659206 8 0 sub_18NNYYYYNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYY : AttachEnum :=
  (.split 0 sub_18NNYYYYNYYY sub_18NNYYYYNYYN)

private theorem sub_18NNYYYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659206 8 1 sub_18NNYYYYNYY = true := by
  unfold sub_18NNYYYYNYY
  exact joinPieces sub_18NNYYYYNYYN_ok_lit sub_18NNYYYYNYYY_ok_lit (by rfl)

private def sub_18NNYYYYNYNY_trie : Trie := ⟨12111360819292902600714799251242559275805557628254466143921146841335439986255527944475214517082689793095456960354205218618075769881665850011141075190781082705964587476804552253984564048330277649095201838524204404405222686532192142233182249707749548830886848283396042303768208050500780739897898954112819859147824224409966724300688664436845787765990711848338677986164784614002836582086312629990624506056131328426088228118533275216996357611539185484132760315604590989825799029251901469600123287984022696331616504⟩

private noncomputable def sub_18NNYYYYNYNY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 128 1 2621792 sub_18NNYYYYNYNY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 4096 1 33581057 sub_18NNYYYYNYNY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 32 1 11010136 sub_18NNYYYYNYNY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 64 1 5243664 sub_18NNYYYYNYNY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 16 1 22020108 sub_18NNYYYYNYNY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 8 1 11141124 sub_18NNYYYYNYNY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 8192 1 83938304 sub_18NNYYYYNYNY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 16384 1 42041345 sub_18NNYYYYNYNY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 32768 1 88276992 sub_18NNYYYYNYNY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 65536 1 42074117 sub_18NNYYYYNYNY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 8388608 1 56623104 sub_18NNYYYYNYNY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 4194304 1 19922948 sub_18NNYYYYNYNY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 16777216 1 100794368 sub_18NNYYYYNYNY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 2097152 1 1573635 sub_18NNYYYYNYNY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNYNY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 33554432 1 67898369 sub_18NNYYYYNYNY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part33 : AttachEnum :=
  (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252527487495257599113807295866773330617261023992723838184110248118499983647514991121901885308941370970779750102436775979148586887719863684128259433370233684093473477427342135858630076474132343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837560913894471790535120775128247042557923407149700344581101990594130176357882936971784997896462092476918645909831660183119670388904841360663133569416487363784180462095894135))) (.split 19 (pinCover (nat_lit 50581618362770628725372347622816873564140135916560136744793879045603589271503862831748086459207130607358899274535788257100862487509272674726644559351503280792966019455393138295)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 133252091230517577736374126099666823926932324588618091480456172081686972287665527170092542072058077669227563108026510617525563612512055950765725919686417525105912000776452447655417137362493441911)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 133252091230517577736374009635154847495720476240162576966607097888052570181965346411311986661787612910969765948042758225781705929619232020498862361543993080624127720523106529056057082756092594039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606905932677015562484036613338115330898128728588422520764207964436922125313703494572398365184125450238337825278985958030903770584661932511528823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384390220230105920528982227950626287447311769133443048678949992727644378966488844934282018952378326603319285476584941984489093924729624754094042337149893889940923876676578293281983434416223476713591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 116067421935639621219860787051255143341840040304767173382981626398668561025818382216052522358659699663678358141150161401142804077378129531473951588598619784097911905483319268033525643437557745527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 50581607040856810947492113373562498797563728027914064163463922354804725742008790813794472891257487379477966367353509446244598927119949427303818477205613118600968407328599770743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNYNY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 1048576 1 67897095 sub_18NNYYYYNYNY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49887798014712483737936221571771876555461082580903791062439383466212578388666376592519106271498013807733883979548579965233784199198653031128667148841346397782869852923456718455))) (.split 19 (pinCover (nat_lit 135279260537995362674474420815446166770638145767786580655611580513013731966345603906631017653504377065898634511756085156952312311092822488589727655028379333279395278334164105747992344643391457143)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313999388186567652061138494175748415546411326206088068777725143623350251059369037897450061992620508637864623513863210730126438065752511101668394410083892110616239681186966459183565346222946453879)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115033430297289580486488089392840496809841360790684582826493791319519991652714877034190410209981344805804579724365970098281856104642452011665854350316888370363429062989946288472394652186369918839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960154153537961248267453063395578632676174654860617864164063315527043840733894241313526568224533931493814332963227255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960154153537961248267453063395578632705817882018219393458885861013428135331471409223808152777088352131027625061713527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 311932737203134545705073108655599922620950138496962443886298093395527924823524806407351639455158657422374967569841923713648002529948938155234843620876520497884002703244931012162092203996888301130865113789836429431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841197336822453729806724947014217597387096090536674750890651324321715675186669446977154342395679578184909609442070148500691829360436707209070012412546363256452212814014121591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNYNY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 67108864 1 921091 sub_18NNYYYYNYNY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part38 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 621619635592028768765869149988714559719718177868966851151972063083264730543509475109251602278837049371083973543831950478183864998397171500234287648075140509096455773540974503725809448993799973136122722026912279084707578883530033527)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961226114631475765019730067503710983108447888372548017838073906363433060240211916856938040421098976397048140663956084206330357728921621526493295757386216218181889284589028983))) (.split 19 (pinCover (nat_lit 621644967675327151687123594000859225686915316629854456992821951740273725034420256462525891998082768093955270724745965641741112601930369256589270645990133650124026991664162530222718330476271503491509103965365369998419520542087317879)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265639441821234384408554850377932627097864947070675331519209438330559235987953863805937735644496281513752592076590759377394692777125022695383612307969582885043808458098457423165276648683256759735140480346316408951))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719718187313994600665235091418203212088602003923058534818276155055202212311302054232071184420001093926220672921815688500932150914056831416567994842734466702332296123928569600615582581559846242679)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019834814404828401886500287975468720005245874787052423173093650198799103498631454811031252774789744745498880368052470933659680343108539383708858145170851447)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202743968167632859324876403039819528055226426890901708301114645255027244313248468093244787184339034234755265463801706240031504010854661795802366012275588376153384106872302589262195026740971383))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719718187313994600665235091418203212088602003923058534818276155055202212311301887826856803947477452739973198619460585853831706115133960315400042657409443081878396057990390965050558279766909127031)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019834814404828401886500287975468720005245874787052423173093650198799103498631454811031252774789744745498880368052470933659680343108539383708858145170851447)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555407307986375047173949025285194179160808392962985656413640052100600969377326120489264993862858017242588756555093381460395863410393684580018033871005158504201411502650325176799720234225830007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202743968167632859324876403039819528055226426890901708301114645255027244313248468093244787184339034234755265463801735188495525106098113770944442559438281322606421491232217193188598555346536311))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719718187313994600665235091418203212088602003923058534818276155055202212311302073932773669166925561580541104428761545974105830440159105889942199138368470579887345007547835191916850269398858991991)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019834814404828401886500287975468720005245874787052423173093650198799103498631483759495273870033196720640956915215163880112717727468453987635261673776416375)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555407307986375047173949025285194179160808392962985656413640052100600969377326120489264993862922229440264011516595644100637938258680964208805616929724944103998683056753697993286344690407901303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859325117932949497926211983409585691813508890633534116645405129980952227134877407782160040829967908485831978336389119769125090800776071368639953707434584895809961698073366824823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21881752884289050657364188273138516512689721553200726156481071065725281562470700849797726305327356536682162987306964592674956471163820026543094416937075803511))) (.split 19 (pinCover (nat_lit 612522849894921075122539070302457254483026977768006448117773334756025384798544298450947215249252765982260662679897710218160697793010959891371306653940632166082654745268424901976034930921633294854710792081521519532533006741959346551)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50455886917579491644061193841876582084775633839891339678227903561539641040430801021302690329513457676524897867766444665036584619595579742232478336203568615983434866629989172855)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524440956543276033501132255016838446916141202786762405548310495338327263291276098210784473827181739503819799544397979073507193714323344786807)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881752884289050657364188273138516512689721553200726156481066728044577268005352861079329840890225368396953767912984998072394492349445260095805576361236170103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881752884289050657364188273138516512689721553200726156481071065725281562470700849797726305327356536682162987306964592674956471163820026543094416937075803511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961226114631475765019730067503710981317136828153675509957276826874002374074479020991830049634410310565867878520771584599133797937039311310164126775368634489677613892914185847))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719717630383940852715926089463593349432098131204899010961682765046056660896145346237546022590692186351721323458166221785139572506900567312994100506092306943245586481193107589248810276994830829943)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019780829033162239734230017400618414924178396756437793116719026454774857146875322562816928981490852920271168935181442584453628646499990947692587595806082679)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798133463473831586559865636733968202360552447558151689723008960232892528252441692303385925265478910704549033781572378296604299235813820535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957482061621298744760343572155888028796473304287329279994485696660642731704639722636106794098087124284165104424835417975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957482061621298744760343572155888028796473333235793301089729148635784808251802415582559831482447038888091507953440982903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881752884289050657364188273138516512689721553200726156481071065725281562349308305699925925825993614951778665863964257423229572633314806391133071170794620279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNYNY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 3 2 921348 sub_18NNYYYYNYNY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part39 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49841559604016851928676619914775676031801771782452601695418917641475585785105208377544483219658722885972532493813281293233894281864473119117423507760495056186527908114115135095))) (.split 19 (pinCover (nat_lit 49841559604016851929053816702259200025672403909055030366377558781278240123680801513465593730934427856176257944598245728766733296110734428667783604773953026493727644100534011511)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49841559604016851928676619914775676031801771782452601695418917641475585785104592612531784144799062117844167864892820772385717129334524223962489078874707466908868628814460683895)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841559604016851928676619914775676031801771782452601695418907639464857586579260345165586848821900537849317653357622286243610912418212721466216320577993961881759857161273935479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841559604016851928676566734964979781590688247859050500165503309388595577658101107978858564110083623939642682962132085504312170102894556573121705754366204937157635879576602231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841559604016851928676619914775676031801748370029704538612838502254180916169691108788294483248666804948295759887161974238762840828833108098789988635457665250259997419272472183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841561491026857387732372492402953972385407524809977965196264096030580743582005334135206785092157006915848228308305592508779741754941367416145557953756947405935494726955894391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841318074107173530519862932080885928089109438280550922544431670108509030242432626104032570913699317590584292289571824403709490108376415916926524528473851136047884522410804855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNYNY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 1 1 921348 sub_18NNYYYYNYNY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part37 : AttachEnum :=
  (.split 1 sub_18NNYYYYNYNY_part38 sub_18NNYYYYNYNY_part39)

private theorem sub_18NNYYYYNYNY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 1 1 921350 sub_18NNYYYYNYNY_part37 = true := by
  unfold sub_18NNYYYYNYNY_part37
  exact joinAttachSplit sub_18NNYYYYNYNY_part39_ok_lit sub_18NNYYYYNYNY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115207482296941694606487666422322380054268832589571456635135473778113620421203932031585989625377455352334402323522254887716571907868029829726173547650082188781867923908817021832034599965946349431))) (.split 19 (pinCover (nat_lit 621644828869067633140493498562496471691325933273371807668837726148430415059687100745297915385709405132990982552796003385235987914000371952936166689491537540594221865597050058215678749467917668379276405140823432437101259651904702839)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21882644064882050383646604971035083569020587896050950110140205681938140993388514181347251074438074809862624061510678601901261413987677433646125131096824808823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410780986943864196809884738006032207485813401900365129889818469665597249987914830988895659966996533397764063194012224660336644683103875255997136338465209687632887367591923495870356726162929112123511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877307618089536826407766624169195406934038109976796341052390709102404714463037303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21882644064882050381988685852007480715183818888307717453593597303637056520720818185934994308903329905855794104319133989128358882117592975808037569994519414135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636901614654561090619020989422977319436006390530038692367699485251578821017115178326331173264804186038034469857029014655674848754805597624431588441734711972326215233960543115609975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115782269397037192452712346437637632690274914697893500317058508092186522530662833814940167531493775731545538996766013063939817184532691195397856838648221915260015145485104103595216061612535383927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNYNY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 921350 sub_18NNYYYYNYNY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYNY_part36 : AttachEnum :=
  (.split 0 sub_18NNYYYYNYNY_part37 sub_18NNYYYYNYNY_part40)

private theorem sub_18NNYYYYNYNY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 921351 sub_18NNYYYYNYNY_part36 = true := by
  unfold sub_18NNYYYYNYNY_part36
  exact joinAttachSplit sub_18NNYYYYNYNY_part40_ok_lit sub_18NNYYYYNYNY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part34 : AttachEnum :=
  (.split 26 sub_18NNYYYYNYNY_part35 sub_18NNYYYYNYNY_part36)

private theorem sub_18NNYYYYNYNY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 68030215 sub_18NNYYYYNYNY_part34 = true := by
  unfold sub_18NNYYYYNYNY_part34
  exact joinAttachSplit sub_18NNYYYYNYNY_part36_ok_lit sub_18NNYYYYNYNY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part32 : AttachEnum :=
  (.split 20 sub_18NNYYYYNYNY_part33 sub_18NNYYYYNYNY_part34)

private theorem sub_18NNYYYYNYNY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 69078791 sub_18NNYYYYNYNY_part32 = true := by
  unfold sub_18NNYYYYNYNY_part32
  exact joinAttachSplit sub_18NNYYYYNYNY_part34_ok_lit sub_18NNYYYYNYNY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part30 : AttachEnum :=
  (.split 25 sub_18NNYYYYNYNY_part31 sub_18NNYYYYNYNY_part32)

private theorem sub_18NNYYYYNYNY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 102633223 sub_18NNYYYYNYNY_part30 = true := by
  unfold sub_18NNYYYYNYNY_part30
  exact joinAttachSplit sub_18NNYYYYNYNY_part32_ok_lit sub_18NNYYYYNYNY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part28 : AttachEnum :=
  (.split 21 sub_18NNYYYYNYNY_part29 sub_18NNYYYYNYNY_part30)

private theorem sub_18NNYYYYNYNY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 104730375 sub_18NNYYYYNYNY_part28 = true := by
  unfold sub_18NNYYYYNYNY_part28
  exact joinAttachSplit sub_18NNYYYYNYNY_part30_ok_lit sub_18NNYYYYNYNY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part26 : AttachEnum :=
  (.split 24 sub_18NNYYYYNYNY_part27 sub_18NNYYYYNYNY_part28)

private theorem sub_18NNYYYYNYNY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 121507591 sub_18NNYYYYNYNY_part26 = true := by
  unfold sub_18NNYYYYNYNY_part26
  exact joinAttachSplit sub_18NNYYYYNYNY_part28_ok_lit sub_18NNYYYYNYNY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part24 : AttachEnum :=
  (.split 22 sub_18NNYYYYNYNY_part25 sub_18NNYYYYNYNY_part26)

private theorem sub_18NNYYYYNYNY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 125701895 sub_18NNYYYYNYNY_part24 = true := by
  unfold sub_18NNYYYYNYNY_part24
  exact joinAttachSplit sub_18NNYYYYNYNY_part26_ok_lit sub_18NNYYYYNYNY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part22 : AttachEnum :=
  (.split 23 sub_18NNYYYYNYNY_part23 sub_18NNYYYYNYNY_part24)

private theorem sub_18NNYYYYNYNY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134090503 sub_18NNYYYYNYNY_part22 = true := by
  unfold sub_18NNYYYYNYNY_part22
  exact joinAttachSplit sub_18NNYYYYNYNY_part24_ok_lit sub_18NNYYYYNYNY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part20 : AttachEnum :=
  (.split 16 sub_18NNYYYYNYNY_part21 sub_18NNYYYYNYNY_part22)

private theorem sub_18NNYYYYNYNY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134156039 sub_18NNYYYYNYNY_part20 = true := by
  unfold sub_18NNYYYYNYNY_part20
  exact joinAttachSplit sub_18NNYYYYNYNY_part22_ok_lit sub_18NNYYYYNYNY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part18 : AttachEnum :=
  (.split 15 sub_18NNYYYYNYNY_part19 sub_18NNYYYYNYNY_part20)

private theorem sub_18NNYYYYNYNY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134188807 sub_18NNYYYYNYNY_part18 = true := by
  unfold sub_18NNYYYYNYNY_part18
  exact joinAttachSplit sub_18NNYYYYNYNY_part20_ok_lit sub_18NNYYYYNYNY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part16 : AttachEnum :=
  (.split 14 sub_18NNYYYYNYNY_part17 sub_18NNYYYYNYNY_part18)

private theorem sub_18NNYYYYNYNY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134205191 sub_18NNYYYYNYNY_part16 = true := by
  unfold sub_18NNYYYYNYNY_part16
  exact joinAttachSplit sub_18NNYYYYNYNY_part18_ok_lit sub_18NNYYYYNYNY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part14 : AttachEnum :=
  (.split 13 sub_18NNYYYYNYNY_part15 sub_18NNYYYYNYNY_part16)

private theorem sub_18NNYYYYNYNY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134213383 sub_18NNYYYYNYNY_part14 = true := by
  unfold sub_18NNYYYYNYNY_part14
  exact joinAttachSplit sub_18NNYYYYNYNY_part16_ok_lit sub_18NNYYYYNYNY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part12 : AttachEnum :=
  (.split 3 sub_18NNYYYYNYNY_part13 sub_18NNYYYYNYNY_part14)

private theorem sub_18NNYYYYNYNY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134213391 sub_18NNYYYYNYNY_part12 = true := by
  unfold sub_18NNYYYYNYNY_part12
  exact joinAttachSplit sub_18NNYYYYNYNY_part14_ok_lit sub_18NNYYYYNYNY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part10 : AttachEnum :=
  (.split 4 sub_18NNYYYYNYNY_part11 sub_18NNYYYYNYNY_part12)

private theorem sub_18NNYYYYNYNY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134213407 sub_18NNYYYYNYNY_part10 = true := by
  unfold sub_18NNYYYYNYNY_part10
  exact joinAttachSplit sub_18NNYYYYNYNY_part12_ok_lit sub_18NNYYYYNYNY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part8 : AttachEnum :=
  (.split 6 sub_18NNYYYYNYNY_part9 sub_18NNYYYYNYNY_part10)

private theorem sub_18NNYYYYNYNY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134213471 sub_18NNYYYYNYNY_part8 = true := by
  unfold sub_18NNYYYYNYNY_part8
  exact joinAttachSplit sub_18NNYYYYNYNY_part10_ok_lit sub_18NNYYYYNYNY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part6 : AttachEnum :=
  (.split 5 sub_18NNYYYYNYNY_part7 sub_18NNYYYYNYNY_part8)

private theorem sub_18NNYYYYNYNY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134213503 sub_18NNYYYYNYNY_part6 = true := by
  unfold sub_18NNYYYYNYNY_part6
  exact joinAttachSplit sub_18NNYYYYNYNY_part8_ok_lit sub_18NNYYYYNYNY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part4 : AttachEnum :=
  (.split 12 sub_18NNYYYYNYNY_part5 sub_18NNYYYYNYNY_part6)

private theorem sub_18NNYYYYNYNY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134217599 sub_18NNYYYYNYNY_part4 = true := by
  unfold sub_18NNYYYYNYNY_part4
  exact joinAttachSplit sub_18NNYYYYNYNY_part6_ok_lit sub_18NNYYYYNYNY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNYNY_part2 : AttachEnum :=
  (.split 7 sub_18NNYYYYNYNY_part3 sub_18NNYYYYNYNY_part4)

private theorem sub_18NNYYYYNYNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134217727 sub_18NNYYYYNYNY_part2 = true := by
  unfold sub_18NNYYYYNYNY_part2
  exact joinAttachSplit sub_18NNYYYYNYNY_part4_ok_lit sub_18NNYYYYNYNY_part3_ok_lit (by rfl)

private theorem sub_18NNYYYYNYNY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNYNY_trie [659205] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659205 8 0 (.pin (.branch (some sub_18NNYYYYNYNY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYYYYNYNY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYYNYNY_trie) [] sub_18NNYYYYNYNY_part2))

private theorem sub_18NNYYYYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659205 8 0 sub_18NNYYYYNYNY = true := sub_18NNYYYYNYNY_branch sub_18NNYYYYNYNY_part2 sub_18NNYYYYNYNY_part2_ok_lit

private noncomputable def sub_18NNYYYYNYNN : AttachEnum :=
  (.skipNonCanon false 25)

private theorem sub_18NNYYYYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659204 7 0 sub_18NNYYYYNYNN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNYN : AttachEnum :=
  (.split 0 sub_18NNYYYYNYNY sub_18NNYYYYNYNN)

private theorem sub_18NNYYYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659204 7 1 sub_18NNYYYYNYN = true := by
  unfold sub_18NNYYYYNYN
  exact joinPieces sub_18NNYYYYNYNN_ok_lit sub_18NNYYYYNYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNY : AttachEnum :=
  (.split 1 sub_18NNYYYYNYY sub_18NNYYYYNYN)

private theorem sub_18NNYYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659204 7 3 sub_18NNYYYYNY = true := by
  unfold sub_18NNYYYYNY
  exact joinPieces sub_18NNYYYYNYN_ok_lit sub_18NNYYYYNYY_ok_lit (by rfl)

private def sub_18NNYYYYNNYYTrie : Trie := ⟨12090993940236977064131448915189258260215694625966417690363962671509358581585122426193375559167427280478902313994656366223756760653281434398106932312484730580021049338004178967603600799095566263418401974735545797456304864628858815702639257800316865822422308370119610797227296460940013433050833474651441293106925041265093001685265430477762450219657504136030187225476435918188228654472731264146775722175620930648980892312633414366679743847442355286979702747964309677945143311395711261933844936859319670415577208⟩

private theorem sub_18NNYYYYNNYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659203 8 0 (.pin (.branch (some sub_18NNYYYYNNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNYYYYNNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNYYYYNNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNYYYYNNYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 4096 1 33581058 sub_18NNYYYYNNYYPY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 16384 1 8495104 sub_18NNYYYYNNYYPNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 65536 1 67272705 sub_18NNYYYYNNYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 32768 1 4333569 sub_18NNYYYYNNYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 8192 1 16780289 sub_18NNYYYYNNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 16 1 25165932 sub_18NNYYYYNNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 32 1 12583112 sub_18NNYYYYNNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 8388608 1 56623104 sub_18NNYYYYNNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 4194304 1 19923008 sub_18NNYYYYNNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 16777216 1 100663304 sub_18NNYYYYNNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 8 1 655366 sub_18NNYYYYNNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 64 1 2621824 sub_18NNYYYYNNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 19 (.split 20 (pinCover (nat_lit 9381057564372065589804443479716494112871801456479131225190212807702603111424379494069878626831805383673359036261057640872746042944714703991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 2097152 1 1573763 sub_18NNYYYYNNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202465439337807497556225808638099428633085724774512899655208384989036912583239768380514162905604899292382782232427819042507876066416569473168335206626659991462517965534928628553534211726575479))) (.split 20 (pinCover (nat_lit 3264783341481137204657917062148452988847587068597628113919832761709469045097796580937255404494418200559922828151863455630885853673664338400045088251813209427512917155163053977049720933532375835432548313150106782796187673644140291095175808607159972016096405297028467575)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 1429865064423361996361918594941097374427247263456497598787301867784016398064845940001447308602331376888391879942053781957678297187313785109844512553802634696017379236328500550921616293675652071246588324630215720483466284901367786088509754140578613879)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 3823528516436430534795043163233068830155666780687059843743784658092939997944320903971586806139338194602985183286304276800968037793830916524198476258763623862723682065274866460429186058672225904730172664024514074151128759016041794938741725194489848683122482801689561975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415874076611333377080732064584214553922504077280337396336656866020915731199709174772977675225901110868584489054719322767008631744697885957698301344554603290362999528022989826008385264530639152255879783056497620509675119272850615022674379603554404983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 611005238032130177894097560168259570311773738585677118891599377331101033445259736553899846846953761578234212437792493353954614796272736306799191608924807137918273244206849642832056271781847108759102226694986100230382779550725114231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612545222637539430199229019928466560144032662102393092104174051678874398869974581309833865932966550064672084834298303557052690941708744702204460924485557597098342746512454133914477897754346017130475876722588655851504887703181396343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415874076611333376983222957433911047572403246703781579479000233263420533071559058802312099340558011233934563516651168143434187475578381691198870653898060585860060232565886265141262373787431531817049375419625475724615369142904170884849822599629834871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 128 1 1836803 sub_18NNYYYYNNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 116628864605224924952911568207353498979504955050399290939825881149828248451711154117787961510186307740675141705515597636793492101842916912010793015956177084666230001765273170006159178996205553527))) (.split 26 (pinCover (nat_lit 311933489359460341740138112484938162085479843418964426507840206266572825771442552814548511725909587886512428423898738547065424938618449193438329312063075086227261622926284207546850904216772527711210681003558701175)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 311923105292020611982043813030644548517149951787626837555248353978214367378365979003956086238043297838027170676124592748975823330385936730138450719021572375071158595142581830502215972540595843270832863677181397111)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719245711749832712669933027951168497963009226461510794573203440408697548703960959996172592175666262107683508841482258458208180356528040512857303771650456269278080539911985184907274110018560970538343024611507357164193482719470225783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135275167324639871707255636432174212273145568538582009310623104027541525600969859001074828761399151710951297711400208045055728636100551597261336417340533074917261953257557744788657105787341047671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135275083362413396979303974146540734690253858541543346564662660174261117139286520975458266167694045296838719117950673044509426578375986433819142987391303066406685005138932808716443160261138188151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341740142567993354846265897582992351020565059403638324001196684402735182100834628526716305231376504948446536733851148680871711619262403953076113440388268051967764198559330174496025177813712799926391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341740138112484938162085479843418964426507840206266572825771442552814548511725909587886512428423898738547065424938618449193438329312063075086227261622926284207546850904216772527711210681003558701175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 33554432 1 68029953 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 2 (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837683538189197046710776811264983997326027496800916844411757197782404099441675434309779764825651438513811886000419376979857705540934478751157305162459598429960621562860209783))) (.split 19 (pinCover (nat_lit 268926384515181596751585882571942434001178655457361900609193574367204011424754114233893719494104298038348110864150815500458243102844304436350051632935975705214057067531741927362767575077694421107335764475716372599)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956083896703325723777644308845300851583487636080322322549056469538017529833372111058622590457080523177585382736998204613010975531316141998823626375822583908162245359792228307896183)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606904444500274561383877675779002008572659660789502896975578324480918345518570559338025847683424220402888347849435513785700013722846949343823735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606905932677015562484036613338115330898128728588422520764207977918797768351599989810324082509330833498036635223752834454261838935909888817170295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046710785032165025358868817499491332161453385254931677994183616909198445591609676612779651423060229616620456288270727767898380892024801299957641649301167867511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837319383984793392378372013333498300388051065668064888748244076376327316237048660420000175948921488740434561516347567025987179447067113402208688538661874792840200661765260919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 269585379143094897325902756211960190170512989120427077543454262440506493173859348032441052326340068319170299911871343539724702875859405043482006980550386082429100172664753938978287578276247401934124275251191285879))) (.split 26 (pinCover (nat_lit 311871096397780126153983966509549695342781871297705230984767005821513348519139410717809267899861583836116178587878994047031900235505566329299132091253039816408240068804101333659886480769911975076837349670321981559)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 307926253600500948856270971328617265113950568733985188246614347253099570461353048184187431494560938702712706101827683508586305163429822011541458450113549006061987869539714926680517527573486442598941341889608353911)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311871096397780126153983966509549695342781871297705230984773657453522049974685510787471883213629865765123250804180036283367448652941650270826116482825117828635020369900473127703950799397007385985494087197968894071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719125787404631354115116585859038691075502815193737502543895528924154315737755421176075675975185071808365330067213194931124466915172523299104050974098757196228087098095109224233609496675454320412879805714159852057364998757954423159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311871096397780126153983966509549695342781871297705230984767005821513348517651210548095751506290245803654499640264883521414767363355463295073352968403814913929054686949091071583333014271255388757274062130589796471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307926253600500948856297757815113049248412362841085172906728430633369669266374138560806959992156140291654230442546121087851364596317458253032654008289838989153731505968106865084029659660177790169188645488132556919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 307926253600500948856270971328617265113950568733985188246172569755313384750916751314586718224414655470065286229474493173223317508767605136000213590155529300793894654350966964205713338147725648591959685224361953399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 1048576 1 67897095 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 116628228132012802510484567463838760131640581691064060715147571701093455879944039915239665564152131720169505342257937378268862632324272947013127430809730288011787812353080955832100777183033689975)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017427011588378374711464661383781105261208928420825261971252196025617580582185372860465993659354046303720244062008764485592054097861465338852077541129368176247))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765923183565054112613907217877929897804442051161668485029544138928256684125382437098340692790413247819014601120883680659312954640975268215)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 612524353264400021405738728652807786921104673120933844438011280993663338684145078508043968023716514696108681599924070738822227873848755467235821357801298233147556621494682436864488028919371773564329176845584797735312628149678311799))) (.split 19 (pinCover (nat_lit 1433360757653846762570359665237951285253092577817796708881890335587816012461540168847421068132635566937583730228253673000064445570481663381273517970579521296199837848472836903784457738933916816758948225261530218577487464085127778175506414255930870391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021405740674704809645686443696032818698830934339823105594524666982714970957053284111747794450451358909955185672977603094643345961456715852023962100976641060420220361059362365685398929777472134975447513943206717360503)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923273520908897924805882247919427644267817940984022528959924467039083448901396468040633469137232835108479030590431408570817606206862392170800575232359359898768822643388385143))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681683820662555250612699927420149456652038302327587822921948514924242499740030218092167654148674460168114688204554185476471)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017427072989089112323218534821151486116220700967831561820628870468127104920701235328928654285738325874505193976283942194984761465100466936753603918069271955063)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021405740674704809645686443696032818698830934339823105594524666982714970957053284111747794450451358909955185672977603094643345961456715852023962100976641060420220361059362365685398929777472134975447513943206717360503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923273520908897924805882247919427644267817940984022528959924467039083448901396468040633469137232864056943051685674860545959682754025085117253612616719274502695226171993950071))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681684006768472115832148036260717362461339264357526793965524352210959260543959350889027678326100894139472853949690953075063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017427072989089112323218534821151486116220700967831561820628951159911199110057489239827952015752976631775411354074608710699979625960260912868066842205108110967)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 25437389116733743172608289210876355369845001782039999906180394735115937369285509750774410449066660448789300407955606535516096320638949406543360879923994101111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146097125864039307736852876458807892181421792256814106444870190257136691720931518252919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923414985790803279335695789091811394452238460023788630483297279463722739452118833520050475379963471504652836278810796090019547060287179156870288367097018914284690825643886455))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681684006768472115832148036260717362461339264357526793965524352210959260543959350889027678326100894139472853949690953075063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432542167791647963658583501209813566381893056670249913799771355805204948075126562390002953793488292599525786902530063646217331016035258920087679615863182883096439)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201021195490850541565354996691020168291401870774938463111904181397445830372531306843174701396555799662023767110992890116570340939385065141599617298006910965450359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432542167791647963658583501186750499866196118668276664616069185560020664482150520117734904641935872561198592970083556536243098005421158827310724705389775838316407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432542167791647963658583501209813566381893056660096393892472645043999831591933197760987919054366481227580970263580539162691845713891019757441078765176519336200055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923273520908897924805882247919427644267817940984022528959924467039083448901396468040633469137232835108479030590431408570817606206862392170800575232359359898768822643388385143))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681684006768472115832148036260717362461339264357526793965524352210959260543959350889027678326100894139472853949690953075063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 50456009541874216900290534289543981571742698031912679043802728228634393822339565193999516390097392835981656991504637507833942393207875116374100671528128617510018814561508984439)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612524353264400021405740674704809645686443696032818698830934339823105594524666982714970957053284127818193412946098165788196898361119644221293524626111565103810130061917048393868280061599023415003846577565065174951525255292164573559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432542167791647963658583501209813566381893056670249913799771355805204948075126562390002953793488292599525786902530063646217331016035258920087679615863182883096439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202187038113884910015749966638100648523313366204495568271156217044784214776562042333633205178181188809322206102969139671507696776356653800332662160029498548261572789862967903734617170045896567))) (.split 19 (pinCover (nat_lit 621616674443952225677329264837875921919379370108832566149299638402525411808259348466896699039267213006524692460162326877041825610942894822311987024597584993552999130388357898420647805698336698230624835172885628839342916344176707959)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49960984584721797366863077831710038296515856096551407379569258878321368393944723446839259545613751118134631157945684056834152249043574239646170401491099979490878817133399705207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612519888746844532080201137895251698283798989517203205737755991752352236927205672303831971108041009780890077224284809204232118836399530462286702225479680554239025073920898514310009967071034521640336815990550850929906504308390168951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915517399040214661178302735130394624300438343784565883184223161614733586196076068046622546062891004857911116059977171060450233249244448631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915517399040214661178302735130394624300438343784565883184223190563197607291319520021764622610053697804364153444337085664376636777850013559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115211968670981164347680067527192362591072538640515639459897451481182901844148867767844967985348426492833657096353083987832559795940041529958314140135055586975357012552333551803052014099072878455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915517399040214661178460343157528744800061293172855938236232817599191130531656181090946819921509202725471381568460409721398228464237610871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 4 1 921347 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 7621055541204535704058826668283300314189562469544749809046372233467055435349579000419715428778619243416727438561400002589031983830701041540272484174468903098129151341501451035296421208502091101361485851321151025911879079112167963469928422908308550108631219183495097449431603803110050935)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 1426369317856214664372137092641790339620691981903732595886842058484552312757285071461694878707991492649788714016529168132138619708168302548244163904065928246206838200590413108429416771942365716181382375102291779602517184239741611162822667444775553655))) (.split 26 (pinCover (nat_lit 116744623861738871534231911579112265752713112979239275998270887604336673112478827247224077465191053195064974383293239336394287060920006776078277729799533277244176864405186102542730947167376639863)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7621055541204535704058826668283300314189562577846262547375978017576015416096843516925922441342069841811119049770202743181964293878862203370512984314730636789970351187935276195451793606739216156715010855133007429288087280322678216047243095256030759629755717223179006148355985749625605239))) (.split 26 (pinCover (nat_lit 311933489359460341721924211636959725842197392598674983939614379401908383924863985157562336671287641133533995478966229997866266087023412995503629076306275320567988753115729098326777627801808567191282509395299666039)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 269194774794872779540308255899678170122860089692275902341979035323225859710620027298266577507739342559608000840701382777100249794448150847217587861339621497619223334617956218096551978823015466304167398797478463607)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7621034597199554585609979638486412279708978377683752650797239897431767069408134373070123476439039412709210365234678326739320770792871492822450733923561894243237193145761404556306655414338822056554160530553858001195000166737191401461056461245014719880903794133381366285726050120340409463))) (.split 26 (pinCover (nat_lit 311932738615390750125724519004516656826537407978031672397273949273483616822723610667677884752340569219839282103210138503479923394065953817949434994651713535453275162638337785519791515943784582918064679743646074999)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 1658522320719526247579288420143129124342773949324730448834405214514658094616002411298398571764746431058422953851609683620383205155443382039262366252288227097223200935734886310042628938480978858984465497586732440293535815950783779369375128232066026103)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719267924681181240607619870856247455738793775378355344565819853579432200032602249934739415257671613862799623817168328784499832984276644590646749959700539079942696027961178925558423370881312088463589529833969242679906963834070763895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7621055541204535704058826668283300314189562577846262547375978017576015416138914320402463697506754119946597456772747407005681926535665872426444197665681649320432038932012446228366012469289515166843454424540226396213325613008389191753398359252595219068389697125899375576968157622768831607))) (.split 26 (pinCover (nat_lit 311933489359460341740427335061744778699729406556401279383861381113626046081732164373105346947197512763660194816378909387679078541176525148147115850026546212133188918230323816429174768454708841756106846132236716151)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 116744623861738871526331121032184806823031289519982139192207766892344646908364974795318580065156732917538886992017685666688598452433924302217802852246244606019398694595208415662282501105711056759)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341740427724883038674666506750398011243676475744138979380769855697280735440497065853014109630697320373684916194510182157714895415746673066096724488505312592697878512280527246606212371924811304667255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932738615390750125724750351229912032248259457660165113247194510441582144501214091170246221604478239623450114708604887343336229577865813659700638644500004284584321665681026419242561259621420119265129587687295095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7621055541204535704058826668283300314189562577846262547375978017576015416138914320402463697506754119946597456772747648535591604933822629409138987770882105827404216428707401047932098964191606048877026788844061155803246478236116270383786249540680651687209149520757675082044846489116150903))) (.split 26 (pinCover (nat_lit 719269655779145817075938028416140396409885811620930453751438044514796038219058297740670895853697182889101023616198504051674247230798542109700986784098689968133097681588654171555322110404674073430242766769515733269627947774445619575)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 116744623861738871526331121032184806823031289519982139192207766892344646908364974795318580065156732917538886992017685666688598452410887238415305967656075037612469323053360691308638773770229122935)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341722209364175562154601149149361845087738681140454982279786416575846779825353376280821290602743384684738045858654928479192453756424159868385343841928795824302530771753468105454681421925752892819575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1431281519063659405978991319579068319492772222730115734767312460041841430971308373491748626837345932500280170799159298572818818061609465060781866353800233136146091562155089913960630152861116534619710651575678533493605962650958553039688130692720888439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269655779145817075938028416140396409886201442224349718215388356406002511672765512925347960598768196334037867585614086125874240768804643021993466057615785945066880995706931008238425987579105784211347429892627509747881334698150263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7621055541204535704058826668283300314189562577846262547375978017576015416138914320402463697506754119946597456772747648535591604933822629409138987769394311664604089704886932199733089224152359270912016962291202796409340096469739678197045242025274565527521753437676452030416550598723308663))) (.split 26 (pinCover (nat_lit 1658522907517883405688617050539542916860299747495503722140735093335957333861691811056721948812085428710272347395638773764189677177098321081400165560985332648678381261327883219539890613169364172381951021783511452886340245454728270045457214727843744375)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 1658522320719526247579288420143129124342773949324730448834405540097998587351699771226452482775595236856779657646375904092998651350264721599350427882806235926455890551980104268180685578445624553597494670283883882948467664533893817618529774412019272311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1658522907517883405688619123185051715334616588336650934436485328380270999321466143864654805239749615662450445052459358685556399723282433665458144104161506766238960950171579118148919950352111269240671462431238650110213078625052266967002335920632892023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21635383710420245492008775778007754283846310810606934707791473410080082371292504779619772628936346149231283514781828174736154921032007683342119855794989172087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1658522907517883405688619123185051715334616588336650934436490609975241982561093967094001478454144508686854574313120853319312734009994133429963478122485341204001119798569748921791022307949224484870545295647338541656905003102555833707606420482261781111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3824293451920881307850883799328028915290767494214253009759229064532181544180997328588398430404920631581996631428287598062319443212796420220500816395753358682712677698079414615399799640596654709075780678770580278457479870440176508186785605765056514356753712212689292151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621621347173585878345877187868846432279742337123866522439084205612772163413063736505040976369883666346639103771807551250221318740750250069837255926267312954443435774761321352825008961637738807035064044563353342125300561535984798071))) (.split 26 (pinCover (nat_lit 311933489359460341740427369870935413932194753375943572212997810413170202558223315095075832187045615364333627212871820344010773423176511688284052892795316263900502831343543194351247748782407290627743099536173172855)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 116744623861738871526331121032184806823031289519982139192207766892344646908364974795318580065156732917538886992017685666688598452433924302217802852246244606019398694595208415662282501105711056759)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279586733804353377006482884813383816924231452514478109526871615030334409146217514040068989080915516175299428753843259908196167353087774723112789886656649927068414597428430359521124083325994871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932738615390750125724750351229912032248259457660165113247194510441582144501214091170246221604478239623450114708604887343336229577865813659700638644500004307187140210847574149076622386214721856039768474494961783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341740427724883038674666506750398011243676475848885880498188633749680338361198584622798111821826349171921000085223135450965959085049433598971583424869090883156545647492823965566219326486646209644663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341740427724883038674666506750398011243676475848885880498188633749680338361198584622798111821826349171921000085223135450965959085049433598971632368945427287481959467200687284885733735307124222199927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3824293451920881308074240251696781612963972284285730716810115272129783960028298520825574606200828373856032381219972981032700193001037764755014931023521480429188225694139767297639265435471430536676935521472166005268441051503918177203742582400249496272888922003954994039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 7623379040577278082022580865149404638779145849798545919602032223763793803340862761741107762012429940781185038381758510875738948501596629596398216579715057500045065131448944659872125014457124650880346237437421379144982105687102229612205785065269887775953915369803077893193741053078342775))) (.split 26 (pinCover (nat_lit 311933489359460341721639059102606401033605714430857126432298000019665678197277949636771541700934568656428945082146526558129579671428617922854203342031770085555713940240162675417910521779648471147318992090112854135)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341721924211636959725842000537022378467768533725228347334794387796694883252998702189600340115601675942415813302195207507619634330004350140858557598959480954663207313873971157204680965870321198696567)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 269194885159377405308560954692826523290440413827139522258304836604032922438250918179671644630435076940165667198136961527545747366911583749236489095692097155093861549712371275538958367842738295398027521825730398327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116949338688235374010862841620406867252887988292646023414157785599862487571324437441263950395821959922376766940021845485006299052474807780444165357162650868135392978763896547814702537576626587511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341721639059102606401033605714430857126432298000019665678198932232055278110248585992560833248302260141710065179267189403509911348803867270907401941310156158452851537559411357581849965455643938785399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341721639059102606401033605714430857126432298000019665678197277881146977924952096111065336371925728655197120053006851532205460222894809879997949109994704422266379872963606438054275517561125382260855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668168731892761977691875438892061686442677936950552032745998636002508772786714286596829781414281787553127873643232468217490814296306972943700200086016977625353162743266608759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933489359460341721639059102606401033605714430857126432298000019665678197277949636771541700934568656428945082146526558129579671428617922854203342031770085555713940240162675417910521779648471147318992090112854135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 68030211 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 2 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 68030215 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 69078791 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNYYYYNNYYPNNNNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 102633223 sub_18NNYYYYNNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_18NNYYYYNNYYPNNNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 102633351 sub_18NNYYYYNNYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNYYYYNNYYPNNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 104730503 sub_18NNYYYYNNYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 6 sub_18NNYYYYNNYYPNNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 104730567 sub_18NNYYYYNNYYPNNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_18NNYYYYNNYYPNNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 104730575 sub_18NNYYYYNNYYPNNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNYYYYNNYYPNNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 121507791 sub_18NNYYYYNNYYPNNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNYYYYNNYYPNNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 125702095 sub_18NNYYYYNNYYPNNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNYYYYNNYYPNNNNNNNY sub_18NNYYYYNNYYPNNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134090703 sub_18NNYYYYNNYYPNNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNNN : AttachEnum :=
  (.split 5 sub_18NNYYYYNNYYPNNNNNNY sub_18NNYYYYNNYYPNNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134090735 sub_18NNYYYYNNYYPNNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNNN : AttachEnum :=
  (.split 4 sub_18NNYYYYNNYYPNNNNNY sub_18NNYYYYNNYYPNNNNNN)

private theorem sub_18NNYYYYNNYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134090751 sub_18NNYYYYNNYYPNNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNNN : AttachEnum :=
  (.split 13 sub_18NNYYYYNNYYPNNNNY sub_18NNYYYYNNYYPNNNNN)

private theorem sub_18NNYYYYNNYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134098943 sub_18NNYYYYNNYYPNNNN = true := by
  unfold sub_18NNYYYYNNYYPNNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNNN_ok_lit sub_18NNYYYYNNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNNN : AttachEnum :=
  (.split 15 sub_18NNYYYYNNYYPNNNY sub_18NNYYYYNNYYPNNNN)

private theorem sub_18NNYYYYNNYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134131711 sub_18NNYYYYNNYYPNNN = true := by
  unfold sub_18NNYYYYNNYYPNNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNNN_ok_lit sub_18NNYYYYNNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPNN : AttachEnum :=
  (.split 16 sub_18NNYYYYNNYYPNNY sub_18NNYYYYNNYYPNNN)

private theorem sub_18NNYYYYNNYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134197247 sub_18NNYYYYNNYYPNN = true := by
  unfold sub_18NNYYYYNNYYPNN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNNN_ok_lit sub_18NNYYYYNNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYPN : AttachEnum :=
  (.split 14 sub_18NNYYYYNNYYPNY sub_18NNYYYYNNYYPNN)

private theorem sub_18NNYYYYNNYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134213631 sub_18NNYYYYNNYYPN = true := by
  unfold sub_18NNYYYYNNYYPN
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPNN_ok_lit sub_18NNYYYYNNYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYYP : AttachEnum :=
  (.split 12 sub_18NNYYYYNNYYPY sub_18NNYYYYNNYYPN)

private theorem sub_18NNYYYYNNYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYYNNYYTrie [659203] 8 8 0 0 134217727 sub_18NNYYYYNNYYP = true := by
  unfold sub_18NNYYYYNNYYP
  exact sub_18NNYYYYNNYYJoin sub_18NNYYYYNNYYPN_ok_lit sub_18NNYYYYNNYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYYNNYYTrie) [] sub_18NNYYYYNNYYP))

private theorem sub_18NNYYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659203 8 0 sub_18NNYYYYNNYY = true := by
  exact sub_18NNYYYYNNYYPin sub_18NNYYYYNNYYP sub_18NNYYYYNNYYP_ok_lit

private noncomputable def sub_18NNYYYYNNYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659202 7 0 sub_18NNYYYYNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNNY : AttachEnum :=
  (.split 0 sub_18NNYYYYNNYY sub_18NNYYYYNNYN)

private theorem sub_18NNYYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659202 7 1 sub_18NNYYYYNNY = true := by
  unfold sub_18NNYYYYNNY
  exact joinPieces sub_18NNYYYYNNYN_ok_lit sub_18NNYYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYNNN : AttachEnum :=
  (.skipNonCanon false 19)

private theorem sub_18NNYYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659200 6 1 sub_18NNYYYYNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYYNN : AttachEnum :=
  (.split 1 sub_18NNYYYYNNY sub_18NNYYYYNNN)

private theorem sub_18NNYYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659200 6 3 sub_18NNYYYYNN = true := by
  unfold sub_18NNYYYYNN
  exact joinPieces sub_18NNYYYYNNN_ok_lit sub_18NNYYYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYYN : AttachEnum :=
  (.split 2 sub_18NNYYYYNY sub_18NNYYYYNN)

private theorem sub_18NNYYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659200 6 7 sub_18NNYYYYN = true := by
  unfold sub_18NNYYYYN
  exact joinPieces sub_18NNYYYYNN_ok_lit sub_18NNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYY : AttachEnum :=
  (.split 3 sub_18NNYYYYY sub_18NNYYYYN)

private theorem sub_18NNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 659200 6 15 sub_18NNYYYY = true := by
  unfold sub_18NNYYYY
  exact joinPieces sub_18NNYYYYN_ok_lit sub_18NNYYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658960 6 14 sub_18NNYYYNY = true := by decide +kernel

private def sub_18NNYYYNNYYYYTrie : Trie := ⟨12252875852810516650412417483432044522179580719156371969184448061857627801891966453643344300787937629106055227160009674887743519941981564215244816215826648480222544439317445491404031751809969978947808699358804500623033807746950182258672230978043961342019227460174433061615729023976778911271503938186918985165084703459021586655017175941369993637949720421256526315127410646790812559598953596518819181167877029116691681922101442171693579819980178477225085948620412825694442194289385394108329164616325661339021808⟩

private theorem sub_18NNYYYNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658959 9 0 (.pin (.branch (some sub_18NNYYYNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNYYYNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNYYYNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNYYYNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 65536 1 180736 sub_18NNYYYNNYYYYPY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 16384 1 8433664 sub_18NNYYYNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 32768 1 4333568 sub_18NNYYYNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 8192 1 16783360 sub_18NNYYYNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 4096 1 34080768 sub_18NNYYYNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 16 1 33685608 sub_18NNYYYNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 32 1 16777416 sub_18NNYYYNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 64 1 8388992 sub_18NNYYYNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 128 1 4195072 sub_18NNYYYNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 256 1 2753024 sub_18NNYYYNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 4194304 1 28311552 sub_18NNYYYNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 8388608 1 52428800 sub_18NNYYYNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 16777216 1 100663296 sub_18NNYYYNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 33554432 1 67635203 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 2097152 1 1574403 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717789140139451960774333122856517861211051287100244289307221046927815848609607460390519)) (pinCover (nat_lit 311932737360051901749851261195740239870629250795165147479364304117727892239108282167445312432422791796247948546210658737401811182122890427477577744874430983834465582927663710672249995241625672904253281314252327031))) (.split 20 (pinCover (nat_lit 49876253404485240420864302663966033573339303561538944660687633699647398230516382447839688042287056740632375130993746940267523741995463551282104569311949360140524695622858901111)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173754461821565507387745082135894567963334077339782935495166009157226179904035704037592103730050045582431448340725218013681740268910123143071095)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25438173132157062613666913118888121214008859637639440784788619927257673448851774930481972117954453252560188769923946274195597511514871414661761508982533719415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134398431130940849886733047160490025072334301315353263193140929695950930228850657001303360018779014775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717789140139451960774333122856517861211051287100244289307221046927815848609607460390519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717788896943983043734198065016952863525044458780633768514177645768387315409438812538487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717789140139451960774333122856517861211051287100244289307221046927815848609607460390519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 67108864 1 1838087 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614798220238252718400830919792537041852048750750628600570119001253981791854732857902595538637873215457496403669018777242817675055611794773380915518489429879)) (pinCover (nat_lit 133827043127328207337154526097252340086224697830011836082065695933557295937040256036825673776281229996374042893115639285132178815593228840355634059554269749132628947020303194152597863345707943799))) (.split 19 (pinCover (nat_lit 21667227970208354580735755681559406414398031663812992640604434500077396619494970471233248614851821173172200963664442587524257820600737462061138144694855992695)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667227970208354579241060465893494894203151212409723144653663929686203715838454906840508309029032063607354796632516627001528272777197226730747201139097404791)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311871095142441277798534220849704762919729013998853893060323222767320145325242584837969569552282856637748835651704940826939980279026632206601605838605352308786748946506637534220051797773809401444805599896905386103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920832337994863681036430948265296670343084211244457542047178221794738270117319847431151069283632342188311821486920130838688802632292052981706703729561607421106447179514987612023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614798220238252718400830919792537041852048750750628600570119001253981791733373690421763255180380153607820851950084277383377898843313590251348261630593140599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614798220238252718400830919792537041852048750750628600570119001253981791854731033781416308397437204387823876668056340695202798316589526697193001797150771063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252853683304248293700274399513411945743786522742836536430918815129068588605500849758723718025891347991029860364266002491737597626144897672849723155201001383763052196093924179981234595461007223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 1048576 1 790023 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (pinCover (nat_lit 612524376399075372842106520429611663310201885581950028691473749924116525102430139611089935609284110725342991380097345025800578915708521911436559590286892261624009172544721929168129222024691143497788140236751231843795000958397712759)))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872710378924737765120402399805943566441945187949802797482079446586800014403504522403995636875088310813086416316681483626639062719343924645929477712371943751503527127481846135)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613967803236643183395121200764428984211713969495783065726623722748729360493272172407)) (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375904645254011110960049752385349425482519660673183926606916253763496599908045071653276307670961696883617963947256057209882487))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861101346440228255385383767668026867576396376677660835091686793272728890660468083963776474682000080715596888656316573634164330443566039643586742135239906355735546997945403767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164013947018858227504559574336065808419586986361900179664482081166051168601785345935603866710351474864207079444007946103)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290657934691587220108695759277200918125141587643209558167153809986384066668097327421068760124184347900042933737468528503))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154584469055337873417301349193714806433219429879690851239561598158037083627480253520841246196925854607585110218127411257912133714019617143)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178501685410022550234914986678969602671404515992805415367492860901259734224473783502057640095340604491639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (pinCover (nat_lit 115773336148894071764192046169860630400228643235249045449903739749957980671842363390462119193448041473542290665428569064599459070311722095205686952330060716332994749899625314687060991240401127287))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781102559982397270556346259628270659325578342300540513566240621620498517045233407507203210485128300407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137426179865755607867004618654902886869508938762703956574461699566766820389257702854190274730711385975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036723772236310777348012956004997203831)) (pinCover (nat_lit 115773049113424545698183516255568541918314889396446741847394357971124709366312542871509404271052162402486069314592076963005338339542018584743799105969600709563880047122913507913359875471558379383))) (.split 19 (pinCover (nat_lit 612522850256747863582038426608876570945212873327966120553939037713156818314899346228105460403489085002623035474413917374601523380039986493173591736506024931461693706529020969479250040791587603246251216397162941349540988973646612855)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036723772236310777348012956004997203831)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313592815912509004891831642320851662011717902615323297575535375873745778003465741540089626264854717817582426644391734448031607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461316432585519001998631261513730116367083727014178177289264059164479487337984140739662653145118312362740069414706677623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643118932368590648694906498979085423049797897277436328149464812735561612553391852157234795130782812023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620108408655528256276495858569604059568474132245173990602819849427803426033358604663)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613967803236643183395121200764428984211713969495783065726623722748729360493272172407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036723772236310777348012956004997203831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613967803236643183395121200764428984211713969495783065726623722748729360493272172407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121646775466741238393860654608891740807485300962761440382035840463781400357402484892354250862642935597271386193448935131506551890697582254775511437696632695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 1 1 921102 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358823777780387960205254760897775360942155300319333230484284993924734769396891846519)) (pinCover (nat_lit 115777791725295381519758371369519702602782171729419937778427133801546918946950112303253531324371231632983169674041007306788837338328171992282811486062088800119876304204762470706713471551686117239))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416315959717812179371101515207961716795315752721331209110759921421311068425506681713225033669361199053809013344711873780967090543748188535)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358823777780387960205254760897775360942155300319333230484284993924734769396891846519)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780667213772420466942200174837944574491896724569774491241894796475908874312965791799003366205126342674295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056234450268734951023524182272185340664643241661177133810114883160967263491240527022272111393092528939461882806601320311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668011853127045872992466013626084379570648721273924104302721199018171070801366068733956608522677454711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827985614442657843020691807283378036931376361912256301688358332017622828269874484544336289503749117180735571661367981700996614550729432660279417130847373175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358823777780387960205254760897775360942155300319333230484284993924734769396891846519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115782247301696691275324696569178774805335921099238331421303615775812259983985973381787166247078931123454983809866736814577170348834689102502658461289984593691784391774336185147173437761168410487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 921102 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 921103 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 1969679 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 26 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 69078543 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 71175695 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNYYYNNYYYYPNNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 104730127 sub_18NNYYYNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNYYYNNYYYYPNNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 121507343 sub_18NNYYYNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNYYYNNYYYYPNNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 129895951 sub_18NNYYYNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNYYYNNYYYYPNNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090255 sub_18NNYYYNNYYYYPNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 8 sub_18NNYYYNNYYYYPNNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090511 sub_18NNYYYNNYYYYPNNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_18NNYYYNNYYYYPNNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090639 sub_18NNYYYNNYYYYPNNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_18NNYYYNNYYYYPNNNNNNNY sub_18NNYYYNNYYYYPNNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090703 sub_18NNYYYNNYYYYPNNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNNN : AttachEnum :=
  (.split 5 sub_18NNYYYNNYYYYPNNNNNNY sub_18NNYYYNNYYYYPNNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090735 sub_18NNYYYNNYYYYPNNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNNN : AttachEnum :=
  (.split 4 sub_18NNYYYNNYYYYPNNNNNY sub_18NNYYYNNYYYYPNNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134090751 sub_18NNYYYNNYYYYPNNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNNN : AttachEnum :=
  (.split 12 sub_18NNYYYNNYYYYPNNNNY sub_18NNYYYNNYYYYPNNNNN)

private theorem sub_18NNYYYNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134094847 sub_18NNYYYNNYYYYPNNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNNN_ok_lit sub_18NNYYYNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNNN : AttachEnum :=
  (.split 13 sub_18NNYYYNNYYYYPNNNY sub_18NNYYYNNYYYYPNNNN)

private theorem sub_18NNYYYNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134103039 sub_18NNYYYNNYYYYPNNN = true := by
  unfold sub_18NNYYYNNYYYYPNNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNNN_ok_lit sub_18NNYYYNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPNN : AttachEnum :=
  (.split 15 sub_18NNYYYNNYYYYPNNY sub_18NNYYYNNYYYYPNNN)

private theorem sub_18NNYYYNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134135807 sub_18NNYYYNNYYYYPNN = true := by
  unfold sub_18NNYYYNNYYYYPNN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNNN_ok_lit sub_18NNYYYNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYPN : AttachEnum :=
  (.split 14 sub_18NNYYYNNYYYYPNY sub_18NNYYYNNYYYYPNN)

private theorem sub_18NNYYYNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134152191 sub_18NNYYYNNYYYYPN = true := by
  unfold sub_18NNYYYNNYYYYPN
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPNN_ok_lit sub_18NNYYYNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYYP : AttachEnum :=
  (.split 16 sub_18NNYYYNNYYYYPY sub_18NNYYYNNYYYYPN)

private theorem sub_18NNYYYNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYYYTrie [658959] 9 9 0 0 134217727 sub_18NNYYYNNYYYYP = true := by
  unfold sub_18NNYYYNNYYYYP
  exact sub_18NNYYYNNYYYYJoin sub_18NNYYYNNYYYYPN_ok_lit sub_18NNYYYNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYNNYYYYTrie) [] sub_18NNYYYNNYYYYP))

private theorem sub_18NNYYYNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658959 9 0 sub_18NNYYYNNYYYY = true := by
  exact sub_18NNYYYNNYYYYPin sub_18NNYYYNNYYYYP sub_18NNYYYNNYYYYP_ok_lit

private noncomputable def sub_18NNYYYNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658958 8 0 sub_18NNYYYNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYY : AttachEnum :=
  (.split 0 sub_18NNYYYNNYYYY sub_18NNYYYNNYYYN)

private theorem sub_18NNYYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658958 8 1 sub_18NNYYYNNYYY = true := by
  unfold sub_18NNYYYNNYYY
  exact joinPieces sub_18NNYYYNNYYYN_ok_lit sub_18NNYYYNNYYYY_ok_lit (by rfl)

private def sub_18NNYYYNNYYNY_trie : Trie := ⟨12246156882400314411539559640610336970644255376094175897665086813362318033048740437796731559887220552009846550899066311982283865047953108667844635224242110394914250034459884792145307255360174225963076252195822593570372971672151666745623881960799909655190396938601167744293474169643220568640904433336035798655338384198913887665238966606975821414082733874862743327462622277823030690019080988320601010501564703722066945112386919569859354139182282810440144798284430266069078336772860440874661174673421112161985008⟩

private noncomputable def sub_18NNYYYNNYYNY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 64 1 8389040 sub_18NNYYYNNYYNY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 128 1 4195104 sub_18NNYYYNNYYNY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 32 1 17301528 sub_18NNYYYNNYYNY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 16 1 34734088 sub_18NNYYYNNYYNY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 256 1 2753028 sub_18NNYYYNNYYNY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 4194304 1 28344320 sub_18NNYYYNNYYNY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 32768 1 16998400 sub_18NNYYYNNYYNY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 8192 1 83908608 sub_18NNYYYNNYYNY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 16384 1 42012672 sub_18NNYYYNNYYNY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 4096 1 34080769 sub_18NNYYYNNYYNY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 65536 1 8520196 sub_18NNYYYNNYYNY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 16777216 1 109182976 sub_18NNYYYNNYYNY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 8388608 1 35652616 sub_18NNYYYNNYYNY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYYNY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 33554432 1 67635203 sub_18NNYYYNNYYNY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part31 : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,512),(1,1024),(1,524288),(1,1048584)]))

private theorem sub_18NNYYYNNYYNY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 2097152 1 1574411 sub_18NNYYYNNYYNY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 311932737360051901749851261195740239870629250795165147479364304117727892239108282167445312432422791796247948546526036814414265458861562827907353805817673849716832022545595157457116837373671978286102631492016736375))) (.split 20 (pinCover (nat_lit 49876253463510989405271039206440298794179385549909370852808779925929311343183691506249608900872627354107357246783576726724636350968944824617898152738563094694735112071259948663)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 9380680669846035099505364273966142295280137513716639869087412608022616570208834614285773500183988359631265896439386748967021002268742976631)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491511387338466250270527904314559356110267629729222602065265487497140515416915620224108818135189266244055645452062926881781695058539885837072582863450843656979953310107255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253463510989401843715038635238846577642935050646722098119230104808262801707489540861708472303660635472140862164087772465872166622203031744513655464391555513776467180062327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253463510989401843715038635238846577642935050646722098119230104808262801638664448736576374710752926942890122952642974973820024768373580082890647660662370059026055861438071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252527555547312928762260932533500523237027908575927896214636764998598458550294989031971693003932935313812948066878590139570228657954558504869836375251758921905780317558548966028037274726500215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253463510989401843715038635238846577642935050646722098119230104808262801638664448736576374710752926942890122952642974973820024768373580082890647660662370059026055861438071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYNY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 67108864 1 1838087 sub_18NNYYYNNYYNY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 133827047478477036741212330295490723035534338473623328581563992914048210903572111867009781807027590441356284967959311579030006385487242937482246041196893093024109700843218988274771708022983362423))) (.split 19 (pinCover (nat_lit 58656433683951979662484788390635037434601589223699580146847444847401848174659939772103574508685303544947513476840360306762299654564998939045040319283637189926370881694197679735)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667227970208354579240989181248826471583315166275652372007419504748105072438261417603110602268863707923992844650529291099010283373433840532811034903830529399)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311871095142441277798534220849704762919729013998853893060323064035047361744312285580214695701843693655845400796818559784386729793116742194572933957533018823499761245477590956037331096418846106315767748769266993271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920832337994863681036430789533023886762153911986702668196739058812834835262433466388597818797722452176283149605847797353401814931263006403523983028206644125977409328387349219191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614639487965469137470531662037663191412885768847193745683737958700731305823483678393091374108046668320833150921037699200657197488350295122310410502954747767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 21830589880217521745537568364734482877054855817721531990175704533873936399901408766892139263790368640681637607947359876341510654820560697282467933237157102967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656575119321010524905035329667953350586386366237612848674530015948908063472617822507829339080550162313452208380691029475866736619407779841813835772281096974566975419266041463)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYNY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 1048576 1 790023 sub_18NNYYYNNYYNY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 612548066306635290979719007309124183591330239741560428602076245367909904622684714084700153582545819152938949989111881123054663863237557390313444513777510632127418560854760368359621924942224314271600122242534845816876513043489491319)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782226520352573852520543983257274049537484366969028568639289976356264564405529158470351693063897056733254421802094607131179588079676610518924420990464231287))) (.split 19 (pinCover (nat_lit 618612590104707086741932619971120684054531387608146444646515858934778796384727054650909743850875393777354336537583044487845939409717806485616013088243806472083703645930137082767581779031053680824996361815598111048610460749452544375)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782226520352573852520543983257274048892060742685916651638415536336576229246880218634538224755366865609970302754735782720762208936051694218584100690280384375))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138463596790233607775640900988961665734029184760177950264240769323239049984160131355433891628003315309420852641264121946602471713362947668856970715168194280156585632236726913399)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410820678593814829390589761247159518005794021069831488166085450176113426284867852348653575574651272497815680106713122679)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782226520352573852520543983257274049537464666266543821994725946188294627711348622351140866668757178996446324351179833834160007363352424154679778370539030391))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416315959717812179369839419696983456132500093040168750772452236710598024357557019906266395621568999614407706324003802185904119206156175735)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410850381307027774560468971145779988124509865676566606232282119973749302759790568329136867519720253868791583821424297847)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780387715596933643944501193713677533979906119361815477625175943407672825471712951578312276939973674993527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782233067233685598414395761040878816089170122037075795334071660453384375014776099307390378813325464215749210013143222746085997138793390941697835873471629175))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416292896651296482433099541958778014625070568437738233068487653372159516005468354519292587162251224820798399244619096826056617136703408503)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668011853127045872992466013626084379570648721273924104302721199018129532426497790112928364552312129399)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780667132746893490980142553294336201967827181711310602771249323128033589764284401483761840055118198802295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056234450268734951023456366776849317453211653362834195371112307772766214257544205979858067628425779108827119363781887863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773049113424545698183516255568541918314889396446741847394357971124709366312542871509404271052162402486069314592076963005338339542018584743799105969600709563880047122913507913359875471558379383))) (.split 19 (pinCover (nat_lit 612522850256747863582038426608876570945212873327966120553939037713156818314899241481204342984710987176293013720994691972755942796763562080363767335017916862806828544585811504895927620470850901361326459234170247668988931582226073975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036682233861442498726984712034631878519)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881752897088219715318038621932528500518987510906830130952942496389531272176962608948737873322321672992738092519338264526691663535371292187416025654627468663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461316432585519001998631261513730116367083727014178177289264059164479487337984140739662653145118312362740069414706677623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643118932368590648694906498979085423049797897277436328149464812735561612553391852157234795130782812023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782226520352573852520543983257274049537484366969028568639289976356264564405529158470351693063897056733254421802094607131221126454544889139952664960829556599))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416315959717812179371101515207961716795315752721331209110726779158937644586534297761096762486007303018985972608603463400884938118450383223)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358823777780387960205254760897775360942155300319291692109416715303706525426526521207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780667213772420466942200174837944574491896724569774491241894796475908874312965791799003366205126342674295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056234450268734951023524182272185340664643241661177133810114883160967263491240527022272111393092528939461882806601320311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668011853127045872992466013626084379570648721273924104302721199018171070801366068733956608522677454711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036723772236310777348012956004997203831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNYYNY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 3 2 921100 sub_18NNYYYNNYYNY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 114926789685889404999087765494346806416984456920986532377338718082473490023702414969966434490764056973883508798049642195034822463375009200233584222923998312137190618305025317049779651981970835319))) (.split 19 (pinCover (nat_lit 1412494301708257208973483869203401507056249541394023504639956164730509066587635275698765745214058510304409507571137217151875727042937206398427923567609271591846055214476711316652935741866894994699185799179314906985163915370743433178269913070139673207)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 114926789685889404999087765494346806413552896897264500906201958562792605487350452834419080321418582991025857107427558814238892595551150782716260565945154041408391862816960700140421196976300820343)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114926789685889404999087765494346806416984456920986532377338718082473490023702395269263949744118954140855357509423190742079935711457650516568469928423323789768120918525055168250168286360756094839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114926789685889404999087631725069295359694495046508923441589022440722778784653115353725412497624365018120399119780320487558263242690347986424894964660237431147023319377062676967972871152245737335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114926789685889404999087765494346806416984456920986532377338718082473490023702414969966434490764056973883508798049671866757689525636922453839923050863145959195372976389933156996456692672594249591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114930714778726297386912630280462605076280485117995754515702019422672509100871923197475611664344992258600418409498727851026085717007219527417311892296850348328107081769442279853692165335670654839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114926232755835657049792289627456074272115060635155286624246329291001040372565073524942650276211266587370244854097437780302667346421018218290808289685634274483734631749403651303613936132523362167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYNY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 1 1 921100 sub_18NNYYYNNYYNY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part37 : AttachEnum :=
  (.split 1 sub_18NNYYYNNYYNY_part38 sub_18NNYYYNNYYNY_part39)

private theorem sub_18NNYYYNNYYNY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 1 1 921102 sub_18NNYYYNNYYNY_part37 = true := by
  unfold sub_18NNYYYNNYYNY_part37
  exact joinAttachSplit sub_18NNYYYNNYYNY_part39_ok_lit sub_18NNYYYNNYYNY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782171729419937778427133801546918946950112303253531324371231632983169674041007306788837338328171992282811486062088800119876304204762470706713471551686117239))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416315959717812179371101515207961716795315752721331209110759921421311068425506681713225033669361199053809013344711873780967090543748188535)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796553341883736861593421460010409376494086542249347678789595154455563148279255584449432850184851844157071653128149136454611588183435988021154975640822862209681015)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780667213772420466942200174837944574491896724569774491241894796475908874312965791799003366205126342674295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056234450268734951023524182272185340664643241661177133810114883160967263491240527022272111393092528939461882806601320311)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668011853127045872992466013626084379570648721273924104302721199018171070801366068733956608522677454711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827985614442657843020691807283378036931376361912256301688358332017622828269874484544336289503749117180735571661367981700996614550729432660279417130847373175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358823777780387960205254760897775360942155300319333230484284993924734769396891846519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114926789685889405007158867617405368720629048787723473174658312423693600178941394872278760736100221854229530592313292227414957410937353156908435501600977559018989466015394305983710024426601908087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYYNY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 921102 sub_18NNYYYNNYYNY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYNY_part36 : AttachEnum :=
  (.split 0 sub_18NNYYYNNYYNY_part37 sub_18NNYYYNNYYNY_part40)

private theorem sub_18NNYYYNNYYNY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 921103 sub_18NNYYYNNYYNY_part36 = true := by
  unfold sub_18NNYYYNNYYNY_part36
  exact joinAttachSplit sub_18NNYYYNNYYNY_part40_ok_lit sub_18NNYYYNNYYNY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part34 : AttachEnum :=
  (.split 20 sub_18NNYYYNNYYNY_part35 sub_18NNYYYNNYYNY_part36)

private theorem sub_18NNYYYNNYYNY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 1969679 sub_18NNYYYNNYYNY_part34 = true := by
  unfold sub_18NNYYYNNYYNY_part34
  exact joinAttachSplit sub_18NNYYYNNYYNY_part36_ok_lit sub_18NNYYYNNYYNY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part32 : AttachEnum :=
  (.split 26 sub_18NNYYYNNYYNY_part33 sub_18NNYYYNNYYNY_part34)

private theorem sub_18NNYYYNNYYNY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 69078543 sub_18NNYYYNNYYNY_part32 = true := by
  unfold sub_18NNYYYNNYYNY_part32
  exact joinAttachSplit sub_18NNYYYNNYYNY_part34_ok_lit sub_18NNYYYNNYYNY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part30 : AttachEnum :=
  (.split 21 sub_18NNYYYNNYYNY_part31 sub_18NNYYYNNYYNY_part32)

private theorem sub_18NNYYYNNYYNY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 71175695 sub_18NNYYYNNYYNY_part30 = true := by
  unfold sub_18NNYYYNNYYNY_part30
  exact joinAttachSplit sub_18NNYYYNNYYNY_part32_ok_lit sub_18NNYYYNNYYNY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part28 : AttachEnum :=
  (.split 25 sub_18NNYYYNNYYNY_part29 sub_18NNYYYNNYYNY_part30)

private theorem sub_18NNYYYNNYYNY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 104730127 sub_18NNYYYNNYYNY_part28 = true := by
  unfold sub_18NNYYYNNYYNY_part28
  exact joinAttachSplit sub_18NNYYYNNYYNY_part30_ok_lit sub_18NNYYYNNYYNY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part26 : AttachEnum :=
  (.split 23 sub_18NNYYYNNYYNY_part27 sub_18NNYYYNNYYNY_part28)

private theorem sub_18NNYYYNNYYNY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 113118735 sub_18NNYYYNNYYNY_part26 = true := by
  unfold sub_18NNYYYNNYYNY_part26
  exact joinAttachSplit sub_18NNYYYNNYYNY_part28_ok_lit sub_18NNYYYNNYYNY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part24 : AttachEnum :=
  (.split 24 sub_18NNYYYNNYYNY_part25 sub_18NNYYYNNYYNY_part26)

private theorem sub_18NNYYYNNYYNY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 129895951 sub_18NNYYYNNYYNY_part24 = true := by
  unfold sub_18NNYYYNNYYNY_part24
  exact joinAttachSplit sub_18NNYYYNNYYNY_part26_ok_lit sub_18NNYYYNNYYNY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part22 : AttachEnum :=
  (.split 16 sub_18NNYYYNNYYNY_part23 sub_18NNYYYNNYYNY_part24)

private theorem sub_18NNYYYNNYYNY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 129961487 sub_18NNYYYNNYYNY_part22 = true := by
  unfold sub_18NNYYYNNYYNY_part22
  exact joinAttachSplit sub_18NNYYYNNYYNY_part24_ok_lit sub_18NNYYYNNYYNY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part20 : AttachEnum :=
  (.split 12 sub_18NNYYYNNYYNY_part21 sub_18NNYYYNNYYNY_part22)

private theorem sub_18NNYYYNNYYNY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 129965583 sub_18NNYYYNNYYNY_part20 = true := by
  unfold sub_18NNYYYNNYYNY_part20
  exact joinAttachSplit sub_18NNYYYNNYYNY_part22_ok_lit sub_18NNYYYNNYYNY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part18 : AttachEnum :=
  (.split 14 sub_18NNYYYNNYYNY_part19 sub_18NNYYYNNYYNY_part20)

private theorem sub_18NNYYYNNYYNY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 129981967 sub_18NNYYYNNYYNY_part18 = true := by
  unfold sub_18NNYYYNNYYNY_part18
  exact joinAttachSplit sub_18NNYYYNNYYNY_part20_ok_lit sub_18NNYYYNNYYNY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part16 : AttachEnum :=
  (.split 13 sub_18NNYYYNNYYNY_part17 sub_18NNYYYNNYYNY_part18)

private theorem sub_18NNYYYNNYYNY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 129990159 sub_18NNYYYNNYYNY_part16 = true := by
  unfold sub_18NNYYYNNYYNY_part16
  exact joinAttachSplit sub_18NNYYYNNYYNY_part18_ok_lit sub_18NNYYYNNYYNY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part14 : AttachEnum :=
  (.split 15 sub_18NNYYYNNYYNY_part15 sub_18NNYYYNNYYNY_part16)

private theorem sub_18NNYYYNNYYNY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 130022927 sub_18NNYYYNNYYNY_part14 = true := by
  unfold sub_18NNYYYNNYYNY_part14
  exact joinAttachSplit sub_18NNYYYNNYYNY_part16_ok_lit sub_18NNYYYNNYYNY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part12 : AttachEnum :=
  (.split 22 sub_18NNYYYNNYYNY_part13 sub_18NNYYYNNYYNY_part14)

private theorem sub_18NNYYYNNYYNY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217231 sub_18NNYYYNNYYNY_part12 = true := by
  unfold sub_18NNYYYNNYYNY_part12
  exact joinAttachSplit sub_18NNYYYNNYYNY_part14_ok_lit sub_18NNYYYNNYYNY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part10 : AttachEnum :=
  (.split 8 sub_18NNYYYNNYYNY_part11 sub_18NNYYYNNYYNY_part12)

private theorem sub_18NNYYYNNYYNY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217487 sub_18NNYYYNNYYNY_part10 = true := by
  unfold sub_18NNYYYNNYYNY_part10
  exact joinAttachSplit sub_18NNYYYNNYYNY_part12_ok_lit sub_18NNYYYNNYYNY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part8 : AttachEnum :=
  (.split 4 sub_18NNYYYNNYYNY_part9 sub_18NNYYYNNYYNY_part10)

private theorem sub_18NNYYYNNYYNY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217503 sub_18NNYYYNNYYNY_part8 = true := by
  unfold sub_18NNYYYNNYYNY_part8
  exact joinAttachSplit sub_18NNYYYNNYYNY_part10_ok_lit sub_18NNYYYNNYYNY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part6 : AttachEnum :=
  (.split 5 sub_18NNYYYNNYYNY_part7 sub_18NNYYYNNYYNY_part8)

private theorem sub_18NNYYYNNYYNY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217535 sub_18NNYYYNNYYNY_part6 = true := by
  unfold sub_18NNYYYNNYYNY_part6
  exact joinAttachSplit sub_18NNYYYNNYYNY_part8_ok_lit sub_18NNYYYNNYYNY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part4 : AttachEnum :=
  (.split 7 sub_18NNYYYNNYYNY_part5 sub_18NNYYYNNYYNY_part6)

private theorem sub_18NNYYYNNYYNY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217663 sub_18NNYYYNNYYNY_part4 = true := by
  unfold sub_18NNYYYNNYYNY_part4
  exact joinAttachSplit sub_18NNYYYNNYYNY_part6_ok_lit sub_18NNYYYNNYYNY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYYNY_part2 : AttachEnum :=
  (.split 6 sub_18NNYYYNNYYNY_part3 sub_18NNYYYNNYYNY_part4)

private theorem sub_18NNYYYNNYYNY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217727 sub_18NNYYYNNYYNY_part2 = true := by
  unfold sub_18NNYYYNNYYNY_part2
  exact joinAttachSplit sub_18NNYYYNNYYNY_part4_ok_lit sub_18NNYYYNNYYNY_part3_ok_lit (by rfl)

private theorem sub_18NNYYYNNYYNY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYYNY_trie [658957] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658957 8 0 (.pin (.branch (some sub_18NNYYYNNYYNY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYYYNNYYNY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYNNYYNY_trie) [] sub_18NNYYYNNYYNY_part2))

private theorem sub_18NNYYYNNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658957 8 0 sub_18NNYYYNNYYNY = true := sub_18NNYYYNNYYNY_branch sub_18NNYYYNNYYNY_part2 sub_18NNYYYNNYYNY_part2_ok_lit

private noncomputable def sub_18NNYYYNNYYNN : AttachEnum :=
  (.skipNonCanon false 25)

private theorem sub_18NNYYYNNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658956 7 0 sub_18NNYYYNNYYNN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYYN : AttachEnum :=
  (.split 0 sub_18NNYYYNNYYNY sub_18NNYYYNNYYNN)

private theorem sub_18NNYYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658956 7 1 sub_18NNYYYNNYYN = true := by
  unfold sub_18NNYYYNNYYN
  exact joinPieces sub_18NNYYYNNYYNN_ok_lit sub_18NNYYYNNYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYY : AttachEnum :=
  (.split 1 sub_18NNYYYNNYYY sub_18NNYYYNNYYN)

private theorem sub_18NNYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658956 7 3 sub_18NNYYYNNYY = true := by
  unfold sub_18NNYYYNNYY
  exact joinPieces sub_18NNYYYNNYYN_ok_lit sub_18NNYYYNNYYY_ok_lit (by rfl)

private def sub_18NNYYYNNYNYY_trie : Trie := ⟨12199124089528898739429554740858384109900137200080517917495870677557084166551626883867237631090468524929150872607493144918170042217153630919043126015180429182336618364672108921844652394996597048675319198303795787846327044492863572736723580722462184594610174448746204806465248622510943642895792610277574944834226149500465727412796500501770787542735649819308515994217991402924430038328762711497476047081083928550649658498312111463735136775730359323544260620014096916828277067801574686978848001143740936006750704⟩

private noncomputable def sub_18NNYYYNNYNYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 16384 1 8499200 sub_18NNYYYNNYNYY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 4096 1 34088962 sub_18NNYYYNNYNYY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 8192 1 16812033 sub_18NNYYYNNYNYY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 32768 1 4390913 sub_18NNYYYNNYNYY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 65536 1 67240456 sub_18NNYYYNNYNYY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 32 1 20971736 sub_18NNYYYNNYNYY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 4194304 1 28311680 sub_18NNYYYNNYNYY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 16777216 1 109051912 sub_18NNYYYNNYNYY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 8388608 1 35651664 sub_18NNYYYNNYNYY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 16 1 33685578 sub_18NNYYYNNYNYY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 64 1 2621824 sub_18NNYYYNNYNYY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 128 1 1311488 sub_18NNYYYNNYNYY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 256 1 2753024 sub_18NNYYYNNYNYY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 2097152 1 1574403 sub_18NNYYYNNYNYY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNYNYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 33554432 1 67766275 sub_18NNYYYNNYNYY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 311932737360051901749566108657137811120494691598918669637939780342889884889864430331375935063083413667208640054052227108938130523747175190243143061946606065026126886287427442392543244718225209280386626556910569591))) (.split 20 (pinCover (nat_lit 49876253404485240420864302663966033573339303561538944660687633699647398230516382447839688042406277427274892492931236377150974696460232953226777015856993849348800610045721249399)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173754461821565507387745082135894567963334077339782935495166009157226179904035704037592103730050045582431448257648468277124498212422182412420471)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 9380680658744525582613216618632957247590560750766572448177941045552456158334031528898524200365248744258370031519005356660113928898404877431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134398431130940850005953733803007387009823738198804217657910331640623376773895146209579274441641363063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173754459640727704901031786700968826004979264244682309394759927464983784445019357731378885271211917959887716823045530840952244992386952281261431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717788896943983043734198065016952863525044458780633768514177645768387315409438812538487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717802390457094571861960250463453700636001106719213861080052698552029698186791413155447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYNYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 67108864 1 1838087 sub_18NNYYYNNYNYY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 133827043127328207337154526097252340086224697830011836082065695933557295937040256036825673776281229996374042893115639285132178815593228840355634059554269749132628947020303194152597863345707943799))) (.split 19 (pinCover (nat_lit 25438173132157062612196131981082788176574702212807239576957856339716734410137400621685450151279316476925743697894150353214806235869198242982611075718670648695)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226144144350253774897354482117512003272983938927429554312722422828520634678975588170085458220669922512685936121007189353617241282034096092045231455636620564822966486238839)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311871095142441277798534220849704762919729013998853893060323222767320145325242584837969569552282856637748835651704940826939980279026632206601605838605352308786748946506637534220051797773809401444805599896905386103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49982636304955560403613620293437298657136151501601123482209324093691018347766429420029230588847209996403788631628300554772722369101865072426932525459311796369504420457681585783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49966936624723468585797470248378881032452771176936118476883151049703376831016700990132143097069602461620032452840696474993778422825194830756979395446175887950636998207300765303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 58656433683951979662578590059732702210822006841383059843211730316665225329255618338861484651136614414211348325443280453921101813229586535156296257161055779462970941979252426359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252853683304248293700274399513411945743786522742836536430918815129068588605500849758723718025891347991029860364266002491737597626144897672849723155201001383763052196093924179981234595461007223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYNYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 1048576 1 790023 sub_18NNYYYNNYNYY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 612524376399075372842106520429611663310201885581950028691473749924116525102430139611089935609284110725342991380097176352795903835167157769052684416238703742939766107142194750042429425474461951713840384160300008989316320676984916343)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 115203031071689214254977719124542387112575123292216603915016015115652512721201007212393214133415755079478298669686520902867641010231187643181373266333488535286226661187181775732458573047968827255)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375904645254011110960049752385349425482519660673183926606916253763496599908045071653276307670961696883617963947256057209882487))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861101346440228255385383767668026867576396376677660835091675882206926092701955899040046607926100022620192953851759019310057411493348986365161345455634746697728449235276269943)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164013947018858227504559574336065808419586986361900179664482081166051168601785345935603866710351474864207079444007946103)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290657934691587220108695759277200918125141587643209558167153809986384066668097327421068760124184347900042933737468528503))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154584469055337873418552382129711169231993641324318730103075716038329472384438899058773303720192672055594781454157334230580642641087564151)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178501685410022550234914986678969602671404515992805415367492860901259734224473783502057640095340604491639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630399798022280290789252620506659632154797720457512515785741680364176541606650990971394281124610141682304703534568014262555024518156002550101968381566417476061047))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356396744949201688724916131460571111571953061182122635897660432446897658592799643018099508666094505804422012807393839479)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630399797917533389671833839907840182153539834650912926877604578321372829917406940117735958607720640977705456018266963175951922163107764440324765885189462257895287)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630399797969100480093002409423125038603602467044257843842264974209902699079634940137422922832849879926464296782027107919246361314379126137737100604297533424994167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630399798022280290789252620506659632154797075053730838798507684596518410311490455511722904349978434724372152354409390800439479566435817451758116077586068409485175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773049113424545698183516255568541914183673264258215288403914359639616176461471342309507483412451651171243782319665877445006969961776653270317355413550673634223363306480003894909854608308373367))) (.split 19 (pinCover (nat_lit 612522850256747863582038426608876570945212873327966120553939037713156818314899346228105460403489085002623035474413748701596848299498622350789716562457840118067767129261314963154128050074674437170930472137998728724947874572563122551)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061264263133389003684403936901287584788898914036723772236310777348012956004997203831)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313592815912509004891831642320851662011717902615323297575535375873745778003465741540089626264854717817582426644391734448031607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461316432585519001998631261513730116367083727014178177289264059164479487337984140739662653145118312362740069414706677623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541917884274988369597396005000071005385414902997028760488950178058606857169584158884892414517791958343795135765584547892068779828817552587071084723503230015833975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251139499627864845015741583760825607949117445781481671709991489896288695504722520428327943301302659442483688622179951484946450345373709939655715198747084407))) (.split 19 (pinCover (nat_lit 265640103836882543482609118067300786393691070119613604876993431069141453419768672965283583631173218239357568582904724331535800933730926968921924293728488860918763250048623900776620484578204420854286061685549566071)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206480251244246528982263793793983363746309467887229783672800738789725980179408458017139738364210442660363607004627762240644673058554375113814724437819634809374327)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206480251244246528982263793793983363746308822463605500560883737915285960491073299368199902550742134130172483720508714881820262599636856620619803069255364260202103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206480251244246528982263793793983363746309467867529081188054094225695812209471763836603619153384047520485870196530311325871375997435283921349739164933044518848119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203031071689214254981809772063224604919229938101379206777466958056241859899319316462193904323994318726301145482839935109782535939527729235086055276677761567154600505402737551392292174080051063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226144144350257223149113069463906263775195514153004914146682217514063423037568553647197685338597035450652584619971412263134212441541449048913449543465733468170637007718007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNYNYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 3 2 921100 sub_18NNYYYNNYNYY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819322123762420384562293687723192164119012100718129879215376812885315820327759054711))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356396744949201688724916131460571111571953032233658614802416980471755582045636950071646471281734591200495609278788274551)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 266955137812274440196888160818840171536763689308803179288772503215462689661720493934778150175842670376287685079767711458714556056987873859536681724566140989696920289292311452992781972310729960542180223440285403255)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613967803236643183395121200764428984211713969495783065726623722748729360493272172407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630399798022280290789252620506659632154797720457512515785741680364176541606650990971394281124610141682304703534568014262555024518156002550101968381566417476061047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121646775466741238393860654608891740807485300962761440382035840463781400357402484892354250862642935597271386193448935131506551890697582254775511437696632695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203031071689214246041202242046414862927748736230636629218793124668469189726238909741721659028398153341852187881290591802362318919301111723065775306644524148984680944657830849069076331118004087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYNYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 1 1 921100 sub_18NNYYYNNYNYY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part37 : AttachEnum :=
  (.split 1 sub_18NNYYYNNYNYY_part38 sub_18NNYYYNNYNYY_part39)

private theorem sub_18NNYYYNNYNYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 1 1 921102 sub_18NNYYYNNYNYY_part37 = true := by
  unfold sub_18NNYYYNNYNYY_part37
  exact joinAttachSplit sub_18NNYYYNNYNYY_part39_ok_lit sub_18NNYYYNNYNYY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777508972922629528159727145564042726827819529727792602760627578343327488965729905575574681448241573209862401230701142982891287821463287097758021153656309402082592297478035515248579401771714423))) (.split 19 (pinCover (nat_lit 612546562937156344742718093079273850480206743345495463135878505494582162446967057247811721530724347236552605466714540055308013600524212566903593879599450978237025830683090968562351751744561328859440080487375680133806274125635783031)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827979067561546097126840029499773270379690606844209074993500288607393613294269779552994023119714670074389526810885264784969584183562005667756085343990908791)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827979067561546097126840029499773269734266982561097157992625848587705278135620839717180554811184478951105407763526440374510666665068810746387521073441736567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827979067561546097126840029499773270379670906141724328348936258439423676600089243433783196724574792337581429359970491487908465092369540682483198753700382583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726397259912583284225464316085670489989233979438601197032260305260409768254027370637791711939683315981149561465690716850961766767978940964974690081348914317175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827985614442657843020691807283378036931376361912256301688358332017622828269874484544336289503749117180735571661367981700996614550729432660279417130847373175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089341436790855325093184713734182538801227539680837787537290699375477897702039029608652151898335558510654927151925923921180845796893551486826493442951823943075703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115782247301696691275324696569178774805335921099238331421303615775812259983985973381787166247078931123454983809866736814577170348834689102502658461289984593691784391774336185147173437761168410487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNYNYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 921102 sub_18NNYYYNNYNYY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNYY_part36 : AttachEnum :=
  (.split 0 sub_18NNYYYNNYNYY_part37 sub_18NNYYYNNYNYY_part40)

private theorem sub_18NNYYYNNYNYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 921103 sub_18NNYYYNNYNYY_part36 = true := by
  unfold sub_18NNYYYNNYNYY_part36
  exact joinAttachSplit sub_18NNYYYNNYNYY_part40_ok_lit sub_18NNYYYNNYNYY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part34 : AttachEnum :=
  (.split 20 sub_18NNYYYNNYNYY_part35 sub_18NNYYYNNYNYY_part36)

private theorem sub_18NNYYYNNYNYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 1969679 sub_18NNYYYNNYNYY_part34 = true := by
  unfold sub_18NNYYYNNYNYY_part34
  exact joinAttachSplit sub_18NNYYYNNYNYY_part36_ok_lit sub_18NNYYYNNYNYY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part32 : AttachEnum :=
  (.split 26 sub_18NNYYYNNYNYY_part33 sub_18NNYYYNNYNYY_part34)

private theorem sub_18NNYYYNNYNYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 69078543 sub_18NNYYYNNYNYY_part32 = true := by
  unfold sub_18NNYYYNNYNYY_part32
  exact joinAttachSplit sub_18NNYYYNNYNYY_part34_ok_lit sub_18NNYYYNNYNYY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part30 : AttachEnum :=
  (.split 25 sub_18NNYYYNNYNYY_part31 sub_18NNYYYNNYNYY_part32)

private theorem sub_18NNYYYNNYNYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 102632975 sub_18NNYYYNNYNYY_part30 = true := by
  unfold sub_18NNYYYNNYNYY_part30
  exact joinAttachSplit sub_18NNYYYNNYNYY_part32_ok_lit sub_18NNYYYNNYNYY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part28 : AttachEnum :=
  (.split 21 sub_18NNYYYNNYNYY_part29 sub_18NNYYYNNYNYY_part30)

private theorem sub_18NNYYYNNYNYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 104730127 sub_18NNYYYNNYNYY_part28 = true := by
  unfold sub_18NNYYYNNYNYY_part28
  exact joinAttachSplit sub_18NNYYYNNYNYY_part30_ok_lit sub_18NNYYYNNYNYY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part26 : AttachEnum :=
  (.split 8 sub_18NNYYYNNYNYY_part27 sub_18NNYYYNNYNYY_part28)

private theorem sub_18NNYYYNNYNYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 104730383 sub_18NNYYYNNYNYY_part26 = true := by
  unfold sub_18NNYYYNNYNYY_part26
  exact joinAttachSplit sub_18NNYYYNNYNYY_part28_ok_lit sub_18NNYYYNNYNYY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part24 : AttachEnum :=
  (.split 7 sub_18NNYYYNNYNYY_part25 sub_18NNYYYNNYNYY_part26)

private theorem sub_18NNYYYNNYNYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 104730511 sub_18NNYYYNNYNYY_part24 = true := by
  unfold sub_18NNYYYNNYNYY_part24
  exact joinAttachSplit sub_18NNYYYNNYNYY_part26_ok_lit sub_18NNYYYNNYNYY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part22 : AttachEnum :=
  (.split 6 sub_18NNYYYNNYNYY_part23 sub_18NNYYYNNYNYY_part24)

private theorem sub_18NNYYYNNYNYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 104730575 sub_18NNYYYNNYNYY_part22 = true := by
  unfold sub_18NNYYYNNYNYY_part22
  exact joinAttachSplit sub_18NNYYYNNYNYY_part24_ok_lit sub_18NNYYYNNYNYY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part20 : AttachEnum :=
  (.split 4 sub_18NNYYYNNYNYY_part21 sub_18NNYYYNNYNYY_part22)

private theorem sub_18NNYYYNNYNYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 104730591 sub_18NNYYYNNYNYY_part20 = true := by
  unfold sub_18NNYYYNNYNYY_part20
  exact joinAttachSplit sub_18NNYYYNNYNYY_part22_ok_lit sub_18NNYYYNNYNYY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part18 : AttachEnum :=
  (.split 23 sub_18NNYYYNNYNYY_part19 sub_18NNYYYNNYNYY_part20)

private theorem sub_18NNYYYNNYNYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 113119199 sub_18NNYYYNNYNYY_part18 = true := by
  unfold sub_18NNYYYNNYNYY_part18
  exact joinAttachSplit sub_18NNYYYNNYNYY_part20_ok_lit sub_18NNYYYNNYNYY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part16 : AttachEnum :=
  (.split 24 sub_18NNYYYNNYNYY_part17 sub_18NNYYYNNYNYY_part18)

private theorem sub_18NNYYYNNYNYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 129896415 sub_18NNYYYNNYNYY_part16 = true := by
  unfold sub_18NNYYYNNYNYY_part16
  exact joinAttachSplit sub_18NNYYYNNYNYY_part18_ok_lit sub_18NNYYYNNYNYY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part14 : AttachEnum :=
  (.split 22 sub_18NNYYYNNYNYY_part15 sub_18NNYYYNNYNYY_part16)

private theorem sub_18NNYYYNNYNYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134090719 sub_18NNYYYNNYNYY_part14 = true := by
  unfold sub_18NNYYYNNYNYY_part14
  exact joinAttachSplit sub_18NNYYYNNYNYY_part16_ok_lit sub_18NNYYYNNYNYY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part12 : AttachEnum :=
  (.split 5 sub_18NNYYYNNYNYY_part13 sub_18NNYYYNNYNYY_part14)

private theorem sub_18NNYYYNNYNYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134090751 sub_18NNYYYNNYNYY_part12 = true := by
  unfold sub_18NNYYYNNYNYY_part12
  exact joinAttachSplit sub_18NNYYYNNYNYY_part14_ok_lit sub_18NNYYYNNYNYY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part10 : AttachEnum :=
  (.split 16 sub_18NNYYYNNYNYY_part11 sub_18NNYYYNNYNYY_part12)

private theorem sub_18NNYYYNNYNYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134156287 sub_18NNYYYNNYNYY_part10 = true := by
  unfold sub_18NNYYYNNYNYY_part10
  exact joinAttachSplit sub_18NNYYYNNYNYY_part12_ok_lit sub_18NNYYYNNYNYY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part8 : AttachEnum :=
  (.split 15 sub_18NNYYYNNYNYY_part9 sub_18NNYYYNNYNYY_part10)

private theorem sub_18NNYYYNNYNYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134189055 sub_18NNYYYNNYNYY_part8 = true := by
  unfold sub_18NNYYYNNYNYY_part8
  exact joinAttachSplit sub_18NNYYYNNYNYY_part10_ok_lit sub_18NNYYYNNYNYY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part6 : AttachEnum :=
  (.split 13 sub_18NNYYYNNYNYY_part7 sub_18NNYYYNNYNYY_part8)

private theorem sub_18NNYYYNNYNYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134197247 sub_18NNYYYNNYNYY_part6 = true := by
  unfold sub_18NNYYYNNYNYY_part6
  exact joinAttachSplit sub_18NNYYYNNYNYY_part8_ok_lit sub_18NNYYYNNYNYY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part4 : AttachEnum :=
  (.split 12 sub_18NNYYYNNYNYY_part5 sub_18NNYYYNNYNYY_part6)

private theorem sub_18NNYYYNNYNYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134201343 sub_18NNYYYNNYNYY_part4 = true := by
  unfold sub_18NNYYYNNYNYY_part4
  exact joinAttachSplit sub_18NNYYYNNYNYY_part6_ok_lit sub_18NNYYYNNYNYY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNYY_part2 : AttachEnum :=
  (.split 14 sub_18NNYYYNNYNYY_part3 sub_18NNYYYNNYNYY_part4)

private theorem sub_18NNYYYNNYNYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134217727 sub_18NNYYYNNYNYY_part2 = true := by
  unfold sub_18NNYYYNNYNYY_part2
  exact joinAttachSplit sub_18NNYYYNNYNYY_part4_ok_lit sub_18NNYYYNNYNYY_part3_ok_lit (by rfl)

private theorem sub_18NNYYYNNYNYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNYNYY_trie [658955] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658955 8 0 (.pin (.branch (some sub_18NNYYYNNYNYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYYYNNYNYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYNNYNYY_trie) [] sub_18NNYYYNNYNYY_part2))

private theorem sub_18NNYYYNNYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658955 8 0 sub_18NNYYYNNYNYY = true := sub_18NNYYYNNYNYY_branch sub_18NNYYYNNYNYY_part2 sub_18NNYYYNNYNYY_part2_ok_lit

private noncomputable def sub_18NNYYYNNYNYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYNNYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658954 7 0 sub_18NNYYYNNYNYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYNY : AttachEnum :=
  (.split 0 sub_18NNYYYNNYNYY sub_18NNYYYNNYNYN)

private theorem sub_18NNYYYNNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658954 7 1 sub_18NNYYYNNYNY = true := by
  unfold sub_18NNYYYNNYNY
  exact joinPieces sub_18NNYYYNNYNYN_ok_lit sub_18NNYYYNNYNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNYNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_18NNYYYNNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658952 6 1 sub_18NNYYYNNYNN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNYN : AttachEnum :=
  (.split 1 sub_18NNYYYNNYNY sub_18NNYYYNNYNN)

private theorem sub_18NNYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658952 6 3 sub_18NNYYYNNYN = true := by
  unfold sub_18NNYYYNNYN
  exact joinPieces sub_18NNYYYNNYNN_ok_lit sub_18NNYYYNNYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNY : AttachEnum :=
  (.split 2 sub_18NNYYYNNYY sub_18NNYYYNNYN)

private theorem sub_18NNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658952 6 7 sub_18NNYYYNNY = true := by
  unfold sub_18NNYYYNNY
  exact joinPieces sub_18NNYYYNNYN_ok_lit sub_18NNYYYNNYY_ok_lit (by rfl)

private def sub_18NNYYYNNNYYYTrie : Trie := ⟨5264726690549550583270174007518458583053682771082847339103256004978971148812952000222828021797336233959986039893721187099570106442164313149815744094511007289483641972884364531804679149630370756823488804407211645713994229396181237468599017425877192114248399036877537004055039073284594126442756983799363562051002117146527167165627864172261233068281201234619073035011734661725953052169054757051297693658243832603502037603992764571065684279185671174692783458419401770556492924298037908111365219499079196079091952⟩

private theorem sub_18NNYYYNNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658951 8 0 (.pin (.branch (some sub_18NNYYYNNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNYYYNNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNYYYNNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNYYYNNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 32768 1 4419584 sub_18NNYYYNNNYYYPY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 4096 1 34105348 sub_18NNYYYNNNYYYPNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 16384 1 8595456 sub_18NNYYYNNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 8192 1 16845826 sub_18NNYYYNNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 65536 1 655873 sub_18NNYYYNNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33685536),(1,16777352),(1,68)]))

private theorem sub_18NNYYYNNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 16 1 50462956 sub_18NNYYYNNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,16777284),(1,8388872),(1,128)]))

private theorem sub_18NNYYYNNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 32 1 25166284 sub_18NNYYYNNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 64 1 12583816 sub_18NNYYYNNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 128 1 6816512 sub_18NNYYYNNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 4194304 1 62390272 sub_18NNYYYNNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 8388608 1 120586240 sub_18NNYYYNNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 16777216 1 102760449 sub_18NNYYYNNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142826080041686029163616375334481591278575287576400076655477796858545424007469720697529294912901544294495454928265993750413131275715771556501273799154697832055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 33554432 1 67898371 sub_18NNYYYNNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115296583626653681891139408049199789656163044588826208647918707758338553107856550231136551837889317411898984979716486914227033039406895907705825095095395041914098285731251824813553612266677602167))) (.split 20 (pinCover (nat_lit 50703338056192004409716762000127799745555907005846842608214490809312051675861461957121471550055478767336595495994022979590954830974911030496648211627549886765018182259515262583)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116913385022101209446672474868822014470420788134825942874446455313330635104024864359371149916138980573209628587824324505193508839742641237130367551407792942653609739567216680503653263514017138551)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 711546609271839892476800448028706475519689290619253737585476169852447434430510296102768765186281270253475098294583578166344032848762720187068049596530160500020720345164119938547242422432545087461553347310430768404237456904738179447)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50703374439518813264061760318908257933021850260566928268419768102073363687591234225608792536107144605976711142924276386856226627311376090309169694588765062413226871909313087095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49878257378532820659641551706877319534479189456200829013148254459634539446364377930417328242949864941788189723805326045936763904272440910682928462030888700838309283774493099639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 50001922579269824629928796369859704235529759699428076195768557068629717276164009750937156337858546133164311995172424327858175686183646586700445488207219414791103907093965571703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265856014945454395791884045866932792907950262558904628906285043829000204573140333354939754403791944700871724109975345703999481439229485067478002213462817036409920769120389870216798288959743381602591030659198814327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 2097152 1 1836803 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 116628785062066550459793571305458628247200207817985196548103285386504919885864507274700332927830282247848150298324399918691999686501070514855072280394217734098385440498707715927360438939382974327)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251084708695228772393773867375131891068751565729789454513697845800705887813734038293739014744176974100416950753159830527218045704901907000106523699069519479))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872710378924737765120402399805943566441945187949802797482079446586800014403504522403995636875088310813086416316681483626639062719343924645929477712371943751503527127481846135)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203031071689214254981441902864559016881994321117895325817264169736695090860412081945206051650256662325068909725330335619687671637389262562301021263230008176759382076777647408957681583919400823))) (.split 19 (pinCover (nat_lit 621621162096183066485427010050571358077447590035510950864471863695344570637141611819366573771135106078052614043533200230117184170022508525616491677096429086045449892165922700897844228046612857701358690169402786590112462891182459255)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476481149565063008423857150964911465650191249250176825262990055524593062869137494594747386751989699343814565599063113504086327210463240037669834413801241380471)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251084708695228772393773867375131891068741563719061255988357034616735210681649987733244649058720279447515284420388459905226987287965682595651209393272456823))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154584469055337873417301349193714806433219429879690851239561598158037083627480253520841246196925854607585110218127411257912133714019617143)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206479821368079139418351204362630997065290223723488523488100690677155911522082667500295259216622960383559041688332938959401721461633212679494680622009913126749815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251146046508976592381035826869091760207809384513333925476614232584029993153860594966595635863936485657205931343648354454589898321851752425869048895069423223))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476481149565063008423857150964911465650191258948868581811109826090255016861786810636779222014268295739503621930764724862884836168233521738692927005430193915511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137426179865755607867004618654902886869508938762703956574461699566766820389257702854190274730711385975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251084708695228770968831435091625905062083586098294363106285220232745241140333869781417349430456103853107209793406317832932247398953260517130047212223661687))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620108408655528256276495858569604059568474132245173990602819849427803426033358604663)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203031071689214254981809772063224608204869498742592808289312173062952568929048295522889961725709631512210713409679905667246728121230544063338761629636321629515731546360664688589824567948674935)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476481149565063008423857150964911465650191258948868581811109826090255016861786814139430290354646936831402482152923863924392694722341031792448239035508739606135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251084708695228772393773867375131891068751565729789454513697845800705887813728451834285268893922473720379961775566442808773290847865263110700727862838888055))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21881806882459885877470309241863760264174335264916111027564654602337503897549902394789483077676245883009356931704381451809368213764608924878759015345483220343)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476481149565063008423857150964911465650191258948868581811109826090255016861786814139430290354646936831402482152923863924392694722341031792448239035508739606135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809427718693778349137493995361091631078436206953245825308511514150905005808158020609180864153924452684825038173530818423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406258978918153071069045352263861846619638692605079823562197992479319763889606952823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772616743072456651703651391887713103259072793906241983245116917670097924763821344631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 1412439676500521253203792134920385292866416926509095818455684149276214187369600685897240943040824745210110350365386386602535451540977620318389847852591138747976073245279349308031432943256030476010066304970434123563760895713818865230239188851361909367))) (.split 19 (pinCover (nat_lit 116343110538641839911139555419712639716549145977916430088597865390475456423487745118658125062287627928130173346179849852858760245610354999591545786079410133274055280156042547769881576851498862455)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115207486648090524010546202673476706737884117165837813377382291689649016029407903493357797221711373225090385979042351023872252075750353076302625080500151502479211669106283680767843266207678531447)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119956362324217114981740811145055123821424398929026044457790843030085639069590682065149743993842394698814069393421934363046747409525293197415475520275831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207486648090524010546202673476706737884117165837813377382291689649016029407883792655312475066817738740189423624483623506704209287284045606456201995388509088575842736509710103273256881771054967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 9397049092145818180151629790884608761107598684146365197723693730060100424663225530822777182810998126796328443193078830891143830629150688375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 9397049092145818180233428353348114327106663986672966690067271266731109740119093456783556912020451839420726221193522717272210387578166510711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 9396616828088332780485394074314581598106978185973154003884390498848636997288246027954556441951022641900696518970300992092390755179700749431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 8 1 921095 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 621618177813431171914330852672448336001821602982129775801569247342674523982390722316512506744052904888750003129091636513752326185401086165727433354581627392828634210561480774142227109162992760741933025754342052487737691564416174455))))) (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 49961107209016522619270254605683584607751953612881953436434114907681853960625847960055668718728024759016784367962872465354314572082894283709529703618028347985354775048179222135)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 621618177813431171914330852672448336001821372514250721952400865985378458603614218070042080263997346003786003721593594171391565910339743795555436906912044157874946263350675655121008686401250504971193455923380471257363118887434979703))) (.split 20 (pinCover (nat_lit 115202469790486636893663386150050380335599364546783579639381526954506846172223956788356159582214982585741929093400262381769425155866785451473011795479025105659406253415185408392035668476359280503)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 264981292622849429100052476489673439940164265794038445721253879685161568876161286594695798392133917728129035749689800530450033279544421380580273486943137585387339747588318810183377145680417787972410097089677166711)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913385022101209447002907982146237934296998084184696877279424412189080168685406866552573475287904561633723661208363477754194812877170580302228239614873867285545302364539814710777584224922240887))) (.split 20 (pinCover (nat_lit 268927668708452652467331747151392909477675582960591534448632847860467715449712949104965363974110869310344807934055534535930888938553485250641287903309127525393085049238500894602359377016687399604214039576378017911)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 1412378170005264324226159332834293223016889853751718805380549859995345181531066300656956989662106140865668012969059673522408058319861827807183307838103837703156447397266988485265132615898785278605250306585004304297527036267873218574665047270965185143))) (.split 20 (pinCover (nat_lit 265638809610545377438864896794357027230053766359638556148961143400408491555689360273666217881050336856194024928202387966780330029407761082555416296150088811727786482241682212108476066577986362557542555453878372471)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377438864896794357027230050043549734009846467292857509903355292425771903972824486344310676970540768708823055680906509030016504500065556660441216786977137806740664333548894974926742469803790243661943)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 49961107209016522619270254605683584607751953612881953436434114907681853960625771539201665433320511547896784582894040492831787727762181198087975603085248657074041537116550792823)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913385022101209446631659498568712466959688491479686276527758100538634463340870820808729032902640427565764868258043767468049835961931728668706334386214957918842659694591305866792867799996303223))) (.split 20 (pinCover (nat_lit 116628785062066550460535595119041235034761651295333188312880905885307591612752412375259815413099441244732077276331174750389824860844751904946058965423614654985490196082402672888091225332854753143)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891487560793997176767746326385022134952747109746370228296564851989279224651179413944253935281720658100347975730138004249964125180659989186760711099714774968633207))) (.split 20 (pinCover (nat_lit 266296326598241325814349969041675630967086255281272110437445352392013355936462375330624937272848763864769681032043817196578381692452795017004875252548283085190847212423484481294115315424183781170098374068560595063)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522622607917446201766542274280212804736430333566983305071574045097060555252665052570572565154701601680656827612915179842165624659082058411397933983553902896940663)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 611005261166805529376643558849375508861057981497645469256012960782405712961128949189391077186575781320428312007787473516128656386046285342059935516383273816932120960351938736879790756059199981446885416430606809310387119335387761015))) (.split 20 (pinCover (nat_lit 265638809610545377438864896794357027230668108684339497367666350313441885706003738890341214663159448519020633413338971146303468223011806368994935078969965673492384495350546677455843000740306668730594800253019555959)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620104984875521824227759493163421676875113977670742263302509815401195399584707286648023682224586960917870895648390154702378470199983459804934726743460810417800434790355917701329192582999196356784158296150167513944156530369688177015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522619000364982831965016133353889283941903660914121994054300888615719808434273378800865033375383722048764177065365036578280658073139978569391433454244709126047351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 9373381046426549342247564501789846053330866872419787544751896245725804502387246399553973396376237260706904539922404844550987220610104099959)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 621618177813431171914330852672448336001821372514250721952400865985378458603614218070042080263997329229134354290663693721985751844683338005111130883221764376473483544891776286590343366478297910453343512546905101248168207390939810167))) (.split 20 (pinCover (nat_lit 116628785062066550460535595119041235034761651295333188312880905885307591612752412375259815413099441244732077276331174750389824860844751904946058965423614654985490196082402672888091225332854753143)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891487560793997176767746326385022134952747109746370228296564851989279224651179413944282883745741753343799950872214551412657071633697373546675315026118303574198135))) (.split 20 (pinCover (nat_lit 135252853683304248293698442080233173592188334193027441738437578536992662541644425037108064412575185553543203914320504881115575587095891724552567011868556877880542901530932720424129961016188667767)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522622227416885244414595112093862752219596136897507227246233642469078410143459852948163266377859043243103369427547579085392144171989885877771737799770292199032439)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 264981292622849429100053020497737352899448619616993029688567576680066330691510896074964842046947478314973318707061894454503352867960685835428803979872172053269353657843832937906189897633852961391709740600975755383))) (.split 20 (pinCover (nat_lit 115202469790486636893663386150050380335225574539116196563114016947678822562239695304829938938367940744145090117013036349346558492232755463991940871630637396282803923148195851144781199323618805623)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268927668708452652467331747151392909477675582960591534448632847860467715449719835307417682429896266323059661431205013803390369277761586812098596162656689700136688067818543396170927831826911231897072411462457297015)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522619000364982831965016135920632865034062541890259177450319986361072372482472756415285407112664789826595534184289416252439760527321590279577778531981805445383799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891491330892795979144435930010005536306515434828033086087334286591735205520289441057024933798515958772840224648961678746198628697291564479762986218293484798412663))) (.split 20 (pinCover (nat_lit 135252853683304248293698442080233173592454762706263663995400115729151624580632323056306715535673052376554306514221486125862057416840537262025382798156117446973348718450564841980406823137511147383)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522622227470870616080757264386147631273796957746322971879413747678061605436921344357005329842367776070644910695790648747285835593240344353550977825469939133384311)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248301394568608154343706075248156853597957985390411509890752799777474252260579967479421939303144404732652860746007066097870612264453266581145456456208091677724488433965119892031351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49837442008279518648874140282057862348548528150101441593669628775507461654123919860434402543251923065796119109724705922480244906125680459331757456914787876073892397663009310327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 263 4 1969664 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 49961107209016522619277856237022771423209591742655411328565350004673277467833225533435229965436725514501862041990928731185639514056152681599448217189365255786206165891793094263)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 621618177813431171914330852672448336001821372514250721952400865985378458603614218070042080263997329229134354290663693721985751844683338005111130883221764376473483544891776286590343366478297910453343512546905101248168207390939810167))) (.split 20 (pinCover (nat_lit 114917317251884208142664824464504548225368936995117667792834383629945487846025026245519097662747663512902816339274035940341999721855894303656477523998479184172590333915246874765715311820935858039)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891487560793997176767746326385022134952747109746370228296564851989279224651179413944253935281720658100347975730138004249964125180659989186760711099714774968633207))) (.split 20 (pinCover (nat_lit 614037523065841427254483317854141802201347218539181304239616737523810979135839154518075634802719416449477623950640564874461882968675971767912354432917775846565633675527230959117544911494444269612701542131635139104580478254711179639)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 620104984875521824227759493163421676875113977670742263301149484982037446660246477868949475153706986063978278698463274267194907841234423946729325829426526312130514509001057416233551539714850889846506104664684995959289807067724450167)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265638809610545377457199260556660461695375652725699350216491077434897379097739453356177069011758443282572325590584170212916399837099236539828179265210582316488273790255022730582173927729243726445810893607247349879))) (.split 20 (pinCover (nat_lit 711546609271839892480529812226346977056288248316659228637138722089100618158854683141929115194290419750267112431467902755852728990412423388931023661036204642014393391581945125694277219074025508786613597843643771386393482691241970039)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 612521392116323478269664366241075923490923344713916187534877072057554177752280590963134431752941349713593420229647476611463892526892173788766053336487158098355178522209187591206169915459942901594001470706840360353693164951060416887)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377438864896794357027229184113064444540472487684675293909738267330606951313131729431654657536219459182691144733382827638858414471223507912459852479275749935976216781556344126201103111410266476710007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891491330892795979144435930010005536306515434828033086087334286591735205520289562418017946195699116047204233864270366677840295040965196763068905011011275867096951))) (.split 20 (pinCover (nat_lit 58656575119321010528671051479703086000942898228675043228951371912393719582844142176054775730046852461128632173465730387521329313461111724056121100867584924634849460745085191799)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 114917317251884208142664824464504548225368936995117667792834383629945487846025026245519097662747663512902816339274035940341999721855894303656477523998479184172590333915246874765715311820935858039)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487622329089065660568343593022681388979895199766121142274693699106149975189253139648351886582879007230909550855391956783151033651782751539523834835375832935588118567479693621726198739108431735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415874129956262806717563233176428806210961015530974589818267634806145572883887429837119309260797859854527499164413524735895203045087715194335703451928615315051753256895011299041624754618155363142373553604167069678412026026818851855484578115658254967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202469790486636901614396048090891491330892795979144435930010005536306515434828033086087334286591735205520289562418046894659720211290656209006346913840533241494002581122983508937414804472661879))) (.split 20 (pinCover (nat_lit 58038228358384215111717954083998922562183522639799161614041707408576698776866122977838507854193047899722560627933393755569857994014916505675011811736912100539657029478661031543)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 114917317251884208142664824464504548225368936995117667792834383629945487846670254110926757526536068883880228648124699434520454920702687714302810715591419935011150525623078947615404390075476805495)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115487622329089065660568343593022681388980008359268980832110790839923751902433563719472015830664757826968500299583622718667246792473204680433464687594836116470770672731256625650112620902168987511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1415874129956262806717563233176428806210961015530974589818267634806145572883887429837119309260797859854527499164413524735895203045087863257582819186392239847390830218178256552550638870642567433946253208608283347818531264893792138595332246544267676279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207337154526097252340086599323575355178912903178227018146961550019558502313627281522922498018093820156277789330995613524717155399647963366573735194463778340516264588779432059668343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 259 3 1969664 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 259 3 1969668 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 50455645387669813245904332112280674562285620010439185234934983130544093682018122018748917709712555615643007709676412243616442839378991097497421537660703499737280549620516718199)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 612519888746844532033999185151618616682687603632790665652529253227427780350292266781924772551644081224383055168076712053673666909414965812450931704404157780990209264121234517951658862546682818811958811590239871192583398251180329335))) (.split 20 (pinCover (nat_lit 116628815520108356288200383731343725355858211209832944092376066021796783953297225866526686230097927989136513899448182833022466401726299548685046971384904704828848857401820393620587572161705871223)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115202187038113884910015874448429956867782097833621359525428005951649093485791910851221823421393261292511099287456985642288340912829343438495202909351721719372020816969064931495979271374206732151))) (.split 20 (pinCover (nat_lit 135252853683304248293698442080233173592188334193027441738437578581398700611548100522543604080491760491392391449636317217830287620376936107377039880868144188049008707965929676340703490540743886711)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49960984584721797366432261410065029587506199186220035627461087576538609014099003268689815748899139607154820277717252164124428657422409359723196580353777208415590546545604494967)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 615552150645880429915094963200555578056311817376580356471751065474619168457070853647534470207355507304764530308791639302547671343005065867392224704511792856299002571287177229598866831387081951661724597109684299008241248312148429175))) (.split 20 (pinCover (nat_lit 115202187038113884902064864550389445715446878375560788342215637877192963301003648197169696525267910312465328751278697528678356184583055782951715619348815399420088167147051068999666329677378815863)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268927738939915424775198934141485854255289040455134673698373105118177450516080661628675571207310813933243982265064575814969108883125054322885510930264855741805839599972029362317537214674254931263683822957827917943)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638157627963328674474648278842805488641844099085833828358773076062041953241049228093113641342969296021507742171877715752172353653777700334031061658412623493327427512696526711025644260098063786192338054710233207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50455645387669813245904332112280674562285690247014709279886802256037602848578727078718708985186942233539624269251392412093655744988509157798125523602860741631402080801894499959))) (.split 20 (pinCover (nat_lit 135252853683304248293698442080233173592454763537397998031529887412188071040764920298813485038794971581296255444880457869236456117670834141649485199748439588736647998134633886834119903084207605623)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21613491978788101822016796220257591920265561052314392740831144539001840094882435938830114367905784354494816628369798802780183523587191738964901989759052875127)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248301394568608154343706075248156853597957985390411509890752799777474252260579967479421939303144404732652860746007066097870390823337756956306370012741030430721153514396268182570871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638157627963328674474648278842805489256423946021305643458269615797520939263759302688951146106013471225128659505048070388651037304943101833322790943682825507454274672791785975296445320218430755457290597272062071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50455645387669813245904332112280674562285690247014709279241397396945568883842001093232277598039158706170062878866096202391182391029673350884025408486684542025728217188720510583))) (.split 20 (pinCover (nat_lit 58656575119321010524904240687850224751090600064577328370347640118308388400862134310281130347687318259774996027904556419553865662626164086780629747876433645151207601593075828343)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 49960984584721797366051814834479343802496282057980057297147264942956233151631339085456407029148653771870356391471603825013579086384204505701120124539626584504521989174796158583)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110268286521122220166677239878325322323159220198738694565860534788701508691452111134410434999797501800327952581295174318929964364635082585252852805185575951992695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187038113884902064864550389445715446878375560788342215637877192963301003796260416812259731534844804405712440705687049249970450551905897936557493857659932493941145731159381530261345086408567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110268554564978025226832153064580881225336628460144672528261322481034092769661980189342906474290339592359150170720012654524418241786594910322395660085636914939767)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 50459645964802198839819346933926619320193007019857069961661665928562162769148003272808191288002279276876808570251645892588253925140456748174899805465817182818181667828556957303))) (.split 20 (pinCover (nat_lit 58656575119321010524911842319189411566548238194350786262488962128886125738553238644255174031757945326213364063972744011791328542379926451767078142302897906791395655933731866231)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 133251735673997874372952976014161873984737907515500458341629709533762691825445260629330337178776594910699338601535679182615642554390161900643105379198151412557009834472520004216289108104824031095)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115496564279529845157324771587604611437884913278532775377496168441736743750297945353492365381133284620503597637754954462980176125999268632302685507935621622770189948105325870024003099894029551479)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 612568935679774699773185492233998406185015598324396009465798299969061100451246546653922825490880894590793784495761604394921758902437063300627577979169924253084261521242366062621450391670050671641492760591561081153517811386017188215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 133827043127328207337154526097252340086599323575355178912903178227018146961550019558502313627281522922498018093820156277789330995613524717155399647963366573735194463778340516264588779432059668343)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58038228358384215115166274928927993433521996609066650476376181384139206803458116281108730266562518464728232294235896395692087226084624474471310658687952868262686949259139942007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 257 2 1969668 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 257 2 1969670 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (pinCover (nat_lit 116343079944896351928728145972228504874914835383610938994790092578807339856739205350222634656315039538596207217547274979254584734094721756999945719739353695483555674251875514975095174505149040503)))) (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116913385022101209446631659498568712466959688491479686276527758100538634463341056926725594252350749268133670677559002092116704391492423759660612380326069842645837021322995821242161758157979256695))) (.split 20 (pinCover (nat_lit 620102023727445281139220892205854094790520742292657952278678581518693160733730471789407967794081489714889993635183172869661468260109185968381691896329030781562281651829736733133809116385642035046898325434860044346145709532357134711)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 618585915914395274033213701853788164090323933662716056728818424039412290808948378141806273947540599354456822882749994465027100810311858883460905867483729855280599758656539550649207706463476737959537318068957525527409243428781885815))) (.split 20 (pinCover (nat_lit 311871847141849717770887772661166757201799015356764744539735861934748624325169394916186195063414842753941053518661831617838423424013298329761283103659138384744047369733999972365599592542383345168712708179606308983)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377454908621319218676643251893698132558515454158128579072943827139155898202068036056061625930510040337396247602210492413584949986510607141198009308086096011954107446754672678966499791597952899811447)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265638809610545377457199260556660461686574076585460488506281056562807791136120317179434244602824248805124751755927585481887109881104636111599614844988202836550762199115138183627260906309876122997143579760471312503))) (.split 20 (pinCover (nat_lit 115202469790486636893663021995845976680893161520284669504633250513855555289554579890200100186925201484216532614910271717411363466262005762253509961188568252001857479718232478233231735560399423351)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268926384515181596751585325641888686051869289348547634298357357114083749829011719875568198531201245179640410788725893491909938049327587265502204420980191155505112394690500125265102272336831049504458102112789923959)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49961107209016522619000364982831965016135920632865034062542837573964710567772461222411804488247539332702020845012843953094513982922809634187255851643622994581096650968067671671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268268877561329170865738305325627345953966274284914259606011621736570329842669180706355867206832968424311005935221276050124838449838612677452691441008836567708549265175623024449340076600008270313726631877857577079))) (.split 20 (pinCover (nat_lit 311871847141849717770887772661166757202413357681465685758442062525032371591709888861025105903583607168589014037277778649204988484879248308659308325263629489782379342905874292394875111736686507297916406326489188471)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 114917317251884208142659033554744781064363245591944204583703279089916203698200483633488841282263742865925373672596999270119638629677997394558668973596335568113129582012865439998830930767469676407)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 311871847141849717788633832213597846296900981772239084733619761060209404710678189209120886624364645942203626602945062999474565961183170545499813186437496627849431850832402653029445089772371746712560871660099668087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49837442008279518648873975910858289384030085627437754067561149513286343276165533235395815749328514232244572860690864232079756222551550202183636927306639032462377849186141013623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116343079944896351928728145972228504874914835383610938994790092578807339856739205350222634656315039538596207217547274979254584734094721756999945719739353695483555674251875514975095174505149040503))) (.split 20 (pinCover (nat_lit 135252853683304248293698442080233173595526938195669347800560971053865725883997017713774630235119434988936793321511836010220091435454146652206659000650889191991586499220060374095667139168066275191)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 268926384515181596769341123448613968242608597749218955669555876370361566099161582998887782484721397297940004565883919434333276561819390172520746499642270452727843862584465046997517120187604453220829867688273709175)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 311871847141849717770887542193287703352626545177862598237282237958591532191066114559284030289156836604993861659944724941788020028625997213986012871018256901960635611009297635353796518933320051088880745557091616887)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49837442008279518648873975910858289384030085627437754067561297576533459010629157767734892710490522390615466646558360355025977160696592462696042701305319122844241780853848606327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248302384116382173261159476968915258318028009276393004061481713346055926682474617910198642778946183415584684445238537941251990146288343747379174560273794600794329735490550872868727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 268268877561329170865738305325627345953966274284914259606011621736570329842669203769422382903770970397560189637391521234408431425880884713914130824666927279101345099305431455110726391625221730437225877056057837687))) (.split 20 (pinCover (nat_lit 135252853683304248293715970248715257244282845129698674294460512591621395191524587687123855987834673272653718257910663017473112810236608735956365771442231736574840926412276921126115814563485124471)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 116633271096509666043641234056314928774229678285537142806650443121686208592016820505484467117715490175944791931719468289552937363143071939806813580078110850836537570043369939851475066773144930167)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 1658195161272402176317054769039430827670428874604494638005782103057458195750729601076475969314731153590924859437323697847861233489853718740986333491525412722540033480108010158144931282241327509384968806108674920650112132616905394778122377118956456567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 265638809610545377438864057111930527297837729422223261341740720611110248518211819759125892178459139420527639435285468291184364167586035951661174362533759957214040744122629719459209347451495811242466501677524715639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110271572107490263806830008742585112774134565110212042661653373621901557094544445932100870830104983439528430861057599715532684817342817448149638147729852866824055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110271572160670074503080219826119706325329818534242821408408939952390106718459435306854997284633037536570779414307226132986557052783291172577530881267499596318583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 116342797192523599937129501748272844998960483183918793819123972838037827269634429304220419808032875944145110870972225220345760398582996010212295659408388010793475105318958457036416514414322190199))) (.split 20 (pinCover (nat_lit 135252853683304248293698341894846859149516331030812597613650148672975172409324960259320531008402270898886014809404474888724598253974893111733839855618819235523767012424871647388735727626135734135)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 114917034499511456151060511955083846444584602608199492613015983554023895632217998921162704811074444236150313923573337541578086981022020334259155247497521794740691972411064710490852292762946045815)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 311871847141849717770887542193287703352628477446652899914739662091386985631187454306845649568213297489071432255180585482516585647879330035666059004312032146877278827277413902157234929874632281989257080547312863351)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115202187038113884902066432664975343738571889489524714723856211190931315307375141729864544103524656125604413829591273876794101077773577449076148863319907570048130532688114174507512683120947300215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 311871847141849717770887542193287703353244978240634914234354364259209717541064656818170032642772240966454252611512767263183584007964017073703813707454503578941368191952803183240303756198652679379041243820813650039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110271626739636296576601184148222558880179860557559633673457646944441733307538611567483890109608122904869707344520915104127673180287680336809657207321720773609335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 135252853683304248293698342130723110271572160670074503080219826119706325329818534242821408408939952390106718459435097795606429398932029099185082357565073117500724564947679554393007903904355125111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 256 1 1969670 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 256 1 1969671 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659903738828788287101016045184731585966814636480558782508360789939222957317489779938349319303547642528594984560772406567374201079846147932353375763757323576943331433567623862370887616878555391862841327974680951))))) (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 1412385478052220734376566066563258159055434846171834650583790056464608764919894763121922469319459416779527977464322323958133351939445014955708748875277458577632800199937393664585314296030836564361441948856816236336638498924923723447221669661107030647)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49961365722016250148819900972273691196382053941356322817369996764250911968015153560213046484070503850963936277336754027531877475604106748833064517714817378017440972363214161527))) (.split 26 (pinCover (nat_lit 719269401295924360418453979002972669368537876810247938126825278302011964697718527468191363335956253009129726117882759689607071767585194591143768269631286570608010805447521083536563089305833186984435998565953044569225868221411756407)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659903738828788287101303080654257651974978539071112643238149562982015811642780639702399276101547629465554691400944251613511981163324395360942898198227623432585111163601050533121354486805622686972599401117190519)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 308584151838889273485567042390759022113090005993930979173259457695197611825481808857409133997322956147206339971177492703554128888507621911734507906296780199779645048342046894733796455324375908357156314586802554999))) (.split 26 (pinCover (nat_lit 719269655779145817075280511428444448052739571562007344955634676604983966567691962052030527719154072130991419147831874932021712263298031908225657854941408348260601924176073059132123070974066528179321310171690681861149841425374906743)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585286027587116263035978426541181118019475037040200513257812506272699617209526065365849589797328872309961419870815770681794512730664977427396811173550408616727372486859839097509415523100709078819593357443205239))) (.split 26 (pinCover (nat_lit 1658522320719526247579288420143129124342773949324730448834405540097998587351699771226452482775595236856779657646375904092998651350264700335633883832124261713751500381425671164289969889202009536306557095170666088469835811492486557675337129594782222967)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 269194774794872779557105273323307028071802111586500302870847620791097645831386503723442862174905354821796735368672756981979846811696637989268151797148786635599792221815599930854378091083852802430350830614230534263)) (.done 7 .triv)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659903738828788287101303080654257651975215972852948958133078609612686607096487909698352224745139086711248148425983870191596162777465245069753834064684219886622909392775177876854896103599245947809876131246573943)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 268927028171970330594727776089390073628430042520071559282851060771038549713622864791098569627136088550270538854023860141432624877371158831700053227721330944672402208693199730349049439631014159993080168498747148407))) (.split 26 (pinCover (nat_lit 116459193602770222257360055213785643919662222711693732205854106088971670976042562319896325375697028813581397393821713346129855540526284258595439350018650133012647050344847282336773903320581670775)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49961226380247346190988663069288415153189693801295795505385371473931761911911642490426726095528562016259174483125399045789640196719126797195838706167582463042665830441063876215))) (.split 26 (pinCover (nat_lit 269194774794872779540308255899678170122859948493009867413698844615108342478017896082673723957907826028664062796338589452487301179312849452678350372599667449557165620586704399612285674354529593929882347998544922743)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481515759757102194640008574729829767474853625916146621141201708314443268469830735572200585764401271531571356854141445507464701573124894518454388360395853727351)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 3305107131355463425007213826751489927640709287148399468913596087832820637754280370252738277386792860411030449312536325822770097182028573861450382222519077061974402658392057781450306195622869105938244271001021083461127128305910471227065909082649326357751437923835775863))) (.split 26 (pinCover (nat_lit 719267924681181240607619870856247455738793775378355344565819853579432200032602249934739415257671613862799623817178573460025019097343223308701377704458773407325134754835951069990121592648987268348856404288871866354637911730932156791)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569089873717412415484433993563663490458937973733623707906200556581544079601729673966822288399778351792845336202234520990043232848667463349437892453626674002518789875217251764087)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297757815113049239396398659222629808604848134415656156293121100631767907766707501115481725292882521363591834492765305605618833651750587804918009707320352836220717120398830420221116115121932407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659172747056705241092231470208762104919991679643115337043635140342005150495708120240101500804045693210705476329473242039075752497997337036973641527221990107570876702007051869226799598444906989234852942505380215)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585379143094897308147519215314973196043800732291374654131219082210724895044238402884689401303063217498729440815638968689792034115901790030924840364995306114912579699038542584294055896280475826626342361223989367))) (.split 26 (pinCover (nat_lit 116459519186110714993057415141839554930511087969058549304229488732810405449744741535674560130474816624661555557700013166152480408957349334786598437171762880623766376233223295670855592141843072887)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49961365722016250148819900972273691196339147732217475006632692863257832777904629621510149257493033194978048593979347775770627728903574747902349432844444278495081706094588397175))) (.split 26 (pinCover (nat_lit 719269401295924360418453979002972669350319894160353619367786652928110300502526323213429161423056889420801278420953370247667544505551125171509567719555203948830637866783957802852930532122829751815141709488446296901782794129533569399)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 116744623861738871533615666144974918161989152308151896707460850456963849966924132736078987312513981752531255501756696997357340595521168532056288845221932456383343073331759545324426540378059507575)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50703356926438273973171154584879248348358970788239076250031575393996842448026794950586667864658370001033694894176859508309858269301257622347403276841403655271568858349724436087))) (.split 26 (pinCover (nat_lit 116744671724713143744108381358082199796851609229751123438964902576487330045923220126506837962976971942333388566090771341675135642905612353746693031227394941820933678668465566395663728085341308791)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717789212966111711067586020511577043522051816005913324348018601240525268430903622048891161659279533367716954032447828799255407400652122432823484355234636765278095626238034541828153057227885785712759)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297757815113049239508381557145612798625452800761386383708361911277114728788938514899084305023049400817505180114127385213933318775560811284771700390309960326212574888234824669264403416727357559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 268269511184274382237581536030466964832647945193170454784643133599685280512842876861032614926405573617114639301438706766940162810834719071962000210369443096525171446034635014815541131068031180982760031739316275319))) (.split 26 (pinCover (nat_lit 267879100439915916976143469429630563404667043428220303008049197757138232123252303401217868943139248291697844990513323933831472361928959706972904501123563782263756707936860295180752279145953704835806608713164261495)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821565507387744959833005243401719105069627675271036667463767947498513374647817364503206970083928406001636690166661050490943628500993399)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 4784388629192436763873364874628717029239945273203234058231647160095262028793394678291903076234690937686196435934775870327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433920054975603651400725663110312655498784983080104221364772640222448106839342222076847044848104872678873910892486686068042765775319062303418242401988945496044452457940599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 519 4 69078016 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659903738828788287101303080654257651975220068980791041394906545676805915355488410601551100876508919378505646876001925985979236547269835799983748825089146636202546476307708705902685760529398200905113649842030967)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 265753257549479185374293689526058607550676324729268785523827913901998505238549777668186303478808246496678397801622564647244927341265255623392046318417813808966169192199655030064175227735288444476193610012375976055))) (.split 26 (pinCover (nat_lit 620721144060833559689225751965599849080917670603365656397442514086406487632294965063144529430780165447910174320117770859291014494200351147891079778978268281708981817485396775814776158762909606062914701047618423971911135426712439159)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49961365722016250148819900972273691196382031927052118921630215426536893417966319200761777268809463978611735626994053831184853396596763033218000880459264426025387238732417533559))) (.split 26 (pinCover (nat_lit 719269401295924360418453979002972669350319894160353619367786652928110300502526323213429161423056889420801278420953370247667544505551125171509567719555233592057795468313252625398416916417427328983051991072998851322420007421632055671)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524757542793499706078607308422009106929910612428663467863875487249567142737104307170019000551519796361417960218074890526578683930249277750231584303751277119095)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50703356926438273973171154584879248348358970788239076250031575393996842448026794950586667864658370001033694894176859508309858269301257622347403276841403655271568858349724436087))) (.split 26 (pinCover (nat_lit 619205013111315610750639617154852982418336977845627649418296073753511279799058692182685948606456340455620144376362301092367511819260062121028705008593736054265825640112218894004797241769295937877830891596344551638449974577780099447)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569845769875563295057061694179890446014944732455391269400514326711977004107442172274092085603573889534910281785463691253446770925289606450593345181738699093494921959176868857719)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248293360179766078661066263538683972539341449848503385354364234870446739585262742704612616803254882628737030516053591367781408018413513205153006771056914073091760615288896598902647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115487897119238559584245692490843386653852735077348567934277088881857735132223547190553962184708866520773249853626912384206768858429078216408555317297879874767685887289734369774994871328914409335))) (.split 26 (pinCover (nat_lit 1431281519063659405983539712427622166271781180256962278433410629008813554836919108862343844822433649373512462531809507490804645280109380522557275294951715362299840888329426260194531098196873397016660372003501223121959879304710888138935213344216713847)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417361448079310903871913808126510801181136148273782787751223992516779589930736765754617752041825389299883426437843856290764095961836722886036487393877246412407)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433920054975603651400725663110312639536363607371549857059562142176304637532725544161752900368229582119468375225556669663905728745813786520767978688311296177867928921245303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569089873717412415484433993563663490457449773563910191512629357396728272031871908068340657071058583958519025073171509876461430595726773073157362050992507957123141150114933180279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 265753277918729810880607458452911335928606197857425898179132714087963276229296340789507440353181646785960070528560589643634597823382753825292095346713625921310599022301316850632802796267333969330102874569719220343))) (.split 26 (pinCover (nat_lit 269194774794872779538312152034458070258369171624682748160909780408798945194754623765328200476524249718697663592606416032896022739372920606348086922591272641698722923481812918268608615123152153829565744496234268791)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421191165458172269855002505566398902064437513160313143202514685444703407843596074618121626300139553488512922111461420780701965318083755161493750738461544482423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524757542793499706078607308422009106929910602426652739665350073748074355876500946384189456755884390270551258728630350930810621635475709355093368011388629878391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569845769875563295057061694179890446013456532684990927294807296845429157429986341149702491091436724049676070208465261938323398922244683619600254618707426264167233982479118698359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821565507387744959833005243401719105069627675271036667463767947498513374647817364503206970083928405960098315298382429606814845943088503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 7 3 69078016 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 9 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 7 3 69078528 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765659903738828788287101303080654257650985898434150895373085038354268356821842660119396287724404370513516236115286343765295495072462929655636137588190227332552499863950790681032187273869588841350995237447371131255)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621621561883328544652071198040139401857236579923379817340812102354716929596315438566627775008273661288811457276140359423007970845852667286862586961938291161002514930646555966223929772110905822464368362867251732196132686908561099127))) (.split 26 (pinCover (nat_lit 58668168731892761977638244207971263033190008955399807033688564005800471610256488296555614136993779508775058617823188393380372344053726877789001482006063448890746422607017674359)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115203065880879849478506564159511506454816266656491528317137646526384108487022556338829213271912379839462861164332263455713156935200416340854154302726769315664840129920221196241978812468714604407))) (.split 26 (pinCover (nat_lit 719269655779145817078568076613703355979374380623165154571739742767624046793978770460084794223486505875024295138324268988978894422464295646655678769578830962162510884995293559739457613666093107919043972028724204250658623560392116599)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524812076520191879691358875893045277022019598605481028763981192888887942811224734523800770975468974834403862373376426854487812016089125088245842617934883128951)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269676526926285731978483482929066683178291798391973999496321856799889204698956155222025291073366766138751994393227939588494613919447407576065278790496449623872134024551031714158682345142075277307051195569483614327))) (.split 26 (pinCover (nat_lit 265907300220897663539617909958042308386071427964113114160813286904017229753866620366139596166437584652055873167940646059894668627963380419425048489838566690782156218036708581575171337905138612380015389341343811703)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717770397743893728009340985211723934139312112274663365762677799958342532836242851889784659475355500879418473907125885965209015906178716635090170135235890712896610145590470006977212924468851227625591)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248293485925978538179813810123588031009239274064596086346123355062984363420582104151852357043066751362450746829000051437658229318001066871587292591711212803506671339163347329419127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 268927028171970330574726803565224928217851540226567489447660987352298840896503512265007159512683894290400521566746616392363430836015610852706217323210628461319488030206664471500823483598354373284714578975190681719))) (.split 26 (pinCover (nat_lit 135279261150463860641185316556756433910674827279636249455161419659124743316664389052104039047602534609847693028450077017611707422754682344402422322614355382263914558300002428074425839044851402615)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656433920054975600112577420153689434763233872530431714492616160780419933924430909023555235853658574312242046511580485510057781684117013778943132665904373446270065477448959607)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252528099963755566704164121164622016630758632947549136755448399487200625053002030409526065778642797186220784300857657187954739501211082603143673668994480270089700711310684766510533451557963639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 8704937557475992014174179689329448176935583937292315638902791571153222016231129935321817910153704377191104049229608516270945704131449214122106487042705051818764012667675255355718588448848808228517419773432597112946560931246876577281299490096050381106625741505588642645438588704539217015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621621561883328544652071198040139401857236579923379817340812102354716929596315492551999441170425908146963410425060752620909214571710250093331946734894882848430834056532186491621541776010613795325947144394445466557591578821352556919))) (.split 26 (pinCover (nat_lit 50629946339571478138965515749738826383156725658600505513965752640503399061629535550178106598717370793375536924616736153107391462941370137295572050444807873872898092747079288439)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524812076520191879691358875887499853008284954217740227688168837781085103506016206683591358884970863947975089851898109490760756337069521759065493108760664147575)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 719127518502595930626162323172009872553671557541124879724481405681837313669640397325441296091595394867900092595510345155744020277441624940744243565919806139548757040061205810595326085577630872579615495226982349463187606781701982583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248293485925978538179813810123588031009239274774743441975161735261609928627883488746854850073662144042449000520173910712471271563902950743699251772775519191900953380737572675979127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589664122463606822403658065641767094999520154712266635474429223854727593754179588110796188974331677829359968269543393464989689399325955793169907487856778642916983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 612785338064527072794348549854193167605305553723799734323746271191974405148001796527073265134317036210989009856988295748841964760279460155665794755231523729961879621173754772179647240754497888396377112757862157785286910748128250231))) (.split 26 (pinCover (nat_lit 269194885159377405308560919883635888057727736607965976581834631765133395298326515386016220940856041314724187210932760745102247338141531888675626158568614258260362395948723342451772026116571842631979326960566536311)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668168731892761981494664963022231256954264872067724999477242952173330363374275787227348204711935490666510047250100994866679907110679927966397630284447791479173609716563117687)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279586733804353385651453323803001278673906396371419215876085243979713284262940399274667326508714759802089561907118183264062115163697400434142473392659454531150366612220640716588960098887993207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717770397743893728009341992285956187008216730913835104587252604659831036482989168399408260948085881416850634396334599943214731713771182195717327854201870271153230109625814553440860266292234852567159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668027532626727056800201398821122386066569387196296631759832690888981948539233223179127668851177100837054332606009027948829046368687783308581073760217465765330444196950640247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955528401242694761046036053966364430671856376828807564193618809803041648258316184389162351122697369230171748991659870577988600038656558037264990831649766458541871822853644413896567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 3 2 69078528 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 3 2 69078532 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611029159309383207903272390618341308568225201663863347807013322611360688432186635424536112316528002252305420762753137532278824426868759147359857302841507786806467999112616453796747166860805430406457730897805223344157535147180231031)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546609271839892480529812226346977035957219544037227622228536350368682778137621086782839896246848412214575001765209160295433147111577733585163772889972440398697710631252904263607802254408398151912712443531730656725113396974913911))) (.split 26 (pinCover (nat_lit 116459519186110714993057415141839554930511087969058549304229488732810405449744741535674560130474816624661555557700016871442796897002694590505323212997577237344630451855210168885638403396378822519)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49961365722016250148819900972273691196382077353779219973530671044380282872213945377487710957465664590493514987199077138234638425147991892187661972086202736109201496221002827383))) (.split 26 (pinCover (nat_lit 719269401295924360418453979002972669350319894160353619367786652928110300502526323213429161423056889420801278420953370247667544505551120833828863425089855960112241402346826634567721312728850157212579730674071530454493953553693935991)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 116744623861738871533615666144974918161989152308151896707460850456963849966924132736078987312513981752531255501756696997357340595521168532056288845221932456298817652646702347826892416324930701175)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269584062189012933506397043101403194072991247098658096889638810969539432550967108407599974461080339093279617405545163484363039923789301329175439507059339111524509995750381873861887257814945235467915576291027585143))) (.split 26 (pinCover (nat_lit 50258935081805401004944274579467040274300759225007265721767233169718828461850961737381803745489879796209531452027939766376106367249311813094471313717013856719593949551544108663)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717789212970462859896990078679929486308655451407943758666121128334126138609851263283992838214882596976867082667711200322136582915137538732457520704015577123053098312700074060071567850005861503404151)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 269194774794872779557105273323307028071802111586500302870847620791097645831386503723442862174905354821796735368672756981979846811575458329321304542450678846787213364507230120756901623682034962186767019125692893303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621621300902442585032714735659047474275193828659191624390828136807279340707167512625497291483389325945916265468395534675686334501141337727208711338638430314695235232880866965314906412684430052593330772880161398064089131127772612983))) (.split 26 (pinCover (nat_lit 719267924681181240653646700374375099768115827628345012603083605405761650815536448401136166265876045651350325146589853952070692446535642840033906047001833575533558589903169726678866627582334328021128928103756852641180281326444743031)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133536884269032453460099447500752045228079270178914221948285263911664629830956618554296469906142361848175013868061061787788446403286110003530931965596686920591889879747346371545442360082848679799)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252528099963755565948537030335663254998297124345237786019880072839726398648858718704732804326047391820186390171599385748666458810002654517329124200622741848268897581766980218753485177880971127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 307926253600500948856297757815113049239396398659222629808604848134415656156293121100631767907766707501115481725292882521363591834492709515904201659564205670293607509761423023041976498973901721975754835518722279543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546609271839892480529812226346977035957219544037227622228536350368682778137621086782839896246871824637472157925883440424804051310369550859828246285129474637959932448230759241513993809015629373480351016887632765688782475978934647))) (.split 26 (pinCover (nat_lit 116459519186110714985156624594912096000829264509801412498166368020818379245630889083769062730440496347135468166424459496446791800471266860926123559618474209398988206423245589900941249785968723831)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248301645729787362090481283565632181874825488492899188273055589346883189279601195585426020066419843370535625787387147933998608695976053487703329674147272418651046762104686926956407)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 116744623861738871533615666144974918161989152308151896707460850456963849966924132736078987312513981752531255501756696997357340595521168532056288845221932456383343073331759545324426540378059507575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717789213355933004963552797855418653486344430473685578800125505366523975030064298387836538000226542103751898146515153413597216733869414736817418703371994663794682382235865894256316440222903537305719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821565507387744959833005243401719105069627675271036667462171791994969100471546450207415823440077983669070431004845656421545486136313207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546609271839892476697711001981890608417158781633590354790933475503206303139116092535391230498950798837325953643792728756774234856536952347742943311743240935195883084796472245234936283868662193109937136778487554751333479295814007))) (.split 26 (pinCover (nat_lit 620721144060833559689225751965599849080917670603365656397442514086406487632294965063144529430780165447910174320117770859291014494200351147891079778978268281708981817485396775814776158762909606062914701047618423971911135426712439159)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994560435511237811177078448258712582907906841220054119429461216133700554100878095217497199717113407517918004905776488735009808577663086849899309371401323681308211934046841511413623)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248293485925978538179809734103114151570260201327470427150679772289668454719322278325793476392242608476666385718081346312686926023523126566166593794890675110896144296173512870659959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569845769875563295057061694179890446014944732455391269400514326711977004107442172274092085603573889534910281785463691253446770925289606450593345181738699093494921959176868857719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57912559183599630902506826492200757785900857995301616662585669427198438394694458065236503538754364575872969457329467871340198796186256827680255996616879601763984572339458541175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994560435511237811177078448258712582907906841220054119429461216113999851616131450580776722930993363451311804664325925458374387813512053858812646946038477052447436256516806143444855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116628828573891993273533948957932588541171718899264144245121505032100459457711874679701896437069700761881850064160300708934556551932015548565574437245703109891404894632017071394584687954643650423))) (.split 26 (pinCover (nat_lit 58668168731892761977638244207971263033190008955399807033688564005800471610256488296555614136993779508775058617823188393380372344053726877789001482006063448890746422607017674359)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524812076520191879691358875887499853008284964219750955886694170048451300801993368263586209096506062434117196068814420993257029095366235264092601880413850895991)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524812076520191879691358875893045277022019598605481028763981192888887942811224734523800770975468974834403862373376426854487812016089125088245842617934883128951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248293485925978538179813810123588031009239274774743441975162370422260047587759139295553173748154368706197931304100308040990068164022518289844066936664693459821925457311709331130231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279627184137955536474410616358052394540868680699455342481455046725534300709981357040612153028505970326204303345397708294213845300026087684147124388467446278717933795992685385904414057333917559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589664122403176962978200550193687826615443978356622984804271311485570306128082965909554689769001639915221629663326513964704981231232475843539594755573285380490871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668168731892761981499700498859312642473891782736529593920364225724141496388981245480059741634005699835746560550215518530888437242216592506991815816035843641812022174880958071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 1 1 69078532 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 1 1 69078534 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 611005469401823289765670177598525765895142034191296722798818588466509734440235077166875385795973211609566298300334626270978892481913656531595748120887636410906216829687295897880099730377483929770307537945956406124640675479264758135)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269583442967241792828010849190296528028826184619668392579291092721849485907978499845364215708552691300600760550647107087412686932504282536277007231145655661941926936434522048406760286816308848091649620222239901815))) (.split 26 (pinCover (nat_lit 116459519186110714993057415141839554930511087969058549304229488732810405449744741535674560130474816624661555557700016871442796897002694590505323212997577237344630451855210168885638403396378822519)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49963298020261840221911378463388605828438105084033930344149217157405165369395858482897981478149222831124765437581223798863363386828567871354237172979856329781880251270048581239))) (.split 26 (pinCover (nat_lit 719269424430599711901010251230257053625602282037916026890492893624296353923860440996846153330881886153815063165479842171796878877824216789802560434558602147624469243474623507465749424813829066022575092432618301428212783583855642999)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 116744628212887700937673834497417704765631205970594916267022244297210160621905145561163166362075595622072717362006695314874457725867264788524473138869646312352047063189561097419288090785226491767)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 50705289224683864046261794075211859506001970962192376502034344858311679928266878499487598868464526002773135247402596939326289490120045836262518590737626593901261144681142748791))) (.split 26 (pinCover (nat_lit 265907300220897663541333493902169036665654328787536173149785368499543227093464544407841367815956928526627231847415446353083235348313941510720905079115815386401263093337824289845300542805921590912055076377662195831)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 133536879917883624047210552102997586057863560298906370911074141124215486824282289032583957422591296059855154057404549077282679618897116931923222259734106047773912573208766827789084438170341410679)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 269194784827938889886800626143659270467403822885672313423636042708421237729567373951185157388396189631412778370050678007462547433002909379916942018397062603386472059654215388578019208178143120062168076522799433847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 268937311907816062467970444492787550539709372607279491826137776792308926179195971208362715680765423987890673616331353580376572412429484480318373596354755666327655689587485016007959848534684808991117590936236066935))) (.split 26 (pinCover (nat_lit 116918119671748787201029365390438361593786421541144067094569516194654993956342529676607440428027667698024875826280049628750367672451537108001522135413538565863867773231448050162327632867289597815)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 116913103362538652650330411554466234615649957373561166715844409690510395919211192943557162015247025850050946509807718801439479084541386147182874045483918822469221167403813341737265627914962536311)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481515833074338803430986953330915989730127410745046667059866238777362382697249375649752591160144633387796743899221078132126819377717069819386451226232225334903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569089873717412415484433993563663490457449773563910191512629060787143528371532711483745010220335960298030717948876802379838177637056479062431413823750428907249843716260320577399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269583442967241792828010849190296528028826184619668392579291092721849485907978523257787112864713365580730131454845898904687351405899439570516269452962633516919833127989129279628327925389664750200613289301243922551))) (.split 26 (pinCover (nat_lit 116459519186110714985156624594912096000829264509801412498166368020818379245630889083769062730440496347135468166424459496446791800471266860926123559618474209398988206423245608790407146080177489783)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248301645727900352085022227813054554596884904857156830896785812000428634284642718788469429342854409966086405338714927986989398718992439406855464522667473691870833256545813556430711)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 116744628212887700937673834497417704765631205970594916267022244297210160621905145561163166362075595622072717362006695314874457725867264788524473138869646312436572483874618294916822214838355298167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133537269739177520013987895944607550350478028071160823017977926772171793266692985008462366437789267865275391592492928092382533230194645169701090994153706469019177960074191321741218282952271791991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821565507387744959833005243401719105069627675271036667463767947498513374647817364503206970083928406001636690166661050490943628500993399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 265753277918729810880607458452911335928606197857425898179132714087963276229296340789507440353181646785960070528560598187452371204537676295857739500863884129821394471717776718758521096387556688707449417222329534583))) (.split 26 (pinCover (nat_lit 620721144060833559689225751965599849080917674954514485801500682438849274235937018725587548990341559288156484975098783684375193543761965017432541639228266599226098947831493032282960452410623462116144111590477173564306809887008229751)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421191165458172269855002505566398902064437532861015627949159322165180193963640141224321867750702830123933686262494411867364390680930384022269428268496912451191)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524757542793499706078607308422009106929910612428663467863875487249567142737104307170019000551519796361417960218074890526578683930249277750231584303751277119095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994569845769875563295057061694179890446014944732455391269400514326711977004107442172274092085603573919614640533532033546344292826534784502701477991244578533556183666396838928648055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417361448079310903871913808126510801181136148273782787751223992516779589930736765754617752041825389299883426437843856290764095961836722886036487393877246412407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421191165458172269855002505566398902064437513160313143202514685444703407843596074618121626300139553488512922111461420780701965318083755161493750738461544482423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621617097365773055326531661230581454454591873407764324239684400068403605593286748568956557975473719735918439168974411997759616257652755263793156940705590327646207534854821169222688927278976718874057539371780234137133364045426002295))) (.split 26 (pinCover (nat_lit 58668168731892761977638244207971263033190008955399807033688564005800471610256488296555614136993779508775058617823188393380372344053726877789001482006063448890746422607017674359)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010524812076520191879691169531211353673195038997144951084010943534037630446399241612903293980176706465865808856363227507845679782035365005406648519575266283554423)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477977009768829382553133957479013399977796565762032500070790966325352599045808291194460753909985011118771756735454453242938004381267642923928716976116516587127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311871847141849717789788286278891534605344335973331937098763937775563220739992103550560657027342593014871971790561323202961610284303647699534607488781368630163884169667376666286503479201078657650408557062389958775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589664122463606822403658231747134445784222234570745389347945927536066958467204743405169229050608231646370293441811912503393425479953027445095269872340431022917239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589664122463606822403658231747134445784222234580747400076144452872672005368795185916619111434542008885269375939479211109966109729629197540554650878893717495285367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668168731892761981499700498859312642470620958569144868738224796177190161408883197501099453598040640870801232690521687374659362794465346587455978715765848535846823546017351287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546817483918055823544509501544139836568237043429889175295389055940795274860016047198300635293310061981931832254716613663984639330322197549224984714396648331814315122366508006997261850262596517067592169834488729893468076824922487))) (.split 26 (pinCover (nat_lit 116459519186110714985156624594912096000829264509801412498166368020818379245630889083769062730440496347135468166424463201737108288516612116644848335444288566119852282045232482005189957334713239415)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248301645729787362090481283565632181874825485608213638509759809441501072097136910530156886845420278563168670115935139293025710485186681376956428072815153247758005536294346716415863)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 116744663022078336170139181316959997594767635270139072743513395019180645861753248161836598758568506578404412244006681855011394768636034840269947488051357160777882347532431094158453486467592816503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133537269739177520013989828242853140423568667561493434175620926946125093518695754472777203918029351414176322596177904434175126328722274811904943357664124872836816806568596420127326757795152463735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133537269739177520022818622989919222917051684288725654495625455378651333427362715763663917866551010511954558689769989288083298472347066506540088135214428200572715205452235213798204288892968241015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248301645896958389574269223290273646573948266473612000136749228885238164751993330070784136368286752749899281633533966884485656853169564882987574056698943956077346147383939936356215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994560435511237811177078448258712582907906841220054119429461216133700554100878095217497199717113407517918004905776488735009808577663086849899309371401323681308211934046841511413623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589664130005613863134927948995141158475289776570585790481296929338680589424447082536769137725416416568335886583146967199853372868612174416450037757112176142255735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 69078534 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 69078535 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 8 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 69078791 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 69078799 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNYYYNNNYYYPNNNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 71175951 sub_18NNYYYNNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNYYYNNNYYYPNNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 104730383 sub_18NNYYYNNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNYYYNNNYYYPNNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 121507599 sub_18NNYYYNNNYYYPNNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNYYYNNNYYYPNNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 129896207 sub_18NNYYYNNNYYYPNNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNYYYNNNYYYPNNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134090511 sub_18NNYYYNNNYYYPNNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNNN : AttachEnum :=
  (.split 7 sub_18NNYYYNNNYYYPNNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134090639 sub_18NNYYYNNNYYYPNNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNNN : AttachEnum :=
  (.split 6 sub_18NNYYYNNNYYYPNNNNNNNY sub_18NNYYYNNNYYYPNNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134090703 sub_18NNYYYNNNYYYPNNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNNN : AttachEnum :=
  (.split 5 sub_18NNYYYNNNYYYPNNNNNNY sub_18NNYYYNNNYYYPNNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134090735 sub_18NNYYYNNNYYYPNNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNNN : AttachEnum :=
  (.split 4 sub_18NNYYYNNNYYYPNNNNNY sub_18NNYYYNNNYYYPNNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134090751 sub_18NNYYYNNNYYYPNNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNNN : AttachEnum :=
  (.split 16 sub_18NNYYYNNNYYYPNNNNY sub_18NNYYYNNNYYYPNNNNN)

private theorem sub_18NNYYYNNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134156287 sub_18NNYYYNNNYYYPNNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNNN_ok_lit sub_18NNYYYNNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNNN : AttachEnum :=
  (.split 13 sub_18NNYYYNNNYYYPNNNY sub_18NNYYYNNNYYYPNNNN)

private theorem sub_18NNYYYNNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134164479 sub_18NNYYYNNNYYYPNNN = true := by
  unfold sub_18NNYYYNNNYYYPNNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNNN_ok_lit sub_18NNYYYNNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPNN : AttachEnum :=
  (.split 14 sub_18NNYYYNNNYYYPNNY sub_18NNYYYNNNYYYPNNN)

private theorem sub_18NNYYYNNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134180863 sub_18NNYYYNNNYYYPNN = true := by
  unfold sub_18NNYYYNNNYYYPNN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNNN_ok_lit sub_18NNYYYNNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYPN : AttachEnum :=
  (.split 12 sub_18NNYYYNNNYYYPNY sub_18NNYYYNNNYYYPNN)

private theorem sub_18NNYYYNNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134184959 sub_18NNYYYNNNYYYPN = true := by
  unfold sub_18NNYYYNNNYYYPN
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPNN_ok_lit sub_18NNYYYNNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYYP : AttachEnum :=
  (.split 15 sub_18NNYYYNNNYYYPY sub_18NNYYYNNNYYYPN)

private theorem sub_18NNYYYNNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYYNNNYYYTrie [658951] 8 8 0 0 134217727 sub_18NNYYYNNNYYYP = true := by
  unfold sub_18NNYYYNNNYYYP
  exact sub_18NNYYYNNNYYYJoin sub_18NNYYYNNNYYYPN_ok_lit sub_18NNYYYNNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYYNNNYYYTrie) [] sub_18NNYYYNNNYYYP))

private theorem sub_18NNYYYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658951 8 0 sub_18NNYYYNNNYYY = true := by
  exact sub_18NNYYYNNNYYYPin sub_18NNYYYNNNYYYP sub_18NNYYYNNNYYYP_ok_lit

private noncomputable def sub_18NNYYYNNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658950 7 0 sub_18NNYYYNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNYY : AttachEnum :=
  (.split 0 sub_18NNYYYNNNYYY sub_18NNYYYNNNYYN)

private theorem sub_18NNYYYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658950 7 1 sub_18NNYYYNNNYY = true := by
  unfold sub_18NNYYYNNNYY
  exact joinPieces sub_18NNYYYNNNYYN_ok_lit sub_18NNYYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_18NNYYYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658948 6 1 sub_18NNYYYNNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNNY : AttachEnum :=
  (.split 1 sub_18NNYYYNNNYY sub_18NNYYYNNNYN)

private theorem sub_18NNYYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658948 6 3 sub_18NNYYYNNNY = true := by
  unfold sub_18NNYYYNNNY
  exact joinPieces sub_18NNYYYNNNYN_ok_lit sub_18NNYYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658944 5 3 sub_18NNYYYNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYYNNN : AttachEnum :=
  (.split 2 sub_18NNYYYNNNY sub_18NNYYYNNNN)

private theorem sub_18NNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658944 5 7 sub_18NNYYYNNN = true := by
  unfold sub_18NNYYYNNN
  exact joinPieces sub_18NNYYYNNNN_ok_lit sub_18NNYYYNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYNN : AttachEnum :=
  (.split 3 sub_18NNYYYNNY sub_18NNYYYNNN)

private theorem sub_18NNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658944 5 15 sub_18NNYYYNN = true := by
  unfold sub_18NNYYYNN
  exact joinPieces sub_18NNYYYNNN_ok_lit sub_18NNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYYN : AttachEnum :=
  (.split 4 sub_18NNYYYNY sub_18NNYYYNN)

private theorem sub_18NNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658944 5 31 sub_18NNYYYN = true := by
  unfold sub_18NNYYYN
  exact joinPieces sub_18NNYYYNN_ok_lit sub_18NNYYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYY : AttachEnum :=
  (.split 8 sub_18NNYYYY sub_18NNYYYN)

private theorem sub_18NNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658944 5 287 sub_18NNYYY = true := by
  unfold sub_18NNYYY
  exact joinPieces sub_18NNYYYN_ok_lit sub_18NNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYY : AttachEnum :=
  (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 44606934922864427485782029988882632392310871)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 0 (pinCover (nat_lit 4214822468664574399392094878134787626762327)) (.skipNonCanon false 25)) (.skipNonCanon true 20)))

private theorem sub_18NNYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658720 6 13 sub_18NNYYNYY = true := by decide +kernel

private noncomputable def sub_18NNYYNYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1496943052057955388161447266117002197420434414108775)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1496577678124432020435745001062446519168153839206503)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 12240079348713943892073755842757373048075630674023)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_18NNYYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658696 6 7 sub_18NNYYNYNY = true := by decide +kernel

private def sub_18NNYYNYNNYYY_trie : Trie := ⟨12144955671343913795079088465351097033480604721213339533600666025217595824620472244021837137798173796147964887870276754083175104886621075503034721532826152096294122024631228883306462454988869366232653799882664283527508396311720872775878798713864835682652573455849036693868719787461354479517478094932380491739332495108994012628475962485234585804033981194931972831146929120623090885646319231225690583676540347158008564137441301249815493588001888108027949958295828365588596434699791025255954353643533189773324536⟩

private noncomputable def sub_18NNYYNYNNYYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 8 1 655412 sub_18NNYYNYNNYYY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 4096 1 34629632 sub_18NNYYNYNNYYY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 16384 1 8495168 sub_18NNYYNYNNYYY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 64 1 4194736 sub_18NNYYNYNNYYY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 16 1 17104932 sub_18NNYYNYNNYYY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 32 1 8552576 sub_18NNYYNYNNYYY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 32768 1 4399104 sub_18NNYYNYNNYYY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 65536 1 132097 sub_18NNYYNYNNYYY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 128 1 2630912 sub_18NNYYNYNNYYY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 8192 1 17304576 sub_18NNYYNYNNYYY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 16777216 1 113246208 sub_18NNYYNYNNYYY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 4194304 1 11534592 sub_18NNYYNYNNYYY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 8388608 1 35653632 sub_18NNYYNYNNYYY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 33554432 1 67898369 sub_18NNYYNYNNYYY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part31 : AttachEnum :=
  (.done 7 (.cover [(1,1),(1,2),(1,256),(1,512),(1,524288),(1,1050624)]))

private theorem sub_18NNYYNYNNYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 2097152 1 1575683 sub_18NNYYNYNNYYY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part33 : AttachEnum :=
  (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 58656433654439105173821086284528916820346617773346233103522044512165590659958697346718681181631318868166663591946964800724491177304131850282332526825948994358191653064105068151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837683538189197046710776811264983997326027496800916844391583370609776438474221913120814890092165325936404622214298480080236374653447621495136249374220825089542997493345879671))) (.split 19 (pinCover (nat_lit 49961348738926201020384173867939204697127587785802332714753437007989511622807829443981806730115116911828563554245998885920720966643308507204629957868227784940713993027093464695)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956083896705242189071498997813236016019145741376491071606299173019225149467554624625066164581155775919102085172626570401309385674973419261973754038525518272719710608127824502130551)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 719127310290517767240900798117437157147059890433851501294992897382863069701154011602784999724029318182662100913398931971204057934038090359738432027341426734956582792145658355096639098904126478692495525127464980405463461377592199543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49965245885842845306496803085479048641196706367507467160147876850177793160645696073149060298430476482269795814746408710392893262593336319411685372767612085290755018290728470135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384390221069788347028923135474180558244588051702324763611027484496724010377165237561021659725633196384447445941960109641250022337903216187941259044419276938612767020412804552692159054438377767766135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046710785032165025358868817499491332161433211427759050333216163388009480716876186794911927671228763463995980199393962998509330020438533070634427170452868892279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 57788882720145516639388661806389371753550220101462699627544061151564757039790137710757764317626682158658818716904020421622673450284348061895107764361119467394976997163071112823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYNYNNYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 1048576 1 67897095 sub_18NNYYNYNNYYY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49887798014712483737936221571771876555461082580903791062439383463807634083448634110929321846135165862200368064489257246452028482114471567499142236243813527328743857365070186103))) (.split 19 (pinCover (nat_lit 135279260537995362674474420815446166770638144949426441687374849040790781370526643187247511750167519810472355859884134568828394527794818182701434399422068993664891899538268177373926928170034399095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313999388186567652061138494175748415546411326206088068777725143623350251059369037897450061992616133551369158362691152010763062836827773688747548704025633823907555408530176259219483064887564896631)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115033430297289580486488089392840496809841360790684582826493791319519991652714877034190410209981344805804579724365970098281856104642452011665854350316888370363429062989946288472394652186369918839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115318582835892009254842231983852037580705214259285955837648946782985237780926791689546283558954348951119605253147340660572487052327296195383336540816266582932141602196266777440928425421879445367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483742013018440213101631565019188337648716276774039715111667152252986464546873330862203216773796197538793916000377347242146864326885219405942038570214593377404535)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960151748593656030524971473611153269828229121344702804841344533771326756552430611788613970691663477367818774576694903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841197336822453729806724947014217597387096090536674750890651321916771369968926965387369917032831632651393694382747429718936112276255243579545099815013492802326217255627589239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNYNNYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 67108864 1 921091 sub_18NNYYNYNNYYY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part38 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 269585195729992123295777763883031534921063163657266468925004879791908745515705767100785098639508181212086325647017424595208169128133916386325918621319795750739508195234951755412904614236146012601817129439976228983)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017427011588378374711464661383781105261208928420825261971252196025617580582185371008245320422644380511040203907567611702953092196186818065549395003600527754871))) (.split 19 (pinCover (nat_lit 618588877062471817121753587004626801870627248748367273553525535469017931193225607658208809264060330647444782636294182053699142962629119456409226991360658724883543784986650747096138202722651576234080123509790123457102608091185154423)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017427071212676830257205051506841872085798173679426280325983099046595312795842529143138463068002190632039221104705596476525281741312929991263278547325313156727))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682761134571864593371840111084499430475427383755297508446890844248742684668815467251417578497525978135219830633856572992258331448792058231)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390809144972683417582966761122859152026840348677631753040178622834253677653663484023)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837683538189197050478365007916679405416594061501596419506454316835139569159177910947580756023225032151113828971876785237076223269727157288408922453645846797489520660854670967))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272129323713508412199412374233756894626601646493126780547796126502266874353178366378132417828930526323003982611213191543)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023721975643989035224378521695073301433753935140134566114168781498642437928494495729231029546427942775)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390809144972683417582966761122859152026840348677631753040178622834253677653663484023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265640093803816433172945098893446848830461654328180970618691181628581806710775546731146998821136005115031797516114635408258275064341553944189022192668306649257612607129885445499855738876496230633072155505704110199))) (.split 19 (pinCover (nat_lit 612524353264400021359540006154447619801079571340336882112295461118055578230159280306752276572889927334560419176662397848862040593445872515757957860642430954990618094350597363594432719899326180236327991275761740772464704327521405303)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596779770656282790833275195054346741330567368936740292550236292732810259444092348010637078056034936880042820126844477536938380315562376154380992689493100213577792985903414550005879)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201021195490850541565354996691020168291401870774940868056209736116512994289965673128655079623320837602572344361267767406026451930476482135049473000513887009310327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956091969950500678370174497321094248251477924558841249521948672034015447809475015990291793414682264875649156706107951875483464110396557112693896821300874864448591347662512650258295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9373426473153650394148020119633235507578497452533057980397244587754330475004476546859003361028610476658655322042984861043031663571752387703))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460631829132348279765906408913404681684006768472115832148036260717362461339262447861947246973660498784656220989245590176603098231904394980980194186135341431)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719101980403321202766852424529234140745056716658221002415991996075289898296094298277239)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006836243745874776110466458288784755387573547707493350038468121265527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006892499031287543891149798971478691960850464640513307477142263235959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596779770656282790833275195054346741330567368936740292550236292732810259444092348010637078056034936880042820126844477536938380315562376154380992689493100213577792985903414550005879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961226114631475761258957183580824572154172360836830956591670011031948215742127973592149404605224372166877761183049209667237030995994044270616958029148715649891799952964257399))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719717630383940852715926089463593349432098131204899010961682810472783761948045801855389412044939812528447257146701037030109871171197072616963152422292155565224353722255399889635503329224155990391)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930299678500393769197393949291095739416356325821944903130159101541207698190595532649590476227770648439)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019780829033162239734230017400618414924178396756437793116731907953252532649282197547013702815576692931721944576661847700766528172980494718430280289631143543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930299678500393769197393949291095739416356325821944903130159101541207698190595532649590476227770648439)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475765019780829033162238076340072365121753139900362951166221762200053525721082178492774336498626833851140319034870476528971948694668477265131406932813023759894135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524440933130853136344971610439422288957112298722161156590019480153492560044402586501059908032124947529894495235547910100014313307544184620407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYNYNNYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 3 2 921348 sub_18NNYYNYNNYYY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part39 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017427071212676830257205051506841872085798173679426280325983107590413086176997451613704107222208601275458503886413737042064854367983955852516534877315075212919))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272315429630373631647521214801662703927563676432097824123633413219027678282311163238156595255364497681169727747980790135)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023721975643989035224378521695073301433753935140134566114168781498642437928494495729231029546427942775)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583698858099911546190891497193855455378272744761558478114324038156303595348329454609261979070532376549772666181397317751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023721975643989035224378521695073301433753935140134566114168781498642437928494495729231029546427942775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596779770656282790833275195054346741330567368936740292550236292732810259444092348010637078056034936880042820126844477536938380315562376154380992689493100213577792985903414550005879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445718963315413237349373241390609937196558684392023945409817176996064250751927212212684151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115211407389778586994312772738347857111721563783903802716553917760465772861920051922456162293240243273014932681217057733384741926958259544455485105622392072155779969150301658824022547163422197623)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNYNNYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 1 1 921348 sub_18NNYYNYNNYYY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part37 : AttachEnum :=
  (.split 1 sub_18NNYYNYNNYYY_part38 sub_18NNYYNYNNYYY_part39)

private theorem sub_18NNYYNYNNYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 1 1 921350 sub_18NNYYNYNNYYY_part37 = true := by
  unfold sub_18NNYYNYNNYYY_part37
  exact joinAttachSplit sub_18NNYYNYNNYYY_part39_ok_lit sub_18NNYYNYNNYYY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49963281037171791090517710703009441414848415105702659529487847524801890176776535366867234990585381510884097056307638021047849448837830949971029219335764346158001074605256148599))) (.split 19 (pinCover (nat_lit 621644828869067633140493498562496471691325933273371807668837726148430415059687100745297915385709433785066434173766558553673563302591592339217794354336071208537588041939989594304848299375626306992040684949457781352572234106259114359)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606484444585782019665768943312993897154767426972054194864216228181716078382713408778922592009698477943)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410780986943864196809884738006032207485813401900365129889818469665597249987914830988895659966996533397764063194012224658484424009867165590204456298310768534850248405690248848597054043625400271702135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606484444585782019665768943312993897154767426972054194864216228181716078382713408778922592009698477943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410780986943864196809875922662480725235676206684667267907246099283514579581578222610505704754486360026003774011711618027593617012162608874373148259536821356206232652728222215550244160181693591390327)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185249065067634170994815001445997635482140530139611794391384567075629407108026050640744061562536590512240843243263181407819864615164880796452215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636901614654561090619020989422977319436006390530038692367699485251578821017115178394683801376693191929699113225410438258787171781881602069314606634054137993258888980551366956615543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915500624388565230248559893751714679143723855356661803551844700841096793496347069378954504080797155699216211777655025903535253994423781239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNYNNYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 921350 sub_18NNYYNYNNYYY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYYY_part36 : AttachEnum :=
  (.split 0 sub_18NNYYNYNNYYY_part37 sub_18NNYYNYNNYYY_part40)

private theorem sub_18NNYYNYNNYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 921351 sub_18NNYYNYNNYYY_part36 = true := by
  unfold sub_18NNYYNYNNYYY_part36
  exact joinAttachSplit sub_18NNYYNYNNYYY_part40_ok_lit sub_18NNYYNYNNYYY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part34 : AttachEnum :=
  (.split 26 sub_18NNYYNYNNYYY_part35 sub_18NNYYNYNNYYY_part36)

private theorem sub_18NNYYNYNNYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 68030215 sub_18NNYYNYNNYYY_part34 = true := by
  unfold sub_18NNYYNYNNYYY_part34
  exact joinAttachSplit sub_18NNYYNYNNYYY_part36_ok_lit sub_18NNYYNYNNYYY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part32 : AttachEnum :=
  (.split 20 sub_18NNYYNYNNYYY_part33 sub_18NNYYNYNNYYY_part34)

private theorem sub_18NNYYNYNNYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 69078791 sub_18NNYYNYNNYYY_part32 = true := by
  unfold sub_18NNYYNYNNYYY_part32
  exact joinAttachSplit sub_18NNYYNYNNYYY_part34_ok_lit sub_18NNYYNYNNYYY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part30 : AttachEnum :=
  (.split 21 sub_18NNYYNYNNYYY_part31 sub_18NNYYNYNNYYY_part32)

private theorem sub_18NNYYNYNNYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 71175943 sub_18NNYYNYNNYYY_part30 = true := by
  unfold sub_18NNYYNYNNYYY_part30
  exact joinAttachSplit sub_18NNYYNYNNYYY_part32_ok_lit sub_18NNYYNYNNYYY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part28 : AttachEnum :=
  (.split 25 sub_18NNYYNYNNYYY_part29 sub_18NNYYNYNNYYY_part30)

private theorem sub_18NNYYNYNNYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 104730375 sub_18NNYYNYNNYYY_part28 = true := by
  unfold sub_18NNYYNYNNYYY_part28
  exact joinAttachSplit sub_18NNYYNYNNYYY_part30_ok_lit sub_18NNYYNYNNYYY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part26 : AttachEnum :=
  (.split 23 sub_18NNYYNYNNYYY_part27 sub_18NNYYNYNNYYY_part28)

private theorem sub_18NNYYNYNNYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 113118983 sub_18NNYYNYNNYYY_part26 = true := by
  unfold sub_18NNYYNYNNYYY_part26
  exact joinAttachSplit sub_18NNYYNYNNYYY_part28_ok_lit sub_18NNYYNYNNYYY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part24 : AttachEnum :=
  (.split 22 sub_18NNYYNYNNYYY_part25 sub_18NNYYNYNNYYY_part26)

private theorem sub_18NNYYNYNNYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 117313287 sub_18NNYYNYNNYYY_part24 = true := by
  unfold sub_18NNYYNYNNYYY_part24
  exact joinAttachSplit sub_18NNYYNYNNYYY_part26_ok_lit sub_18NNYYNYNNYYY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part22 : AttachEnum :=
  (.split 24 sub_18NNYYNYNNYYY_part23 sub_18NNYYNYNNYYY_part24)

private theorem sub_18NNYYNYNNYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134090503 sub_18NNYYNYNNYYY_part22 = true := by
  unfold sub_18NNYYNYNNYYY_part22
  exact joinAttachSplit sub_18NNYYNYNNYYY_part24_ok_lit sub_18NNYYNYNNYYY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part20 : AttachEnum :=
  (.split 13 sub_18NNYYNYNNYYY_part21 sub_18NNYYNYNNYYY_part22)

private theorem sub_18NNYYNYNNYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134098695 sub_18NNYYNYNNYYY_part20 = true := by
  unfold sub_18NNYYNYNNYYY_part20
  exact joinAttachSplit sub_18NNYYNYNNYYY_part22_ok_lit sub_18NNYYNYNNYYY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part18 : AttachEnum :=
  (.split 7 sub_18NNYYNYNNYYY_part19 sub_18NNYYNYNNYYY_part20)

private theorem sub_18NNYYNYNNYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134098823 sub_18NNYYNYNNYYY_part18 = true := by
  unfold sub_18NNYYNYNNYYY_part18
  exact joinAttachSplit sub_18NNYYNYNNYYY_part20_ok_lit sub_18NNYYNYNNYYY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part16 : AttachEnum :=
  (.split 16 sub_18NNYYNYNNYYY_part17 sub_18NNYYNYNNYYY_part18)

private theorem sub_18NNYYNYNNYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134164359 sub_18NNYYNYNNYYY_part16 = true := by
  unfold sub_18NNYYNYNNYYY_part16
  exact joinAttachSplit sub_18NNYYNYNNYYY_part18_ok_lit sub_18NNYYNYNNYYY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part14 : AttachEnum :=
  (.split 15 sub_18NNYYNYNNYYY_part15 sub_18NNYYNYNNYYY_part16)

private theorem sub_18NNYYNYNNYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134197127 sub_18NNYYNYNNYYY_part14 = true := by
  unfold sub_18NNYYNYNNYYY_part14
  exact joinAttachSplit sub_18NNYYNYNNYYY_part16_ok_lit sub_18NNYYNYNNYYY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part12 : AttachEnum :=
  (.split 5 sub_18NNYYNYNNYYY_part13 sub_18NNYYNYNNYYY_part14)

private theorem sub_18NNYYNYNNYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134197159 sub_18NNYYNYNNYYY_part12 = true := by
  unfold sub_18NNYYNYNNYYY_part12
  exact joinAttachSplit sub_18NNYYNYNNYYY_part14_ok_lit sub_18NNYYNYNNYYY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part10 : AttachEnum :=
  (.split 4 sub_18NNYYNYNNYYY_part11 sub_18NNYYNYNNYYY_part12)

private theorem sub_18NNYYNYNNYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134197175 sub_18NNYYNYNNYYY_part10 = true := by
  unfold sub_18NNYYNYNNYYY_part10
  exact joinAttachSplit sub_18NNYYNYNNYYY_part12_ok_lit sub_18NNYYNYNNYYY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part8 : AttachEnum :=
  (.split 6 sub_18NNYYNYNNYYY_part9 sub_18NNYYNYNNYYY_part10)

private theorem sub_18NNYYNYNNYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134197239 sub_18NNYYNYNNYYY_part8 = true := by
  unfold sub_18NNYYNYNNYYY_part8
  exact joinAttachSplit sub_18NNYYNYNNYYY_part10_ok_lit sub_18NNYYNYNNYYY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part6 : AttachEnum :=
  (.split 14 sub_18NNYYNYNNYYY_part7 sub_18NNYYNYNNYYY_part8)

private theorem sub_18NNYYNYNNYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134213623 sub_18NNYYNYNNYYY_part6 = true := by
  unfold sub_18NNYYNYNNYYY_part6
  exact joinAttachSplit sub_18NNYYNYNNYYY_part8_ok_lit sub_18NNYYNYNNYYY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part4 : AttachEnum :=
  (.split 12 sub_18NNYYNYNNYYY_part5 sub_18NNYYNYNNYYY_part6)

private theorem sub_18NNYYNYNNYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134217719 sub_18NNYYNYNNYYY_part4 = true := by
  unfold sub_18NNYYNYNNYYY_part4
  exact joinAttachSplit sub_18NNYYNYNNYYY_part6_ok_lit sub_18NNYYNYNNYYY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYYY_part2 : AttachEnum :=
  (.split 3 sub_18NNYYNYNNYYY_part3 sub_18NNYYNYNNYYY_part4)

private theorem sub_18NNYYNYNNYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134217727 sub_18NNYYNYNNYYY_part2 = true := by
  unfold sub_18NNYYNYNNYYY_part2
  exact joinAttachSplit sub_18NNYYNYNNYYY_part4_ok_lit sub_18NNYYNYNNYYY_part3_ok_lit (by rfl)

private theorem sub_18NNYYNYNNYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNYNNYYY_trie [658695] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658695 8 0 (.pin (.branch (some sub_18NNYYNYNNYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYYNYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYNYNNYYY_trie) [] sub_18NNYYNYNNYYY_part2))

private theorem sub_18NNYYNYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658695 8 0 sub_18NNYYNYNNYYY = true := sub_18NNYYNYNNYYY_branch sub_18NNYYNYNNYYY_part2 sub_18NNYYNYNNYYY_part2_ok_lit

private noncomputable def sub_18NNYYNYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYNYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658694 7 0 sub_18NNYYNYNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNYY : AttachEnum :=
  (.split 0 sub_18NNYYNYNNYYY sub_18NNYYNYNNYYN)

private theorem sub_18NNYYNYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658694 7 1 sub_18NNYYNYNNYY = true := by
  unfold sub_18NNYYNYNNYY
  exact joinPieces sub_18NNYYNYNNYYN_ok_lit sub_18NNYYNYNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNYN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_18NNYYNYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658692 6 1 sub_18NNYYNYNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYNYNNY : AttachEnum :=
  (.split 1 sub_18NNYYNYNNYY sub_18NNYYNYNNYN)

private theorem sub_18NNYYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658692 6 3 sub_18NNYYNYNNY = true := by
  unfold sub_18NNYYNYNNY
  exact joinPieces sub_18NNYYNYNNYN_ok_lit sub_18NNYYNYNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658688 5 3 sub_18NNYYNYNNN = true := by decide +kernel

private noncomputable def sub_18NNYYNYNN : AttachEnum :=
  (.split 2 sub_18NNYYNYNNY sub_18NNYYNYNNN)

private theorem sub_18NNYYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658688 5 7 sub_18NNYYNYNN = true := by
  unfold sub_18NNYYNYNN
  exact joinPieces sub_18NNYYNYNNN_ok_lit sub_18NNYYNYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNYN : AttachEnum :=
  (.split 3 sub_18NNYYNYNY sub_18NNYYNYNN)

private theorem sub_18NNYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658688 5 15 sub_18NNYYNYN = true := by
  unfold sub_18NNYYNYN
  exact joinPieces sub_18NNYYNYNN_ok_lit sub_18NNYYNYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNY : AttachEnum :=
  (.split 5 sub_18NNYYNYY sub_18NNYYNYN)

private theorem sub_18NNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658688 5 47 sub_18NNYYNY = true := by
  unfold sub_18NNYYNY
  exact joinPieces sub_18NNYYNYN_ok_lit sub_18NNYYNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 25) (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 766247770432961443798698598921963914843511525283463271)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv)))

private theorem sub_18NNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658464 5 29 sub_18NNYYNNY = true := by decide +kernel

private noncomputable def sub_18NNYYNNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658448 5 14 sub_18NNYYNNNY = true := by decide +kernel

private def sub_18NNYYNNNNYYYY_trie : Trie := ⟨12252875852810516650412416060634717255170152724358326549682704002191323131207776295009868999763715145051485943885886601803142243975863017236412567929898878224729319043671282692662166513800833489470534099884349572368248624554761363857370083294986050697679757342033562213408129552381145154653191582648874234677249220560345109486764244035570659259989721187060605434267689853772446222421458766813403106208737222020252097270281430012474042647000954407037016316424794059220318091576198339548093619235583590569996784⟩

private noncomputable def sub_18NNYYNNNNYYYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 16384 1 8499200 sub_18NNYYNNNNYYYY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 32768 1 4399104 sub_18NNYYNNNNYYYY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 65536 1 132608 sub_18NNYYNNNNYYYY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 8192 1 17307652 sub_18NNYYNNNNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 4096 1 35129352 sub_18NNYYNNNNYYYY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 64 1 25166256 sub_18NNYYNNNNYYYY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 128 1 12583712 sub_18NNYYNNNNYYYY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 32 1 50462744 sub_18NNYYNNNNYYYY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 16777216 1 113246208 sub_18NNYYNNNNYYYY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 4194304 1 11534592 sub_18NNYYNNNNYYYY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 8388608 1 35653632 sub_18NNYYNNNNYYYY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 256 1 2754048 sub_18NNYYNNNNYYYY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 33554432 1 67635219 sub_18NNYYNNNNYYYY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part29 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 10 (.split 11 (.split 17 (.split 18 (pinCover (nat_lit 9490084803763131904268488328831539727236714538053894716820656611177691340261321853627129324949804881783236547466606216075384116697903465591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNYYNNNNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 16 1 396302 sub_18NNYYNNNNYYYY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part31 : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 19 (.split 20 (pinCover (nat_lit 58040160627146173687205838205867319437295942277926863884248131226887127981776190869533899878535301760502321785589839709717114391919492824475248741712944378433184991891178260087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNYYNNNNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 2097152 1 1576451 sub_18NNYYNNNNYYYY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 115318909031700999948557110195900868653828949969481528097209230461204390355874809800334641463382707146615192838900440440378919063812095267604548804931108437172268263606987307895640749228429412215))) (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239593252346638042327861414841328274633970975854767526782944163577621031480382470394422457618284963012672490412362682444453538707989746916234309278112097128087586549595812989047)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 311871847141849717789213355933004963545012893321554263356471475591116289962600427160976050720379375917654365747433533189458694449832280877428393414994867112080840793102106887973517370564635972787974482017123371127)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 57914491452361589478013816606568683358615606885379661724473404500620235208953360512152674021380945338707705156359466912495161856104177824740631358025307777572568191047492109943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115006810238502994561015042830251622483034242404163681928433358411570223782190552148245398247499608185316950755922900802728821212484547840825390112217111172119715060627282051756155993031305135991)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239593252346638042327861414841328274633970975854767526782944163577621031480382457512923979942664454051537268928908302144067810714641480960758785680943626672410882888781901400183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239595184644883632400952054331660885791613976028720827034946933041935868960622553943323388622091119014411930765588419875469969928808535130149424592008320066717278835927231301751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 307926253600500948856297757815113049239593252346638042327861414841328274633970975854767526782944163577621031480382470394422457618284963012672490412362682444453538707989746916234309257829687524435916196017305880695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNNNNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 67108864 1 1838087 sub_18NNYYNNNNYYYY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 308584151838889273467233473781009309604552832999451710755103697712032587936481905303854130262654904192498444925950527759838545336277898808270623384012599545467010143460313067090901734024751196987180171563092019319))) (.split 19 (pinCover (nat_lit 21667177208678903324109950140108438861799655077712045237433219137213479070014876738408231272043711509475516317254637371753507751826241900839322729799688062327)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667177208678903322615254968805919450844640407818540565554288484399280496820024823501492597142625653830502609935990033365822588198172354523461412672958039415)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 114917321603033037538645871640021995446134318280941150569048236807220545475059769420963037518148024057559895991385000318019219429755393157552347096578701870611861090229948692810546368572801877879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49837700521279246181496528528406535494511299629858674591382850871410840946171416638934908128015408794235615703282198070186269201923707470112067209702676570077107194998558885495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 266296336631307436123709789781756662606275065691619701527641323769885723672363577836081453434611507261673633567085063193235196212017640014142164145966229953979924923365534438897863386882888770601097053051754186871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 49839376193535114180698744218071760073721647556678137846401306441218843507265428492734318583325106708105352245569132281873340678541620845085985984697490500071496133302117664375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311871847141849717770891997701769742276746845334344988453848262580471841254313579250137884067506875677126102589198608122792958761979223040635724748849071612784732862602436914422948307684565381253134364394312108151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNNNNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 1048576 1 790023 sub_18NNYYNNNNYYYY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 612521415250998829753567198356420752464802214232659383330685680269059635121014009795862299727174177098569146021918511809195031231959532274646381501215016777155848202905971487312985123061181569008620210054463846577295316932686252407)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672665359008350955959181409414883714282914249305065270891176356130574313435468268118760822370189136227432237514161260217829239))) (.split 19 (pinCover (nat_lit 116913389373250038851184490540969520408752429306314879724973731323352127379389839352968142676566211006012389255000902202889916033955949369416570251168214146485065176425446157634412770670238762871)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672664713584726672847264408540443694594579090656125435077708047600383190151349220759936411911271617734237316145596989668657015))) (.split 19 (pinCover (nat_lit 612521415250998829753566656900913057716791608622999714762616887906062243716695669783657003145603558325618584556419549083746000156388815441430102326678976137857483114207170910807181759205543705275725555286224848549534994281431828855)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672664713574878578554313131916432521287154896275308560334704316961263591773533610831312851732072601461989431623315940404430711)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 618585939049070625515769974081072548344990975555684247569041241570937233437550588481783365704226129154099962742311629631198148517883131160940927663005473675574700272153353388314231727112030005329306864113943937313130180300251400567))) (.split 19 (pinCover (nat_lit 612521415250998829753566656900913057716791608622999714762628738468456431624587445398489709948181769481062777291683165612916169774331811971629609679278809923349074861598372917887791121466013494472734537469205130406622054404550822263)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672664713604581291767258301804186237681006169913623732713976533416141900204859502213896957933664666753690179945762307725920119)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672664713584726672847264408540443694594578969263436599374340731966162408014888793803432717487895907618491539856249083591198583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837712314448435298948639540208802589021086455774615237195004787498639076396671295463618886467560654962603996021976948339214860690121112126323109016841768282319157504497485431))) (.split 19 (pinCover (nat_lit 1412385478052220734376566066563258159055434846171834650584075209003209118658735341973934382934593449820001605642648462253422024766086319140830291451318605203894383550245494561705942828535189468585355979621822733577653612331610591657713134541984500343)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49837714201458440758005230924179353914470711144898269318319826047903131139034181694631706590350753515520938115354492252935007975602779518731581741996577813797958134847407982199)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202744580636130826159554393204912813400555223097308177122546446152575756398758766997679560661405240456752117636965107841588033747647033605210785296280763412032194739555605711098293493172275063)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837712314448435298949478346552075975375277335634427309477918063961809894331759928002094486394101097867106221025458301126122868624865458147943828840828749221054021352544077431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672665359008350955959181409414883714282914249305065270891176356130574313435468268118760822370189136227432237514161260217829239))) (.split 19 (pinCover (nat_lit 612521415250998829753566656900913057716791608622999714762628738468456431624587445398489709948181769481062777291684427708427148034994627631310772137617117608059787905666322579694749759513805693912135844489913202001685025742142835063)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672665359008350955959181409414883714282914249305065270891176356130574313435468268118760822370189136227432237514161260217829239)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672664713584726672847264408540443694594579090656125435077708047600383190151349220759936411911271617734237316145596989668657015)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345568006987513619743703790192129672665358988650253474434764859397364086358710046999717324504111248905087422820233663855651027370165257686629587817322537617271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917940535474151928185032528842799118469078084790988488226088006680217555652105290042429086733548807958277138594768985171560011502141975689995060453517040504313698405617402599781823876117366647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115772779218840323814882802685341089345137392579436475292311884823400956356384224757787646446985287474537953461083550619414764540367607273615774864238596493266717416333810679421377573229772736375))) (.split 19 (pinCover (nat_lit 612521415250998829753566656900913057716791608622999714762628738468456431624587445398489709948181769481062777291684427708427148034994627631310772137617088200036194990967938903442618322866892402956795656936194162208326131624235239799)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345137287832535357873533832423798035654865454973785455317955941891776108014921642275792522325496882626417400032826236870666600868499339285495652084758932948855)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 50208439497500536019756850246677352151550291747270091349701214996722075015511203488658453866547003735748357188202628082140661823278191178245091831762565013728394308020023330423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345137392579436475292311884823400956355738801275408174466344964330056461745130223547672442042197580310368425827110371384331129869778938364904503583554798684023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837712314448435298949478346552075975375277335634427309477918063961809894331759928002094486272921437920258966327350512313544011316495648050467361439010908977470209864006436471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772779218840323814882802685341089345137392579436475292311884823400956356384224757787646446985287474537953461083548538775661057342220756324637989377752254821680455604925595417914931040724518775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYYNNNNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 3 2 921100 sub_18NNYYNNNNYYYY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777234795241633570449127885000161548121596819498259892214446203212570809605815082530915783295445070625376623835512099978822484857733943323497725951201267235461436375395508492151005893288331127))) (.split 19 (pinCover (nat_lit 612545105158558747891179143780425577997919962782610114673231233912249811144842124619001045340221575734988757654118189207526813565800087522997481462595844047218062455919570483469564882752075566570872583658689509655318595218655152503)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121596819498259892214446203212570809605815082530915783295445070625376623835512099978822484857733943323497725951201267235461436375395508492151005893288331127)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963041394272118155185022007265685898969659090509009803190474349087182164815283614412744735814402258629288935675778436116043896725972875087710666492853192756797455036531672695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121596819498259892214446203212570809605795381828431036650889584275180068296254034425255812612852274097485077916746362064118617404425762884224661955608119159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837712314448435298949478346552075975375277335634427309477918063961809894331759928002094486394101097867106221025458301126122868624865458147943828840828749221054021352544077431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121596819498259892214446203212570809605815082530915783295445070625376623835512099978822484857733943323497725951201267235461436375395508492151005893288331127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115772492183370797748874272771049000863223645287515283435696378234774186973566764274032349655482981904853516394251466198187261205209655281339142755633070245467065038612732732541182152231360726903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNNNNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 1 1 921100 sub_18NNYYNNNNYYYY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part37 : AttachEnum :=
  (.split 1 sub_18NNYYNNNNYYYY_part38 sub_18NNYYNNNNYYYY_part39)

private theorem sub_18NNYYNNNNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 1 1 921102 sub_18NNYYNNNNYYYY_part37 = true := by
  unfold sub_18NNYYNNNNYYYY_part37
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part39_ok_lit sub_18NNYYNNNNYYYY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202474141635466304681580862050560280064142552075757333497319941355407524394410997303724309982955171465830296069906516395605331239257540759756087347317042047018320204808981461273581017916049271))) (.split 19 (pinCover (nat_lit 115202474141635466305668958699842202854227902809850752743357189624348990325499708759691738809310095331673019120396324789080413037545240654695563149515880167617856447686192263572967933479960446839)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202474141635466304679375043148650288338751245696079127683211650123234955255613869741258389699431693757240195190586643813848136285362580080734051388191513904792067813320521723165967395235891063)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613545976958937040113504864837471671095238766700922296240471513105266829856298289784605407091994962136728453480969005892466188805098726104738877822468621687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202474141635466304681580862050560280064142552075757333497319941355407524394568759242596592565734372910526967245770272727022253844449212321184961175274106197880949292431312820749688854928230263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837470784538756900792721363857285871662614991462376536603432092594733139468984176561643837649047857762290957226671542231029600592381354513876275214272433164671970021369513591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202474141635466296985116687697822253778856354938870245113432861638742945266993066595984157899478312907591831665926584686311378302834498971041027125722753087014176029516168392166541818740148087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265638819643611487784608977739837720942338136225344436921269711094998680704147858601527757293473216971344571386384455885587148131111610187426274475013407051963030261407508872441935690840787816401284617705409808503)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115206929718036776060245973763464042409527092893727786324364612353577518224951701645441943343658341121048176157709395398973360192684147004027110875828242299307359323994165661881209176773657429879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYYNNNNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 921102 sub_18NNYYNNNNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYYY_part36 : AttachEnum :=
  (.split 0 sub_18NNYYNNNNYYYY_part37 sub_18NNYYNNNNYYYY_part40)

private theorem sub_18NNYYNNNNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 921103 sub_18NNYYNNNNYYYY_part36 = true := by
  unfold sub_18NNYYNNNNYYYY_part36
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part40_ok_lit sub_18NNYYNNNNYYYY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part34 : AttachEnum :=
  (.split 20 sub_18NNYYNNNNYYYY_part35 sub_18NNYYNNNNYYYY_part36)

private theorem sub_18NNYYNNNNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 1969679 sub_18NNYYNNNNYYYY_part34 = true := by
  unfold sub_18NNYYNNNNYYYY_part34
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part36_ok_lit sub_18NNYYNNNNYYYY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part32 : AttachEnum :=
  (.split 26 sub_18NNYYNNNNYYYY_part33 sub_18NNYYNNNNYYYY_part34)

private theorem sub_18NNYYNNNNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 69078543 sub_18NNYYNNNNYYYY_part32 = true := by
  unfold sub_18NNYYNNNNYYYY_part32
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part34_ok_lit sub_18NNYYNNNNYYYY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part30 : AttachEnum :=
  (.split 21 sub_18NNYYNNNNYYYY_part31 sub_18NNYYNNNNYYYY_part32)

private theorem sub_18NNYYNNNNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 71175695 sub_18NNYYNNNNYYYY_part30 = true := by
  unfold sub_18NNYYNNNNYYYY_part30
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part32_ok_lit sub_18NNYYNNNNYYYY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part28 : AttachEnum :=
  (.split 4 sub_18NNYYNNNNYYYY_part29 sub_18NNYYNNNNYYYY_part30)

private theorem sub_18NNYYNNNNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 71175711 sub_18NNYYNNNNYYYY_part28 = true := by
  unfold sub_18NNYYNNNNYYYY_part28
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part30_ok_lit sub_18NNYYNNNNYYYY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part26 : AttachEnum :=
  (.split 25 sub_18NNYYNNNNYYYY_part27 sub_18NNYYNNNNYYYY_part28)

private theorem sub_18NNYYNNNNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 104730143 sub_18NNYYNNNNYYYY_part26 = true := by
  unfold sub_18NNYYNNNNYYYY_part26
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part28_ok_lit sub_18NNYYNNNNYYYY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part24 : AttachEnum :=
  (.split 8 sub_18NNYYNNNNYYYY_part25 sub_18NNYYNNNNYYYY_part26)

private theorem sub_18NNYYNNNNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 104730399 sub_18NNYYNNNNYYYY_part24 = true := by
  unfold sub_18NNYYNNNNYYYY_part24
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part26_ok_lit sub_18NNYYNNNNYYYY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part22 : AttachEnum :=
  (.split 23 sub_18NNYYNNNNYYYY_part23 sub_18NNYYNNNNYYYY_part24)

private theorem sub_18NNYYNNNNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 113119007 sub_18NNYYNNNNYYYY_part22 = true := by
  unfold sub_18NNYYNNNNYYYY_part22
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part24_ok_lit sub_18NNYYNNNNYYYY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part20 : AttachEnum :=
  (.split 22 sub_18NNYYNNNNYYYY_part21 sub_18NNYYNNNNYYYY_part22)

private theorem sub_18NNYYNNNNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 117313311 sub_18NNYYNNNNYYYY_part20 = true := by
  unfold sub_18NNYYNNNNYYYY_part20
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part22_ok_lit sub_18NNYYNNNNYYYY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part18 : AttachEnum :=
  (.split 24 sub_18NNYYNNNNYYYY_part19 sub_18NNYYNNNNYYYY_part20)

private theorem sub_18NNYYNNNNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134090527 sub_18NNYYNNNNYYYY_part18 = true := by
  unfold sub_18NNYYNNNNYYYY_part18
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part20_ok_lit sub_18NNYYNNNNYYYY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part16 : AttachEnum :=
  (.split 5 sub_18NNYYNNNNYYYY_part17 sub_18NNYYNNNNYYYY_part18)

private theorem sub_18NNYYNNNNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134090559 sub_18NNYYNNNNYYYY_part16 = true := by
  unfold sub_18NNYYNNNNYYYY_part16
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part18_ok_lit sub_18NNYYNNNNYYYY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part14 : AttachEnum :=
  (.split 7 sub_18NNYYNNNNYYYY_part15 sub_18NNYYNNNNYYYY_part16)

private theorem sub_18NNYYNNNNYYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134090687 sub_18NNYYNNNNYYYY_part14 = true := by
  unfold sub_18NNYYNNNNYYYY_part14
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part16_ok_lit sub_18NNYYNNNNYYYY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part12 : AttachEnum :=
  (.split 6 sub_18NNYYNNNNYYYY_part13 sub_18NNYYNNNNYYYY_part14)

private theorem sub_18NNYYNNNNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134090751 sub_18NNYYNNNNYYYY_part12 = true := by
  unfold sub_18NNYYNNNNYYYY_part12
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part14_ok_lit sub_18NNYYNNNNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part10 : AttachEnum :=
  (.split 12 sub_18NNYYNNNNYYYY_part11 sub_18NNYYNNNNYYYY_part12)

private theorem sub_18NNYYNNNNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134094847 sub_18NNYYNNNNYYYY_part10 = true := by
  unfold sub_18NNYYNNNNYYYY_part10
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part12_ok_lit sub_18NNYYNNNNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part8 : AttachEnum :=
  (.split 13 sub_18NNYYNNNNYYYY_part9 sub_18NNYYNNNNYYYY_part10)

private theorem sub_18NNYYNNNNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134103039 sub_18NNYYNNNNYYYY_part8 = true := by
  unfold sub_18NNYYNNNNYYYY_part8
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part10_ok_lit sub_18NNYYNNNNYYYY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part6 : AttachEnum :=
  (.split 16 sub_18NNYYNNNNYYYY_part7 sub_18NNYYNNNNYYYY_part8)

private theorem sub_18NNYYNNNNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134168575 sub_18NNYYNNNNYYYY_part6 = true := by
  unfold sub_18NNYYNNNNYYYY_part6
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part8_ok_lit sub_18NNYYNNNNYYYY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part4 : AttachEnum :=
  (.split 15 sub_18NNYYNNNNYYYY_part5 sub_18NNYYNNNNYYYY_part6)

private theorem sub_18NNYYNNNNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134201343 sub_18NNYYNNNNYYYY_part4 = true := by
  unfold sub_18NNYYNNNNYYYY_part4
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part6_ok_lit sub_18NNYYNNNNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYYY_part2 : AttachEnum :=
  (.split 14 sub_18NNYYNNNNYYYY_part3 sub_18NNYYNNNNYYYY_part4)

private theorem sub_18NNYYNNNNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134217727 sub_18NNYYNNNNYYYY_part2 = true := by
  unfold sub_18NNYYNNNNYYYY_part2
  exact joinAttachSplit sub_18NNYYNNNNYYYY_part4_ok_lit sub_18NNYYNNNNYYYY_part3_ok_lit (by rfl)

private theorem sub_18NNYYNNNNYYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYYNNNNYYYY_trie [658447] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658447 8 0 (.pin (.branch (some sub_18NNYYNNNNYYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYYNNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYYNNNNYYYY_trie) [] sub_18NNYYNNNNYYYY_part2))

private theorem sub_18NNYYNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658447 8 0 sub_18NNYYNNNNYYYY = true := sub_18NNYYNNNNYYYY_branch sub_18NNYYNNNNYYYY_part2 sub_18NNYYNNNNYYYY_part2_ok_lit

private noncomputable def sub_18NNYYNNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYYNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658446 7 0 sub_18NNYYNNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYYY : AttachEnum :=
  (.split 0 sub_18NNYYNNNNYYYY sub_18NNYYNNNNYYYN)

private theorem sub_18NNYYNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658446 7 1 sub_18NNYYNNNNYYY = true := by
  unfold sub_18NNYYNNNNYYY
  exact joinPieces sub_18NNYYNNNNYYYN_ok_lit sub_18NNYYNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658444 6 1 sub_18NNYYNNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNYY : AttachEnum :=
  (.split 1 sub_18NNYYNNNNYYY sub_18NNYYNNNNYYN)

private theorem sub_18NNYYNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658444 6 3 sub_18NNYYNNNNYY = true := by
  unfold sub_18NNYYNNNNYY
  exact joinPieces sub_18NNYYNNNNYYN_ok_lit sub_18NNYYNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658440 5 3 sub_18NNYYNNNNYN = true := by decide +kernel

private noncomputable def sub_18NNYYNNNNY : AttachEnum :=
  (.split 2 sub_18NNYYNNNNYY sub_18NNYYNNNNYN)

private theorem sub_18NNYYNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658440 5 7 sub_18NNYYNNNNY = true := by
  unfold sub_18NNYYNNNNY
  exact joinPieces sub_18NNYYNNNNYN_ok_lit sub_18NNYYNNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYYNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 7 sub_18NNYYNNNNN = true := by decide +kernel

private noncomputable def sub_18NNYYNNNN : AttachEnum :=
  (.split 3 sub_18NNYYNNNNY sub_18NNYYNNNNN)

private theorem sub_18NNYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 15 sub_18NNYYNNNN = true := by
  unfold sub_18NNYYNNNN
  exact joinPieces sub_18NNYYNNNNN_ok_lit sub_18NNYYNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNNN : AttachEnum :=
  (.split 4 sub_18NNYYNNNY sub_18NNYYNNNN)

private theorem sub_18NNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 31 sub_18NNYYNNN = true := by
  unfold sub_18NNYYNNN
  exact joinPieces sub_18NNYYNNNN_ok_lit sub_18NNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYNN : AttachEnum :=
  (.split 5 sub_18NNYYNNY sub_18NNYYNNN)

private theorem sub_18NNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 63 sub_18NNYYNN = true := by
  unfold sub_18NNYYNN
  exact joinPieces sub_18NNYYNNN_ok_lit sub_18NNYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYYN : AttachEnum :=
  (.split 8 sub_18NNYYNY sub_18NNYYNN)

private theorem sub_18NNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 319 sub_18NNYYN = true := by
  unfold sub_18NNYYN
  exact joinPieces sub_18NNYYNN_ok_lit sub_18NNYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYY : AttachEnum :=
  (.split 9 sub_18NNYYY sub_18NNYYN)

private theorem sub_18NNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658432 4 831 sub_18NNYY = true := by
  unfold sub_18NNYY
  exact joinPieces sub_18NNYYN_ok_lit sub_18NNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYY : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98079714615433612504973262103605931656669773504291471463)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.split 1 (.split 0 (pinCover (nat_lit 98080100457569283607375234006304212647731837990856753255)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_18NNYNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658240 6 11 sub_18NNYNYYY = true := by decide +kernel

private noncomputable def sub_18NNYNYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12057391295573101680981330836527889010566149177447)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 1496943052057955791912632251443066451904686356168807)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 98079726307447451798858757920001048286113379503926607975)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_18NNYNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658184 6 7 sub_18NNYNYYNY = true := by decide +kernel

private def sub_18NNYNYYNNYYY_trie : Trie := ⟨12144955671343913795079088465351097033480599784893489199325924345540351387846130158841503400633440196643328734327890928018168864976953438795309097967051291115684284371099413054634505248533920303212785789375306218561325405757476598307701759087086716884088302694958732637286211782265344055268936772213723853286097839332666647066524023719723482746845454821311631681726919268011337755640701069698928864819348602834899935801029683548632440210053533500500516228548804527227996560745582374475890420604799347001979128⟩

private noncomputable def sub_18NNYNYYNNYYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 16 1 16777324 sub_18NNYNYYNNYYY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 32 1 8388808 sub_18NNYNYYNNYYY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 8 1 655876 sub_18NNYNYYNNYYY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 64 1 4325760 sub_18NNYNYYNNYYY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 128 1 2687232 sub_18NNYNYYNNYYY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 65536 1 180225 sub_18NNYNYYNNYYY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 16384 1 10530816 sub_18NNYNYYNNYYY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 4096 1 41953792 sub_18NNYNYYNNYYY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 8388608 1 56623104 sub_18NNYNYYNNYYY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 8192 1 21007360 sub_18NNYNYYNNYYY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 32768 1 4325634 sub_18NNYNYYNNYYY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 4194304 1 19922944 sub_18NNYNYYNNYYY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 16777216 1 100665344 sub_18NNYNYYNNYYY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 2097152 1 1573635 sub_18NNYNYYNNYYY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 33554432 1 67898369 sub_18NNYNYYNNYYY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part33 : AttachEnum :=
  (.split 26 (.split 0 (.split 1 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 719125784148190258023089132174441338204855686695621145877432347175320657925683715498763273573280222965531714395681314032910644337994123681100131389850734855357901185620865925886721028808581943167639103944941552386453489583626717559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837683538189197046710776811264983997326027496800916844391583370609776438474221913120814890092165325936404622214298480080236374653447621495136249374220825089542997493345879671))) (.split 19 (pinCover (nat_lit 115203026720540384842972388104660242988227640051987633536583501497880896983344265135413407650494089189272933034612469657687351451971684698075981269415231949114915975884819048295588236584027359095)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709233557518563079821649552813507827393933720209136625044232818974886228525698700644029462405574946424799659927077721441756053963022788652014770579593884719056759)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 114917874181937956083896964017896121635396100115958613343412935799716556439451564172857642132854252062433517539730178393278245836844182610779815780649956763444873272845423197224478233533711845239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606905932677015562484036613338115330898128728588422520764207964436922125313703494572398365184125450238337825278985958108275023039998199424288631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384390221069788347028923135474180558244588051702324763611027484496724010377165237561021659725633196384447445941960109641250022337903216187941259044419276938612767020412804552692159054438377767766135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 49837683538189197046710785032165025358868817499491332161433211427759050333216163388009480716876186794911927671228763463995980199393962998509330020438533070634427170452868892279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 18 (.split 19 (pinCover (nat_lit 57788882720145516639388661806389371753550220101462699627544061151564757039790137710757764317626682158658818716904020421622673450284348061895107764361119467394976997163071112823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYNYYNNYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 1048576 1 67897095 sub_18NNYNYYNNYYY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49887798014712483737936221571771876555461082580903791062439383466212578388666376592519106271498043450961041581077874787779270583493250608296577430425898952203507066215555204727))) (.split 19 (pinCover (nat_lit 135279260537995362674474420815446166770638144949426441687374849040790781370526643187247511750167515472791651565418786290625357852405252494664804414556462469597799546880294264887374052308139116407)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 719267921424740144471549051286854169313999388186567652061138494175748415546411273026277372527514060088756699864115613563352343586648069100932801562337409859602988582620380940277283989424212222310004832074141546321821487887849425271)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115033430297289580486488089392840496809841360790684582826493791319519991652714877034190410209981285539336736591784909146180707168460692291677579167300283878448662518569332432163840057460199589751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483742013018440213101629820585970765707209544132359090960743129162744270822301296563984764005532056684572749992171940255247837153468895285526608331390336915015287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960154153537961248267453063395578632705817882018219393458885861013428135331471409223808152777088352131027625061713527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49887798014712483737936221571771876555461446355167659713348960154153537961248267453063395578632705817882018219393458885861013428135331471409223808152777088352131027625061713527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49841197336822453729806724947014217597387096090536674750890651324321715675186669446977154342395709221412067210971364971046178213655034284376980293997098917677089426106112607863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYYNNYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 67108864 1 921091 sub_18NNYNYYNNYYY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part38 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 116913941952154957395940902983088253521620213445432882818055758054253315949853334404103745981614557201910075711217918357825125504899478922045930523596830230944591333139276721386990521210245220215)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265640093803816433172945098893446848839276633725458817098106540143178732663126219080854433215622275754239924705888697149774734659514995217114878711730423915896584073196867995293654088767798476107809024118305130615))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682823335950615076202056748667311624726188905301129469540049207404891736582358804823368335260339651801123734558760674007938367109985208695)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115203026720540384850923398002700754147833935082933617844611024897216852483708302141646273990294421694079254941944429604154804211907788260272375162983706668215530641085410350792634163607363979127))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682761134571864593371693406572603704316438059705558191136586085606511528169374450437789980994379036182185606067193262340579147616449726839)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953774574082042011390807291903040166247287298078044548478715219183563838916796440154139360403719260279)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265640093803816433152909300293438755560706028442010717103491650860206280162395053880090344149902512926141405434546478704315994701757249559661873146017549842525052109034806620927103254696006985734688161541751638135))) (.split 19 (pinCover (nat_lit 265640093803816433172945682066164685112998678748971973937591974080784204082668771153859193741673948114063311163405428734333866615449782385864761325108745868033243610837307854573448501413962345281627793857092520055)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433152909309738466505073969056776949198648584913733455368669410343826099711557997709471656336124164120318900149031577869475795342158410440841472484189794729460648085573190968480570228556976309733495)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433152909309738466505073969056776949198644600267516226877380692346797074098675605888130187722046770710776475067321494045080243016319862795306060818596919625290513383520764918102295730269956218620023)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265640093803816433172945098893446848839276633725458817098106540143178732663126219441301493451328207499433768644489578596511554458371153723516004700771782638327911902929981393911282094611045271676996620192335857783))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272149024415993158843976404401726831199393427089165519711815077883835525244506526745561772187916960856794290094548715895)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583691888675324407953838786279717266352313259833598729140919833431686889526712916916390926268929268953422839638685976695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433152909309738466505073969056776949198648584913733455368669410298044465474288136611957733409710967514176979625847724817042186760812272057247189796849689305151474555152222421048577122434722606680183)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201021195393468881698650465512784062367358876661246338023064972425467140137269079933980002715503606104127223545620039134895492899695242234851003404542522170214007))) (.split 19 (pinCover (nat_lit 116913941952154957395940902983088253521620260984718454426916910301470675687783795526947679311143870483909666181582911748565011195033303101459095428293125285500544597011401556424815685456689104759)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445719084702370875696006892499031287543891149798971478691960850464640513307477142263235959)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201021195490850541565354996691020168291401870774940868056209754170933823009294385766319749261151782451164764468457495134845145911635214831905576738274012880832119)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433152909309738466505073969056776949198648584913733455368669410298044465474288136622111253317009398306766782396347459259403391883270255014282685529789123931873644264416266933009488449751690162800759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758193405614108971974171183482315417122465900126170165667379676356783647661166668899829841914757842295)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265639441821234384408554850377932627097864822588883475296181397988032353703138524371398414016002795944207727442917447139381900032085417949491808838817561968521733491891009802889412114549734165616273898805342570615))) (.split 19 (pinCover (nat_lit 621619635592028768765869149988714559719717630383940852715926089463593349432098131204899010961682810472783761948045635450175031572136267718047321273972866780766938866785254281627960269254350928731758899187952352811127891570723916151)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191498579357410869947407957774063069136436306389985562966545143993047030625144997751)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798201953267448335398323227826541358778423808567678354300090972336556487428986524191265094963986981501342485216888288164487870819432204407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384388518504292898535383248245543261125157008336346350307433203891608629618042330602279494501779784000099690767597439954128761254099726773846442812060044002978231390293775882646636745929296917891191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202743968167632859324993451157641703183889081687143366424944937558783822957511764334511689930231325872281880191502313596191379087996665474059903672876911469468416148934514579770288932535207799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667227957409185524440933130853136344971610439422288957112298722161156590019480153492560044402586501059908032124947529894495235547910100014313307544184620407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYNYYNNYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 3 2 921348 sub_18NNYNYYNNYYY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part39 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265640093803816433172945098893446848839276633725458817098106540143178732663126219080854433215622275754239924705888697149774734659514995217114878711730423915896584073196867995293654088767798476107809024118305130615))) (.split 19 (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460689036747894089682806561298965645272149024415993158843976404401726831199393427089165519711815077883835525244506526745561772187916960856794290094548715895)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218483151761388431964805567092252732120445986347420302704444107072687583943802292087)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433172945655823500596788585635680068679754610412861338256519603318176509543334583698858099911546190891497193855455378270891691915226778644575111488991800204325115194064947150193869658348931453094007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265640093803816433152909309738466505073969056776949198648584913733455368669410298044465474288136622111253317009398375641951995403775691012880747102006173749691795096952329520609484775978169421405892418561030817911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486886000168941105394274792249566656886591426903155886833477659410842251192502135)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881774652040077869584696385699051638650068758197809001445718963309826777895627391136109557159569706798636226965062319959420361346131375982052727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115211407389778586994312772738347857111721563783903802716553917760465772861920051922456162293240174920386820792211162363451057057489311176407603271628669277004557833926251270167479101560796546935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYYNNYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 1 1 921348 sub_18NNYNYYNNYYY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part37 : AttachEnum :=
  (.split 1 sub_18NNYNYYNNYYY_part38 sub_18NNYNYYNNYYY_part39)

private theorem sub_18NNYNYYNNYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 1 1 921350 sub_18NNYNYYNNYYY_part37 = true := by
  unfold sub_18NNYNYYNNYYY_part37
  exact joinAttachSplit sub_18NNYNYYNNYYY_part39_ok_lit sub_18NNYNYYNNYYY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 265650367663513410780986099898673535869420598645097390894565714533924830303066915519370239431249566365799950431962289108256690313905162756058934060459436619878235514249966822533698445030092405671888576939766122615))) (.split 19 (pinCover (nat_lit 621644828869067633140493498562496471691325933273371807668837726148430415059687100745297915385709433785066434173766392148459182829788047528817858481607899049529809018977479547089664362795526811687971518120812423525012454155358308727)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659873573379309027685819058924172360870493433030493943158663020122379146407072827255)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410780986943864196809884738006032207485813401900365129889818469665597249987914830988895659966996533397764063194012224656631354366615829910741411483707220409720754337776125466414373929308150327478391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265650367663513410760950597779162718170123359427333594777019596563146083564264411426529073154754236622396187900629589285138362625203751038981374013466502194268380264513346443533103994427677615016444515267002304631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877307618089536826407766624169195406934038109976796341052390709102404714463037303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21668119138002185249065067634170994815001445997635482140530139611794391384567075629407108026050640744061562536590512240843243263181407819864615164880796452215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202469790486636901614654561090619020989422977319436006390530038692367699485251578821017115178326331173264804186034329179540540969310419123900047608346519455411918913942870232437105764330964855)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915500624388565230248559893751714679143655502728549914545949330907411924027398701331072670087074360547994076553604637246991808391798130551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYYNNYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 921350 sub_18NNYNYYNNYYY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYYY_part36 : AttachEnum :=
  (.split 0 sub_18NNYNYYNNYYY_part37 sub_18NNYNYYNNYYY_part40)

private theorem sub_18NNYNYYNNYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 921351 sub_18NNYNYYNNYYY_part36 = true := by
  unfold sub_18NNYNYYNNYYY_part36
  exact joinAttachSplit sub_18NNYNYYNNYYY_part40_ok_lit sub_18NNYNYYNNYYY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part34 : AttachEnum :=
  (.split 26 sub_18NNYNYYNNYYY_part35 sub_18NNYNYYNNYYY_part36)

private theorem sub_18NNYNYYNNYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 68030215 sub_18NNYNYYNNYYY_part34 = true := by
  unfold sub_18NNYNYYNNYYY_part34
  exact joinAttachSplit sub_18NNYNYYNNYYY_part36_ok_lit sub_18NNYNYYNNYYY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part32 : AttachEnum :=
  (.split 20 sub_18NNYNYYNNYYY_part33 sub_18NNYNYYNNYYY_part34)

private theorem sub_18NNYNYYNNYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 69078791 sub_18NNYNYYNNYYY_part32 = true := by
  unfold sub_18NNYNYYNNYYY_part32
  exact joinAttachSplit sub_18NNYNYYNNYYY_part34_ok_lit sub_18NNYNYYNNYYY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part30 : AttachEnum :=
  (.split 25 sub_18NNYNYYNNYYY_part31 sub_18NNYNYYNNYYY_part32)

private theorem sub_18NNYNYYNNYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 102633223 sub_18NNYNYYNNYYY_part30 = true := by
  unfold sub_18NNYNYYNNYYY_part30
  exact joinAttachSplit sub_18NNYNYYNNYYY_part32_ok_lit sub_18NNYNYYNNYYY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part28 : AttachEnum :=
  (.split 21 sub_18NNYNYYNNYYY_part29 sub_18NNYNYYNNYYY_part30)

private theorem sub_18NNYNYYNNYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 104730375 sub_18NNYNYYNNYYY_part28 = true := by
  unfold sub_18NNYNYYNNYYY_part28
  exact joinAttachSplit sub_18NNYNYYNNYYY_part30_ok_lit sub_18NNYNYYNNYYY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part26 : AttachEnum :=
  (.split 24 sub_18NNYNYYNNYYY_part27 sub_18NNYNYYNNYYY_part28)

private theorem sub_18NNYNYYNNYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 121507591 sub_18NNYNYYNNYYY_part26 = true := by
  unfold sub_18NNYNYYNNYYY_part26
  exact joinAttachSplit sub_18NNYNYYNNYYY_part28_ok_lit sub_18NNYNYYNNYYY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part24 : AttachEnum :=
  (.split 22 sub_18NNYNYYNNYYY_part25 sub_18NNYNYYNNYYY_part26)

private theorem sub_18NNYNYYNNYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 125701895 sub_18NNYNYYNNYYY_part24 = true := by
  unfold sub_18NNYNYYNNYYY_part24
  exact joinAttachSplit sub_18NNYNYYNNYYY_part26_ok_lit sub_18NNYNYYNNYYY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part22 : AttachEnum :=
  (.split 15 sub_18NNYNYYNNYYY_part23 sub_18NNYNYYNNYYY_part24)

private theorem sub_18NNYNYYNNYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 125734663 sub_18NNYNYYNNYYY_part22 = true := by
  unfold sub_18NNYNYYNNYYY_part22
  exact joinAttachSplit sub_18NNYNYYNNYYY_part24_ok_lit sub_18NNYNYYNNYYY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part20 : AttachEnum :=
  (.split 13 sub_18NNYNYYNNYYY_part21 sub_18NNYNYYNNYYY_part22)

private theorem sub_18NNYNYYNNYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 125742855 sub_18NNYNYYNNYYY_part20 = true := by
  unfold sub_18NNYNYYNNYYY_part20
  exact joinAttachSplit sub_18NNYNYYNNYYY_part22_ok_lit sub_18NNYNYYNNYYY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part18 : AttachEnum :=
  (.split 23 sub_18NNYNYYNNYYY_part19 sub_18NNYNYYNNYYY_part20)

private theorem sub_18NNYNYYNNYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134131463 sub_18NNYNYYNNYYY_part18 = true := by
  unfold sub_18NNYNYYNNYYY_part18
  exact joinAttachSplit sub_18NNYNYYNNYYY_part20_ok_lit sub_18NNYNYYNNYYY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part16 : AttachEnum :=
  (.split 12 sub_18NNYNYYNNYYY_part17 sub_18NNYNYYNNYYY_part18)

private theorem sub_18NNYNYYNNYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134135559 sub_18NNYNYYNNYYY_part16 = true := by
  unfold sub_18NNYNYYNNYYY_part16
  exact joinAttachSplit sub_18NNYNYYNNYYY_part18_ok_lit sub_18NNYNYYNNYYY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part14 : AttachEnum :=
  (.split 14 sub_18NNYNYYNNYYY_part15 sub_18NNYNYYNNYYY_part16)

private theorem sub_18NNYNYYNNYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134151943 sub_18NNYNYYNNYYY_part14 = true := by
  unfold sub_18NNYNYYNNYYY_part14
  exact joinAttachSplit sub_18NNYNYYNNYYY_part16_ok_lit sub_18NNYNYYNNYYY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part12 : AttachEnum :=
  (.split 16 sub_18NNYNYYNNYYY_part13 sub_18NNYNYYNNYYY_part14)

private theorem sub_18NNYNYYNNYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217479 sub_18NNYNYYNNYYY_part12 = true := by
  unfold sub_18NNYNYYNNYYY_part12
  exact joinAttachSplit sub_18NNYNYYNNYYY_part14_ok_lit sub_18NNYNYYNNYYY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part10 : AttachEnum :=
  (.split 7 sub_18NNYNYYNNYYY_part11 sub_18NNYNYYNNYYY_part12)

private theorem sub_18NNYNYYNNYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217607 sub_18NNYNYYNNYYY_part10 = true := by
  unfold sub_18NNYNYYNNYYY_part10
  exact joinAttachSplit sub_18NNYNYYNNYYY_part12_ok_lit sub_18NNYNYYNNYYY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part8 : AttachEnum :=
  (.split 6 sub_18NNYNYYNNYYY_part9 sub_18NNYNYYNNYYY_part10)

private theorem sub_18NNYNYYNNYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217671 sub_18NNYNYYNNYYY_part8 = true := by
  unfold sub_18NNYNYYNNYYY_part8
  exact joinAttachSplit sub_18NNYNYYNNYYY_part10_ok_lit sub_18NNYNYYNNYYY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part6 : AttachEnum :=
  (.split 3 sub_18NNYNYYNNYYY_part7 sub_18NNYNYYNNYYY_part8)

private theorem sub_18NNYNYYNNYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217679 sub_18NNYNYYNNYYY_part6 = true := by
  unfold sub_18NNYNYYNNYYY_part6
  exact joinAttachSplit sub_18NNYNYYNNYYY_part8_ok_lit sub_18NNYNYYNNYYY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part4 : AttachEnum :=
  (.split 5 sub_18NNYNYYNNYYY_part5 sub_18NNYNYYNNYYY_part6)

private theorem sub_18NNYNYYNNYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217711 sub_18NNYNYYNNYYY_part4 = true := by
  unfold sub_18NNYNYYNNYYY_part4
  exact joinAttachSplit sub_18NNYNYYNNYYY_part6_ok_lit sub_18NNYNYYNNYYY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYYY_part2 : AttachEnum :=
  (.split 4 sub_18NNYNYYNNYYY_part3 sub_18NNYNYYNNYYY_part4)

private theorem sub_18NNYNYYNNYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217727 sub_18NNYNYYNNYYY_part2 = true := by
  unfold sub_18NNYNYYNNYYY_part2
  exact joinAttachSplit sub_18NNYNYYNNYYY_part4_ok_lit sub_18NNYNYYNNYYY_part3_ok_lit (by rfl)

private theorem sub_18NNYNYYNNYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYYNNYYY_trie [658183] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658183 8 0 (.pin (.branch (some sub_18NNYNYYNNYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYNYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYNYYNNYYY_trie) [] sub_18NNYNYYNNYYY_part2))

private theorem sub_18NNYNYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658183 8 0 sub_18NNYNYYNNYYY = true := sub_18NNYNYYNNYYY_branch sub_18NNYNYYNNYYY_part2 sub_18NNYNYYNNYYY_part2_ok_lit

private noncomputable def sub_18NNYNYYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYNYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658182 7 0 sub_18NNYNYYNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNYY : AttachEnum :=
  (.split 0 sub_18NNYNYYNNYYY sub_18NNYNYYNNYYN)

private theorem sub_18NNYNYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658182 7 1 sub_18NNYNYYNNYY = true := by
  unfold sub_18NNYNYYNNYY
  exact joinPieces sub_18NNYNYYNNYYN_ok_lit sub_18NNYNYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658180 6 1 sub_18NNYNYYNNYN = true := by decide +kernel

private noncomputable def sub_18NNYNYYNNY : AttachEnum :=
  (.split 1 sub_18NNYNYYNNYY sub_18NNYNYYNNYN)

private theorem sub_18NNYNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658180 6 3 sub_18NNYNYYNNY = true := by
  unfold sub_18NNYNYYNNY
  exact joinPieces sub_18NNYNYYNNYN_ok_lit sub_18NNYNYYNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658176 5 3 sub_18NNYNYYNNN = true := by decide +kernel

private noncomputable def sub_18NNYNYYNN : AttachEnum :=
  (.split 2 sub_18NNYNYYNNY sub_18NNYNYYNNN)

private theorem sub_18NNYNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658176 5 7 sub_18NNYNYYNN = true := by
  unfold sub_18NNYNYYNN
  exact joinPieces sub_18NNYNYYNNN_ok_lit sub_18NNYNYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYYN : AttachEnum :=
  (.split 3 sub_18NNYNYYNY sub_18NNYNYYNN)

private theorem sub_18NNYNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658176 5 15 sub_18NNYNYYN = true := by
  unfold sub_18NNYNYYN
  exact joinPieces sub_18NNYNYYNN_ok_lit sub_18NNYNYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYY : AttachEnum :=
  (.split 6 sub_18NNYNYYY sub_18NNYNYYN)

private theorem sub_18NNYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 658176 5 79 sub_18NNYNYY = true := by
  unfold sub_18NNYNYY
  exact joinPieces sub_18NNYNYYN_ok_lit sub_18NNYNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98079714615612018466102638883831314694743028435176849511)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv)))

private theorem sub_18NNYNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657984 5 27 sub_18NNYNYNY = true := by decide +kernel

private noncomputable def sub_18NNYNYNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYNYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657936 5 14 sub_18NNYNYNNY = true := by decide +kernel

private def sub_18NNYNYNNNYYYY_trie : Trie := ⟨12252875852810516650412417127732712705427218822702009110770791588028071977227871008170214481199101498113567966756799736057473460846710245856879235066937576854079363995394251941657517492839746797238704735347080235190440815181888639948663216050928580203672344066258670677726626495267052372566027234734760990423468398928168242806001179096770807921800296006156772106549857895479490081986617024035181187920441577090864673202556619371697423589372450433774081819705958658882770739762514425023445441402817979938370032⟩

private noncomputable def sub_18NNYNYNNNYYYY_part3 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part3_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 16 1 33685608 sub_18NNYNYNNNYYYY_part3 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part5 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part5_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 32 1 16842956 sub_18NNYNYNNNYYYY_part5 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part7 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part7_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 64 1 8552832 sub_18NNYNYNNNYYYY_part7 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part9 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part9_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 128 1 4276992 sub_18NNYNYNNNYYYY_part9 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part11 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part11_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 65536 1 180736 sub_18NNYNYNNNYYYY_part11 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part13 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part13_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 256 1 2785792 sub_18NNYNYNNNYYYY_part13 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part15 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part15_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 32768 1 4349952 sub_18NNYNYNNNYYYY_part15 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part17 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part17_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 16384 1 10498048 sub_18NNYNYNNNYYYY_part17 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part19 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part19_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 8192 1 22026240 sub_18NNYNYNNNYYYY_part19 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part21 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part21_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 4096 1 44566528 sub_18NNYNYNNNYYYY_part21 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part23 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part23_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 8388608 1 56623104 sub_18NNYNYNNNYYYY_part23 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part25 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part25_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 16777216 1 104859648 sub_18NNYNYNNNYYYY_part25 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part27 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part27_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 4194304 1 3148288 sub_18NNYNYNNNYYYY_part27 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part29 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part29_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 2097152 1 1574403 sub_18NNYNYNNNYYYY_part29 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part31 : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYYY_part31_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 33554432 1 67635211 sub_18NNYNYNNNYYYY_part31 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part33 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (pinCover (nat_lit 265906548221489223548644675291754624659294586875432600042139704933343456614548654634905981538433219579452891488324660446567913749443518715283640385707346919395147645728536440092005468597281620717926408981227571319))) (.split 20 (pinCover (nat_lit 115006810238502994561633365089510935646398912267785221959056723197731927857179065389686334488742401235063168692912300094172610465901697377052232729544443802089439247024253092084922339388889040759)) (.done 7 .triv))) (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173754461821565507387745082135894567963334077339782935495166009157226179904035704037592103730050045582431448340725218013681740268910123143071095)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 25438173132157062613666913118888121214008859637639440784788619927257673448851774930481972117954453252560188769923946274195597511514871414661761508982533719415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 58656433683951979662485631250256628549966377304138962706047280454837417536604492892443137684395596070221926399050588868145671871642337170103197179029079690692877358491667334775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 21630376918632173752833702501455626434449870326248428149694032379500713345381031364646157343066607636576024774619653323219353387907297538249454414935663641975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717788896943983043734198065016952863525044458780633768514177645768387315409438812538487)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 49876253404485240417436978496160973625737560946680220529976973003822895150134329606038815717789140139451960774333122856517861211051287100244289307221046927815848609607460390519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYNNNYYYY_part33_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 67108864 1 1838087 sub_18NNYNYNNNYYYY_part33 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part35 : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 133827043127328207337154526097252340086224697830011836082065695933557295937040246034814945577755893391327141302673129716418932139620899185928318623243978652033794209909214922678200251116681561975))) (.split 19 (pinCover (nat_lit 49961226144144350257221429868430514198128341334830692450363259454633071233333713932386967715870226527776031026517861581787759808330383989306419733812111397467063397546663806583)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667227970208354579241060465893494894203151212409723144653663929686203715838454906840508309029032063607354796632516627001528272777197226730747201139097404791)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 311871095142441277798534220849704762919729013998853893060323222767320145325242584837969569552282856637748835651705078004660217300130118631174176707477832658587308229094089029328867641882281336606689478660905437303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 115487896574822116947926967032206067527654844230094735228248114320471024279778965110429387622997429718968973078837706384019475220921894308480298296736607161783186622212460236436080780659251152759)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614798220238252718400830919792537041852048750750628600570114663573277497268025701703366790743248985322611632556104682780815920028938823804059421054753507191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252527555547312920816638314631589218614798220238252718400830919792537041852048750750628600570114663573277497389383045063019843960306036102614657274076746092640819502214760249904161221311137655)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 135252853683304248293700274399513411945743786522742836536430918815129068588605500849758723718025887010310325565898918013773341133189013729387640503761221406781201073381719157732692394019621373815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYNNNYYYY_part35_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 1048576 1 790023 sub_18NNYNYNNNYYYY_part35 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part38 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 265640103836882543482609108690192307711872134529606215244797932722007358228451826859897184737658981421802585177448215622364793697940861089903466695380538309749905991745998115228063998893818449500993458119921109111)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819318621111352044183652595824331941959873039210271325107866759130003790249213364087))) (.split 19 (pinCover (nat_lit 116913937600668979219363650298147526005776252131018762278391223772380924985929689433736407611062485997272193713664330420807232919400844703276008917786201103810028492019810812430196985287118161783)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400227915121400403524518902507545097055828798166017818288563414429079452889732677926123492261187906551362387593401846788992140782270152270804141296838963693431))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861101346440228255385383767668026867576396376677660835091686793272728890660468083963776474682000080715596888656316573634164330443566039643586742135239906355735546997945403767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164013947018858227504559574336065808419583483710831839285840989267190946442646284427745312602841421108895049365462255479)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 21881806882459885877469950885347143213057141443457479197437104247553306822063808868083122190160280384337003806372559384528150572818523289487212157109078656375))) (.split 19 (pinCover (nat_lit 116343667337494128587771888531020905580684753474600448897139392131157825532190148357998268477027329898070050374729943536510014284193103658934851701530801319518409840464715521885594668317852829559)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21881806882459885877470314659611011863321313423815583905187798854222244126257256531846606337310522483130222838732366607736810220127364065583625273938250106231)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206480251256739003608051878946998991358830121760434185920315357607865743507540653028024330215391340846047906519491279228415702730794463155842203162471009499547255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228643235249045449903739749957980671842363390462119193448041473542290665428569267238707217978426259031681488160199566958166011590144716914545815940640081783))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206480251244246528982263793793983363746309467887229783672800738713366667070004091659578223308777501086560726287203536437860507979997526418676632150226119650510455)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781102559982397270556346259628270659325578342300540513566240621620498517045233407507203210485128300407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 11031714789743128257414639673111268308162211786672854599831614064599599024873063841214599007200526570679647166439866991936147732046391870583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773049113424545698183516255568541918314889396446741847394357971124709366312542871509404271052162402486069314592073460354269999163377492844938883810461648056021493015403454158047845393012688759))) (.split 19 (pinCover (nat_lit 612522850256747863582038426608876570945212873327966120553939037713156818314899346228105460403489085002623035474413917374601523380039986493173591736506024931461693706529020969479250040791587603246251216397162941349540988973646612855)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061260760482320663305762845002427362629759852528865218128800723592700925926451513207)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313592815912509004891831642320851662011717902611820646507194997232653879143243582401028118406300610307528671332361655902340983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881752897088219715318067801459058715046324933497195044161399025889963964872455178062386313293253425413506365217309355314522922507029316503196175183949923703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643118932368590648694906701618333570716502061103430863979603663360732874243911254384719619831021766519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819318621111352044183652595824331941959873039210271325107866759130003790249213364087))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620108408655528256276495858569604059568474132245173990602819849427803426033358604663)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772613240421388311325010299988852881099933732398383429137606863914785894685275654007)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613964300585574843016480108865568762052574907987924511619113668993417330414726481783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881806882459885877470314659611011863966718131398438770018995108097596129198471235004098828475864482418746651014640247640796950545401425635836118518585165175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406259181557401218735749516089856382449777543230251085252717394706804588589845907319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773049113424545698183516255568541918314939352415223193574113833124313593461336133288003748643195291681700053061260760482320663305762845002427362629759852528865218128800723592700925926451513207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNYNYNNNYYYY_part38_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 3 2 921100 sub_18NNYNYNNNYYYY_part38 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part39 : AttachEnum :=
  (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115773336148894071764192046169860630400228636688367933704009887972174375905290677635394071966753259789445170854819318621111352044183652595824331941959873039210271325107866759130003790249213364087))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227872951908834416163277159382500733670154607532121853570356565417953876769266280273844446285620141550917901680115468242521732330751828028279997031338928259807885578458656409975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772613240421388311325010299988852881099933732398383429137606863914785894685275654007)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164023795113151178781183585509373232613964300585574843016480108865568762052574907987924511619113668993417330414726481783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21881806882459885877470314659611011863966718131398438770018995108097596129198471235004098828475864482418746651014640247640796950545401425635836118518585165175)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095781981666215952163406259181557401218735749516089856382449777543230251085252717394706804588589845907319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777234795241633570449127885000161548121646775466741238393860654608891740807485300962761440382035840463781400357398982241285910484001843698411164034309873623647997783187528499463481359150942071)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606809447419396263095782058025529061567772613240421388311325010299988852881099933732398383429137606863914785894685275654007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYNNNYYYY_part39_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 1 1 921100 sub_18NNYNYNNNYYYY_part39 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part37 : AttachEnum :=
  (.split 1 sub_18NNYNYNNNYYYY_part38 sub_18NNYNYNNNYYYY_part39)

private theorem sub_18NNYNYNNNYYYY_part37_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 1 1 921102 sub_18NNYNYNNNYYYY_part37 = true := by
  unfold sub_18NNYNYNNNYYYY_part37
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part39_ok_lit sub_18NNYNYNNNYYYY_part38_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part40 : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115777791725295381519758371369519702602782171729419937778427133801546918946950112303253531324371231632983169674041003804137768997949530900383951263902949738612017750097252416951401441473140426615))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138475447352627795683531733856110951643416292896651296482433099541958778014625070568437738233068487653372159516005468354519292587082333771402750659464474267595163001243902675319)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358820275129319619826613668998915138783016238811474676376774940169422739318346155895)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410830526688107780667213772420466942200171335293506151518083477875631019735657414401015758858281745248054175047796983671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21882644883242189351883342215912421982582494780108483786960824664606935646075903117123066527161568534576526776171025590060167119127384635099459800528311092599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668011853127045872992466216265332527237352885099918640132860049643342332491885470961441433222916409207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777508972922629528159727145564042726827985614442657843020691807283378036931376361912256301688358332017622828269870981893267949125108025281875349502228920193138060443219378904967387052301682551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194751056254150971219697668088212440155277358820275129319619826613668998915138783016238811474676376774940169422739318346155895)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 3 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115782247301696691275324696569178774805335921099238331421303615775812259983985973381787166247078931123454983809866733311926102008456048010603798239130845532183925837666826131391861407682622719863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNYNYNNNYYYY_part40_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 921102 sub_18NNYNYNNNYYYY_part40 = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYYY_part36 : AttachEnum :=
  (.split 0 sub_18NNYNYNNNYYYY_part37 sub_18NNYNYNNNYYYY_part40)

private theorem sub_18NNYNYNNNYYYY_part36_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 921103 sub_18NNYNYNNNYYYY_part36 = true := by
  unfold sub_18NNYNYNNNYYYY_part36
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part40_ok_lit sub_18NNYNYNNNYYYY_part37_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part34 : AttachEnum :=
  (.split 20 sub_18NNYNYNNNYYYY_part35 sub_18NNYNYNNNYYYY_part36)

private theorem sub_18NNYNYNNNYYYY_part34_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 1969679 sub_18NNYNYNNNYYYY_part34 = true := by
  unfold sub_18NNYNYNNNYYYY_part34
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part36_ok_lit sub_18NNYNYNNNYYYY_part35_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part32 : AttachEnum :=
  (.split 26 sub_18NNYNYNNNYYYY_part33 sub_18NNYNYNNNYYYY_part34)

private theorem sub_18NNYNYNNNYYYY_part32_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 69078543 sub_18NNYNYNNNYYYY_part32 = true := by
  unfold sub_18NNYNYNNNYYYY_part32
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part34_ok_lit sub_18NNYNYNNNYYYY_part33_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part30 : AttachEnum :=
  (.split 25 sub_18NNYNYNNNYYYY_part31 sub_18NNYNYNNNYYYY_part32)

private theorem sub_18NNYNYNNNYYYY_part30_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 102632975 sub_18NNYNYNNNYYYY_part30 = true := by
  unfold sub_18NNYNYNNNYYYY_part30
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part32_ok_lit sub_18NNYNYNNNYYYY_part31_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part28 : AttachEnum :=
  (.split 21 sub_18NNYNYNNNYYYY_part29 sub_18NNYNYNNNYYYY_part30)

private theorem sub_18NNYNYNNNYYYY_part28_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 104730127 sub_18NNYNYNNNYYYY_part28 = true := by
  unfold sub_18NNYNYNNNYYYY_part28
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part30_ok_lit sub_18NNYNYNNNYYYY_part29_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part26 : AttachEnum :=
  (.split 22 sub_18NNYNYNNNYYYY_part27 sub_18NNYNYNNNYYYY_part28)

private theorem sub_18NNYNYNNNYYYY_part26_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 108924431 sub_18NNYNYNNNYYYY_part26 = true := by
  unfold sub_18NNYNYNNNYYYY_part26
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part28_ok_lit sub_18NNYNYNNNYYYY_part27_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part24 : AttachEnum :=
  (.split 24 sub_18NNYNYNNNYYYY_part25 sub_18NNYNYNNNYYYY_part26)

private theorem sub_18NNYNYNNNYYYY_part24_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 125701647 sub_18NNYNYNNNYYYY_part24 = true := by
  unfold sub_18NNYNYNNNYYYY_part24
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part26_ok_lit sub_18NNYNYNNNYYYY_part25_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part22 : AttachEnum :=
  (.split 23 sub_18NNYNYNNNYYYY_part23 sub_18NNYNYNNNYYYY_part24)

private theorem sub_18NNYNYNNNYYYY_part22_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134090255 sub_18NNYNYNNNYYYY_part22 = true := by
  unfold sub_18NNYNYNNNYYYY_part22
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part24_ok_lit sub_18NNYNYNNNYYYY_part23_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part20 : AttachEnum :=
  (.split 12 sub_18NNYNYNNNYYYY_part21 sub_18NNYNYNNNYYYY_part22)

private theorem sub_18NNYNYNNNYYYY_part20_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134094351 sub_18NNYNYNNNYYYY_part20 = true := by
  unfold sub_18NNYNYNNNYYYY_part20
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part22_ok_lit sub_18NNYNYNNNYYYY_part21_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part18 : AttachEnum :=
  (.split 13 sub_18NNYNYNNNYYYY_part19 sub_18NNYNYNNNYYYY_part20)

private theorem sub_18NNYNYNNNYYYY_part18_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134102543 sub_18NNYNYNNNYYYY_part18 = true := by
  unfold sub_18NNYNYNNNYYYY_part18
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part20_ok_lit sub_18NNYNYNNNYYYY_part19_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part16 : AttachEnum :=
  (.split 14 sub_18NNYNYNNNYYYY_part17 sub_18NNYNYNNNYYYY_part18)

private theorem sub_18NNYNYNNNYYYY_part16_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134118927 sub_18NNYNYNNNYYYY_part16 = true := by
  unfold sub_18NNYNYNNNYYYY_part16
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part18_ok_lit sub_18NNYNYNNNYYYY_part17_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part14 : AttachEnum :=
  (.split 15 sub_18NNYNYNNNYYYY_part15 sub_18NNYNYNNNYYYY_part16)

private theorem sub_18NNYNYNNNYYYY_part14_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134151695 sub_18NNYNYNNNYYYY_part14 = true := by
  unfold sub_18NNYNYNNNYYYY_part14
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part16_ok_lit sub_18NNYNYNNNYYYY_part15_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part12 : AttachEnum :=
  (.split 8 sub_18NNYNYNNNYYYY_part13 sub_18NNYNYNNNYYYY_part14)

private theorem sub_18NNYNYNNNYYYY_part12_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134151951 sub_18NNYNYNNNYYYY_part12 = true := by
  unfold sub_18NNYNYNNNYYYY_part12
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part14_ok_lit sub_18NNYNYNNNYYYY_part13_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part10 : AttachEnum :=
  (.split 16 sub_18NNYNYNNNYYYY_part11 sub_18NNYNYNNNYYYY_part12)

private theorem sub_18NNYNYNNNYYYY_part10_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217487 sub_18NNYNYNNNYYYY_part10 = true := by
  unfold sub_18NNYNYNNNYYYY_part10
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part12_ok_lit sub_18NNYNYNNNYYYY_part11_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part8 : AttachEnum :=
  (.split 7 sub_18NNYNYNNNYYYY_part9 sub_18NNYNYNNNYYYY_part10)

private theorem sub_18NNYNYNNNYYYY_part8_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217615 sub_18NNYNYNNNYYYY_part8 = true := by
  unfold sub_18NNYNYNNNYYYY_part8
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part10_ok_lit sub_18NNYNYNNNYYYY_part9_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part6 : AttachEnum :=
  (.split 6 sub_18NNYNYNNNYYYY_part7 sub_18NNYNYNNNYYYY_part8)

private theorem sub_18NNYNYNNNYYYY_part6_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217679 sub_18NNYNYNNNYYYY_part6 = true := by
  unfold sub_18NNYNYNNNYYYY_part6
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part8_ok_lit sub_18NNYNYNNNYYYY_part7_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part4 : AttachEnum :=
  (.split 5 sub_18NNYNYNNNYYYY_part5 sub_18NNYNYNNNYYYY_part6)

private theorem sub_18NNYNYNNNYYYY_part4_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217711 sub_18NNYNYNNNYYYY_part4 = true := by
  unfold sub_18NNYNYNNNYYYY_part4
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part6_ok_lit sub_18NNYNYNNNYYYY_part5_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYYY_part2 : AttachEnum :=
  (.split 4 sub_18NNYNYNNNYYYY_part3 sub_18NNYNYNNNYYYY_part4)

private theorem sub_18NNYNYNNNYYYY_part2_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217727 sub_18NNYNYNNNYYYY_part2 = true := by
  unfold sub_18NNYNYNNNYYYY_part2
  exact joinAttachSplit sub_18NNYNYNNNYYYY_part4_ok_lit sub_18NNYNYNNNYYYY_part3_ok_lit (by rfl)

private theorem sub_18NNYNYNNNYYYY_branch (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNYNYNNNYYYY_trie [657935] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657935 8 0 (.pin (.branch (some sub_18NNYNYNNNYYYY_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_18NNYNYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNYNYNNNYYYY_trie) [] sub_18NNYNYNNNYYYY_part2))

private theorem sub_18NNYNYNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657935 8 0 sub_18NNYNYNNNYYYY = true := sub_18NNYNYNNNYYYY_branch sub_18NNYNYNNNYYYY_part2 sub_18NNYNYNNNYYYY_part2_ok_lit

private noncomputable def sub_18NNYNYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNYNYNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657934 7 0 sub_18NNYNYNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYYY : AttachEnum :=
  (.split 0 sub_18NNYNYNNNYYYY sub_18NNYNYNNNYYYN)

private theorem sub_18NNYNYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657934 7 1 sub_18NNYNYNNNYYY = true := by
  unfold sub_18NNYNYNNNYYY
  exact joinPieces sub_18NNYNYNNNYYYN_ok_lit sub_18NNYNYNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657932 6 1 sub_18NNYNYNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNYY : AttachEnum :=
  (.split 1 sub_18NNYNYNNNYYY sub_18NNYNYNNNYYN)

private theorem sub_18NNYNYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657932 6 3 sub_18NNYNYNNNYY = true := by
  unfold sub_18NNYNYNNNYY
  exact joinPieces sub_18NNYNYNNNYYN_ok_lit sub_18NNYNYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657928 5 3 sub_18NNYNYNNNYN = true := by decide +kernel

private noncomputable def sub_18NNYNYNNNY : AttachEnum :=
  (.split 2 sub_18NNYNYNNNYY sub_18NNYNYNNNYN)

private theorem sub_18NNYNYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657928 5 7 sub_18NNYNYNNNY = true := by
  unfold sub_18NNYNYNNNY
  exact joinPieces sub_18NNYNYNNNYN_ok_lit sub_18NNYNYNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNYNYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657920 4 7 sub_18NNYNYNNNN = true := by decide +kernel

private noncomputable def sub_18NNYNYNNN : AttachEnum :=
  (.split 3 sub_18NNYNYNNNY sub_18NNYNYNNNN)

private theorem sub_18NNYNYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657920 4 15 sub_18NNYNYNNN = true := by
  unfold sub_18NNYNYNNN
  exact joinPieces sub_18NNYNYNNNN_ok_lit sub_18NNYNYNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYNN : AttachEnum :=
  (.split 4 sub_18NNYNYNNY sub_18NNYNYNNN)

private theorem sub_18NNYNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657920 4 31 sub_18NNYNYNN = true := by
  unfold sub_18NNYNYNN
  exact joinPieces sub_18NNYNYNNN_ok_lit sub_18NNYNYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNYNYN : AttachEnum :=
  (.split 6 sub_18NNYNYNY sub_18NNYNYNN)

private theorem sub_18NNYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657920 4 95 sub_18NNYNYN = true := by
  unfold sub_18NNYNYN
  exact joinPieces sub_18NNYNYNN_ok_lit sub_18NNYNYNY_ok_lit (by rfl)

private noncomputable def sub_18NNYNY : AttachEnum :=
  (.split 8 sub_18NNYNYY sub_18NNYNYN)

private theorem sub_18NNYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657920 4 351 sub_18NNYNY = true := by
  unfold sub_18NNYNY
  exact joinPieces sub_18NNYNYN_ok_lit sub_18NNYNYY_ok_lit (by rfl)

private noncomputable def sub_18NNYNN : AttachEnum :=
  (.split 8 (.split 6 (.split 5 (.skipNonCanon true 20) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98079714706763548650160527632269939485668803732933116007)) (.skipNonCanon false 26)) (.skipNonCanon true 20)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 182687738056572806360331591472909284864658767959)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 12057391295573143381656017876906291061595639906407)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,8),(1,17),(1,34),(1,68)])))

private theorem sub_18NNYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657408 3 383 sub_18NNYNN = true := by decide +kernel

private noncomputable def sub_18NNYN : AttachEnum :=
  (.split 9 sub_18NNYNY sub_18NNYNN)

private theorem sub_18NNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657408 3 895 sub_18NNYN = true := by
  unfold sub_18NNYN
  exact joinPieces sub_18NNYNN_ok_lit sub_18NNYNY_ok_lit (by rfl)

private noncomputable def sub_18NNY : AttachEnum :=
  (.split 10 sub_18NNYY sub_18NNYN)

private theorem sub_18NNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657408 3 1919 sub_18NNY = true := by
  unfold sub_18NNY
  exact joinPieces sub_18NNYN_ok_lit sub_18NNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYY : AttachEnum :=
  (.split 1 (.split 0 (pinCover (nat_lit 196159429414591914507835212418304871190426293873192403047)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 98079720552784711082892057790219540883496131906452914279)) (.skipNonCanon false 25)))

private theorem sub_18NNNYYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657284 7 3 sub_18NNNYYYYY = true := by decide +kernel

private def sub_18NNNYYYYNYYTrie : Trie := ⟨12090888956324317654149060511395169079722951503806181956776937079918025925092909452834395015661441509729302341639504646999301475277581125153319966663538875423553895770454763424150559784619868694955607139965263551888144840976085261859882176760445920930382369580814336953599197680906486685655699555959111914532615711357335919536624092003698981253717162092253280477430496047865219897540873602056141696454119601059543623943364934975711115596275056998459403421410360613966500283974232772275691350793778485358776380⟩

private theorem sub_18NNNYYYYNYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657283 8 0 (.pin (.branch (some sub_18NNNYYYYNYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNNYYYYNYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNNYYYYNYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNNYYYYNYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 16 1 8388716 sub_18NNNYYYYNYYPY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 32 1 4194504 sub_18NNNYYYYNYYPNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 8 1 17301510 sub_18NNNYYYYNYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 64 1 2621569 sub_18NNNYYYYNYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 4 1 1704962 sub_18NNNYYYYNYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 4096 1 50359296 sub_18NNNYYYYNYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 16384 1 12689408 sub_18NNNYYYYNYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 8192 1 25200641 sub_18NNNYYYYNYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 8388608 1 56623104 sub_18NNNYYYYNYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 16777216 1 104857600 sub_18NNNYYYYNYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 4194304 1 3178496 sub_18NNNYYYYNYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 32768 1 2293761 sub_18NNNYYYYNYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 2097152 1 1573251 sub_18NNNYYYYNYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 .skipTie (pinCover (nat_lit 21613649087139776522768836907967244570288856468857867764196052505530424583141236151486841062457560353205194916089118593348133908699670414457996949210413204855))) (.split 26 (pinCover (nat_lit 719269424432392302249060272167904656923869816315267447751128955153011953061445862979952035539760471177504730134947050153616541539562216430688497676780708549024864943215048729552592309058660993120616696023999139073176635305194424695)) (.done 7 .triv))) (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986758968506801194263553191761040274824165149365782973221414633938352258758685747521351089242852995943039398358575496042695281703071209324312098408322711077153548221845530019956599)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986758968506801194263553191761040274824165149365782973221415278526683123510604370086935022387517461903947516074189112527163846537522262696912769614444649672312035275105811646973815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 21635436762239251180962064108044305511877459332251317389420751159908335121612974315572936540117330569017825212656490057270397621632286361550848692725903328631)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247836893684986758968506801194263553191761040274824165149365782973221414633938352258758685747589703717354742001866199489557795158606422830256685949519554923472825396297913945288187174799869815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 21635383582428554930750957510384238619689982109426538865292701883272253732399231715126851391834424596503005639923464918726424738899798657942381556660345046391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 135247515593441268097681030705979650181449967804169303787182128589629588120909278846633262969653351050467921743111635583274992363920497127704818149687222596784254686033114149635472643104786941815)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 65536 1 67503875 sub_18NNNYYYYNYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 116628785062403699241626185377770118038445691906124365088175277125430273666407679884095008314958782675021231531004847080195288789324315709914470432563021766688322917368815919958746011790494664567))) (.split 26 (pinCover (nat_lit 311933389028799238445180826095321316596300510553735023611941546472799505166599714240434061329837436888773348501299582009165100350514727225286772026758140837727564771820176550631563600965315568098397926197055522935)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815274380933567949916489777817247302373461923754319901970565018778380477521652202880125999933272151264098829421418930799383472934122284604738305194543546339166071)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238445180826095321316596300631114719908759538304638835829572392074287829306645559791243176696702489303154306672926917910541696466170218494845236558900442789475955335432333211174337917882598048729207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238445180826095321316596300631114719908759538304638835829572392074287829306645549684628885586283239966901083480650092847434669869667074210908540625592593688525940383189828427297598026489738179446903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135279627184137955537216475413217418847279703141924758318428027754272506139589714083907358742921070488406255237378016974640723213836483116881432265999196900285136802083539074362250735884229478263)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066901381205914603761429984878723485963885783105006772174254851935331097162816453100509085611342282100048051930130968164900262987632747071669879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 7 (.split 8 (.split 9 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238445180826095321316596300631114719908759538304638835829572392074287829306645549704329588071029884522387433677205510714835035417533537279939236794471098451519331019016198201268262596499064086923383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 1048576 1 67896195 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262497925231579793409232533446426531691958133578089093880625430372284577023326221776954797329491587183168930355330749687401057776048998089033335)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 3297043624898832823097203998700848668590660799029658565746045117731557487145973092480645487413638181877363336662673556453927949346737968968017554317736512755328367633220742924292913401109294828552137998328982565827288981367946973766517583406157120023283806762745465719))) (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550253981724439402930819068394943829273664657218840525763466135969991656470441752153960354546006303043890134672124022069297041277845901369408120221404126937303574674206890657911)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262497925231579793409232533446426531691958133578089093880625430372284577023326221776954797329491587183168930355330749687401057776048998089033335))) (.split 26 (pinCover (nat_lit 719269424432392302251032823130992501995990158506558569189955962661114139660489281760947170130443542855231507859214923974019183813126495227499637477376453285540622332991784904947629898889356451755527485084542095259750555946190375287)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550254223254349081332400526946367930273871459587099761106318286001318719843395251409853349250785832827967981564247992650156318305560419395980873815798172314026321850074002884727)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262496439576066546955527964887009565862969849663927635166729409967546973073783647887952632594883640105632809660100413082260032123927725886473847))) (.split 26 (pinCover (nat_lit 58530718016398882481944550028181129235401783187117981383276172647805435989748253539186742549230662558594554411137880896440341900500196244095101629131432863967605977407470175863)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550254223254349081328975825377638619377377319563012576536340621941358733225304527905400805194751356283994949935922808828192134545878385473042187775030683253359956725538065221751)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933389028799238425826097537756294122627993189027996267877527086229373148727612372466109582213999519053739925722079293692804336635073123547072550303625065723376207871760929022396238668850002694199768477889726583)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262496439576066546955527964729247626990687266880388509765763768755801923260396605565112785956790418168974056235492511085162225358979313034659447))) (.split 26 (pinCover (nat_lit 58530718016398882481944550028181129235401783187117981383276330255830258268122516332432102703343962918172453043026740268216356037025399598563990491730635736766089437371083261559)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550254223254349081328975825377638619377377319563012576536340602240656248478659972419050608639333488883629402069459739797495965667373622479651551948660909282695386716212157745271)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269424432392302251032823130992501995990158506558569189955962661114139660489281760947170130443542855231507859214923974019183813126495227499637477376453285540622332991784904947629898889356451755527485084546930963029014462872422775)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252531276985743776751742401649110514113987173442837383630262018896619195245191582737470417893000556802357372592803284599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262497925231579793409232533446426531691958133578155844494015946979602464585866864485225212371549429415197900723645418731022352674905568745948791))) (.split 26 (pinCover (nat_lit 58530718016398882481944550028181129235401783187117981383276172647805435989748253539186742549230662558594554411137880896440341900500196244095101629131432863967605977407470175863)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550254223254349081328975825377638619377377319563012576536340621941358733225304527905400805194751356283994949935922808828192158491121211502555516547453245919698894280395581818999)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269424432392302251032823130992501995990158506558569189955962661114139660489281760947170130443542855231507859214923974019183813126495227499637477376453285540622332991784904947629898889356451755527485084542095259750555946190375287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252393369663406245022040483610400149721426272227448563909834049813321276839146104530607721718037300589899927761852040823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252550977688228523396303276855760303834726631805347195798693421589335413364349458999496584317240173388383387725465126519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621641985199971772313144020455276152102752939156349398089993653095156410323034699340273613855680022700014562982875560049543538422792233021670486295695063372932470004410825657285268112360639079411131094833185032395497053847321643383))) (.split 26 (pinCover (nat_lit 311932737046217189660580108654062034121403497922244239731952069303953225825057980287641619467727184564820116227015101921573458481824045197754545429652942337841532788633001769789914759620595168649860793341644900471)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564064895350459816920989296405460817244014999904661130300080581274410731634005092421113247327900165170172254707878879437209280270447519809173913918096796769711384148316992666285407029136518971898599943042500727)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58654501356164272106468462874808622502772031422814788545531688396975974053193156549068403290106257523193398951345043974442328782237427349329241292426361972254157897951980619383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737046217189660580108654062034121403497922244239731952069303953225825057980287641619467727184564820116227015101921573458481945225411332319350269109495553939642394026677920685701753040503035609322186821077111)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 268536615858438304888359709473174787205146713282246207803597293779234956251294902127030073489644380809195933355768510665614699660261077582367600411308904042071083723191297605972337061267922619873836348338912888951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737046217189660580108654062034121403497922244239731952069303953225825057980287641619467727184564820116227015101921573458481945225411332319350269109495602883718730431003334505409616359822550018142664833632375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837440121269513193265854629234472394212569235621358459658960455164615203270802337653429976685319044472208062422990195902236223554699065296287777123131085001393997666914469495))) (.split 26 (pinCover (nat_lit 58530718016398882481944550028181129235401783187117981383276172647805435989748253539186742549230662558594554411137880896440341900500196244095101629131432863967605977407470175863)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 266564716877932508581311520564292434550254223254349081328975825377638619377377319563012576536340621941358733225304527905400805194751356283994949935922808828192134545878385473042187775030683253359956725538065221751)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269424432392302251032823130992501995990158506558569189955962661114139660489281760947170130443542855231507859214923974019183813126495227499637477376453285540622332991784904947629898889356451755527485084542095259750555946190375287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252393369663406245022040483610400149721426272227448563909834049813321276839146104530607721718037300589899927761852040823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252550977688228523396303276855760303834726631805347195798693421589335413364349458999496584317240173388383387725465126519)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 50629946339571478142820252345196771836669378223219362889252393369663406245022040483610400149721426272227448563909834049813321276839146104530607721718037300589899927761852040823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933449226418488261426971863768677834611004006702185567622985448802892349476670253633925200440487360692065414823583837742465874890436870741457208267745720469270596890089894361836939342004679839692205724109441143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 128 1 68028163 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 11 (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 .skipTie (pinCover (nat_lit 50456007654864211445004731074350302958161363281485445655557154251750322466346041272338408119060540736822241503228981861795153515021358060783300574615595872655614564424055850615))) (.split 26 (pinCover (nat_lit 133536879917883624056027486911792317197705034004688135270130638634079617578751401464792917877915977022003756857511248575490411989926757850471402861128947538626684165253612870088152101158834800503)) (.done 7 .triv))) (.split 18 (.split 26 (pinCover (nat_lit 307915081030860472212573267354902343646540758265611137894531604588283134239598378024414360911159175908516072449861980181975721510767837648292094850433571764768293074594981971658158713937864856518758379169804519543)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 265907199890236560244379083185252372024630714571383389996755085446810101653295760304305667698535909860780571141849115590188886865085496201244890901954246412449954846794907942748205737603974983570004786716573501559)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 265907199890236560244379083185252372024630714571383389996755936745653365082546236671957560707136009675313794153506212830026479990596390947890360385956562516594343358276039511740482413991962173524736599482820003959)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 265907199890236560244379083185252372024630714571383389996755085446810101653295760304305667698535919862791299340374516210183196050068580941330940333152008626140614678451414688069542998585909248994179900014540163191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 26 (pinCover (nat_lit 265907199890236560244379083185252372024630714571383389996755085446810101653295760304305667698535919862791299340374447857555084161062657781239741113489444898592061063711219445244478495900688488597113558369760249975)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49837681651179191591422611611929262497925231579793409232533446426531691958133569545276107244275446108721062684026173490561679284181445388671607214831435225697632651566694073975))) (.split 26 (pinCover (nat_lit 719269424432392302291725670296224517269820512699642940723232644075411354294033982361426386924083116659331014502992489482899504858664308734778720125432815944464443917767522123711164109245826608848189548048544532490272551316304169335)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21635436762239251179267076202986862642875512192572511475479957541161223100059403969088412841481600875662838136819907454299709994602055615287870139873985299831)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116744628213224849703279332906525206010316067646222612246380869560540428249036948747570167095649948053477896046820351870993853960427291338336402838691778534899026896600348144961983692857055643511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269424432392302249060272167904656944476471964559122778078501737989419011209132993145763468339445232486910471425961199192146400577472560711936107338851696012736558064298105596589290667255874446247545303855258954432713232107506039)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 269194784828716302009896480799984869734084077269691673785944049991699993619992513516837837782431829759732184587742587457690020313264169756880991693194180958647753799414932276470730808463971392054541215248522152055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116744628213224849702784672103577190127450916227706334629837131053884180529764813179518409633291186918981881350057398317067968272743639837972808416349701539266657028926680185835369586108590983031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116744628213224849702784672103577190127450916227706334629837131053884180529764813179518409633291186918981881350057400198237105530548549082627990647338017014852071967985687373741978527166036969335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 25 (.split 26 .skipTie (pinCover (nat_lit 21667966185322180727470056793274886678668941955789512213640303747809178845968557441348996583314686293500151370695174307937484970707410653191834527153518019959))) (.split 26 (pinCover (nat_lit 265906547907654511479988834669738150283219027916599904417858888112844564657701324334918472376297207542665424048419354968729930302271562615586783063532691518503285774922322578032816068068551373246563021781377550455)) (.done 7 .triv))) (.split 25 (.split 26 (pinCover (nat_lit 58668027237497982130904184320393823023750381818066450080086441516595293765749114023590101971395812010121864003617968788578600665611520886842178064006401325115055096998714214007)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 135275083362413396979398666638231415559239084204623559783926473770027613537434340579211671189115901638463815316606700526220172880014171716718715420367585808958121666263112662044079328614531204983)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 58668027237497982130904184320393823023750381818066450080086441516595293765749114023590101971395812010121864003617968788578600665611520886842178064006401325115055096998714214007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 58668027237497982130957815552113789307349245995193338445509593091698120497937543171249050478588164537604711890882293365581696560811108835378767826011244568756596823209136424567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 135279260469943307344700587858342813397528017698548757538709195951178882037535943153287978570019085217459478170626620136996953551666857048626931720957945996391687082646179378183573055982425147255)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 25 (.split 26 (pinCover (nat_lit 50704919556725885992895583226284697496745233460071222814658572086061884393895270291767041761252384423866422507021155148434010637608784824634748885152408713809959708455901660791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 0 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 .skipTie (pinCover (nat_lit 269593594395288537607788165105659026593972214124987657715313092726284311184202109336713820514314045397389782159137051044350140919905450434394730199770738685352447831664086544403192298696998934921871094177102039159))) (.split 26 (pinCover (nat_lit 50629789189621633074108215271947032934810787616947186608734898649837183713591046491633452398028879289597202825845551473107991328549236391551250649207203461695730823064088741495)) (.done 7 .triv))) (.split 25 (.split 26 (pinCover (nat_lit 3824166143624501815672424347155261963814059923427340433365039836476864748182589145023801215646861642595431909213514636286045289131087011126314500718011463061581516044833011514555606403625516273889154911677017411540272387528181672044269357346535870270302266023701187447)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 134989765482679393836667557220223470742642614824565730737056632933093223525233727223082801677259644857081407204725612430336214510356580291481328561808235934165351448175584984428532126749611788151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 719245711749832712665257908229459095848497645152413385194293449118023759699980182598926448959125767260657692890816032083817341857228963550390342254850662784591919874103106102292522383916984283679300927721544902729039399164912929143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 3824284228587357588957093158140792621342033633746179365962696924413164573634357798396189935119840802184819799998916247048379337869646146629165928403761486939858918320885208344050646592810549083215340965458683232308380789440452617203815203316528037647407368413136882551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 311932737046217189678798791274318200568718192872119875912568469994499254472483065691755446504101156295807631803123586972413640990549499255449397229745339384502172187244942946873902618314630854711571181225798797431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 3824284228587357588957093158140792621342033633746179365962696924413164573634357798396189935119840802184819799998916247048379337869646510054073415595448548931349383874115875265751204997165747573736870457863337615207731683522021584579743946629181667064813999433342061431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 25 (.split 26 (pinCover (nat_lit 3305207850054294164549738302313773892372673895970137648229509934545365643404247298038966855123933940759968976597017052651404617160755211908240578164764566774398648194608684773253761062385311932396524569228640991536107504325209212211780942548662065813697531111544523639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 101584643 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 7 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 101584771 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 20 sub_18NNNYYYYNYYPNNNNNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 102633347 sub_18NNNYYYYNYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_18NNNYYYYNYYPNNNNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 102698883 sub_18NNNYYYYNYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNNYYYYNYYPNNNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 104796035 sub_18NNNYYYYNYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNNN : AttachEnum :=
  (.split 15 sub_18NNNYYYYNYYPNNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 104828803 sub_18NNNYYYYNYYPNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNNYYYYNYYPNNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 109023107 sub_18NNNYYYYNYYPNNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNNYYYYNYYPNNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 125800323 sub_18NNNYYYYNYYPNNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNNYYYYNYYPNNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134188931 sub_18NNNYYYYNYYPNNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_18NNNYYYYNYYPNNNNNNNY sub_18NNNYYYYNYYPNNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134197123 sub_18NNNYYYYNYYPNNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNNN : AttachEnum :=
  (.split 14 sub_18NNNYYYYNYYPNNNNNNY sub_18NNNYYYYNYYPNNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134213507 sub_18NNNYYYYNYYPNNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNNN : AttachEnum :=
  (.split 12 sub_18NNNYYYYNYYPNNNNNY sub_18NNNYYYYNYYPNNNNNN)

private theorem sub_18NNNYYYYNYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217603 sub_18NNNYYYYNYYPNNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNNN : AttachEnum :=
  (.split 2 sub_18NNNYYYYNYYPNNNNY sub_18NNNYYYYNYYPNNNNN)

private theorem sub_18NNNYYYYNYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217607 sub_18NNNYYYYNYYPNNNN = true := by
  unfold sub_18NNNYYYYNYYPNNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNNN_ok_lit sub_18NNNYYYYNYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNNN : AttachEnum :=
  (.split 6 sub_18NNNYYYYNYYPNNNY sub_18NNNYYYYNYYPNNNN)

private theorem sub_18NNNYYYYNYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217671 sub_18NNNYYYYNYYPNNN = true := by
  unfold sub_18NNNYYYYNYYPNNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNNN_ok_lit sub_18NNNYYYYNYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPNN : AttachEnum :=
  (.split 3 sub_18NNNYYYYNYYPNNY sub_18NNNYYYYNYYPNNN)

private theorem sub_18NNNYYYYNYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217679 sub_18NNNYYYYNYYPNN = true := by
  unfold sub_18NNNYYYYNYYPNN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNNN_ok_lit sub_18NNNYYYYNYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYPN : AttachEnum :=
  (.split 5 sub_18NNNYYYYNYYPNY sub_18NNNYYYYNYYPNN)

private theorem sub_18NNNYYYYNYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217711 sub_18NNNYYYYNYYPN = true := by
  unfold sub_18NNNYYYYNYYPN
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPNN_ok_lit sub_18NNNYYYYNYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYYP : AttachEnum :=
  (.split 4 sub_18NNNYYYYNYYPY sub_18NNNYYYYNYYPN)

private theorem sub_18NNNYYYYNYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYYNYYTrie [657283] 8 8 0 0 134217727 sub_18NNNYYYYNYYP = true := by
  unfold sub_18NNNYYYYNYYP
  exact sub_18NNNYYYYNYYJoin sub_18NNNYYYYNYYPN_ok_lit sub_18NNNYYYYNYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNYY : AttachEnum :=
  (.pin (.branch (some sub_18NNNYYYYNYYTrie) [] sub_18NNNYYYYNYYP))

private theorem sub_18NNNYYYYNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657283 8 0 sub_18NNNYYYYNYY = true := by
  exact sub_18NNNYYYYNYYPin sub_18NNNYYYYNYYP sub_18NNNYYYYNYYP_ok_lit

private noncomputable def sub_18NNNYYYYNYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNNYYYYNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657282 7 0 sub_18NNNYYYYNYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYYNY : AttachEnum :=
  (.split 0 sub_18NNNYYYYNYY sub_18NNNYYYYNYN)

private theorem sub_18NNNYYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657282 7 1 sub_18NNNYYYYNY = true := by
  unfold sub_18NNNYYYYNY
  exact joinPieces sub_18NNNYYYYNYN_ok_lit sub_18NNNYYYYNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYYNN : AttachEnum :=
  (.skipNonCanon true 20)

private theorem sub_18NNNYYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657280 6 1 sub_18NNNYYYYNN = true := by decide +kernel

private noncomputable def sub_18NNNYYYYN : AttachEnum :=
  (.split 1 sub_18NNNYYYYNY sub_18NNNYYYYNN)

private theorem sub_18NNNYYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657280 6 3 sub_18NNNYYYYN = true := by
  unfold sub_18NNNYYYYN
  exact joinPieces sub_18NNNYYYYNN_ok_lit sub_18NNNYYYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYY : AttachEnum :=
  (.split 2 sub_18NNNYYYYY sub_18NNNYYYYN)

private theorem sub_18NNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657280 6 7 sub_18NNNYYYY = true := by
  unfold sub_18NNNYYYY
  exact joinPieces sub_18NNNYYYYN_ok_lit sub_18NNNYYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNY : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3070977392438307917249730134946245998556328424992931943)) (.skipNonCanon false 26)) (.split 0 (pinCover (nat_lit 3070977770302111909131892070085636854536942002265849959)) (.skipNonCanon false 25))) (.split 1 (.split 0 (pinCover (nat_lit 98080100457926139619208786046244985655372166036143145063)) (.skipNonCanon false 26)) (.skipNonCanon true 20)))

private theorem sub_18NNNYYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657160 6 7 sub_18NNNYYYNY = true := by decide +kernel

private def sub_18NNNYYYNNYYYTrie : Trie := ⟨5264516722724231763305397911328943855572920319671101588756517769455417485156716908184775961963913712890237663077153282950562619246217520784661198261814807339185583894605535289122826542117647725555787371948422632289149981570795249136562368202232018269981545228422883203859649315541116352531986236080733243639509681203561927242168417793600799077220387696422439596465557529535797090311430680435302307538314443053241760830982787096376524021771226044514329918239795056501296034847633133247129673774603358970114168⟩

private theorem sub_18NNNYYYNNYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657159 8 0 (.pin (.branch (some sub_18NNNYYYNNYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNNYYYNNYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNNYYYNNYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNNYYYNNYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 16 1 16777452 sub_18NNNYYYNNYYYPY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 64 1 4194728 sub_18NNNYYYNNYYYPNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 8 1 656420 sub_18NNNYYYNNYYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 32 1 8388996 sub_18NNNYYYNNYYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 128 1 2752769 sub_18NNNYYYNNYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNY : AttachEnum :=
  (.done 7 (.cover [(1,33562624),(1,16812032),(1,17408)]))

private theorem sub_18NNNYYYNNYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 4096 1 50392064 sub_18NNNYYYNNYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 32768 1 6512640 sub_18NNNYYYNNYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 8192 1 25250816 sub_18NNNYYYNNYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 16384 1 12781568 sub_18NNNYYYNNYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 4194304 1 62390272 sub_18NNNYYYNNYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 8388608 1 120586240 sub_18NNNYYYNNYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 16777216 1 102760449 sub_18NNNYYYNNYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 18 (.split 19 (.split 20 (pinCover (nat_lit 115011431088051253124528378118509403383204192775961402991751392996931094985847812236692113251831038720266893265831341653782222927035472467999341262812130137942730345269945860140716105624533993335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2097152 1 1835779 sub_18NNNYYYNNYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 25442415407924953872281868595868654286006404972400361343381959351418056014627037201712209425354347165200729774491767169903912573203169805820980517438850467191))) (.split 26 (pinCover (nat_lit 134989765619120653278017096366326201978461312518357940416471937393603578405756408865580619882049618071909314487681936507511819857889145628775898576790202844560399336873528011001941295214632175479)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 135279260537995362674472537608196180825037139875668964757863439541709188390076187333241327479468842960246615284918816504078269043550019399423189371060807162914493176289430760666355870121296201591)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 114717197840402481971379882292790691816937395377785164115218126853043695364341725519827557919044055550814174731079182309722042883438616369427089991527981260749742582369135224842161371014130370423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58666215705874528383440340050386621225095198958518819860773904799768148135571604533737991831772132212878834456479619188723425875866242634091229992804035591349497531521280706167)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 135275167324639871699219317444188185291855859229336115461097710672671612631742935303334296762182230070165004295447289257588330591472970791075727141681664120621499750983971019022482823293539911543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58666252118685868624523067490090799535752624795325505081958979462084291384101971676477433265057815089561080041672178138301688670074442138163719643754141952960275141578361865847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 116922044220169236959617350780355049743794683569362249820986981434295638965048808294871063357643520474420032971935337091399658563508466976910705442007085060278554527822341996826536016633274763127)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 33554432 1 67898883 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 1429864797702848280078982346182427820957071313885234470924016092992309200031987182210426410568890833004161268075385253711081010807541595810190838527260180095524890742585830792030276190480823688281115485588302648537433478754762400050192582964061145719)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9373426473153650393388820854984183857948985643511662789175871139315129733683497171988289351838970241926827438472364838067450901885824992375))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380756588152330950630036003420923187339668960785960950238129040303483799135360424513809600892027435356628178824870847832475289057707044820276238208474016122999)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9373426473153650393388820854984183857948985643511662789175871139315129733683497171988289351838970241926827438472364838067450901885824992375))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380756588152330950630035986646271537908738093732360956614057647358241724513684527545450263093910286052394118553802043871725026599513938678518112130152803076215)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006292324291330078922460144283711894885508649413713343880048717122417969334511034584125531604372950111444207761767008136367682097284973943)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9373426473153650393388820854984183857948985643511662789175871139315129733683497171988289351838970241926827438472364838067450901885824992375))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968137687486758356614241971463196364122719319415179192911165566641221095354290001372347885336036189730535497898537256006687898103845896382888035693452373544768031877606410359)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772994441469461171268577824713750114415578346300130240519260359574636205744391926697713464810473574356239001468118855368020561954724794926455)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613649905499915491006292324291330078922460144283711894885645827133950364983535344334236985873695548210679350021963295845431313560758345525736385561523979639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961348738926201017427071212676830257205051506841872085038818218414161848957654646639883173710517827437742909129276555424660287224441604178800818207753199396279694259144296055))) (.split 19 (pinCover (nat_lit 618588877062471817121753587004626801869762804923586364348816619571504850813703234253087724286530583703161314935367462103617695970321561570142731222086971112695121923119532668297933079182829075948274375939592165311291468131626125687)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842234259550984275027340112189095689656629539086602273607087954401611747442843192019206242485526719625103426846663241617625394951710754770367631997750431764448968978654032889719)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842234259550984275027340112189095689656629539086602273607087954401611747442843192019206242485405336370496041016972119490545260698159618682852984636745294901471206353599829444471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 266955127779208329867192803647339099737355035318569028896572704708648671197345758477692630864965846070498456103940622551125100286202096029945277461804820860909737310984369221128006930655145701507755757268046973047)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49837560913894471794301039670335279022310528059549565371954603888317636690109808789110370345231732077900563437318158870375395732244146497917792746566518786620055131462474729079))) (.split 19 (pinCover (nat_lit 268269509772018177816239294881491057319958065059816980182080843355966741984292695238746590316664350535626487102571567276406391763431715826204800134828919651219647574489548786716978977458053404036169636373458323575)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21613596725689219240794484845596643971632533380035688900951938803328103010318618327191911614513964440165296724329732344544966571867832507745020220861850912119)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 265639441821234384408555120272516848980549146083700174210723900126202631473567225201845288439265432885731747666830546172348613143588581966820416592693616901247398900634818660268122079549001233787459156622284228727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961226114631475761197672651123940883475579397908159780945499817837791815208100211123357196982663688089236574270014839453816896422658468659157812873664037027649342234682263159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 114917591429565204100371304419225579331207856741892786289238810918017560441329392545382387649410660654683608603812599558895841868819068638765624891813819755697454290106536605524933828680931215223)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 9373426473153650393388820854984183857948981305830958494710519445306416781201020747978225374455701584818636378548389847778228882350581941367))) (.split 19 (pinCover (nat_lit 268270161754600226580629826149378031052968273314261400380756588152330950630035986646271537908739060336555136172472634513039493111670141027117821685523177876868304675036412990297811752692189047801831788401576642679)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961348738926201017427072989089112323218534821151486116220387007124678405428041560250790778673732271452444592344206171920858458296562157568468700924365645867077938689841628791)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772994441469461171268576858109555934857162936678924027970303353728899789038935159159621177177498381785186795017246327150320743066392916460919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21667281137219881772994441469461171268577824713750114415578346300130240519260357693467068486587017453058282579485236579908387998436706644395752422900015105399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115203026720540384842234259550984275027340112189095689656629539086602273607087954401611747442843192019206242485526719625103426846663241617625394951710743619995032732438860996589832654473414117239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21615226134195214168282649735650231512187382903283850170271650867821428861548806630847054463209909159433501229611373121293709414102709413359370249954997634423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49963281037171791090409597898702686020148054341250348860639551623831628228375867495232797089215434509578838683183594993228056235079187431062321000854191907088055128480979945079))) (.split 19 (pinCover (nat_lit 618612566970031735259376347743836299758932447123892977363393294186358847773426295178471014102846515398900667502165309478181658787294601806576055178134453963441531736774062892956636717490268340583294635305112037077050908360813054327)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501724360832724125043401053770525828080480238551337607937866432874383242962190664366129032874270062693400408316895102327)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965416343686544882558607896682538266127865974000562470433353990711612606820653565649956663365353688834139819832156968656692982007854997767543)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21614487906282218965418595936491605285501724360832724125043396716089821533615132452472189291167439428415168559398349920388738315750414698473596392441294423415)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 612548043171959939543353161584322165966146283079956726250062651236772843969493033758672287573501882825554295311156846214567859402568665570924447160362479358135632440255473362638641157332711689621960334742393005075400426726970952055)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49837442008279518652319938723777225873365969805028731098890599296966206197372121016718113593279351038794704501545897414154283857257218024346886673439538849886657389890833221239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 21613491978788101822016432445993723270113763596033497771625665991611670942701114446593734370513873001303077974922376242948684669446435340610359535189196604791)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 65536 1 919303 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 268927668708452652467332304081446657434935606194183274812254933123576649348990929072217222249722729422879953121441793845814454405155918898372193151772331842637952680228818509065877725910833393605169124387312371831))))) (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 9373426473153650394147073059822546386381721732374320668420691071643192216701504771917470569643474432593229869303375702337402650837004256375)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460584289846776670904770936347694374683446095033996567995228299970936591143531648849718978539254537540595030062596798057013969182102106279386029247301683575))) (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109790473816127621717648936166436990649740524159602232714368691896919971180095473015)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 21667281137219881774651994651142483644485243433795260614510567228888175283439357734137486522320614139707368684486703667659970994527914080004059888959399593335)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460584289846776670904754161696044943753359539711317282890719057815177992455161895506247162067749396681301416916796525277043856790144239656217284967266257271))) (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109790473816127621730812972625006638986980277620061036754230578821988609537128531319)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207))) (.split 26 (pinCover (nat_lit 311933399061865348754951149632052508413027157841630571779051936845220604254399749578564708693627413728400981652263738918734566627150720943415846645523121468862897255350321038883835127767609487890093361966806534263)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906367370110817717886613135693010041419436983197773311589271793444602735330303204584425042784648355930780638769622954752265518928478160890019078349074004444791)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 21667281137219881774651994651142483644485243433795260614510567228888175283439357734137486522264358854493244651985966381489772517124235467841485546721219642743)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460584289846776670904754161696044943753545645628182502338819354565310420601201454879574051493328474887266771429469454011349734096355491637036487451423541623))) (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109790473816127621730812972625006638986980277620061036754230578821988609537128531319)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218481299540715195255139774412212577679293203708458401029796833770005046414961870711))) (.split 26 (pinCover (nat_lit 311933399061865348755521454709257365922287874727652798883042700608430494445501320876369578757999413272527693565698154660310234192707873485840863255785941765614094009475925510122778857866948911844661149930034890871)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906367370110817717886613135693010041419436983197773311589271793444602735330303204584425042784648355930780638769622954752265518928478160890019078349074004444791)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146097125864039307736852876458807892181421792256814106444870190257136691720931518252919))) (.split 26 (pinCover (nat_lit 21689068812319356432844498262025545891836700658970519433112078115513712381225023611843544209040888031119597310172033170578723532712939327696944133746421990775)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109790473816127621730812972625006638986980277620061036754230578821988609537128531319)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933399061865348754951149632052508413027399371540250173782279483023969977409381156947623667417859418689402193443202899127932081426643476487188278783194386020156441548642416830562699621728849676900896884242057335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 114917874181937956091969950500678370174492285660592048508263621457667260947359842927434989043705269389184046565879409308717204712671828647586640416711494835785613623368183509525431222304869779319)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 116913941952154957396311668406846422192644218566550548048938159050038400460585982457274429718084235988108544310005519799294936517505567471857954746764503584281184909215289759964165931615495128951))) (.split 26 (pinCover (nat_lit 49887922496504339965041850944902891021331958853739736283438274533994031569171003011103774123174085885202431004955001680457294627711366100623919869541025246244865137824485869175)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265640093803816433172941200315083912599227066211175492043558452802851668130575928633986884728017959978857132669030480252996472233041316223529593093260867859600360900826462412522406788451241143059149534435401074807))) (.split 26 (pinCover (nat_lit 613140281101165651684119262005555865697041496161538395730989839709141088913017732690078216051329872565857162817632160168336458673137379210338839972233943041720082536366858076048044171562360775983253690557398892660409721297977936247)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 613140281101165651684120160872261238348861197100921446509432737986111138231803224059335776858311400773396959820277045519257584825363460931225332527109511731165090771737971856911186600303057307406480352584083061197246691266035190135)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 114917874181937956091969950500678370174492285660592048508263621457667260947359842927434989043705269389184046565879409308717204712671828647586640416711494835785613623368183509525431222304869779319))) (.split 26 (pinCover (nat_lit 265907209923302670574074436005604614420232425870555400545582338927191213736413343971455007173267911182478637288832447706478730417881722911225174952578270339767392417323419392710861721796627268831864010031466940535)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887922496504339965041850944902891021331958853739736283438274533994031569171003011103774123174085885202431004955001680457294627711366100623919869541025246244865137824485869175)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3824292344875587886760195633079199794664094337804334746386229461605506685229103474556394448954493191579595888570283301805055338329018466363039601757590352557043206990150382849857021252808505963168941047749986745762845329781422608588665080702472433722310178902234958711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 114917874181937956091969950500678370174492285660592048508263621457667260947359813224721776098535300335634430697212997895351419464494669095628183450691962722841908879039935381971191311517277554551))) (.split 26 (pinCover (nat_lit 265907209923302670574074436005604614420232425870555400545582338927191213736413343971455007173267911182478637288832447706478730417881687653042854144452938549322446952069438604558846396545055513936556186455766075511)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887922496504339965041850944902891021331958853739736283438087069341946341418250418428757288866497984969153177860851079097145033723878117078805842562351775779168102199742695031)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3824292344875587886760195633079199794664094337804334746386229461605506685229103474556394448954493191579595888570289175201146285581008627363825650234031699948955370487831413740075403840940713280244125530958326944381135677290802408389805583091258550506865393641219754871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1658522427413518538792060374089179419544073213704591674208100741605033166992178174184381640681531459849570479977473193893538546960428448432194689681163331340794750933359626541146052898502456951568403563842367418466699897307659358498163934261006109303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2055 4 68028160 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 49961226114631475765019730067503710981450534530914154200541513620925367214605334753677674775429658198620675385390073672763964230785383916880991087698945975935060929347422193271)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 1433357291119843469156117424605522637802193067141302473865336434501451464204278045560153077797405732266651488887719043777469947670017708629871865857104392554397924376494209748394590335340962951305434641461494269002122484313847058964907343065503500919))) (.split 26 (pinCover (nat_lit 49887798014712483742013753394760462926558555647204001696167295054384251370594214159034825407184197116004897135566761598523041305269796619786165884262621116225523511799632103031)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798201953267448334661534053526791736616798886498602796809641542668805259845911202551916671515633579523821592410864293490908042024074152055))) (.split 26 (pinCover (nat_lit 311932737203134545705358261194202351379901623037527580175587403416451744215369170996556935494844180497333405112880171064470311066831963662429186391665543053859197702217726951614756592508871036876678591041097500791)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21635383595227723985281761242009466022004129220501686711987323983244859688512147288120348962890226212977749044190072340774815840610628333600107927124621395319)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798201953267448334661534053526791736616798886498602796809641542668805259845911202551916671515633579523821592410864293490908042024074152055))) (.split 26 (pinCover (nat_lit 9382851958601256739321900116518983874079434053714011787559318498675387112138833478271414568389886842741580390237825962164032996714103243895)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887798014712483742013753394760462926558555647204001696167295054384251370594214159034825407184197116004897135566761598523041305263906435471575306687447085415845202060507088503)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719267921424740144472206568274550117671145270437484368466068542511278316741637493293281487541650511938436649861505087123755259115034822229969101692851707293718905837006439398471109639792369039248057451976619839760817855201698449783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265639441821234384408555120272516848981165419110993105697247061101041793799798201953267448334661534053526791736616786071750738511705978401272327181901230096170954060547426145765909628145310428961171515366281119863))) (.split 26 (pinCover (nat_lit 21689014826947690270692251403873592742916307461069275707254495309044352608268428219124908595109912249997130548283047285584114935387716137352688387054845887863)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887798014712483742013753394760462926558555647204001696167295054384251370594214159034825407184197144953361156662005050498183381811069128418028344071807000019771605589112653431)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719267921424740144472206568274550117671145270437484368466068542511278316741637493293281487541650511938436649861505087123755259115034822229969101692851707293718905837006439398471109639792369039248057451976619839760817855201698449783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21689014826947690270692273418177796638656088798783294257303329668495621823408080928940158780052731908827813492004148089291444835318005164842706674221606569335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265639441821234384408550664764100164800608303158044054437206100602792057154417774654316850192325305638708519641477467598323302588387572987442844895722444603219800941488298096897940213259405412635532841957339498615))) (.split 26 (pinCover (nat_lit 311932737203134545705358261194202351379157865614805928079170522194026408479796343172725617061496315732701672776817191403582408613241509729573838058645317330959928001459766910000245204924361114209512728715796220023)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 115033430297289580495762994484761021332208806247653374875920419340277606401429291727610713704485702557244131328689496702949815526179134209482397498746165169074098186548840617335734206393238161271)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3260004793567980290595049364184944934987289331198994257306328097302467290426958450450652577141671073438608851638083440182228681273039350979633175291826785084166788274854954454593812250819009659155815865180477984758709949100352440053251063151549173359349403415292873591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737203134545705358261194202351370499354257803965371850658112326437138317261136698872755054716420803304536823971557632671962066223554994537932520484112971972720201221157882297567624593082750731825960715356279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737203134545705358261194202351370499354257803965371850658112326437138317261136698872755054716420803304536823971557632671962066490344038956346284137515881350178852599352393490101885566072536466745589601732727)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2051 3 68028160 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 2 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2051 3 68028164 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 21667281137219881774651994651142483644485243433795260614510567228888175283439354028847170034275268883982513926497425755526941178729884624021263034180614948215)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621621138961507715002870737823286973802160746649466504417645320955666121540460584289846776670904754161696044943753545645628182502338819354565310420601201454879574051493328474887266771429469454011349734096355491637036487451423541623))) (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109786768525811133685467716900151880997702365487031220916587041655846562256410117495)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207))) (.split 26 (pinCover (nat_lit 135279547573464888740482950729738255256139215254517023062549281833720537677743712907124592020256524074480742034892066995198601455066420287475258064353154639907298959963633450402914035047236437879)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906367370110817717886613135693010041419436983197773311589271793444602735330303200879134726296603010675055784011633676840132489112640517352852936301793286030967)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218486857051704920010150822817107490109723898480450118502473563055484438722586937207))) (.split 26 (pinCover (nat_lit 9382875371024153895482584550168262076709087335961045817005351128259848628602412951047136584898390135900436773184833690711735947788557550711)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109786768525811133685467716900151880999299830583472329701098716067049248661936538999)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269447567067653732274061382884989576909559760610152681313656620719177442189773758107176174025476303232990564424633623930363915062965468095344082466730362852667541331220142309095482455524226527414296611628863992664705405184706935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115203026720540384850923639532610432545990679573141100032912179122979452975361665159835844868023653623015877146218481299540715195255139774412212577679293203708458401029796833770005046414961870711))) (.split 26 (pinCover (nat_lit 9382875371024153895483531607574006892688108101873824056509882946416966065770114360255749328153039823588405467937807062332024214195373409399)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21689068812319356432844500402542711238385596992149176367074347183735019355109786768525811133685467716900151880997702365487031220916587041655846562256410117495)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668151748802712846190094875005309508756830983092349903924360240504962499435995243268360387473592352701855593052197177588812395324294174725944200201328568722906344278130230903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21689068812319356432844543688752646943737156276813908887359704292239646069759837061188373103736090527621797841393744637829172027903414737917133405352776238455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 114917874181937956091969950500678370174492285660592048508263621457667260947359842927434989043705269389184046565879409308717204712671828647586640416711494835785613623368183509525431222304869779319))) (.split 26 (pinCover (nat_lit 265907209923302670574074436005604614420232425870555400545582338927191213736413343971455007173267911182478637288832447706478730417881722911225174952578270339767392417323419392710861721796627268831864045215838963831)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887922496504339965041850944902891021331958853739736283438274533994031569171003011103774123052698927564084371303893259106947295245959153090637725827942588798964395392501548663)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 3824292344875587886760195633079199794664094337804334746386229461605506685229103474556394448954493191579595888570283301805055338329018466363039601757590352557043206990150382849857021252808505963168941047749986745762845329781422608588665080702472433722310178902234958711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1658522427413518538792060374089179419544073213704591674208100741605033166992178174184381640681531459849570479977473193893538546960427343769166681648987747525352716575665889999464817132034523887043074675127618360579148050201547491651335945719286663799)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 1658522427413518538792060374089179419544073213704591674208100741605033166992178174184381640681531459849570479977473193893538546960428448432194689681163331340794750933359626541146052898502456951568403563842367418466699897307659358498163934261006109303)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265659418311391873839338220437915690461729515342597256711083537429859681444757194405910598136192120165306958163364704035148684515528091921354383789545750161016627516874323272576542467390801857702963271587946104951))) (.split 26 (pinCover (nat_lit 9382851958601256739321900116518983874079434053714011787559318498675387112031359855133514262952324861855946655786585043794668082281392964727)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 49887798014712483742013753394760462926558555647204001696167295054384251370594214159034825407184197116004897135566761598523041305263906435471575306647833004232500009558573319799)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719267921424740144472206568274550117671145270437484368466068542511278316741637493293281487541650511938436649861505087123755259115034822229969101692851707293718905837006439398471109639792369039248057451976619839760817855201698449783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9382851958601256739321900116518983874079434053714011787559318498675387112031359855139644245115788417289380044053642605483884737112621253751)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21689014826947690270692273418177796638656088798783294257303329668495621823408080928940158779942791635796570129960873609479965976206806189481117134803411469687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311932737203134545705358261194202351370499354257803965371850658112326437138317261136698872755054716420803304536823971557632671962066223554994537932520484112971972720201221157882297567624593082750731825960715356279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2049 2 68028164 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 1 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2049 2 68028166 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 26 .skipTie (pinCover (nat_lit 115207482296941694606487666422322380050445786737682201516942196323124991651195613052587656058148271730840415038822925894086007186967168982110251309758174246547659483222289824904412996340138182519)))) (.split 19 (.split 26 .skipTie (pinCover (nat_lit 621644828869067633140493498562496471691325933273371807668837726148430415059686995998396797966931381385463513472247788769671372173282890478981442071009705167655370832208301231918491286010384440102684252160261209813380896007415400823))) (.split 26 (pinCover (nat_lit 9406134210201698271263054970500797370683766813953983505834011277722711317960549504383136008981498115173096547946742784951251887921774462071)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375))) (.split 26 (pinCover (nat_lit 311933399061865348755521454709257365922287874727652798883042700608430494445501320876369578757999413272527693565698154660310234192707873485840863255785941765614094009475925510122778857866948911844661149930034890871)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 57912559183599630906367370110817717886613135693010041419436983197773311589271793444602735330303204584425042784648355930780638769622954752265518928478160890019078349074004444791)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659877278669625515731164314649027118859771345163523758956692476105176001185857472375))) (.split 26 (pinCover (nat_lit 9382875371024153895482584550168262076709087335961045817005351128259848628709886574185036890335952116786070507636074609081100862221267829879)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 9406134210201698271267172809143871601176532377042543720463607333461529446948182552358873027921504629401073142304718535170129614314713121911)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 311933399061865348754951149632052508413027399371540250173782279483023969977409381156947623667417859418689402193443202899127932081426643476487188278783194386020156441548642416830562699621728849676900896884242057335)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115207482296941694606488032434023914675453629914793129025274562116242086607198161911564700564606416091957670130659871721158635790976153266244132206429340650391532041484015746819696608878232405879))) (.split 26 (pinCover (nat_lit 9382875371024153895483531607574006892688108101873824056509882946416966065877587179924629000673140660337581272381015421073704364906590045303)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 9406134210201698271263054970500797370683766813953983505834011277722711317960549504383136008981498115173096547946742784951251887921774462071)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668151748802712846190094875005309508754352287825373483021517504549416545916764114877423427685413888583674065876621082223205754228896505937797750345908328681632794975312873079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 21689068812319356432844543688752646943737156276813908887359704292239646069759837061188373103846030800653041203437019117640650887014613713278722944770971338103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 49839615836434787123569004498249290564388622086901099633693443582876083756674303972109112605440471491964242586518020477137700768178458968685127371642856048120582412816553674359))) (.split 26 (pinCover (nat_lit 265907209923302670574074436005604614420232425870555400545582338927191213736413343971455007173267911182478637288832447706478730417881722911225174952578270339767392417323419392710861721796627268831864010031466940535)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 135279547573464888740359285529001251281813719330770682266755665346900312744705923073386609700234880973570984917242793264845544085398387055166300465143523423006321766365444996834936946786017478519)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 719269447567067653731616544395189041219758864193270359712852254818199371754644959618948582946148342073490131956035700926481624316602115014141290545155186773635684793642281341536046626426495010631215992193515883774103473876896909687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265907209923302670574075279358659390468147549422581652877370664217617931886638122317729400747006072529246563085988243077077743759920813993206760552805389778711901866132180747850645419581887074093347251327501273207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265907209923302670574075279358659390468147549422581652877370664217617931886638122317729400747006072529246563085988161777244521742649466818383694190751829534036665460787703918945864585171698177126093945094704138359)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 265638809610545377457199273474335837999304791602227529332787145109357731471559625042886723411626960148605672127197378625421145241368495190050425288783840032647322378074199194408688143205012435249804065319524305015))) (.split 26 (pinCover (nat_lit 9373381046426549342247533252897183940595392377839280597471947473051754323291729264076167997027051099623584639370065213594305677635219424375)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 21613545158598798070430722338323184449087547604083784596383689887303397964170830490006413323589877742052529442125830873705330931653329657296861731088197748087)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 269583911536721067580030785443473563553895549638701737455314025143450188553457122702443586571245062204680710658616510255185133510193200414626271550691895430831244625015483189078487807804619618776809136304705046647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9373381046426549342247533252897183940595392377839280597471947473051754323295020273190810409111361037988699340538487010280314535704410522743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58654642850559051949380374510103903107299222352772858084842049484604867320279637095386293587224614555410283482776849666315095750798020324531782326974022651795749194965963703927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 612567432310295753582386599423236115395321890439423700999472981669543615684266139951929424609856546506736691268418792288349174844823362074178931730055930281072268259927682080633760062801954901527238713380302241875348157368085186935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 .skipTie (pinCover (nat_lit 115202187038113884910016115978339635269708110691426167956915500624388565230248559893751714679143655502728549914545953036197728412072743957055927428076352272681023892351634093229788663170582775671))) (.split 26 (pinCover (nat_lit 9382875371024153895483531607574006892688108101873824056509882946416966065770114360255749328153039823588405467937807062332024214195373409399)) (.done 7 .triv))) (.split 19 (.split 26 (pinCover (nat_lit 9406134210201698271263212580930490553361021155473212211401512712712492109829340845161018946717566145732901251078976017776473073836503336055)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 58668151748802712846190094875005309508754352287825373483021517504549416545916764114877423427685413888583674065876621082211137351844577631220096449374324493857105146786947860087)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9382875371024153895482584550168262076709087335961045817005351128259848628602412951053266567061853691333870161451891252400952602619785839735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9382875371024153895483531607574006892688108101873824056509882946416966065770114360261879310316503379021838856204864624021240869026601698423)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 265907209923302670574075279358659390468147549422581652877370664217617931886638122317729400747006072529246563085988243077077743759799427035568413919154281357361554533666773800317363275908418497830791701397450721399)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 26 (pinCover (nat_lit 9374110053383961122111632483547578035224606566852035150583634138314346846037119675108768944608651961186017275480886562118593114244385932407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2048 1 68028166 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 2048 1 68028167 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYY : AttachEnum :=
  (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 .skipTie (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257254306289055509388990442346315760040544438584295012998018387015676681984508944097919312320171459269725851092067600155289128425905468989811776657000911026633462028645180613245856316770944994491477258999499127))))) (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 115773331797745242360010210729670834366002596055328273397906949898066830797449947975693970321718099087287089915463653221413304831850309140429267092913249835300764976471250466726364738888709179255)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116914021494908753352341900505706622410176329269791028989744269710724186068011248832772519376697440259581863900722390058245460034572802942720115826511076405881182118889031431356015384765374924663))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867129315283734070828023468669622212912263146756046568970976673500017061787616675703)) (.done 7 .triv))))) (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257254306289055509388990442346315760042478594327016052941042183738433169791467640487251388949290952939561306057184436986272575507221386029153417514788275578887439095348880182116421778702940399837808983611083127)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 135252814522964783657174926908248094162747461543632649593708603684412814836823037812716322559950026132431036795999884685219811871211387431610391987261820743971897200890547454437615327187567642487))) (.split 26 (pinCover (nat_lit 1658522427413518538795092635988215317426116932384082467598765422121296805815212961473195875393542779477221020598760528068674583407779295570565536966363028584716551267468421968374618883449247351006500418272342160804012516023048263732760605988528196215)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546609271839892475269492911676616166422030119245685354631317194759969326061650437233884616517876416757539218085784716785124031596270329030506671470149305261284090125990557719175197009855550120069118801074897830875587328837945719))) (.split 26 (pinCover (nat_lit 266564726910998618911006877735793506340158068464655454268246297724331701843626597922577263798962742872077488574613642803314177068861717558653827252973232584846980221261757891812700899067349007696997054791765985399)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066900106018366940346328856035183252851272721978481770659828961421030225520785664895292291404460792872992029259650439293313584997378398106945143)) (.done 7 .triv)) (.done 7 .triv))))) (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257254306289055509388990442346315760042478594327016052941042183738433169791467640487251388949278678591760059543964858697344894813440294637901644636882246855987134247130709996214973293096150193000881375674435959)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1429864797702848280178004671597423763970211312867227687435994728472049586631956327456687066051799869439617610528680476769338945367369384442828997519991618177827403682515640480526482385982790941707344724677186899661580991192153678013825169166615710327))) (.split 26 (pinCover (nat_lit 115318869871361535320726855934084011185996190342445112459970931206108651277362269791888847213113739788005584226431342262175989327059235139502067672975031055220391465246694318920027252866728200055)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585379143094897307862884442112369056310426654321166949162091779562330123175817641202502282040751415158121502846069672652663640134078102753333900620784103642304687071262281470565344151312241637937651086131202167))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867129315283734070828023468669622212912263146756046568970976673500017061787616675703)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694241695263362979281715290157297146387145444505462877337874781024828731681720501879)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 3256992109947537424330039585151677591043210161385338698962274022853493749498278999114737116052507518319231005070349139730082368526466065769877830000920972508209626607414352855175430660793929325510947828236025844438573862729360534478174582178094813478399593680215346039))) (.split 26 (pinCover (nat_lit 1658522427413518538795092635988215317426116932384082467598765422121296805815212961473195875393542779477221020598760528068674583407779295570565536966362960166381806925817345252835593139983076483127268681738304794627511960547456852590142718168553032311)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417416858486745626814790769421852279398428006286039101708631808024720581491385753151616846620587357191038139121794003984734109165094762880834250212287676810871)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815270519448045583038587944345622336904212184123610726680108381026573690668209331177980648281630245202538709536198894005476163498773040659256755177934219348281207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257254306289055509388990442346315760042478594327016052940989003927736919580384105893700193695876620852571098610077167420647919958552452273396544388561777784396851057382917204244049378038978144565509009602316663)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 617072746112953868181852528582992664280616757616084534353254130028846396862605204401689024650900431698835321976606159090790694999009182781850308508440798981277659136173065972454721687376981020303579312608819513673931387800233445751))) (.split 26 (pinCover (nat_lit 115318869871361535320726855934084011185996190342445112459970931206108651277362259789878119014588407520639386930454180682181139115524036653359961456058719552724118706949980813892918481213541451639)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585195729992123297488758657399903431170808708116658391102924808668204157079131966524881857797195669751204807313617088923014103822284402288462858685133222883892044915243461443455246470054374121396172878532053111))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867129315283734070828023468669622212912263146756046568970976673500017061787616675703)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 620105008011989766108543825454395179487114611700621653660836732431236164402199273906351468534129636479999297865787379359970637315394531440567639125228424433124961636328654360151760637582181753184330404837305092685645203855712979319))) (.split 26 (pinCover (nat_lit 1658522427413518538795092635988215317426116932384082467598765422121296805815212961473195875393542726297410324348549444534081032212525881238478546758915916977470222317333014409660910761199320498372098917857867384389324209591173674690769569539884649079)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994561757028373781745873257892684032691015372698853573587816944202004551780563234620011590213188723873909100394859367118106079649333484952631075073532530956780261670490710687745911)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279547573464888748385854484858500802546403354694138582976955349876426435111487237686531096160626749798062394831718487936814385666859870672437812799095431047485930688039039635096549466435487607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 308584151838889273465531465215614564023160849764895855059853394994034146494320468224501042351450615383906363563071420299052099181211877744797312695870696073575424132797217156870545307161865565360965510679053338743))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244525428967576240845259852429811628079267055459488557017477262389279431032158512285703855328544167823485996490791389047)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754320067419328730239979349163121168320537419520834198404991593849160196466942617550762171881019228303486356782537441641344657200297976923511)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694212052488076514569492259902739097907549277760431602379261775143792304370209523319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240420864302651179156376446072124276042112898908865461137842223424166183071844671828805306768651092711203657155154282316821602327801289775136860723404292731569783)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 263 4 69076480 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYY = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYN : AttachEnum :=
  (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257254306289055509388990442346315760042478594327016052941042183738433169791467640487251388949290952939561306057184436986272575507221386029153417514788275578887439095348880182116421778702940399837808983611083127)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 266297610791512381528670579995203813435606243055538161177843012623520380773427710231266692843637332873707621500612362913338579620695387351395951632530877905433626379068287874629401758453801725973300907122800789623))) (.split 26 (pinCover (nat_lit 135279547573464888740359285529001251285743982035080721759863003779428207195846065291246496227630720277930138615124488162888487272034854899547955857137503207748259289528472523146110045708709136247)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115488179259142813601924144867830346784249984771937344476099594365096155980565513423260244068532549448448249680988245489643438452643637875949933607294582094012959413108108056961892708333783091063))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867125609993417582782678212944767454922985234623016753172947217517220207008832030583)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817643473148428209298114502912880733687862756008928639141684802870498576032237337597200581955203462147581683370277313519733426331326083499383)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1658194681168037309509831334009537057432372017939306905517957182793218351861800386654441062325703418874548622809284471959683771191681139915339280309650060714034786530736504941547709369520993072143770343434539397901425951899093741188872667535441529463))) (.split 26 (pinCover (nat_lit 1658522427413518538796608766937733266408684277767675727854854319867037938771566291220060091241598366883062449658952254489856653868384777863454465378077651383692892753105588742593594844677260129782350908520517173625960663247147715268644700108369234551)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821559961963731991656414468646634549147118381624924697780991532397808384529250048613561456566591948494970832169070550318084968563213687)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279547573464888748385854484858500802546403354694138582976955349876426435111487237686531096160622412117358100366341175780861385731716420599751724610983974946638691739310916769665262453422294903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 49837683538189197046870003646314016771193097782191304348993684416271573519464450009213946188162361452583357260297120532331949510890829213024050473188700325184354720774576211575))) (.split 26 (pinCover (nat_lit 135279547573464888749124056631203955566503574116050311129982132650165184468992927936084122430757513024605715554157189687623794944777298593091275615139450579660172600343843733612860854500513154935)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252814522964783664873223401881070539088995288024811268494492851580270554793763253537982720686958030138830140087558078529871780552302522178217117022987500528016797749958700985656710226534008695)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279547573464888749139549306925500988272037223763303661971001280506203165131011722106644857171067151970720059101307064681217847233353763514147283655697265718617132774235663694763657118729897847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252814522964783664996773054188421993958994902028677300073583522723179647678281521410975489722491813378524783281062854173617341935468336488396451601369544491764272115510697857841401185558398839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 615556615163435919240657156973107791732906925168652712085426885853760600437273739594729074278234495603796146651375827630925597388741020617827093901645855349572008343687457058725996465984705527587433367336209416245070237535524882807))) (.split 26 (pinCover (nat_lit 719269447567067653734246612345972834648379459793661460750904117451166075929346955844552405942851791338892058103050452474946661509170844137105109588447004111822875631748391565175823641518169759953158183512503717442411194506588195191)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066901617113956469174670017905986312487952165458309103154423301957254586926604583801635371777850976621313709628194213865959163983390182544115319)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817643473148428209298114502912880733687862756008928639141684802870498576032237337597200581955203462147581683370277313500843960435031874733431)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25438227104729559719523591822824770961394232804538310183727587237604248140383539149009342173651777970263974648926990885910692365639515764473658476848001189239)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656558136230961396849126627055799105301961843292661700002456427257449833298502841442840837595814704713489327162316135966803456650779564350271937056617565282006789482102261367)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 7 3 69076480 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY : AttachEnum :=
  (.split 8 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 7 3 69076736 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYN : AttachEnum :=
  (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620103504642510819829256318454298690191336679622388633749044058335942317436154956992093493859219825588204983236010027426455223820216248341926123493237352718691108753316824505551029376664921097338502688243165453824704785962745530743)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585185696148600844519133890491270610018471272770059367643885231295526051190121391491765924015960293780700194896863243454674034296366645663196478216476370942863226560570335684626162975447704081920477530328008823))) (.split 26 (pinCover (nat_lit 135247802084494351536009799693494848061714642480488774144155622619090084463577517852256698904140972720833286039130859841134141407612863047055235203871037097891422891359811975709300274596748068727)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 269585379143094897328483003564338283966555247237163445068871021206203859262878336609848230313748045265772138899106994405291164427003222565153381056298566807192674653291562705293152201299801440442883972883530385527))) (.split 26 (pinCover (nat_lit 115033430297289580486010785043084235191370468364677249255160966364419314407088788147186726593138658985012481483329171678651219415672442373046293551618756084545174877636692265281316248174461978487)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135279260537995362683131143874425268729764305440159076901689972896363420209852892880031179327637930461709100958229942546861079893491347341379801235100065131755699186478155808418366652462834648951)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 307258403026994330078965540643346913768543529487436036789972837624993702166164565904930595659736021579011555519074158221468329887680537874804727771469276099061948797295743557006225440478297614123497021492039911543))) (.split 26 (pinCover (nat_lit 1413801711799825057151659588466623546343372704630804383007970875342494611292962510182121636652532586542794651590264116869164780649132401377727164082331144256942673404417342285270759438868927404810409263050936743567215861415025936580842864048688204407)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169827202557202348452547350908358132331603626810274020581434881433484167331730063402720103007230258881713583365669447854538904198285319012431285499367117933340818625829429266936163609632736323154799136725558361131383)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589477977009768829382551416074154140645161128611149871567404035153020343703740293143691480113313574320061776225228609691366620350326191649032965456871921269343863)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1415877491364851056767930605525565484882202603077557242930744902633440137014634785537743194676862893830448757989362807856246095540316054387520709588446439064667485889094625244367528651298156959414730276900216166487157609696488001820240577955890203255))) (.split 26 (pinCover (nat_lit 135248071979078573419310396215604478462758518723959709494680250827124899786110990781369808565697643778008332137549626475153167928599656373072052272860553980163657668346430204666282966886766479223)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 1658191162123420357264169893247657353613831835532165603691072740592277480828022344486480084519134881609775477614649036309389924738401102417444228159704397715163404469766630620178177479579891939280018934397244101350186913834397767110117333797461625463)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279260537995362683131143874425268729764305440159076901689972896363420209852892880031179327637930461709100958229940181321420909081044447441108960445096053160538822349464965222147264241432790903)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 7554234685963939191968652397014203626774358261477843550019304203786425103948296362842566271046410188944490117492595788038965645994142478115689587285557209807316578465774434442145313514043674784112138298764815992167723754837062825314114983799939626986347073190948286961107634919245548663)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 58038264771195555359672144536276341121764297898198277490799602520833322227026457688972232419192072726344313736458840384675611882062713098654623576218609970035600184104132281975))) (.split 26 (pinCover (nat_lit 1658518908368901586448965702305069357187073844825964667804503260108551524598365853335305666532215173527135767387440014736443947667446523290684176902202583234061449904656975538262832259739579431353087708562042109824062620842568077917405213080763370103)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933582631579298623112257150254150827805050902158022139896129964770110180575835448295152010550440696450865272626973435875795581108389057554277748085597186188570594829125050646135898173341865958915764903339952247)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135279260537995362683131143874425268729764305440159076901689972896363420209852892880031179327637930461709100958229942546861079893491347341379801235100065131755699186478155808418366652462834648951)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169827202557202348452547350908358132331603626810274020581434881433484167331730063402720103007230258881713583365669447854538904198285319012431285499367117933340818625829429266936163609632736323154799136725558361131383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1637216787691806445514761902807021154143256517148904159428766034587163707251077379714197164693878946348732488584040387316547502411012281709324066819601237869600427371274825752045401782824510383245879545459850020012416081820509676216178363586552334967)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116914021494908753361280451285169617353563159947681526721060098417576186883615425230706194606956997032896277675845832860243832612299955235554300128478051434589362399560515378468858724436180797303))) (.split 26 (pinCover (nat_lit 719102094602098610273232336221875913027255954088244044610457683078633682361844221024160344473356669786414891625298726969162975493516464183688124310113351635566048500894825985818071110397281585824199179743824318164364688396041324919)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311871094985523921753546967108177196804690095974718349581854627360999060990742234967942236475391153542542893809081386999298034407498276783542560216509884174442367409180493647122930907816906388621583223751942670455)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1424289591652820504648557130012650995537299539523811911673223353314226535450911420864551268678069732946538185981426596378528453133242211790450581681579234340304303933029280893652205158546812962785781712526220319917215176212079149919457230681084529271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311871094985523921753546967108177196805184756777666365461403081813040760464715149331019042160098253576073051634533121802923636122513533563651263460026042683715410576091602540262586918047342669213085844121060444279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311871094985523921753546967108177196804690095974718349581854627360999060990742234967942236475391153542542893809081386999298034407498276783542560216509884174442367409180493647122930907816906388621583223751942670455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311933582631579298623112257150254150827805050902158022139896129964770110180622353126650240763619749844882358414935360791382026598668939204678335541352866658161234559010752931527069811818424294093406380820830226551)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 3 2 69076736 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY : AttachEnum :=
  (.split 2 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 3 2 69076740 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYN : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620105008011989766066257324537751827817256490642853818357661636155630596147954371242104713373987316116407492468252224395841115662633928702155409946401109343190504878675393845362936359499654076620210115238746410969328251565663914359)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 620105008011989766108543825454395179487114602255593904139502826399648471623477064097051089021506477652428617525419172873562572200193695401099440016889741899211859740287158908378190176656185243899099153682549334733832164443230833015))) (.split 26 (pinCover (nat_lit 115318869871361535320726855934084011185996190342445112459970931206108651277362269791888847213113739788005584226431342262175989327059235139502067672975031055220391465246694337809493184345308989303)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116914021494908753352341900505706622410176329269791028989744269710724186068011260046856680374467006107797439277289234118720571007496253421412263287314336933926414115026943206768712716388075046775))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867129315283734070828023468669622212912263146756046568970976673500017061787616675703)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 135252814522964783657175068488647709237004072584388606905930158232939593348035154314030974539978195721258218354801870327847265247372255051118709743095983758606270614008882245638383839687895680887))) (.split 26 (pinCover (nat_lit 1658522427413518538795092635988215317426116932384082467598765422121296805815212961473195875393542779477221020598760528068674583407779295570565536966363028584716551267468421968374618883449247351006500418272342160804012516023048263732760641172900219511)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417416858486745626816488250257241446280025271060906017176040578218629950221798836927127902552159514326323263430124968352207992059440761178045837897369836979831)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815270519448045583038587944345977244040430144755353286309768899145073912888148598545359757706776257920764010116085210698486100447281248896570219963507900670805879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1429864797702848280178004671597423763970211334645978895480500741679491647688164197464940348268028634594373597631421761455549080464837987382633510357857862107773434681842719095034605443541121704777827819231885215753041579764165446843577111561425128055))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244535430978304439370592119796008924056428635454338768552675748531385647948470014781976613625257672850594768143978137463)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446700570632116557410700624191627977149628225328496714940382927682393955725086902662641588293228298663885674661712843117611921169742509296617034983610740967031)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694241695263362979281715290157297146387145444505462877337874781024828731681720501879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 265187649400418012419239866515899377598294528072437322982272531435125541120793338911253839298094869010750825336925558370946416395858177634621310873843519198776328853366738854574468384553599395040689480113983654007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 617072746112953868181852528582992664280621854016781441203022205311497786581539420783040628887050545766240253784381414074466693430317125377161136276792915167423806626975064408082162200481311734695744310290024009211280332073322154359))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244525428967576240845259852429811628079267055459488557017477262389279431032158512285703855328544167823485996490791389047)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 114721657699900565810878549478262423601702663797125682249061011211351262287300396754263393035814628336116844334065971298783601900068847594746208896322707711029709467218728443539771122286995769207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994561757030290247039727946860619197126673477995022322645059667857039344042406715639976353302138710101538380237751519027301389414321649702638458757291253560111067336450376396310391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236450148014796550086972355926894051739864099127907918751073974543823856446078372978316331510323733652676504690694201155954480139805937521552643508175615795725943)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1415880957898854350182172868930842695356166724958394125769671746453299402975171643683361600073789053305063932472692003723560379569919629024308647215650557862449375036258294472318835677624619243287685513005005349356464247762096790087346594697673050743))) (.split 26 (pinCover (nat_lit 1431285030599434421891161728836914002624311052059979496409458155958971295823227337687375962994814567918670374816562344011419186178355929150545002527195634749853961363906823429449072744480756539560833260332655495320344176132813970573692246581419510391)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 114721657699900565810878549478262423601702663797125682249061011211351262287300396754263393035814628336116844333944584136246651434665676048115225348952154860756861028725042722351726817753768724343)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817643473148428209298114502912880733687862756008928639141684802870498576032237337597200581955203462147581683370277313519733426331326083499383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821559961963731991656414468646634549147118381624924697780991532397808384529250048613561456566591948494970832169070550318084968563213687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252814522964783664873223401881070539088995288024811268494492851580270554793763253537982720686958030138830140087558078529871780552302522178217117022987500528016797710344619728524541567200986999)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668186274428589667570005970451797273648179058664232164992619819224674898571098360624951562445428191769667683167560827082882465123037614169178470708536490367807121141781366391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 621621277767767233587831497348728633100090615870752921162176834726714334260772801493518178884749377229152279024817555760357908092902283376021330545712081646273652874300170339427634813502963818462934329035122649192278084799835998583))) (.split 26 (pinCover (nat_lit 58654501385677146594850560968931519357114387253860223104219797013851144999618723307999979044766754876286121434447044831950784882026998625507845589882548328551980078974800823927)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 115603735374494438013053978813706584260109534457661350236410054732219202769683752582608100896036067237868269504766057708132208596234370508202443040681937379443062567037601208575855258254800193399)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 311932737203134545723581403605904546328421721399204180036077350793515451688154896963443548630825081944798308159309592445313962530131578484360223596945506076025809107603650000750468147559514109051386304959324620919)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 266564065052267815879922284248247973015468239362406833303264452571269614650292941203635651316794353409186758537168816217568839769202958728237337809933987529805024597655177052628235649301307335294111988696990484599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433654439105170282262979019495941032701227826853414665582934064481224497154239977236671511314707051120897975299066312991441946561717471870355872188134105343065368856495735)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115603735374494438013052046544944625688123700382401419891814023313288535958844671453061720297300586189791222660873575747346052920815723608159646279662999765997028269296710032487793706910228809591)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433654439105170282262979019495941032701227826853414728017980964884208270766040042870522962517840515113424407522587274075865159175298644016880495000840517182021044435682935)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 1 1 69076740 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 1 1 69076742 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 620128697919549684203868456992530520074765910585997434539965649724257554291285820616885777152149765252564184273757630710229787010913991430528487257399644896187775372047811988285160983763543605261533799424124147184711657556457621879)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 620128697919549684246156312333907699768238500838802994302488259812499246527060622156689228841747204251852927801967565598810845921714061713939297564655275194197292754571845596790637333980807004054890365993592932458688929190399445367))) (.split 26 (pinCover (nat_lit 115318869871361535320726855934084011185996190342445112459970931206108651277362269791888847213113739788005584226431342262175989327059235139502067672975031055220391465246694318920027252866728200055)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 116913181812482253411471003286252799636635556489671733225809700061825363980479465236048902622763475163614570865817401183104699567322330138658344604487309737368005405183919572512421282230112880503))) (.split 26 (pinCover (nat_lit 115604022409963964071035815290349567002150968394759458286414965545176265850025876880636013146713423296685166298867129315283734070828023468669622212912263146756046568970976673500017061787616675703)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115212012929514007778651614139971446851976186488680432101394856662402447478948211894977771308703532420110807754765223492195188717959397550277577798932032371156650493341578432196781449596940322679))) (.split 26 (pinCover (nat_lit 1658522427413518538795092635988215317426116932384082467598765422121296805815213046180990656819080238668339064133463809011279679597721980374835355283888826787761380379229725042934739618049393277526167428883081020065589815080125139840353595445891631735)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417416858486745626816488250257241446280025271060906017176040578218629950221798836927127902552159514326323263430124968352207992059440761178045837897369836979831)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815270519448045583038587944345622336904212184123610726680108381026573690668209331180346187940614655505432648228473548974554758659137169350100025184298598149392247)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 1429919422910584236054199718003274826354242769149250097707964525202601299144249921623046453671591788573687861707524935090370051932906866871956579447551460018440896739470335892617315240401714756070582851850337172407262026731089561713219392325056203383))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244535430978304439370592119796008924056428635454338768552675748531385647948470014781976613625257672850594768143978137463)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173752824976838288207308699955594878446429877371708632956465153451584709819267625903165512693852107094959423290953304094835216457504198501729655)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694241695263362979281715290157297146387145444505462877337874781024828731681720501879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417416858486745626814790769421852279398428006286039101708631808024720581491385753151616846620587357191038139121794003984734109165094762880834250212287676810871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 617096436020513786319475289322202162169787040640686744454212678206016490031121798359348295200735284638618372703061034799092783219260428338406456936861865976088558718913068056408631778082576793843937818860212827768120712240745679223))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244525428967576240845259852429811628079267055459488557017477262389279431032158512285703855328544167823485996490791389047)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421184459175884630138515523198802213056364580818848911036576812820446959081223375881899869965242525089790917328285880784409299040244672001068241601282756970103)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994561757028373781745873257892684032691015372698853573587816944202004551780563234620011590213188723873909100394859367118106079649333484952631075073532530956780261670490710687745911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754320067419328730239979349163121168320537419520834198404991593849160196466942617550762171881019228303486356782537441641344657200297976923511)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 115207482296941694597798652452397757160251345501524521593784765030607347180688945340194939595257800948726342024882645988042942565608784479714652161375524453086017927064501472491532682106762299255))) (.split 26 (pinCover (nat_lit 311933399061865348754951149632052508413025467102778291597883032197879638954718068429182236942829963947457643552567576900772089008412607220933985428558603088470201192792795681938489627317710209329308457432901486711)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240421184459175884630138515523198802213056364580818848911036576812820446959081223372176609553477197179834066062570296602872276269224446642545085444746503972324983)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 25443270005807891817643473148428209298114502912880733687862756008928639141684802870498576032237337597200581955203462147581683370277313519733426331326083499383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 21630376918632173754461821559961963731991656414468646634549147118381624924697780991532397808384529250048613561456566591948494970832169070550318084968563213687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252814522964783664873223401881070539088995288024811268494492851580270554793763253537982720686958030138830140087558078529871780552302522178217117022987500528016797749958700985656710226534008695)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066901617113956469174670017905986312487952165458309103154423301957254586926604583801635371777850976621313709628194213865959163983390182544115319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 614037523065841427254483511457854756951208539542740885307435540880924122058369473145490522243353502489816606994709655381459383552360839661748864694363472383711473695484861883570925529661463442233985266837574466847086014829729679735))) (.split 26 (pinCover (nat_lit 1433353929711255219207756174249847396133555349801059845597147303328992365871122082621660072309300671418353357396577926387730986981998878959793679112968510964924310816650659769903505411417285340700992121538546671375514214030328278559601322526226582135)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 311933582631579298623112257150254150827805050902158022139896129964770110180575835448295152010550440696450865272626973435875795581108389057554277748085597186188570594829125050646135898173341865958915764903339952247)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 116913385022101209455338738563980779511868092810520683996536344425928221241260909239027829011515838956676238763562439587117742306904680619178645269975653670071427436881049185302665398093914048375)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169827202557202348452547350908358132331603626810274020581434881433484167331730063402720103007230258881713583365669447854538904198285319012431285499367117933340818625829429266936163609632736323154799136725558361131383)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 1637216787691806445514761902807021154143277786924813219258781161188431737483934312634544320493048657765610620971067565884636685629978196499797338487350437360494105009985516668140235080072046969781382556791788748809725343032099037591253858438486231671)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 269583262073987767785353852242580111328783847881036032836716746094368506378383193710814241485014388226313164287906849797290713265764415165108139703073695825626643796680159988887432468342185133782151524822631385207)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115006810238502994561880695461499512308773883852962128419691608621065797028996922575878863420201474922054131147015911383640610125499200420119494578471963688552507458321504166825538207930544097143)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 620100543494434276783004288644837232084469905185006160559585483318744506678332573361692854366283555283619404949955950033348541867724649711228882840349259980363243911170265875025739901644706836234016146359517273452402547434697263479))) (.split 26 (pinCover (nat_lit 115318869871361535312826082370246601387816140081833477119160532175333011501244535430978304439370592119796008924056428635454338768552675748531385647948470014781976613625257672850594768143978137463)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 114721657699900565810878549478262423601702663797125682249061011211351262287300396754263393035814628336116844334065971298783601900068847594746208896322707711029709467218728443539771122286995769207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58668151748802712849997927300213811177201936855977049887095056967789862958559040093939264895694244060803021963692018184095989421042114523100623241466565624221048119903122359927)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49876253404485240417416858486745626816488250257241446280025271060906017176040578218629950221798836927127902552159514326323263430124968352207992059440761178045837897369836979831)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 49752588203748236446700570632116557410700624191627977149628225328496714940382927682393955725086902662641588293228298663885674661712843117611921169742509296617034983610740967031)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 114721657699900565810882417789747865681588711390571195224674201055602189138739482365721144800581080288690232613959278399020331905153254127687231161171953383942157842688836162053215862917205919607)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 114721657699900565810882417789747865681588711390571195224674201055602189138739482365721144800581080288690232613837891236483381439750082581056247613801400533669309404195150440865171558383978874743)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 8 (.split 9 (.split 10 (.split 17 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 115496559928381015752522587299440445215063253038578041694801148676017118851970766167018191727354893207866565182543111518442049728488397832268922034407514806408275480637010438650127771233705658231)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 69076742 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 69076743 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 11 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 69078791 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 69144327 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNNYYYNNYYYPNNNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 102698759 sub_18NNNYYYNNYYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNNYYYNNYYYPNNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 104795911 sub_18NNNYYYNNYYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNNYYYNNYYYPNNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 121573127 sub_18NNNYYYNNYYYPNNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNNYYYNNYYYPNNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 129961735 sub_18NNNYYYNNYYYPNNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNNYYYNNYYYPNNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134156039 sub_18NNNYYYNNYYYPNNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNNN : AttachEnum :=
  (.split 14 sub_18NNNYYYNNYYYPNNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134172423 sub_18NNNYYYNNYYYPNNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNNN : AttachEnum :=
  (.split 13 sub_18NNNYYYNNYYYPNNNNNNNY sub_18NNNYYYNNYYYPNNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134180615 sub_18NNNYYYNNYYYPNNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNNN : AttachEnum :=
  (.split 15 sub_18NNNYYYNNYYYPNNNNNNY sub_18NNNYYYNNYYYPNNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134213383 sub_18NNNYYYNNYYYPNNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNNN : AttachEnum :=
  (.split 12 sub_18NNNYYYNNYYYPNNNNNY sub_18NNNYYYNNYYYPNNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217479 sub_18NNNYYYNNYYYPNNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNNN : AttachEnum :=
  (.split 7 sub_18NNNYYYNNYYYPNNNNY sub_18NNNYYYNNYYYPNNNNN)

private theorem sub_18NNNYYYNNYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217607 sub_18NNNYYYNNYYYPNNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNNN_ok_lit sub_18NNNYYYNNYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNNN : AttachEnum :=
  (.split 5 sub_18NNNYYYNNYYYPNNNY sub_18NNNYYYNNYYYPNNNN)

private theorem sub_18NNNYYYNNYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217639 sub_18NNNYYYNNYYYPNNN = true := by
  unfold sub_18NNNYYYNNYYYPNNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNNN_ok_lit sub_18NNNYYYNNYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPNN : AttachEnum :=
  (.split 3 sub_18NNNYYYNNYYYPNNY sub_18NNNYYYNNYYYPNNN)

private theorem sub_18NNNYYYNNYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217647 sub_18NNNYYYNNYYYPNN = true := by
  unfold sub_18NNNYYYNNYYYPNN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNNN_ok_lit sub_18NNNYYYNNYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYPN : AttachEnum :=
  (.split 6 sub_18NNNYYYNNYYYPNY sub_18NNNYYYNNYYYPNN)

private theorem sub_18NNNYYYNNYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217711 sub_18NNNYYYNNYYYPN = true := by
  unfold sub_18NNNYYYNNYYYPN
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPNN_ok_lit sub_18NNNYYYNNYYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYYP : AttachEnum :=
  (.split 4 sub_18NNNYYYNNYYYPY sub_18NNNYYYNNYYYPN)

private theorem sub_18NNNYYYNNYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYYNNYYYTrie [657159] 8 8 0 0 134217727 sub_18NNNYYYNNYYYP = true := by
  unfold sub_18NNNYYYNNYYYP
  exact sub_18NNNYYYNNYYYJoin sub_18NNNYYYNNYYYPN_ok_lit sub_18NNNYYYNNYYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNNYYYNNYYYTrie) [] sub_18NNNYYYNNYYYP))

private theorem sub_18NNNYYYNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657159 8 0 sub_18NNNYYYNNYYY = true := by
  exact sub_18NNNYYYNNYYYPin sub_18NNNYYYNNYYYP sub_18NNNYYYNNYYYP_ok_lit

private noncomputable def sub_18NNNYYYNNYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNNYYYNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657158 7 0 sub_18NNNYYYNNYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNYY : AttachEnum :=
  (.split 0 sub_18NNNYYYNNYYY sub_18NNNYYYNNYYN)

private theorem sub_18NNNYYYNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657158 7 1 sub_18NNNYYYNNYY = true := by
  unfold sub_18NNNYYYNNYY
  exact joinPieces sub_18NNNYYYNNYYN_ok_lit sub_18NNNYYYNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657156 6 1 sub_18NNNYYYNNYN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNNY : AttachEnum :=
  (.split 1 sub_18NNNYYYNNYY sub_18NNNYYYNNYN)

private theorem sub_18NNNYYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657156 6 3 sub_18NNNYYYNNY = true := by
  unfold sub_18NNNYYYNNY
  exact joinPieces sub_18NNNYYYNNYN_ok_lit sub_18NNNYYYNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657152 5 3 sub_18NNNYYYNNN = true := by decide +kernel

private noncomputable def sub_18NNNYYYNN : AttachEnum :=
  (.split 2 sub_18NNNYYYNNY sub_18NNNYYYNNN)

private theorem sub_18NNNYYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657152 5 7 sub_18NNNYYYNN = true := by
  unfold sub_18NNNYYYNN
  exact joinPieces sub_18NNNYYYNNN_ok_lit sub_18NNNYYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYYN : AttachEnum :=
  (.split 3 sub_18NNNYYYNY sub_18NNNYYYNN)

private theorem sub_18NNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657152 5 15 sub_18NNNYYYN = true := by
  unfold sub_18NNNYYYN
  exact joinPieces sub_18NNNYYYNN_ok_lit sub_18NNNYYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYY : AttachEnum :=
  (.split 7 sub_18NNNYYYY sub_18NNNYYYN)

private theorem sub_18NNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657152 5 143 sub_18NNNYYY = true := by
  unfold sub_18NNNYYY
  exact joinPieces sub_18NNNYYYN_ok_lit sub_18NNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNY : AttachEnum :=
  (.split 4 (.skipNonCanon false 26) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 1645504557321954879057137083625817328721771742698925592064491639)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNNYYNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 657024 5 23 sub_18NNNYYNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNY : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNNYYNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656912 5 14 sub_18NNNYYNNY = true := by decide +kernel

private def sub_18NNNYYNNNYYYYTrie : Trie := ⟨12252455917159879010482863868255687800208637694174535717538711559494792904411587247422363655114050101959992270857055044613400566274032683325859048014504918627358769534721382795129645155839975425659557486672315198786629219550420544831046683612994012582139816175010606196063354896217126281598179512357770388366140773330920804720017869951053699172641776867423459934100711842916315430270499363801359629015348630168693787374539767252066495615148764316798774543755281231330249116592404987560921122948452287829373168⟩

private theorem sub_18NNNYYNNNYYYYPin (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217727 e = true) :
    checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656911 8 0 (.pin (.branch (some sub_18NNNYYNNNYYYYTrie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private theorem sub_18NNNYYNNNYYYYJoin {v chosen cpop avail : Nat} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 (chosen ||| (1 <<< v)) (cpop + 1)
      (bitDiff avail (forbGet sub_18NNNYYNNNYYYYTrie v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

private noncomputable def sub_18NNNYYNNNYYYYPY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 32 1 16777432 sub_18NNNYYNNNYYYYPY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 64 1 8389008 sub_18NNNYYNNNYYYYPNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 16 1 33686536 sub_18NNNYYNNNYYYYPNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 128 1 4326144 sub_18NNNYYNNNYYYYPNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 256 1 2818561 sub_18NNNYYNNNYYYYPNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 8192 1 25221120 sub_18NNNYYNNNYYYYPNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 16384 1 12685312 sub_18NNNYYNNNYYYYPNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 4096 1 50859008 sub_18NNNYYNNNYYYYPNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 16777216 1 113246208 sub_18NNNYYNNNYYYYPNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 4194304 1 11567104 sub_18NNNYYNNNYYYYPNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 8388608 1 35652608 sub_18NNNYYNNNYYYYPNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 32768 1 2294272 sub_18NNNYYNNNYYYYPNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 2097152 1 1574403 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNY : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 33554432 1 67636227 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 1 (.split 2 (.split 3 (.split 9 (.split 10 (.split 17 (.split 18 (pinCover (nat_lit 21775382419802256782957907849883067528391559192360749409391664875333107761912022415738625111013948061158876848014414373251340493449633352285491944533371454839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 65536 1 394766 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 .skipTie (.split 19 .skipTie (pinCover (nat_lit 50579672855455000439036510097240180904016582062372203201621782934867105984235311935686156518838249645378907229130624095148532509791038980288949322418062320939983673682147935863)))) (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251139499627864845015741583760825607303713676117289748602372248601913406391795568222208907091125474240585938563721685653381143702547952336305996085449524855))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861342876349906653542036003461699552511006321246790906447560742576486799077297556780481717766047162099215015822239336090606489091963475019467355109644626576718365310256679287)) (.done 7 .triv)))) (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206476483655244303634815107453601692165112872429825243705533338167832327931107019605048867291186594466487430028672838426458036910629366745094683043017637606262391))) (.split 19 (pinCover (nat_lit 116913946303303786799999073222541045580011700019153538278614664943936673874472123369649202872792130926926778747903317125476339994556122737778449828846821223188981000403986625246531998269193586551)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476483655244303634815107453601692165112872429825243705533338176442896317878691134837320497881387432966355866180097118355132997244156011435355288416860873492087)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251139499627864845015741583760825607303713676117289748602372248601913406270408608324506589354658091435596927023307686005703966899381633375746516252461434487))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861342876349906653542036003461699552510983258180275209508296673816324836244236712815726283385467209339350419334251347089715404537061301347055433988843778026744920565619886455)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476483655244303634815107453601692165113516880248783808078105665953222982271851423701366097122338439873646707728537943854231192312166630985173718292030147593847)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251084811088581221286876591366859641932196440955811583745299837913830768528035161530663953862438014884478607632342898381759508658792386353087797279804425847))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861342876349906653542036003461699552511006321246790906447560742576486799077297556780481717766047162099215015822239336090606489091963475019467355109644626576718365310256679287)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674370968739350255448258202567994677028143558380475007383425740521350291693920025365107699548887779191)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 3280921601281896229904940366447877912401335273272957810294069363042862269967435625949645241351242512326264099498410639453347492828175495381928660330991343705150613754373175757733345599322561610536709957481931559448514329146094212089480222099390805915197692909805636471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674370968739350255326871242670292359291676175575485995843011740873673114890753706404548219715899688823)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251139499627864845015741583760825607303713676117289748602372248601913406391795568222208907091125474240585938563721685653381143702547952336305996085449524855))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861342876349906653542036003461699552511006321246790906447560742576486799077297556780481717766014019836841591983266952138478217908609578984644314373536216196636212884958873975)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278659689790866337615467146133768676056617122061563764335458586775195742462991707211639)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476483655244303634815107453601692165112872429825243705533338167832327931107019605048867291186594466487430028672838426458036910629366745094683043017637606262391)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674370968739350255448258202567994677028143558380475007383425740521350291693920025365107699548887779191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49961350625936206480251139499627864845015741583760825607303713676117289748602372248601913406391795568222208907091125474240585938563721685653381143702547952336305996085449524855))) (.split 19 (pinCover (nat_lit 612524376399075372842106542051751695517130982758215497227861342876349906653542874004244003026924033877548201025063337391286531816019127113289821234643449400991025112978648565702900229953751240270927242107075281619704834027884120439)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278659689790866337615467146133768676056617122061563764335458586775195742462991707211639)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49961350625936206476483655244303634815107453601692165112872429825243705533338167832327931107140958922592063575414161221069460223029806305851154813698764638312970008180157646455)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278538302830968635297730678750963687045076708061916087158655420456235182983158719121271)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674370968739350255448258202567994677028143558380475007383425740521350291693920025365107699548887779191)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115773336148894071764192046169860630400228741435269051122787940371777296606164043649732071172674438784234686278659689790866337615467146133768676056617122061563764335458586775195742462991707211639)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 49963282924181796552911164581883331551269360445171904752381666787218032926877179425893655495482290418903536023932138459837128799708611882748797819016193434476203268362937108087))) (.split 19 (pinCover (nat_lit 612548066306635290979719028931264215798259336917825897138463838320143286173796715223973034944550767148445670216980866623832762875635131271741257354209960151912660671273635479446620131149557338981391441145168345334581981831410747767)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410850381307027774560468971145779988245896825574268923968749502778738314300204567976855582697754851450379307624777713527)) (.done 7 .triv)) (.done 7 .triv))) (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 49963282924181796549574294734636245972750453775645465364875199289558543013578251381228862110825761050606731539820203918446459893657214671952025943262968033312735303969024575095)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410850381307027774560468971145779988124509865676566606232282119973749302759790568329178405894588532489819827791789623159)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410850381307027774560401155650443965034465237275925985529746927390537265066508246934441538933088101619744544181958281079)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115777791725295381519758371369519702602782331267253691271298596382860194750410850381307027774560468971145779988245896825574268923968749502778738314300204567976855582697754851450379307624777713527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 17 (.split 18 (.split 19 (pinCover (nat_lit 115782247301696691275324696569178774805335921099238331421303615775812259983340569612122974323971311882160608520753809862371051312598183844383621414648033861349306743987806042672817975989054277495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 8 1 921095 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 .skipTie (pinCover (nat_lit 115202744036219688180280033392439092040806768474280841189974214859498673823651785686765596811855478943590930880595430702143319152001525111993839251915583084254148853561616480223409394688232327031))) (.split 19 (pinCover (nat_lit 621619635953855557225359516942236486171683030817800944765926028582002223319481948548758209448280455667995278194034554781449809834541931617439879351772200518349578174089023952118810052196917206711687502261766778979930829921031555447)) (.done 7 .triv))) (.split 18 (.split 19 (pinCover (nat_lit 49961226144144350253455510154875635111397702364265864737826405319811829740049888192709247365730105942428527805786830872189456359838710450040186719895417646815130493674735339127)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 116343354190629403216087029781908749506589588901781307307832859876036148165300090147638579868588847785314287752243919924685365432899177324788328198465008475549216309650712972664951291350848964471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 268269509928935533861587752498836232095739581786797594397123998283971843259285829224131553677334186560405632757521930907179065582106158774323033003729569632458119166111801048050177299904208052703895940272662579319)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 116343354190629403216087029781908749506589588901781307307832859876036148165300090147638579868588847785314287752365306884583067750635644707593317210005422475196893486453879291625510771183837054839)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 116347539872446491088352641411340369136396296324832825352652606697520726312646239315313337560327688334096369099661445106342032997813883706289301011409972496291676266108266096532273326616536483703)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (pinCover (nat_lit 116347814050127487046063240671904250315102469079093876718514055001304715289273845182384523665224424841773469044703410212617141700971982584538721349459556342815859104888262630876552176315222001527)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 131072 1 790023 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 0 (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 .skipTie (.split 26 .skipTie (pinCover (nat_lit 265639441978151740433003150003163488708932511736294049843044916558491402935226977332630513190212610403703618372377989484619800506541508553703541929382245429328660271168051423433063294916519997862604597239310518391)))) (.split 20 (.split 26 .skipTie (pinCover (nat_lit 711546609271839892480529812226346977034527236355702902036367216884035583190735404172416259246678456248832251151227121144960470989849395916155242698291130986566299465387189632539239521149085281341994653682485744081895486783039605111))) (.split 26 (pinCover (nat_lit 311932737360051901750421566272945097388706768573227051300395182055733844796414037937357276846090128102729825798345919101674788886201931596775508363817954359812809183944570334285704342098380746972843748698372507767)) (.done 7 .triv)))) (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 620104984875521824227760125531028039870963150598218098156182261651998659767662471362037879359697526336354461215312002019709981645169587578150585246167692335270145201688643578398038248853232218700731655605107272609135808068747200887))) (.split 26 (pinCover (nat_lit 115318582903944064583748574301378010853210687258801818309516867146685685662307910894476618772406835980817509048293112373394478355055891208481112581216315024532433193338013205044268116927435507575)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 50629909926760137897992630304645297787999173791329511728349555077020543527211580323391130421390165548772083883944053824509720641810127554093234750312815461092030582247041205879)) (.done 7 .triv)) (.done 7 .triv)))) (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 268927026916631482238783776077086965640023109192077519853398126278545686222350733941246626299318335987365848108240466339721333829917372304163019676440690736618066623589408836843095698243107435668193335664338667639))) (.split 26 (pinCover (nat_lit 115318582903944064575461060463080697010945684533018579386123834746231171656638462009854996648014906458409891254998249770722203128894027137072747227889945349613028942812424524653098272255755028343)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169874606007421205687089843561029209885868091786288075552174788818884511036797333913348285038626419395878357752588936884597142340044400972956760438516929217208881087990285473996273241094168132956831697723741195012471)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815270519448045583038586270831289201103161146665488338726741613763317634929999886466166961687931787065779549059745248641280492806803951495971334489740596740097911)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 719125784510017046440333323174252404753073783925260335096058330377020634633599663781486943019589526578813264927507364770721240906563471733170426535927891531204893906806210732431215920668730375443647235307603456092915277426026809719))) (.split 26 (pinCover (nat_lit 25443201060131961884702264331165343233545590489519541181020861082820709175161218047517192360213128922535134717669981148250481743311026767185529382328216913271)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066901593446016214246248677240356350224597222925558855301687532170388919567733568292795065578206203516162570612009376623574538450432965881431671)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 50629909926760137897992630304645297787999173791329511728349555077020543527211580323391130421390165548772083883944053824509720641810127554093234750312815461092030582247041205879)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169827202557202348452547350908358132331595849794549558105872917217582260138167767695015471030886778543333570019191141479664376236425727617886286972030448891654639565302909724679166956034843302787347289152834463140215)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 311871095142441277798570421847614822261382352070717389931497149934366474296438265795461030283789479423289103174781444899302763199703933137714972346993218477951550166184777907584620507664478910631529508582391482487))) (.split 26 (pinCover (nat_lit 311932737360051901749566108657137811120494691598918669637939780342889884889867315016925698358863477749183357742608096360158790929253417565783673875859006262984367546320897624772302649728041842808639538079945787511)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 135252527555547312928762091815470262295262138314814745559614658261316590503771473946511045975757839697203116303866792476207939177024583133307628812764051877760837862099111700843502655412149487479)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 133541725247594204203362213297410815270631785300172409145759440786871043976108604395068278188845948828273617130856319800297235463178206479275696895000425223127725553118340856622325591283054348151)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 57914491452361589481843534087725066901617113962019929428745778508405616580180120836973728774096715984143776192911421780018689410983396130950712151955353916874320554411547821687)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252527555547312928762260873507751538830291366101662675374554776628172266428214022940489972193685080457157658396479267053426764393670425058602930756043678724469264213226061568307651898362890103)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 135252527555547312928510902331258648606539630155869526157634234337095895632647674235572710723930393535212925620536718930918119083988591854807140325487802148509952258907679162138259777268019824503))) (.split 26 (pinCover (nat_lit 311932737360051901749851261195740239879446293217114502594184081406042078099399944905457838597426719171545030857802194694028107599587029322989019290173174565811637378676678300590985332876829287005966178353953310839)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024381238529440639788257458313344445921324360106412451765612753946041275361718257456631818625146087858794275945390506646401733780993901166480100950911682167)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 50629909926760137897992630304645297787999173791329511728349555077020543527211580323391130421268806381291251600486560762660045090091193054233794974100517256569997928359144916599)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169874606007421205687089843561029209885868091786288075552174788818884511036797333913348285038626419395878357752588936884597142340044400972956760438516929217208881087990285473996273241094168132956831697723741195012471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024454555766049430766636059399566701195109189006458370430143216865155502780358363957101235463751396059323397572185824254972575757529116702469370315888854647)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979665915405897046008898729801241208340730268520323842406735968850204695317505121235603866577167722050670587008171255329010836489764773013140097101961480987018871)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 311871095142441277798534220849704762919110948864248405542465080241164477947660193921569946643188214065831298504986875310931375915359167542888043086537273675293298073193971176759291361138020939178686366862028245111))) (.split 26 (pinCover (nat_lit 135279260606047418004122705364562530231285717761053169567542507054786389454340550002803017878960324480430256298109956284617664397884606267055889129147315872242808330149995369892328081748562085751)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024382056889579608024988930536295041740285079489918355102470009372319927235807326418864523443154018713312128805865944175672442244143544854302256889302681207)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 269194774794872779557105273323307028080717709657180656088276247475548348438811725185567301981653623989667798389537427607135543883038909167690109243144620259985200238661441074678370866417995423391428649940043368567)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 50135128445699366175328034269763740931903249297244059082727022974613364147899335369340795273165057468980680403134782473090348180522524080345003694560768875290805168613437605495)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024454555766049430766636059399566701195109189006458370430143216865155502782496815846952135888511569050405918279188229223286868040422917412299706252317230711)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252527555547312928762260873507751538830291366101662675374554776628172266428214022940489972193685080457157658396479267053426764393670425058602930756043678724469264173611980311175483239029868407)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656433683951979666024454555766049430766636059399566701195109189006458370430143216865155502780358335008637214368507944084181321025023131308519538373169202098542966787283289719)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.split 1 (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 .skipTie (pinCover (nat_lit 311871847141849717770891997701769742276746845334344988453848262580471841254311423886882556552860375723891472933043089468809804196727382421312785298402153405915761417594011164945828987496119288833258517233679927415))) (.split 26 (pinCover (nat_lit 116918119127332344563966754198244457910917364494241501606189026900344373636377105371072720387442682255767868968891077264577459332807578880124947450332330835432877300101566600360446973932772460407)) (.done 7 .triv))) (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010528350826508464691779552636983167897451384124059390095185982612237592385963427011348918388754779613714193562224053183814643744211865495155123920874557482927735)) (.done 7 .triv)) (.done 7 .triv))) (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 50629911813770143357048382882272575728582809533686887998126901531575538485688377279981853986823569997992532556164000833719697625424208401958386230111542241305536141120411731575)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 710029599218078169874606007421205687089843561029209885868091786288075552174788818884511036797333913348285038626419395878357752588936884597142340044400972956760438516929217208881087990285473996273241094168132956831697723741195012471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010528350899825701300570531015584254119706657908888290141104647142700511500190845651426470394150522975570418949269132816439305862016457670456055983740393854535287)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 135252853683304248301645896958389574265959438400879030074334941929719577663620829103852019944535838469747456212815902423671240704454275592560943951271272481048135342708671486103945822102972860279)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010528350899825701300570531015584254119706657908888290141104647142700511500190724292258989561867065482508569273717413881939446422240245372251533951086505958246007)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))) (.split 2 (.split 9 (.split 10 (.split 11 (.split 18 (.split 19 (.split 20 (.split 26 (pinCover (nat_lit 58656575119321010528350899825701300570531015584254119706657908888290141104647142700511500190845649602349214920282539559349276742131854002758247139718648187979795826672515876471)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv))))

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 68947463 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 17 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 69078535 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN : AttachEnum :=
  (.split 3 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 69078543 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN : AttachEnum :=
  (.split 16 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 69144079 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN : AttachEnum :=
  (.split 25 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 102698511 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNNN : AttachEnum :=
  (.split 21 sub_18NNNYYNNNYYYYPNNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 104795663 sub_18NNNYYNNNYYYYPNNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNNN : AttachEnum :=
  (.split 15 sub_18NNNYYNNNYYYYPNNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 104828431 sub_18NNNYYNNNYYYYPNNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNNN : AttachEnum :=
  (.split 23 sub_18NNNYYNNNYYYYPNNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 113217039 sub_18NNNYYNNNYYYYPNNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNNN : AttachEnum :=
  (.split 22 sub_18NNNYYNNNYYYYPNNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 117411343 sub_18NNNYYNNNYYYYPNNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNNN : AttachEnum :=
  (.split 24 sub_18NNNYYNNNYYYYPNNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134188559 sub_18NNNYYNNNYYYYPNNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNNN : AttachEnum :=
  (.split 12 sub_18NNNYYNNNYYYYPNNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134192655 sub_18NNNYYNNNYYYYPNNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNNN : AttachEnum :=
  (.split 14 sub_18NNNYYNNNYYYYPNNNNNNY sub_18NNNYYNNNYYYYPNNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134209039 sub_18NNNYYNNNYYYYPNNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNNN : AttachEnum :=
  (.split 13 sub_18NNNYYNNNYYYYPNNNNNY sub_18NNNYYNNNYYYYPNNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217231 sub_18NNNYYNNNYYYYPNNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNNN : AttachEnum :=
  (.split 8 sub_18NNNYYNNNYYYYPNNNNY sub_18NNNYYNNNYYYYPNNNNN)

private theorem sub_18NNNYYNNNYYYYPNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217487 sub_18NNNYYNNNYYYYPNNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNNN : AttachEnum :=
  (.split 7 sub_18NNNYYNNNYYYYPNNNY sub_18NNNYYNNNYYYYPNNNN)

private theorem sub_18NNNYYNNNYYYYPNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217615 sub_18NNNYYNNNYYYYPNNN = true := by
  unfold sub_18NNNYYNNNYYYYPNNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNNN_ok_lit sub_18NNNYYNNNYYYYPNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPNN : AttachEnum :=
  (.split 4 sub_18NNNYYNNNYYYYPNNY sub_18NNNYYNNNYYYYPNNN)

private theorem sub_18NNNYYNNNYYYYPNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217631 sub_18NNNYYNNNYYYYPNN = true := by
  unfold sub_18NNNYYNNNYYYYPNN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNNN_ok_lit sub_18NNNYYNNNYYYYPNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYPN : AttachEnum :=
  (.split 6 sub_18NNNYYNNNYYYYPNY sub_18NNNYYNNNYYYYPNN)

private theorem sub_18NNNYYNNNYYYYPN_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217695 sub_18NNNYYNNNYYYYPN = true := by
  unfold sub_18NNNYYNNNYYYYPN
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPNN_ok_lit sub_18NNNYYNNNYYYYPNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYYP : AttachEnum :=
  (.split 5 sub_18NNNYYNNNYYYYPY sub_18NNNYYNNNYYYYPN)

private theorem sub_18NNNYYNNNYYYYP_ok_lit : checkAttachEnum 12 1 7 10 15 70 sub_18NNNYYNNNYYYYTrie [656911] 8 8 0 0 134217727 sub_18NNNYYNNNYYYYP = true := by
  unfold sub_18NNNYYNNNYYYYP
  exact sub_18NNNYYNNNYYYYJoin sub_18NNNYYNNNYYYYPN_ok_lit sub_18NNNYYNNNYYYYPY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYYY : AttachEnum :=
  (.pin (.branch (some sub_18NNNYYNNNYYYYTrie) [] sub_18NNNYYNNNYYYYP))

private theorem sub_18NNNYYNNNYYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656911 8 0 sub_18NNNYYNNNYYYY = true := by
  exact sub_18NNNYYNNNYYYYPin sub_18NNNYYNNNYYYYP sub_18NNNYYNNNYYYYP_ok_lit

private noncomputable def sub_18NNNYYNNNYYYN : AttachEnum :=
  (.skipNonCanon false 26)

private theorem sub_18NNNYYNNNYYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656910 7 0 sub_18NNNYYNNNYYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYYY : AttachEnum :=
  (.split 0 sub_18NNNYYNNNYYYY sub_18NNNYYNNNYYYN)

private theorem sub_18NNNYYNNNYYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656910 7 1 sub_18NNNYYNNNYYY = true := by
  unfold sub_18NNNYYNNNYYY
  exact joinPieces sub_18NNNYYNNNYYYN_ok_lit sub_18NNNYYNNNYYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656908 6 1 sub_18NNNYYNNNYYN = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNYY : AttachEnum :=
  (.split 1 sub_18NNNYYNNNYYY sub_18NNNYYNNNYYN)

private theorem sub_18NNNYYNNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656908 6 3 sub_18NNNYYNNNYY = true := by
  unfold sub_18NNNYYNNNYY
  exact joinPieces sub_18NNNYYNNNYYN_ok_lit sub_18NNNYYNNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNYN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656904 5 3 sub_18NNNYYNNNYN = true := by decide +kernel

private noncomputable def sub_18NNNYYNNNY : AttachEnum :=
  (.split 2 sub_18NNNYYNNNYY sub_18NNNYYNNNYN)

private theorem sub_18NNNYYNNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656904 5 7 sub_18NNNYYNNNY = true := by
  unfold sub_18NNNYYNNNY
  exact joinPieces sub_18NNNYYNNNYN_ok_lit sub_18NNNYYNNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNNNN : AttachEnum :=
  (.done 7 .triv)

private theorem sub_18NNNYYNNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656896 4 7 sub_18NNNYYNNNN = true := by decide +kernel

private noncomputable def sub_18NNNYYNNN : AttachEnum :=
  (.split 3 sub_18NNNYYNNNY sub_18NNNYYNNNN)

private theorem sub_18NNNYYNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656896 4 15 sub_18NNNYYNNN = true := by
  unfold sub_18NNNYYNNN
  exact joinPieces sub_18NNNYYNNNN_ok_lit sub_18NNNYYNNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYNN : AttachEnum :=
  (.split 4 sub_18NNNYYNNY sub_18NNNYYNNN)

private theorem sub_18NNNYYNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656896 4 31 sub_18NNNYYNN = true := by
  unfold sub_18NNNYYNN
  exact joinPieces sub_18NNNYYNNN_ok_lit sub_18NNNYYNNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYYN : AttachEnum :=
  (.split 7 sub_18NNNYYNY sub_18NNNYYNN)

private theorem sub_18NNNYYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656896 4 159 sub_18NNNYYN = true := by
  unfold sub_18NNNYYN
  exact joinPieces sub_18NNNYYNN_ok_lit sub_18NNNYYNY_ok_lit (by rfl)

private noncomputable def sub_18NNNYY : AttachEnum :=
  (.split 8 sub_18NNNYYY sub_18NNNYYN)

private theorem sub_18NNNYY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656896 4 415 sub_18NNNYY = true := by
  unfold sub_18NNNYY
  exact joinPieces sub_18NNNYYN_ok_lit sub_18NNNYYY_ok_lit (by rfl)

private noncomputable def sub_18NNNYN : AttachEnum :=
  (.split 8 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 1695353423214098870914404580386762727398956549013607)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 196159429426009895890026877145325679820611961149694410855)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv))) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 98082006274292039586738719855662246267971085122465693799)) (.skipNonCanon false 25)) (.skipNonCanon true 20)) (.done 7 .triv)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 411376139331798088395190676586942989307568833262589794287878263)) (.skipNonCanon false 26)) (.done 7 .triv)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,4),(1,17),(1,34),(1,136)])))

private theorem sub_18NNNYN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656384 3 447 sub_18NNNYN = true := by decide +kernel

private noncomputable def sub_18NNNY : AttachEnum :=
  (.split 9 sub_18NNNYY sub_18NNNYN)

private theorem sub_18NNNY_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 656384 3 959 sub_18NNNY = true := by
  unfold sub_18NNNY
  exact joinPieces sub_18NNNYN_ok_lit sub_18NNNYY_ok_lit (by rfl)

private noncomputable def sub_18NNNN : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 6 (.skipNonCanon true 10) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3180787400913749538612723990422848299936240311402599)) (.skipNonCanon false 26)) (.skipNonCanon true 10)) (.skipNonCanon true 10))) (.split 6 (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 98845962391926784606505003134754552276272674799668625511)) (.skipNonCanon false 26)) (.skipNonCanon true 10)) (.skipNonCanon true 10)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3070977442391955022420230040930138010147524555008114791)) (.skipNonCanon false 26)) (.skipNonCanon true 10)) (.done 7 .triv)) (.done 7 .triv)))) (.done 7 (.cover [(1,2),(1,17),(1,68),(1,136)]))) (.skipNonCanon false 10))

private theorem sub_18NNNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 655360 2 1023 sub_18NNNN = true := by decide +kernel

private noncomputable def sub_18NNN : AttachEnum :=
  (.split 10 sub_18NNNY sub_18NNNN)

private theorem sub_18NNN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 655360 2 2047 sub_18NNN = true := by
  unfold sub_18NNN
  exact joinPieces sub_18NNNN_ok_lit sub_18NNNY_ok_lit (by rfl)

private noncomputable def sub_18NN : AttachEnum :=
  (.split 11 sub_18NNY sub_18NNN)

private theorem sub_18NN_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 655360 2 4095 sub_18NN = true := by
  unfold sub_18NN
  exact joinPieces sub_18NNN_ok_lit sub_18NNY_ok_lit (by rfl)

private noncomputable def sub_18N : AttachEnum :=
  (.split 12 sub_18NY sub_18NN)

private theorem sub_18N_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 655360 2 8191 sub_18N = true := by
  unfold sub_18N
  exact joinPieces sub_18NN_ok_lit sub_18NY_ok_lit (by rfl)

noncomputable def sub_18 : AttachEnum :=
  (.split 14 sub_18Y sub_18N)

private theorem sub_18_ok_lit : checkAttachEnum 12 1 7 10 15 70 forb0Lit [] 0 27 655360 2 24575 sub_18 = true := by
  unfold sub_18
  exact joinPieces sub_18N_ok_lit sub_18Y_ok_lit (by rfl)

theorem sub_18_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 655360 2 24575 sub_18 = true := by rw [forb0Lit_eq]; exact sub_18_ok_lit

end CertAttachK12L27
