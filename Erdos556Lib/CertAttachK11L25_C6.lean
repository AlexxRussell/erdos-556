module

public import Erdos556Lib.OddAttachCertV3PartsCore
import Erdos556Lib.CertChordK12L29_T8

public section

open OddMidAttachV3

namespace CertAttachK11L25
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨2527415045870564035932198713303229135023066497310821104162993638365216674333322966511232266778526004470148687361010255624476934653105844729474763725413054302468488667097048559672169938801454767519543993674895790795242040921903226861001801789114786450884862010972316227606222010207644130296563200063820643793761193256248659544171590611022634707244742706792565925234357679953529998428061986399283080125604619536598143607838353419898660967550221215279495145014071956340752⟩

private theorem forb0Lit_eq : buildForb0 25 1 = forb0Lit := by rfl

private noncomputable def sub_6_part1 : AttachEnum :=
  (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 685383661348392386404500351770689606)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))) (.split 4 (.skipNonCanon false 24) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 685383188112076143857087107867672646)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812008413296047395768923759379381273755734)) (.skipNonCanon false 16)) (.skipNonCanon false 16)) (.skipNonCanon false 16))))) (.split 7 (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 170504644420237225009674237722206076998)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))) (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.skipNonCanon true 4))))) (.split 9 (.split 7 (.split 6 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 685383281889699091648694020431347782)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))) (.split 6 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 5318210375548522418157757483937497158)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))) (.split 4 (.skipNonCanon false 24) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 685383245076660767693974968191746118)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)) (.skipNonCanon true 3))))) (.split 7 (.split 6 (.skipNonCanon true 19) (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 49866900164445857300303136176457842758)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))))) (.split 6 (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 170851270861009131340545142491139604550)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))) (.skipNonCanon true 6)))))

private theorem sub_6_part1_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 430080 4 1791 sub_6_part1 = true := by decide +kernel

private noncomputable def sub_6_part3 : AttachEnum :=
  (.split 9 (.split 8 (.split 7 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812098634585572965686887405278294304030806)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812098634625979350386789981974437081120854)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.split 1 (.split 0 (pinCover (nat_lit 367962471235189371983238632017981884965519446)) (.skipNonCanon false 24)) (.skipNonCanon true 19))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 367962471566198447992405883413885657468633174)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon false 17)))) (.split 7 (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812184059632534341556004257317549515210838)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))) (.split 4 (.skipNonCanon false 24) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3222457681353889708186835972580143706515963990)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)) (.skipNonCanon true 3))))) (.split 8 (.split 7 (.split 5 (.skipNonCanon true 19) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812098634585421359135835202299446113534038)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))) (.split 5 (.skipNonCanon true 19) (.split 3 (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812109268449945649056439180998991265923158)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.split 1 (.split 0 (pinCover (nat_lit 91711814634286472088447497819115343980213239894)) (.skipNonCanon false 24)) (.skipNonCanon true 19))) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 367962482200022255663139904222660727676600406)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon false 17))))) (.split 7 (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812184059632541788482370384141554700779606)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))) (.split 5 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.skipNonCanon true 4))))))

private theorem sub_6_part3_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 427008 4 959 sub_6_part3 = true := by decide +kernel

private noncomputable def sub_6_part7 : AttachEnum :=
  (.split 6 (.skipNonCanon true 19) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 356812098966892420287382030744309419641077846)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))

private theorem sub_6_part7_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426880 6 71 sub_6_part7 = true := by decide +kernel

private noncomputable def sub_6_part9 : AttachEnum :=
  (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 6334967253283298863770213478394167366)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))

private theorem sub_6_part9_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426816 6 11 sub_6_part9 = true := by decide +kernel

private noncomputable def sub_6_part11 : AttachEnum :=
  (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 3211307308588795185131470205618232996876255318)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.split 1 (.split 0 (pinCover (nat_lit 11783713762911910036669672877730616444540995764326)) (.skipNonCanon false 24)) (.skipNonCanon true 19)))

private theorem sub_6_part11_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426760 6 7 sub_6_part11 = true := by decide +kernel

private def sub_6_part15_trie : Trie := ⟨9001678125825488199262770429685002603617337023363011447555414201531329178460284754980640663758711627486064747065781768902062807155155196924255960503035190968526860072287233302741076072193002709902281509575100920802358078244423026212845380574117949452783900469322740361960050867237003312061089281346976724485220339647684879163108541734925983492040191502741306538487788946025639520801595946041475341159892143201193026543489254665737560179886146491509558539874803089701944⟩

private noncomputable def sub_6_part18 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part18_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 16 1 108 sub_6_part18 = true := by decide +kernel

private noncomputable def sub_6_part20 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part20_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 32 1 200 sub_6_part20 = true := by decide +kernel

private noncomputable def sub_6_part22 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part22_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 64 1 385 sub_6_part22 = true := by decide +kernel

private noncomputable def sub_6_part24 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part24_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 8 1 34308 sub_6_part24 = true := by decide +kernel

private noncomputable def sub_6_part26 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part26_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 4096 1 27648 sub_6_part26 = true := by decide +kernel

private noncomputable def sub_6_part28 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part28_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 8192 1 51200 sub_6_part28 = true := by decide +kernel

private noncomputable def sub_6_part30 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part30_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 16384 1 164096 sub_6_part30 = true := by decide +kernel

private noncomputable def sub_6_part32 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part32_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 1024 1 264708 sub_6_part32 = true := by decide +kernel

private noncomputable def sub_6_part34 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part34_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 2048 1 131590 sub_6_part34 = true := by decide +kernel

private noncomputable def sub_6_part36 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part36_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 1048576 1 7077888 sub_6_part36 = true := by decide +kernel

private noncomputable def sub_6_part38 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part38_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 4194304 1 27262976 sub_6_part38 = true := by decide +kernel

private noncomputable def sub_6_part40 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part40_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 2097152 1 8913408 sub_6_part40 = true := by decide +kernel

private noncomputable def sub_6_part42 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part42_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 8388608 1 16908545 sub_6_part42 = true := by decide +kernel

private noncomputable def sub_6_part44 : AttachEnum :=
  (.done 6 .triv)

private theorem sub_6_part44_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 128 1 16941313 sub_6_part44 = true := by decide +kernel

private noncomputable def sub_6_part46 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 213677748167174926056133837809597253699918420255705962996195681806527539451173214755203349667428222248499939736072541281625572603543109088352060240599587918949691645824599883383215032166)) (pinCover (nat_lit 213677748167174926056133837809597253699918420255705962998981206240899496800280768426017106491841027997420465627592190874980114425956697987466245757549503228729252840068617979079926286182))) (.split 18 (pinCover (nat_lit 213677748167174926070868177773590256446156837961685173895587168638249238709048853723907118586468549418110011607133055835089097764054730503183426852092376635280676537803101209986698643302)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651937077012018219841945200923519160441874058871513721275168011144737844213847010084527881341225446499194827947788064990654816529287683152638625432733500886567101728614)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 213677748167174926056133837809597253699918420255705962996195681806527539451173214755203349667428326451563277718662520841599365022663447029107336964050409495074459128241688338644541179750)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 492707341835804508986932518105842714192016133888425776443351641682495294652355548032392418739720179425892279181142635489383796521123447460726395460060546047391296853659448360607648296815570076855065184358)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 213677748167174926056133837809597253699918420255705962996195681806527539451173214755203349667428222248499939736072486067653975526754149007284084539804689634825422914799341793257750333286)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 92668012194621473479737332438463239106043297807806539223593793588581352058422855336195664350272361943666762068295355044890783104077385079770244024443993630708803372646)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))

private theorem sub_6_part46_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 524288 1 459523 sub_6_part46 = true := by decide +kernel

private noncomputable def sub_6_part48 : AttachEnum :=
  (.split 0 (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 494026548547689795182600284155513822120941529577200116528127931481351445591843687679657155863579344610833693673333747219608891813044001086854282405596192067022446365813502971684433382229346183448601102438)) (pinCover (nat_lit 494026548547689795182549320654854989750209293077099349295471321105228992052257917688631038208673191611387185555607470807037706058137609975045472525742206824769042046614804310140923845255847968074600876134))) (.split 18 (pinCover (nat_lit 494026548547689795182600284155513822120941529577200116528127931481351445591843687679657155864780020634097085208758312931562714773755200381942289602011894871998935022823180597299037660501292502103396255846)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 1316796824258240516608186907919894262217349524797905042863368358764905563164578372256749897193244558689257918461697771151537156233320818220146284562051699833284445442494571139270296877281122628979097167918298533157999282534)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 494026548547689795182600284155513822120941529577200116528127931481351445591843687679657155863579344610833693673333851422672229795633980646828074824716530007777723089264324547809200864646434638709927250022)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1334008170717746276045352329027438498037013616147239727888070093469278657181383824389424042851748799801100821555347913557351625261869891620623609428201260319930307819587455488550189125224494462753820430289643161570864335206)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 494026548547689795182600284155513822120941529577200116528127931481351445591843687679657155863579344610833693673333747219608891813044001086854282405596192067022446365813502971684433382229346183448601102438)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 1 (.split 8 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 493566119340899268350573326573665197688418716868392647402051452213948078998414838752405213162602134800801326894671246682433619218580267806479679590304980619137657426038344175820945323989293478492370962534)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))

private theorem sub_6_part48_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 16777216 1 459523 sub_6_part48 = true := by decide +kernel

private noncomputable def sub_6_part51 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 .skipTie (pinCover (nat_lit 250848087480058679058549572220073379494429916817982358924065233218236378693799620086545125123830050631779436555828919853550531204691636554247804025699935486639306283930003168997764433766))) (.split 18 (pinCover (nat_lit 216707042693261794651875884264938326643610466691851423940421678445385463518696523505483735502257858736697552811012684884870043747611777343845522862760436455917364221104670504555107256166)) (pinCover (nat_lit 250848087480058679058549564700170223906824907550894698430334374160159264556349870256508453798041476724729879146729700983661074750460368571775237543863532772730953063773226787445438351206)))) (.split 17 (.split 18 (pinCover (nat_lit 498467375958451546267549542498580333435870094107545824354192274408778903128363030364388070960961868864549645864935390365704040365964219962398102015466943718755669035446087030053111349111207872068970416230)) (pinCover (nat_lit 498467375958451546267549542498580333435869865701998076488545837530975516092247905375736764592904287491961431843542592358891874144159855874482148810864071101404560424323302303480938417148138570088788854886))) (.split 18 (pinCover (nat_lit 498467375958451546267549542498580333435870094107545824354192274408778903128362986755352129829249606755386669078070856685632611066037535278222888757009903098341574129995360835085414059578439596309302282342)) (.done 6 .triv)))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146273335520406828046432643747110220111903754759500201843045326318089344596839169825717441261446886107433338726)) (pinCover (nat_lit 250848087480058679058549572220073379494429916817982358924065233218236378693799620086545125123830050631779436555828919853550531204691636554247804025699935486639306283930003168997764433766))) (.split 18 (pinCover (nat_lit 216707042693261794651875635100242454543000251708780020482173464433961809517283384124038020903782474135373484970587967436715516291664859078656299547380760018202060399917739650242992867174)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 498467375958451546267549542498580333435870094107545824354192274408778903128363030364388070960961868864549645864935390365704040365964219962398102015466943718755669035446087030053111349111207872068970416230)) (.done 6 .triv)) (.done 6 .triv)))) (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146531954930607301737146525271022981192617003807373679937868265586462914703787721738560558789257093583931115366)) (pinCover (nat_lit 250848087480058679058549572220073379494429916817982358924065233218236378693799878705955325597520764513303349316909633102598404682786459493516177595806884038552149401457813376474262210406))) (.split 18 (pinCover (nat_lit 216707042693261794651875884264938326643610466691851423940421678445385463518696782124893935975948572618221465572093398133917917225706600283113896432867385007830207338632480712031605032806)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 2650307164437674830841806181812204721364962614995294037352240837663780626482248591854529951148882242212622410836301890465984882385628416753483712904143106766929764732101947223678183484997593239154883421221566293206687306569779192006656985702)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146513611425543366970220128440273603317733203610769011728423501574839619378604991048221233492371958862919698278)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))) (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146236640102487172446682009151414455218629240883076923739784557355131768826329067173044527423275131996984248166)) (pinCover (nat_lit 250848144212582503758531042751111399720592543481393650085486466786063153754518629714853631061821217224582778982354718203543141517334811672050285616680178668181337280219134506969848809318))) (.split 18 (pinCover (nat_lit 216707042693261794651875884264938326643610466691851423940421678445385463518696486810065815846658108102101857046119410370993620469508516574882565286989926353264691307266498750444658165606)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 498467375958451546267549542498580333435870094107545824354192274408778903128363030364388070960961832169131726209335639731108344601070938546880644238468452701734767210333794908610361360287030066688608503910)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146568937040228457545402259400781903337719087376508766661648294417182629818168456567449929572454914663501727590)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1138091501435045287798328215441247495695656984255768380658760761710040730825655391380529186215694431117996089887825554301926832274336634514992672060943812020507916608292654411238438305520135667943770111532403727720845085030)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))) (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250763102660604103325402303156788853727982779861127124091440308101946066825385069024319210784512669749075819189344438025769066533193320465735482789104739726851780906980115120372429293160806)) (pinCover (nat_lit 1333737202270390583999329451501304303704353976047251410918323476850037825969361714795987194183567087321054438771624248006990001682185331899210470898239003246703930970281837690106928166664865545969000363136882949094680627558))) (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250728968607757604154323860764094837887233966285654978337168999628629257749790842053024803904137652486231256088820336461163352289003663235113530241854902962058833580734614007414290719508838)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 498467375958451546267549015831244793395290429400993544949335097800316165435678689798992333470005253897883242107351432118243540443646928140686419473475090413506960416556839978884387589332790544289357695078)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250763102660604103325402303156788853727982779861127124091440308779528434835389882950032401518102985573190619227732687792534081689459256482954612259923680427559947875761107446021371555023206)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250763102660604103325402303156788853727982779861127124091440308101946066825385069282938620984986360462957343102105518739018114406671415288674751162674846675403693750097642930579905790937446)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250763102660604103325402303156788853727982779861127124091440308101946066825385068987623792864857069998441223493579544747857499643812556690531590504370710058844615771158360972220483775826278)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))))

private theorem sub_6_part51_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 3 2 492292 sub_6_part51 = true := by decide +kernel

private noncomputable def sub_6_part52 : AttachEnum :=
  (.split 2 (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146273335520406828046432643747110220111896853118465702947815078260145095255057151035640366275440834837520516966)) (pinCover (nat_lit 250848087480058679058549572220073379494429916817982358924065233218236378693799620086545125123830050631779436555828912951909496705796406306189859776358153467849229208943997117727851612006))) (.split 18 (pinCover (nat_lit 216707042693261794651875884264938326643610466691851423940421678445385463518696523505483735502257858736697552811012677983229009248716547095787578613418654437127287146118664453285194434406)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 498467698614252024509195404802236288560472590556665856972350564969273768965102855362052844659115885229055038210519523410300525377869417858069077251895152249510656428627150400811048618972070747748789454950)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146273335520406828046432643747110220111896853118465702947815078260145095255057151035640366275440834837520516966)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146531954930607301737146525271022981192610102166339181042638017528518665362005702948483483803251042314018293606)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216707042693261794651875891784841482231215475958939084434152537503462577656146236640102487172446682009151414455218622716687055030904135655782941129898327206070428943535001345699335047014)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152212272126562291588105590718314250763102660604103325402303156788853727982779861127124091440308101946066825385069024319210784512669749075819189344437636257764823339656435646356604330632640836010258759352113468554184034662)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))

private theorem sub_6_part52_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 1 1 492292 sub_6_part52 = true := by decide +kernel

private noncomputable def sub_6_part50 : AttachEnum :=
  (.split 1 sub_6_part51 sub_6_part52)

private theorem sub_6_part50_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 1 1 492294 sub_6_part50 = true := by
  unfold sub_6_part50
  exact joinAttachSplit sub_6_part52_ok_lit sub_6_part51_ok_lit (by rfl)

private noncomputable def sub_6_part53 : AttachEnum :=
  (.split 1 (.split 2 (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216706005330198720097914953862747720786185143009629430167404968771448338516300333449099032349387312088097957011430685771347716664888969526555935564631842819971961495070302313516780160870)) (pinCover (nat_lit 250847552834833709101510056857951782079806516715809735402074389652852440630623898334240196218200133533273696123624298276319181489177696725564797596730032889171158009003785103321406310246))) (.split 18 (pinCover (nat_lit 216706005330198720097914946342844565198580133742541769673674109713371224378850583619062361023598738181048399602331466901458260210657701544083369082795440106063608274913525931964454078310)) (.done 6 .triv))) (.split 17 (.split 18 (pinCover (nat_lit 498464983962084539303048612462901824427280375455894060504072046921821575931511508343140675735019844930558822641904095380518693851890859196741494724581372739317399309015673953767320225260109949422326057062)) (.done 6 .triv)) (.done 6 .triv))) (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216706005330198720097914953862747720786185143009629430167404968771448338516300333449099032349387312088097957011430685771347716664888969526555935564631842819971961495070302313516780160870)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216706005330198720097914953862747720786185143009629430167404968771448338516300592068509232823078025969621869772511399020395590142983792465824309134738791371884804612598112520993277937510)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216706005330198720097914953862747720786185143009629430167404968771448338516300296753681112693787561453502261246537411257471293386785708757592977988861332717319288581232130559406331070310)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 1152206756558461364025578446109595651010879881946350240586384547959525821432837443998024453532120884285309676484476054260078930109136809684415410971622265984036722173461853850504704609574428923578680638993851233856467831142)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv))) (.split 2 (.split 8 (.split 9 (.split 15 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 216714304361460147284568530945505354368996991497111480715755609625439778907615781332410094606212582438741507814195518196842900473696683797820723434530542462436308642712288829068165711718)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))

private theorem sub_6_part53_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 492294 sub_6_part53 = true := by decide +kernel

private noncomputable def sub_6_part49 : AttachEnum :=
  (.split 0 sub_6_part50 sub_6_part53)

private theorem sub_6_part49_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 492295 sub_6_part49 = true := by
  unfold sub_6_part49
  exact joinAttachSplit sub_6_part53_ok_lit sub_6_part50_ok_lit (by rfl)

private noncomputable def sub_6_part47 : AttachEnum :=
  (.split 24 sub_6_part48 sub_6_part49)

private theorem sub_6_part47_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 17269511 sub_6_part47 = true := by
  unfold sub_6_part47
  exact joinAttachSplit sub_6_part49_ok_lit sub_6_part48_ok_lit (by rfl)

private noncomputable def sub_6_part45 : AttachEnum :=
  (.split 19 sub_6_part46 sub_6_part47)

private theorem sub_6_part45_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 17793799 sub_6_part45 = true := by
  unfold sub_6_part45
  exact joinAttachSplit sub_6_part47_ok_lit sub_6_part46_ok_lit (by rfl)

private noncomputable def sub_6_part43 : AttachEnum :=
  (.split 7 sub_6_part44 sub_6_part45)

private theorem sub_6_part43_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 17793927 sub_6_part43 = true := by
  unfold sub_6_part43
  exact joinAttachSplit sub_6_part45_ok_lit sub_6_part44_ok_lit (by rfl)

private noncomputable def sub_6_part41 : AttachEnum :=
  (.split 23 sub_6_part42 sub_6_part43)

private theorem sub_6_part41_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 26182535 sub_6_part41 = true := by
  unfold sub_6_part41
  exact joinAttachSplit sub_6_part43_ok_lit sub_6_part42_ok_lit (by rfl)

private noncomputable def sub_6_part39 : AttachEnum :=
  (.split 21 sub_6_part40 sub_6_part41)

private theorem sub_6_part39_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 28279687 sub_6_part39 = true := by
  unfold sub_6_part39
  exact joinAttachSplit sub_6_part41_ok_lit sub_6_part40_ok_lit (by rfl)

private noncomputable def sub_6_part37 : AttachEnum :=
  (.split 22 sub_6_part38 sub_6_part39)

private theorem sub_6_part37_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 32473991 sub_6_part37 = true := by
  unfold sub_6_part37
  exact joinAttachSplit sub_6_part39_ok_lit sub_6_part38_ok_lit (by rfl)

private noncomputable def sub_6_part35 : AttachEnum :=
  (.split 20 sub_6_part36 sub_6_part37)

private theorem sub_6_part35_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33522567 sub_6_part35 = true := by
  unfold sub_6_part35
  exact joinAttachSplit sub_6_part37_ok_lit sub_6_part36_ok_lit (by rfl)

private noncomputable def sub_6_part33 : AttachEnum :=
  (.split 11 sub_6_part34 sub_6_part35)

private theorem sub_6_part33_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33524615 sub_6_part33 = true := by
  unfold sub_6_part33
  exact joinAttachSplit sub_6_part35_ok_lit sub_6_part34_ok_lit (by rfl)

private noncomputable def sub_6_part31 : AttachEnum :=
  (.split 10 sub_6_part32 sub_6_part33)

private theorem sub_6_part31_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33525639 sub_6_part31 = true := by
  unfold sub_6_part31
  exact joinAttachSplit sub_6_part33_ok_lit sub_6_part32_ok_lit (by rfl)

private noncomputable def sub_6_part29 : AttachEnum :=
  (.split 14 sub_6_part30 sub_6_part31)

private theorem sub_6_part29_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33542023 sub_6_part29 = true := by
  unfold sub_6_part29
  exact joinAttachSplit sub_6_part31_ok_lit sub_6_part30_ok_lit (by rfl)

private noncomputable def sub_6_part27 : AttachEnum :=
  (.split 13 sub_6_part28 sub_6_part29)

private theorem sub_6_part27_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33550215 sub_6_part27 = true := by
  unfold sub_6_part27
  exact joinAttachSplit sub_6_part29_ok_lit sub_6_part28_ok_lit (by rfl)

private noncomputable def sub_6_part25 : AttachEnum :=
  (.split 12 sub_6_part26 sub_6_part27)

private theorem sub_6_part25_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554311 sub_6_part25 = true := by
  unfold sub_6_part25
  exact joinAttachSplit sub_6_part27_ok_lit sub_6_part26_ok_lit (by rfl)

private noncomputable def sub_6_part23 : AttachEnum :=
  (.split 3 sub_6_part24 sub_6_part25)

private theorem sub_6_part23_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554319 sub_6_part23 = true := by
  unfold sub_6_part23
  exact joinAttachSplit sub_6_part25_ok_lit sub_6_part24_ok_lit (by rfl)

private noncomputable def sub_6_part21 : AttachEnum :=
  (.split 6 sub_6_part22 sub_6_part23)

private theorem sub_6_part21_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554383 sub_6_part21 = true := by
  unfold sub_6_part21
  exact joinAttachSplit sub_6_part23_ok_lit sub_6_part22_ok_lit (by rfl)

private noncomputable def sub_6_part19 : AttachEnum :=
  (.split 5 sub_6_part20 sub_6_part21)

private theorem sub_6_part19_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554415 sub_6_part19 = true := by
  unfold sub_6_part19
  exact joinAttachSplit sub_6_part21_ok_lit sub_6_part20_ok_lit (by rfl)

private noncomputable def sub_6_part17 : AttachEnum :=
  (.split 4 sub_6_part18 sub_6_part19)

private theorem sub_6_part17_ok_lit : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554431 sub_6_part17 = true := by
  unfold sub_6_part17
  exact joinAttachSplit sub_6_part19_ok_lit sub_6_part18_ok_lit (by rfl)

private theorem sub_6_part15_branch (e : AttachEnum)
    (h : checkAttachEnum 11 1 6 26 15 64 sub_6_part15_trie [426759] 8 8 0 0 33554431 e = true) :
    checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426759 8 0 (.pin (.branch (some sub_6_part15_trie) [] e)) = true := by
  rw [checkAttachEnum.eq_def]
  exact h

private noncomputable def sub_6_part15 : AttachEnum :=
  (.pin (.branch (some sub_6_part15_trie) [] sub_6_part17))

private theorem sub_6_part15_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426759 8 0 sub_6_part15 = true := sub_6_part15_branch sub_6_part17 sub_6_part17_ok_lit

private noncomputable def sub_6_part54 : AttachEnum :=
  (.skipNonCanon false 24)

private theorem sub_6_part54_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426758 7 0 sub_6_part54 = true := by decide +kernel

private noncomputable def sub_6_part14 : AttachEnum :=
  (.split 0 sub_6_part15 sub_6_part54)

private theorem sub_6_part14_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426758 7 1 sub_6_part14 = true := by
  unfold sub_6_part14
  exact joinAttachSplit sub_6_part54_ok_lit sub_6_part15_ok_lit (by rfl)

private noncomputable def sub_6_part55 : AttachEnum :=
  (.skipNonCanon true 19)

private theorem sub_6_part55_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426756 6 1 sub_6_part55 = true := by decide +kernel

private noncomputable def sub_6_part13 : AttachEnum :=
  (.split 1 sub_6_part14 sub_6_part55)

private theorem sub_6_part13_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426756 6 3 sub_6_part13 = true := by
  unfold sub_6_part13
  exact joinAttachSplit sub_6_part55_ok_lit sub_6_part14_ok_lit (by rfl)

private noncomputable def sub_6_part56 : AttachEnum :=
  (.skipNonCanon false 17)

private theorem sub_6_part56_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426752 5 3 sub_6_part56 = true := by decide +kernel

private noncomputable def sub_6_part12 : AttachEnum :=
  (.split 2 sub_6_part13 sub_6_part56)

private theorem sub_6_part12_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426752 5 7 sub_6_part12 = true := by
  unfold sub_6_part12
  exact joinAttachSplit sub_6_part56_ok_lit sub_6_part13_ok_lit (by rfl)

private noncomputable def sub_6_part10 : AttachEnum :=
  (.split 3 sub_6_part11 sub_6_part12)

private theorem sub_6_part10_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426752 5 15 sub_6_part10 = true := by
  unfold sub_6_part10
  exact joinAttachSplit sub_6_part12_ok_lit sub_6_part11_ok_lit (by rfl)

private noncomputable def sub_6_part8 : AttachEnum :=
  (.split 6 sub_6_part9 sub_6_part10)

private theorem sub_6_part8_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426752 5 79 sub_6_part8 = true := by
  unfold sub_6_part8
  exact joinAttachSplit sub_6_part10_ok_lit sub_6_part9_ok_lit (by rfl)

private noncomputable def sub_6_part6 : AttachEnum :=
  (.split 7 sub_6_part7 sub_6_part8)

private theorem sub_6_part6_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426752 5 207 sub_6_part6 = true := by
  unfold sub_6_part6
  exact joinAttachSplit sub_6_part8_ok_lit sub_6_part7_ok_lit (by rfl)

private noncomputable def sub_6_part57 : AttachEnum :=
  (.split 7 (.split 6 (.skipNonCanon true 19) (.split 4 (.skipNonCanon false 24) (.split 2 (.split 1 (.split 0 (pinCover (nat_lit 357509082346437599014528180387818017536344150)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19)))) (.split 6 (.split 4 (.skipNonCanon false 24) (.split 3 (.split 1 (.split 0 (pinCover (nat_lit 176486535545134744565749413934914863174)) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.skipNonCanon true 19))) (.split 4 (.skipNonCanon false 24) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 6 .triv) (.split 5 (.done 6 .triv) (.split 6 (.done 6 .triv) (.split 7 (.done 6 .triv) (.split 13 (.done 6 .triv) (.split 14 (.done 6 .triv) (.split 12 (.done 6 .triv) (.split 8 (.done 6 .triv) (.split 22 (.done 6 .triv) (.split 23 (.done 6 .triv) (.split 21 (.done 6 .triv) (.split 20 (.done 6 .triv) (.split 10 (.done 6 .triv) (.split 11 (.done 6 .triv) (.split 19 (.done 6 .triv) (.split 24 (.done 6 .triv) (.split 0 (.split 1 (.split 2 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 40658044936821336727702784857699436094783244925873249502902119839525532683665403691550173580061048051394691804075842418283771710838206131053616432486)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.split 18 (.done 6 .triv) (.split 1 (.split 2 (.split 3 (.split 9 (.split 15 (.split 16 (.split 17 (pinCover (nat_lit 40659706390504209448819143740975547754721844743118365691276172089966674520576434317628686867592317807766719992352667421529633467912571732091843183974)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))))))))))))))))))))) (.skipNonCanon false 24)) (.skipNonCanon true 19)) (.split 1 (.split 0 (.pin (.branch none [] (.split 4 (.done 6 (.cover [(1,72),(1,9248),(1,32768)])) (.split 5 (.done 6 .triv) (.split 6 (.done 6 .triv) (.split 13 (.done 6 .triv) (.split 14 (.done 6 .triv) (.split 12 (.done 6 .triv) (.split 20 (.done 6 (.cover [(1,512),(1,2359296),(1,4720640)])) (.split 21 (.done 6 .triv) (.split 22 (.done 6 .triv) (.split 23 (.done 6 .triv) (.split 8 (.done 6 (.cover [(1,512),(1,32769),(1,131200),(1,16777216)])) (.split 24 (.done 6 .triv) (.split 7 (.done 6 (.cover [(1,2),(1,512),(1,65536),(1,32769),(1,262144)])) (.split 10 (.done 6 (.cover [(1,512),(1,2050),(1,262152),(1,524288)])) (.split 19 (.done 6 .triv) (.split 11 (.done 6 (.cover [(1,4),(1,512),(1,131072),(1,9),(1,262144)])) (.split 0 (.split 1 (.split 2 (.split 9 (.split 16 (.split 17 (.split 18 (pinCover (nat_lit 7609351660869431932302232586583922131468491680161366019907572963880951982587675737726932925093888510426866778982)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.split 18 (.done 6 .triv) (.split 1 (.split 2 (.split 3 (.split 9 (.split 15 (.split 16 (.split 17 (pinCover (nat_lit 17633293842173992865222122396880292707622774551286696889035106112854001638577137806362407506104706418258893510428826946637379208294)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)) (.done 6 .triv)))))))))))))))))))))) (.skipNonCanon false 24)) (.skipNonCanon true 19))) (.skipNonCanon true 3)))))

private theorem sub_6_part57_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426496 4 223 sub_6_part57 = true := by decide +kernel

private noncomputable def sub_6_part5 : AttachEnum :=
  (.split 8 sub_6_part6 sub_6_part57)

private theorem sub_6_part5_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 426496 4 479 sub_6_part5 = true := by
  unfold sub_6_part5
  exact joinAttachSplit sub_6_part57_ok_lit sub_6_part6_ok_lit (by rfl)

private noncomputable def sub_6_part58 : AttachEnum :=
  (.skipNonCanon true 9)

private theorem sub_6_part58_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 425984 3 511 sub_6_part58 = true := by decide +kernel

private noncomputable def sub_6_part4 : AttachEnum :=
  (.split 9 sub_6_part5 sub_6_part58)

private theorem sub_6_part4_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 425984 3 1023 sub_6_part4 = true := by
  unfold sub_6_part4
  exact joinAttachSplit sub_6_part58_ok_lit sub_6_part5_ok_lit (by rfl)

private noncomputable def sub_6_part2 : AttachEnum :=
  (.split 10 sub_6_part3 sub_6_part4)

private theorem sub_6_part2_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 425984 3 2047 sub_6_part2 = true := by
  unfold sub_6_part2
  exact joinAttachSplit sub_6_part4_ok_lit sub_6_part3_ok_lit (by rfl)

noncomputable def sub_6 : AttachEnum :=
  (.split 12 sub_6_part1 sub_6_part2)

private theorem sub_6_ok_lit : checkAttachEnum 11 1 6 26 15 64 forb0Lit [] 0 25 425984 3 6143 sub_6 = true := by
  unfold sub_6
  exact joinAttachSplit sub_6_part2_ok_lit sub_6_part1_ok_lit (by rfl)

theorem sub_6_ok : checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 425984 3 6143 sub_6 = true := by rw [forb0Lit_eq]; exact sub_6_ok_lit

end CertAttachK11L25
