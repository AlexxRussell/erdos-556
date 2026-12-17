module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C12

public section

open OddMidAttachV3

namespace CertAttachK11L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨6145748039154779081694207779251710785763281475898111086468239180979043999858062396916436155234106992836635204188911663568613956917632987102852232223057811142617741536216360996435487613396368115764582716508645886747522549965343528832987146800448554202320317593023415474440544371076798607428048363088114104586944012346547161306584997028960943883137194321960506073519256289248314593069722515306948117441633641072391650441391766961571300196774079965654209608540361665664950115127392232819070187060696955092552199802799857072267316627378286699856527696⟩

private theorem forb0Lit_eq : buildForb0 29 3 = forb0Lit := by rfl

noncomputable def cert : AttachNode :=
  (.branch none [] (.split 28 (.skipNonCanon false 4) (.split 27 (.split 26 (.skipNonCanon false 5) (.split 25 (.skipNonCanon false 26) (.skipNonCanon false 2))) (.split 26 (.split 25 (.skipNonCanon false 6) (.split 24 (.split 23 (.skipNonCanon false 8) (.split 21 (.skipNonCanon false 5) (.skipNonCanon false 5))) (.split 23 (.skipNonCanon false 8) (.skipNonCanon false 3)))) (.split 25 (.skipNonCanon false 28) (.split 24 (.split 23 (.skipNonCanon false 8) (.split 22 (.split 21 (.skipNonCanon false 10) (.split 19 (.split 17 (.split 12 (.split 10 (.skipNonCanon false 12) (.skipNonCanon false 12)) (.skipNonCanon false 12)) (.skipNonCanon false 10)) (.done 8 (.cover [(1,273),(1,1092),(1,8736),(1,34944),(1,4096),(1,131072)])))) (.split 21 (.skipNonCanon false 27) (.split 19 (.split 17 (.split 14 (.split 12 (.split 7 (.split 5 (.split 2 (.split 0 (pinCover (nat_lit 43245140867049468393535055327820698270679634536100626150533962952666099648188879668158525828114189597161950139286928666052235425884259448347681692831522361305950232463604114064374546282611438678371555723795349959337618343505733319168115587430293406066157535844390042932339844279743043144840)) (.skipNonCanon false 27)) (.skipNonCanon false 24)) (.skipNonCanon false 17)) (.skipNonCanon false 17)) (.skipNonCanon false 15)) (.done 8 (.cover [(1,32),(1,128),(1,273),(1,1092),(1,4096)]))) (.done 8 (.cover [(1,128),(1,544),(1,273),(1,1092),(1,4096),(1,16384)]))) (.skipNonCanon false 5))))) (.done 8 (.cover [(1,2184),(1,1118208),(1,546),(1,1092),(1,273),(1,4472832),(1,8945664),(1,2236416)]))))))))

private theorem cert_ok_lit : checkAttachNode 11 3 8 8 15 60 forb0Lit [] 0 29 cert = true := by decide +kernel

theorem cert_ok : checkAttachNode 11 3 8 8 15 60 (buildForb0 29 3) [] 0 29 cert = true := by rw [forb0Lit_eq]; exact cert_ok_lit

end CertAttachK11L29
