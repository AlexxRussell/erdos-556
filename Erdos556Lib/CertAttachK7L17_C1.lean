module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK6L21_Data

public section

open OddMidAttachFast

namespace CertAttachK7L17
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 8208) (.leaf 16416)) (.node (.leaf 32832) (.leaf 65664))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 513)) (.node (.leaf 1026) (.leaf 2052))))) (.node (.node (.node (.node (.leaf 4104) (.leaf 0)) z1) z2) z3)) z5)

private theorem forb0Lit_eq : buildForb0 17 1 = forb0Lit := by rfl

noncomputable def sub_1 : AttachEnum :=
  (.split 13 (.skipNonCanon false 15) (.split 12 (.split 11 (.split 9 (.split 6 (.skipNonCanon false 8) (.skipNonCanon false 8)) (.skipNonCanon false 6)) (.split 9 (.split 7 (.split 6 (.skipNonCanon false 13) (.split 4 (.skipNonCanon false 5) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.split 11 (.split 9 (.split 8 (.split 6 (.skipNonCanon false 11) (.skipNonCanon false 9)) (.split 6 (.skipNonCanon false 14) (.skipNonCanon false 8))) (.split 8 (.split 6 (.skipNonCanon false 14) (.split 5 (.split 3 (.split 2 (.split 0 (.pin (.leafUnw 4 (some (.node (.node (.node (.node (.node (.node (.leaf 11472) (.leaf 24632)) (.node (.leaf 32864) (.leaf 90258))) (.node (.node (.leaf 24843) (.leaf 33286)) (.node (.leaf 3205) (.leaf 3145)))) (.node (.node (.node (.leaf 70160) (.leaf 78112)) (.node (.leaf 18625) (.leaf 33985))) (.node (.node (.leaf 66304) (.leaf 16923)) (.node (.leaf 9242) (.leaf 2084))))) (.node (.node (.node (.node (.leaf 4872) (.leaf 0)) z1) z2) z3)) z5)) [(0,6,8798701058),(0,7,10974990338),(0,10,11075655170),(0,11,8966475778),(1,3,10839199754),(1,4,10873278474),(1,13,11175264266),(2,5,10907881490),(3,4,8731558938),(3,13,11177892890),(3,14,9059800602),(4,13,9026246178),(4,14,11209868322),(5,15,9093356586),(6,7,8832222258),(6,11,8960149042),(7,10,8931318842),(8,9,8899331138),(8,16,11280122946),(9,12,8999993418),(9,16,11281694794),(10,11,8966440018),(13,14,11214586986)] (.cover [(1,3265),(1,32804),(1,24602),(1,70400)]))) (.skipNonCanon false 15)) (.skipNonCanon false 14)) (.split 2 (.split 0 (.pin (.leafUnw 4 (some (.node (.node (.node (.node (.node (.node (.leaf 8344) (.leaf 29744)) (.node (.leaf 98912) (.leaf 65665))) (.node (.node (.leaf 13571) (.leaf 98886)) (.node (.leaf 99876) (.leaf 2057)))) (.node (.node (.node (.leaf 22544) (.leaf 106596)) (.node (.leaf 28754) (.leaf 49536))) (.node (.node (.leaf 75026) (.leaf 5651)) (.node (.leaf 3330) (.leaf 68196))))) (.node (.node (.node (.node (.leaf 37484) (.leaf 0)) z1) z2) z3)) z5)) [(0,3,8693288962),(0,7,10974990338),(1,4,8726843402),(1,10,8932921354),(1,12,11142765578),(1,13,9033586186),(2,5,10907881490),(2,9,8899366930),(2,16,11281733138),(4,10,8925581346),(4,12,11144338466),(4,13,9026246178),(5,6,8798667818),(5,15,9093356586),(5,16,11278550058),(6,9,8897764402),(6,15,11244995634),(6,16,11280121906),(8,11,11112356930),(8,14,11213013058),(9,15,11246568522),(9,16,11281694794),(10,12,11145904210),(10,13,9033547858),(11,14,11214585946),(12,13,9033548898),(15,16,9126873722)] (.cover [(1,137),(1,98916),(1,13330),(1,18688)]))) (.skipNonCanon false 3)) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))))

private theorem sub_1_ok_lit : checkAttachEnum 7 1 4 16 10 40 forb0Lit [] 0 17 16384 1 15357 sub_1 = true := by decide +kernel

theorem sub_1_ok : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 16384 1 15357 sub_1 = true := by rw [forb0Lit_eq]; exact sub_1_ok_lit

end CertAttachK7L17
