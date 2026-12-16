module

public import Erdos556Lib.OddAttachCertFastCore
import Erdos556Lib.CertAttachK7L17_C1

public section

open OddMidAttachFast

namespace CertAttachK9L21
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

noncomputable def sub_3 : AttachEnum :=
  (.split 14 (.split 13 (.split 8 (.split 7 (.skipNonCanon true 17) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.split 9 (.split 8 (.split 7 (.split 6 (.skipNonCanon false 15) (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 5 none [(0,3,8699085826),(0,10,8933970434),(0,20,11415949826),(1,9,11040529418),(1,13,9026244618),(1,14,9059799562),(3,4,8728943642),(3,10,8925580826),(4,10,8925581346),(4,20,11413291042),(5,13,11178417706),(5,14,11211972650),(6,19,11379737138),(7,15,9094405178),(7,18,11346182714),(8,11,11111309378),(8,16,11279073346),(8,17,11312628290),(9,14,11214593610),(10,20,11416436818),(11,12,9001042010),(11,16,9126871642),(11,17,9164136026),(12,17,11315249250),(13,14,9068150890),(15,18,11349853306),(16,17,9161477762)] (.cover [(1,1049625),(1,524356),(1,25122),(1,203008),(1,295040)]))) (.skipNonCanon false 7)) (.skipNonCanon false 7)) (.skipNonCanon false 7))) (.skipNonCanon false 7)) (.skipNonCanon false 7)) (.skipNonCanon false 7))) (.split 13 (.split 10 (.split 8 (.split 7 (.split 5 (.skipNonCanon true 17) (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 5 none [(0,8,8866860546),(1,2,10805644810),(1,11,11107639306),(1,15,9093354506),(1,19,11383446026),(2,11,8959135250),(2,15,11244478482),(2,18,11349892626),(3,16,9126910490),(5,12,11145386538),(5,17,11311579178),(6,13,11178942002),(6,14,11212496946),(7,16,11278549050),(7,20,11413816378),(9,12,8999477322),(9,17,11313152586),(10,13,11180515410),(11,18,11348279898),(11,19,11382882394),(12,17,9160426082),(13,14,9068150890),(15,18,11349853306),(18,19,9228586642)] (.cover [(1,273),(1,1114248),(1,821254),(1,25664),(1,135712)]))) (.skipNonCanon false 14)) (.skipNonCanon false 14)) (.skipNonCanon false 14))) (.split 5 (.skipNonCanon true 17) (.skipNonCanon true 4))) (.split 7 (.split 5 (.skipNonCanon true 17) (.split 4 (.skipNonCanon false 20) (.skipNonCanon true 3))) (.skipNonCanon true 6))) (.skipNonCanon true 9)) (.split 10 (.split 9 (.split 8 (.split 7 (.skipNonCanon true 11) (.split 3 (.split 2 (.split 1 (.split 0 (.pin (.leafUnw 5 none [(0,2,8665530882),(0,6,10940387842),(0,12,11141717506),(0,13,11175272450),(0,16,11282783746),(1,3,10839199754),(2,12,8992690194),(2,13,9026245138),(2,16,11275927570),(2,17,11309482514),(3,18,9194020378),(4,7,8824882722),(4,11,8959136290),(5,10,8933417002),(6,12,11144863282),(6,13,11178942002),(6,16,9127435826),(6,17,11312103474),(7,8,8863686202),(8,11,11111833154),(9,10,11078278730),(12,13,9034596450),(12,17,9160426082),(13,16,9126872682),(14,15,9101705330),(14,19,9227534962),(14,20,11416962674),(15,20,9261089402),(16,17,9162002562),(19,20,9262665882)] (.cover [(1,1568),(1,262154),(1,208965),(1,1622016),(1,2448)]))) (.skipNonCanon false 20)) (.skipNonCanon true 11)) (.skipNonCanon false 13)) (.skipNonCanon false 13))) (.split 7 (.split 4 (.skipNonCanon false 20) (.skipNonCanon true 3)) (.split 4 (.skipNonCanon false 20) (.skipNonCanon false 6)))) (.skipNonCanon false 6)) (.skipNonCanon false 6))))

theorem sub_3_ok : checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 98304 2 26623 sub_3 = true := by decide +kernel

end CertAttachK9L21
