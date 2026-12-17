module

public import Erdos556Lib.OddAttachCertV3Core
import Erdos556Lib.CertAttachK13L29_C64

public section

open OddMidAttachV3

namespace CertAttachK10L23
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private def forb0Lit : Trie := ⟨1856893817507186358486979048587852735281393008005230914049073948608922050345633684093937137750229132534196330470016857581677347034602329243040806959550372542893695436493295185650173463970519777112773310723249642749313521353857561536614809928977451670923651670529724583746719211425329586973693318262685391400221632073421810285257015002762537420901448509673181106379300797453932939376746248121179257658188923551358655078657174274064⟩

private theorem forb0Lit_eq : buildForb0 23 1 = forb0Lit := by rfl

noncomputable def sub_1 : AttachEnum :=
  (.split 19 (.skipNonCanon false 21) (.split 18 (.split 17 (.split 15 (.split 12 (.split 10 (.split 9 (.split 7 (.skipNonCanon false 8) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 8)) (.skipNonCanon false 6)) (.split 15 (.split 13 (.split 12 (.split 10 (.split 7 (.skipNonCanon true 16) (.skipNonCanon false 13)) (.skipNonCanon false 11)) (.split 10 (.split 8 (.split 7 (.skipNonCanon false 18) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 4951760288113446532802478134)) (.skipNonCanon false 21)) (.skipNonCanon false 5)) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.skipNonCanon false 5)) (.skipNonCanon false 5))) (.split 17 (.split 15 (.split 14 (.split 12 (.split 9 (.split 7 (.skipNonCanon true 18) (.split 6 (.skipNonCanon false 11) (.skipNonCanon false 11))) (.skipNonCanon false 11)) (.skipNonCanon false 9)) (.split 12 (.split 10 (.split 9 (.split 7 (.split 4 (.skipNonCanon false 21) (.skipNonCanon false 16)) (.skipNonCanon false 14)) (.split 7 (.split 5 (.split 4 (.skipNonCanon false 21) (.split 2 (.split 0 (pinCover (nat_lit 664613998555251752402903819744378950)) (.skipNonCanon false 18)) (.skipNonCanon false 18))) (.split 4 (.skipNonCanon false 13) (.skipNonCanon false 13))) (.skipNonCanon false 13))) (.split 9 (.split 7 (.split 6 (.skipNonCanon false 19) (.split 4 (.skipNonCanon false 21) (.skipNonCanon false 8))) (.skipNonCanon false 8)) (.skipNonCanon false 8))) (.skipNonCanon false 8))) (.split 14 (.split 12 (.split 11 (.split 9 (.split 6 (.skipNonCanon false 20) (.skipNonCanon false 14)) (.skipNonCanon false 12)) (.split 9 (.split 7 (.split 6 (.skipNonCanon false 19) (.split 4 (.skipNonCanon false 21) (.skipNonCanon false 16))) (.split 6 (.skipNonCanon false 20) (.skipNonCanon false 11))) (.skipNonCanon false 11))) (.split 11 (.split 9 (.split 8 (.split 6 (.skipNonCanon false 17) (.skipNonCanon false 15)) (.split 6 (.skipNonCanon false 20) (.skipNonCanon false 14))) (.split 8 (.split 6 (.skipNonCanon false 20) (.split 5 (.split 3 (.split 2 (.split 0 (pinCover (nat_lit 2961326814031202920475763810631750)) (.skipNonCanon false 21)) (.skipNonCanon false 20)) (.split 2 (.split 0 (pinCover (nat_lit 2854495386206341187065231460152058595825680470)) (.skipNonCanon false 3)) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))) (.skipNonCanon false 3))))

private theorem sub_1_ok_lit : checkAttachEnum 10 1 6 12 15 58 forb0Lit [] 0 23 1048576 1 983037 sub_1 = true := by decide +kernel

theorem sub_1_ok : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 1048576 1 983037 sub_1 = true := by rw [forb0Lit_eq]; exact sub_1_ok_lit

end CertAttachK10L23
