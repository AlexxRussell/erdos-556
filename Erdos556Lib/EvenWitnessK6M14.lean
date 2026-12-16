module

public import Erdos556Lib.EvenWitnessK6M14B00
public import Erdos556Lib.EvenWitnessK6M14B01
public import Erdos556Lib.EvenWitnessK6M14B02
public import Erdos556Lib.EvenWitnessK6M14B03

@[expose] public section

namespace Even556.Witness.K6M14
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def data : List (ℕ × ℕ × ℕ) := [(4, 12, 4), (4, 22, 3), (5, 12, 4), (5, 21, 3), (5, 23, 2), (6, 23, 2)]

private theorem checkCoverage : covers 6 14 3 [[(4, [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])], [(5, [1, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5]), (11, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])], [(6, [2, 1, 0, 13, 12, 11, 10, 9, 8, 7, 6]), (12, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], [(7, [3, 2, 1, 0, 13, 12, 11, 10, 9, 8, 7]), (13, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])], [(8, [4, 3, 2, 1, 0, 13, 12, 11, 10, 9, 8])], [(9, [5, 4, 3, 2, 1, 0, 13, 12, 11, 10, 9])], [(10, [6, 5, 4, 3, 2, 1, 0, 13, 12, 11, 10])], [(11, [7, 6, 5, 4, 3, 2, 1, 0, 13, 12, 11])], [(12, [8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12])], [(13, [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13])], [], [], [], []] [(15, 4), (45, 4), (75, 4), (105, 4), (135, 4), (165, 4), (195, 4), (225, 4), (263, 4), (267, 4), (269, 4), (271, 5), (293, 4), (297, 4), (301, 5), (323, 4), (329, 4), (331, 5), (353, 4), (361, 5), (387, 4), (389, 4), (391, 5), (417, 4), (421, 5), (451, 5), (481, 5), (579, 4), (585, 4), (587, 5), (645, 4), (647, 5), (707, 5), (781, 5), (783, 6), (841, 5), (843, 6), (903, 6), (2341, 5), (2349, 6)] = true := by
  decide +kernel

theorem one : One 6 14 3 data := by
  apply covers_sound checkCoverage
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected15⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected45⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected75⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected105⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected135⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected165⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected195⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected225⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected263⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected267⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected269⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected271⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected293⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨22,3, by decide +kernel, selected297⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected301⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected323⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected329⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected331⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected353⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected361⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected387⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected389⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected391⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected417⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected421⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected451⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected481⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨22,3, by decide +kernel, selected579⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨22,3, by decide +kernel, selected585⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected587⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨12,4, by decide +kernel, selected645⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,2, by decide +kernel, selected647⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected707⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected781⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,2, by decide +kernel, selected783⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected841⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,2, by decide +kernel, selected843⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,2, by decide +kernel, selected903⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨21,3, by decide +kernel, selected2341⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,2, by decide +kernel, selected2349⟩
  contradiction

end Even556.Witness.K6M14
