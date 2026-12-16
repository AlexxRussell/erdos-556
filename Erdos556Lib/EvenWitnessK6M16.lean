module

public import Erdos556Lib.EvenWitnessK6M16B00

@[expose] public section

namespace Even556.Witness.K6M16
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def data : List (ℕ × ℕ × ℕ) := [(4, 23, 4), (4, 30, 2), (4, 30, 3)]

private theorem checkCoverage : covers 6 16 3 [[(4, [0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4]), (6, [0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], [(5, [1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]), (7, [1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7]), (11, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (13, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])], [(6, [2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]), (8, [2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (12, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (14, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])], [(7, [3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7]), (9, [3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9]), (13, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (15, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])], [(8, [4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (10, [4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10]), (14, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])], [(9, [5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9]), (11, [5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11]), (15, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])], [(10, [6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10]), (12, [6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12])], [(11, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11]), (13, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13])], [(12, [8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12]), (14, [8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14])], [(13, [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13]), (15, [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15])], [(14, [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14])], [(15, [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15])], [], [], [], []] [(15, 4), (45, 4), (165, 4), (267, 4), (297, 4), (417, 4), (519, 4), (645, 4), (771, 4), (2313, 4)] = true := by
  decide +kernel

theorem one : One 6 16 3 data := by
  apply covers_sound checkCoverage
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,4, by decide +kernel, selected15⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,4, by decide +kernel, selected45⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,4, by decide +kernel, selected165⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,3, by decide +kernel, selected267⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,3, by decide +kernel, selected297⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,3, by decide +kernel, selected417⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,2, by decide +kernel, selected519⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨23,4, by decide +kernel, selected645⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,2, by decide +kernel, selected771⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨30,2, by decide +kernel, selected2313⟩
  contradiction

end Even556.Witness.K6M16
