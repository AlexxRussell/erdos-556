module

public import Erdos556Lib.EvenWitnessK7M16B00
public import Erdos556Lib.EvenWitnessK7M16B01
public import Erdos556Lib.EvenWitnessK7M16B02
public import Erdos556Lib.EvenWitnessK7M16B03
public import Erdos556Lib.EvenWitnessK7M16B04
public import Erdos556Lib.EvenWitnessK7M16B05
public import Erdos556Lib.EvenWitnessK7M16B06
public import Erdos556Lib.EvenWitnessK7M16B07
public import Erdos556Lib.EvenWitnessK7M16B08

@[expose] public section

namespace Even556.Witness.K7M16
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def data : List (ℕ × ℕ × ℕ) := [(5, 31, 5), (5, 38, 2), (5, 38, 3), (5, 38, 4), (6, 22, 6), (6, 37, 4), (6, 38, 2), (6, 38, 3), (7, 38, 2), (7, 38, 3), (8, 38, 2)]

private theorem checkCoverage : covers 7 16 4 [[(4, [0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4]), (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], [(5, [1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]), (13, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])], [(6, [2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]), (14, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])], [(7, [3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7]), (15, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])], [(8, [4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8])], [(9, [5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9])], [(10, [6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10])], [(11, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11])], [(12, [8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12])], [(13, [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13])], [(14, [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14])], [(15, [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15])], [], [], [], []] [(271, 5), (301, 5), (331, 5), (361, 5), (391, 5), (421, 5), (451, 5), (481, 5), (527, 5), (587, 5), (647, 5), (707, 5), (775, 5), (779, 5), (781, 5), (783, 6), (835, 5), (841, 5), (843, 6), (899, 5), (901, 5), (903, 6), (961, 5), (963, 6), (1069, 5), (1159, 5), (1189, 5), (1287, 5), (1291, 5), (1293, 5), (1295, 6), (1317, 5), (1321, 5), (1325, 6), (1411, 5), (1413, 5), (1415, 6), (1441, 5), (1445, 6), (1549, 5), (1551, 6), (1669, 5), (1671, 6), (1799, 6), (1801, 5), (1803, 6), (1805, 6), (1807, 7), (1925, 6), (1927, 7), (2123, 5), (2153, 5), (2315, 5), (2317, 5), (2319, 6), (2341, 5), (2345, 5), (2349, 6), (2371, 5), (2377, 5), (2379, 6), (2409, 6), (2627, 5), (2633, 5), (2635, 6), (2827, 6), (2829, 6), (2831, 7), (2883, 6), (2889, 6), (2891, 7), (3341, 6), (3343, 7), (3365, 6), (3369, 6), (3373, 7), (3855, 8), (9381, 6), (9509, 6), (9517, 7), (9637, 7), (11565, 8)] = true := by
  decide +kernel

theorem one : One 7 16 4 data := by
  apply covers_sound checkCoverage
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected271⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected301⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected331⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected361⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected391⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected421⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected451⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected481⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected527⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected587⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected647⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected707⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected775⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected779⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected781⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected783⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected835⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected841⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected843⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected899⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected901⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨37,4, by decide +kernel, selected903⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected961⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected963⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1069⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1159⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1189⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected1287⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1291⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1293⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1295⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1317⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1321⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨37,4, by decide +kernel, selected1325⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected1411⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1413⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1415⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,4, by decide +kernel, selected1441⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨37,4, by decide +kernel, selected1445⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨31,5, by decide +kernel, selected1549⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨22,6, by decide +kernel, selected1551⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1669⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1671⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨22,6, by decide +kernel, selected1799⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1801⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1803⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1805⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1807⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1925⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected1927⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2123⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2153⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2315⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2317⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2319⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2341⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2345⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2349⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2371⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2377⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2379⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2409⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2627⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2633⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2635⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected2827⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2829⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2831⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2883⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2889⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected2891⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,3, by decide +kernel, selected3341⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected3343⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected3365⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected3369⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected3373⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected3855⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected9381⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected9509⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected9517⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected9637⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨38,2, by decide +kernel, selected11565⟩
  contradiction

end Even556.Witness.K7M16
