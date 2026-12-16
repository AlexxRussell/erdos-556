module

public import Erdos556Lib.EvenTree3B02

@[expose] public section

namespace Even556.Small.Branch3
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
set_option Elab.async false


private def cert75 : Seal :=
  ⟨⟨4,[((0, 3), [0, 7, 6, 5, 4, 3]), ((0, 5), [0, 1, 2, 3, 4, 5]), ((1, 4), [1, 0, 7, 6, 5, 4]), ((1, 6), [1, 2, 3, 4, 5, 6]), ((2, 5), [2, 1, 0, 7, 6, 5]), ((2, 7), [2, 3, 4, 5, 6, 7]), ((3, 6), [3, 2, 1, 0, 7, 6]), ((4, 7), [4, 3, 2, 1, 0, 7])],(.group [((0, 6), [((2, 4), [0, 1, 2, 4, 5, 6]), ((3, 7), [0, 1, 2, 3, 7, 6])]), ((2, 4), [((3, 7), [2, 1, 0, 7, 3, 4])]), ((3, 7), [])] (.group [((1, 5), [((0, 2), [0, 1, 5, 4, 3, 2]), ((4, 6), [1, 0, 7, 6, 4, 5])]), ((0, 2), [((4, 6), [0, 7, 6, 4, 3, 2])]), ((4, 6), [])] (.group [((2, 6), [((1, 3), [1, 0, 7, 6, 2, 3]), ((5, 7), [2, 1, 0, 7, 5, 6])]), ((1, 3), [((5, 7), [1, 0, 7, 5, 4, 3])]), ((5, 7), [])] (.group [((0, 4), [((1, 7), [0, 1, 7, 6, 5, 4]), ((3, 5), [0, 1, 2, 3, 5, 4])]), ((1, 7), [((3, 5), [1, 2, 3, 5, 6, 7])]), ((3, 5), [])] .leaf))))⟩,
  none,
  [],
  []⟩

private theorem test75 : sealOK 3 8 [] 2 cert75 = true := by decide +kernel
private theorem done75 : EndRow 3 8 catalogue [] 2 :=
  seal_sound test75 (by decide +kernel)

theorem proof75 : AtLength 3 8 catalogue := by
  apply first_branch (paths := [[(4, [0, 1, 2, 3, 4])], [(5, [1, 0, 7, 6, 5])], [(6, [2, 1, 0, 7, 6])], [(7, [3, 2, 1, 0, 7])], [], [], [], []]) (branches := [[2, 1, 0], [3, 2, 1, 0], [3, 1, 0], [3, 2, 0], [5, 3, 2, 0], [5, 2, 0]]) (by decide +kernel) done75
  intro L mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof69
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof70
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof71
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof72
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof73
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proof74
  contradiction
end Even556.Small.Branch3
