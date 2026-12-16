module

public import Erdos556Lib.EvenTable6
public import Erdos556Lib.EvenWitnessK6M14
public import Erdos556Lib.EvenWitnessK6M16
public import Erdos556Lib.EvenBare6M18

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def local6 : Catalogue
  | 14 => singles 6 14 3 Witness.K6M14.data
  | 16 => singles 6 16 3 Witness.K6M16.data
  | 18 => [low 6 18 4]
  | _ => []

theorem localCheck6 : valid 6 v6 (longTest 6 v6 local6) = true := by decide +kernel

theorem localCover6 (cap : Caps) : Cover 6 local6 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 14 ∨ m = 16 ∨ m = 18 := by
    by_contra! h
    apply ne
    unfold local6
    split <;> first | rfl | omega
  have check : AtLength 6 m (local6 m) := by
    rcases options with rfl|rfl|rfl
    · exact single_cover cap (by decide) Witness.K6M14.one
    · exact single_cover cap (by decide) Witness.K6M16.one
    · exact bare6m18 cap
  exact check G S f lo ev c no

end Even556.Small
