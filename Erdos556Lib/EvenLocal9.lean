module

public import Erdos556Lib.EvenTable9
public import Erdos556Lib.EvenWitnessK9M20
public import Erdos556Lib.EvenWitnessK9M22
public import Erdos556Lib.EvenBare9M24
public import Erdos556Lib.EvenBare9M26
public import Erdos556Lib.EvenBare9M28

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def local9 : Catalogue
  | 20 => singles 9 20 5 Witness.K9M20.data
  | 22 => singles 9 22 7 Witness.K9M22.data
  | 24 => [low 9 24 8]
  | 26 => [low 9 26 6]
  | 28 => [low 9 28 4]
  | _ => []

theorem localCheck9 : valid 9 v9 (eitherTest (shortTest 9 v9) (longTest 9 v9 local9)) = true := by decide +kernel

theorem localCover9 (cap : Caps) : Cover 9 local9 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 20 ∨ m = 22 ∨ m = 24 ∨ m = 26 ∨ m = 28 := by
    by_contra! h
    apply ne
    unfold local9
    split <;> first | rfl | omega
  have check : AtLength 9 m (local9 m) := by
    rcases options with rfl|rfl|rfl|rfl|rfl
    · exact single_cover cap (by decide) Witness.K9M20.one
    · exact single_cover cap (by decide) Witness.K9M22.one
    · exact bare9m24 cap
    · exact bare9m26 cap
    · exact bare9m28 cap
  exact check G S f lo ev c no

end Even556.Small
