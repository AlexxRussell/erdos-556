module

public import Erdos556Lib.EvenTable7
public import Erdos556Lib.EvenWitnessK7M16
public import Erdos556Lib.EvenBare7M18
public import Erdos556Lib.EvenBare7M20
public import Erdos556Lib.EvenBare7M22

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def local7 : Catalogue
  | 16 => singles 7 16 4 Witness.K7M16.data
  | 18 => [low 7 18 6]
  | 20 => [low 7 20 4]
  | 22 => [low 7 22 4]
  | _ => []

theorem localCheck7 : valid 7 v7 (eitherTest (shortTest 7 v7) (longTest 7 v7 local7)) = true := by decide +kernel

theorem localCover7 (cap : Caps) : Cover 7 local7 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 22 := by
    by_contra! h
    apply ne
    unfold local7
    split <;> first | rfl | omega
  have check : AtLength 7 m (local7 m) := by
    rcases options with rfl|rfl|rfl|rfl
    · exact single_cover cap (by decide) Witness.K7M16.one
    · exact bare7m18 cap
    · exact bare7m20 cap
    · exact bare7m22 cap
  exact check G S f lo ev c no

end Even556.Small
