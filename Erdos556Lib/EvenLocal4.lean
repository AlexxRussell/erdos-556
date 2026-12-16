module

public import Erdos556Lib.EvenTree4B06
public import Erdos556Lib.EvenWitnessEarly
public import Erdos556Lib.EvenTable4

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def local4 : Catalogue
  | 10 => Branch4.catalogue
  | 12 => singles 4 12 3 Witness.K4M12.data
  | _ => []

theorem localCheck4 : valid 4 v4 (longTest 4 v4 local4) = true := by decide +kernel

theorem localCover4 (cap : Caps) : Cover 4 local4 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 10 ∨ m = 12 := by
    by_contra! h
    apply ne
    unfold local4
    split <;> first | rfl | omega
  have check : AtLength 4 m (local4 m) := by
    rcases options with rfl|rfl
    · exact Branch4.proof151
    · exact single_cover cap (by decide) Witness.K4M12.one
  exact check G S f lo ev c no

end Even556.Small
