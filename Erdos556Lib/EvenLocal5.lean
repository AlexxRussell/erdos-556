module

public import Erdos556Lib.EvenTree5B00
public import Erdos556Lib.EvenWitnessEarly
public import Erdos556Lib.EvenTable5

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def local5 : Catalogue
  | 12 => Branch5.catalogue
  | 14 => singles 5 14 3 Witness.K5M14.data
  | _ => []

theorem localCheck5 : valid 5 v5 (longTest 5 v5 local5) = true := by decide +kernel

theorem localCover5 (cap : Caps) : Cover 5 local5 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 12 ∨ m = 14 := by
    by_contra! h
    apply ne
    unfold local5
    split <;> first | rfl | omega
  have check : AtLength 5 m (local5 m) := by
    rcases options with rfl|rfl
    · exact Branch5.proof20
    · exact single_cover cap (by decide) Witness.K5M14.one
  exact check G S f lo ev c no

end Even556.Small
