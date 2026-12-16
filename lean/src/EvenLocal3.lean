import EvenTree3B03
import EvenWitnessEarly
import EvenTable3

namespace Even556.Small
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def local3 : Catalogue
  | 8 => Branch3.catalogue
  | 10 => singles 3 10 2 Witness.K3M10.data
  | 12 => singles 3 12 3 Witness.K3M12.data
  | _ => []

theorem localCheck3 : valid 3 v3 (longTest 3 v3 local3) = true := by decide +kernel

theorem localCover3 (cap : Caps) : Cover 3 local3 := by
  intro V _ G _ S m f lo ev c no ne
  have options : m = 8 ∨ m = 10 ∨ m = 12 := by
    by_contra! h
    apply ne
    unfold local3
    split <;> first | rfl | omega
  have check : AtLength 3 m (local3 m) := by
    rcases options with rfl|rfl|rfl
    · exact Branch3.proof75
    · exact single_cover cap (by decide) Witness.K3M10.one
    · exact single_cover cap (by decide) Witness.K3M12.one
  exact check G S f lo ev c no

#print axioms localCheck3
#print axioms localCover3
end Even556.Small
