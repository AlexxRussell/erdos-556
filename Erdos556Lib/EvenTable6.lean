module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v6 := entry 40147428769419068953043112990582884463042410304109562024676564854795620096032345242908841999629343305694386900500592462789837877057130289493859340264543973722039485818854631800832

def rows6 : Catalogue
  | 14 => [⟨0,1,6,2,none,[]⟩,
      ⟨10,1,4,4,none,[]⟩,
      ⟨10,1,5,4,none,[]⟩,
      ⟨11,1,4,4,none,[]⟩,
      ⟨12,1,4,4,none,[]⟩,
      ⟨23,0,0,3,none,[]⟩,
      ⟨4,1,5,3,none,[]⟩,
      ⟨4,1,6,2,none,[]⟩,
      ⟨6,1,5,3,none,[]⟩,
      ⟨7,1,4,4,none,[]⟩,
      ⟨8,1,4,3,none,[]⟩,
      ⟨9,1,4,3,none,[]⟩,
      ⟨9,1,4,4,none,[]⟩,
      ⟨9,1,5,2,none,[]⟩,
      ⟨9,1,5,3,none,[]⟩,
      ⟨9,1,5,4,none,[]⟩,
      ⟨9,1,6,2,none,[]⟩]
  | 16 => [⟨11,1,4,2,none,[]⟩,
      ⟨12,1,4,2,none,[]⟩,
      ⟨12,1,4,3,none,[]⟩,
      ⟨18,1,4,4,none,[]⟩,
      ⟨20,1,4,4,none,[]⟩,
      ⟨22,1,4,4,none,[]⟩,
      ⟨30,0,0,3,none,[]⟩,
      ⟨4,1,4,2,none,[]⟩,
      ⟨8,1,4,3,none,[]⟩]
  | 18 => [⟨14,1,4,4,none,[]⟩,
      ⟨16,1,4,4,none,[]⟩,
      ⟨18,1,4,4,none,[]⟩,
      ⟨20,1,4,4,none,[]⟩,
      ⟨30,0,0,3,none,[]⟩]
  | _ => []

theorem check6 : valid 6 v6 (longTest 6 v6 rows6) = true := by decide +kernel
theorem end6 : v6 45 = 317 := by decide +kernel
end Even556.Small
