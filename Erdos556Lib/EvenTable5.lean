module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v5 := entry 1354996653315169804183173983045407785217938740016532129328185710876214807646169797108679155596959260120972665358306339768716970883981453469679616000

def rows5 : Catalogue
  | 12 => [⟨12,0,0,3,none,[]⟩,
      ⟨2,1,4,3,none,[]⟩,
      ⟨4,2,8,2,none,[]⟩,
      ⟨5,2,8,4,none,[⟨6,14,1,1,6⟩,⟨6,14,2,1,9⟩]⟩,
      ⟨6,1,4,2,none,[]⟩,
      ⟨6,1,4,3,none,[]⟩,
      ⟨6,2,8,4,none,[⟨5,11,1,1,6⟩,⟨5,11,2,1,9⟩,⟨8,25,1,1,6⟩]⟩,
      ⟨6,2,8,4,some (0,6),[⟨6,14,0,1,2⟩]⟩,
      ⟨7,2,8,4,none,[⟨4,9,2,1,9⟩,⟨8,24,0,1,3⟩,⟨8,24,1,1,6⟩]⟩,
      ⟨7,2,8,4,none,[⟨6,14,0,1,2⟩]⟩,
      ⟨8,1,4,3,none,[]⟩,
      ⟨8,2,8,4,none,[⟨6,16,0,1,2⟩]⟩,
      ⟨9,1,4,3,none,[]⟩,
      ⟨9,2,8,4,some (0,4),[⟨8,24,0,1,2⟩]⟩]
  | 14 => [⟨11,1,4,3,none,[]⟩,
      ⟨17,0,0,3,none,[]⟩,
      ⟨4,2,8,4,none,[]⟩,
      ⟨5,2,8,4,none,[]⟩,
      ⟨6,2,8,4,none,[]⟩,
      ⟨8,2,8,4,none,[]⟩,
      ⟨9,1,4,3,none,[]⟩,
      ⟨9,2,8,4,none,[]⟩]
  | _ => []

theorem check5 : valid 5 v5 (longTest 5 v5 rows5) = true := by decide +kernel
theorem end5 : v5 37 = 217 := by decide +kernel
end Even556.Small
