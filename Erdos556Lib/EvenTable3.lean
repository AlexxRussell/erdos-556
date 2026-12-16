module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v3 := entry 1047336681259919232935125341391689866885595057589337324187499142324033222557220995072

def rows3 : Catalogue
  | 8 => [⟨0,1,4,2,none,[]⟩,
      ⟨0,2,6,2,none,[]⟩,
      ⟨1,1,3,2,none,[]⟩,
      ⟨1,4,12,2,some (0,3),[]⟩,
      ⟨1,4,12,2,some (2,2),[]⟩,
      ⟨1,5,15,2,none,[]⟩,
      ⟨1,6,18,2,some (2,3),[]⟩,
      ⟨1,6,18,2,some (3,2),[]⟩,
      ⟨1,7,21,2,some (3,3),[]⟩,
      ⟨1,8,24,1,none,[]⟩,
      ⟨2,1,3,2,none,[]⟩,
      ⟨2,1,4,2,none,[]⟩,
      ⟨2,2,6,2,none,[]⟩,
      ⟨2,2,7,2,some (0,3),[]⟩,
      ⟨2,3,10,2,some (0,3),[⟨2,8,1,1,2⟩]⟩,
      ⟨2,3,10,2,some (1,2),[]⟩,
      ⟨2,3,9,2,some (0,3),[]⟩,
      ⟨2,3,9,2,some (1,2),[]⟩,
      ⟨2,3,9,2,some (1,3),[]⟩,
      ⟨2,4,12,2,some (1,3),[]⟩,
      ⟨2,4,12,2,some (2,2),[]⟩,
      ⟨2,4,13,2,some (1,3),[⟨3,12,1,1,2⟩]⟩,
      ⟨2,4,13,2,some (1,3),[⟨4,18,1,1,2⟩]⟩,
      ⟨2,5,15,2,some (2,2),[]⟩,
      ⟨2,5,15,2,some (2,3),[]⟩,
      ⟨2,5,16,2,some (2,2),[]⟩,
      ⟨4,0,0,2,none,[]⟩]
  | 10 => [⟨0,1,4,2,none,[]⟩,
      ⟨1,1,3,2,none,[]⟩,
      ⟨2,1,3,2,none,[]⟩,
      ⟨2,1,4,2,none,[]⟩,
      ⟨2,2,6,3,none,[]⟩,
      ⟨2,2,7,3,none,[]⟩,
      ⟨4,0,0,2,none,[]⟩]
  | 12 => [⟨0,1,4,2,none,[]⟩,
      ⟨1,1,3,2,none,[]⟩,
      ⟨2,1,3,2,none,[]⟩,
      ⟨2,1,4,2,none,[]⟩,
      ⟨2,2,6,3,none,[]⟩,
      ⟨2,2,7,3,none,[]⟩,
      ⟨4,0,0,2,none,[]⟩]
  | _ => []

theorem check3 : valid 3 v3 (longTest 3 v3 rows3) = true := by decide +kernel
theorem end3 : v3 21 = 69 := by decide +kernel
end Even556.Small
