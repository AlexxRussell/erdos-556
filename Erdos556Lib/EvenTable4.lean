module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v4 := entry 40637978930668748899362255015966292609765104144327451010885418720100656720861209035036439133442872747129309300260864

def rows4 : Catalogue
  | 10 => [⟨1,3,9,3,none,[]⟩,
      ⟨2,2,6,2,none,[]⟩,
      ⟨2,3,10,3,none,[]⟩,
      ⟨2,3,11,3,none,[]⟩,
      ⟨2,3,12,3,none,[]⟩,
      ⟨2,3,9,3,none,[]⟩,
      ⟨3,2,6,2,none,[]⟩,
      ⟨3,2,7,2,none,[]⟩,
      ⟨3,2,8,2,none,[]⟩,
      ⟨3,3,9,3,none,[]⟩,
      ⟨4,1,4,2,none,[]⟩,
      ⟨4,2,6,2,none,[]⟩,
      ⟨4,2,7,2,none,[]⟩,
      ⟨4,2,8,2,none,[]⟩,
      ⟨4,3,10,3,some (3,3),[]⟩,
      ⟨4,3,9,3,none,[]⟩,
      ⟨5,1,3,2,none,[]⟩,
      ⟨5,1,4,2,none,[]⟩,
      ⟨5,2,6,2,none,[]⟩,
      ⟨5,3,9,3,some (3,4),[⟨7,20,0,1,3⟩,⟨10,35,0,1,3⟩]⟩,
      ⟨6,1,3,2,none,[]⟩,
      ⟨6,2,6,2,none,[]⟩,
      ⟨6,3,9,3,some (0,3),[]⟩,
      ⟨8,0,0,2,none,[]⟩]
  | 12 => [⟨1,2,6,2,none,[]⟩,
      ⟨2,2,6,3,none,[]⟩,
      ⟨2,2,7,3,none,[]⟩,
      ⟨3,2,6,3,none,[]⟩,
      ⟨3,2,7,3,none,[]⟩,
      ⟨3,2,8,3,none,[]⟩,
      ⟨4,1,3,2,none,[]⟩,
      ⟨4,1,4,2,none,[]⟩,
      ⟨4,2,6,3,none,[]⟩,
      ⟨4,2,7,3,none,[]⟩,
      ⟨4,2,8,4,none,[]⟩,
      ⟨5,1,3,2,none,[]⟩,
      ⟨5,2,6,3,none,[]⟩,
      ⟨6,0,0,2,none,[]⟩]
  | _ => []

theorem check4 : valid 4 v4 (longTest 4 v4 rows4) = true := by decide +kernel
theorem end4 : v4 29 = 132 := by decide +kernel
end Even556.Small
