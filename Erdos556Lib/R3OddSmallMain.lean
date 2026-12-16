module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C5Upper17
public import Erdos556Lib.C7Upper25

@[expose] public section

open SimpleGraph

namespace R3OddSmall

theorem erdos_556_odd_small (k : ℕ) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 := by
  interval_cases k
  · exact r3_c5_eq_17
  · exact r3_c7_eq_25

theorem erdos_556_odd_small_upper (k : ℕ) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 ≤ 8 * k + 1 :=
  (erdos_556_odd_small k hk2 hk3).le

end R3OddSmall
