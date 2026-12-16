module

public import Erdos556Lib.EvenSquare
public import Erdos556Lib.EvenSeven
public import Erdos556Lib.EvenDetailed
public import Erdos556Lib.EvenLocal3
public import Erdos556Lib.EvenLocal4
public import Erdos556Lib.EvenLocal5
public import Erdos556Lib.EvenLocal6
public import Erdos556Lib.EvenLocal7
public import Erdos556Lib.EvenTable8
public import Erdos556Lib.EvenLocal9
public import Erdos556Lib.EvenTable10
public import Erdos556Lib.EvenTable11
public import Erdos556Lib.EvenTable12
public import Erdos556Lib.EvenTable13
public import Erdos556Lib.EvenTable14
public import Erdos556Lib.EvenTable15
public import Erdos556Lib.EvenTable16
public import Erdos556Lib.EvenTable17

@[expose] public section

/-! Isolated finite argument. No shared graph library is imported here. -/
namespace Even556
open _root_.Even556.Small
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem small_of_inputs (long : LongStep) (cap : Caps) (details : ShortInputs)
    (short : ShortStep) (k : ℕ) (hk : 2 ≤ k) (hlt : k < 25) : Bound k := by
  by_cases big : 18 ≤ k
  · exact seven_bounds short k big hlt
  have small : k ≤ 17 := by omega
  interval_cases k
  · exact square_bound
  · exact finish (by decide) localCheck3 (long_sound long cap (by decide) (localCover3 cap))
  · exact finish (by decide) localCheck4 (long_sound long cap (by decide) (localCover4 cap))
  · exact finish (by decide) localCheck5 (long_sound long cap (by decide) (localCover5 cap))
  · exact finish (by decide) localCheck6 (long_sound long cap (by decide) (localCover6 cap))
  · exact hybrid (k := 7) (v := v7) (by decide) long cap details (localCover7 cap)
      (by decide +kernel) localCheck7
  · exact hybrid (k := 8) (v := v8) (by decide) long cap details (emptyCover 8)
      (by decide +kernel) check8
  · exact hybrid (k := 9) (v := v9) (by decide) long cap details (localCover9 cap)
      (by decide +kernel) localCheck9
  · exact hybrid (k := 10) (v := v10) (by decide) long cap details (emptyCover 10)
      (by decide +kernel) check10
  · exact hybrid (k := 11) (v := v11) (by decide) long cap details (emptyCover 11)
      (by decide +kernel) check11
  · exact hybrid (k := 12) (v := v12) (by decide) long cap details (emptyCover 12)
      (by decide +kernel) check12
  · exact hybrid (k := 13) (v := v13) (by decide) long cap details (emptyCover 13)
      (by decide +kernel) check13
  · exact hybrid (k := 14) (v := v14) (by decide) long cap details (emptyCover 14)
      (by decide +kernel) check14
  · exact hybrid (k := 15) (v := v15) (by decide) long cap details (emptyCover 15)
      (by decide +kernel) check15
  · exact hybrid (k := 16) (v := v16) (by decide) long cap details (emptyCover 16)
      (by decide +kernel) check16
  · exact finish (by decide) check17 (either_sound (seven_sound short (by decide))
      (long_sound long cap (by decide) (emptyCover 17)))

end Even556
