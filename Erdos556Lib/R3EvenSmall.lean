module

public import Erdos556Lib.EvenSmallInputs
public import Erdos556Lib.EvenSharedInputs

@[expose] public section

namespace Even556

/-- Finite range of the even-cycle edge bound on 8k−3 vertices. -/
theorem small_bound (k : ℕ) (hk : 2 ≤ k) (hlt : k < 25) : Bound k :=
  small_of_inputs Small.suppliedLong Small.suppliedCaps Small.suppliedDetails
    Small.suppliedShort k hk hlt

end Even556
