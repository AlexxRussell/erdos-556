import EvenSmallInputs
import EvenSharedInputs

namespace Even556

/-- Finite range of the even-cycle edge bound on 8k−3 vertices. -/
theorem small_bound (k : ℕ) (hk : 2 ≤ k) (hlt : k < 25) : Bound k :=
  small_of_inputs Small.suppliedLong Small.suppliedCaps Small.suppliedDetails
    Small.suppliedShort k hk hlt

#check small_bound
#print axioms small_bound
end Even556
