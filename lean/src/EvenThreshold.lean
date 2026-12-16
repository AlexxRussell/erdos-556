import Mathlib

namespace Even556

/-- Every admissible half-length belongs to exactly one branch. -/
theorem cutoff_partition (k : ℕ) (hk : 2 ≤ k) :
    ((2 ≤ k ∧ k < 25) ∨ 25 ≤ k) ∧ ¬ ((2 ≤ k ∧ k < 25) ∧ 25 ≤ k) := by
  omega

theorem cutoff_orders :
    (2 ≤ 24 ∧ 24 < 25 ∧ ¬ 25 ≤ 24 ∧ 8 * 24 - 3 = 189) ∧
    (25 ≤ 25 ∧ ¬ 25 < 25 ∧ 8 * 25 - 3 = 197) := by
  decide

/-- Check the strict numerical target for successive ceilings starting at k.
This test makes no assertion that these ceilings hold for graphs. -/
def strictTable (k : ℕ) (values : List ℕ) : Bool :=
  (values.zipIdx k).all fun (v, i) => decide (6 * v < (8 * i - 3) * (8 * i - 4))

theorem companion_targets : strictTable 2
    [25, 69, 132, 217, 317, 453, 604, 771, 969, 1170, 1388, 1629, 1882, 2154,
     2447, 2903, 3242, 3599, 3967, 4358, 4770, 5192, 5629] = true := by
  decide

theorem weighted_targets : strictTable 18
    [3275, 3632, 4007, 4400, 4809, 5232, 5678] = true := by
  decide

#print axioms cutoff_partition
#print axioms cutoff_orders
#print axioms companion_targets
#print axioms weighted_targets

end Even556
