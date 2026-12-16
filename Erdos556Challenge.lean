module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Bondy-Erdos Three-Colour Cycle Ramsey Conjecture (Erdos Problem 556)

This module states the complete resolution of the Bondy-Erdos three-colour cycle Ramsey conjecture
(Erdos Problem 556):

1. `Erdos556Palomar.erdos_556`: for every integer `n >= 4`,
   `multicolourRamsey (cycleGraph n) 3 <= 4 * n - 3`.
2. `Erdos556Palomar.erdos_556_odd_eq`: for every odd integer `n >= 5`,
   `multicolourRamsey (cycleGraph n) 3 = 4 * n - 3`.
3. `Erdos556Palomar.raw_upper_closed` and `Erdos556Palomar.raw_odd_lower`: definition-free
   statements directly in terms of symmetric colourings `f : Fin N -> Fin N -> Fin 3` and
   injective closed cycles `v : Fin n -> Fin N`.
-/

namespace Erdos556Palomar

open SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` partitions the edges of `H`:
the colour classes cover `H` and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The `k`-colour Ramsey number of `G`: the least `N` such that every `k`-edge-colouring of the
complete graph on `Fin N` contains a monochromatic copy of `G`. -/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

/-- Bondy-Erdos conjecture (Erdos Problem 556): `R_3(C_n) <= 4n - 3` for every `n >= 4`. -/
theorem erdos_556 (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 := by
  sorry

/-- Exact evaluation for every odd cycle length `n >= 5`: `R_3(C_n) = 4n - 3`. -/
theorem erdos_556_odd_eq (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 := by
  sorry

/-- Definition-free upper bound: every symmetric 3-colouring of `K_{4n-3}` (`n >= 4`) contains a
monochromatic injective closed `n`-cycle. -/
theorem raw_upper_closed (n : ℕ) (hn : 4 ≤ n)
    (f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)),
      Function.Injective v ∧
      (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) ∧
      v ⟨n - 1, by omega⟩ ≠ v 0 ∧ f (v ⟨n - 1, by omega⟩) (v 0) = col := by
  sorry

/-- Definition-free lower bound: for every odd `n >= 5`, there exists a symmetric 3-colouring of
`K_{4n-4}` containing no monochromatic injective `n`-cycle. -/
theorem raw_odd_lower (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ f : Fin (4 * n - 4) → Fin (4 * n - 4) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin n → Fin (4 * n - 4)),
        Function.Injective v →
        (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False := by
  sorry

end Erdos556Palomar
