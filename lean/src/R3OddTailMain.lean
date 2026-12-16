import UniformBridgeMain
import OddTailLower
import OddTailSymbolic
import OddTailFinite14_79

/-!
# R3OddTailMain — Unconditional Proof of Erdős Problem #556 for All Odd Cycles `C_{2k+1}`, `k ≥ 14`

Combines:
- `UniformBridge.uniform_strong_bridge_iSup`: uniform stability `α(c i) ≤ 3*k` for all `k ≥ 4`.
- `OddTail556.odd_tail_14_79`: pure-kernel PWL verification (`decide +kernel`) for `14 ≤ k ≤ 79`.
- `OddTail556.odd_tail_ge_80`: closed-form symbolic proof for all `k ≥ 80`.
- `OddTail556.erdos_556_odd_lower`: explicit `4 × K_{2k}` lower bound coloring for all `k ≥ 2`.

Exports:
- `erdos_556_odd_tail_upper`: graph-coloring upper bound on `Fin (8 * k + 1)` for all `k ≥ 14`.
- `erdos_556_odd_tail_ramsey_le`: `R_3(C_{2k+1}) ≤ 8 * k + 1` for all `k ≥ 14`.
- `erdos_556_odd_tail_eq`: exact `R_3(C_{2k+1}) = 8 * k + 1` for all `k ≥ 14`.
- `erdos_556_odd_tail_n`: exact `R_3(C_n) = 4 * n - 3` for all odd `n ≥ 29`.
- `referee_raw_odd_tail_upper` & `referee_raw_odd_tail_lower`: definition-free raw statements.
-/

open SimpleGraph Finset

namespace R3OddTailMain

open OddTail556

/-- Every 3-edge-colouring of `K_{8k+1}` (`k ≥ 14`) contains a monochromatic odd cycle `C_{2k+1}`. -/
theorem erdos_556_odd_tail_upper (k : ℕ) (hk : 14 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k + 1)))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c) :
    ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i := by
  by_contra hno
  rw [not_exists] at hno
  have hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * k + 1) := fun i =>
    noHasC_of_noCycleGraph (by omega : 3 ≤ 2 * k + 1) (hno i) univ
  have halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * k) := by
    intro i I _ hInd
    exact UniformBridge.uniform_strong_bridge_iSup k (by omega) c hcol hno i I hInd
  by_cases h80 : 80 ≤ k
  · exact odd_tail_ge_80 h80 hcol hnoC halpha
  · exact odd_tail_14_79 hk (by omega) hcol hnoC halpha

/-- Upper bound `R_3(C_{2k+1}) ≤ 8k + 1` for all `k ≥ 14`. -/
theorem erdos_556_odd_tail_ramsey_le (k : ℕ) (hk : 14 ≤ k) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 ≤ 8 * k + 1 :=
  Nat.sInf_le (erdos_556_odd_tail_upper k hk)

/-- Exact 3-colour Ramsey number `R_3(C_{2k+1}) = 8k + 1` for all `k ≥ 14`. -/
theorem erdos_556_odd_tail_eq (k : ℕ) (hk : 14 ≤ k) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 := by
  have hle : multicolourRamsey (cycleGraph (2 * k + 1)) 3 ≤ 8 * k + 1 :=
    erdos_556_odd_tail_ramsey_le k hk
  have hge : 8 * k + 1 ≤ multicolourRamsey (cycleGraph (2 * k + 1)) 3 :=
    erdos_556_odd_lower k (by omega) ⟨8 * k + 1, erdos_556_odd_tail_upper k hk⟩
  omega

/-- Exact 3-colour Ramsey number `R_3(C_n) = 4n - 3` for all odd `n ≥ 29`. -/
theorem erdos_556_odd_tail_n (n : ℕ) (hn : 29 ≤ n) (hodd : Odd n) :
    multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 14 ≤ k := by omega
  have heq := erdos_556_odd_tail_eq k hk
  have h4 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  rw [h4]
  exact heq

private lemma cycleGraph_succ_adj (n : ℕ) (hn : 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ∀ i : Fin n, (cycleGraph n).Adj i (i + 1) := by
  match n with
  | 0 | 1 => omega
  | m + 2 =>
    intro i
    rw [cycleGraph_adj]
    exact Or.inr (by simp)

/-- Definition-free raw upper bound: every symmetric 3-coloring of `K_{8k+1}` (`k ≥ 14`)
contains an injective monochromatic `(2k + 1)`-cycle. -/
theorem referee_raw_odd_tail_upper (k : ℕ) (hk : 14 ≤ k)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero (2 * k + 1) := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  let : NeZero (2 * k + 1) := ⟨by omega⟩
  let c : Fin 3 → SimpleGraph (Fin (8 * k + 1)) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun u v h => ⟨h.1.symm, (hsym u v).symm.trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c := by
    refine ⟨?_, ?_⟩
    · ext u v
      rw [top_adj, SimpleGraph.iSup_adj]
      exact ⟨fun h => ⟨f u v, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
    · intro i j hne
      apply SimpleGraph.disjoint_left.mpr
      intro u v hi hj
      exact hne (hi.2.symm.trans hj.2)
  obtain ⟨col, ⟨φ⟩⟩ := erdos_556_odd_tail_upper k hk c hcol
  refine ⟨col, fun i => φ i, φ.injective, ?_⟩
  intro i
  exact φ.toHom.map_rel (cycleGraph_succ_adj (2 * k + 1) (by omega) i)

/-- Definition-free raw lower bound: explicit symmetric 3-coloring of `K_{8k}` (`k ≥ 14`)
avoiding any injective monochromatic `(2k + 1)`-cycle. -/
theorem referee_raw_odd_tail_lower (k : ℕ) (hk : 14 ≤ k) :
    letI : NeZero (2 * k + 1) := ⟨by omega⟩
    ∃ f : Fin (8 * k) → Fin (8 * k) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k)),
        Function.Injective v →
        (∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False :=
  referee_raw_odd_lower k (by omega)

#print axioms erdos_556_odd_tail_upper
#print axioms erdos_556_odd_tail_ramsey_le
#print axioms erdos_556_odd_tail_eq
#print axioms erdos_556_odd_tail_n
#print axioms referee_raw_odd_tail_upper
#print axioms referee_raw_odd_tail_lower

end R3OddTailMain
