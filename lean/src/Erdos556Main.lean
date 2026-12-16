import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import R3EvenAllMain
import R3OddSmallMain
import R3C9Main
import R3C11Main
import OddMid6To9Main
import OddMid10To13Main
import R3OddTailMain

/-! Erdős 556. The two definitions below follow the Formal Conjectures
graph library. The last theorem uses the library constants themselves. -/

open scoped SimpleGraph

namespace Erdos556Main

open SimpleGraph (cycleGraph)

def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, G ⊑ c i}

/-- The odd cases are exact. Write the order as 2k + 1 only once. -/
theorem erdos_556_odd_eq (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [show 4 * (2 * k + 1) - 3 = 8 * k + 1 by omega]
  by_cases hs : k ≤ 3
  · exact R3OddSmall.erdos_556_odd_small k (by omega) hs
  by_cases h4 : k = 4
  · subst k
    exact R3C9Main.r3_c9_eq_33
  by_cases h5 : k = 5
  · subst k
    exact R3C11Main.r3_c11_eq_41
  by_cases hm : k ≤ 9
  · exact OddMid6To9.r3_odd_6_to_9 k (by omega) hm
  by_cases ht : 14 ≤ k
  · exact R3OddTailMain.erdos_556_odd_tail_eq k ht
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 13 := by omega
  interval_cases k
  · exact OddMid10To13.r3_c21_eq_81
  · exact OddMid10To13.r3_c23_eq_89
  · exact OddMid10To13.r3_c25_eq_97
  · exact OddMid10To13.r3_c27_eq_105

/-- For even lengths use the graph theorem directly. For odd lengths the
positive exact value excludes the empty set, so the infimum is attained. -/
theorem erdos_556_upper_coloring (n : ℕ) (hn : 4 ≤ n) :
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (4 * n - 3))) c →
      ∃ i, cycleGraph n ⊑ c i := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · rw [← two_mul, show 4 * (2 * k) = 8 * k by omega]
    exact R3EvenAllMain.erdos_556_all_even_upper k (by omega)
  · have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
    have heq := erdos_556_odd_eq n hn5 hodd
    unfold multicolourRamsey at heq
    have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
      (lt_of_lt_of_eq (show 0 < 4 * n - 3 by omega) heq.symm))
    rw [heq] at hmem
    exact hmem

theorem erdos_556 (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 :=
  Nat.sInf_le (erdos_556_upper_coloring n hn)

end Erdos556Main

namespace Erdos556

open SimpleGraph

theorem erdos_556 (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 := by
  exact Erdos556Main.erdos_556 n hn

end Erdos556

#print axioms Erdos556Main.erdos_556_odd_eq
#print axioms Erdos556Main.erdos_556_upper_coloring
#print axioms Erdos556Main.erdos_556
#print axioms Erdos556.erdos_556
