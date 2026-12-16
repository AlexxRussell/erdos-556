import EvenBase
import EvenColour
import EvenThreshold

open SimpleGraph

namespace R3EvenAllMain

theorem upper_of_bound (k : ℕ) (bound : Even556.Bound k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k - 3)))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k - 3))) c) :
    ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i := by
  classical
  obtain ⟨i, h⟩ := exists_dense_colour _ c ((isEdgeColouring_top_iff c).mp hcol).1
  refine ⟨i, ?_⟩
  by_contra hfree
  have strict := bound (c i) hfree
  rw [show 8 * k - 3 - 1 = 8 * k - 4 by omega] at h
  exact strict.not_ge h

section Bounds

variable
    (hSmall : ∀ k : ℕ, 2 ≤ k → k < 25 → Even556.Bound k)
    (hTail : ∀ k : ℕ, 25 ≤ k → Even556.Bound k)

include hSmall hTail

theorem bound_of_ranges (k : ℕ) (hk : 2 ≤ k) : Even556.Bound k := by
  rcases (Even556.cutoff_partition k hk).1 with ⟨hle, hlt⟩ | hge
  · exact hSmall k hle hlt
  · exact hTail k hge

theorem erdos_556_all_even_upper_of_bounds (k : ℕ) (hk : 2 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k - 3)))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k - 3))) c) :
    ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i :=
  upper_of_bound k (bound_of_ranges hSmall hTail k hk) c hcol

theorem erdos_556_all_even_of_bounds (k : ℕ) (hk : 2 ≤ k) :
    multicolourRamsey (cycleGraph (2 * k)) 3 ≤ 8 * k - 3 := by
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph (2 * k) ⊑ c i}
  have witness : 8 * k - 3 ∈ S :=
    erdos_556_all_even_upper_of_bounds hSmall hTail k hk
  exact Nat.sInf_le witness

theorem erdos_556_all_even_n_of_bounds (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, show 4 * (2 * k) = 8 * k by omega]
  exact erdos_556_all_even_of_bounds hSmall hTail k (by omega)

end Bounds

/-- Extract a cyclic sequence. The length assumption supplies the numeral instance. -/
theorem referee_raw_erdos_556_all_even_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k - 3)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k - 3))) c →
      ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i)
    (f : Fin (8 * k - 3) → Fin (8 * k - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin (2 * k) → Fin (8 * k - 3)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  let : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨col, ⟨φ⟩⟩ := hUpper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  refine ⟨col, fun i => φ i, φ.injective, ?_⟩
  intro i
  have step : (cycleGraph (2 * k)).Adj i (i + 1) := by
    rw [cycleGraph_adj']
    exact Or.inr (by rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
  exact φ.toHom.map_rel step

#print axioms IsEdgeColouring
#print axioms multicolourRamsey
#print axioms exists_dense_colour
#print axioms upper_of_bound
#print axioms bound_of_ranges
#print axioms erdos_556_all_even_upper_of_bounds
#print axioms erdos_556_all_even_of_bounds
#print axioms erdos_556_all_even_n_of_bounds
#print axioms referee_raw_erdos_556_all_even_of_upper

end R3EvenAllMain
