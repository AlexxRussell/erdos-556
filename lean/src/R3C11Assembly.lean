import C11Lower40

/-!
# Assembly for C₁₁

Coverage alone forces at least 274 edges in one colour. The graph upper bound
and the Ramsey equality take the independence and edge bounds as arguments.
-/

open SimpleGraph

namespace R3C11Main

/-- Count ordered pairs. Overlap can only increase the sum of the three counts. -/
theorem exists_color_ge_274 (c : Fin 3 → SimpleGraph (Fin 41)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin 41, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) :
    ∃ i : Fin 3, 274 ≤ (c i).edgeFinset.card := by
  let E : Fin 3 → Finset (Fin 41 × Fin 41) :=
    fun i => Finset.univ.filter fun (u, v) => (c i).Adj u v
  have hsub : (Finset.univ : Finset (Fin 41)).offDiag ⊆ Finset.univ.biUnion E := by
    intro ⟨u, v⟩ hp
    obtain ⟨i, hi⟩ := hcov u v (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  by_contra hnone
  have hcap (i : Fin 3) : (E i).card ≤ 2 * 273 := by
    have hi : (c i).edgeFinset.card < 274 := lt_of_not_ge fun h => hnone ⟨i, h⟩
    exact (c i).two_mul_card_edgeFinset.symm.le.trans (Nat.mul_le_mul_left 2 (by omega))
  have hcount : 41 * 40 ≤ 3 * (2 * 273) := calc
    41 * 40 = (Finset.univ : Finset (Fin 41)).offDiag.card := by simp [Finset.offDiag_card]
    _ ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3)).card * (2 * 273) :=
      Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hcap i
    _ = 3 * (2 * 273) := by simp
  omega

section Bounds

variable
    (hBridge : ∀ (c : Fin 3 → SimpleGraph (Fin 41)),
      (∀ u v : Fin 41, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) →
      (∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 41, ¬ ((c i).Adj u v ∧ (c j).Adj u v)) →
      (∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i)) →
      ∀ i : Fin 3, ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 15)
    (hEdges : ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj],
      ¬ (cycleGraph 11 ⊑ G) →
      (∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15) →
      G.edgeFinset.card ≤ 273)

include hBridge hEdges

theorem r3_c11_upper_bound_41_of_bounds :
    ∀ c : Fin 3 → SimpleGraph (Fin 41), IsEdgeColouring (⊤ : SimpleGraph (Fin 41)) c →
      ∃ i : Fin 3, cycleGraph 11 ⊑ c i := by
  classical
  intro c hc
  obtain ⟨hcov, hdisj⟩ := (isEdgeColouring_top_iff c).mp hc
  obtain ⟨i, hi⟩ := exists_color_ge_274 c hcov
  by_contra hnone
  have hfree : ∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i) := fun j hj => hnone ⟨j, hj⟩
  have hle := hEdges (c i) (hfree i) (hBridge c hcov hdisj hfree i)
  omega

theorem r3_c11_eq_41_of_bounds : multicolourRamsey (cycleGraph 11) 3 = 41 := by
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph 11 ⊑ c i}
  have h41 : 41 ∈ S := r3_c11_upper_bound_41_of_bounds hBridge hEdges
  change sInf S = 41
  refine le_antisymm (Nat.sInf_le h41) (le_csInf ⟨41, h41⟩ ?_)
  intro N hN
  by_contra hlt
  obtain ⟨c, hc, hfree⟩ := r3_c11_lower_bound_of_le_40 N (by omega)
  obtain ⟨i, hi⟩ := hN c hc
  exact hfree i hi

end Bounds

/-- Read a graph copy in the colour classes of a symmetric function as an
injective cyclic sequence, including the edge from position ten to zero. -/
theorem referee_raw_r3_c11_upper_bound_of_upper
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin 41), IsEdgeColouring (⊤ : SimpleGraph (Fin 41)) c →
      ∃ i : Fin 3, cycleGraph 11 ⊑ c i) :
    ∀ f : Fin 41 → Fin 41 → Fin 3, (∀ u v, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 11 → Fin 41), Function.Injective v ∧
        ∀ i : Fin 11, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  intro f hsym
  obtain ⟨col, ⟨φ⟩⟩ := hUpper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  refine ⟨col, fun i => φ i, φ.injective, ?_⟩
  intro i
  have hadj : (cycleGraph 11).Adj i (i + 1) := by
    rw [cycleGraph_adj]
    exact Or.inr (by simp)
  exact φ.toHom.map_rel hadj

#print axioms exists_color_ge_274
#print axioms r3_c11_upper_bound_41_of_bounds
#print axioms r3_c11_eq_41_of_bounds
#print axioms referee_raw_r3_c11_upper_bound_of_upper

end R3C11Main
