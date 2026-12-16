module

public import Mathlib

@[expose] public section

open SimpleGraph

namespace R3EvenAllMain

def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

/-- Coverage and disjointness expressed pointwise, including on an empty vertex type. -/
theorem isEdgeColouring_top_iff {V ι : Type*} (c : ι → SimpleGraph V) :
    IsEdgeColouring (⊤ : SimpleGraph V) c ↔
      (∀ u v : V, u ≠ v → ∃ i, (c i).Adj u v) ∧
      (∀ i j : ι, i ≠ j → ∀ u v : V, ¬ ((c i).Adj u v ∧ (c j).Adj u v)) := by
  unfold IsEdgeColouring
  apply and_congr
  · constructor
    · intro h u v huv
      rw [← SimpleGraph.iSup_adj, ← h]
      exact huv
    · intro h
      ext u v
      rw [top_adj, SimpleGraph.iSup_adj]
      exact ⟨h u v, fun ⟨_, ha⟩ => ha.ne⟩
  · simp only [SimpleGraph.disjoint_left, not_and]

/-- The diagonal values of a symmetric function never give graph edges. -/
def colourGraph {V : Type*} (f : V → V → Fin 3) (hsym : ∀ u v, f u v = f v u)
    (i : Fin 3) : SimpleGraph V where
  Adj u v := u ≠ v ∧ f u v = i
  symm := ⟨fun u v h => ⟨h.1.symm, (hsym u v).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem colourGraph_isEdgeColouring {V : Type*} (f : V → V → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    IsEdgeColouring (⊤ : SimpleGraph V) (colourGraph f hsym) := by
  apply (isEdgeColouring_top_iff _).mpr
  exact ⟨fun u v h => ⟨f u v, h, rfl⟩,
    fun _ _ hij _ _ ⟨hi, hj⟩ => hij (hi.2.symm.trans hj.2)⟩

/-- Count ordered pairs. Overlap can only increase the sum of the three counts. -/
theorem exists_dense_colour (N : ℕ) (c : Fin 3 → SimpleGraph (Fin N)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin N, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) :
    ∃ i : Fin 3, N * (N - 1) ≤ 6 * (c i).edgeFinset.card := by
  let E : Fin 3 → Finset (Fin N × Fin N) :=
    fun i => Finset.univ.filter fun (u, v) => (c i).Adj u v
  have hsub : (Finset.univ : Finset (Fin N)).offDiag ⊆ Finset.univ.biUnion E := by
    intro ⟨u, v⟩ hp
    obtain ⟨i, hi⟩ := hcov u v (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcount : N * (N - 1) ≤ ∑ i, (E i).card := calc
    N * (N - 1) = (Finset.univ : Finset (Fin N)).offDiag.card := by simp [Finset.offDiag_card, Nat.mul_sub]
    _ ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (E i).card := Finset.card_biUnion_le
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => (E i).card) Finset.univ_nonempty
  have hle := hcount.trans (Finset.sum_le_sum hmax)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have he : 2 * (c i).edgeFinset.card = (E i).card := (c i).two_mul_card_edgeFinset
  exact ⟨i, by omega⟩

end R3EvenAllMain
