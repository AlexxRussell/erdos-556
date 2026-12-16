import Mathlib

/-!
# A three-colouring of the complete graph on forty vertices avoiding monochromatic C₁₁

The two halves determine colour 0. Within each half the two blocks of ten
determine colour 1. The remaining edges form four cliques of order ten.
-/

open SimpleGraph

namespace R3C11Main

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

def witnessCol (u v : Fin 40) : Fin 3 :=
  if u.val / 20 = v.val / 20 then
    if u.val / 10 = v.val / 10 then 2 else 1
  else 0

theorem witnessCol_symm (u v : Fin 40) : witnessCol u v = witnessCol v u := by
  simp only [witnessCol, eq_comm]

def witnessGraph : Fin 3 → SimpleGraph (Fin 40) := colourGraph witnessCol witnessCol_symm

theorem witnessGraph_isEdgeColouring :
    IsEdgeColouring (⊤ : SimpleGraph (Fin 40)) witnessGraph :=
  colourGraph_isEdgeColouring witnessCol witnessCol_symm

/-- Alternating two labels along ten steps gives equal labels at the endpoints.
The closing edge of an eleven-cycle would require different labels. -/
private theorem no_c11_of_bipartition {V : Type*} {G : SimpleGraph V} (side : V → Fin 2)
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v) : ¬ (cycleGraph 11 ⊑ G) := by
  rintro ⟨φ⟩
  have step (i : Fin 11) : side (φ i) ≠ side (φ (i + 1)) :=
    hbip _ _ (φ.toHom.map_rel (by rw [cycleGraph_adj]; exact Or.inr (by simp)))
  have twice (i : Fin 11) : side (φ i) = side (φ (i + 1 + 1)) := by
    have h : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
    exact h _ _ _ (step i) (step (i + 1))
  exact step 10 ((twice 0).trans ((twice 2).trans
    ((twice 4).trans ((twice 6).trans (twice 8))))).symm

def half (u : Fin 40) : Fin 2 := ⟨u.val / 20, by omega⟩

def blockSide (u : Fin 40) : Fin 2 := ⟨u.val / 10 % 2, by omega⟩

def block (u : Fin 40) : Fin 4 := ⟨u.val / 10, by omega⟩

theorem witnessGraph_zero_bipartition (u v : Fin 40) (h : (witnessGraph 0).Adj u v) :
    half u ≠ half v := by
  have hc : witnessCol u v = 0 := h.2
  unfold witnessCol at hc
  simp only [ne_eq, Fin.ext_iff, half]
  split_ifs at hc <;> omega

theorem witnessGraph_one_bipartition (u v : Fin 40) (h : (witnessGraph 1).Adj u v) :
    blockSide u ≠ blockSide v := by
  have hc : witnessCol u v = 1 := h.2
  unfold witnessCol at hc
  simp only [ne_eq, Fin.ext_iff, blockSide]
  split_ifs at hc <;> omega

theorem witnessGraph_two_adj (u v : Fin 40) :
    (witnessGraph 2).Adj u v ↔ u ≠ v ∧ block u = block v := by
  change u ≠ v ∧ witnessCol u v = 2 ↔ _
  apply and_congr_right
  intro _
  simp only [witnessCol, block, Fin.ext_iff]
  split_ifs <;> omega

/-- Remainder modulo ten gives a bijection from each block to Fin 10. -/
theorem block_card (k : Fin 4) :
    (Finset.univ.filter (fun u : Fin 40 => block u = k)).card = 10 := by
  suffices (Finset.univ.filter (fun u : Fin 40 => block u = k)).card =
      (Finset.univ : Finset (Fin 10)).card by simpa using this
  apply Finset.card_bij (fun u _ => (⟨u.val % 10, by omega⟩ : Fin 10))
  · exact fun _ _ => Finset.mem_univ _
  · intro u hu v hv huv
    simp only [Finset.mem_filter, block, Fin.ext_iff] at hu hv huv
    omega
  · intro j _
    refine ⟨⟨10 * k.val + j.val, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp [block]; omega)⟩
    · apply Fin.ext
      dsimp
      omega

/-- A copy of a connected cycle is contained in a single block. -/
private theorem no_c11_of_small_blocks {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : ℕ} (label : V → Fin K) (hlabel : ∀ u v, G.Adj u v → label u = label v)
    (hsize : ∀ k, (Finset.univ.filter (fun u => label u = k)).card < 11) :
    ¬ (cycleGraph 11 ⊑ G) := by
  rintro ⟨φ⟩
  have along {i j : Fin 11} (p : (cycleGraph 11).Walk i j) : label (φ i) = label (φ j) := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hlabel _ _ (φ.toHom.map_rel h)).trans ih
  have hle : (Finset.univ : Finset (Fin 11)).card ≤
      (Finset.univ.filter (fun u => label u = label (φ 0))).card := by
    refine Finset.card_le_card_of_injOn φ.toHom ?_ φ.injective.injOn
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycleGraph_preconnected i 0).elim along⟩
  exact (hsize (label (φ 0))).not_ge (by simpa using hle)

theorem witness_c11_free (i : Fin 3) : ¬ (cycleGraph 11 ⊑ witnessGraph i) := by
  fin_cases i
  · exact no_c11_of_bipartition half witnessGraph_zero_bipartition
  · exact no_c11_of_bipartition blockSide witnessGraph_one_bipartition
  · exact no_c11_of_small_blocks block (fun u v h => ((witnessGraph_two_adj u v).mp h).2)
      (fun k => by rw [block_card]; decide)

theorem r3_c11_lower_bound_40 :
    ∃ c : Fin 3 → SimpleGraph (Fin 40), IsEdgeColouring (⊤ : SimpleGraph (Fin 40)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i) :=
  ⟨witnessGraph, witnessGraph_isEdgeColouring, witness_c11_free⟩

theorem r3_c11_lower_bound_of_le_40 (N : ℕ) (hN : N ≤ 40) :
    ∃ c : Fin 3 → SimpleGraph (Fin N), IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i) := by
  obtain ⟨c, hc, hfree⟩ := r3_c11_lower_bound_40
  obtain ⟨hcov, hdisj⟩ := (isEdgeColouring_top_iff c).mp hc
  let e : Fin N ↪ Fin 40 := Fin.castLEEmb hN
  refine ⟨fun i => (c i).comap e, (isEdgeColouring_top_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun u v h => hcov (e u) (e v) (e.injective.ne h)
  · exact fun i j hij u v => hdisj i j hij (e u) (e v)
  · rintro i ⟨φ⟩
    exact hfree i ⟨⟨⟨fun k => e (φ k), fun h => φ.toHom.map_rel h⟩,
      e.injective.comp φ.injective⟩⟩

theorem referee_raw_r3_c11_lower_bound :
    ∃ f : Fin 40 → Fin 40 → Fin 3, (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin 11 → Fin 40), Function.Injective v →
        ¬ (∀ i : Fin 11, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) := by
  refine ⟨witnessCol, witnessCol_symm, ?_⟩
  intro col v hinj hcyc
  have step (i : Fin 11) : (witnessGraph col).Adj (v i) (v (i + 1)) := hcyc i
  apply witness_c11_free col
  refine ⟨⟨⟨v, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hab
  rcases hab with rfl | rfl
  · exact (step b).symm
  · exact step a

#print axioms IsEdgeColouring
#print axioms multicolourRamsey
#print axioms isEdgeColouring_top_iff
#print axioms colourGraph
#print axioms colourGraph_isEdgeColouring
#print axioms witnessCol
#print axioms witnessCol_symm
#print axioms witnessGraph
#print axioms witnessGraph_isEdgeColouring
#print axioms half
#print axioms blockSide
#print axioms block
#print axioms witnessGraph_zero_bipartition
#print axioms witnessGraph_one_bipartition
#print axioms witnessGraph_two_adj
#print axioms block_card
#print axioms witness_c11_free
#print axioms r3_c11_lower_bound_40
#print axioms r3_c11_lower_bound_of_le_40
#print axioms referee_raw_r3_c11_lower_bound

end R3C11Main
