import Mathlib
import AutoK32Control
import Piece1Unconditional
import StrongBridge
import Piece3Unconditional
import SparseBranchB

/-!
# End-to-End Stock Lean 4.33.1 Assembly for $R_3(C_9) = 33$ (Bondy–Erdős #556, $n = 9$)

Pre-links all three completed unconditional pieces + the explicit $K_{32}$ lower bound:
- **Lower bound (`AutoK32Control.olean`):** explicit 3-coloring of `K_32` with no monochromatic `C_9`
  (gives `33 ≤ multicolourRamsey (cycleGraph 9) 3` unconditionally).
- **Piece 1 (`Piece1Unconditional.olean`):** `ex(33, {C_9, C_{10}}) ≤ 175` and monochromatic `C_{10}`
  with `≥ 176` edges in any `C_9`-free 3-coloring of `K_{33}`.
- **Piece 2 (`StrongBridge.olean`):** unconditional Strong Bridge `α(c i) ≤ 12` for every color `i`
  in any `C_9`-free 3-coloring of `K_{33}`.
- **Piece 3 (`Piece3Unconditional.olean`):** unconditional Theorem 7.3 — any `C_9`-free graph on
  `Fin 33` with `α(G) ≤ 12` containing a dense independent `5 + 5` seed (`≥ 22` cross-edges) has
  `G.edgeFinset.card ≤ 173`.

Parameterizes ONLY on Piece 4 (`hSparse : sparse_branch_b_le_175`), so the instant Piece 4 lands,
`multicolourRamsey (cycleGraph 9) 3 = 33` follows in 1 line.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace R3C9Main

open SimpleGraph

/-- Exact `FormalConjecturesForMathlib` definition of `SimpleGraph.IsEdgeColouring`:
    `H = ⨆ i, c i` and pairwise disjointness `∀ i j, i ≠ j → Disjoint (c i) (c j)`. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- Exact `FormalConjecturesForMathlib` (`Erdos556`) definition of `SimpleGraph.multicolourRamsey`:
    the least `N` such that every `k`-edge-colouring of `K_N` contains a monochromatic copy of `G`. -/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

/-- **Unconditional Lower Bound (`r3_c9_lower_bound_32`):**
    There exists a 3-edge-coloring of `K_{32}` with no monochromatic `C_9`. -/
theorem r3_c9_lower_bound_32 :
    ∃ c : Fin 3 → SimpleGraph (Fin 32),
      IsEdgeColouring (⊤ : SimpleGraph (Fin 32)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i) := by
  let c : Fin 3 → SimpleGraph (Fin 32) := AutoR3C9.witnessGraph
  refine ⟨c, ⟨?_, ?_⟩, AutoR3C9.witness_c9_free.2⟩
  · ext u v
    simp only [top_adj, iSup, SimpleGraph.sSup_adj]
    constructor
    · intro hne
      obtain ⟨i, hi⟩ := AutoR3C9.witness_c9_free.1 u v hne
      exact ⟨c i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hne, _⟩
      exact hne
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    exact hij (h1.2.symm.trans h2.2)

/-- **Unconditional Lower Bound for all `N ≤ 32` (`r3_c9_lower_bound_of_le_32`):**
    Restricting `AutoR3C9.witnessGraph` to `Fin N` gives a `C_9`-free 3-coloring of `K_N`. -/
theorem r3_c9_lower_bound_of_le_32 (N : ℕ) (hN : N ≤ 32) :
    ∃ c : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i) := by
  obtain ⟨c32, ⟨hcov32, hdisj32⟩, hno9_32⟩ := r3_c9_lower_bound_32
  let emb : Fin N ↪ Fin 32 := Fin.castLEEmb hN
  let c : Fin 3 → SimpleGraph (Fin N) := fun i => (c32 i).comap emb
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · ext u v
    simp only [top_adj, iSup, SimpleGraph.sSup_adj, Set.mem_range, exists_exists_eq_and, c, comap_adj]
    constructor
    · intro hne
      have hne32 : emb u ≠ emb v := fun h => hne (emb.injective h)
      have htop : (⊤ : SimpleGraph (Fin 32)).Adj (emb u) (emb v) := hne32
      rw [hcov32] at htop
      simpa [iSup, SimpleGraph.sSup_adj] using htop
    · rintro ⟨i, hadj⟩
      intro heq; subst heq
      exact (c32 i).loopless.irrefl _ hadj
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and, c, comap_adj]
    intro h1 h2
    have hbot : (c32 i ⊓ c32 j).Adj (emb u) (emb v) := ⟨h1, h2⟩
    rw [disjoint_iff.mp (hdisj32 i j hij)] at hbot
    exact hbot
  · intro i ⟨φ⟩
    apply hno9_32 i
    exact ⟨⟨⟨fun k => emb (φ k), fun hab => φ.toHom.map_rel hab⟩, emb.injective.comp φ.injective⟩⟩

/-- **Upper Bound on `K_{33}` Linking Pieces 1 + 2 + 3 (`r3_c9_upper_bound_33_of_sparse`):**
    Every 3-edge-coloring of `K_{33}` contains a monochromatic `C_9`, given Piece 4 (`hSparse`). -/
theorem r3_c9_upper_bound_33_of_sparse
    (hSparse : ∀ (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj],
      ¬ (cycleGraph 9 ⊑ G) →
      (∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12) →
      (∀ A B : Finset (Fin 33), ¬ R3C9Piece3.DenseSeed G A B) →
      G.edgeFinset.card ≤ 175)
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 33)) c) :
    ∃ i : Fin 3, cycleGraph 9 ⊑ c i := by
  classical
  by_contra hno9_ex
  push Not at hno9_ex
  have hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i) := fun i hc => (hno9_ex i).false hc.some
  have hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v := by
    intro u v hne
    have htop : (⊤ : SimpleGraph (Fin 33)).Adj u v := hne
    rw [hcol.1] at htop
    simpa [iSup, SimpleGraph.sSup_adj] using htop
  have hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 33, ¬ ((c i).Adj u v ∧ (c j).Adj u v) := by
    intro i j hij u v ⟨h1, h2⟩
    have hbot : (c i ⊓ c j).Adj u v := ⟨h1, h2⟩
    rw [disjoint_iff.mp (hcol.2 i j hij)] at hbot
    exact hbot
  -- Piece 1: some color `i` has `≥ 176` edges (and a `C_{10}`)
  obtain ⟨i, h176, _⟩ := R3C9Piece1.exists_mono_c10_in_k33_uncond c hcov hno9
  -- Piece 2: unconditional Strong Bridge gives `α(c i) ≤ 12`
  have halpha12 : ∀ I : Finset (Fin 33),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 12 :=
    R3C9StrongBridge.strong_bridge_alpha_le_12 c hcov hdisj hno9 i
  -- Piece 3 vs Piece 4 dichotomy on dense `5 + 5` seeds (`≥ 22` cross-edges)
  by_cases hdense : ∃ A B : Finset (Fin 33), R3C9Piece3.DenseSeed (c i) A B
  · -- Piece 3: dense seed ⇒ `e(c i) ≤ 173`, contradicting `176 ≤ e(c i)`!
    obtain ⟨A, B, hseed⟩ := hdense
    have h173 := R3C9Piece3.piece3_dense_bipartite_le_173_uncond (hno9 i) halpha12 hseed
    omega
  · -- Piece 4: no dense seed ⇒ `e(c i) ≤ 175`, contradicting `176 ≤ e(c i)`!
    push Not at hdense
    have h175 := hSparse (c i) (hno9 i) halpha12 hdense
    omega

/-- **Main Theorem (`r3_c9_eq_33_of_sparse`):**
    Exact `FormalConjectures` / `Erdos556` statement:
    `multicolourRamsey (cycleGraph 9) 3 = 33`,
    linking Pieces 1 + 2 + 3 + Lower Bound `K_{32}` and parameterized ONLY on Piece 4 (`hSparse`). -/
theorem r3_c9_eq_33_of_sparse
    (hSparse : ∀ (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj],
      ¬ (cycleGraph 9 ⊑ G) →
      (∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12) →
      (∀ A B : Finset (Fin 33), ¬ R3C9Piece3.DenseSeed G A B) →
      G.edgeFinset.card ≤ 175) :
    multicolourRamsey (cycleGraph 9) 3 = 33 := by
  unfold multicolourRamsey
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph 9 ⊑ c i}
  have h33_mem : 33 ∈ S := fun c hcol => r3_c9_upper_bound_33_of_sparse hSparse c hcol
  have hle : sInf S ≤ 33 := Nat.sInf_le h33_mem
  have hge : 33 ≤ sInf S := by
    refine le_csInf ⟨33, h33_mem⟩ ?_
    intro N hN
    by_contra hlt
    obtain ⟨c, hcol, hno9⟩ := r3_c9_lower_bound_of_le_32 N (by omega)
    obtain ⟨i, hi⟩ := hN c hcol
    exact hno9 i hi
  exact le_antisymm hle hge

/-- **UNCONDITIONAL UPPER BOUND (`r3_c9_upper_bound_33`):**
    Every 3-edge-coloring of `K_{33}` contains a monochromatic `C_9`!
    Links Pieces 1 (`Piece1Unconditional`), 2 (`StrongBridge`), 3 (`Piece3Unconditional`),
    and 4 (`SparseBranchB`). -/
theorem r3_c9_upper_bound_33
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 33)) c) :
    ∃ i : Fin 3, cycleGraph 9 ⊑ c i :=
  r3_c9_upper_bound_33_of_sparse
    (fun G _ hno9 halpha12 hnoDense =>
      R3C9BranchB.sparse_branchB_le_175 G hno9 halpha12 fun A B hdisj hA5 hB5 hiA hiB =>
        Nat.lt_of_not_ge fun hge => hnoDense A B ⟨hdisj, hA5, hB5, hiA, hiB, hge⟩)
    c hcol

/-- **UNCONDITIONAL MAIN THEOREM (`r3_c9_eq_33`):**
    $R_3(C_9) = 33$ (Bondy–Erdős #556, $n = 9$), matching `FormalConjectures` / `Erdos556`:
    `multicolourRamsey (cycleGraph 9) 3 = 33`. -/
theorem r3_c9_eq_33 : multicolourRamsey (cycleGraph 9) 3 = 33 :=
  r3_c9_eq_33_of_sparse fun G _ hno9 halpha12 hnoDense =>
    R3C9BranchB.sparse_branchB_le_175 G hno9 halpha12 fun A B hdisj hA5 hB5 hiA hiB =>
      Nat.lt_of_not_ge fun hge => hnoDense A B ⟨hdisj, hA5, hB5, hiA, hiB, hge⟩

#print axioms r3_c9_lower_bound_32
#print axioms r3_c9_lower_bound_of_le_32
#print axioms r3_c9_upper_bound_33
#print axioms r3_c9_eq_33

end R3C9Main
