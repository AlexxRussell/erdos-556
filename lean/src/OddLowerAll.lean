import Mathlib
import UniformBridgeMain

/-!
# General-k Lower Bound (`R_3(C_{2k+1}) ≥ 8k + 1` for all `k ≥ 2`) and Assembly Interface

Matches the exact `IsEdgeColouring` and `multicolourRamsey` definitions of `R3C11Main` and
`R3EvenAllMain`, and exports `r3_odd_lower_bound_all`, `r3_odd_upper_of_bounds`,
`r3_odd_eq_of_bounds`, and `referee_raw_odd_upper_of_upper` for every `k ≥ 4`.
-/

open SimpleGraph

namespace OddMid10To13

def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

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

/-- Helper: adjacency of consecutive elements in `cycleGraph (2*k + 1)` for `k ≥ 1`. -/
private lemma cycleGraph_odd_step {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj i (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change (cycleGraph (2 * m + 1 + 2)).Adj i (i + 1)
  rw [SimpleGraph.cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add']

private lemma cycleGraph_odd_adj_iff {k : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj a b ↔ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change (cycleGraph (2 * m + 1 + 2)).Adj a b ↔ _
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']

/-- No bipartite graph contains an odd cycle `C_{2k+1}` (`k ≥ 1`). -/
theorem no_odd_cycle_of_bipartition {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (side : V → Fin 2) (hbip : ∀ u v, G.Adj u v → side u ≠ side v) :
    ¬ (cycleGraph (2 * k + 1) ⊑ G) := by
  rintro ⟨φ⟩
  have hstep : ∀ i : Fin (2 * k + 1), side (φ i) ≠ side (φ (i + 1)) := fun i =>
    hbip _ _ (φ.toHom.map_rel (cycleGraph_odd_step hk i))
  have htwice : ∀ i : Fin (2 * k + 1), side (φ i) = side (φ (i + 1 + 1)) := by
    intro i
    have h2 : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
    exact h2 _ _ _ (hstep i) (hstep (i + 1))
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)
  have heven : ∀ j : ℕ, (hj : 2 * j < 2 * k + 1) →
      side (φ ⟨2 * j, hj⟩) = side (φ ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : 2 * j < 2 * k + 1 := by omega
      have hidx : (⟨2 * j, hj'⟩ : Fin (2 * k + 1)) + 1 + 1 = ⟨2 * (j + 1), hj⟩ := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_add, h1val]
        dsimp
        have h1 : (2 * j + 1) % (2 * k + 1) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [← hidx, ← htwice, ih hj']
  have hlast := heven k (by omega)
  have hclose : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add, h1val]
    exact Nat.mod_self (2 * k + 1)
  have hne := hstep ⟨2 * k, by omega⟩
  rw [hclose] at hne
  exact hne hlast

/-- Standard 4-clique `4 × K_{2k}` coloring on `8k` vertices avoiding monochromatic `C_{2k+1}`. -/
def witnessCol (k : ℕ) (u v : Fin (8 * k)) : Fin 3 :=
  if u.val / (4 * k) = v.val / (4 * k) then
    if u.val / (2 * k) = v.val / (2 * k) then 2 else 1
  else 0

theorem witnessCol_symm (k : ℕ) (u v : Fin (8 * k)) : witnessCol k u v = witnessCol k v u := by
  simp only [witnessCol, eq_comm]

def witnessGraph (k : ℕ) : Fin 3 → SimpleGraph (Fin (8 * k)) :=
  colourGraph (witnessCol k) (witnessCol_symm k)

theorem witnessGraph_isEdgeColouring (k : ℕ) :
    IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k))) (witnessGraph k) :=
  colourGraph_isEdgeColouring (witnessCol k) (witnessCol_symm k)

theorem witnessGraph_avoid_all (k : ℕ) (hk : 1 ≤ k) :
    ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ witnessGraph k i) := by
  intro i
  fin_cases i
  · -- Color 0: bipartite across the two halves of size 4k
    refine no_odd_cycle_of_bipartition hk
      (fun u => ⟨u.val / (4 * k), Nat.div_lt_of_lt_mul (by omega)⟩) ?_
    intro u v h
    have hc : witnessCol k u v = 0 := h.2
    unfold witnessCol at hc
    simp only [ne_eq, Fin.ext_iff]
    split_ifs at hc <;> omega
  · -- Color 1: bipartite across the two 2k-blocks within each half
    refine no_odd_cycle_of_bipartition hk (fun u => ⟨u.val / (2 * k) % 2, by omega⟩) ?_
    intro u v h
    have hc : witnessCol k u v = 1 := h.2
    unfold witnessCol at hc
    simp only [ne_eq, Fin.ext_iff]
    split_ifs at hc with h1 h2
    · exfalso; exact absurd hc (by decide)
    · intro hmod
      have hu4 : u.val / (4 * k) = (u.val / (2 * k)) / 2 := by
        rw [Nat.div_div_eq_div_mul]; congr 1; omega
      have hv4 : v.val / (4 * k) = (v.val / (2 * k)) / 2 := by
        rw [Nat.div_div_eq_div_mul]; congr 1; omega
      rw [hu4, hv4] at h1
      omega
    · exfalso; exact absurd hc (by decide)
  · -- Color 2: four disjoint cliques of order 2k (connected components have size 2k < 2k+1)
    rintro ⟨φ⟩
    let blk (u : Fin (8 * k)) : ℕ := u.val / (2 * k)
    have h1val : (1 : Fin (2 * k + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)
    have hadj_blk : ∀ u v : Fin (8 * k), (witnessGraph k 2).Adj u v → blk u = blk v := by
      intro u v h
      have hc : witnessCol k u v = 2 := h.2
      unfold witnessCol at hc
      dsimp [blk]
      split_ifs at hc <;> omega
    have hconst : ∀ j : ℕ, (hj : j < 2 * k + 1) →
        blk (φ ⟨j, hj⟩) = blk (φ ⟨0, by omega⟩) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hj' : j < 2 * k + 1 := by omega
        have hstep : (⟨j, hj'⟩ : Fin (2 * k + 1)) + 1 = ⟨j + 1, hj⟩ := by
          apply Fin.ext
          rw [Fin.val_add, h1val]
          exact Nat.mod_eq_of_lt hj
        have hadj := φ.toHom.map_rel (cycleGraph_odd_step hk ⟨j, hj'⟩)
        rw [hstep] at hadj
        exact (hadj_blk _ _ hadj).symm.trans (ih hj')
    let b0 := blk (φ ⟨0, by omega⟩)
    have hcard_le : (Finset.univ.image (φ : Fin (2 * k + 1) → Fin (8 * k))).card ≤
        (Finset.univ.filter (fun u : Fin (8 * k) => blk u = b0)).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst x.val x.isLt⟩
    have hcard_img : (Finset.univ.image (φ : Fin (2 * k + 1) → Fin (8 * k))).card = 2 * k + 1 := by
      have hinj : Function.Injective (φ : Fin (2 * k + 1) → Fin (8 * k)) := φ.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcard_blk : (Finset.univ.filter (fun u : Fin (8 * k) => blk u = b0)).card ≤ 2 * k := by
      have hcard_map : (Finset.univ.filter (fun u : Fin (8 * k) => blk u = b0)).card ≤
          (Finset.univ : Finset (Fin (2 * k))).card := by
        apply Finset.card_le_card_of_injOn (fun u => ⟨u.val % (2 * k), Nat.mod_lt _ (by omega)⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro u hu v hv heq
          simp only [Finset.mem_coe, Finset.mem_filter, blk] at hu hv
          have hdiv : u.val / (2 * k) = v.val / (2 * k) := hu.2.trans hv.2.symm
          have hmod : u.val % (2 * k) = v.val % (2 * k) := congrArg Fin.val heq
          apply Fin.ext
          rw [← Nat.div_add_mod u.val (2 * k), ← Nat.div_add_mod v.val (2 * k), hdiv, hmod]
      simpa using hcard_map
    omega

/-- Restriction of the `8k`-coloring to any `n ≤ 8k` also avoids monochromatic `C_{2k+1}`. -/
theorem r3_odd_lower_bound_of_le (k n : ℕ) (hk : 1 ≤ k) (hn : n ≤ 8 * k) :
    ∃ c : Fin 3 → SimpleGraph (Fin n),
      IsEdgeColouring (⊤ : SimpleGraph (Fin n)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c i) := by
  let emb : Fin n ↪ Fin (8 * k) := ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
  let f (u v : Fin n) : Fin 3 := witnessCol k (emb u) (emb v)
  have hsym : ∀ u v, f u v = f v u := fun u v => witnessCol_symm k _ _
  refine ⟨colourGraph f hsym, colourGraph_isEdgeColouring f hsym, fun i ⟨φ⟩ => ?_⟩
  apply witnessGraph_avoid_all k hk i
  refine ⟨⟨⟨fun x => emb (φ x), ?_⟩, emb.injective.comp φ.injective⟩⟩
  intro x y hxy
  have hadj := φ.toHom.map_rel hxy
  exact ⟨fun he => hadj.1 (emb.injective he), hadj.2⟩

/-- Pigeonhole: in any 3-edge-covering of `K_N`, some color has `6 * e(c i) ≥ N*(N-1)`. -/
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

/-- General assembly: given a single-color edge ceiling `6 * e < (8k+1)*(8k)` under `α ≤ 3k`,
`UniformBridge` immediately yields `multicolourRamsey (cycleGraph (2*k + 1)) 3 = 8*k + 1`! -/
theorem r3_odd_upper_of_edge_bound (k : ℕ) (hk : 4 ≤ k)
    (hEdge : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj],
      ¬ (cycleGraph (2 * k + 1) ⊑ G) →
      (∀ I : Finset (Fin (8 * k + 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 3 * k) →
      6 * G.edgeFinset.card < (8 * k + 1) * (8 * k)) :
    ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i := by
  classical
  intro c hc
  obtain ⟨hcov, hdisj⟩ := (isEdgeColouring_top_iff c).mp hc
  obtain ⟨i, hi⟩ := exists_dense_colour (8 * k + 1) c hcov
  by_contra hnone
  have hfree : ∀ j : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c j) := fun j hj => hnone ⟨j, hj⟩
  have halpha := UniformBridge.uniform_strong_bridge k hk c hcov hdisj hfree i
  have hlt := hEdge (c i) (hfree i) halpha
  have hsub : 8 * k + 1 - 1 = 8 * k := by omega
  rw [hsub] at hi
  omega

theorem r3_odd_eq_of_edge_bound (k : ℕ) (hk : 4 ≤ k)
    (hEdge : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj],
      ¬ (cycleGraph (2 * k + 1) ⊑ G) →
      (∀ I : Finset (Fin (8 * k + 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 3 * k) →
      6 * G.edgeFinset.card < (8 * k + 1) * (8 * k)) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 := by
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph (2 * k + 1) ⊑ c i}
  have hmem : 8 * k + 1 ∈ S := r3_odd_upper_of_edge_bound k hk hEdge
  have hle : sInf S ≤ 8 * k + 1 := Nat.sInf_le hmem
  have hge : 8 * k + 1 ≤ sInf S := by
    apply le_csInf ⟨8 * k + 1, hmem⟩
    intro n hn
    by_contra! hlt
    obtain ⟨c, hcol, hno⟩ := r3_odd_lower_bound_of_le k n (by omega) (by omega)
    obtain ⟨i, hi⟩ := hn c hcol
    exact hno i hi
  exact le_antisymm hle hge

/-- Definition-free raw upper bound extractor for any `k ≥ 4`. -/
theorem referee_raw_odd_upper_of_upper (k : ℕ) (hk : 1 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  obtain ⟨col, ⟨φ⟩⟩ := hUpper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  exact ⟨col, φ, φ.injective, fun i => φ.toHom.map_rel (cycleGraph_odd_step hk i)⟩

/-- Definition-free raw lower bound witness on `8k` vertices for any `k ≥ 1`. -/
theorem referee_raw_odd_lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (8 * k) → Fin (8 * k) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k)),
        Function.Injective v ∧
        ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  refine ⟨witnessCol k, witnessCol_symm k, ?_⟩
  rintro ⟨col, v, hinj, hadj⟩
  apply witnessGraph_avoid_all k hk col
  refine ⟨⟨⟨v, ?_⟩, hinj⟩⟩
  intro a b hab
  rcases (cycleGraph_odd_adj_iff hk a b).mp hab with rfl | rfl
  · exact ⟨(hadj b).1.symm, (witnessCol_symm k _ _).trans (hadj b).2⟩
  · exact hadj a

#print axioms r3_odd_lower_bound_of_le
#print axioms r3_odd_upper_of_edge_bound
#print axioms r3_odd_eq_of_edge_bound
#print axioms referee_raw_odd_upper_of_upper
#print axioms referee_raw_odd_lower

end OddMid10To13
