import Mathlib

/-!
# Shared Base Definitions and Universal Lower Bound for Odd-Cycle Ramsey Numbers

Provides:
1. Exact `IsEdgeColouring` and `multicolourRamsey` matching `R3EvenAllMain` and `R3C11Main`.
2. Universal lower bound `R_3(C_{2k+1}) ≥ 8k + 1` (four green `K_{2k}` cliques, two blue
   complete bipartite pairs, red between pairs) for every `k ≥ 2`.
3. Induced-subgraph edge counting, 2-connectivity, separator splitting, `block_induction`,
   and general-`k` cycle/path predicates (`Cyc`, `HasC`, `Bip`, `DenseSeed`, `SeedFree`).
-/

open SimpleGraph Finset

namespace OddMid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! ## 1. Ramsey Interface (Identical to `R3EvenAllMain` and `R3C11Main`) -/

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

/-- Coverage alone forces a colour with `6 * e(c_i) ≥ N * (N - 1)`. -/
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

/-! ## 2. Universal Lower Bound `R_3(C_{2k+1}) ≥ 8k + 1` for all `k ≥ 2` -/

def lowerCol (k : ℕ) (u v : Fin (8 * k)) : Fin 3 :=
  if u.val / (4 * k) = v.val / (4 * k) then
    if u.val / (2 * k) = v.val / (2 * k) then 2 else 1
  else 0

theorem lowerCol_symm (k : ℕ) (u v : Fin (8 * k)) : lowerCol k u v = lowerCol k v u := by
  simp only [lowerCol, eq_comm]

def lowerGraph (k : ℕ) : Fin 3 → SimpleGraph (Fin (8 * k)) :=
  colourGraph (lowerCol k) (lowerCol_symm k)

theorem lowerGraph_isEdgeColouring (k : ℕ) :
    IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k))) (lowerGraph k) :=
  colourGraph_isEdgeColouring (lowerCol k) (lowerCol_symm k)

private theorem no_odd_cycle_of_bipartition {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (side : V → Fin 2)
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v) : ¬ (cycleGraph (2 * k + 1) ⊑ G) := by
  rintro ⟨φ⟩
  have hstep : ∀ i : Fin (2 * k + 1), side (φ i) ≠ side (φ (i + 1)) := by
    intro i
    apply hbip
    apply φ.toHom.map_rel
    rw [cycleGraph_adj']
    right
    rw [add_sub_cancel_left]
    exact Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)
  have hpar : ∀ t : ℕ, (ht : t ≤ 2 * k) →
      side (φ ⟨t, by omega⟩) = if t % 2 = 0 then side (φ 0) else 1 - side (φ 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have hsucc : (⟨t, by omega⟩ : Fin (2 * k + 1)) + 1 = ⟨t + 1, by omega⟩ := by
        apply Fin.ext
        change (t + (1 : Fin (2 * k + 1)).val) % (2 * k + 1) = t + 1
        rw [show (1 : Fin (2 * k + 1)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hne := hstep ⟨t, by omega⟩
      rw [hsucc, prev] at hne
      have hfin : ∀ a b : Fin 2, a ≠ b → b = 1 - a := by decide
      have hfin2 : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
      by_cases he : t % 2 = 0
      · rw [if_pos he] at hne
        rw [if_neg (by omega)]
        exact hfin _ _ hne
      · rw [if_neg he] at hne
        rw [if_pos (by omega)]
        rw [hfin _ _ hne, hfin2]
  have hlast := hpar (2 * k) le_rfl
  rw [if_pos (by omega)] at hlast
  have hwrap : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) + 1 = 0 := by
    apply Fin.ext
    change (2 * k + (1 : Fin (2 * k + 1)).val) % (2 * k + 1) = 0
    rw [show (1 : Fin (2 * k + 1)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega), Nat.mod_self]
  have hne := hstep ⟨2 * k, by omega⟩
  rw [hwrap, hlast] at hne
  exact hne rfl

private theorem no_odd_cycle_of_small_blocks {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k K : ℕ} (label : V → Fin K)
    (hlabel : ∀ u v, G.Adj u v → label u = label v)
    (hsize : ∀ b, (Finset.univ.filter (fun u => label u = b)).card < 2 * k + 1) :
    ¬ (cycleGraph (2 * k + 1) ⊑ G) := by
  rintro ⟨φ⟩
  have along {i j : Fin (2 * k + 1)} (p : (cycleGraph (2 * k + 1)).Walk i j) :
      label (φ i) = label (φ j) := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hlabel _ _ (φ.toHom.map_rel h)).trans ih
  have hle : (Finset.univ : Finset (Fin (2 * k + 1))).card ≤
      (Finset.univ.filter (fun u => label u = label (φ 0))).card := by
    refine Finset.card_le_card_of_injOn φ.toHom ?_ φ.injective.injOn
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycleGraph_preconnected i 0).elim along⟩
  exact (hsize (label (φ 0))).not_ge (by simpa using hle)

theorem lowerGraph_free (k : ℕ) (hk : 2 ≤ k) (i : Fin 3) :
    ¬ (cycleGraph (2 * k + 1) ⊑ lowerGraph k i) := by
  have hk0 : 0 < 2 * k := by omega
  have h4k0 : 0 < 4 * k := by omega
  have hdiv2 (u : Fin (8 * k)) : u.val / (4 * k) < 2 := by
    rw [Nat.div_lt_iff_lt_mul h4k0]; have := u.isLt; omega
  have hdiv4 (u : Fin (8 * k)) : u.val / (2 * k) < 4 := by
    rw [Nat.div_lt_iff_lt_mul hk0]; have := u.isLt; omega
  fin_cases i
  · refine no_odd_cycle_of_bipartition hk (fun u => ⟨u.val / (4 * k), hdiv2 u⟩) ?_
    intro u v h
    have hc : lowerCol k u v = 0 := h.2
    unfold lowerCol at hc
    simp only [ne_eq, Fin.ext_iff]
    split_ifs at hc <;> omega
  · refine no_odd_cycle_of_bipartition hk (fun u => ⟨(u.val / (2 * k)) % 2, Nat.mod_lt _ (by omega)⟩) ?_
    intro u v h
    have hc : lowerCol k u v = 1 := h.2
    unfold lowerCol at hc
    have h4eq : u.val / (4 * k) = v.val / (4 * k) := by split_ifs at hc <;> first | assumption | omega
    have h2ne : u.val / (2 * k) ≠ v.val / (2 * k) := by split_ifs at hc <;> first | assumption | omega
    have hu : u.val / (2 * k) / 2 = u.val / (4 * k) := by
      rw [Nat.div_div_eq_div_mul, show 2 * k * 2 = 4 * k by omega]
    have hv : v.val / (2 * k) / 2 = v.val / (4 * k) := by
      rw [Nat.div_div_eq_div_mul, show 2 * k * 2 = 4 * k by omega]
    simp only [ne_eq, Fin.ext_iff]
    omega
  · refine no_odd_cycle_of_small_blocks (fun u => (⟨u.val / (2 * k), hdiv4 u⟩ : Fin 4)) ?_ ?_
    · intro u v h
      have hc : lowerCol k u v = 2 := h.2
      unfold lowerCol at hc
      simp only [Fin.ext_iff]
      split_ifs at hc <;> omega
    · intro b
      have hcard : (Finset.univ.filter (fun u : Fin (8 * k) =>
          (⟨u.val / (2 * k), hdiv4 u⟩ : Fin 4) = b)).card = 2 * k := by
        suffices (Finset.univ.filter (fun u : Fin (8 * k) =>
            (⟨u.val / (2 * k), hdiv4 u⟩ : Fin 4) = b)).card =
            (Finset.univ : Finset (Fin (2 * k))).card by simpa using this
        apply Finset.card_bij (fun u _ => (⟨u.val % (2 * k), Nat.mod_lt _ hk0⟩ : Fin (2 * k)))
        · exact fun _ _ => Finset.mem_univ _
        · intro u hu v hv huv
          simp only [Finset.mem_filter, Fin.ext_iff] at hu hv huv
          have hu' := Nat.div_add_mod u.val (2 * k)
          have hv' := Nat.div_add_mod v.val (2 * k)
          apply Fin.ext
          rw [hu.2] at hu'; rw [hv.2] at hv'; omega
        · intro j _
          have hlt : 2 * k * b.val + j.val < 8 * k := by
            have hb : b.val ≤ 3 := by omega
            have hj : j.val < 2 * k := j.isLt
            nlinarith
          refine ⟨⟨2 * k * b.val + j.val, hlt⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
            dsimp
            rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt j.isLt, add_zero]
          · apply Fin.ext; dsimp
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      omega

theorem lower_bound_of_le (k N : ℕ) (hk : 2 ≤ k) (hN : N ≤ 8 * k) :
    ∃ c : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c i) := by
  obtain ⟨hcov, hdisj⟩ := (isEdgeColouring_top_iff (lowerGraph k)).mp (lowerGraph_isEdgeColouring k)
  let e : Fin N ↪ Fin (8 * k) := Fin.castLEEmb hN
  refine ⟨fun i => (lowerGraph k i).comap e, (isEdgeColouring_top_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun u v h => hcov (e u) (e v) (e.injective.ne h)
  · exact fun i j hij u v => hdisj i j hij (e u) (e v)
  · rintro i ⟨φ⟩
    exact lowerGraph_free k hk i ⟨⟨⟨fun j => e (φ j), fun h => φ.toHom.map_rel h⟩,
      e.injective.comp φ.injective⟩⟩

theorem ramsey_odd_eq_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 := by
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph (2 * k + 1) ⊑ c i}
  have hmem : 8 * k + 1 ∈ S := hUpper
  change sInf S = 8 * k + 1
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨8 * k + 1, hmem⟩ ?_)
  intro N hN
  by_contra hlt
  obtain ⟨c, hc, hfree⟩ := lower_bound_of_le k N hk (by omega)
  obtain ⟨i, hi⟩ := hN c hc
  exact hfree i hi

theorem raw_upper_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  obtain ⟨col, ⟨φ⟩⟩ := hUpper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  refine ⟨col, fun i => φ i, φ.injective, ?_⟩
  intro i
  have hadj : (cycleGraph (2 * k + 1)).Adj i (i + 1) := by
    rw [cycleGraph_adj']
    right
    rw [add_sub_cancel_left]
    exact Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)
  exact φ.toHom.map_rel hadj

/-! ## 3. Induced Subgraph Counting, Connectivity, Cycles, and Seeds (General `V` and `k`) -/

def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

def edges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  orderedEdgesIn G S / 2

def deg {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

def Ind {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

section Counting
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma crossEdges_eq_sum_deg (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, deg G T u := by
  unfold crossEdges deg
  have hbi : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      S.biUnion (fun u => (T.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 : u' = x := (Prod.mk.inj heq).1
      have h2 : v' = y := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

lemma two_mul_edgeFinset_card [Fintype V] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G Finset.univ Finset.univ
  rw [crossEdges_eq_sum_deg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma crossEdges_comm (S T : Finset V) : crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma orderedEdgesIn_even (S : Finset V) : Even (orderedEdgesIn G S) := by
  classical
  let H : SimpleGraph S := G.comap Subtype.val
  have hbij : orderedEdgesIn G S = orderedEdgesIn H Finset.univ := by
    unfold orderedEdgesIn
    refine Finset.card_bij (fun p hp => (⟨p.1, (mem_product.mp (mem_filter.mp hp).1).1⟩,
        ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
    · intro p hp; simp [H, (mem_filter.mp hp).2]
    · intro p1 _ p2 _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
    · intro q hq
      refine ⟨(q.1.val, q.2.val), mem_filter.mpr ⟨mem_product.mpr ⟨q.1.2, q.2.2⟩,
        (mem_filter.mp hq).2⟩, rfl⟩
  rw [hbij, ← two_mul_edgeFinset_card H]
  exact ⟨H.edgeFinset.card, by omega⟩

lemma double (S : Finset V) : 2 * edges G S = orderedEdgesIn G S := by
  obtain ⟨m, hm⟩ := orderedEdgesIn_even G S
  unfold edges; omega

lemma edges_univ [Fintype V] : edges G Finset.univ = G.edgeFinset.card := by
  have h1 := double G Finset.univ
  have h2 := two_mul_edgeFinset_card G
  omega

lemma orderedEdgesIn_indep_eq_zero {S : Finset V} (hind : Ind G S) :
    orderedEdgesIn G S = 0 := by
  unfold orderedEdgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact hind p.1 hp'.1 p.2 hp'.2

lemma no_edges {S : Finset V} (hind : Ind G S) : edges G S = 0 := by
  have h := double G S
  rw [orderedEdgesIn_indep_eq_zero G hind] at h
  omega

lemma orderedEdgesIn_union_disjoint {S T : Finset V} (hdisj : Disjoint S T) :
    orderedEdgesIn G (S ∪ T) = orderedEdgesIn G S + 2 * crossEdges G S T + orderedEdgesIn G T := by
  unfold orderedEdgesIn crossEdges
  have h1 : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S) ∪ (T ×ˢ T) := by
    ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_union]; tauto
  have hf : ∀ A B : Finset (V × V), Disjoint A B →
      ((A ∪ B).filter (fun p => G.Adj p.1 p.2)).card =
      (A.filter (fun p => G.Adj p.1 p.2)).card + (B.filter (fun p => G.Adj p.1 p.2)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hAB
  have hd_ss_st : Disjoint (S ×ˢ S) (S ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
  have hd_1_ts : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T)) (T ×ˢ S) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1a).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1b).1 huT
  have hd_2_tt : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S)) (T ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    have hvT := (Finset.mem_product.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1c
    · rcases Finset.mem_union.mp h1a with h1aa | h1ab
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1aa).1 huT
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1ab).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1c).2 hvT
  rw [h1, hf _ _ hd_2_tt, hf _ _ hd_1_ts, hf _ _ hd_ss_st]
  have hsym : ((T ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card := crossEdges_comm G T S
  omega

lemma split_edges {S T : Finset V} (hdisj : Disjoint S T) :
    edges G (S ∪ T) = edges G S + edges G T + crossEdges G S T := by
  have h := orderedEdgesIn_union_disjoint G hdisj
  have h1 := double G (S ∪ T)
  have h2 := double G S
  have h3 := double G T
  omega

lemma split_sub {S T : Finset V} (hsub : T ⊆ S) :
    edges G S = edges G T + edges G (S \ T) + crossEdges G (S \ T) T := by
  have h := split_edges G (disjoint_sdiff : Disjoint T (S \ T))
  rw [union_sdiff_of_subset hsub, crossEdges_comm G T (S \ T)] at h
  exact h

lemma erase_edges {S : Finset V} {x : V} (hx : x ∈ S) :
    edges G S = edges G (S.erase x) + deg G S x := by
  have h := split_edges G (show Disjoint ({x} : Finset V) (S.erase x) by simp)
  have h0 : edges G {x} = 0 := no_edges G fun u hu v hv => by
    rw [mem_singleton.mp hu, mem_singleton.mp hv]; exact G.loopless.irrefl _
  have he : (S.erase x).filter (G.Adj x) = S.filter (G.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  rw [singleton_union, insert_erase hx, h0, zero_add, crossEdges_eq_sum_deg, sum_singleton] at h
  unfold deg at h ⊢
  rw [he] at h
  omega

lemma crossEdges_union_left {S1 S2 T : Finset V} (hdisj : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, Finset.sum_union hdisj]

lemma crossEdges_union_right {S T1 T2 : Finset V} (hdisj : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm, crossEdges_comm G T2 S]

lemma crossEdges_le_card_mul_card (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  unfold crossEdges
  exact (card_filter_le _ _).trans (by simp [card_product])

lemma cut_bound {S T : Finset V} {b : ℕ} (hb : ∀ u ∈ S, deg G T u ≤ b) :
    crossEdges G S T ≤ S.card * b := by
  rw [crossEdges_eq_sum_deg]
  calc ∑ u ∈ S, deg G T u ≤ ∑ _ ∈ S, b := sum_le_sum hb
    _ = S.card * b := by simp

lemma deg_le (S : Finset V) (x : V) : deg G S x ≤ S.card := card_filter_le _ _

lemma deg_mono {A B : Finset V} (h : A ⊆ B) (x : V) :
    deg G A x ≤ deg G B x := card_le_card (filter_subset_filter _ h)

lemma deg_union {A B : Finset V} (hd : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simp only [deg, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

lemma deg_image {T : Type} [DecidableEq T] (f : T → V) (hf : Function.Injective f)
    (A : Finset T) (x : V) :
    deg G (A.image f) x = (A.filter (fun i => G.Adj x (f i))).card := by
  rw [deg, filter_image, card_image_of_injective _ hf]

lemma complete_bound (A : Finset V) : 2 * edges G A ≤ A.card * (A.card - 1) := by
  rw [double]
  apply cut_bound G
  intro x hx
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y hy => mem_erase.mpr
    ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩

lemma on_image {T : Type} [DecidableEq T] (f : T → V) (hf : Function.Injective f) (A : Finset T) :
    edges (G.comap f) A = edges G (A.image f) := by
  have hord : orderedEdgesIn (G.comap f) A = orderedEdgesIn G (A.image f) := by
    unfold orderedEdgesIn
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f h1, mem_image_of_mem f h2⟩, hp2⟩
    · intro p1 _ p2 _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (hf heq.1) (hf heq.2)
    · rintro ⟨q1, q2⟩ hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      obtain ⟨h1, h2⟩ := mem_product.mp hq1
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
      obtain ⟨b, hb, rfl⟩ := mem_image.mp h2
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hq2⟩, rfl⟩
  have d1 := double (G.comap f) A
  have d2 := double G (A.image f)
  omega

end Counting

/-! ## 4. Paths, 2-Connectivity, Cycles, Seeds, and `block_induction` -/

def IsSimplePath {W : Type} (H : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

def IsConnectedG {W : Type} (H : SimpleGraph W) : Prop :=
  ∀ u v : W, ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

def IsTwoConnected {W : Type} (H : SimpleGraph W) : Prop :=
  IsConnectedG H ∧
  ∀ x u v : W, u ≠ x → v ≠ x →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

abbrev TwoOn {V : Type} (G : SimpleGraph V) (S : Finset V) :=
  IsTwoConnected (G.comap (@Subtype.val V (· ∈ S)))

def step {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def verts {V : Type} [DecidableEq V] {n : ℕ} (f : Fin n → V) : Finset V :=
  Finset.univ.image f

structure Cyc {V : Type} (G : SimpleGraph V) (S : Finset V) {n : ℕ} (f : Fin n → V) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  adj : ∀ i, G.Adj (f i) (f (step i))

def HasC {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Cyc G S f

def Bip {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ Ind G A ∧ Ind G B

/-- A dense seed for odd-cycle parameter `k`: two disjoint independent `(k+1)`-sets
with at least `(k+1)^2 - k + 1` cross-edges. -/
def DenseSeed {V : Type} (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  Disjoint A B ∧ A.card = k + 1 ∧ B.card = k + 1 ∧ Ind G A ∧ Ind G B ∧
    (k + 1) ^ 2 - k + 1 ≤ ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

def SeedFree {V : Type} (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, ¬ DenseSeed k G A B

def AlphaBound {V : Type} (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∀ I ⊆ S, Ind G I → I.card ≤ m

lemma copyCycle {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f (step i))) :
    cycleGraph n ⊑ G := by
  have : NeZero n := ⟨by omega⟩
  have h1lt : 1 < n := by omega
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1lt
  have hstep_eq : ∀ i : Fin n, step i = i + 1 := by
    intro i
    apply Fin.ext
    change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
    rw [h1val]
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  rcases hab with h1 | h2
  · have hba : b + 1 = a := by
      have : (a - b : Fin n) = 1 := by
        apply Fin.ext; rw [h1val]; exact h1
      have := congrArg (· + b) this
      simpa [sub_add_cancel, add_comm] using this.symm
    rw [← hba, ← hstep_eq b]
    exact (hadj b).symm
  · have hab' : a + 1 = b := by
      have : (b - a : Fin n) = 1 := by
        apply Fin.ext; rw [h1val]; exact h2
      have := congrArg (· + a) this
      simpa [sub_add_cancel, add_comm] using this.symm
    rw [← hab', ← hstep_eq a]
    exact hadj a

lemma noHasC_of_not_cycleGraph {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (h : ¬ (cycleGraph n ⊑ G)) (S : Finset V) : ¬ HasC G S n :=
  fun ⟨f, c⟩ => h (copyCycle hn f c.inj c.adj)

lemma reach_cut {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (sz : 3 ≤ Fintype.card W)
    (h : ¬ IsTwoConnected H) :
    ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
      ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
  classical
  have aux (P : W → Prop) (u v z : W) (hu : P u) (uz : u ≠ z) (hz : ∀ w, w ≠ z → P w)
      (hv : v ≠ z) (hn : ¬ ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u) :
      ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
        ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
    let T := univ.filter fun w => ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = w ∧ L.getLast e = u
    refine ⟨T, z, u, v, mem_filter.mpr ⟨mem_univ _, [u], by simp [IsSimplePath, hu]⟩, uz,
      fun h => hn (mem_filter.mp h).2, hv, fun a ha b ab => ?_⟩
    by_cases bz : b = z
    · exact .inr bz
    left
    obtain ⟨L, ⟨nd, ad⟩, pm, e, ah, ul⟩ := (mem_filter.mp ha).2
    have tail (l : List W) (ne : l ≠ []) (sub : l <:+ L) (hd : l.head ne = b) : b ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, l, ⟨nd.sublist sub.sublist, ?_⟩,
        fun x hx => pm x (sub.subset hx), ne, hd, ?_⟩
      · exact ad.suffix sub
      · obtain ⟨w, rfl⟩ := sub
        simpa [List.getLast_append, ne] using ul
    by_cases bl : b ∈ L
    · obtain ⟨l, r, eq⟩ := List.append_of_mem bl
      exact tail (b :: r) (by simp) ⟨l, eq.symm⟩ rfl
    refine mem_filter.mpr ⟨mem_univ _, b :: L, ⟨List.nodup_cons.mpr ⟨bl, nd⟩, ?_⟩, ?_,
      by simp, rfl, ?_⟩
    · cases L with
      | nil => contradiction
      | cons x xs =>
        change x = a at ah
        exact List.isChain_cons_cons.mpr ⟨ah.symm ▸ ab.symm, ad⟩
    · simpa [hz _ bz] using pm
    · simpa [List.getLast_cons e] using ul
  by_cases hc : IsConnectedG H
  · have he : ∃ z v u, v ≠ z ∧ u ≠ z ∧ ¬ ∃ L : List W, IsSimplePath H L ∧ z ∉ L ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u := by
      by_contra! hh; exact h ⟨hc, hh⟩
    obtain ⟨z, v, u, hv, hu, hn⟩ := he
    apply aux (· ≠ z) u v z hu hu (fun _ h => h) hv
    rintro ⟨l, p, m, a⟩; exact hn ⟨l, p, fun hz => m _ hz rfl, a⟩
  · unfold IsConnectedG at hc
    obtain ⟨v, hv⟩ := not_forall.mp hc
    obtain ⟨u, hu⟩ := not_forall.mp hv
    have vu : v ≠ u := by
      rintro rfl; exact hu ⟨[v], by simp [IsSimplePath]⟩
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (univ \ ({v, u} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair vu]; omega)
    simp at hz
    apply aux (fun _ => True) u v z trivial (Ne.symm hz.2) (fun _ _ => trivial) (Ne.symm hz.1)
    rintro ⟨l, p, _, a⟩; exact hu ⟨l, p, a⟩

theorem separate {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hn : 3 ≤ S.card) (nc : ¬ TwoOn G S) :
    ∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card - 1 = S.card ∧ edges G S = edges G A + edges G B := by
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨R, z, u, v, hu, uz, hv, vz, sep⟩ := reach_cut H (by rw [Fintype.card_coe]; omega) nc
  let T := (R.erase z).image Subtype.val
  let A := insert z.val T
  let B := S \ T
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => i.prop
  have za : z.val ∈ S := z.prop
  have zt : z.val ∉ T := by simp [T]
  have zb : z.val ∈ B := mem_sdiff.mpr ⟨za, zt⟩
  have eq : A = insert z.val T := rfl
  have sa : A ⊆ S := eq.symm ▸ insert_subset za ts
  have sb : B ⊆ S := sdiff_subset
  have va : v.val ∉ A := by simp [A, T, Subtype.val_injective.eq_iff, vz, hv]
  have no (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ B.erase z.val) : ¬ G.Adj a b := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    let j : S := ⟨b, sb (mem_of_mem_erase hb)⟩
    have jz : j ≠ z := fun e => (mem_erase.mp hb).1 (congrArg Subtype.val e)
    intro ab
    have hj := (sep i (mem_of_mem_erase hi) j ab).resolve_right jz
    exact (mem_sdiff.mp (mem_of_mem_erase hb)).2
      (mem_image_of_mem Subtype.val (mem_erase.mpr ⟨jz, hj⟩))
  have va' : v.val ∈ B.erase z.val := mem_erase.mpr ⟨fun e => vz (Subtype.ext e),
    mem_sdiff.mpr ⟨v.prop, fun ht => va (eq.symm ▸ mem_insert_of_mem ht)⟩⟩
  have ut : u.val ∈ T := mem_image_of_mem _ (mem_erase.mpr ⟨uz, hu⟩)
  have sz : A.card = T.card + 1 := by rw [eq, card_insert_of_notMem zt]
  have sb' : B.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  have ha := card_pos.mpr (show T.Nonempty from ⟨_, ut⟩)
  have hb := card_pos.mpr (show (B.erase z.val).Nonempty from ⟨_, va'⟩)
  rw [card_erase_of_mem zb] at hb
  refine ⟨A, sa, B, sb, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have p := split_sub G ts
  change edges G S = edges G T + edges G B + crossEdges G B T at p
  have a := erase_edges G (mem_insert_self z.val T)
  rw [erase_insert zt, show deg G (insert z.val T) z.val = deg G T z.val by simp [deg, filter_insert]] at a
  have l : crossEdges G B T = deg G T z.val := by
    rw [crossEdges_eq_sum_deg, sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne, hb⟩) e.symm)
  rw [eq]; omega

theorem block_induction {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : Finset V → Prop) (F : ℕ → ℕ) (baseCap N : ℕ) (hbaseCap : 2 ≤ baseCap)
    (her : ∀ {A B}, P A → B ⊆ A → P B)
    (base : ∀ t, t ≤ baseCap → t * (t - 1) ≤ 2 * F t)
    (cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ N → F a + F b ≤ F (a + b - 1))
    (block : ∀ A : Finset V, baseCap + 1 ≤ A.card → A.card ≤ N → P A → TwoOn G A →
      (∀ T ⊆ A, T.card < A.card → edges G T ≤ F T.card) → edges G A ≤ F A.card)
    {S : Finset V} (hp : P S) (hi : S.card ≤ N) : edges G S ≤ F S.card := by
  induction eqn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← eqn]
    by_cases small : S.card ≤ baseCap
    · have := (complete_bound G S).trans (base _ small)
      omega
    have prev (T : Finset V) (ts : T ⊆ S) (lt : T.card < S.card) : edges G T ≤ F T.card :=
      ih _ (by omega) (her hp ts) (by omega) rfl
    by_cases hc : TwoOn G S
    · exact block S (by omega) hi hp hc prev
    obtain ⟨A, sa, B, sb, la, lb, ua, ub, eq, e⟩ := separate (by omega) hc
    have h := cut _ _ la lb (by omega)
    rw [eq] at h
    rw [e]
    exact (Nat.add_le_add (prev A sa ua) (prev B sb ub)).trans h

#print axioms lower_bound_of_le
#print axioms ramsey_odd_eq_of_upper
#print axioms raw_upper_of_upper
#print axioms separate
#print axioms block_induction

end OddMid
