import Mathlib

/-!
# OddTailBase — Core Graph, Connectivity, Cycle, Coloring & Füredi–Gunderson Definitions

Polymorphic induced-subgraph counting, simple paths, 2- and 3-connectivity cut decompositions,
Ramsey definitions matching `R3C9Main` / `R3C11Main` / `R3EvenAllMain` byte-for-byte,
and the exact Füredi–Gunderson extremal function `fg k n` with superadditivity.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-! ## 1. Ramsey and Edge-Coloring Definitions (Byte-for-Byte Match) -/

/-- A `k`-edge-colouring of `G` is a family of `k` pairwise-disjoint spanning subgraphs
whose supremum is `G`. -/
def IsEdgeColouring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (c : Fin k → SimpleGraph V) : Prop :=
  G = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The `k`-colour Ramsey number `R_k(H)` is the least `N` such that every `k`-edge-colouring
of `K_N` contains a monochromatic copy of `H`. -/
noncomputable def multicolourRamsey {V : Type*} (H : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) k c → ∃ i, H ⊑ c i}

/-! ## 2. Induced-Subgraph Edge & Degree Counting -/

def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

lemma crossEdges_eq_sum_deg {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
  unfold crossEdges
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

lemma two_mul_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G Finset.univ Finset.univ
  rw [crossEdges_eq_sum_deg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma crossEdges_comm {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma orderedEdgesIn_indep_eq_zero {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    orderedEdgesIn G S = 0 := by
  unfold orderedEdgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact hind p.1 hp'.1 p.2 hp'.2

lemma orderedEdgesIn_union_disjoint {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) :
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

lemma crossEdges_union_left {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S1 S2 T : Finset V} (hdisj : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, Finset.sum_union hdisj]

lemma crossEdges_union_right {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T1 T2 : Finset V} (hdisj : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm, crossEdges_comm G T2 S]

lemma crossEdges_le_card_mul_card {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  unfold crossEdges
  calc ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

abbrev Ind {W : Type} (H : SimpleGraph W) (S : Finset W) :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def edges {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) := orderedEdgesIn G S / 2

abbrev deg {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) (x : W) := (S.filter (G.Adj x)).card

section Counts
variable {W T : Type} [DecidableEq W] [DecidableEq T] (H : SimpleGraph W)
  [DecidableRel H.Adj]

lemma image_edges (f : T → W) (hf : Function.Injective f) (A : Finset T) :
    orderedEdgesIn H (A.image f) = orderedEdgesIn (H.comap f) A := by
  unfold orderedEdgesIn
  symm
  apply card_bij (fun p _ => (f p.1, f p.2))
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hp).1,
      mem_image_of_mem _ (mem_product.mp hp).2⟩, h⟩
  · intro p _ q _ h
    exact Prod.ext (hf (Prod.mk.inj h).1) (hf (Prod.mk.inj h).2)
  · rintro ⟨x, y⟩ h
    obtain ⟨h, ha⟩ := mem_filter.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, ha⟩, rfl⟩

lemma image_val (A : Finset W) :
    (univ : Finset A).image Subtype.val = A := by ext; simp

lemma double (A : Finset W) : 2 * edges H A = orderedEdgesIn H A := by
  have h := image_edges H (@Subtype.val W (· ∈ A)) Subtype.val_injective univ
  rw [image_val, ← two_mul_edgeFinset_card] at h
  unfold edges
  omega

lemma on_image [Fintype T] (f : T → W) (hf : Function.Injective f) :
    edges H (univ.image f) = (H.comap f).edgeFinset.card := by
  rw [edges, image_edges H f hf, ← two_mul_edgeFinset_card]; omega

lemma on_all [Fintype W] : edges H univ = H.edgeFinset.card := by
  rw [edges, ← two_mul_edgeFinset_card]; omega

lemma split_edges {A B : Finset W} (hd : Disjoint A B) :
    edges H (A ∪ B) = edges H A + edges H B + crossEdges H A B := by
  have h := orderedEdgesIn_union_disjoint H hd
  rw [← double, ← double, ← double] at h
  omega

lemma split_sub {A B : Finset W} (h : A ⊆ B) :
    edges H B = edges H A + edges H (B \ A) + crossEdges H (B \ A) A := by
  rw [crossEdges_comm, ← split_edges H disjoint_sdiff, union_sdiff_of_subset h]

lemma no_edges {A : Finset W} (h : Ind H A) : edges H A = 0 := by
  rw [edges, orderedEdgesIn_indep_eq_zero H h]

lemma cut_bound {A B : Finset W} {k : ℕ} (h : ∀ x ∈ A, deg H B x ≤ k) :
    crossEdges H A B ≤ A.card * k := by
  rw [crossEdges_eq_sum_deg]
  simpa using (sum_le_sum h : ∑ x ∈ A, deg H B x ≤ ∑ _ ∈ A, k)

lemma cut_zero {A B : Finset W} (a : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y) :
    crossEdges H A B = 0 := by
  apply card_eq_zero.mpr
  rw [filter_eq_empty_iff]
  intro p hp
  exact a _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

lemma erase_edges {A : Finset W} {x : W} (hx : x ∈ A) :
    edges H A = edges H (A.erase x) + deg H A x := by
  have h := split_edges H (disjoint_singleton_left.mpr (notMem_erase x A))
  have h0 : edges H {x} = 0 := no_edges H (by simp [Ind])
  have he : (A.erase x).filter (H.Adj x) = A.filter (H.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.2, h.2⟩,
      fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  rw [singleton_union, insert_erase hx, h0, zero_add, crossEdges_eq_sum_deg, sum_singleton, he] at h
  exact h

lemma deg_image (f : T → W) (hf : Function.Injective f) (A : Finset T) (x : W) :
    deg H (A.image f) x = (A.filter (fun i => H.Adj x (f i))).card := by
  rw [deg, filter_image, card_image_of_injective _ hf]

lemma deg_le (S : Finset W) (x : W) : deg H S x ≤ S.card := card_filter_le _ _

lemma deg_le_pred {S : Finset W} {x : W} (hx : x ∈ S) : deg H S x ≤ S.card - 1 := by
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y hy =>
    mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩

lemma deg_mono {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H A x ≤ deg H B x := card_le_card (filter_subset_filter _ h)

lemma deg_union {A B : Finset W} (hd : Disjoint A B) (x : W) :
    deg H (A ∪ B) x = deg H A x + deg H B x := by
  rw [deg, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

lemma deg_add {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H B x ≤ deg H A x + (B.card - A.card) := by
  have a := deg_union H (disjoint_sdiff : Disjoint A (B \ A)) x
  rw [union_sdiff_of_subset h] at a
  rw [a, ← card_sdiff_of_subset h]
  exact Nat.add_le_add_left (deg_le H _ _) _

lemma complete_bound (A : Finset W) : 2 * edges H A ≤ A.card * (A.card - 1) := by
  rw [double]
  apply cut_bound H
  intro x hx
  exact deg_le_pred H hx

lemma edges_mono {A B : Finset W} (h : A ⊆ B) : edges H A ≤ edges H B := by
  rw [split_sub H h]; omega

lemma sum_deg_eq_two_edges (A : Finset W) : ∑ x ∈ A, deg H A x = 2 * edges H A := by
  rw [double H A]
  exact (crossEdges_eq_sum_deg H A A).symm

end Counts

/-! ## 3. Paths, Cycles, Bipartiteness & Connectivity -/

def IsSimplePath {W : Type} (H : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

def IsConnectedG {W : Type} (H : SimpleGraph W) : Prop :=
  ∀ u v : W, ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

def IsTwoConnected {W : Type} (H : SimpleGraph W) : Prop :=
  IsConnectedG H ∧
  ∀ x u v : W, u ≠ x → v ≠ x →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

def IsThreeConnected {W : Type} (H : SimpleGraph W) : Prop :=
  IsTwoConnected H ∧
  ∀ x y u v : W, u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ y ∉ L ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

abbrev TwoOn {V : Type} (G : SimpleGraph V) (S : Finset V) :=
  IsTwoConnected (G.comap (@Subtype.val V (· ∈ S)))

abbrev ThreeOn {V : Type} (G : SimpleGraph V) (S : Finset V) :=
  IsThreeConnected (G.comap (@Subtype.val V (· ∈ S)))

def Bip {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ Ind G A ∧ Ind G B

lemma Bip.sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    (b : Bip G S) (s : T ⊆ S) : Bip G T := by
  obtain ⟨A, B, d, rfl, a, hb⟩ := b
  refine ⟨A ∩ T, B ∩ T, d.mono inter_subset_left inter_subset_left, ?_,
    fun _ h _ k => a _ (mem_inter.mp h).1 _ (mem_inter.mp k).1,
    fun _ h _ k => hb _ (mem_inter.mp h).1 _ (mem_inter.mp k).1⟩
  ext x
  simp only [mem_union, mem_inter]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro hx
    rcases mem_union.mp (s hx) with hA | hB
    · exact .inl ⟨hA, hx⟩
    · exact .inr ⟨hB, hx⟩

lemma Bip.bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (b : Bip G S) : 4 * edges G S ≤ S.card * S.card := by
  obtain ⟨A, B, d, rfl, a, hb⟩ := b
  rw [split_edges G d, no_edges G a, no_edges G hb, card_union_of_disjoint d]
  nlinarith [crossEdges_le_card_mul_card G A B, sq_nonneg ((A.card : ℤ) - B.card)]

def step {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def verts {V : Type} [DecidableEq V] {n : ℕ} (f : Fin n → V) := univ.image f

structure Cyc {V : Type} (G : SimpleGraph V) (S : Finset V) {n : ℕ} (f : Fin n → V) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  adj : ∀ i, G.Adj (f i) (f (step i))

def HasC {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Cyc G S f

lemma vm {V : Type} [DecidableEq V] {n : ℕ} (f : Fin n → V) (i : Fin n) : f i ∈ verts f :=
  mem_image_of_mem _ (mem_univ _)

lemma vc {V : Type} [DecidableEq V] {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) :
    (verts f).card = n := by
  simp [verts, card_image_of_injective _ hf]

lemma Cyc.sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {f : Fin n → V} (c : Cyc G S f) : verts f ⊆ S :=
  image_subset_iff.mpr fun i _ => c.mem i

lemma Cyc.le {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {f : Fin n → V} (c : Cyc G S f) : n ≤ S.card :=
  vc c.inj ▸ card_le_card c.sub

lemma Cyc.mono {V : Type} {G : SimpleGraph V} {S T : Finset V} {n : ℕ}
    {f : Fin n → V} (c : Cyc G S f) (h : S ⊆ T) : Cyc G T f :=
  ⟨c.inj, fun i => h (c.mem i), c.adj⟩

lemma HasC.mono {V : Type} {G : SimpleGraph V} {S T : Finset V} {n : ℕ}
    (hc : HasC G S n) (h : S ⊆ T) : HasC G T n := by
  obtain ⟨f, cf⟩ := hc
  exact ⟨f, cf.mono h⟩

lemma step_eq_add_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    let : NeZero n := ⟨by omega⟩
    step i = i + 1 := by
  let : NeZero n := ⟨by omega⟩
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]

lemma cycleGraph_of_cyc {V : Type} {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    (hn : 3 ≤ n) {f : Fin n → V} (c : Cyc G S f) : cycleGraph n ⊑ G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨⟨⟨f, ?_⟩, c.inj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h1 | h2
  · have hb : a = b + 1 := by
      have := congrArg (· + b) h1
      simpa [sub_add_cancel, add_comm] using this
    subst hb
    simpa [step_eq_add_one (by omega : 2 ≤ m + 2) b] using (c.adj b).symm
  · have ha : b = a + 1 := by
      have := congrArg (· + a) h2
      simpa [sub_add_cancel, add_comm] using this
    subst ha
    simpa [step_eq_add_one (by omega : 2 ≤ m + 2) a] using c.adj a

lemma noHasC_of_noCycleGraph {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (h : ¬ cycleGraph n ⊑ G) (S : Finset V) : ¬ HasC G S n :=
  fun ⟨_, c⟩ => h (cycleGraph_of_cyc hn c)

/-- Path on `S` of edge-length `ℓ` (`ℓ + 1` vertices) from `u` to `v`. -/
def HasPathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (u v : V) (ℓ : ℕ) : Prop :=
  ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = ℓ + 1 ∧
    ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

/-- Existence of some simple path inside `S` on `r` vertices (`r - 1` edges). -/
def HasPathVerts {V : Type} (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = r

/-! ## 4. Cut Decompositions (1-Cut and 2-Cut) -/

lemma reach_avoid {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (P : W → Prop) (u v : W) (hu : P u)
    (hn : ¬ ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
      ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u) :
    ∃ T : Finset W, u ∈ T ∧ v ∉ T ∧ (∀ w ∈ T, P w) ∧
      ∀ a ∈ T, ∀ b, H.Adj a b → P b → b ∈ T := by
  classical
  let T := univ.filter fun w => ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
    ∃ e : L ≠ [], L.head e = w ∧ L.getLast e = u
  refine ⟨T, mem_filter.mpr ⟨mem_univ _, [u], by simp [IsSimplePath, hu]⟩,
    fun h => hn (mem_filter.mp h).2, ?_, ?_⟩
  · intro w hw
    obtain ⟨L, _, pm, e, rfl, _⟩ := (mem_filter.mp hw).2
    exact pm _ (List.head_mem e)
  · intro a ha b ab pb
    obtain ⟨L, ⟨nd, ad⟩, pm, e, ah, ul⟩ := (mem_filter.mp ha).2
    have tail (l : List W) (ne : l ≠ []) (sub : l <:+ L) (hd : l.head ne = b) : b ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, l, ⟨nd.sublist sub.sublist, ad.suffix sub⟩,
        fun x hx => pm x (sub.subset hx), ne, hd, ?_⟩
      obtain ⟨w, rfl⟩ := sub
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
    · simpa [pb] using pm
    · simpa [List.getLast_cons e] using ul

lemma reach_cut {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (sz : 3 ≤ Fintype.card W) (h : ¬ IsTwoConnected H) :
    ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
      ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
  classical
  by_cases hc : IsConnectedG H
  · have he : ∃ z v u, v ≠ z ∧ u ≠ z ∧ ¬ ∃ L : List W, IsSimplePath H L ∧ z ∉ L ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u := by
      by_contra! hh; exact h ⟨hc, hh⟩
    obtain ⟨z, v, u, hv, hu, hn⟩ := he
    obtain ⟨T, huT, hvT, hP, hcl⟩ := reach_avoid H (· ≠ z) u v hu (by
      rintro ⟨l, p, m, a⟩; exact hn ⟨l, p, fun hz => m _ hz rfl, a⟩)
    refine ⟨T, z, u, v, huT, hu, hvT, hv, fun a ha b ab => ?_⟩
    by_cases bz : b = z
    · exact .inr bz
    · exact .inl (hcl a ha b ab bz)
  · unfold IsConnectedG at hc
    obtain ⟨v, hv⟩ := not_forall.mp hc
    obtain ⟨u, hu⟩ := not_forall.mp hv
    have vu : v ≠ u := by rintro rfl; exact hu ⟨[v], by simp [IsSimplePath]⟩
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (univ \ ({v, u} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair vu]; omega)
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hz
    obtain ⟨T, huT, hvT, _, hcl⟩ := reach_avoid H (fun _ => True) u v trivial (by
      rintro ⟨l, p, _, a⟩; exact hu ⟨l, p, a⟩)
    exact ⟨T, z, u, v, huT, Ne.symm hz.2, hvT, Ne.symm hz.1,
      fun a ha b ab => .inl (hcl a ha b ab trivial)⟩

/-- Cut-vertex separation of a non-2-connected subset `S` (`|S| ≥ 3`). -/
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
  rw [erase_insert zt, show deg G (insert z.val T) z.val = deg G T z.val by
    simp [deg, filter_insert]] at a
  have l : crossEdges G B T = deg G T z.val := by
    rw [crossEdges_eq_sum_deg, sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne, hb⟩) e.symm)
  rw [eq]; omega

/-- 2-cut separation of a non-3-connected graph `H` on `≥ 4` vertices. -/
lemma reach_cut2 {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (sz : 4 ≤ Fintype.card W) (h : ¬ IsThreeConnected H) :
    ∃ (K M : Finset W), K.Nonempty ∧ M.card ≤ 2 ∧ Disjoint K M ∧ (K ∪ M).card < Fintype.card W ∧
      ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ K ∨ b ∈ M := by
  classical
  by_cases h2 : IsTwoConnected H
  · have he : ∃ x y v u : W, v ≠ x ∧ v ≠ y ∧ u ≠ x ∧ u ≠ y ∧
        ¬ ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ y ∉ L ∧
          ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u := by
      by_contra! hh; exact h ⟨h2, hh⟩
    obtain ⟨x, y, v, u, hvx, hvy, hux, huy, hn⟩ := he
    let P : W → Prop := fun w => w ≠ x ∧ w ≠ y
    obtain ⟨K, huK, hvK, hPK, hcl⟩ := reach_avoid H P u v ⟨hux, huy⟩ (by
      rintro ⟨l, hp, hm, e⟩
      exact hn ⟨l, hp, fun hx => (hm x hx).1 rfl, fun hy => (hm y hy).2 rfl, e⟩)
    let M : Finset W := {x, y}
    have hdisj : Disjoint K M := by
      rw [Finset.disjoint_left]
      intro w hwK hwM
      have hwP := hPK w hwK
      simp only [M, mem_insert, mem_singleton] at hwM
      rcases hwM with rfl | rfl
      · exact hwP.1 rfl
      · exact hwP.2 rfl
    have hv_not : v ∉ K ∪ M := by
      intro hvU
      rcases mem_union.mp hvU with h1 | h2
      · exact hvK h1
      · simp only [M, mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl <;> contradiction
    have hlt : (K ∪ M).card < Fintype.card W := by
      have hss : K ∪ M ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => by
        exact hv_not (heq ▸ mem_univ v)⟩
      simpa using card_lt_card hss
    refine ⟨K, M, ⟨u, huK⟩, card_le_two, hdisj, hlt, fun a ha b hab => ?_⟩
    by_cases hbm : b ∈ M
    · exact .inr hbm
    · have hPb : P b := by
        simp only [M, mem_insert, mem_singleton, not_or] at hbm
        exact hbm
      exact .inl (hcl a ha b hab hPb)
  · obtain ⟨T, z, u, v, huT, huz, hvT, hvz, hsep⟩ := reach_cut H (by omega) h2
    let K := T.erase z
    let M : Finset W := {z}
    have huK : u ∈ K := mem_erase.mpr ⟨huz, huT⟩
    have hdisj : Disjoint K M := by simp [K, M]
    have hv_not : v ∉ K ∪ M := by
      simp only [K, M, mem_union, mem_erase, mem_singleton, not_or]
      exact ⟨fun h => hvT h.2, hvz⟩
    have hlt : (K ∪ M).card < Fintype.card W := by
      have hss : K ∪ M ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => by
        exact hv_not (heq ▸ mem_univ v)⟩
      simpa using card_lt_card hss
    refine ⟨K, M, ⟨u, huK⟩, by simp [M], hdisj, hlt, fun a ha b hab => ?_⟩
    rcases hsep a (mem_of_mem_erase ha) b hab with hbT | rfl
    · by_cases hbz : b = z
      · exact .inr (by simp [M, hbz])
      · exact .inl (mem_erase.mpr ⟨hbz, hbT⟩)
    · exact .inr (by simp [M])

/-! ## 5. Exact Füredi–Gunderson Function `fg k n` & Superadditivity -/

/-- The Füredi–Gunderson extremal number `f_k(n) = ex(n; C_{2k+1})` for `k ≥ 2`. -/
def fg (k n : ℕ) : ℕ :=
  if n ≤ 2 * k then n * (n - 1) / 2
  else if n < 4 * k then
    k * (2 * k - 1) + (n - 2 * k + 1) * (n - 2 * k) / 2
  else n * n / 4

lemma fg_zero (k : ℕ) : fg k 0 = 0 := by simp [fg]

private lemma even_mul_pred (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have hd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (m - 1), by rw [hr]; ring⟩
    · have hm : m - 1 = 2 * r := by omega
      exact ⟨m * r, by rw [hm]; ring⟩
  exact Nat.mul_div_cancel' hd

private lemma even_succ_mul (m : ℕ) : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
  simpa [Nat.add_sub_cancel] using even_mul_pred (m + 1)

lemma fg_le_linear {k n : ℕ} (hk : 2 ≤ k) (hn1 : 1 ≤ n) (hn2 : n < 4 * k) :
    fg k n ≤ k * (n - 1) := by
  unfold fg
  split_ifs with h1
  · have hmul : n * (n - 1) ≤ 2 * (k * (n - 1)) := by nlinarith
    omega
  · have h2 : n - 2 * k + 1 ≤ 2 * k := by omega
    have hmul : (n - 2 * k + 1) * (n - 2 * k) ≤ 2 * (k * (n - 2 * k)) := by nlinarith
    have hsub : k * (2 * k - 1) + k * (n - 2 * k) = k * (n - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

lemma fg_ge_turan {k n : ℕ} (hk : 2 ≤ k) : n * n / 4 ≤ fg k n := by
  unfold fg
  split_ifs with h1 h2
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp
      · have hle : 2 ≤ n := by omega
        have he := even_mul_pred n
        have hnat : n * n ≤ 2 * (n * (n - 1)) := by
          have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          zify; rw [this]
          have : (2 : ℤ) ≤ n := by omega
          nlinarith
        omega
  · set q := (n - 2 * k + 1) * (n - 2 * k) / 2
    have hq : 2 * q = (n - 2 * k + 1) * (n - 2 * k) := even_succ_mul (n - 2 * k)
    have hnat : n * n ≤ 4 * (k * (2 * k - 1) + q) + 1 := by
      have ha : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
      have hb : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by omega
      have hqZ : (2 : ℤ) * q = ((n : ℤ) - 2 * k + 1) * ((n : ℤ) - 2 * k) := by
        zify at hq; rw [hb] at hq; exact hq
      zify; rw [ha]
      nlinarith [sq_nonneg ((n : ℤ) - 4 * k + 1)]
    omega
  · exact le_rfl

lemma fg_ge_kopylov1 {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    k * (k - 1) / 2 + k * (n - k) ≤ fg k n := by
  set c := k * (k - 1) / 2
  have hc : 2 * c = k * (k - 1) := even_mul_pred k
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
  have hcZ : (2 : ℤ) * c = (k : ℤ) * ((k : ℤ) - 1) := by
    zify at hc; rw [hk1] at hc; exact hc
  unfold fg
  split_ifs with h1 h2
  · omega
  · set q := (n - 2 * k + 1) * (n - 2 * k) / 2
    have hq : 2 * q = (n - 2 * k + 1) * (n - 2 * k) := even_succ_mul (n - 2 * k)
    have hn2k : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by omega
    have h2k1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    have hqZ : (2 : ℤ) * q = ((n : ℤ) - 2 * k + 1) * ((n : ℤ) - 2 * k) := by
      zify at hq; rw [hn2k] at hq; exact hq
    have hnonneg : (0 : ℤ) ≤ ((n : ℤ) - 3 * k) * ((n : ℤ) - 3 * k + 1) := by
      by_cases h : (n : ℤ) ≤ 3 * k - 1
      · nlinarith
      · by_cases h' : (n : ℤ) = 3 * k
        · simp [h']
        · nlinarith
    zify; rw [hnk, h2k1]; nlinarith
  · have hnat : 4 * (c + k * (n - k)) ≤ n * n := by
      zify; rw [hnk]; nlinarith
    omega

lemma fg_ge_kopylov2 {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (2 * k - 1) * (2 * k - 2) / 2 + 2 * (n - (2 * k - 1)) ≤ fg k n := by
  have h1 : (2 * k - 1) * (2 * k - 2) / 2 = (2 * k - 1) * (k - 1) := by
    have : (2 * k - 1) * (2 * k - 2) = 2 * ((2 * k - 1) * (k - 1)) := by
      have : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [this]; ring
    omega
  rw [h1]
  have ha : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  have hb : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hc : ((n - (2 * k - 1) : ℕ) : ℤ) = (n : ℤ) - (2 * k - 1) := by omega
  unfold fg
  split_ifs with hlt1 hlt2
  · omega
  · set q := (n - 2 * k + 1) * (n - 2 * k) / 2
    have hq : 2 * q = (n - 2 * k + 1) * (n - 2 * k) := even_succ_mul (n - 2 * k)
    have hn2k : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by omega
    have hqZ : (2 : ℤ) * q = ((n : ℤ) - 2 * k + 1) * ((n : ℤ) - 2 * k) := by
      zify at hq; rw [hn2k] at hq; exact hq
    have hsub : (0 : ℤ) ≤ ((n : ℤ) - 2 * k - 1) * ((n : ℤ) - 2 * k - 2) := by
      by_cases h : n = 2 * k + 1
      · subst h; push_cast; ring_nf; linarith
      · have : 2 * (k : ℤ) + 2 ≤ n := by omega
        nlinarith
    zify; rw [ha, hb, hc]; nlinarith
  · have hnat : 4 * ((2 * k - 1) * (k - 1) + 2 * (n - (2 * k - 1))) ≤ n * n := by
      zify; rw [ha, hb, hc]; nlinarith
    omega

/-- Superadditivity of `fg k` across a 1-cut (`|A| + |B| - 1 = |S|`). -/
lemma fg_superadd {k a b : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    fg k a + fg k b ≤ fg k (a + b - 1) := by
  have hlin_turan : ∀ n : ℕ, 4 * k ≤ n → k * (n - 1) ≤ n * n / 4 := by
    intro n hn
    have h1 : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n 1)
    have h2 : 4 * (k * n) ≤ n * n := by nlinarith
    omega
  by_cases ha4 : a < 4 * k
  · by_cases hb4 : b < 4 * k
    · by_cases hab4 : a + b - 1 < 4 * k
      · by_cases ha2 : a ≤ 2 * k
        · by_cases hb2 : b ≤ 2 * k
          · by_cases hab2 : a + b - 1 ≤ 2 * k
            · simp only [fg, ha2, hb2, hab2, ↓reduceIte]
              have := even_mul_pred a; have := even_mul_pred b; have := even_mul_pred (a + b - 1)
              have hle : a * (a - 1) + b * (b - 1) ≤ (a + b - 1) * (a + b - 1 - 1) := by
                have h1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
                have h2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
                have h3 : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + b - 1 := by omega
                have h4 : ((a + b - 1 - 1 : ℕ) : ℤ) = (a : ℤ) + b - 2 := by omega
                zify; rw [h1, h2, h3, h4]; nlinarith
              omega
            · simp only [fg, ha2, hb2, hab2, hab4, ↓reduceIte]
              have := even_mul_pred a; have := even_mul_pred b; have := even_succ_mul (a + b - 1 - 2 * k)
              have hle : a * (a - 1) + b * (b - 1) ≤
                  2 * (k * (2 * k - 1)) + (a + b - 1 - 2 * k + 1) * (a + b - 1 - 2 * k) := by
                have h1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
                have h2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
                have h3 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
                have h4 : ((a + b - 1 - 2 * k : ℕ) : ℤ) = (a : ℤ) + b - 1 - 2 * k := by omega
                zify; rw [h1, h2, h3, h4]; nlinarith
              omega
          · have hab2 : ¬ a + b - 1 ≤ 2 * k := by omega
            simp only [fg, ha2, hb2, hb4, hab2, hab4, ↓reduceIte]
            have := even_mul_pred a; have := even_succ_mul (b - 2 * k); have := even_succ_mul (a + b - 1 - 2 * k)
            have hle : a * (a - 1) + (b - 2 * k + 1) * (b - 2 * k) ≤
                (a + b - 1 - 2 * k + 1) * (a + b - 1 - 2 * k) := by
              have h1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
              have h2 : ((b - 2 * k : ℕ) : ℤ) = (b : ℤ) - 2 * k := by omega
              have h4 : ((a + b - 1 - 2 * k : ℕ) : ℤ) = (a : ℤ) + b - 1 - 2 * k := by omega
              zify; rw [h1, h2, h4]; nlinarith
            omega
        · have hb2 : b ≤ 2 * k := by omega
          have hab2 : ¬ a + b - 1 ≤ 2 * k := by omega
          simp only [fg, ha2, ha4, hb2, hab2, hab4, ↓reduceIte]
          have := even_mul_pred b; have := even_succ_mul (a - 2 * k); have := even_succ_mul (a + b - 1 - 2 * k)
          have hle : (a - 2 * k + 1) * (a - 2 * k) + b * (b - 1) ≤
              (a + b - 1 - 2 * k + 1) * (a + b - 1 - 2 * k) := by
            have h1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
            have h2 : ((a - 2 * k : ℕ) : ℤ) = (a : ℤ) - 2 * k := by omega
            have h4 : ((a + b - 1 - 2 * k : ℕ) : ℤ) = (a : ℤ) + b - 1 - 2 * k := by omega
            zify; rw [h1, h2, h4]; nlinarith
          omega
      · have h1 := fg_le_linear hk (by omega : 1 ≤ a) ha4
        have h2 := fg_le_linear hk (by omega : 1 ≤ b) hb4
        have h3 : k * (a - 1) + k * (b - 1) = k * (a + b - 1 - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h4 := hlin_turan (a + b - 1) (by omega)
        have h5 : fg k (a + b - 1) = (a + b - 1) * (a + b - 1) / 4 := by
          unfold fg; split_ifs <;> omega
        omega
    · have h1 := fg_le_linear hk (by omega : 1 ≤ a) ha4
      have hb_eq : fg k b = b * b / 4 := by unfold fg; split_ifs <;> omega
      have hab_eq : fg k (a + b - 1) = (a + b - 1) * (a + b - 1) / 4 := by
        unfold fg; split_ifs <;> omega
      rw [hb_eq, hab_eq]
      have h4 : 4 * (k * (a - 1)) + b * b + 3 ≤ (a + b - 1) * (a + b - 1) := by
        have h1' : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        have h2' : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + b - 1 := by omega
        zify; rw [h1', h2']; nlinarith
      omega
  · by_cases hb4 : b < 4 * k
    · have h1 := fg_le_linear hk (by omega : 1 ≤ b) hb4
      have ha_eq : fg k a = a * a / 4 := by unfold fg; split_ifs <;> omega
      have hab_eq : fg k (a + b - 1) = (a + b - 1) * (a + b - 1) / 4 := by
        unfold fg; split_ifs <;> omega
      rw [ha_eq, hab_eq]
      have h4 : a * a + 4 * (k * (b - 1)) + 3 ≤ (a + b - 1) * (a + b - 1) := by
        have h1' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
        have h2' : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + b - 1 := by omega
        zify; rw [h1', h2']; nlinarith
      omega
    · have ha_eq : fg k a = a * a / 4 := by unfold fg; split_ifs <;> omega
      have hb_eq : fg k b = b * b / 4 := by unfold fg; split_ifs <;> omega
      have hab_eq : fg k (a + b - 1) = (a + b - 1) * (a + b - 1) / 4 := by
        unfold fg; split_ifs <;> omega
      rw [ha_eq, hb_eq, hab_eq]
      have h4 : a * a + b * b + 4 ≤ (a + b - 1) * (a + b - 1) := by
        have h2' : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + b - 1 := by omega
        zify; rw [h2']; nlinarith
      omega

#print axioms separate
#print axioms reach_cut2
#print axioms fg_superadd
#print axioms fg_ge_turan
#print axioms fg_ge_kopylov1
#print axioms fg_ge_kopylov2
end OddTail556
