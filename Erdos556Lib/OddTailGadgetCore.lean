module

public import Erdos556Lib.OddTailCount
public import Erdos556Lib.OddTailWoodall

@[expose] public section

/-!
# OddTailGadgetCore — Chain Extraction, Unified `AdjGadget`, Shortest-Path `(5)-(8)` & Separator `(9)`

Core engine of Part IV §§4.3–4.6:
1. `extract_chain_ind` and `extract_chain_gen`: Erdős–Gallai path extraction under test `(2)`,
   trimming to endpoints in `L` with gap `≤ 2` (and strict alternation when `Ind G L`).
2. `spoke_cover_all`, `spoke_cover_after`, `spoke_count_dropLast`.
3. Unified `AdjGadget` structure covering Constructions I (`t = 1` ordinary/high, `t ≥ 2`), II, III.
4. `gadget_threeOn_bound`: Enomoto + shortest qualifying path `P` → `(5)`, `(6)`, `(7)`, `(8)`.
5. `gadget_not_threeOn_bound` & `gadget_not_threeOn_fg_bound`: 2-cut + padding → `(9)`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

section ChainExtraction
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Retained subgraph of `G` keeping only edges touching `L`. -/
def retainedGraph (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ L ∨ v ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private lemma nodup_idxOf_getElem {L : List V} (hnd : L.Nodup) {i : ℕ} (hi : i < L.length) :
    L.idxOf (L[i]'hi) = i := by
  have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff).mp (List.getElem_idxOf hlt)

private lemma getElem_cons_pos {α : Type} (a : α) (L : List α) {k : ℕ} (hk : 1 ≤ k)
    (hlt : k < (a :: L).length) :
    (a :: L)[k]'hlt = L[k - 1]'(by simp at hlt; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- Edge count identity for the retained subgraph on `R`:
`2 * edges (retainedGraph G L) R + 2 * edges G L = 2 * ∑ u ∈ L, deg G R u`. -/
lemma retainedGraph_two_edges {R L : Finset V} (hLR : L ⊆ R) :
    2 * edges (retainedGraph G L) R + 2 * edges G L = 2 * ∑ u ∈ L, deg G R u := by
  let H := retainedGraph G L
  have hd : Disjoint L (R \ L) := disjoint_sdiff
  have h1 : edges H R = edges H L + edges H (R \ L) + crossEdges H L (R \ L) := by
    rw [← split_edges H hd, union_sdiff_of_subset hLR]
  have hHL : edges H L = edges G L := by
    unfold edges orderedEdgesIn
    congr 2; ext ⟨a, b⟩; simp only [mem_filter, mem_product, H, retainedGraph]
    tauto
  have hHRmL : edges H (R \ L) = 0 := by
    apply no_edges H
    intro u hu v hv ⟨_, hor⟩
    rcases hor with h | h
    · exact (mem_sdiff.mp hu).2 h
    · exact (mem_sdiff.mp hv).2 h
  have hHcross : crossEdges H L (R \ L) = crossEdges G L (R \ L) := by
    unfold crossEdges
    congr 1; ext ⟨a, b⟩; simp only [mem_filter, mem_product, H, retainedGraph]
    tauto
  have hsum : ∑ u ∈ L, deg G R u = 2 * edges G L + crossEdges G L (R \ L) := by
    have hsplit : ∀ u ∈ L, deg G R u = deg G L u + deg G (R \ L) u := by
      intro u _; rw [← deg_union G hd, union_sdiff_of_subset hLR]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_deg_eq_two_edges G L, ← crossEdges_eq_sum_deg G L (R \ L)]
  change 2 * edges H R + 2 * edges G L = 2 * ∑ u ∈ L, deg G R u
  omega

/-- Chain extraction for independent `L ⊆ R` (Constructions I `t ≥ 2`, II, III):
under `(H + 1) * |R| < |L| * (2 * cdeg)`, extracts a simple path `Z` in `R` of length `h + 1`
with `h ∈ {H, H + 1}` (`h = H` if `H` is even), strictly alternating with `Z[i] ∈ L ↔ i % 2 = 0`. -/
lemma extract_chain_ind {R L : Finset V} (hLR : L ⊆ R) (hind : Ind G L)
    {H cdeg : ℕ} (hH : 4 ≤ H) (hcdeg : ∀ u ∈ L, cdeg ≤ deg G R u)
    (htest : (H + 1) * R.card < L.card * (2 * cdeg)) :
    ∃ Z : List V, IsSimplePath G Z ∧ (∀ w ∈ Z, w ∈ R) ∧
      (Z.length = H + 1 ∨ Z.length = H + 2) ∧
      (H % 2 = 0 → Z.length = H + 1) ∧
      (Z.length - 1) % 2 = 0 ∧
      (∀ i (hi : i < Z.length), i % 2 = 0 ↔ Z[i]'hi ∈ L) := by
  let Hgr := retainedGraph G L
  have h0 : edges G L = 0 := no_edges G hind
  have hsum : L.card * cdeg ≤ ∑ u ∈ L, deg G R u := by
    calc L.card * cdeg = ∑ _ ∈ L, cdeg := by simp
      _ ≤ ∑ u ∈ L, deg G R u := sum_le_sum hcdeg
  have hedges : ((H + 3) - 2) * R.card < 2 * edges Hgr R := by
    have heq : 2 * edges Hgr R + 2 * edges G L = 2 * ∑ u ∈ L, deg G R u := retainedGraph_two_edges (G := G) hLR
    have hmul : L.card * (2 * cdeg) = 2 * (L.card * cdeg) := by ring
    have hsub : H + 3 - 2 = H + 1 := by omega
    rw [hsub]; omega
  obtain ⟨P, hPp, hPsub, hPlen⟩ := Kopylov.erdos_gallai_path (G := Hgr) (r := H + 3) (by omega) hedges
  -- Every consecutive pair on `P` has EXACTLY one vertex in `L` (at least one by `Hgr`, not both by `hind`)!
  have hstep_xor : ∀ i (hi : i + 1 < P.length),
      (P[i]'(by omega) ∈ L ∧ P[i + 1]'hi ∉ L) ∨ (P[i]'(by omega) ∉ L ∧ P[i + 1]'hi ∈ L) := by
    intro i hi
    have hadj : Hgr.Adj (P[i]'(by omega)) (P[i + 1]'hi) := (Kopylov.isChain_iff_get P).mp hPp.2 i hi
    rcases hadj.2 with h1 | h2
    · left; exact ⟨h1, fun h2 => hind _ h1 _ h2 hadj.1⟩
    · right; exact ⟨fun h1 => hind _ h1 _ h2 hadj.1, h2⟩
  -- Pick start `s0 ∈ {0, 1}` with `P[s0] ∈ L`:
  let s0 := if P[0]'(by omega) ∈ L then 0 else 1
  have hs0_le1 : s0 ≤ 1 := by dsimp [s0]; split_ifs <;> omega
  have hs0_in : P[s0]'(by omega) ∈ L := by
    dsimp only [s0]; split_ifs with h0
    · exact h0
    · rcases hstep_xor 0 (by omega) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h h0
      · exact h
  have halt : ∀ d (hd : s0 + d < P.length), d % 2 = 0 ↔ P[s0 + d]'hd ∈ L := by
    intro d
    induction d with
    | zero => intro _; simpa using hs0_in
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hxor := hstep_xor (s0 + d) (by omega)
      have heq1 : s0 + d + 1 = s0 + (d + 1) := by omega
      simp only [heq1] at hxor
      by_cases hp : d % 2 = 0
      · have hm : P[s0 + d]'(by omega) ∈ L := hprev.mp hp
        have hnot : P[s0 + (d + 1)]'hd ∉ L := by rcases hxor with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd hm h
        constructor <;> intro h <;> [omega; exact absurd h hnot]
      · have hnot : P[s0 + d]'(by omega) ∉ L := fun hm => hp (hprev.mpr hm)
        have hm : P[s0 + (d + 1)]'hd ∈ L := by rcases hxor with ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hnot; exact h
        constructor <;> intro _; exact hm; omega
  let h := if H % 2 = 0 then H else H + 1
  let Z := Kopylov.sliceFwd P s0 (s0 + h)
  have hZlen : Z.length = h + 1 := by
    dsimp only [Z]; rw [Kopylov.sliceFwd_length (a := s0) (b := s0 + h) (by omega) (by dsimp [s0, h]; split_ifs <;> omega)]; omega
  have hZp_H : IsSimplePath Hgr Z :=
    Kopylov.sliceFwd_isSimplePath (a := s0) (b := s0 + h) hPp (by omega) (by dsimp [s0, h]; split_ifs <;> omega)
  have hZp : IsSimplePath G Z := by
    refine ⟨hZp_H.1, ?_⟩
    rw [Kopylov.isChain_iff_get]
    intro i hi
    exact ((Kopylov.isChain_iff_get Z).mp hZp_H.2 i hi).1
  refine ⟨Z, hZp, fun w hw => hPsub w (sliceFwd_subset (a := s0) (b := s0 + h) (by omega)
      (by dsimp [s0, h]; split_ifs <;> omega) hw),
    by dsimp only [h] at hZlen; split_ifs at hZlen <;> [exact .inl hZlen; exact .inr hZlen],
    fun hev => by dsimp only [h] at hZlen; simp only [hev, ↓reduceIte] at hZlen; exact hZlen,
    by dsimp only [h] at hZlen; split_ifs at hZlen <;> omega, ?_⟩
  intro i hi
  dsimp only [Z]
  rw [Kopylov.sliceFwd_getElem (a := s0) (b := s0 + h) (by omega) (by dsimp [s0, h]; split_ifs <;> omega)]
  exact halt i (by dsimp [s0, h] at hi hZlen ⊢; split_ifs at hi hZlen ⊢ <;> omega)

/-- General chain extraction for `L ⊆ R` (Construction I `t = 1`, where `L` need not be independent):
under `(H + 1) * |R| < |L| * (2 * cdeg - (H - 1))`, extracts a simple path `Z` in `R` of length `h + 1`
with `h ∈ {H, H + 1}`, `Z[0] ∈ L`, `Z[h] ∈ L`, and every adjacent pair intersecting `L`. -/
lemma extract_chain_gen {R L : Finset V} (hLR : L ⊆ R)
    {H cdeg : ℕ} (hH : 4 ≤ H) (hcdeg : ∀ u ∈ L, cdeg ≤ deg G R u)
    (htest : (H + 1) * R.card < L.card * (2 * cdeg - (H - 1))) :
    ∃ Z : List V, IsSimplePath G Z ∧ (∀ w ∈ Z, w ∈ R) ∧
      (Z.length = H + 1 ∨ Z.length = H + 2) ∧
      (∀ (h0 : 0 < Z.length), Z[0]'h0 ∈ L) ∧
      (∀ (hl : Z.length - 1 < Z.length), Z[Z.length - 1]'hl ∈ L) ∧
      (∀ i (hi : i + 1 < Z.length), Z[i]'(by omega) ∈ L ∨ Z[i + 1]'hi ∈ L) := by
  by_cases hLpath : HasPathVerts G L (H + 1)
  · obtain ⟨Z, hZp, hZsub, hZlen⟩ := hLpath
    exact ⟨Z, hZp, fun w hw => hLR (hZsub w hw), .inl hZlen,
      fun h0 => hZsub _ (List.getElem_mem h0),
      fun hl => hZsub _ (List.getElem_mem hl),
      fun i hi => .inl (hZsub _ (List.getElem_mem (by omega)))⟩
  · -- No `(H + 1)`-vertex path inside `L` ⇒ by Erdős–Gallai, `2 * edges G L ≤ (H - 1) * |L|`!
    have hL_eg : 2 * edges G L ≤ (H - 1) * L.card := by
      by_contra hgt; push Not at hgt
      exact hLpath (Kopylov.erdos_gallai_path (G := G) (S := L) (r := H + 1) (by omega) (by simpa using hgt))
    have hpos_fac : H - 1 < 2 * cdeg := by
      by_contra hle; have : 2 * cdeg - (H - 1) = 0 := by omega
      rw [this, Nat.mul_zero] at htest; omega
    let Hgr := retainedGraph G L
    have hsum : L.card * cdeg ≤ ∑ u ∈ L, deg G R u := by
      calc L.card * cdeg = ∑ _ ∈ L, cdeg := by simp
        _ ≤ ∑ u ∈ L, deg G R u := sum_le_sum hcdeg
    have hret_eq : 2 * edges Hgr R + 2 * edges G L = 2 * ∑ u ∈ L, deg G R u := retainedGraph_two_edges (G := G) hLR
    have hmul_sub : L.card * (2 * cdeg - (H - 1)) = L.card * (2 * cdeg) - L.card * (H - 1) :=
      Nat.mul_sub_left_distrib L.card (2 * cdeg) (H - 1)
    have hmul2 : L.card * (2 * cdeg) = 2 * (L.card * cdeg) := by ring
    have hedges : ((H + 3) - 2) * R.card < 2 * edges Hgr R := by
      have hcomm : (H - 1) * L.card = L.card * (H - 1) := Nat.mul_comm _ _
      have hsub : H + 3 - 2 = H + 1 := by omega
      rw [hsub]; omega
    obtain ⟨P, hPp, hPsub, hPlen⟩ := Kopylov.erdos_gallai_path (G := Hgr) (r := H + 3) (by omega) hedges
    have hstep_or : ∀ i (hi : i + 1 < P.length), P[i]'(by omega) ∈ L ∨ P[i + 1]'hi ∈ L := fun i hi =>
      ((Kopylov.isChain_iff_get P).mp hPp.2 i hi).2
    let s0 := if P[0]'(by omega) ∈ L then 0 else 1
    have hs0_le1 : s0 ≤ 1 := by dsimp [s0]; split_ifs <;> omega
    have hs0_in : P[s0]'(by omega) ∈ L := by
      dsimp only [s0]; split_ifs with h0
      · exact h0
      · exact (hstep_or 0 (by omega)).resolve_left h0
    let e0 := if P[s0 + H]'(by omega) ∈ L then s0 + H else s0 + H + 1
    have he0_lt : e0 < P.length := by dsimp [e0]; split_ifs <;> omega
    have hs0_le : s0 ≤ e0 := by dsimp [e0]; split_ifs <;> omega
    have he0_diff : e0 - s0 = H ∨ e0 - s0 = H + 1 := by dsimp [e0]; split_ifs <;> [left; right] <;> omega
    have he0_in : P[e0]'he0_lt ∈ L := by
      dsimp only [e0]; split_ifs with h1
      · exact h1
      · exact (hstep_or (s0 + H) (by omega)).resolve_left h1
    let Z := Kopylov.sliceFwd P s0 e0
    have hZlen : Z.length = e0 - s0 + 1 := Kopylov.sliceFwd_length hs0_le he0_lt
    have hZp_H : IsSimplePath Hgr Z := Kopylov.sliceFwd_isSimplePath hPp hs0_le he0_lt
    have hZp : IsSimplePath G Z := by
      refine ⟨hZp_H.1, ?_⟩
      rw [Kopylov.isChain_iff_get]
      intro i hi; exact ((Kopylov.isChain_iff_get Z).mp hZp_H.2 i hi).1
    refine ⟨Z, hZp, fun w hw => hPsub w (sliceFwd_subset hs0_le he0_lt hw),
      by rcases he0_diff with h | h <;> [left; right] <;> omega,
      ?_, ?_, ?_⟩
    · intro h0; dsimp only [Z]; rw [Kopylov.sliceFwd_getElem hs0_le he0_lt]; simpa using hs0_in
    · intro hl; dsimp only [Z]; rw [Kopylov.sliceFwd_getElem hs0_le he0_lt]
      have : P[s0 + (Z.length - 1)]'(by omega) = P[e0]'he0_lt := by congr 1; omega
      rw [this]; exact he0_in
    · intro i hi
      dsimp only [Z]
      rw [Kopylov.sliceFwd_getElem hs0_le he0_lt, Kopylov.sliceFwd_getElem hs0_le he0_lt]
      have := hstep_or (s0 + i) (by omega)
      simpa [Nat.add_assoc] using this

/-- Spoke coverage (3): given `Z` of length `h + 1` with `Z[0] ∈ L`, `Z[h] ∈ L`, and gap `≤ 2`,
every `m ∈ [1, h + 2]` is realized as `h - i + 1` or `h - i + 2` for some `i ≤ h` with `Z[i] ∈ L`. -/
lemma spoke_cover_all {Z : List V} {L : Finset V} {h : ℕ}
    (hlen : Z.length = h + 1)
    (h0 : Z[0]'(by omega) ∈ L) (hh : Z[h]'(by omega) ∈ L)
    (hgap : ∀ i (hi : i + 1 < Z.length), Z[i]'(by omega) ∈ L ∨ Z[i + 1]'hi ∈ L)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ h + 2) :
    ∃ i, ∃ hi : i < Z.length, Z[i]'hi ∈ L ∧ (m = h - i + 1 ∨ m = h - i + 2) := by
  by_cases h1 : m = 1
  · exact ⟨h, by omega, hh, .inl (by omega)⟩
  · by_cases htop : m = h + 2
    · exact ⟨0, by omega, h0, .inr (by omega)⟩
    · let i := h + 1 - m
      have hi1 : i + 1 < Z.length := by omega
      rcases hgap i hi1 with hL | hR
      · exact ⟨i, by omega, hL, .inl (by omega)⟩
      · exact ⟨i + 1, hi1, hR, .inr (by omega)⟩

/-- Avoiding-spoke coverage for `(7)`: for `f < h` and `1 ≤ m ≤ h - f`, there exists `f < i ≤ h`
with `Z[i] ∈ L` and `m ∈ {h - i + 1, h - i + 2}`. -/
lemma spoke_cover_after {Z : List V} {L : Finset V} {h : ℕ}
    (hlen : Z.length = h + 1) (hh : Z[h]'(by omega) ∈ L)
    (hgap : ∀ i (hi : i + 1 < Z.length), Z[i]'(by omega) ∈ L ∨ Z[i + 1]'hi ∈ L)
    {f m : ℕ} (hf : f < h) (hm1 : 1 ≤ m) (hm2 : m ≤ h - f) :
    ∃ i, ∃ hi : i < Z.length, f < i ∧ Z[i]'hi ∈ L ∧ (m = h - i + 1 ∨ m = h - i + 2) := by
  by_cases h1 : m = 1
  · exact ⟨h, by omega, hf, hh, .inl (by omega)⟩
  · let i := h + 1 - m
    have hi1 : i + 1 < Z.length := by omega
    rcases hgap i hi1 with hL | hR
    · exact ⟨i, by omega, by omega, hL, .inl (by omega)⟩
    · exact ⟨i + 1, hi1, by omega, hR, .inr (by omega)⟩

/-- Spoke count on `Z.dropLast`: at least `(h + 1) / 2` vertices among `Z[0], ..., Z[h - 1]` lie in `L`. -/
lemma spoke_count_dropLast {Z : List V} {L : Finset V} {h : ℕ} (hh1 : 1 ≤ h)
    (hlen : Z.length = h + 1)
    (h0 : Z[0]'(by omega) ∈ L)
    (hgap : ∀ i (hi : i + 1 < Z.length), Z[i]'(by omega) ∈ L ∨ Z[i + 1]'hi ∈ L) :
    (h + 1) / 2 ≤ ((range h).filter (fun i => ∃ hi : i < Z.length, Z[i]'hi ∈ L)).card := by
  let S := (range h).filter (fun i => ∃ hi : i < Z.length, Z[i]'hi ∈ L)
  -- Injection from `range ((h + 1) / 2)` into `S`:
  -- `0 ↦ 0`, and `q + 1 ↦ if Z[2*q + 1] ∈ L then 2*q + 1 else 2*q + 2`!
  let φ : ℕ → ℕ := fun q =>
    if q = 0 then 0
    else if hlt : 2 * q - 1 < Z.length then
      if Z[2 * q - 1]'hlt ∈ L then 2 * q - 1 else 2 * q
    else 0
  have hmaps : ∀ q ∈ range ((h + 1) / 2), φ q ∈ S := by
    intro q hq
    have hq_lt := mem_range.mp hq
    dsimp only [φ]
    split_ifs with hq0 hlt hmem
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, h0⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hlt, hmem⟩
    · have h2q_lt : 2 * q < h := by omega
      have hR := (hgap (2 * q - 1) (by omega)).resolve_left hmem
      have hidx : Z[2 * q - 1 + 1]'(by omega) = Z[2 * q]'(by omega) := by congr 1; omega
      exact mem_filter.mpr ⟨mem_range.mpr h2q_lt, by omega, hidx ▸ hR⟩
    · omega
  have hinj : Set.InjOn φ (range ((h + 1) / 2) : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt := mem_range.mp ha; have hb_lt := mem_range.mp hb
    dsimp only [φ] at hab
    split_ifs at hab <;> omega
  have hcard := card_le_card_of_injOn φ hmaps hinj
  rw [card_range] at hcard; exact hcard

end ChainExtraction

/-! ## 2. Unified `AdjGadget` Structure & Formulas -/

/-- Reserved-edge upper bound `W` (§4.5):
- `t = 0`: `(p + 1) * (H / 2 + 1)`
- `t = 1`: `(2 * t + j) * (p + 1) + ∑ f ∈ range h, Qcap (p + 1) (D0 + h - f) D0`
- `t ≥ 2`: `min ((2 * t + j) * (p + 1) + ∑ f ∈ range h, Qcap (p + 1) (D0 + h - f) D0) ((p + 1) * (h / 2 + 3))` -/
def resBound (k t j H h p : ℕ) : ℕ :=
  let z := p + 1
  if t = 0 then z * (H / 2 + 1)
  else
    let D0 := p + 3 + t + j - (2 * k + 1)
    let w7 := (2 * t + j) * z + ∑ f ∈ range h, Qcap z (D0 + h - f) D0
    if t = 1 then w7 else min w7 (z * (h / 2 + 3))

/-- Trivial upper bound `resBound ≤ s * (p + 1)` (used in §4.9). -/
lemma resBound_le_sz {k t j H h p : ℕ} (_hh : if t = 0 then h = H ∧ H % 2 = 0 else h = H ∨ h = H + 1)
    (_hp : t = 0 ∨ 2 * k + 1 - t - j ≤ p) :
    resBound k t j H h p ≤ (if t = 0 then H + 1 else 2 * t + j + h) * (p + 1) := by
  dsimp only [resBound]
  split_ifs with ht0 ht1
  · have : H / 2 ≤ H := Nat.div_le_self H 2; nlinarith
  · have hsum : ∑ f ∈ range h, Qcap (p + 1) (p + 3 + t + j - (2 * k + 1) + h - f)
        (p + 3 + t + j - (2 * k + 1)) ≤ ∑ _ ∈ range h, (p + 1) := by
      refine sum_le_sum fun f hf => ?_
      have hf_lt := mem_range.mp hf
      exact Qcap_le_self (by omega)
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    have : (2 * t + j + h) * (p + 1) = (2 * t + j) * (p + 1) + h * (p + 1) := by ring
    omega
  · apply (Nat.min_le_left _ _).trans
    have hsum : ∑ f ∈ range h, Qcap (p + 1) (p + 3 + t + j - (2 * k + 1) + h - f)
        (p + 3 + t + j - (2 * k + 1)) ≤ ∑ _ ∈ range h, (p + 1) := by
      refine sum_le_sum fun f hf => ?_
      have hf_lt := mem_range.mp hf
      exact Qcap_le_self (by omega)
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    have : (2 * t + j + h) * (p + 1) = (2 * t + j) * (p + 1) + h * (p + 1) := by ring
    omega

/-- Unified adjustable-gadget record covering Constructions I (`t = 1`, `t ≥ 2`), II (`t = 1, j = 1`),
and III (`t = 0, j = 0`). -/
structure AdjGadget {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (k t j H h y : ℕ) where
  x : V
  b : V
  D_init : Finset V
  Z : List V
  hD_sub : D_init ⊆ S
  hZ_p : IsSimplePath G Z
  hZ_sub : ∀ w ∈ Z, w ∈ S
  hZ_len : Z.length = h + 1
  hZ_last : Z[h]'(by omega) = b
  hx_mem : x ∈ S
  hx_notD : x ∉ D_init
  hx_notZ : x ∉ Z
  hdisj_DZ : Disjoint D_init Z.toFinset
  hD_card : D_init.card = if t = 0 then 1 else 2 * t + j
  hH_ge : 4 ≤ H
  hh_val : if t = 0 then h = H ∧ H % 2 = 0 else h = H ∨ h = H + 1
  hy_val : if t = 0 then 2 * k - 6 ≤ y ∧ y ≤ 2 * k - 1 else y = 2 * k + 1
  hD_edges : (2 * t + j + H + 1) - 3 + H / 2 ≤ edges G (D_init ∪ Z.dropLast.toFinset)
  hno_short : ∀ (P : List V) (p : ℕ),
    IsSimplePath G P → (∀ w ∈ P, w ∈ S \ (D_init ∪ Z.dropLast.toFinset)) →
    P.length = p + 1 → (hne : P ≠ []) → P.head hne = x → P.getLast hne = b →
    if t = 0 then (p + y) % 2 = 1 ∧ (p < y - H - 1 ∨ y + 1 ≤ p)
    else p < 2 * k + 1 - t - j - 2 - h ∨ 2 * k + 1 - t - j ≤ p
  hno_detour : t > 0 → ∀ (f : ℕ) (hf : f < h) (P' : List V) (p' : ℕ),
    IsSimplePath G P' →
    (∀ w ∈ P', w ∈ S \ (D_init ∪ Z.dropLast.toFinset) ∨ w = Z[f]'(by omega)) →
    P'.length = p' + 1 → (hne : P' ≠ []) → P'.head hne = x → P'.getLast hne = b →
    ¬ (t + j + 1 ≤ 2 * k + 1 - p' ∧ 2 * k + 1 - p' ≤ t + j + h - f ∧ p' ≤ 2 * k + 1)
  hno_tri : t ≠ 1 → ¬ HasC G S 3
  hres_extra : ∀ w ∈ S \ (D_init ∪ Z.dropLast.toFinset),
    (2 ≤ t → deg G (D_init ∪ Z.dropLast.toFinset) w ≤ h / 2 + 3) ∧
    (t = 0 → deg G (D_init ∪ Z.dropLast.toFinset) w ≤ H / 2 + 1)

namespace AdjGadget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {k t j H h y : ℕ}

def D (g : AdjGadget G S k t j H h y) : Finset V := g.D_init ∪ g.Z.dropLast.toFinset
def X (g : AdjGadget G S k t j H h y) : Finset V := S \ g.D
def sVal (_g : AdjGadget G S k t j H h y) : ℕ := if t = 0 then H + 1 else 2 * t + j + h
def RVal (_g : AdjGadget G S k t j H h y) : ℕ := if t = 0 then y - H - 1 else 2 * k + 1 - t - j - 2 - h

lemma h_ge_H (g : AdjGadget G S k t j H h y) : H ≤ h := by
  have := g.hh_val; split_ifs at this <;> omega

lemma h_le_H1 (g : AdjGadget G S k t j H h y) : h ≤ H + 1 := by
  have := g.hh_val; split_ifs at this <;> omega

lemma D_sub_S (g : AdjGadget G S k t j H h y) : g.D ⊆ S := by
  refine union_subset g.hD_sub ?_
  intro w hw; exact g.hZ_sub w (List.dropLast_subset _ (List.mem_toFinset.mp hw))

lemma dropLast_card (g : AdjGadget G S k t j H h y) : g.Z.dropLast.toFinset.card = h := by
  rw [List.toFinset_card_of_nodup (g.hZ_p.1.sublist (List.dropLast_sublist _)),
      List.length_dropLast, g.hZ_len]
  omega

lemma D_card (g : AdjGadget G S k t j H h y) : g.D.card = g.sVal := by
  unfold D sVal
  have hdisj : Disjoint g.D_init g.Z.dropLast.toFinset := by
    refine g.hdisj_DZ.mono_right ?_
    intro w hw; exact List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hw))
  rw [card_union_of_disjoint hdisj, g.hD_card, g.dropLast_card]
  have := g.hh_val; split_ifs at this ⊢ <;> omega

lemma X_card (g : AdjGadget G S k t j H h y) : g.X.card = S.card - g.sVal := by
  unfold X
  rw [card_sdiff_of_subset g.D_sub_S, g.D_card]

lemma b_mem_S (g : AdjGadget G S k t j H h y) : g.b ∈ S := by
  rw [← g.hZ_last]; exact g.hZ_sub _ (List.getElem_mem _)

lemma b_notMem_dropLast (g : AdjGadget G S k t j H h y) : g.b ∉ g.Z.dropLast := by
  intro hm
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_dropLast, g.hZ_len] at hi
  rw [List.getElem_dropLast] at hi_eq
  have : i = h := (g.hZ_p.1.getElem_inj_iff).mp (hi_eq.trans g.hZ_last.symm)
  omega

lemma b_mem_X (g : AdjGadget G S k t j H h y) : g.b ∈ g.X := by
  refine mem_sdiff.mpr ⟨g.b_mem_S, fun hm => ?_⟩
  rcases mem_union.mp hm with h1 | h2
  · exact Finset.disjoint_left.mp g.hdisj_DZ h1 (List.mem_toFinset.mpr (by rw [← g.hZ_last]; exact List.getElem_mem _))
  · exact g.b_notMem_dropLast (List.mem_toFinset.mp h2)

lemma x_mem_X (g : AdjGadget G S k t j H h y) : g.x ∈ g.X := by
  refine mem_sdiff.mpr ⟨g.hx_mem, fun hm => ?_⟩
  rcases mem_union.mp hm with h1 | h2
  · exact g.hx_notD h1
  · exact g.hx_notZ (List.dropLast_subset _ (List.mem_toFinset.mp h2))

lemma x_ne_b (g : AdjGadget G S k t j H h y) : g.x ≠ g.b := fun heq =>
  g.hx_notZ (by rw [heq, ← g.hZ_last]; exact List.getElem_mem _)

lemma Z_get_mem_D (g : AdjGadget G S k t j H h y) {f : ℕ} (hf : f < h) :
    g.Z[f]'(by rw [g.hZ_len]; omega) ∈ g.D := by
  refine mem_union_right _ (List.mem_toFinset.mpr ?_)
  rw [List.mem_iff_getElem]
  exact ⟨f, by rw [List.length_dropLast, g.hZ_len]; omega, by rw [List.getElem_dropLast]⟩

end AdjGadget

/-! ## 3. Shortest Qualifying Path Bounds `(5)`–`(8)` (§4.4–§4.5) -/

section ShortestPath
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **3-Connected Branch (§4.4–§4.5):**
If `X = S \ D` is 3-connected and `(k, t, j, H, h, y, d)` satisfies the §4.4 conditions,
then there exists a qualifying path length `p` in the exact §4.5 range with `e(G[S])`
bounded by `(8)`. -/
theorem gadget_threeOn_bound {S : Finset V} {k t j H h y d : ℕ}
    (g : AdjGadget G S k t j H h y)
    (hGood : Good G S k)
    (hdeg : ∀ v ∈ S, d ≤ deg G S v)
    (h3 : ThreeOn G g.X)
    (hR_pos : 1 ≤ g.RVal)
    (hq_ge : max 5 (g.RVal + 2) ≤ S.card - g.sVal)
    (hd_enom : g.RVal ≤ 2 * (d - g.sVal) - 2)
    {M : ℕ → ℕ}
    (hM : ∀ T : Finset V, T ⊂ S → Good G T k → edges G T ≤ M T.card) :
    ∃ p : ℕ,
      (if t = 0 then y + 1 ≤ p ∧ (p - (y + 1)) % 2 = 0 else 2 * k + 1 - t - j ≤ p) ∧
      p + 1 + g.sVal ≤ S.card ∧
      edges G S ≤ M (S.card - (p + 1)) +
        (p + diagSum (g.RVal - 1) ((p - g.RVal + 2) / 2 + 1)) +
        resBound k t j H h p +
        (S.card - g.sVal - (p + 1)) * Qcap (p + 1) (p - g.RVal + 3) (if t = 1 then 3 else 2) := by
  have hXcard : g.X.card = S.card - g.sVal := g.X_card
  have hX5 : 5 ≤ g.X.card := by omega
  -- Apply `enomoto_uniform` with `δ = max 3 (d - s)`:
  let δ := max 3 (d - g.sVal)
  have hdegX : ∀ v ∈ g.X, δ ≤ deg G g.X v := by
    intro v hv
    have hvS : v ∈ S := sdiff_subset hv
    have h1 := min_deg_ge_three_of_threeOn hX5 h3 v hv
    have h2 : d - g.sVal ≤ deg G g.X v := by
      have hadd := deg_add G (sdiff_subset : g.X ⊆ S) v
      change deg G S v ≤ deg G g.X v + (S.card - g.X.card) at hadd
      have hd_orig := hdeg v hvS
      omega
    exact max_le h1 h2
  obtain ⟨ℓ0, hℓ0_ge, hpath0⟩ := enomoto_uniform hX5 h3 (le_max_left 3 _) hdegX g.x_mem_X g.b_mem_X g.x_ne_b
  have hℓ0_geR : g.RVal ≤ ℓ0 := by
    have : g.RVal ≤ min (g.X.card - 1) (2 * δ - 2) := by
      apply le_min <;> omega
    exact this.trans hℓ0_ge
  -- Pick the SHORTEST `x, b`-path `P` in `X` of length `p ≥ RVal`!
  let lens := (range g.X.card).filter (fun p => g.RVal ≤ p ∧ HasPathIn G g.X g.x g.b p)
  have hlens_ne : lens.Nonempty := by
    obtain ⟨L, hLp, hLsub, hLlen, hLne, hLhd, hLtl⟩ := hpath0
    have hLle : L.length ≤ g.X.card := by
      rw [← List.toFinset_card_of_nodup hLp.1]
      exact card_le_card (fun v hv => hLsub v (List.mem_toFinset.mp hv))
    exact ⟨ℓ0, mem_filter.mpr ⟨mem_range.mpr (by omega), hℓ0_geR,
      ⟨L, hLp, hLsub, hLlen, hLne, hLhd, hLtl⟩⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ := lens.exists_min_image id hlens_ne
  obtain ⟨hp_lt, hp_geR, P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ := mem_filter.mp hp_mem
  have hp_min' : ∀ p', g.RVal ≤ p' → HasPathIn G g.X g.x g.b p' → p ≤ p' := by
    intro p' hp'R hp'path
    obtain ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hp'path
    have hQle : Q.length ≤ g.X.card := by
      rw [← List.toFinset_card_of_nodup hQp.1]
      exact card_le_card (fun v hv => hQsub v (List.mem_toFinset.mp hv))
    exact hp_min p' (mem_filter.mpr ⟨mem_range.mpr (by omega), hp'R,
      ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩⟩)
  -- Check range of `p` via `g.hno_short`!
  have hshort := g.hno_short P p hPp hPsub hPlen hPne hPhd hPtl
  have hp_range : if t = 0 then y + 1 ≤ p ∧ (p - (y + 1)) % 2 = 0 else 2 * k + 1 - t - j ≤ p := by
    dsimp only [AdjGadget.RVal] at hp_geR
    split_ifs at hshort hp_geR ⊢ with ht0
    · rcases hshort with ⟨hpar, h1 | h2⟩
      · omega
      · exact ⟨h2, by omega⟩
    · rcases hshort with h1 | h2
      · omega
      · exact h2
  set z := p + 1
  set gap := p - g.RVal
  have hgap_ge : h + 2 ≤ gap := by
    dsimp only [gap, AdjGadget.RVal]
    have hhv := g.hh_val
    split_ifs at hp_range hhv ⊢ with ht0
    · have : 1 ≤ y - H - 1 := by simpa [AdjGadget.RVal, ht0] using hR_pos
      omega
    · have : 1 ≤ 2 * k + 1 - t - j - 2 - h := by simpa [AdjGadget.RVal, ht0] using hR_pos
      omega
  have hH_ge := g.hH_ge
  have hh_ge := g.h_ge_H
  have hw_ge2 : 2 ≤ (gap + 2) / 2 + 1 := by omega
  -- Helper: any replacement of `P[a..b]` saving `1 ≤ save ≤ gap` inside `X` is impossible!
  have hno_chord_short : ∀ a b (ha : a < z) (hb : b < z), a + 2 ≤ b → b - a ≤ gap + 1 →
      ¬ G.Adj (P[a]'(by omega)) (P[b]'(by omega)) := by
    intro a b ha hb hab hdiff hadj
    let L1 := Kopylov.sliceFwd P 0 a
    let L2 := Kopylov.sliceFwd P b p
    have hL1p := Kopylov.sliceFwd_isSimplePath (a := 0) (b := a) hPp (by omega) (by omega)
    have hL2p := Kopylov.sliceFwd_isSimplePath (a := b) (b := p) hPp (by omega) (by omega)
    have hL1len : L1.length = a + 1 := Kopylov.sliceFwd_length (a := 0) (b := a) (by omega) (by omega)
    have hL2len : L2.length = p - b + 1 := Kopylov.sliceFwd_length (a := b) (b := p) (by omega) (by omega)
    let Q := L1 ++ L2
    have hQne : Q ≠ [] := by intro h; have := List.append_eq_nil_iff.mp h; have := List.length_eq_zero_iff.mpr this.1; omega
    have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hQnd : Q.Nodup := by
      refine List.nodup_append.mpr ⟨hL1p.1, hL2p.1, fun u hu v hv huv => ?_⟩
      subst huv
      obtain ⟨i1, hi1, h1⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨i2, hi2, h2⟩ := List.mem_iff_getElem.mp hv
      rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)] at h1
      rw [Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)] at h2
      have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm)
      omega
    have hQch : Q.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro i hi; rw [List.length_append] at hi
      by_cases h1 : i + 1 < L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (Kopylov.isChain_iff_get L1).mp hL1p.2 i h1
      · by_cases h2 : i + 1 = L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega),
              Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]
          have h1' : P[0 + i]'(by omega) = P[a]'(by omega) := by congr 1; omega
          have h2' : P[b + (i + 1 - L1.length)]'(by omega) = P[b]'(by omega) := by congr 1; omega
          rw [h1', h2']; exact hadj
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have := (Kopylov.isChain_iff_get L2).mp hL2p.2 (i - L1.length) (by omega)
          convert this using 2; omega
    have hQlen : Q.length = (p - (b - a) + 1) + 1 := by simp only [Q, List.length_append]; omega
    have hle := hp_min' (p - (b - a) + 1) (by omega) ⟨Q, ⟨hQnd, hQch⟩, fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hPsub v (sliceFwd_subset (a := 0) (b := a) (by omega) (by omega) h1)
      · exact hPsub v (sliceFwd_subset (a := b) (b := p) (by omega) (by omega) h2),
      hQlen, hQne,
      by rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
             Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)]
         simpa [← List.head_eq_getElem_zero hPne] using hPhd,
      by rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_eq_getElem,
             Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]
         have : P[b + (L2.length - 1)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
         rw [this, ← List.getLast_eq_getElem hPne]; exact hPtl⟩
    omega
  -- Helper: crossing chords at fixed distance `ℓ ≥ gap + 2` with starts `i, i + r` (`2 ≤ r ≤ (gap + 2) / 2`)!
  have hno_chord_cross : ∀ (ℓ i r : ℕ), gap + 2 ≤ ℓ → 2 ≤ r → 2 * r ≤ gap + 2 → (hlt : i + r + ℓ < z) →
      G.Adj (P[i]'(by rw [hPlen]; omega)) (P[i + ℓ]'(by rw [hPlen]; omega)) →
      ¬ G.Adj (P[i + r]'(by rw [hPlen]; omega)) (P[i + r + ℓ]'(by rw [hPlen]; omega)) := by
    intro ℓ i r hℓ hr2 hr_ub hlt hadj1 hadj2
    -- Build `P[0..i] ++ (P[i+r..i+ℓ]).reverse ++ P[i+r+ℓ..p]`!
    let A := Kopylov.sliceFwd P 0 i
    let B := (Kopylov.sliceFwd P (i + r) (i + ℓ)).reverse
    let C := Kopylov.sliceFwd P (i + r + ℓ) p
    have hAp := Kopylov.sliceFwd_isSimplePath (a := 0) (b := i) hPp (by omega) (by omega)
    have hBp0 := Kopylov.sliceFwd_isSimplePath (a := i + r) (b := i + ℓ) hPp (by omega) (by omega)
    have hBp := Kopylov.isSimplePath_reverse hBp0
    have hCp := Kopylov.sliceFwd_isSimplePath (a := i + r + ℓ) (b := p) hPp (by omega) (by omega)
    have hAlen : A.length = i + 1 := Kopylov.sliceFwd_length (a := 0) (b := i) (by omega) (by omega)
    have hB0len : (Kopylov.sliceFwd P (i + r) (i + ℓ)).length = ℓ - r + 1 := by
      rw [Kopylov.sliceFwd_length (a := i + r) (b := i + ℓ) (by omega) (by omega)]; omega
    have hBlen : B.length = ℓ - r + 1 := by simp only [B, List.length_reverse]; exact hB0len
    have hClen : C.length = p - (i + r + ℓ) + 1 := Kopylov.sliceFwd_length (a := i + r + ℓ) (b := p) (by omega) (by omega)
    have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hBne : B ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdisj_AB : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := by
      intro u hu v hv heq; subst heq
      obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hv)
      rw [Kopylov.sliceFwd_getElem (a := 0) (b := i) (by omega) (by omega)] at h1
      rw [Kopylov.sliceFwd_getElem (a := i + r) (b := i + ℓ) (by omega) (by omega)] at h2
      have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm); omega
    have hdisj_AC : ∀ u ∈ A, ∀ v ∈ C, u ≠ v := by
      intro u hu v hv heq; subst heq
      obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp hv
      rw [Kopylov.sliceFwd_getElem (a := 0) (b := i) (by omega) (by omega)] at h1
      rw [Kopylov.sliceFwd_getElem (a := i + r + ℓ) (b := p) (by omega) (by omega)] at h2
      have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm); omega
    have hdisj_BC : ∀ u ∈ B, ∀ v ∈ C, u ≠ v := by
      intro u hu v hv heq; subst heq
      obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hu)
      obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp hv
      rw [Kopylov.sliceFwd_getElem (a := i + r) (b := i + ℓ) (by omega) (by omega)] at h1
      rw [Kopylov.sliceFwd_getElem (a := i + r + ℓ) (b := p) (by omega) (by omega)] at h2
      have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm); omega
    let AB := A ++ B
    let Q := AB ++ C
    have hABlen : AB.length = A.length + B.length := List.length_append
    have hQnd : Q.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hAp.1, hBp.1, hdisj_AB⟩, hCp.1, ?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h1 | h2
      · exact hdisj_AC u h1 v hv
      · exact hdisj_BC u h2 v hv
    have hAB_ch : AB.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro k hk; rw [List.length_append] at hk
      by_cases h1 : k + 1 < A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (Kopylov.isChain_iff_get A).mp hAp.2 k h1
      · by_cases h2 : k + 1 = A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hA_last : A[k]'(by omega) = P[i]'(by omega) := by
            dsimp only [A]; rw [Kopylov.sliceFwd_getElem (a := 0) (b := i) (by omega) (by omega)]; congr 1; omega
          have hB_first : B[k + 1 - A.length]'(by omega) = P[i + ℓ]'(by omega) := by
            have h0 : k + 1 - A.length = 0 := by omega
            have h1' : B[k + 1 - A.length]'(by omega) = B[0]'(by omega) := by congr 1
            rw [h1', ← List.head_eq_getElem_zero hBne]
            dsimp only [B]; rw [List.head_reverse, List.getLast_eq_getElem,
              Kopylov.sliceFwd_getElem (a := i + r) (b := i + ℓ) (by omega) (by omega)]
            congr 1; omega
          rw [hA_last, hB_first]; exact hadj1
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have := (Kopylov.isChain_iff_get B).mp hBp.2 (k - A.length) (by omega)
          convert this using 2; omega
    have hQch : Q.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro k hk; rw [List.length_append] at hk
      by_cases h1 : k + 1 < AB.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (Kopylov.isChain_iff_get AB).mp hAB_ch k h1
      · by_cases h2 : k + 1 = AB.length
        · have hABne : AB ≠ [] := by intro h; exact hAne (List.append_eq_nil_iff.mp h).1
          have hQ1 : Q[k]'(by omega) = AB[k]'(by omega) := List.getElem_append_left (by omega)
          have hQ2 : Q[k + 1]'(by omega) = C[k + 1 - AB.length]'(by omega) := List.getElem_append_right (by omega)
          rw [hQ1, hQ2]
          have hAB_last : AB[k]'(by omega) = P[i + r]'(by omega) := by
            have h1' : AB[k]'(by omega) = AB.getLast hABne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [h1', List.getLast_append_of_ne_nil _ hBne]
            dsimp only [B]; rw [List.getLast_reverse, List.head_eq_getElem_zero,
              Kopylov.sliceFwd_getElem (a := i + r) (b := i + ℓ) (by omega) (by omega)]
            congr 1
          have hC_first : C[k + 1 - AB.length]'(by omega) = P[i + r + ℓ]'(by omega) := by
            dsimp only [C]; rw [Kopylov.sliceFwd_getElem (a := i + r + ℓ) (b := p) (by omega) (by omega)]
            congr 1; omega
          rw [hAB_last, hC_first]; exact hadj2
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have := (Kopylov.isChain_iff_get C).mp hCp.2 (k - AB.length) (by omega)
          convert this using 2; omega
    have hQne : Q ≠ [] := by intro h; exact hCne (List.append_eq_nil_iff.mp h).2
    have hQlen : Q.length = (p - (2 * r - 2)) + 1 := by
      simp only [Q, AB, List.length_append]; omega
    have hle := hp_min' (p - (2 * r - 2)) (by omega) ⟨Q, ⟨hQnd, hQch⟩, fun v hv => by
      rcases List.mem_append.mp hv with hAB | hC
      · rcases List.mem_append.mp hAB with hA | hB
        · exact hPsub v (sliceFwd_subset (a := 0) (b := i) (by omega) (by omega) hA)
        · exact hPsub v (sliceFwd_subset (a := i + r) (b := i + ℓ) (by omega) (by omega) (List.mem_reverse.mp hB))
      · exact hPsub v (sliceFwd_subset (a := i + r + ℓ) (b := p) (by omega) (by omega) hC),
      hQlen, hQne,
      by have hABne : AB ≠ [] := by intro h; exact hAne (List.append_eq_nil_iff.mp h).1
         rw [List.head_append_of_ne_nil hABne, List.head_append_of_ne_nil hAne, List.head_eq_getElem_zero,
             Kopylov.sliceFwd_getElem (a := 0) (b := i) (by omega) (by omega)]
         simpa [← List.head_eq_getElem_zero hPne] using hPhd,
      by rw [List.getLast_append_of_ne_nil _ hCne, List.getLast_eq_getElem,
             Kopylov.sliceFwd_getElem (a := i + r + ℓ) (b := p) (by omega) (by omega)]
         have : P[i + r + ℓ + (C.length - 1)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
         rw [this, ← List.getLast_eq_getElem hPne]; exact hPtl⟩
    omega
  -- **(5) Edges inside `P`:**
  have hE_bound : edges G P.toFinset ≤ p + diagSum (g.RVal - 1) ((gap + 2) / 2 + 1) := by
    let w := (gap + 2) / 2 + 1
    -- Count ordered pairs `(i, j) ∈ range z ×ˢ range z` with `i < j` and `G.Adj P[i] P[j]`!
    let pairs := (range z ×ˢ range z).filter (fun q => q.1 < q.2 ∧ ∃ h1 : q.1 < P.length, ∃ h2 : q.2 < P.length, G.Adj (P[q.1]'h1) (P[q.2]'h2))
    have hedges_eq : edges G P.toFinset = pairs.card := by
      have h2 := double G P.toFinset
      -- Bijection between `orderedEdgesIn G P.toFinset` and `pairs ∪ pairs.image Prod.swap`!
      have hord : orderedEdgesIn G P.toFinset = 2 * pairs.card := by
        unfold orderedEdgesIn
        let upper := (P.toFinset ×ˢ P.toFinset).filter (fun q => G.Adj q.1 q.2 ∧
          ∃ i1 i2, ∃ h1 : i1 < P.length, ∃ h2 : i2 < P.length, P[i1]'h1 = q.1 ∧ P[i2]'h2 = q.2 ∧ i1 < i2)
        let lower := (P.toFinset ×ˢ P.toFinset).filter (fun q => G.Adj q.1 q.2 ∧
          ∃ i1 i2, ∃ h1 : i1 < P.length, ∃ h2 : i2 < P.length, P[i1]'h1 = q.1 ∧ P[i2]'h2 = q.2 ∧ i2 < i1)
        have hdisj_ul : Disjoint upper lower := by
          rw [Finset.disjoint_left]; intro q h1 h2
          obtain ⟨_, _, i1, i2, _, _, e1, e2, hlt⟩ := mem_filter.mp h1
          obtain ⟨_, _, j1, j2, _, _, f1, f2, hgt⟩ := mem_filter.mp h2
          have := (hPp.1.getElem_inj_iff).mp (e1.trans f1.symm)
          have := (hPp.1.getElem_inj_iff).mp (e2.trans f2.symm)
          omega
        have hunion_ul : (P.toFinset ×ˢ P.toFinset).filter (fun q => G.Adj q.1 q.2) = upper ∪ lower := by
          ext ⟨u, v⟩; simp only [upper, lower, mem_union, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨hu, hv⟩, hadj⟩
            obtain ⟨i1, h1, e1⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
            obtain ⟨i2, h2, e2⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
            have hne : i1 ≠ i2 := fun e => hadj.ne (e1.symm.trans (by subst e; exact e2))
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact .inl ⟨⟨hu, hv⟩, hadj, i1, i2, h1, h2, e1, e2, hlt⟩
            · exact .inr ⟨⟨hu, hv⟩, hadj, i1, i2, h1, h2, e1, e2, hgt⟩
          · rintro (⟨h, hadj, _⟩ | ⟨h, hadj, _⟩) <;> exact ⟨h, hadj⟩
        have hup_eq : upper.card = pairs.card := by
          refine card_bij (fun q _ => (P.idxOf q.1, P.idxOf q.2)) ?_ ?_ ?_
          · intro ⟨u, v⟩ hq
            obtain ⟨_, hadj, i1, i2, h1, h2, e1, e2, hlt⟩ := mem_filter.mp hq
            dsimp only at hadj e1 e2 ⊢
            have hidx1 : P.idxOf u = i1 := by rw [← e1, nodup_idxOf_getElem hPp.1 h1]
            have hidx2 : P.idxOf v = i2 := by rw [← e2, nodup_idxOf_getElem hPp.1 h2]
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
              by omega, by omega, by omega, ?_⟩
            have hP1 : P[P.idxOf u]'(by omega) = u := by simpa [hidx1] using e1
            have hP2 : P[P.idxOf v]'(by omega) = v := by simpa [hidx2] using e2
            rw [hP1, hP2]; exact hadj
          · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
            obtain ⟨_, _, i1, j1, hi1, hj1, eu1, ev1, _⟩ := mem_filter.mp h1
            obtain ⟨_, _, i2, j2, hi2, hj2, eu2, ev2, _⟩ := mem_filter.mp h2
            dsimp only at eu1 ev1 eu2 ev2 heq
            have hi : i1 = i2 := by
              have hA : P.idxOf u1 = i1 := by rw [← eu1, nodup_idxOf_getElem hPp.1 hi1]
              have hB : P.idxOf u2 = i2 := by rw [← eu2, nodup_idxOf_getElem hPp.1 hi2]
              have := (Prod.mk.inj heq).1; omega
            have hj : j1 = j2 := by
              have hA : P.idxOf v1 = j1 := by rw [← ev1, nodup_idxOf_getElem hPp.1 hj1]
              have hB : P.idxOf v2 = j2 := by rw [← ev2, nodup_idxOf_getElem hPp.1 hj2]
              have := (Prod.mk.inj heq).2; omega
            subst hi hj; exact Prod.ext (eu1.symm.trans eu2) (ev1.symm.trans ev2)
          · intro ⟨i1, i2⟩ hp
            obtain ⟨_, hlt, h1, h2, hadj⟩ := mem_filter.mp hp
            dsimp only at hlt h1 h2 hadj
            refine ⟨(P[i1]'h1, P[i2]'h2), mem_filter.mpr ⟨mem_product.mpr
              ⟨List.mem_toFinset.mpr (List.getElem_mem h1), List.mem_toFinset.mpr (List.getElem_mem h2)⟩,
              hadj, i1, i2, h1, h2, rfl, rfl, hlt⟩, ?_⟩
            exact Prod.ext (nodup_idxOf_getElem hPp.1 h1) (nodup_idxOf_getElem hPp.1 h2)
        have hlo_eq : lower.card = upper.card := by
          refine card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
          · intro ⟨u, v⟩ hq
            obtain ⟨huv, hadj, i1, i2, h1, h2, e1, e2, hgt⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp huv).2, (mem_product.mp huv).1⟩,
              hadj.symm, i2, i1, h2, h1, e2, e1, hgt⟩
          · intro _ _ _ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
          · intro ⟨u, v⟩ hq
            obtain ⟨huv, hadj, i1, i2, h1, h2, e1, e2, hlt⟩ := mem_filter.mp hq
            exact ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp huv).2, (mem_product.mp huv).1⟩,
              hadj.symm, i2, i1, h2, h1, e2, e1, hlt⟩, rfl⟩
        rw [hunion_ul, card_union_of_disjoint hdisj_ul, hlo_eq, hup_eq]; omega
      omega
    rw [hedges_eq]
    -- Partition `pairs` by distance `d = q.2 - q.1 ∈ {1} ∪ [gap + 2 .. p]`:
    let byDist (ℓ : ℕ) := (range (z - ℓ)).filter (fun i => ∃ h1 : i < P.length, ∃ h2 : i + ℓ < P.length, G.Adj (P[i]'h1) (P[i + ℓ]'h2))
    have hpart : pairs.card ≤ (byDist 1).card + ∑ ℓ ∈ Ico (gap + 2) (p + 1), (byDist ℓ).card := by
      have hsub : pairs ⊆ (Ico 1 (p + 1)).biUnion (fun ℓ =>
          (byDist ℓ).map ⟨fun i => (i, i + ℓ), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        intro ⟨i1, i2⟩ hq
        obtain ⟨hmem, hlt, h1, h2, hadj⟩ := mem_filter.mp hq
        dsimp only at hlt h1 h2 hadj
        have hi2_lt : i2 < z := mem_range.mp (mem_product.mp hmem).2
        refine mem_biUnion.mpr ⟨i2 - i1, mem_Ico.mpr ⟨by omega, by omega⟩, mem_map.mpr ⟨i1, ?_,
          show (i1, i1 + (i2 - i1)) = (i1, i2) from Prod.ext rfl (by omega)⟩⟩
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), h1, by omega, ?_⟩
        convert hadj using 2; omega
      have hbi : pairs.card ≤ ∑ ℓ ∈ Ico 1 (p + 1), (byDist ℓ).card := by
        calc pairs.card ≤ ((Ico 1 (p + 1)).biUnion _).card := card_le_card hsub
          _ ≤ ∑ ℓ ∈ Ico 1 (p + 1), ((byDist ℓ).map _).card := card_biUnion_le
          _ = ∑ ℓ ∈ Ico 1 (p + 1), (byDist ℓ).card := sum_congr rfl fun _ _ => card_map _
      have hzero : ∀ ℓ ∈ Ico 2 (gap + 2), (byDist ℓ).card = 0 := by
        intro ℓ hℓ
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i hi ⟨h1, h2, hadj⟩
        have hℓm := mem_Ico.mp hℓ
        exact hno_chord_short i (i + ℓ) (by omega) (by omega) (by omega) (by omega) hadj
      have hsplit1 : Ico 1 (p + 1) = insert 1 (Ico 2 (p + 1)) := by
        ext x; simp only [mem_insert, mem_Ico]; omega
      have hsplit2 : Ico 2 (p + 1) = Ico 2 (gap + 2) ∪ Ico (gap + 2) (p + 1) := by
        ext x; simp only [mem_union, mem_Ico]; omega
      rw [hsplit1, sum_insert (by simp), hsplit2, sum_union (by
        rw [Finset.disjoint_left]; intro x h1 h2; have := (mem_Ico.mp h1).2; have := (mem_Ico.mp h2).1; omega),
        sum_eq_zero hzero, zero_add] at hbi
      exact hbi
    have hdist1 : (byDist 1).card ≤ p := by
      calc (byDist 1).card ≤ (range (z - 1)).card := card_filter_le _ _
        _ = p := by rw [card_range]; omega
    have hdist_ge : ∀ ℓ ∈ Ico (gap + 2) (p + 1), (byDist ℓ).card ≤ Qcap (z - ℓ) w 2 := by
      intro ℓ hℓ
      have hℓm := mem_Ico.mp hℓ
      apply card_le_Qcap_of_forbid_dist (D := 2) (by omega) (by omega) (filter_subset _ _)
      intro x hx y hy hxy ⟨h2, hltw⟩
      obtain ⟨_, h1x, h2x, hadjx⟩ := mem_filter.mp hx
      obtain ⟨hy_r, h1y, h2y, hadjy⟩ := mem_filter.mp hy
      have hy_lt := mem_range.mp hy_r
      have hadjy' : G.Adj (P[x + (y - x)]'(by omega)) (P[x + (y - x) + ℓ]'(by omega)) := by
        convert hadjy using 2 <;> omega
      exact hno_chord_cross ℓ x (y - x) hℓm.1 h2 (by omega) (by omega) hadjx hadjy'
    have hsum_le : ∑ ℓ ∈ Ico (gap + 2) (p + 1), (byDist ℓ).card ≤ diagSum (g.RVal - 1) w := by
      rw [← sum_Qcap_two_eq_diagSum (g.RVal - 1) hw_ge2]
      calc ∑ ℓ ∈ Ico (gap + 2) (p + 1), (byDist ℓ).card
          ≤ ∑ ℓ ∈ Ico (gap + 2) (p + 1), Qcap (z - ℓ) w 2 := sum_le_sum hdist_ge
        _ = ∑ i ∈ range (g.RVal - 1), Qcap (i + 1) w 2 := by
            refine sum_bij (fun ℓ _ => p - ℓ) ?_ ?_ ?_ ?_
            · intro ℓ hℓ; have := mem_Ico.mp hℓ; exact mem_range.mpr (by omega)
            · intro a ha b hb h; have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega
            · intro i hi; have := mem_range.mp hi
              exact ⟨p - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro ℓ hℓ; have := mem_Ico.mp hℓ; congr 1; omega
    dsimp only [w] at hsum_le
    omega
  -- **(6) Unreserved exterior `X \ P.toFinset`:**
  have hExt_bound : crossEdges G (g.X \ P.toFinset) P.toFinset ≤
      (S.card - g.sVal - z) * Qcap z (gap + 3) (if t = 1 then 3 else 2) := by
    have hcard_ext : (g.X \ P.toFinset).card = S.card - g.sVal - z := by
      have hPsubX : P.toFinset ⊆ g.X := fun v hv => hPsub v (List.mem_toFinset.mp hv)
      rw [card_sdiff_of_subset hPsubX, hXcard, List.toFinset_card_of_nodup hPp.1, hPlen]
    rw [← hcard_ext]
    apply cut_bound G
    intro w hw
    obtain ⟨hwX, hwNotP⟩ := mem_sdiff.mp hw
    let A := (range z).filter (fun i => ∃ hi : i < P.length, G.Adj w (P[i]'hi))
    have hdeg_eq : deg G P.toFinset w = A.card := by
      rw [deg]
      refine card_bij (fun u _ => P.idxOf u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huP, hadj⟩ := mem_filter.mp hu
        have huL := List.mem_toFinset.mp huP
        have hlt := List.idxOf_lt_length_of_mem huL
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), hlt, ?_⟩
        rwa [List.getElem_idxOf hlt]
      · intro u1 h1 u2 h2 heq
        have h1L := List.mem_toFinset.mp (mem_filter.mp h1).1
        have h2L := List.mem_toFinset.mp (mem_filter.mp h2).1
        have hl1 := List.idxOf_lt_length_of_mem h1L
        have hl2 := List.idxOf_lt_length_of_mem h2L
        rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]; congr 1
      · intro i hi
        obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hi
        exact ⟨P[i]'hlt, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩,
          nodup_idxOf_getElem hPp.1 hlt⟩
    rw [hdeg_eq]
    have hforb : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ (3 ≤ b - a ∧ b - a ≤ gap + 2) := by
      intro a ha b hb hab ⟨h3d, hdub⟩
      obtain ⟨_, ha_lt, hadja⟩ := mem_filter.mp ha
      obtain ⟨_, hb_lt, hadjb⟩ := mem_filter.mp hb
      -- 2-edge detour `P[0..a] ++ [w] ++ P[b..p]` in `X` has length `p - (b - a) + 2`!
      let L1 := Kopylov.sliceFwd P 0 a
      let L2 := Kopylov.sliceFwd P b p
      have hL1p := Kopylov.sliceFwd_isSimplePath (a := 0) (b := a) hPp (by omega) (by omega)
      have hL2p := Kopylov.sliceFwd_isSimplePath (a := b) (b := p) hPp (by omega) (by omega)
      have hL1len : L1.length = a + 1 := Kopylov.sliceFwd_length (a := 0) (b := a) (by omega) (by omega)
      have hL2len : L2.length = p - b + 1 := Kopylov.sliceFwd_length (a := b) (b := p) (by omega) (by omega)
      have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      let Q := L1 ++ w :: L2
      have hwNotL1 : w ∉ L1 := fun hm => hwNotP (List.mem_toFinset.mpr (sliceFwd_subset (a := 0) (b := a) (by omega) (by omega) hm))
      have hwNotL2 : w ∉ L2 := fun hm => hwNotP (List.mem_toFinset.mpr (sliceFwd_subset (a := b) (b := p) (by omega) (by omega) hm))
      have hQnd : Q.Nodup := by
        refine List.nodup_append.mpr ⟨hL1p.1, List.nodup_cons.mpr ⟨hwNotL2, hL2p.1⟩, fun u hu v hv huv => ?_⟩
        subst huv
        rcases List.mem_cons.mp hv with rfl | hv2
        · exact hwNotL1 hu
        · obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hu
          obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp hv2
          rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)] at h1
          rw [Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)] at h2
          have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm); omega
      have hQch : Q.IsChain G.Adj := by
        rw [Kopylov.isChain_iff_get]
        intro i hi; simp only [Q, List.length_append, List.length_cons] at hi
        by_cases h1 : i + 1 < L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact (Kopylov.isChain_iff_get L1).mp hL1p.2 i h1
        · by_cases h2 : i + 1 = L1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : i + 1 - L1.length = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
            have hA : L1[i]'(by omega) = P[a]'ha_lt := by
              dsimp only [L1]; rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)]; congr 1; omega
            rw [hA]; exact hadja.symm
          · by_cases h3' : i = L1.length
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [show i - L1.length = 0 by omega, show i + 1 - L1.length = 1 by omega,
                List.getElem_cons_zero, List.getElem_cons_succ]
              have hB : L2[0]'(by omega) = P[b]'hb_lt := by
                dsimp only [L2]; rw [Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]; congr 1
              rw [hB]; exact hadjb
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              rw [getElem_cons_pos w L2 (by omega) (by simp; omega),
                  getElem_cons_pos w L2 (by omega) (by simp; omega)]
              have := (Kopylov.isChain_iff_get L2).mp hL2p.2 (i - L1.length - 1) (by omega)
              convert this using 2; omega
      have hQne : Q ≠ [] := by intro h; exact hL1ne (List.append_eq_nil_iff.mp h).1
      have hQlen : Q.length = (p - (b - a) + 2) + 1 := by simp only [Q, List.length_append, List.length_cons]; omega
      have hle := hp_min' (p - (b - a) + 2) (by omega) ⟨Q, ⟨hQnd, hQch⟩, fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hPsub v (sliceFwd_subset (a := 0) (b := a) (by omega) (by omega) h1)
        · rcases List.mem_cons.mp h2 with rfl | h3'
          · exact hwX
          · exact hPsub v (sliceFwd_subset (a := b) (b := p) (by omega) (by omega) h3'),
        hQlen, hQne,
        by rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
               Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)]
           simpa [← List.head_eq_getElem_zero hPne] using hPhd,
        by rw [List.getLast_append_of_ne_nil _ (by simp : w :: L2 ≠ []),
               List.getLast_cons hL2ne, List.getLast_eq_getElem,
               Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]
           have : P[b + (L2.length - 1)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
           rw [this, ← List.getLast_eq_getElem hPne]; exact hPtl⟩
      omega
    split_ifs with ht1
    · exact card_le_Qcap_of_forbid_dist (D := 3) (by omega) (by omega) (filter_subset _ _) hforb
    · apply card_le_Qcap_tf (by omega) (filter_subset _ _) _ hforb
      intro a ha b hb hab h1
      obtain ⟨_, ha_lt, hadja⟩ := mem_filter.mp ha
      obtain ⟨_, hb_lt, hadjb⟩ := mem_filter.mp hb
      have hba : b = a + 1 := by omega
      have hadjP : G.Adj (P[a]'ha_lt) (P[b]'hb_lt) := by
        have := (Kopylov.isChain_iff_get P).mp hPp.2 a (by omega)
        convert this using 2
      have hnot3 := g.hno_tri ht1
      apply hnot3
      let f3 : Fin 3 → V := ![w, P[a]'ha_lt, P[b]'hb_lt]
      refine ⟨f3, ⟨?_, ?_, ?_⟩⟩
      · intro u1 u2 hu
        fin_cases u1 <;> fin_cases u2 <;> simp [f3] at hu ⊢ <;>
          first | exact absurd hu hadja.ne | exact absurd hu hadjb.ne
                | exact absurd hu.symm hadja.ne | exact absurd hu.symm hadjb.ne
                | exact absurd hu hadjP.ne | exact absurd hu.symm hadjP.ne
      · intro u; fin_cases u <;> simp [f3, sdiff_subset hwX, sdiff_subset (hPsub _ (List.getElem_mem _))]
      · intro u; fin_cases u
        · exact hadja
        · exact hadjP
        · exact hadjb.symm
  -- **(7) Reserved neighbors `D` ↔ `P.toFinset`:**
  have hRes_bound : crossEdges G g.D P.toFinset ≤ resBound k t j H h p := by
    -- Helper: `(7)` bound for `t > 0`!
    have hW7 : t > 0 → crossEdges G g.D P.toFinset ≤
        (2 * t + j) * z + ∑ f ∈ range h, Qcap z (p + 3 + t + j - (2 * k + 1) + h - f) (p + 3 + t + j - (2 * k + 1)) := by
      intro htpos
      have ht0 : t ≠ 0 := by omega
      have hp_ge : 2 * k + 1 - t - j ≤ p := by simpa [ht0] using hp_range
      let D0 := p + 3 + t + j - (2 * k + 1)
      have hD0_ge3 : 3 ≤ D0 := by omega
      have hdisj_D : Disjoint g.D_init g.Z.dropLast.toFinset :=
        g.hdisj_DZ.mono_right (fun w hw => List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hw)))
      rw [AdjGadget.D, crossEdges_union_left G hdisj_D]
      have h1 : crossEdges G g.D_init P.toFinset ≤ (2 * t + j) * z := by
        have := crossEdges_le_card_mul_card G g.D_init P.toFinset
        rw [g.hD_card, if_neg ht0, List.toFinset_card_of_nodup hPp.1, hPlen] at this
        exact this
      have h2 : crossEdges G g.Z.dropLast.toFinset P.toFinset ≤
          ∑ f ∈ range h, Qcap z (D0 + h - f) D0 := by
        rw [crossEdges_eq_sum_deg]
        -- Bijection `Fin h ↔ g.Z.dropLast.toFinset` via `f ↦ g.Z[f.val]`:
        have hbij : ∑ w ∈ g.Z.dropLast.toFinset, deg G P.toFinset w =
            ∑ f : Fin h, deg G P.toFinset (g.Z[f.val]'(by rw [g.hZ_len]; omega)) := by
          symm
          refine sum_bij (fun (f : Fin h) _ => g.Z[f.val]'(by rw [g.hZ_len]; omega)) ?_ ?_ ?_ ?_
          · intro f _
            rw [List.mem_toFinset, List.mem_iff_getElem]
            exact ⟨f.val, by rw [List.length_dropLast, g.hZ_len]; omega, by rw [List.getElem_dropLast]⟩
          · intro f1 _ f2 _ heq
            exact Fin.ext ((g.hZ_p.1.getElem_inj_iff).mp heq)
          · intro w hw
            obtain ⟨f, hf, hfeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
            rw [List.length_dropLast, g.hZ_len] at hf
            rw [List.getElem_dropLast] at hfeq
            exact ⟨⟨f, by omega⟩, mem_univ _, hfeq⟩
          · intro _ _; rfl
        rw [hbij, ← Fin.sum_univ_eq_sum_range (fun f => Qcap z (D0 + h - f) D0)]
        refine sum_le_sum fun (f : Fin h) _ => ?_
        have hf_lt : f.val < h := f.isLt
        let zf := g.Z[f.val]'(by rw [g.hZ_len]; omega)
        have hzfD : zf ∈ g.D := g.Z_get_mem_D hf_lt
        have hzfNotP : zf ∉ P.toFinset := fun hm =>
          (mem_sdiff.mp (hPsub zf (List.mem_toFinset.mp hm))).2 hzfD
        let A := (range z).filter (fun i => ∃ hi : i < P.length, G.Adj zf (P[i]'hi))
        have hdeg_eq : deg G P.toFinset zf = A.card := by
          rw [deg]
          refine card_bij (fun u _ => P.idxOf u) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huP, hadj⟩ := mem_filter.mp hu
            have hlt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp huP)
            refine mem_filter.mpr ⟨mem_range.mpr (by omega), hlt, ?_⟩
            rwa [List.getElem_idxOf hlt]
          · intro u1 h1 u2 h2 heq
            have hl1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (mem_filter.mp h1).1)
            have hl2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (mem_filter.mp h2).1)
            rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]; congr 1
          · intro i hi
            obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hi
            exact ⟨P[i]'hlt, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩,
              nodup_idxOf_getElem hPp.1 hlt⟩
        rw [hdeg_eq]
        apply card_le_Qcap_of_forbid_dist (D := D0) (by omega) (by omega) (filter_subset _ _)
        intro a ha b hb hab ⟨hD0_le, hD0_ub⟩
        obtain ⟨_, ha_lt, hadja⟩ := mem_filter.mp ha
        obtain ⟨_, hb_lt, hadjb⟩ := mem_filter.mp hb
        let L1 := Kopylov.sliceFwd P 0 a
        let L2 := Kopylov.sliceFwd P b p
        have hL1p := Kopylov.sliceFwd_isSimplePath (a := 0) (b := a) hPp (by omega) (by omega)
        have hL2p := Kopylov.sliceFwd_isSimplePath (a := b) (b := p) hPp (by omega) (by omega)
        have hL1len : L1.length = a + 1 := Kopylov.sliceFwd_length (a := 0) (b := a) (by omega) (by omega)
        have hL2len : L2.length = p - b + 1 := Kopylov.sliceFwd_length (a := b) (b := p) (by omega) (by omega)
        have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        let P' := L1 ++ zf :: L2
        have hzfNotL1 : zf ∉ L1 := fun hm => hzfNotP (List.mem_toFinset.mpr (sliceFwd_subset (a := 0) (b := a) (by omega) (by omega) hm))
        have hzfNotL2 : zf ∉ L2 := fun hm => hzfNotP (List.mem_toFinset.mpr (sliceFwd_subset (a := b) (b := p) (by omega) (by omega) hm))
        have hP'nd : P'.Nodup := by
          refine List.nodup_append.mpr ⟨hL1p.1, List.nodup_cons.mpr ⟨hzfNotL2, hL2p.1⟩, fun u hu v hv huv => ?_⟩
          subst huv
          rcases List.mem_cons.mp hv with rfl | hv2
          · exact hzfNotL1 hu
          · obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hu
            obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp hv2
            rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)] at h1
            rw [Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)] at h2
            have := (hPp.1.getElem_inj_iff).mp (h1.trans h2.symm); omega
        have hP'ch : P'.IsChain G.Adj := by
          rw [Kopylov.isChain_iff_get]
          intro i hi; simp only [P', List.length_append, List.length_cons] at hi
          by_cases h1 : i + 1 < L1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact (Kopylov.isChain_iff_get L1).mp hL1p.2 i h1
          · by_cases h2 : i + 1 = L1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : i + 1 - L1.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              have hA : L1[i]'(by omega) = P[a]'ha_lt := by
                dsimp only [L1]; rw [Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)]; congr 1; omega
              rw [hA]; exact hadja.symm
            · by_cases h3' : i = L1.length
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                simp only [show i - L1.length = 0 by omega, show i + 1 - L1.length = 1 by omega,
                  List.getElem_cons_zero, List.getElem_cons_succ]
                have hB : L2[0]'(by omega) = P[b]'hb_lt := by
                  dsimp only [L2]; rw [Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]; congr 1
                rw [hB]; exact hadjb
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                rw [getElem_cons_pos zf L2 (by omega) (by simp; omega),
                    getElem_cons_pos zf L2 (by omega) (by simp; omega)]
                have := (Kopylov.isChain_iff_get L2).mp hL2p.2 (i - L1.length - 1) (by omega)
                convert this using 2; omega
        have hP'ne : P' ≠ [] := by intro h; exact hL1ne (List.append_eq_nil_iff.mp h).1
        have hP'len : P'.length = (p - (b - a) + 2) + 1 := by simp only [P', List.length_append, List.length_cons]; omega
        have hP'sub : ∀ w ∈ P', w ∈ S \ (g.D_init ∪ g.Z.dropLast.toFinset) ∨ w = g.Z[f.val]'(by rw [g.hZ_len]; omega) := by
          intro w hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact .inl (hPsub w (sliceFwd_subset (a := 0) (b := a) (by omega) (by omega) h1))
          · rcases List.mem_cons.mp h2 with rfl | h3'
            · exact .inr rfl
            · exact .inl (hPsub w (sliceFwd_subset (a := b) (b := p) (by omega) (by omega) h3'))
        have hP'hd : P'.head hP'ne = g.x := by
          rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
              Kopylov.sliceFwd_getElem (a := 0) (b := a) (by omega) (by omega)]
          simpa [← List.head_eq_getElem_zero hPne] using hPhd
        have hP'tl : P'.getLast hP'ne = g.b := by
          rw [List.getLast_append_of_ne_nil _ (by simp : zf :: L2 ≠ []),
              List.getLast_cons hL2ne, List.getLast_eq_getElem,
              Kopylov.sliceFwd_getElem (a := b) (b := p) (by omega) (by omega)]
          have : P[b + (L2.length - 1)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
          rw [this, ← List.getLast_eq_getElem hPne]; exact hPtl
        exact g.hno_detour htpos f.val hf_lt P' (p - (b - a) + 2) ⟨hP'nd, hP'ch⟩ hP'sub hP'len hP'ne hP'hd hP'tl
          ⟨by omega, by omega, by omega⟩
      dsimp only [D0] at h2; omega
    unfold resBound
    split_ifs with ht0 ht1
    · rw [crossEdges_comm]
      have hle := cut_bound G (A := P.toFinset) (B := g.D) (k := H / 2 + 1)
        (fun w hw => (g.hres_extra w (hPsub w (List.mem_toFinset.mp hw))).2 ht0)
      rwa [List.toFinset_card_of_nodup hPp.1, hPlen] at hle
    · exact hW7 (by omega)
    · refine le_min (hW7 (by omega)) ?_
      rw [crossEdges_comm]
      have hle := cut_bound G (A := P.toFinset) (B := g.D) (k := h / 2 + 3)
        (fun w hw => (g.hres_extra w (hPsub w (List.mem_toFinset.mp hw))).1 (by omega))
      rwa [List.toFinset_card_of_nodup hPp.1, hPlen] at hle
  -- **(8) Combine all 4 edge sets:**
  have hPsubX : P.toFinset ⊆ g.X := fun w hw => hPsub w (List.mem_toFinset.mp hw)
  have hPsubS : P.toFinset ⊆ S := hPsubX.trans sdiff_subset
  have hPcard : P.toFinset.card = z := by rw [List.toFinset_card_of_nodup hPp.1, hPlen]
  have hSsplit := split_sub G hPsubS
  have hSdiff_eq : S \ P.toFinset = (g.X \ P.toFinset) ∪ g.D := by
    ext w; simp only [AdjGadget.X, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hwS, hwP⟩
      by_cases hwD : w ∈ g.D
      · exact .inr hwD
      · exact .inl ⟨⟨hwS, hwD⟩, hwP⟩
    · rintro (⟨⟨hwS, _⟩, hwP⟩ | hwD)
      · exact ⟨hwS, hwP⟩
      · exact ⟨g.D_sub_S hwD, fun hm => (mem_sdiff.mp (hPsubX hm)).2 hwD⟩
  have hdisj_XD : Disjoint (g.X \ P.toFinset) g.D := disjoint_sdiff_self_left.mono_left sdiff_subset
  rw [hSdiff_eq, crossEdges_union_left G hdisj_XD] at hSsplit
  have hSdiff_ssub : S \ P.toFinset ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq => ?_⟩
    have hxP : g.x ∈ P.toFinset := List.mem_toFinset.mpr (hPhd ▸ List.head_mem hPne)
    have : g.x ∈ S \ P.toFinset := heq.symm ▸ g.hx_mem
    exact (mem_sdiff.mp this).2 hxP
  have hM_rest : edges G (S \ P.toFinset) ≤ M (S.card - z) := by
    have h1 := hM (S \ P.toFinset) hSdiff_ssub (hGood.mono sdiff_subset)
    rwa [card_sdiff_of_subset hPsubS, hPcard] at h1
  have hp_lt' : p < S.card - g.sVal := by rw [← hXcard]; exact mem_range.mp hp_lt
  refine ⟨p, hp_range, by omega, ?_⟩
  rw [← hSdiff_eq] at hSsplit
  dsimp only [z, gap] at hE_bound hExt_bound hM_rest
  omega

end ShortestPath

/-! ## 4. Padded Separators `(9)` (§4.6) -/

section PaddedSeparators
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Move vertices from a finite set `R` into `T` until `T` reaches size `u`. -/
private lemma pad_finset {T R : Finset V} (_hdisj : Disjoint T R) {u : ℕ}
    (hle : T.card ≤ u) (hub : u ≤ T.card + R.card) :
    ∃ P : Finset V, P ⊆ R ∧ T.card + P.card = u := by
  obtain ⟨P, hPR, hPcard⟩ := exists_subset_card_eq (show u - T.card ≤ R.card by omega)
  exact ⟨P, hPR, by omega⟩

/-- **Non-3-Connected Branch (§4.6):**
If `X = S \ D` is NOT 3-connected and `u + 2 ≤ n` (`u = S_pad + 2 = 2t + j + H + 3`),
then there exists `a` in `[max 1 (d + 1 - u), (n - u) / 2]` with a partition `S = T ∪ A ∪ B`
(`|T| = u`, `|A| = a`, `D ⊆ T`, no `A–B` edges), giving BOTH `(9)` with `M` AND the `f_k` variant
used in §4.9. -/
theorem gadget_not_threeOn_split {S : Finset V} {k t j H h y d : ℕ}
    (g : AdjGadget G S k t j H h y)
    (hdeg : ∀ v ∈ S, d ≤ deg G S v)
    (hn3 : ¬ ThreeOn G g.X)
    (hX4 : 4 ≤ S.card - g.sVal)
    (hnu : (2 * t + j + H + 3) + 2 ≤ S.card) :
    let u := 2 * t + j + H + 3
    let J := (2 * t + j + H + 1) - 3 + H / 2
    ∃ A B T : Finset V,
      A ⊆ S ∧ B ⊆ S ∧ T ⊆ S ∧
      Disjoint T A ∧ Disjoint T B ∧ Disjoint A B ∧ T ∪ A ∪ B = S ∧
      T.card = u ∧ 1 ≤ A.card ∧ A.card ≤ B.card ∧
      max 1 (d + 1 - u) ≤ A.card ∧ A.card ≤ (S.card - u) / 2 ∧
      J ≤ edges G T ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      edges G S + edges G T = edges G (B ∪ T) + edges G (A ∪ T) ∧
      edges G S ≤ edges G (B ∪ T) + (A.card * (A.card - 1) / 2 + A.card * u) := by
  intro u J
  have hXcard : g.X.card = S.card - g.sVal := g.X_card
  obtain ⟨K, A0, B0, hKX, hA0X, hB0X, hKle, hA0ne, hB0ne, hKA0, hKB0, hA0B0, hKAB0, hno_AB0⟩ :=
    not_threeOn_cut2 (by omega : 4 ≤ g.X.card) hn3
  let T0 := g.D ∪ K
  have hdisj_DK : Disjoint g.D K := disjoint_sdiff_self_right.mono_right hKX
  have hs_le : g.sVal ≤ 2 * t + j + H + 1 := by
    unfold AdjGadget.sVal; have := g.hh_val; split_ifs at this ⊢ <;> omega
  have hT0_le : T0.card ≤ u := by
    rw [card_union_of_disjoint hdisj_DK, g.D_card]; omega
  obtain ⟨a0, ha0⟩ := hA0ne
  obtain ⟨b0, hb0⟩ := hB0ne
  let R := A0.erase a0 ∪ B0.erase b0
  have hdisj_T0R : Disjoint T0 R := by
    rw [Finset.disjoint_left]; intro w hwT0 hwR
    have hwX : w ∈ g.X := by
      rcases mem_union.mp hwR with h1 | h2
      · exact hA0X (mem_of_mem_erase h1)
      · exact hB0X (mem_of_mem_erase h2)
    rcases mem_union.mp hwT0 with hwD | hwK
    · exact (mem_sdiff.mp hwX).2 hwD
    · rcases mem_union.mp hwR with h1 | h2
      · exact Finset.disjoint_left.mp hKA0 hwK (mem_of_mem_erase h1)
      · exact Finset.disjoint_left.mp hKB0 hwK (mem_of_mem_erase h2)
  have hS_eq0 : T0 ∪ A0 ∪ B0 = S := by
    calc T0 ∪ A0 ∪ B0 = g.D ∪ (K ∪ A0 ∪ B0) := by simp [T0, union_assoc]
      _ = g.D ∪ g.X := by rw [hKAB0]
      _ = S := union_sdiff_of_subset g.D_sub_S
  have hT0R_card : T0.card + R.card = S.card - 2 := by
    have hdisj_T0A0 : Disjoint T0 A0 :=
      disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_right hA0X, hKA0⟩
    have hdisj_T0B0 : Disjoint T0 B0 :=
      disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_right hB0X, hKB0⟩
    have hScard : T0.card + A0.card + B0.card = S.card := by
      rw [← hS_eq0, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_T0B0, hA0B0⟩),
          card_union_of_disjoint hdisj_T0A0]
    have hRdisj : Disjoint (A0.erase a0) (B0.erase b0) :=
      hA0B0.mono (erase_subset _ _) (erase_subset _ _)
    rw [card_union_of_disjoint hRdisj, card_erase_of_mem ha0, card_erase_of_mem hb0]
    have := card_pos.mpr ⟨a0, ha0⟩; have := card_pos.mpr ⟨b0, hb0⟩; omega
  obtain ⟨P, hPR, hPcard⟩ := pad_finset hdisj_T0R hT0_le (by omega)
  let T := T0 ∪ P
  let A1 := A0 \ P
  let B1 := B0 \ P
  have hTcard : T.card = u := by
    rw [card_union_of_disjoint (hdisj_T0R.mono_right hPR)]; exact hPcard
  have ha0_in : a0 ∈ A1 := mem_sdiff.mpr ⟨ha0, fun hm => by
    rcases mem_union.mp (hPR hm) with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · exact Finset.disjoint_left.mp hA0B0 ha0 (mem_of_mem_erase h2)⟩
  have hb0_in : b0 ∈ B1 := mem_sdiff.mpr ⟨hb0, fun hm => by
    rcases mem_union.mp (hPR hm) with h1 | h2
    · exact Finset.disjoint_left.mp hA0B0 (mem_of_mem_erase h1) hb0
    · exact (mem_erase.mp h2).1 rfl⟩
  have hdisj_TA1 : Disjoint T A1 := disjoint_union_left.mpr
    ⟨(disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_right hA0X, hKA0⟩).mono_right sdiff_subset,
     disjoint_sdiff_self_right⟩
  have hdisj_TB1 : Disjoint T B1 := disjoint_union_left.mpr
    ⟨(disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_right hB0X, hKB0⟩).mono_right sdiff_subset,
     disjoint_sdiff_self_right⟩
  have hdisj_A1B1 : Disjoint A1 B1 := hA0B0.mono sdiff_subset sdiff_subset
  have hT_sub : T ⊆ S := by
    refine union_subset (union_subset g.D_sub_S (hKX.trans sdiff_subset)) ?_
    exact hPR.trans (union_subset ((erase_subset _ _).trans (hA0X.trans sdiff_subset))
      ((erase_subset _ _).trans (hB0X.trans sdiff_subset)))
  have hA1_sub : A1 ⊆ S := sdiff_subset.trans (hA0X.trans sdiff_subset)
  have hB1_sub : B1 ⊆ S := sdiff_subset.trans (hB0X.trans sdiff_subset)
  have hunion1 : T ∪ A1 ∪ B1 = S := by
    ext w; constructor
    · intro hw; rcases mem_union.mp hw with h1 | h2
      · rcases mem_union.mp h1 with hT | hA; exact hT_sub hT; exact hA1_sub hA
      · exact hB1_sub h2
    · intro hw
      have hw0 : w ∈ T0 ∪ A0 ∪ B0 := hS_eq0.symm ▸ hw
      by_cases hwP : w ∈ P
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hwP))
      · rcases mem_union.mp hw0 with h1 | hB
        · rcases mem_union.mp h1 with hT0 | hA
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hT0))
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hA, hwP⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hB, hwP⟩)
  have hno1 : ∀ a ∈ A1, ∀ b ∈ B1, ¬ G.Adj a b := fun a ha b hb =>
    hno_AB0 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have hJT : J ≤ edges G T := g.hD_edges.trans (edges_mono G (subset_union_left.trans subset_union_left))
  -- Helper to assemble conclusion given `(A, B)` with `|A| ≤ |B|`:
  have hfinish : ∀ (A B : Finset V),
      A ⊆ S → B ⊆ S → Disjoint T A → Disjoint T B → Disjoint A B → T ∪ A ∪ B = S →
      1 ≤ A.card → A.card ≤ B.card → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      ∃ A' B' T' : Finset V,
        A' ⊆ S ∧ B' ⊆ S ∧ T' ⊆ S ∧
        Disjoint T' A' ∧ Disjoint T' B' ∧ Disjoint A' B' ∧ T' ∪ A' ∪ B' = S ∧
        T'.card = u ∧ 1 ≤ A'.card ∧ A'.card ≤ B'.card ∧
        max 1 (d + 1 - u) ≤ A'.card ∧ A'.card ≤ (S.card - u) / 2 ∧
        J ≤ edges G T' ∧
        (∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj a b) ∧
        edges G S + edges G T' = edges G (B' ∪ T') + edges G (A' ∪ T') ∧
        edges G S ≤ edges G (B' ∪ T') + (A'.card * (A'.card - 1) / 2 + A'.card * u) := by
    intro A B hAS hBS hTA hTB hAB hTAB hA1 hABle hno
    have hsum_card : T.card + A.card + B.card = S.card := by
      rw [← hTAB, card_union_of_disjoint (disjoint_union_left.mpr ⟨hTB, hAB⟩),
          card_union_of_disjoint hTA]
    have ha_lb : d + 1 - u ≤ A.card := by
      obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
      have hdv := hdeg v (hAS hvA)
      have hsub_nbr : S.filter (G.Adj v) ⊆ A.erase v ∪ T := by
        intro w hw
        obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
        have hw0 : w ∈ T ∪ A ∪ B := hTAB.symm ▸ hwS
        rcases mem_union.mp hw0 with h1 | hB
        · rcases mem_union.mp h1 with hT | hA
          · exact mem_union_right _ hT
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hA⟩)
        · exact absurd hadj (hno v hvA w hB)
      have hle := (card_le_card hsub_nbr).trans (card_union_le _ _)
      rw [card_erase_of_mem hvA, hTcard] at hle
      change deg G S v ≤ A.card - 1 + u at hle
      omega
    have hS_decomp : edges G S = edges G (B ∪ T) + edges G A + crossEdges G A T := by
      have h1 : S = (B ∪ T) ∪ A := by rw [← hTAB]; ext w; simp only [mem_union]; tauto
      have hd1 : Disjoint (B ∪ T) A := disjoint_union_left.mpr ⟨hAB.symm, hTA⟩
      rw [h1, split_edges G hd1, crossEdges_comm, crossEdges_union_right G hTB.symm,
          cut_zero G hno, zero_add]
    have hAT_decomp : edges G (A ∪ T) = edges G A + edges G T + crossEdges G A T :=
      split_edges G hTA.symm
    have hcomp : edges G A ≤ A.card * (A.card - 1) / 2 := by
      have := complete_bound G A; omega
    have hcross : crossEdges G A T ≤ A.card * u := by
      rw [← hTcard]; exact crossEdges_le_card_mul_card G A T
    exact ⟨A, B, T, hAS, hBS, hT_sub, hTA, hTB, hAB, hTAB, hTcard, hA1, hABle,
      max_le hA1 ha_lb, by omega, hJT, hno, by omega, by omega⟩
  by_cases hle : A1.card ≤ B1.card
  · exact hfinish A1 B1 hA1_sub hB1_sub hdisj_TA1 hdisj_TB1 hdisj_A1B1 hunion1
      (card_pos.mpr ⟨a0, ha0_in⟩) hle hno1
  · exact hfinish B1 A1 hB1_sub hA1_sub hdisj_TB1 hdisj_TA1 hdisj_A1B1.symm
      (by rw [← hunion1]; ext w; simp only [mem_union]; tauto)
      (card_pos.mpr ⟨b0, hb0_in⟩) (by omega) (fun b hb a ha hadj => hno1 a ha b hb hadj.symm)

/-- **(9) with induction bound `M` (for finite policy §4.10):** -/
theorem gadget_not_threeOn_bound {S : Finset V} {k t j H h y d : ℕ}
    (g : AdjGadget G S k t j H h y)
    (hGood : Good G S k)
    (hdeg : ∀ v ∈ S, d ≤ deg G S v)
    (hn3 : ¬ ThreeOn G g.X)
    (hX4 : 4 ≤ S.card - g.sVal)
    (hnu : (2 * t + j + H + 3) + 2 ≤ S.card)
    {M : ℕ → ℕ}
    (hM : ∀ T : Finset V, T ⊂ S → Good G T k → edges G T ≤ M T.card) :
    let u := 2 * t + j + H + 3
    let J := (2 * t + j + H + 1) - 3 + H / 2
    ∃ a : ℕ, max 1 (d + 1 - u) ≤ a ∧ a ≤ (S.card - u) / 2 ∧
      edges G S ≤ M (S.card - a) + min (M (a + u) - J) (a * (a - 1) / 2 + a * u) := by
  intro u J
  obtain ⟨A, B, T, hAS, hBS, hTS, hTA, hTB, hAB, hTAB, hTcard, hA1, hABle, ha_lb, ha_ub,
    hJT, _, hsumE, hdirect⟩ := gadget_not_threeOn_split g hdeg hn3 hX4 hnu
  have hsum_card : T.card + A.card + B.card = S.card := by
    rw [← hTAB, card_union_of_disjoint (disjoint_union_left.mpr ⟨hTB, hAB⟩), card_union_of_disjoint hTA]
  have hBT_card : (B ∪ T).card = S.card - A.card := by
    rw [card_union_of_disjoint hTB.symm]; omega
  have hAT_card : (A ∪ T).card = A.card + u := by
    rw [card_union_of_disjoint hTA.symm, hTcard]
  have hBT_ssub : B ∪ T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hBS hTS, fun heq => ?_⟩
    have := congrArg Finset.card heq; omega
  have hAT_ssub : A ∪ T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hAS hTS, fun heq => ?_⟩
    have := congrArg Finset.card heq; omega
  have hMBT : edges G (B ∪ T) ≤ M (S.card - A.card) := by
    rw [← hBT_card]; exact hM (B ∪ T) hBT_ssub (hGood.mono (union_subset hBS hTS))
  have hMAT : edges G (A ∪ T) ≤ M (A.card + u) := by
    rw [← hAT_card]; exact hM (A ∪ T) hAT_ssub (hGood.mono (union_subset hAS hTS))
  refine ⟨A.card, ha_lb, ha_ub, ?_⟩
  have hb1 : edges G S ≤ M (S.card - A.card) + (M (A.card + u) - J) := by omega
  have hb2 : edges G S ≤ M (S.card - A.card) + (A.card * (A.card - 1) / 2 + A.card * u) := by
    change edges G S ≤ edges G (B ∪ T) + (A.card * (A.card - 1) / 2 + A.card * u) at hdirect
    omega
  omega

/-- **(9) with Füredi–Gunderson on smaller child (for symbolic ray §4.9):** -/
theorem gadget_not_threeOn_fg_bound {S : Finset V} {k t j H h y d : ℕ}
    (hk : 2 ≤ k)
    (g : AdjGadget G S k t j H h y)
    (hGood : Good G S k)
    (hdeg : ∀ v ∈ S, d ≤ deg G S v)
    (hn3 : ¬ ThreeOn G g.X)
    (hX4 : 4 ≤ S.card - g.sVal)
    (hnu : (2 * t + j + H + 3) + 2 ≤ S.card)
    {M : ℕ → ℕ}
    (hM : ∀ T : Finset V, T ⊂ S → Good G T k → edges G T ≤ M T.card) :
    let u := 2 * t + j + H + 3
    ∃ a : ℕ, max 1 (d + 1 - u) ≤ a ∧ a ≤ (S.card - u) / 2 ∧
      edges G S ≤ M (S.card - a) + min (fg k (a + u)) (a * (a - 1) / 2 + a * u) := by
  intro u
  obtain ⟨A, B, T, hAS, hBS, hTS, hTA, hTB, hAB, hTAB, hTcard, hA1, hABle, ha_lb, ha_ub,
    _, _, hsumE, hdirect⟩ := gadget_not_threeOn_split g hdeg hn3 hX4 hnu
  have hsum_card : T.card + A.card + B.card = S.card := by
    rw [← hTAB, card_union_of_disjoint (disjoint_union_left.mpr ⟨hTB, hAB⟩), card_union_of_disjoint hTA]
  have hBT_card : (B ∪ T).card = S.card - A.card := by
    rw [card_union_of_disjoint hTB.symm]; omega
  have hAT_card : (A ∪ T).card = A.card + u := by
    rw [card_union_of_disjoint hTA.symm, hTcard]
  have hBT_ssub : B ∪ T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hBS hTS, fun heq => ?_⟩
    have := congrArg Finset.card heq; omega
  have hMBT : edges G (B ∪ T) ≤ M (S.card - A.card) := by
    rw [← hBT_card]; exact hM (B ∪ T) hBT_ssub (hGood.mono (union_subset hBS hTS))
  have hFG : edges G (A ∪ T) ≤ fg k (A.card + u) := by
    rw [← hAT_card]
    exact furedi_gunderson_odd hk (fun hc => hGood.1 (hc.mono (union_subset hAS hTS)))
  refine ⟨A.card, ha_lb, ha_ub, ?_⟩
  have hb1 : edges G S ≤ M (S.card - A.card) + fg k (A.card + u) := by omega
  have hb2 : edges G S ≤ M (S.card - A.card) + (A.card * (A.card - 1) / 2 + A.card * u) := by
    change edges G S ≤ edges G (B ∪ T) + (A.card * (A.card - 1) / 2 + A.card * u) at hdirect
    omega
  omega

end PaddedSeparators

end OddTail556
