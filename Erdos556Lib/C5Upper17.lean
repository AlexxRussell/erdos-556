module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C5Stability
public import Erdos556Lib.C5ExBounds
public import Erdos556Lib.C5ArithCert

@[expose] public section

/-!
# Upper Bound `R_3(C_5) ≤ 17` and Exact Value `R_3(C_5) = 17`

Connects `C5Stability` (`α(c) ≤ 7` and `e(9-set) ≥ 3`), `C5ExBounds` (`ex(n, C_5)` and
`P_4`-free structure), and `C5ArithCert` (`c5_arith_master`) to prove:
- `c5_free_edge_le_45` (`e(G) ≤ 45` on `Fin 17`)
- `r3_c5_upper_bound_17` (`R_3(C_5) ≤ 17`)
- `r3_c5_eq_17` (`multicolourRamsey (cycleGraph 5) 3 = 17`)
- `referee_raw_r3_c5_upper`, `referee_raw_r3_c5_lower`
-/

open SimpleGraph Finset

namespace R3OddSmall

/-! ## 1. Reusable Elementary Graph Helpers -/

lemma exC5_eq_exC5Val (n : ℕ) : exC5 n = exC5Val n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | n + 6 => rfl

lemma ex_c5_le' {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G)) (S : Finset V) (hS : S.card ≤ 10) :
    edgeCount G S ≤ exC5 S.card := by
  rw [exC5_eq_exC5Val]
  exact ex_c5_le G hc5 S.card hS S rfl

lemma no_k5_of_c5_free {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {B : Finset V} (hB5 : 5 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra hall
  push Not at hall
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_four_of_card_ge_four (by omega : 4 ≤ B.card)
  have h5pos : 0 < (B \ {a, b, c, d}).card := by
    rw [Finset.card_sdiff_of_subset (subset_four_of_mem ha hb hc hd),
        card_four_of_ne hab hac had hbc hbd hcd]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp h5pos
  obtain ⟨heB, hen⟩ := Finset.mem_sdiff.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hen
  have hnd : [a, b, c, d, e].Nodup := nodup5 hab hac had (Ne.symm hen.1)
    hbc hbd (Ne.symm hen.2.1) hcd (Ne.symm hen.2.2.1) (Ne.symm hen.2.2.2)
  exact hc5 (has_c5_of_nodup a b c d e hnd
    (hall a ha b hb hab) (hall b hb c hc hbc) (hall c hc d hd hcd)
    (hall d hd e heB (Ne.symm hen.2.2.2)) (hall e heB a ha hen.1))

lemma clique_of_edgeCount_eq_choose2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (heq : edgeCount G B = B.card * (B.card - 1) / 2) :
    IsClique G B := by
  have hord : orderedEdgesIn G B = B.card * (B.card - 1) := by
    rw [← two_mul_edgeCount, heq, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)]
  have hsub : (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) ⊆ B.offDiag := fun ⟨u, v⟩ hp => by
    obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact Finset.mem_offDiag.mpr ⟨hu, hv, hadj.ne⟩
  have heqS : (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) = B.offDiag :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.offDiag_card, ← Nat.mul_sub_one]; exact hord.ge)
  intro u hu v hv huv
  have hm : (u, v) ∈ (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) :=
    heqS.symm ▸ Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
  exact (Finset.mem_filter.mp hm).2

lemma non_adj_of_edgeCount_lt_choose2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (_h2 : 2 ≤ B.card) (hlt : edgeCount G B < B.card * (B.card - 1) / 2) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra hall
  push Not at hall
  have hsub : B.offDiag ⊆ (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) := fun ⟨u, v⟩ hp => by
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hall u hu v hv huv⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hle
  have := two_mul_edgeCount G B; unfold orderedEdgesIn at this
  omega

lemma indep_sub_one_of_edgeCount_le1 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (h1 : 1 ≤ B.card) (he : edgeCount G B ≤ 1) :
    ∃ I ⊆ B, I.card = B.card - 1 ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
  obtain ⟨x, hx, hzero⟩ : ∃ x ∈ B, edgeCount G (B.erase x) = 0 := by
    by_cases he0 : edgeCount G B = 0
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
      exact ⟨x, hx, Nat.eq_zero_of_le_zero ((edgeCount_mono G (Finset.erase_subset x B)).trans he0.le)⟩
    have hpos : 0 < orderedEdgesIn G B := by rw [← two_mul_edgeCount]; omega
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxyP, gxy⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hxB, hyB⟩ := Finset.mem_product.mp hxyP
    have hd : 0 < degIn G B x := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, gxy⟩⟩
    refine ⟨x, hxB, ?_⟩
    rw [edgeCount_erase G (u := x) hxB] at he
    omega
  refine ⟨B.erase x, Finset.erase_subset _ _, Finset.card_erase_of_mem hx, fun u hu v hv huv => ?_⟩
  have hpos : 0 < orderedEdgesIn G (B.erase x) := Finset.card_pos.mpr ⟨(u, v),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩
  rw [← two_mul_edgeCount, hzero] at hpos
  exact (lt_irrefl 0) hpos

/-- Bundled `α ≤ 7` and `e(9-set) ≥ 3` bounds for any disjoint `A, B` with `A` indep and NO edges `A-B`. -/
lemma indep_no_cross_suite {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 7)
    (h9 : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (1 ≤ B.card → A.card + 1 ≤ 7) ∧
    (5 ≤ B.card → A.card + 2 ≤ 7) ∧
    (A.card + B.card ≥ 9 → 3 ≤ edgeCount G B) ∧
    (edgeCount G B = 0 → A.card + B.card ≤ 7) ∧
    (2 ≤ B.card → edgeCount G B < B.card * (B.card - 1) / 2 → A.card + 2 ≤ 7) ∧
    (3 ≤ B.card → edgeCount G B ≤ 1 → A.card + (B.card - 1) ≤ 7) := by
  have hadd : ∀ I : Finset V, I ⊆ B → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → A.card + I.card ≤ 7 := by
    intro I hIB hIind
    have hdisj' : Disjoint A I := Finset.disjoint_of_subset_right hIB hdisj
    have hcard := Finset.card_union_of_disjoint hdisj'
    have hle := halpha (A ∪ I) fun u hu v hv guv => by
      rcases Finset.mem_union.mp hu with huA | huI <;> rcases Finset.mem_union.mp hv with hvA | hvI
      · exact hA_ind u huA v hvA guv
      · exact hno u huA v (hIB hvI) guv
      · exact hno v hvA u (hIB huI) guv.symm
      · exact hIind u huI v hvI guv
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have := hadd {b} (Finset.singleton_subset_iff.mpr hb) (fun u hu v hv guv => by
      simp only [Finset.mem_singleton] at hu hv; rw [hu, hv] at guv; exact G.loopless.irrefl b guv)
    simp at this; exact this
  · intro h5
    obtain ⟨x, hx, y, hy, hxy, hna⟩ := no_k5_of_c5_free hc5 h5
    have := hadd {x, y} (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
      (fun u hu v hv guv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.loopless.irrefl _ guv
        · exact hna guv
        · exact hna guv.symm
        · exact G.loopless.irrefl _ guv)
    rw [Finset.card_pair hxy] at this; exact this
  · intro hge9
    have hun_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    obtain ⟨S, hSAB, hS9⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ (A ∪ B).card)
    have h3 := h9 S hS9
    have he_le : edgeCount G S ≤ edgeCount G B := by
      have hm := edgeCount_mono G hSAB
      have hu := edgeCount_union_disjoint G hdisj
      rw [edgeCount_indep_eq_zero G hA_ind, crossEdges_eq_zero G hno] at hu
      omega
    omega
  · intro he0
    refine hadd B Subset.rfl fun u hu v hv guv => ?_
    have hpos : 0 < orderedEdgesIn G B := Finset.card_pos.mpr ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, guv⟩⟩
    have := two_mul_edgeCount G B; omega
  · intro h2 hlt
    obtain ⟨x, hx, y, hy, hxy, hna⟩ := non_adj_of_edgeCount_lt_choose2 G h2 hlt
    have := hadd {x, y} (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
      (fun u hu v hv guv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.loopless.irrefl _ guv
        · exact hna guv
        · exact hna guv.symm
        · exact G.loopless.irrefl _ guv)
    rw [Finset.card_pair hxy] at this; exact this
  · intro h3 he1
    obtain ⟨I, hIB, hIcard, hIind⟩ := indep_sub_one_of_edgeCount_le1 G (by omega) he1
    have := hadd I hIB hIind
    omega

/-- No-matching star/fan bound from a witnessed edge `a0 - b0`: if no edge from `A \ {a0}` can form
a size-2 matching with any edge from `a0`, then `crossEdges G A B ≤ max (min A.card cap) B.card`! -/
lemma cross_no_matching_witness {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {a0 b0 : V} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (ga0b0 : G.Adj a0 b0)
    (hnom : ∀ a ∈ A, a ≠ a0 → ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → G.Adj a0 b1 → ¬ G.Adj a b2)
    {cap : ℕ} (hcap : degIn G A b0 ≤ cap) :
    crossEdges G A B ≤ max (min A.card cap) B.card := by
  by_cases h2 : ∃ b1 ∈ B, b1 ≠ b0 ∧ G.Adj a0 b1
  · obtain ⟨b1, hb1B, hb10, ga0b1⟩ := h2
    -- Every a ∈ A \ {a0} has degIn G B a = 0!
    have hzero : ∀ a ∈ A, a ≠ a0 → degIn G B a = 0 := by
      intro a ha hne
      unfold degIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb gab
      by_cases hbb0 : b = b0
      · subst b; exact hnom a ha hne b1 hb1B b0 hb0 hb10 ga0b1 gab
      · exact hnom a ha hne b0 hb0 b hb (Ne.symm hbb0) ga0b0 gab
    rw [crossEdges_eq_sum_deg, Finset.sum_eq_single a0]
    · exact (degIn_le_card G B a0).trans (le_max_right _ _)
    · intro a ha hne; exact hzero a ha hne
    · intro h; exact absurd ha0 h
  · push Not at h2
    -- Every b ∈ B \ {b0} has degIn G A b = 0!
    have hzero : ∀ b ∈ B, b ≠ b0 → degIn G A b = 0 := by
      intro b hb hne
      unfold degIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha gba
      by_cases haa0 : a = a0
      · subst haa0; exact h2 b hb hne gba.symm
      · exact hnom a ha haa0 b0 hb0 b hb (Ne.symm hne) ga0b0 gba.symm
    rw [crossEdges_comm, crossEdges_eq_sum_deg, Finset.sum_eq_single b0]
    · exact (le_min (degIn_le_card G A b0) hcap).trans (le_max_left _ _)
    · intro b hb hne; exact hzero b hb hne
    · intro h; exact absurd hb0 h

lemma cross_no_matching_all {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}
    (hnom : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → G.Adj a1 b1 → ¬ G.Adj a2 b2)
    {cap : ℕ} (hcap : ∀ b ∈ B, degIn G A b ≤ cap) :
    crossEdges G A B ≤ max (min A.card cap) B.card := by
  by_cases h0 : crossEdges G A B = 0
  · omega
  · have hpos : 0 < ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by unfold crossEdges at h0; omega
    obtain ⟨⟨a0, b0⟩, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hAB, ga0b0⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha0, hb0⟩ := Finset.mem_product.mp hAB
    exact cross_no_matching_witness G ha0 hb0 ga0b0
      (fun a ha hne b1 hb1 b2 hb2 h12 => hnom a0 ha0 a ha hne.symm b1 hb1 b2 hb2 h12)
      (hcap b0 hb0)

/-- For a `C_5`-free graph, an edge `x1 - x2` disjoint from a `K_3` `K` has `crossEdges G {x1, x2} K ≤ 3`. -/
lemma cross_k3_edge_le3 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {K : Finset V} (hK3 : K.card = 3) (hKG : IsClique G K)
    {x1 x2 : V} (hx1K : x1 ∉ K) (hx2K : x2 ∉ K) (gx12 : G.Adj x1 x2) :
    crossEdges G {x1, x2} K ≤ 3 := by
  have hnom : ∀ a1 ∈ ({x1, x2} : Finset V), ∀ a2 ∈ ({x1, x2} : Finset V), a1 ≠ a2 →
      ∀ b1 ∈ K, ∀ b2 ∈ K, b1 ≠ b2 → G.Adj a1 b1 → ¬ G.Adj a2 b2 := by
    intro a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 g1 g2
    obtain ⟨b3, hb3K, hb31, hb32⟩ := exists_mem_not_two (by omega : 3 ≤ K.card) b1 b2
    have ga12 : G.Adj a1 a2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
      rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
      · exact absurd rfl h12
      · exact gx12
      · exact gx12.symm
      · exact absurd rfl h12
    have ha1K : a1 ∉ K := by simp at ha1; rcases ha1 with rfl | rfl <;> assumption
    have ha2K : a2 ∉ K := by simp at ha2; rcases ha2 with rfl | rfl <;> assumption
    have hnd : [a1, a2, b2, b3, b1].Nodup := nodup5 h12
      (fun h => ha1K (h ▸ hb2)) (fun h => ha1K (h ▸ hb3K)) (fun h => ha1K (h ▸ hb1))
      (fun h => ha2K (h ▸ hb2)) (fun h => ha2K (h ▸ hb3K)) (fun h => ha2K (h ▸ hb1))
      hb32.symm hb12.symm hb31
    exact hc5 (has_c5_of_nodup a1 a2 b2 b3 b1 hnd ga12 g2
      (hKG b2 hb2 b3 hb3K hb32.symm) (hKG b3 hb3K b1 hb1 hb31) g1.symm)
  have hle := cross_no_matching_all G hnom (cap := 2) (fun b _ => (degIn_le_card G _ b).trans (by rw [Finset.card_pair gx12.ne]))
  rw [Finset.card_pair gx12.ne, hK3] at hle; omega

/-- If all vertices in `H` share a common neighbor `nx ∉ H ∪ K`, and `K` is a clique disjoint from `H`,
then there is NO size-2 matching between `H` and `K` -> `crossEdges G H K ≤ max H.card K.card`! -/
lemma cross_common_nbr_clique_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {H K : Finset V} (hdisj : Disjoint H K) (hKG : IsClique G K)
    {nx : V} (hnxH : nx ∉ H) (hnxK : nx ∉ K) (hnx : ∀ h ∈ H, G.Adj nx h) :
    crossEdges G H K ≤ max H.card K.card := by
  have hnom : ∀ a1 ∈ H, ∀ a2 ∈ H, a1 ≠ a2 → ∀ b1 ∈ K, ∀ b2 ∈ K, b1 ≠ b2 → G.Adj a1 b1 → ¬ G.Adj a2 b2 := by
    intro a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 g1 g2
    have hnd : [nx, a1, b1, b2, a2].Nodup := nodup5
      (fun h => hnxH (h ▸ ha1)) (fun h => hnxK (h ▸ hb1)) (fun h => hnxK (h ▸ hb2)) (fun h => hnxH (h ▸ ha2))
      (fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hb1))
      (fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hb2)) h12
      hb12 (fun h => Finset.disjoint_left.mp hdisj ha2 (h.symm ▸ hb1))
      (fun h => Finset.disjoint_left.mp hdisj ha2 (h.symm ▸ hb2))
    exact hc5 (has_c5_of_nodup nx a1 b1 b2 a2 hnd (hnx a1 ha1) g1 (hKG b1 hb1 b2 hb2 hb12) g2.symm (hnx a2 ha2).symm)
  have hle := cross_no_matching_all G hnom (cap := H.card) (fun b _ => degIn_le_card G H b)
  omega

/-- For `H` of size 3 with `2 ≤ edgeCount G H`, disjoint from `K_3` `K`, and every edge of `H` sharing
the same neighbor `nx ∈ N` (disjoint from `H ∪ K`), `crossEdges G H K ≤ 3`! -/
lemma cross_k3_u1_3_ge2_le3 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {H K : Finset V} (hdisj : Disjoint H K) (hH3 : H.card = 3) (heH : 2 ≤ edgeCount G H)
    (hK3 : K.card = 3) (hKG : IsClique G K)
    (huniq : ∀ a ∈ H, ∀ b ∈ H, G.Adj a b → ∃ nx, nx ∉ H ∧ nx ∉ K ∧ G.Adj nx a ∧ G.Adj nx b ∧
      ∀ c ∈ H, G.Adj a c ∨ G.Adj b c → G.Adj nx c) :
    crossEdges G H K ≤ 3 := by
  -- The degree sum is at least four on three vertices, so some vertex has two neighbors.
  obtain ⟨c, hcH, hd⟩ : ∃ c ∈ H, 2 ≤ degIn G H c := by
    by_contra! h
    have hsum : ∑ x ∈ H, degIn G H x ≤ ∑ _x ∈ H, 1 :=
      Finset.sum_le_sum fun x hx => Nat.le_of_lt_succ (h x hx)
    rw [← orderedEdgesIn_eq_sum_deg, ← two_mul_edgeCount] at hsum
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hH3] at hsum
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := exists_two_of_card_ge_two
    (show 2 ≤ (H.filter (G.Adj c)).card from hd)
  obtain ⟨haH, gca⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbH, gcb⟩ := Finset.mem_filter.mp hb
  have hca := gca.ne
  have hcb := gcb.ne
  obtain ⟨nx, hnxH, hnxK, gnxc, gnxa, hallnx⟩ := huniq c hcH a haH gca
  have gnxb : G.Adj nx b := hallnx b hbH (Or.inl gcb)
  have hHeq' : H = {c, a, b} := (Finset.eq_of_subset_of_card_le
    (subset_three_of_mem hcH haH hbH) (by rw [card_three_of_ne hca hcb hab, hH3])).symm
  have hall_nx : ∀ h ∈ H, G.Adj nx h := by
    intro h hh; rw [hHeq'] at hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> assumption
  have hle := cross_common_nbr_clique_le G hc5 hdisj hKG hnxH hnxK hall_nx
  rw [hH3, hK3] at hle; omega

-- A triangle with a common external neighbor forms a K₄.
private lemma cross_triangle_with_neighbor {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {H K : Finset V} (hd : Disjoint H K) (h3 : H.card = 3) (he : edgeCount G H = 3)
    {x : V} (hxH : x ∉ H) (hxK : x ∉ K) (hx : ∀ a ∈ H, G.Adj x a) :
    crossEdges G H K ≤ K.card := by
  have hcl : IsClique G H := clique_of_edgeCount_eq_choose2 G (by rw [h3]; exact he)
  have hcl4 : IsClique G (insert x H) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact hcl a ha' b hb' hab
  have h4 : (insert x H).card = 4 := by rw [Finset.card_insert_of_notMem hxH, h3]
  rw [crossEdges_comm, crossEdges_eq_sum_deg]
  calc
    _ ≤ ∑ _w ∈ K, 1 := Finset.sum_le_sum fun w hw => by
      have hw' : w ∉ insert x H := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hwH
        · exact hxK hw
        · exact Finset.disjoint_left.mp hd hwH hw
      exact (Finset.card_le_card (Finset.filter_subset_filter (G.Adj w) (Finset.subset_insert x H))).trans
        (degG_le_one_of_clique4 hc5 h4 hcl4 hw')
    _ = K.card := by simp

private lemma small_cross_arith (a b k e f x y : ℕ)
    (ha : 2 ≤ a) (hn : a + b ≤ 4) (hk : k = 2 ∨ k = 3)
    (he : 2 * e ≤ a * (a - 1)) (hf : 2 * f ≤ b * (b - 1))
    (h4 : a + b = 4 → 2 ≤ e + f)
    (hx : x ≤ max a k) (hy : y ≤ b * k)
    (ht : a = 3 → e = 3 → x ≤ k) (hp : b = 2 → 1 ≤ f → y ≤ k) :
    x + y ≤ if a + b = 2 then k else if a + b = 3 ∧ 2 ≤ e + f then 3
      else if a + b = 4 ∧ e + f = 3 ∧ k = 2 then 4 else 3 + k := by
  have hcases : (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
      (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 0) := by omega
  rcases hcases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    (try simp only [zero_mul, one_mul] at hy) <;> split_ifs <;> omega

-- Partition U by the common N-neighbor of the endpoints of a chosen edge.
-- Its class H has at least two vertices. No edge joins H to the remainder R.
private lemma cross_small_clique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc5 : ¬ (cycleGraph 5 ⊑ G))
    {U K : Finset V} (hd : Disjoint U K) (hcl : IsClique G K)
    (hk : K.card = 2 ∨ K.card = 3) (hn : U.card ≤ 4)
    (he : 1 ≤ edgeCount G U) (h4 : U.card = 4 → 2 ≤ edgeCount G U)
    (hshare : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b →
      ∃ x, x ∉ U ∧ x ∉ K ∧ G.Adj x a ∧ G.Adj x b ∧
        ∀ c ∈ U, ∀ d ∈ U, G.Adj x c → G.Adj c d → G.Adj x d) :
    crossEdges G U K ≤ if U.card = 2 then K.card else if U.card = 3 ∧ 2 ≤ edgeCount G U then 3
      else if U.card = 4 ∧ edgeCount G U = 3 ∧ K.card = 2 then 4 else 3 + K.card := by
  have hex : ∀ B : Finset V, 1 ≤ edgeCount G B → ∃ a ∈ B, ∃ b ∈ B, G.Adj a b := by
    intro B hB
    by_contra! h
    rw [edgeCount_indep_eq_zero G h] at hB
    exact Nat.not_succ_le_zero _ hB
  obtain ⟨a, ha, b, hb, gab⟩ := hex U he
  obtain ⟨x, hxU, hxK, gxa, gxb, hclosed⟩ := hshare a ha b hb gab
  let H := U.filter (G.Adj x)
  let R := U \ H
  have hHU : H ⊆ U := Finset.filter_subset _ _
  have hRU : R ⊆ U := Finset.sdiff_subset
  have hHK := Finset.disjoint_of_subset_left hHU hd
  have hxH : x ∉ H := fun h => hxU (hHU h)
  have hall : ∀ u ∈ H, G.Adj x u := fun _ hu => (Finset.mem_filter.mp hu).2
  have hcard : 2 ≤ H.card := by
    have hs : ({a, b} : Finset V) ⊆ H := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Finset.mem_filter.mpr ⟨ha, gxa⟩
      · rw [Finset.mem_singleton.mp hc]; exact Finset.mem_filter.mpr ⟨hb, gxb⟩
    simpa only [Finset.card_pair gab.ne] using Finset.card_le_card hs
  have hno : crossEdges G H R = 0 := crossEdges_eq_zero G fun c hc d hd' gcd =>
    (Finset.mem_sdiff.mp hd').2 (Finset.mem_filter.mpr
      ⟨hRU hd', hclosed c (hHU hc) d (hRU hd') (hall c hc) gcd⟩)
  have hp : R.card = 2 → 1 ≤ edgeCount G R → crossEdges G R K ≤ K.card := by
    intro hr hpos
    obtain ⟨u, hu, v, hv, guv⟩ := hex R hpos
    obtain ⟨z, hzU, hzK, gzu, gzv, _⟩ := hshare u (hRU hu) v (hRU hv) guv
    have hallR : ∀ w ∈ R, G.Adj z w := by
      have hs : ({u, v} : Finset V) ⊆ R := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      have heq := Finset.eq_of_subset_of_card_le hs (by rw [hr, Finset.card_pair guv.ne])
      intro w hw; rw [← heq] at hw
      simp at hw; rcases hw with rfl | rfl <;> assumption
    have hle := cross_common_nbr_clique_le G hc5 (Finset.disjoint_of_subset_left hRU hd) hcl
      (fun h => hzU (hRU h)) hzK hallR
    clear * - hle hr hk; omega
  have hdis : Disjoint H R := Finset.disjoint_sdiff
  have hun : H ∪ R = U := Finset.union_sdiff_of_subset hHU
  have hsize := Finset.card_union_of_disjoint hdis
  have hedges := edgeCount_union_disjoint G hdis
  have hcross := crossEdges_union_left G (T := K) hdis
  rw [hun] at hsize hcross
  rw [hun, hno, add_zero] at hedges
  rw [hsize] at hn h4 ⊢
  rw [hedges] at h4 ⊢
  rw [hcross]
  exact small_cross_arith _ _ _ _ _ _ _ hcard hn hk (edgeCount_le_choose2 G H)
    (edgeCount_le_choose2 G R) h4 (cross_common_nbr_clique_le G hc5 hHK hcl hxH hxK hall)
    (crossEdges_le_mul G R K) (fun h3 he3 => cross_triangle_with_neighbor G hc5 hHK h3 he3 hxH hxK hall) hp

/-! ## 2. Main Edge Bound `e(G) ≤ 45` on `Fin 17` -/

set_option maxHeartbeats 12000000 in
/-- Any `C_5`-free graph on `Fin 17` with `α(G) ≤ 7` and `∀ S, |S|=9 → 3 ≤ e(S)` has `e(G) ≤ 45`. -/
theorem c5_free_edge_le_45
    (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin 17), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 7)
    (h9 : ∀ S : Finset (Fin 17), S.card = 9 → 3 ≤ edgeCount G S) :
    edgeCount G Finset.univ ≤ 45 := by
  -- Step 1: Pick max-degree vertex v
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 17))
    (fun w => degIn G Finset.univ w) Finset.univ_nonempty
  let D := degIn G Finset.univ v
  have hD_le16 : D ≤ 16 := by
    have := degIn_le_card_sub_one G (Finset.mem_univ v)
    simp at this; exact this
  have hdeg_all : ∀ w : Fin 17, degIn G Finset.univ w ≤ D := fun w => hvmax w (Finset.mem_univ w)
  have htot_deg_all : 2 * edgeCount G Finset.univ ≤ 17 * D := by
    have h1 := two_mul_edgeCount G Finset.univ
    rw [orderedEdgesIn_eq_sum_deg] at h1
    have h2 : ∑ w ∈ (Finset.univ : Finset (Fin 17)), degIn G Finset.univ w ≤ 17 * D := by
      calc _ ≤ ∑ _w ∈ (Finset.univ : Finset (Fin 17)), D := Finset.sum_le_sum fun w _ => hdeg_all w
        _ = 17 * D := by simp
    clear * - h1 h2; omega
  by_cases hD5 : D ≤ 5
  · clear * - htot_deg_all hD5; omega
  have hD6 : 6 ≤ D := by clear * - hD5; omega
  -- Step 2: Partition univ = {v} ⊔ N ⊔ U
  let N := (Finset.univ : Finset (Fin 17)).filter (G.Adj v)
  have hN_card : N.card = D := rfl
  have hv_not_N : v ∉ N := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  let U := (Finset.univ.erase v) \ N
  have hdisj_vN : Disjoint ({v} : Finset (Fin 17)) N := Finset.disjoint_singleton_left.mpr hv_not_N
  have hdisj_vU : Disjoint ({v} : Finset (Fin 17)) U := Finset.disjoint_singleton_left.mpr fun h =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj_NU : Disjoint N U := Finset.disjoint_sdiff
  have hun_vNU : ({v} ∪ N) ∪ U = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]
    by_cases hxv : x = v
    · simp [hxv]
    · by_cases hxN : x ∈ N <;> simp [hxv, hxN]
  have hU_card : U.card = 16 - D := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_vU, hdisj_NU⟩)
    rw [hun_vNU, Finset.card_union_of_disjoint hdisj_vN, Finset.card_singleton, hN_card, Finset.card_univ, Fintype.card_fin] at h1
    clear * - h1; omega
  have hvU_no : ∀ u ∈ U, ¬ G.Adj v u := fun u hu gvu =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, gvu⟩)
  -- Step 3: N is P_4-free -> P4Decomp!
  have hP4N : IsP4Free G N := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd gab gbc gcd
    have gva := (Finset.mem_filter.mp ha).2
    have gvd := (Finset.mem_filter.mp hd).2
    have hnd : [v, a, b, c, d].Nodup := nodup5 gva.ne (Finset.mem_filter.mp hb).2.ne
      (Finset.mem_filter.mp hc).2.ne gvd.ne hab hac had hbc hbd hcd
    exact hc5 (has_c5_of_nodup v a b c d hnd gva gab gbc gcd gvd.symm)
  let Dp := p4_free_decomp G N hP4N
  let I0 := Dp.I0; let M := Dp.M; let T := Dp.T; let S := Dp.S
  let Irest := Dp.Irest; let ITS := Dp.ITS
  have hI0N : I0 ⊆ N := Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Dp.union_eq.subset))
  have hMN : M ⊆ N := Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Dp.union_eq.subset))
  have hTN : T ⊆ N := Finset.subset_union_right.trans (Finset.subset_union_left.trans Dp.union_eq.subset)
  have hSN : S ⊆ N := Finset.subset_union_right.trans Dp.union_eq.subset
  have hIrestN : Irest ⊆ N := Dp.Irest_sub.trans (Finset.union_subset (Finset.union_subset hMN hTN) hSN)
  have hITSN : ITS ⊆ N := Dp.ITS_sub.trans (Finset.union_subset hTN hSN)
  have hN_sum : I0.card + 2 * Dp.m2 + 3 * Dp.t3 + Dp.S.card = D := by
    have h1 := Finset.card_union_of_disjoint Dp.disj_I0_M
    have h2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Dp.disj_I0_T, Dp.disj_M_T⟩)
    have h3 := Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Dp.disj_I0_S, Dp.disj_M_S⟩, Dp.disj_T_S⟩)
    rw [Dp.union_eq, hN_card] at h3
    rw [h2, h1, Dp.card_M, Dp.card_T] at h3
    exact h3.symm
  have hdisj_I0_Irest : Disjoint I0 Irest :=
    Finset.disjoint_of_subset_right Dp.Irest_sub
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Dp.disj_I0_M, Dp.disj_I0_T⟩, Dp.disj_I0_S⟩)
  let IN := I0 ∪ Irest
  have hIN_sub : IN ⊆ N := Finset.union_subset hI0N hIrestN
  have hIN_card : IN.card = I0.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) := by
    rw [Finset.card_union_of_disjoint hdisj_I0_Irest, Dp.Irest_card]
  have hIN_indep : ∀ u ∈ IN, ∀ w ∈ IN, ¬ G.Adj u w := by
    intro u hu w hw guw
    rcases Finset.mem_union.mp hu with hu0 | huR <;> rcases Finset.mem_union.mp hw with hw0 | hwR
    · exact Dp.I0_iso u hu0 w (hI0N hw0) guw
    · exact Dp.I0_iso u hu0 w (hIrestN hwR) guw
    · exact Dp.I0_iso w hw0 u (hIrestN huR) guw.symm
    · exact Dp.Irest_indep u huR w hwR guw
  have haN : I0.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) ≤ 7 := hIN_card ▸ halpha IN hIN_indep
  -- Step 4: Partition U = U2 ⊔ U1 ⊔ U0, and U2 = U2I ⊔ U2M
  let U2 := U.filter (fun u => 2 ≤ degIn G N u)
  let U1 := U.filter (fun u => degIn G N u = 1)
  let U0 := U.filter (fun u => degIn G N u = 0)
  have hdisj_U2_U1 : Disjoint U2 U1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hdisj_U2_U0 : Disjoint U2 U0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hdisj_U1_U0 : Disjoint U1 U0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hun_U : U2 ∪ U1 ∪ U0 = U := by
    ext x; simp only [U2, U1, U0, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx; by_cases h0 : degIn G N x = 0
      · exact Or.inr ⟨hx, h0⟩
      · by_cases h1 : degIn G N x = 1
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inl (Or.inl ⟨hx, by clear * - h0 h1; omega⟩)
  -- U2 has NO edges inside U2 and NO edges to U1!
  have hno_U2_U21 : ∀ u ∈ U2, ∀ w ∈ U, 1 ≤ degIn G N w → ¬ G.Adj u w := by
    intro u hu w hw hdw guw
    have huU := (Finset.mem_filter.mp hu).1; have hdu := (Finset.mem_filter.mp hu).2
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (show 0 < (N.filter (G.Adj w)).card by unfold degIn at hdw; clear * - hdw; omega)
    obtain ⟨x1, hx1, hx12⟩ := exists_mem_not_eq (show 2 ≤ (N.filter (G.Adj u)).card by unfold degIn at hdu; clear * - hdu; omega) x2
    obtain ⟨hx1N, gux1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hx2N, gwx2⟩ := Finset.mem_filter.mp hx2
    have gvx1 := (Finset.mem_filter.mp hx1N).2; have gvx2 := (Finset.mem_filter.mp hx2N).2
    have hnd : [v, x1, u, w, x2].Nodup := nodup5 gvx1.ne
      (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
      (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ hw))
      gvx2.ne
      (fun h => Finset.disjoint_left.mp hdisj_NU hx1N (h ▸ huU))
      (fun h => Finset.disjoint_left.mp hdisj_NU hx1N (h ▸ hw)) hx12
      guw.ne (fun h => Finset.disjoint_left.mp hdisj_NU hx2N (h.symm ▸ huU))
      (fun h => Finset.disjoint_left.mp hdisj_NU hx2N (h.symm ▸ hw))
    exact hc5 (has_c5_of_nodup v x1 u w x2 hnd gvx1 gux1.symm guw gwx2 gvx2.symm)
  have hU2_indep : ∀ u ∈ U2, ∀ w ∈ U2, ¬ G.Adj u w := fun u hu w hw =>
    hno_U2_U21 u hu w (Finset.mem_filter.mp hw).1 (by have := (Finset.mem_filter.mp hw).2; clear * - this; omega)
  have hU2U1_no : ∀ u ∈ U2, ∀ w ∈ U1, ¬ G.Adj u w := fun u hu w hw =>
    hno_U2_U21 u hu w (Finset.mem_filter.mp hw).1 (by have := (Finset.mem_filter.mp hw).2; clear * - this; omega)
  -- No vertex in U2 has a neighbor in T or S; if it touches x ∈ M then N_N(u) = {x, y} ⊆ M!
  have hU2_no_T : ∀ u ∈ U2, ∀ x ∈ T, ¬ G.Adj u x := by
    intro u hu x hxT gux
    have huU := (Finset.mem_filter.mp hu).1; have hdu := (Finset.mem_filter.mp hu).2
    obtain ⟨y, hyT, z, hzT, hxy, hxz, hyz, gxy, gyz, gxz⟩ := Dp.T_in_k3 x hxT
    obtain ⟨w, hw, hwx⟩ := exists_mem_not_eq (show 2 ≤ (N.filter (G.Adj u)).card by unfold degIn at hdu; clear * - hdu; omega) x
    obtain ⟨hwN, guw⟩ := Finset.mem_filter.mp hw
    by_cases hwy : w = y
    · subst w
      have hnd : [v, z, y, u, x].Nodup := nodup5 (Finset.mem_filter.mp (hTN hzT)).2.ne
        (Finset.mem_filter.mp (hTN hyT)).2.ne
        (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
        (Finset.mem_filter.mp (hTN hxT)).2.ne
        hyz.symm (fun h => Finset.disjoint_left.mp hdisj_NU (hTN hzT) (h ▸ huU)) hxz.symm
        (fun h => Finset.disjoint_left.mp hdisj_NU (hTN hyT) (h ▸ huU)) hxy.symm
        (fun h => Finset.disjoint_left.mp hdisj_NU (hTN hxT) (h.symm ▸ huU))
      exact hc5 (has_c5_of_nodup v z y u x hnd (Finset.mem_filter.mp (hTN hzT)).2 gyz.symm guw.symm gux
        (Finset.mem_filter.mp (hTN hxT)).2.symm)
    · have hnd : [v, y, x, u, w].Nodup := nodup5 (Finset.mem_filter.mp (hTN hyT)).2.ne
        (Finset.mem_filter.mp (hTN hxT)).2.ne
        (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
        (Finset.mem_filter.mp hwN).2.ne
        hxy.symm (fun h => Finset.disjoint_left.mp hdisj_NU (hTN hyT) (h ▸ huU)) (Ne.symm hwy)
        (fun h => Finset.disjoint_left.mp hdisj_NU (hTN hxT) (h ▸ huU)) hwx.symm
        (fun h => Finset.disjoint_left.mp hdisj_NU hwN (h.symm ▸ huU))
      exact hc5 (has_c5_of_nodup v y x u w hnd (Finset.mem_filter.mp (hTN hyT)).2 gxy.symm gux.symm guw
        (Finset.mem_filter.mp hwN).2.symm)
  have hU2_no_S : ∀ u ∈ U2, ∀ x ∈ S, ¬ G.Adj u x := by
    intro u hu x hxS gux
    have huU := (Finset.mem_filter.mp hu).1; have hdu := (Finset.mem_filter.mp hu).2
    obtain ⟨a, haS, b, hbS, hab, hstar⟩ := Dp.S_in_star x hxS
    obtain ⟨w, hw, hwx⟩ := exists_mem_not_eq (show 2 ≤ (N.filter (G.Adj u)).card by unfold degIn at hdu; clear * - hdu; omega) x
    obtain ⟨hwN, guw⟩ := Finset.mem_filter.mp hw
    rcases hstar with ⟨gxa, gxb⟩ | ⟨gxa, gab, hxb⟩
    · have hc : ∃ c ∈ S, c ≠ x ∧ c ≠ w ∧ G.Adj x c := by
        by_cases hwa : w = a
        · exact ⟨b, hbS, gxb.ne.symm, hwa ▸ hab.symm, gxb⟩
        · exact ⟨a, haS, gxa.ne.symm, Ne.symm hwa, gxa⟩
      obtain ⟨c, hcS, hcx, hcw, gxc⟩ := hc
      have hnd : [v, c, x, u, w].Nodup := nodup5 (Finset.mem_filter.mp (hSN hcS)).2.ne
        (Finset.mem_filter.mp (hSN hxS)).2.ne
        (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
        (Finset.mem_filter.mp hwN).2.ne
        hcx (fun h => Finset.disjoint_left.mp hdisj_NU (hSN hcS) (h ▸ huU)) hcw
        (fun h => Finset.disjoint_left.mp hdisj_NU (hSN hxS) (h ▸ huU)) hwx.symm
        (fun h => Finset.disjoint_left.mp hdisj_NU hwN (h.symm ▸ huU))
      exact hc5 (has_c5_of_nodup v c x u w hnd (Finset.mem_filter.mp (hSN hcS)).2 gxc.symm gux.symm guw
        (Finset.mem_filter.mp hwN).2.symm)
    · by_cases hwa : w = a
      · subst w
        have hnd : [v, b, a, u, x].Nodup := nodup5 (Finset.mem_filter.mp (hSN hbS)).2.ne
          (Finset.mem_filter.mp (hSN haS)).2.ne
          (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
          (Finset.mem_filter.mp (hSN hxS)).2.ne
          hab.symm (fun h => Finset.disjoint_left.mp hdisj_NU (hSN hbS) (h ▸ huU)) hxb.symm
          (fun h => Finset.disjoint_left.mp hdisj_NU (hSN haS) (h ▸ huU)) hwx
          (fun h => Finset.disjoint_left.mp hdisj_NU (hSN hxS) (h.symm ▸ huU))
        exact hc5 (has_c5_of_nodup v b a u x hnd (Finset.mem_filter.mp (hSN hbS)).2 gab.symm guw.symm gux
          (Finset.mem_filter.mp (hSN hxS)).2.symm)
      · have hnd : [v, a, x, u, w].Nodup := nodup5 (Finset.mem_filter.mp (hSN haS)).2.ne
          (Finset.mem_filter.mp (hSN hxS)).2.ne
          (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
          (Finset.mem_filter.mp hwN).2.ne
          gxa.ne.symm (fun h => Finset.disjoint_left.mp hdisj_NU (hSN haS) (h ▸ huU)) (Ne.symm hwa)
          (fun h => Finset.disjoint_left.mp hdisj_NU (hSN hxS) (h ▸ huU)) hwx.symm
          (fun h => Finset.disjoint_left.mp hdisj_NU hwN (h.symm ▸ huU))
        exact hc5 (has_c5_of_nodup v a x u w hnd (Finset.mem_filter.mp (hSN haS)).2 gxa.symm gux.symm guw
          (Finset.mem_filter.mp hwN).2.symm)
  have hU2_M_pair : ∀ u ∈ U2, ∀ x ∈ M, G.Adj u x →
      ∃ y ∈ M, G.Adj x y ∧ N.filter (G.Adj u) = {x, y} := by
    intro u hu x hxM gux
    have huU := (Finset.mem_filter.mp hu).1; have hdu := (Finset.mem_filter.mp hu).2
    obtain ⟨_, y, hyM, gxy⟩ := Dp.M_deg1 x hxM
    have hsub : N.filter (G.Adj u) ⊆ {x, y} := by
      intro w hw
      obtain ⟨hwN, guw⟩ := Finset.mem_filter.mp hw
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hnd : [v, y, x, u, w].Nodup := nodup5 (Finset.mem_filter.mp (hMN hyM)).2.ne
        (Finset.mem_filter.mp (hMN hxM)).2.ne
        (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ huU))
        (Finset.mem_filter.mp hwN).2.ne
        gxy.ne.symm (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h ▸ huU)) (Ne.symm hnot.2)
        (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h ▸ huU)) (Ne.symm hnot.1)
        (fun h => Finset.disjoint_left.mp hdisj_NU hwN (h.symm ▸ huU))
      exact hc5 (has_c5_of_nodup v y x u w hnd (Finset.mem_filter.mp (hMN hyM)).2 gxy.symm gux.symm guw
        (Finset.mem_filter.mp hwN).2.symm)
    refine ⟨y, hyM, gxy, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [Finset.card_pair gxy.ne]; exact hdu
  -- Split U2 = U2I ⊔ U2M
  let U2I := U2.filter (fun u => ∀ x ∈ N, G.Adj u x → x ∈ I0)
  let U2M := U2 \ U2I
  have hdisj_U2IM : Disjoint U2I U2M := Finset.disjoint_sdiff
  have hun_U2 : U2I ∪ U2M = U2 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hU2_card : U2.card = U2I.card + U2M.card := by rw [← hun_U2, Finset.card_union_of_disjoint hdisj_U2IM]
  have hU2I_sub_U2 : U2I ⊆ U2 := Finset.filter_subset _ _
  have hU2M_sub_U2 : U2M ⊆ U2 := Finset.sdiff_subset
  have hU2M_spec : ∀ u ∈ U2M, ∃ x ∈ M, ∃ y ∈ M, G.Adj x y ∧ N.filter (G.Adj u) = {x, y} := by
    intro u hu
    obtain ⟨hu2, hunI⟩ := Finset.mem_sdiff.mp hu
    have hun : ¬ (∀ x ∈ N, G.Adj u x → x ∈ I0) := fun h => hunI (Finset.mem_filter.mpr ⟨hu2, h⟩)
    push Not at hun
    obtain ⟨x, hxN, gux, hxnotI0⟩ := hun
    have hxmem : x ∈ I0 ∨ x ∈ M ∨ x ∈ T ∨ x ∈ S := by
      have h1 : x ∈ I0 ∪ M ∪ T ∪ S := Dp.union_eq.symm ▸ hxN
      simpa only [Finset.mem_union, or_assoc] using h1
    rcases hxmem with h | hxM | hxT | hxS
    · exact absurd h hxnotI0
    · obtain ⟨y, hyM, gxy, heq⟩ := hU2_M_pair u hu2 x hxM gux
      exact ⟨x, hxM, y, hyM, gxy, heq⟩
    · exact absurd gux (hU2_no_T u hu2 x hxT)
    · exact absurd gux (hU2_no_S u hu2 x hxS)
  have hU2I_deg_eq : ∀ u ∈ U2I, degIn G N u = degIn G I0 u := by
    intro u hu; unfold degIn; apply congrArg Finset.card; ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxN, gux⟩ => ⟨(Finset.mem_filter.mp hu).2 x hxN gux, gux⟩, fun ⟨hxI, gux⟩ => ⟨hI0N hxI, gux⟩⟩
  have hU2I_no_Irest : ∀ u ∈ U2I, ∀ w ∈ Irest, ¬ G.Adj u w := by
    intro u hu w hw guw
    have hwI0 := (Finset.mem_filter.mp hu).2 w (hIrestN hw) guw
    exact Finset.disjoint_left.mp hdisj_I0_Irest hwI0 hw
  have hU2M_deg2 : ∀ u ∈ U2M, degIn G N u = 2 ∧ degIn G M u = 2 ∧ degIn G I0 u = 0 := by
    intro u hu
    obtain ⟨x, hxM, y, hyM, gxy, heq⟩ := hU2M_spec u hu
    have h1 : degIn G N u = 2 := by unfold degIn; rw [heq, Finset.card_pair gxy.ne]
    have h2 : M.filter (G.Adj u) = {x, y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzM, guz⟩
        have : z ∈ N.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hMN hzM, guz⟩
        rw [heq] at this; simpa using this
      · intro hz
        have hz' : z ∈ N.filter (G.Adj u) := by rw [heq]; simpa using hz
        refine ⟨?_, (Finset.mem_filter.mp hz').2⟩
        rcases hz with rfl | rfl <;> assumption
    have h3 : I0.filter (G.Adj u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro z hz guz
      have : z ∈ N.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hI0N hz, guz⟩
      rw [heq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Finset.disjoint_left.mp Dp.disj_I0_M hz hxM
      · exact Finset.disjoint_left.mp Dp.disj_I0_M hz hyM
    exact ⟨h1, by unfold degIn; rw [h2, Finset.card_pair gxy.ne], by unfold degIn; rw [h3]; rfl⟩
  -- Key U2M disjoint-K2 cap: any subset W ⊆ U2M whose elements don't share M-neighbors has W.card ≤ m2!
  have hU2M_disj_le_m2 : ∀ W : Finset (Fin 17), W ⊆ U2M →
      (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∀ x ∈ M, G.Adj a x → ¬ G.Adj b x) → W.card ≤ Dp.m2 := by
    intro W hWM hdisjM
    have hcard_bi : (W.biUnion (fun u => M.filter (G.Adj u))).card = 2 * W.card := by
      rw [Finset.card_biUnion]
      · calc ∑ u ∈ W, (M.filter (G.Adj u)).card = ∑ _u ∈ W, 2 :=
              Finset.sum_congr rfl fun u hu => (hU2M_deg2 u (hWM hu)).2.1
          _ = 2 * W.card := by simp [mul_comm]
      · intro a ha b hb hab
        apply Finset.disjoint_left.mpr; intro x hxa hxb
        exact hdisjM a ha b hb hab x (Finset.mem_filter.mp hxa).1 (Finset.mem_filter.mp hxa).2 (Finset.mem_filter.mp hxb).2
    have hsubM : W.biUnion (fun u => M.filter (G.Adj u)) ⊆ M :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have hle := Finset.card_le_card hsubM
    rw [hcard_bi, Dp.card_M] at hle; clear * - hle; omega
  have hU2M_deg_w_le : ∀ w ∈ U0, degIn G U2M w ≤ min U2M.card Dp.m2 := by
    intro w hw0
    refine le_min (degIn_le_card G U2M w) ?_
    refine hU2M_disj_le_m2 (U2M.filter (G.Adj w)) (Finset.filter_subset _ _) ?_
    intro a ha b hb hab x hxM gax gbx
    obtain ⟨haM, gwa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbM, gwb⟩ := Finset.mem_filter.mp hb
    obtain ⟨y, hyM, gxy, heqb⟩ := hU2_M_pair b (hU2M_sub_U2 hbM) x hxM gbx
    have gby : G.Adj b y := by
      have hy : y ∈ N.filter (G.Adj b) := by rw [heqb]; simp
      exact (Finset.mem_filter.mp hy).2
    have hwU := (Finset.mem_filter.mp hw0).1
    have haU := (Finset.mem_filter.mp (hU2M_sub_U2 haM)).1
    have hbU := (Finset.mem_filter.mp (hU2M_sub_U2 hbM)).1
    have hnd : [w, a, x, y, b].Nodup := nodup5 gwa.ne
      (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ hwU))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ hwU)) gwb.ne
      (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ haU))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ haU)) hab
      gxy.ne (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ hbU))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ hbU))
    exact hc5 (has_c5_of_nodup w a x y b hnd gwa gax gxy gby.symm gwb.symm)
  -- Basic U2 bounds
  have huI_i0 : 0 < U2I.card → 2 ≤ I0.card := by
    intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have h2 := (Finset.mem_filter.mp (hU2I_sub_U2 hu)).2
    rw [hU2I_deg_eq u hu] at h2; exact h2.trans (degIn_le_card G I0 u)
  have huI_aRest : U2I.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) ≤ 7 := by
    have hdisj : Disjoint U2I Irest := Finset.disjoint_of_subset_left
      (hU2I_sub_U2.trans (Finset.filter_subset _ _)) (Finset.disjoint_of_subset_right hIrestN hdisj_NU.symm)
    have hle := halpha (U2I ∪ Irest) fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with haI | haR <;> rcases Finset.mem_union.mp hb with hbI | hbR
      · exact hU2_indep a (hU2I_sub_U2 haI) b (hU2I_sub_U2 hbI) gab
      · exact hU2I_no_Irest a haI b hbR gab
      · exact hU2I_no_Irest b hbI a haR gab.symm
      · exact Dp.Irest_indep a haR b hbR gab
    rw [Finset.card_union_of_disjoint hdisj, Dp.Irest_card] at hle; exact hle
  have huM_m2 : 0 < U2M.card → 1 ≤ Dp.m2 := by
    intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have h2 := (hU2M_deg2 u hu).2.1
    have hle := degIn_le_card G M u
    rw [h2, Dp.card_M] at hle
    clear * - hle; omega
  have huM_deg : 2 * U2M.card ≤ 2 * Dp.m2 * (D - 2) := by
    have h1 : crossEdges G U2M M = 2 * U2M.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ u ∈ U2M, degIn G M u = ∑ _u ∈ U2M, 2 := Finset.sum_congr rfl fun u hu => (hU2M_deg2 u hu).2.1
        _ = 2 * U2M.card := by simp [mul_comm]
    have h2 : crossEdges G U2M M ≤ M.card * (D - 2) := by
      rw [crossEdges_comm, crossEdges_eq_sum_deg]
      calc ∑ x ∈ M, degIn G U2M x ≤ ∑ _x ∈ M, (D - 2) := Finset.sum_le_sum fun x hx => by
            -- x ∈ M has neighbor v and neighbor y ∈ M, both disjoint from U2M!
            obtain ⟨_, y, hyM, gxy⟩ := Dp.M_deg1 x hx
            have hdisj1 : Disjoint ({v, y} : Finset (Fin 17)) (U2M.filter (G.Adj x)) := by
              rw [Finset.disjoint_left]; intro z hz1 hz2
              have hzU := (Finset.mem_filter.mp (hU2M_sub_U2 (Finset.mem_filter.mp hz2).1)).1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
              rcases hz1 with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self _) hzU
              · exact Finset.disjoint_left.mp hdisj_NU (hMN hyM) hzU
            have hsub : ({v, y} : Finset (Fin 17)) ∪ U2M.filter (G.Adj x) ⊆ Finset.univ.filter (G.Adj x) := by
              intro z hz; rcases Finset.mem_union.mp hz with h1 | h2
              · simp at h1; rcases h1 with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hMN hx)).2.symm⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gxy⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp h2).2⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair (Finset.mem_filter.mp (hMN hyM)).2.ne] at hle
            have hd := hdeg_all x; unfold degIn at hd ⊢; clear * - hd hle; omega
        _ = M.card * (D - 2) := by simp
    rw [Dp.card_M] at h2; clear * - h1 h2; omega
  have hu2_le6 : U2I.card + U2M.card ≤ 6 := by
    have hdisj : Disjoint ({v} : Finset (Fin 17)) U2 :=
      Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_vU
    have hle := halpha ({v} ∪ U2) fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with hav | ha2 <;> rcases Finset.mem_union.mp hb with hbv | hb2
      · simp at hav hbv; rw [hav, hbv] at gab; exact G.loopless.irrefl v gab
      · simp at hav; rw [hav] at gab; exact hvU_no b (Finset.mem_filter.mp hb2).1 gab
      · simp at hbv; rw [hbv] at gab; exact hvU_no a (Finset.mem_filter.mp ha2).1 gab.symm
      · exact hU2_indep a ha2 b hb2 gab
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hU2_card] at hle; clear * - hle; omega
  have hu2_ts : U2I.card + U2M.card + Dp.t3 + (Dp.S.card - Dp.ks) ≤ 7 := by
    have hdisj : Disjoint U2 ITS := Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right hITSN hdisj_NU.symm)
    have hle := halpha (U2 ∪ ITS) fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with ha2 | haTS <;> rcases Finset.mem_union.mp hb with hb2 | hbTS
      · exact hU2_indep a ha2 b hb2 gab
      · rcases Finset.mem_union.mp (Dp.ITS_sub hbTS) with hT | hS
        · exact hU2_no_T a ha2 b hT gab
        · exact hU2_no_S a ha2 b hS gab
      · rcases Finset.mem_union.mp (Dp.ITS_sub haTS) with hT | hS
        · exact hU2_no_T b hb2 a hT gab.symm
        · exact hU2_no_S b hb2 a hS gab.symm
      · exact Dp.ITS_indep a haTS b hbTS gab
    rw [Finset.card_union_of_disjoint hdisj, hU2_card, Dp.ITS_card] at hle; clear * - hle; omega
  -- Step 5: U1 is P_4-free (every edge in U1 shares the SAME unique N-neighbor)!
  have hU1_edge_same_N : ∀ a ∈ U1, ∀ b ∈ U1, G.Adj a b →
      ∀ xa ∈ N, ∀ xb ∈ N, G.Adj a xa → G.Adj b xb → xa = xb := by
    intro a ha b hb gab xa hxaN xb hxbN gaxa gbxb
    by_contra hne
    have haU := (Finset.mem_filter.mp ha).1; have hbU := (Finset.mem_filter.mp hb).1
    have hnd : [v, xa, a, b, xb].Nodup := nodup5 (Finset.mem_filter.mp hxaN).2.ne
      (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ haU))
      (fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (h ▸ hbU))
      (Finset.mem_filter.mp hxbN).2.ne
      (fun h => Finset.disjoint_left.mp hdisj_NU hxaN (h ▸ haU))
      (fun h => Finset.disjoint_left.mp hdisj_NU hxaN (h ▸ hbU)) hne
      gab.ne (fun h => Finset.disjoint_left.mp hdisj_NU hxbN (h.symm ▸ haU))
      (fun h => Finset.disjoint_left.mp hdisj_NU hxbN (h.symm ▸ hbU))
    exact hc5 (has_c5_of_nodup v xa a b xb hnd (Finset.mem_filter.mp hxaN).2 gaxa.symm gab gbxb
      (Finset.mem_filter.mp hxbN).2.symm)
  have hU1_uniq : ∀ a ∈ U1, ∃ na ∈ N, G.Adj a na ∧ ∀ x ∈ N, G.Adj a x → x = na := by
    intro a ha
    have h1 := (Finset.mem_filter.mp ha).2
    obtain ⟨na, hna⟩ := Finset.card_pos.mp (show 0 < (N.filter (G.Adj a)).card by unfold degIn at h1; clear * - h1; omega)
    obtain ⟨hnaN, gana⟩ := Finset.mem_filter.mp hna
    refine ⟨na, hnaN, gana, fun x hxN gax => ?_⟩
    have heq : N.filter (G.Adj a) = {na} := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hna) (by rw [Finset.card_singleton]; unfold degIn at h1; clear * - h1; omega) |>.symm
    have : x ∈ ({na} : Finset (Fin 17)) := heq ▸ Finset.mem_filter.mpr ⟨hxN, gax⟩
    exact Finset.mem_singleton.mp this
  have hP4_U1 : IsP4Free G U1 := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd gab gbc gcd
    obtain ⟨na, hnaN, gana, _⟩ := hU1_uniq a ha
    obtain ⟨nb, hnbN, gbnb, _⟩ := hU1_uniq b hb
    obtain ⟨nc, hncN, gcnc, _⟩ := hU1_uniq c hc
    obtain ⟨nd, hndN, gdnd, _⟩ := hU1_uniq d hd
    have h1 := hU1_edge_same_N a ha b hb gab na hnaN nb hnbN gana gbnb
    have h2 := hU1_edge_same_N b hb c hc gbc nb hnbN nc hncN gbnb gcnc
    have h3 := hU1_edge_same_N c hc d hd gcd nc hncN nd hndN gcnc gdnd
    have hna_d : G.Adj d na := (h1.trans (h2.trans h3)) ▸ gdnd
    have hnd5 : [na, a, b, c, d].Nodup := nodup5
      (fun h => Finset.disjoint_left.mp hdisj_NU hnaN (h ▸ (Finset.mem_filter.mp ha).1))
      (fun h => Finset.disjoint_left.mp hdisj_NU hnaN (h ▸ (Finset.mem_filter.mp hb).1))
      (fun h => Finset.disjoint_left.mp hdisj_NU hnaN (h ▸ (Finset.mem_filter.mp hc).1))
      (fun h => Finset.disjoint_left.mp hdisj_NU hnaN (h ▸ (Finset.mem_filter.mp hd).1))
      hab hac had hbc hbd hcd
    exact hc5 (has_c5_of_nodup na a b c d hnd5 gana.symm gab gbc gcd hna_d)
  obtain ⟨heU1_hi, IU1, hIU1_sub, hIU1_card, hIU1_indep⟩ := p4_free_edge_and_alpha G U1 hP4_U1
  have hu1_alpha : U2I.card + U2M.card + 1 + (U1.card + 2) / 3 ≤ 7 := by
    have hd1 : Disjoint (insert v U2) IU1 := Finset.disjoint_insert_left.mpr
      ⟨fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (Finset.mem_filter.mp (hIU1_sub h)).1,
       Finset.disjoint_of_subset_right hIU1_sub hdisj_U2_U1⟩
    have hv_not_U2 : v ∉ U2 := fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (Finset.mem_filter.mp h).1
    have hle := halpha (insert v U2 ∪ IU1) fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
      · rcases Finset.mem_insert.mp ha1 with rfl | haU2 <;> rcases Finset.mem_insert.mp hb1 with rfl | hbU2
        · exact G.loopless.irrefl _ gab
        · exact hvU_no b (Finset.mem_filter.mp hbU2).1 gab
        · exact hvU_no a (Finset.mem_filter.mp haU2).1 gab.symm
        · exact hU2_indep a haU2 b hbU2 gab
      · rcases Finset.mem_insert.mp ha1 with rfl | haU2
        · exact hvU_no b (Finset.mem_filter.mp (hIU1_sub hb2)).1 gab
        · exact hU2U1_no a haU2 b (hIU1_sub hb2) gab
      · rcases Finset.mem_insert.mp hb1 with rfl | hbU2
        · exact hvU_no a (Finset.mem_filter.mp (hIU1_sub ha2)).1 gab.symm
        · exact hU2U1_no b hbU2 a (hIU1_sub ha2) gab.symm
      · exact hIU1_indep a ha2 b hb2 gab
    rw [Finset.card_union_of_disjoint hd1, Finset.card_insert_of_notMem hv_not_U2, hU2_card] at hle
    clear * - hle hIU1_card; omega
  -- Step 6: Split U2I = U2Plus ⊔ U2Mid ⊔ U2Lo
  let U2Plus := U2I.filter (fun u => I0.card / 2 < degIn G I0 u)
  let U2Mid := U2I.filter (fun u => I0.card % 2 = 0 ∧ 4 ≤ I0.card ∧ degIn G I0 u = I0.card / 2)
  let U2Lo := (U2I \ U2Plus) \ U2Mid
  have hdisj_PM : Disjoint U2Plus U2Mid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hdisj_PL : Disjoint U2Plus U2Lo := Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
  have hdisj_ML : Disjoint U2Mid U2Lo := Finset.disjoint_sdiff
  have hun_U2I : U2Plus ∪ U2Mid ∪ U2Lo = U2I := by
    ext x; simp only [U2Lo, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨⟨h, _⟩, _⟩)
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact h
    · intro hx; by_cases h1 : x ∈ U2Plus
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x ∈ U2Mid
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
  have huI_part : U2Plus.card + U2Mid.card + U2Lo.card = U2I.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_PL, hdisj_ML⟩)
    rw [hun_U2I, Finset.card_union_of_disjoint hdisj_PM] at h1; exact h1.symm
  have hqmid_even : 0 < U2Mid.card → I0.card % 2 = 0 ∧ 4 ≤ I0.card := by
    intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2.1⟩
  have hU2Lo_deg : ∀ u ∈ U2Lo, degIn G I0 u ≤ (I0.card - 1) / 2 := by
    intro u hu
    obtain ⟨hu', hunM⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huI, hunP⟩ := Finset.mem_sdiff.mp hu'
    have hle : degIn G I0 u ≤ I0.card / 2 := le_of_not_gt fun h => hunP (Finset.mem_filter.mpr ⟨huI, h⟩)
    have hge2 : 2 ≤ degIn G I0 u := by rw [← hU2I_deg_eq u huI]; exact (Finset.mem_filter.mp (hU2I_sub_U2 huI)).2
    have hm : ¬ (I0.card % 2 = 0 ∧ 4 ≤ I0.card ∧ degIn G I0 u = I0.card / 2) :=
      fun h => hunM (Finset.mem_filter.mpr ⟨huI, h⟩)
    clear * - hle hge2 hm; omega
  have hqlo_i0 : 0 < U2Lo.card → 5 ≤ I0.card := by
    intro hpos; obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hle := hU2Lo_deg u hu
    have huI := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    have hge2 : 2 ≤ degIn G I0 u := by rw [← hU2I_deg_eq u huI]; exact (Finset.mem_filter.mp (hU2I_sub_U2 huI)).2
    clear * - hle hge2; omega
  -- Key pigeonhole: every u1 ∈ U2Plus and u2 ∈ U2Plus ∪ U2Mid share a neighbor a ∈ I0!
  have hshare_I0 : ∀ u1 ∈ U2Plus, ∀ u2 ∈ U2Plus ∪ U2Mid, ∃ a ∈ I0, G.Adj u1 a ∧ G.Adj u2 a := by
    intro u1 hu1 u2 hu2
    have hd1 : I0.card / 2 < degIn G I0 u1 := (Finset.mem_filter.mp hu1).2
    have hd2 : I0.card ≤ 2 * degIn G I0 u2 := by
      rcases Finset.mem_union.mp hu2 with h | h
      · have hgt : I0.card / 2 < degIn G I0 u2 := (Finset.mem_filter.mp h).2
        clear * - hgt; omega
      · have he := (Finset.mem_filter.mp h).2
        clear * - he; omega
    have hint := inter_card_ge (Finset.filter_subset (G.Adj u1) I0) (Finset.filter_subset (G.Adj u2) I0)
    have hpos : 0 < (I0.filter (G.Adj u1) ∩ I0.filter (G.Adj u2)).card := by unfold degIn at hd1 hd2; clear * - hd1 hd2 hint; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    exact ⟨a, (Finset.mem_filter.mp ha1).1, (Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2⟩
  -- Step 7: Partition U0 = S2 ⊔ S1 ⊔ S0 by degIn G U2Plus
  let S2 := U0.filter (fun w => 2 ≤ degIn G U2Plus w)
  let S1 := U0.filter (fun w => degIn G U2Plus w = 1)
  let S0 := U0.filter (fun w => degIn G U2Plus w = 0)
  have hdisj_S21 : Disjoint S2 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hdisj_S20 : Disjoint S2 S0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hdisj_S10 : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by clear * - h1 h2; omega
  have hun_U0 : S2 ∪ S1 ∪ S0 = U0 := by
    ext x; simp only [S2, S1, S0, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx; by_cases h0 : degIn G U2Plus x = 0
      · exact Or.inr ⟨hx, h0⟩
      · by_cases h1 : degIn G U2Plus x = 1
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inl (Or.inl ⟨hx, by clear * - h0 h1; omega⟩)
  have hU0_card : S2.card + S1.card + S0.card = U0.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_S20, hdisj_S10⟩)
    rw [hun_U0, Finset.card_union_of_disjoint hdisj_S21] at h1; exact h1.symm
  have hU_sum : U2I.card + U2M.card + U1.card + (S2.card + S1.card + S0.card) = 16 - D := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_U2_U0, hdisj_U1_U0⟩)
    rw [hun_U, Finset.card_union_of_disjoint hdisj_U2_U1, hU2_card, hU_card] at h1
    clear * - h1 hU0_card; omega
  -- Key no-matching for edges in U0 against U2Plus ∪ U2Mid (with at least one end in U2Plus)!
  have hno_match_PM_U0 : ∀ u1 ∈ U2Plus, ∀ u2 ∈ U2Plus ∪ U2Mid, u1 ≠ u2 →
      ∀ w1 ∈ U0, ∀ w2 ∈ U0, G.Adj w1 w2 → G.Adj u1 w1 → ¬ G.Adj u2 w2 := by
    intro u1 hu1 u2 hu2 h12 w1 hw1 w2 hw2 gw12 gu1w1 gu2w2
    obtain ⟨a, haI0, gu1a, gu2a⟩ := hshare_I0 u1 hu1 u2 hu2
    have hu1U : u1 ∈ U := (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp hu1).1)).1
    have hu2U : u2 ∈ U := by
      rcases Finset.mem_union.mp hu2 with h | h
      · exact (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp h).1)).1
      · exact (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp h).1)).1
    have hu1_2 : u1 ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hu1).1
    have hu2_2 : u2 ∈ U2 := by
      rcases Finset.mem_union.mp hu2 with h | h
      · exact hU2I_sub_U2 (Finset.mem_filter.mp h).1
      · exact hU2I_sub_U2 (Finset.mem_filter.mp h).1
    have hnd : [a, u1, w1, w2, u2].Nodup := nodup5
      (fun h => Finset.disjoint_left.mp hdisj_NU (hI0N haI0) (h ▸ hu1U))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hI0N haI0) (h ▸ (Finset.mem_filter.mp hw1).1))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hI0N haI0) (h ▸ (Finset.mem_filter.mp hw2).1))
      (fun h => Finset.disjoint_left.mp hdisj_NU (hI0N haI0) (h ▸ hu2U))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu1_2 (h ▸ hw1))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu1_2 (h ▸ hw2)) h12
      gw12.ne (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2_2 (h.symm ▸ hw1))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2_2 (h.symm ▸ hw2))
    exact hc5 (has_c5_of_nodup a u1 w1 w2 u2 hnd gu1a.symm gu1w1 gw12 gu2w2.symm gu2a)
  -- Immediate corollaries: S2 indep, no edges S2-S1, S1 is P_4-free!
  have hno_S2_S21 : ∀ w1 ∈ S2, ∀ w2 ∈ U0, 1 ≤ degIn G U2Plus w2 → ¬ G.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 hdw2 gw12
    have hdw1 := (Finset.mem_filter.mp hw1).2
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (show 0 < (U2Plus.filter (G.Adj w2)).card by unfold degIn at hdw2; clear * - hdw2; omega)
    obtain ⟨u1, hu1, h12⟩ := exists_mem_not_eq (show 2 ≤ (U2Plus.filter (G.Adj w1)).card by unfold degIn at hdw1; clear * - hdw1; omega) u2
    exact hno_match_PM_U0 u1 (Finset.mem_filter.mp hu1).1 u2 (Finset.mem_union_left _ (Finset.mem_filter.mp hu2).1)
      h12 w1 (Finset.mem_filter.mp hw1).1 w2 hw2 gw12 (Finset.mem_filter.mp hu1).2.symm (Finset.mem_filter.mp hu2).2.symm
  have hS2_indep : ∀ w1 ∈ S2, ∀ w2 ∈ S2, ¬ G.Adj w1 w2 := fun w1 hw1 w2 hw2 =>
    hno_S2_S21 w1 hw1 w2 (Finset.mem_filter.mp hw2).1 (by have := (Finset.mem_filter.mp hw2).2; clear * - this; omega)
  have hS2S1_no : ∀ w1 ∈ S2, ∀ w2 ∈ S1, ¬ G.Adj w1 w2 := fun w1 hw1 w2 hw2 =>
    hno_S2_S21 w1 hw1 w2 (Finset.mem_filter.mp hw2).1 (by have := (Finset.mem_filter.mp hw2).2; clear * - this; omega)
  have hS1_uniq : ∀ w ∈ S1, ∃ pw ∈ U2Plus, G.Adj pw w ∧ ∀ u ∈ U2Plus, G.Adj u w → u = pw := by
    intro w hw
    have h1 := (Finset.mem_filter.mp hw).2
    obtain ⟨pw, hpw⟩ := Finset.card_pos.mp (show 0 < (U2Plus.filter (G.Adj w)).card by unfold degIn at h1; clear * - h1; omega)
    obtain ⟨hpwP, gwpw⟩ := Finset.mem_filter.mp hpw
    refine ⟨pw, hpwP, gwpw.symm, fun u hu guw => ?_⟩
    have heq : U2Plus.filter (G.Adj w) = {pw} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hpw) (by rw [Finset.card_singleton]; unfold degIn at h1; clear * - h1; omega)).symm
    have : u ∈ ({pw} : Finset (Fin 17)) := heq ▸ Finset.mem_filter.mpr ⟨hu, guw.symm⟩
    exact Finset.mem_singleton.mp this
  have hP4_S1 : IsP4Free G S1 := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd gab gbc gcd
    obtain ⟨pa, hpaP, gpaa, _⟩ := hS1_uniq a ha
    obtain ⟨pb, hpbP, gpbb, _⟩ := hS1_uniq b hb
    obtain ⟨pc, hpcP, gpcc, _⟩ := hS1_uniq c hc
    obtain ⟨pd, hpdP, gpdd, _⟩ := hS1_uniq d hd
    have h1 : pa = pb := by by_contra hne; exact hno_match_PM_U0 pa hpaP pb (Finset.mem_union_left _ hpbP) hne a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 gab gpaa gpbb
    have h2 : pb = pc := by by_contra hne; exact hno_match_PM_U0 pb hpbP pc (Finset.mem_union_left _ hpcP) hne b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1 gbc gpbb gpcc
    have h3 : pc = pd := by by_contra hne; exact hno_match_PM_U0 pc hpcP pd (Finset.mem_union_left _ hpdP) hne c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1 gcd gpcc gpdd
    have gpad : G.Adj pa d := (h1.trans (h2.trans h3)) ▸ gpdd
    have hpa2 : pa ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hpaP).1
    have hnd : [pa, a, b, c, d].Nodup := nodup5
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hpa2 (h ▸ (Finset.mem_filter.mp ha).1))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hpa2 (h ▸ (Finset.mem_filter.mp hb).1))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hpa2 (h ▸ (Finset.mem_filter.mp hc).1))
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hpa2 (h ▸ (Finset.mem_filter.mp hd).1))
      hab hac had hbc hbd hcd
    exact hc5 (has_c5_of_nodup pa a b c d hnd gpaa gab gbc gcd gpad.symm)
  obtain ⟨heS1_hi, IS1, hIS1_sub, hIS1_card, hIS1_indep⟩ := p4_free_edge_and_alpha G S1 hP4_S1
  -- Define R0 ⊆ S0 = vertices of S0 adjacent to S2, and edge counts!
  let R0 := S0.filter (fun w => 1 ≤ degIn G S2 w)
  let eS0 := edgeCount G S0
  let eS2S0 := crossEdges G S2 S0
  let eU0 := edgeCount G U0
  let eU1 := edgeCount G U1
  let z := crossEdges G U2 N
  let xp := crossEdges G U2Plus U0
  let xrest := crossEdges G (U2Mid ∪ U2Lo ∪ U2M) U0
  let y := crossEdges G U1 U0
  -- Separate the edges from U2 to U0 once for all subsequent degree sums.
  have hdisj_P_rest : Disjoint U2Plus (U2Mid ∪ U2Lo ∪ U2M) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_PM, hdisj_PL⟩,
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM⟩
  have hun_U2_split : U2Plus ∪ (U2Mid ∪ U2Lo ∪ U2M) = U2 := by
    rw [← hun_U2, ← hun_U2I, ← Finset.union_assoc, ← Finset.union_assoc]
  have hcross_U2_U0 : crossEdges G U2 U0 = xp + xrest := by
    rw [← hun_U2_split, crossEdges_union_left G hdisj_P_rest]
  -- Step 8: Exact edge decomposition of G on Fin 17!
  have hN_U0_no : ∀ x ∈ N, ∀ w ∈ U0, ¬ G.Adj x w := fun x hx w hw gxw => by
    have h0 := (Finset.mem_filter.mp hw).2
    have hpos : 0 < (N.filter (G.Adj w)).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, gxw.symm⟩⟩
    unfold degIn at h0; clear * - hpos h0; omega
  have he_U1_N : crossEdges G U1 N = U1.card := by
    rw [crossEdges_eq_sum_deg]
    calc ∑ u ∈ U1, degIn G N u = ∑ _u ∈ U1, 1 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      _ = U1.card := by simp
  have he_U_split : edgeCount G U = eU1 + xp + xrest + y + eU0 := by
    have h1 := edgeCount_union_disjoint G (Finset.disjoint_union_left.mpr ⟨hdisj_U2_U0, hdisj_U1_U0⟩)
    rw [hun_U] at h1
    have h2 := edgeCount_union_disjoint G hdisj_U2_U1
    rw [edgeCount_indep_eq_zero G hU2_indep, crossEdges_eq_zero G hU2U1_no] at h2
    have h3 : crossEdges G (U2 ∪ U1) U0 = xp + xrest + y := by
      rw [crossEdges_union_left G hdisj_U2_U1, hcross_U2_U0]
    clear * - h1 h2 h3; omega
  have he_tot : edgeCount G Finset.univ = D + (Dp.m2 + 3 * Dp.t3 + (Dp.S.card - Dp.ks)) + z + U1.card + eU1 + xp + xrest + y + eU0 := by
    have h1 := edgeCount_union_disjoint G (Finset.disjoint_union_left.mpr ⟨hdisj_vU, hdisj_NU⟩)
    rw [hun_vNU] at h1
    have h2 := edgeCount_union_disjoint G hdisj_vN
    have hvN : crossEdges G {v} N = D := by
      rw [crossEdges_eq_sum_deg, Finset.sum_singleton]
      unfold degIn; rw [Finset.filter_true_of_mem (fun x hx => (Finset.mem_filter.mp hx).2), hN_card]
    have hv0 : edgeCount G {v} = 0 := edgeCount_indep_eq_zero G fun a ha b hb gab => by
      simp at ha hb; rw [ha, hb] at gab; exact G.loopless.irrefl v gab
    have hcross_vN_U : crossEdges G ({v} ∪ N) U = z + U1.card := by
      rw [crossEdges_union_left G hdisj_vN,
          crossEdges_eq_zero G (fun a ha b hb => by simp at ha; rw [ha]; exact hvU_no b hb),
          crossEdges_comm, ← hun_U,
          crossEdges_union_left G (Finset.disjoint_union_left.mpr ⟨hdisj_U2_U0, hdisj_U1_U0⟩),
          crossEdges_union_left G hdisj_U2_U1,
          crossEdges_eq_zero G (fun w hw x hx gwx => hN_U0_no x hx w hw gwx.symm),
          he_U1_N, zero_add, add_zero]
    rw [Dp.edges_eq] at h2
    clear * - h1 h2 hvN hv0 hcross_vN_U he_U_split; omega
  -- Step 9: Verify ALL remaining hypotheses of `c5_arith_master`!
  -- 9a: z bounds
  have hz_lo : 2 * (U2I.card + U2M.card) ≤ z := by
    rw [← hU2_card]; unfold z; rw [crossEdges_eq_sum_deg]
    calc 2 * U2.card = ∑ _u ∈ U2, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ U2, degIn G N u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  have hz_N : D + 2 * (Dp.m2 + 3 * Dp.t3 + (Dp.S.card - Dp.ks)) + z + U1.card ≤ D * D := by
    have hsumN : ∑ x ∈ N, degIn G Finset.univ x ≤ D * D := by
      calc _ ≤ ∑ _x ∈ N, D := Finset.sum_le_sum fun x _ => hdeg_all x
        _ = D * D := by rw [Finset.sum_const, smul_eq_mul, hN_card]
    have hsplitN : ∑ x ∈ N, degIn G Finset.univ x = D + 2 * (Dp.m2 + 3 * Dp.t3 + (Dp.S.card - Dp.ks)) + z + U1.card := by
      have h1 : ∀ x ∈ N, degIn G Finset.univ x = 1 + degIn G N x + degIn G U x := by
        intro x hx
        have hdisj1 : Disjoint ({v} ∪ N) U := Finset.disjoint_union_left.mpr ⟨hdisj_vU, hdisj_NU⟩
        unfold degIn
        rw [← hun_vNU, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_vN)]
        have hv1 : (({v} : Finset (Fin 17)).filter (G.Adj x)).card = 1 := by
          rw [Finset.filter_true_of_mem (fun y hy => by simp at hy; rw [hy]; exact (Finset.mem_filter.mp hx).2.symm),
              Finset.card_singleton]
        rw [hv1]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have s1 : ∑ _x ∈ N, 1 = D := by simp [hN_card]
      have s2 : ∑ x ∈ N, degIn G N x = 2 * (Dp.m2 + 3 * Dp.t3 + (Dp.S.card - Dp.ks)) := by
        rw [← orderedEdgesIn_eq_sum_deg, ← two_mul_edgeCount, Dp.edges_eq]
      have s3 : ∑ x ∈ N, degIn G U x = z + U1.card := by
        rw [← crossEdges_eq_sum_deg, crossEdges_comm, ← hun_U,
            crossEdges_union_left G (Finset.disjoint_union_left.mpr ⟨hdisj_U2_U0, hdisj_U1_U0⟩),
            crossEdges_union_left G hdisj_U2_U1,
            crossEdges_eq_zero G (fun w hw x hx gwx => hN_U0_no x hx w hw gwx.symm),
            he_U1_N, add_zero]
      clear * - s1 s2 s3; omega
    exact hsplitN ▸ hsumN
  have hz_split : z = crossEdges G U2Plus I0 + crossEdges G U2Mid I0 + crossEdges G U2Lo I0 + 2 * U2M.card := by
    unfold z; rw [← hun_U2, crossEdges_union_left G hdisj_U2IM]
    have hU2I_N : crossEdges G U2I N = crossEdges G U2I I0 := by
      rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg]
      exact Finset.sum_congr rfl fun u hu => hU2I_deg_eq u hu
    have hU2M_N : crossEdges G U2M N = 2 * U2M.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ u ∈ U2M, degIn G N u = ∑ _u ∈ U2M, 2 := Finset.sum_congr rfl fun u hu => (hU2M_deg2 u hu).1
        _ = 2 * U2M.card := by simp [mul_comm]
    rw [hU2I_N, hU2M_N, ← hun_U2I,
        crossEdges_union_left G (Finset.disjoint_union_left.mpr ⟨hdisj_PL, hdisj_ML⟩),
        crossEdges_union_left G hdisj_PM]
  have hz_P_le : crossEdges G U2Plus I0 ≤ U2Plus.card * I0.card := crossEdges_le_mul G U2Plus I0
  have hz_M_le : crossEdges G U2Mid I0 ≤ U2Mid.card * (I0.card / 2) := by
    rw [crossEdges_eq_sum_deg]
    calc ∑ u ∈ U2Mid, degIn G I0 u ≤ ∑ _u ∈ U2Mid, (I0.card / 2) :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.2.2.le
      _ = U2Mid.card * (I0.card / 2) := by simp
  have hz_L_le : crossEdges G U2Lo I0 ≤ U2Lo.card * ((I0.card - 1) / 2) := by
    rw [crossEdges_eq_sum_deg]
    calc ∑ u ∈ U2Lo, degIn G I0 u ≤ ∑ _u ∈ U2Lo, ((I0.card - 1) / 2) := Finset.sum_le_sum fun u hu => hU2Lo_deg u hu
      _ = U2Lo.card * ((I0.card - 1) / 2) := by simp
  have hz_I0_cap : crossEdges G U2I I0 ≤ I0.card * (D - 1) := by
    rw [crossEdges_comm, crossEdges_eq_sum_deg]
    calc ∑ a ∈ I0, degIn G U2I a ≤ ∑ _a ∈ I0, (D - 1) := Finset.sum_le_sum fun a ha => by
          have hdisj1 : Disjoint ({v} : Finset (Fin 17)) (U2I.filter (G.Adj a)) :=
            Finset.disjoint_singleton_left.mpr fun h =>
              Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v)
                (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp h).1)).1
          have hsub : {v} ∪ U2I.filter (G.Adj a) ⊆ Finset.univ.filter (G.Adj a) := by
            intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
            · simp at h1; rw [h1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp (hI0N ha)).2.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp h2).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj1, Finset.card_singleton] at hle
          have hd := hdeg_all a; unfold degIn at hd ⊢; clear * - hd hle; omega
      _ = I0.card * (D - 1) := by simp
  have hz_I0_eq : crossEdges G U2I I0 = crossEdges G U2Plus I0 + crossEdges G U2Mid I0 + crossEdges G U2Lo I0 := by
    rw [← hun_U2I, crossEdges_union_left G (Finset.disjoint_union_left.mpr ⟨hdisj_PL, hdisj_ML⟩),
        crossEdges_union_left G hdisj_PM]
  have hz_I0 : z ≤ min (U2Plus.card * I0.card + U2Mid.card * (I0.card / 2) + U2Lo.card * ((I0.card - 1) / 2)) (I0.card * (D - 1)) + 2 * U2M.card := by clear * - hz_split hz_P_le hz_M_le hz_L_le hz_I0_cap hz_I0_eq; omega
  have hdeg_P_sum : crossEdges G U2Plus I0 + xp ≤ U2Plus.card * D := by
    have hdisj_I0_U0 : Disjoint I0 U0 := Finset.disjoint_of_subset_left hI0N
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_NU)
    calc crossEdges G U2Plus I0 + xp = crossEdges G U2Plus (I0 ∪ U0) :=
          (crossEdges_union_right G hdisj_I0_U0).symm
      _ = ∑ u ∈ U2Plus, degIn G (I0 ∪ U0) u := crossEdges_eq_sum_deg G U2Plus (I0 ∪ U0)
      _ ≤ ∑ _u ∈ U2Plus, D := Finset.sum_le_sum fun u _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg_all u)
      _ = U2Plus.card * D := by simp
  have h2p_le_zP : 2 * U2Plus.card ≤ crossEdges G U2Plus I0 := by
    rw [crossEdges_eq_sum_deg]
    calc 2 * U2Plus.card = ∑ _u ∈ U2Plus, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ U2Plus, degIn G I0 u := Finset.sum_le_sum fun u hu => by
          have huI := (Finset.mem_filter.mp hu).1
          rw [← hU2I_deg_eq u huI]; exact (Finset.mem_filter.mp (hU2I_sub_U2 huI)).2
  have hxp_pD : 2 * U2Plus.card + xp ≤ U2Plus.card * D := by clear * - h2p_le_zP hdeg_P_sum; omega
  have hz_p : z ≤ (U2Plus.card * D - xp) + (U2Mid.card * (I0.card / 2) + U2Lo.card * ((I0.card - 1) / 2) + 2 * U2M.card) := by clear * - hz_split hz_M_le hz_L_le hdeg_P_sum; omega
  have hz_u2D : z + xp + xrest ≤ (U2I.card + U2M.card) * D := by
    have hdisj_N_U0 : Disjoint N U0 := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_NU
    have heq : z + xp + xrest = crossEdges G U2 (N ∪ U0) := by
      rw [crossEdges_union_right G hdisj_N_U0, hcross_U2_U0, add_assoc]
    rw [heq, crossEdges_eq_sum_deg]
    calc ∑ u ∈ U2, degIn G (N ∪ U0) u ≤ ∑ _u ∈ U2, D := Finset.sum_le_sum fun u _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg_all u)
      _ = (U2I.card + U2M.card) * D := by rw [Finset.sum_const, smul_eq_mul, hU2_card]
  -- 9b: S2, S1, S0, U0 alpha & 9-set bounds (via `indep_no_cross_suite`!)
  have hs2_p : 0 < S2.card → 2 ≤ U2Plus.card := by
    intro hpos; obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact (Finset.mem_filter.mp hw).2.trans (degIn_le_card G U2Plus w)
  have hs1_p : 0 < S1.card → 1 ≤ U2Plus.card := by
    intro hpos; obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact (Finset.mem_filter.mp hw).2.ge.trans (degIn_le_card G U2Plus w)
  have hs1_alpha : I0.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) + S2.card + (S1.card + 2) / 3 ≤ 7 := by
    have hd1 : Disjoint IN S2 := Finset.disjoint_of_subset_left hIN_sub
      (Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hdisj_NU)
    have hd2 : Disjoint (IN ∪ S2) IS1 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left hIN_sub
        (Finset.disjoint_of_subset_right (hIS1_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hdisj_NU),
       Finset.disjoint_of_subset_right hIS1_sub hdisj_S21⟩
    have hle := halpha ((IN ∪ S2) ∪ IS1) fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with ha1 | haI <;> rcases Finset.mem_union.mp hb with hb1 | hbI
      · rcases Finset.mem_union.mp ha1 with haN | ha2 <;> rcases Finset.mem_union.mp hb1 with hbN | hb2
        · exact hIN_indep a haN b hbN gab
        · exact hN_U0_no a (hIN_sub haN) b (Finset.mem_filter.mp hb2).1 gab
        · exact hN_U0_no b (hIN_sub hbN) a (Finset.mem_filter.mp ha2).1 gab.symm
        · exact hS2_indep a ha2 b hb2 gab
      · rcases Finset.mem_union.mp ha1 with haN | ha2
        · exact hN_U0_no a (hIN_sub haN) b (Finset.mem_filter.mp (hIS1_sub hbI)).1 gab
        · exact hS2S1_no a ha2 b (hIS1_sub hbI) gab
      · rcases Finset.mem_union.mp hb1 with hbN | hb2
        · exact hN_U0_no b (hIN_sub hbN) a (Finset.mem_filter.mp (hIS1_sub haI)).1 gab.symm
        · exact hS2S1_no b hb2 a (hIS1_sub haI) gab.symm
      · exact hIS1_indep a haI b hbI gab
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hIN_card] at hle; clear * - hle hIS1_card; omega
  have hs2_aN : I0.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) + S2.card ≤ 7 := by clear * - hs1_alpha; omega
  -- Apply `indep_no_cross_suite` to:
  -- (A1) U2Plus ∪ {v} vs S0, (A2) U2Plus ∪ Irest vs S0, (A3) IN vs U0, (A4) U2 ∪ {v} vs U1!
  have hU2P_S0_no : ∀ u ∈ U2Plus, ∀ w ∈ S0, ¬ G.Adj u w := fun u hu w hw guw => by
    have h0 := (Finset.mem_filter.mp hw).2
    have hpos : 0 < (U2Plus.filter (G.Adj w)).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, guw.symm⟩⟩
    unfold degIn at h0; clear * - hpos h0; omega
  have hPv_suite := indep_no_cross_suite G hc5 halpha h9 (A := insert v U2Plus) (B := S0)
    (Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
      Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hU2I_sub_U2)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_U2_U0)⟩)
    (fun a ha b hb gab => by
      rcases Finset.mem_insert.mp ha with rfl | haP <;> rcases Finset.mem_insert.mp hb with rfl | hbP
      · exact G.loopless.irrefl _ gab
      · exact hvU_no b (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp hbP).1)).1 gab
      · exact hvU_no a (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp haP).1)).1 gab.symm
      · exact hU2_indep a (hU2I_sub_U2 (Finset.mem_filter.mp haP).1) b (hU2I_sub_U2 (Finset.mem_filter.mp hbP).1) gab)
    (fun a ha b hb gab => by
      rcases Finset.mem_insert.mp ha with rfl | haP
      · exact hvU_no b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 gab
      · exact hU2P_S0_no a haP b hb gab)
  have hPv_card : (insert v U2Plus).card = U2Plus.card + 1 := by
    rw [Finset.card_insert_of_notMem fun h => Finset.disjoint_left.mp hdisj_vU
      (Finset.mem_singleton_self v) (Finset.mem_filter.mp (hU2I_sub_U2 (Finset.mem_filter.mp h).1)).1]
  rw [hPv_card] at hPv_suite
  have hPR_suite := indep_no_cross_suite G hc5 halpha h9 (A := U2Plus ∪ Irest) (B := S0)
    (Finset.disjoint_union_left.mpr ⟨
      Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hU2I_sub_U2)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_U2_U0),
      Finset.disjoint_of_subset_left hIrestN
        (Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hdisj_NU)⟩)
    (fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with haP | haR <;> rcases Finset.mem_union.mp hb with hbP | hbR
      · exact hU2_indep a (hU2I_sub_U2 (Finset.mem_filter.mp haP).1) b (hU2I_sub_U2 (Finset.mem_filter.mp hbP).1) gab
      · exact hU2I_no_Irest a (Finset.mem_filter.mp haP).1 b hbR gab
      · exact hU2I_no_Irest b (Finset.mem_filter.mp hbP).1 a haR gab.symm
      · exact Dp.Irest_indep a haR b hbR gab)
    (fun a ha b hb gab => by
      rcases Finset.mem_union.mp ha with haP | haR
      · exact hU2P_S0_no a haP b hb gab
      · exact hN_U0_no a (hIrestN haR) b (Finset.mem_filter.mp hb).1 gab)
  have hPR_card : (U2Plus ∪ Irest).card = U2Plus.card + (Dp.m2 + Dp.t3 + (Dp.S.card - Dp.ks)) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans
      (hU2I_sub_U2.trans (Finset.filter_subset _ _))) (Finset.disjoint_of_subset_right hIrestN hdisj_NU.symm)),
      Dp.Irest_card]
  rw [hPR_card] at hPR_suite
  have hNU0_suite := indep_no_cross_suite G hc5 halpha h9 (A := IN) (B := U0)
    (Finset.disjoint_of_subset_left hIN_sub (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_NU))
    hIN_indep (fun a ha b hb => hN_U0_no a (hIN_sub ha) b hb)
  rw [hIN_card, ← hU0_card] at hNU0_suite
  have hU2U1_suite := indep_no_cross_suite G hc5 halpha h9 (A := insert v U2) (B := U1)
    (Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (Finset.mem_filter.mp h).1,
      hdisj_U2_U1⟩)
    (fun a ha b hb gab => by
      rcases Finset.mem_insert.mp ha with rfl | ha2 <;> rcases Finset.mem_insert.mp hb with rfl | hb2
      · exact G.loopless.irrefl _ gab
      · exact hvU_no b (Finset.mem_filter.mp hb2).1 gab
      · exact hvU_no a (Finset.mem_filter.mp ha2).1 gab.symm
      · exact hU2_indep a ha2 b hb2 gab)
    (fun a ha b hb gab => by
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · exact hvU_no b (Finset.mem_filter.mp hb).1 gab
      · exact hU2U1_no a ha2 b hb gab)
  have hU2v_card : (insert v U2).card = U2I.card + U2M.card + 1 := by
    rw [Finset.card_insert_of_notMem fun h => Finset.disjoint_left.mp hdisj_vU (Finset.mem_singleton_self v) (Finset.mem_filter.mp h).1,
        hU2_card]
  rw [hU2v_card] at hU2U1_suite
  -- 9c: Three 9-set kills (`h9_uI6`, `h9_p5t3`, `h9_u1K3`)!
  have h9_uI6 : ¬ (U2I.card = 6 ∧ (1 ≤ Dp.m2 ∨ 1 ≤ Dp.t3) ∧ 1 ≤ S0.card ∧ U2Mid.card + U2Lo.card ≤ 1) := by
    rintro ⟨huI6, hmt, hs01, hq1⟩
    have hex_edge : ∃ a ∈ M ∪ T, ∃ b ∈ M ∪ T, a ≠ b := by
      rcases hmt with hm | ht
      · obtain ⟨a, ha, b, hb, gab⟩ := Dp.has_edge_of_m2 hm
        exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, gab.ne⟩
      · obtain ⟨a, ha, b, hb, _, _, hab, _, _, _, _, _⟩ := Dp.has_k3_of_t3 ht
        exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, hab⟩
    obtain ⟨a, haMT, b, hbMT, hab⟩ := hex_edge
    obtain ⟨w, hwS0⟩ := Finset.card_pos.mp (by clear * - hs01; omega : 0 < S0.card)
    have hMT_sub_N : M ∪ T ⊆ N := Finset.union_subset hMN hTN
    have hdisj_I_ab : Disjoint U2I {a, b} := by
      rw [Finset.disjoint_right]; intro x hx hxI
      simp at hx; rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj_NU (hMT_sub_N haMT) (Finset.mem_filter.mp (hU2I_sub_U2 hxI)).1
      · exact Finset.disjoint_left.mp hdisj_NU (hMT_sub_N hbMT) (Finset.mem_filter.mp (hU2I_sub_U2 hxI)).1
    have hdisj_w : Disjoint (U2I ∪ {a, b}) {w} := Finset.disjoint_singleton_right.mpr fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hdisj_U2_U0 (hU2I_sub_U2 h1) (Finset.mem_filter.mp hwS0).1
      · simp at h2; rcases h2 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_NU (hMT_sub_N haMT) (Finset.mem_filter.mp (Finset.mem_filter.mp hwS0).1).1
        · exact Finset.disjoint_left.mp hdisj_NU (hMT_sub_N hbMT) (Finset.mem_filter.mp (Finset.mem_filter.mp hwS0).1).1
    have h9card : ((U2I ∪ {a, b}) ∪ {w}).card = 9 := by
      rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_I_ab,
          Finset.card_pair hab, Finset.card_singleton, huI6]
    have h3 := h9 _ h9card
    have hno_I_ab : ∀ u ∈ U2I, ∀ x ∈ ({a, b} : Finset (Fin 17)), ¬ G.Adj u x := fun u hu x hx gux => by
      have hxI0 := (Finset.mem_filter.mp hu).2 x (by simp at hx; rcases hx with rfl | rfl <;> exact hMT_sub_N ‹_›) gux
      have hxMT : x ∈ M ∪ T := by simp at hx; rcases hx with rfl | rfl <;> assumption
      exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨Dp.disj_I0_M, Dp.disj_I0_T⟩) hxI0 hxMT
    have he_ab : edgeCount G {a, b} ≤ 1 := by
      have := edgeCount_le_choose2 G {a, b}; rw [Finset.card_pair hab] at this; clear * - this; omega
    have hcross_w : crossEdges G (U2I ∪ {a, b}) {w} ≤ 1 := by
      rw [crossEdges_union_left G hdisj_I_ab,
          crossEdges_eq_zero G (S := {a, b}) (fun x hx y hy gxy => by
            simp at hy; rw [hy] at gxy
            have hxMT : x ∈ M ∪ T := by simp at hx; rcases hx with rfl | rfl <;> assumption
            exact hN_U0_no x (hMT_sub_N hxMT) w (Finset.mem_filter.mp hwS0).1 gxy),
          add_zero, ← hun_U2I,
          crossEdges_union_left G (Finset.disjoint_union_left.mpr ⟨hdisj_PL, hdisj_ML⟩),
          crossEdges_union_left G hdisj_PM,
          crossEdges_eq_zero G (fun u hu y hy guy => by simp at hy; rw [hy] at guy; exact hU2P_S0_no u hu w hwS0 guy)]
      have h1 := crossEdges_le_mul G U2Mid {w}
      have h2 := crossEdges_le_mul G U2Lo {w}
      simp at h1 h2; clear * - h1 h2 hq1; omega
    have he9 := edgeCount_union_disjoint G hdisj_w
    have he9' := edgeCount_union_disjoint G hdisj_I_ab
    rw [edgeCount_indep_eq_zero G (fun x hx y hy => hU2_indep x (hU2I_sub_U2 hx) y (hU2I_sub_U2 hy)),
        crossEdges_eq_zero G hno_I_ab] at he9'
    have hew0 : edgeCount G {w} = 0 := edgeCount_indep_eq_zero G fun x hx y hy gxy => by
      simp at hx hy; rw [hx, hy] at gxy; exact G.loopless.irrefl w gxy
    clear * - he9 he9' hew0 hcross_w he_ab h3; omega
  have h9_p5t3 : ¬ (5 ≤ U2Plus.card ∧ 1 ≤ Dp.t3 ∧ U1.card = 1 ∧ 1 ≤ S0.card) := by
    rintro ⟨hp5, ht31, hu11, hs01⟩
    obtain ⟨P5, hP5P, hP5_card⟩ := Finset.exists_subset_card_eq hp5
    obtain ⟨x1, hx1U1⟩ := Finset.card_pos.mp (by clear * - hu11; omega : 0 < U1.card)
    obtain ⟨nx, hnxN, _, hnx_uniq⟩ := hU1_uniq x1 hx1U1
    obtain ⟨a, haT, b, hbT, c, hcT, hab, hac, hbc, _, _, _⟩ := Dp.has_k3_of_t3 ht31
    have hex2 : ∃ y1 ∈ T, ∃ y2 ∈ T, y1 ≠ y2 ∧ y1 ≠ nx ∧ y2 ≠ nx := by
      by_cases h1 : a = nx
      · exact ⟨b, hbT, c, hcT, hbc, h1 ▸ hab.symm, h1 ▸ hac.symm⟩
      · by_cases h2 : b = nx
        · exact ⟨a, haT, c, hcT, hac, h1, h2 ▸ hbc.symm⟩
        · exact ⟨a, haT, b, hbT, hab, h1, h2⟩
    obtain ⟨y1, hy1T, y2, hy2T, hy12, hy1n, hy2n⟩ := hex2
    obtain ⟨w, hwS0⟩ := Finset.card_pos.mp (by clear * - hs01; omega : 0 < S0.card)
    have hP5_U2I : P5 ⊆ U2I := hP5P.trans (Finset.filter_subset _ _)
    have hP5_U2 : P5 ⊆ U2 := hP5_U2I.trans hU2I_sub_U2
    have hd1 : Disjoint P5 {y1, y2} := by
      rw [Finset.disjoint_right]; intro x hx hxP
      simp at hx; rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj_NU (hTN hy1T) (Finset.mem_filter.mp (hP5_U2 hxP)).1
      · exact Finset.disjoint_left.mp hdisj_NU (hTN hy2T) (Finset.mem_filter.mp (hP5_U2 hxP)).1
    have hd2 : Disjoint (P5 ∪ {y1, y2}) {x1, w} := by
      rw [Finset.disjoint_right]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases Finset.mem_union.mp hz2 with hP | hT
      · rcases hz1 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_U2_U1 (hP5_U2 hP) hx1U1
        · exact Finset.disjoint_left.mp hdisj_U2_U0 (hP5_U2 hP) (Finset.mem_filter.mp hwS0).1
      · simp at hT; rcases hT with rfl | rfl <;> rcases hz1 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_NU (hTN hy1T) (Finset.mem_filter.mp hx1U1).1
        · exact Finset.disjoint_left.mp hdisj_NU (hTN hy1T) (Finset.mem_filter.mp (Finset.mem_filter.mp hwS0).1).1
        · exact Finset.disjoint_left.mp hdisj_NU (hTN hy2T) (Finset.mem_filter.mp hx1U1).1
        · exact Finset.disjoint_left.mp hdisj_NU (hTN hy2T) (Finset.mem_filter.mp (Finset.mem_filter.mp hwS0).1).1
    have hx1w : x1 ≠ w := fun h => Finset.disjoint_left.mp hdisj_U1_U0 hx1U1 (h ▸ (Finset.mem_filter.mp hwS0).1)
    have h9card : ((P5 ∪ {y1, y2}) ∪ {x1, w}).card = 9 := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          hP5_card, Finset.card_pair hy12, Finset.card_pair hx1w]
    have h3 := h9 _ h9card
    have he_py : edgeCount G (P5 ∪ {y1, y2}) ≤ 1 := by
      have hu := edgeCount_union_disjoint G hd1
      rw [edgeCount_indep_eq_zero G (fun a ha b hb => hU2_indep a (hP5_U2 ha) b (hP5_U2 hb)),
          crossEdges_eq_zero G (fun u huP x hx => by
            have hxT : x ∈ T := by simp at hx; rcases hx with rfl | rfl <;> assumption
            exact hU2_no_T u (hP5_U2 huP) x hxT)] at hu
      have := edgeCount_le_choose2 G {y1, y2}; rw [Finset.card_pair hy12] at this; clear * - this hu; omega
    have hcross0 : crossEdges G (P5 ∪ {y1, y2}) {x1, w} = 0 := by
      refine crossEdges_eq_zero G fun a ha b hb gab => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases Finset.mem_union.mp ha with haP | haT
      · rcases hb with heq | heq <;> subst b
        · exact hU2U1_no a (hP5_U2 haP) x1 hx1U1 gab
        · exact hU2P_S0_no a (hP5P haP) w hwS0 gab
      · simp at haT
        rcases haT with ha' | ha' <;> subst a <;> rcases hb with hb' | hb' <;> subst b
        · exact hy1n (hnx_uniq y1 (hTN hy1T) gab.symm)
        · exact hN_U0_no y1 (hTN hy1T) w (Finset.mem_filter.mp hwS0).1 gab
        · exact hy2n (hnx_uniq y2 (hTN hy2T) gab.symm)
        · exact hN_U0_no y2 (hTN hy2T) w (Finset.mem_filter.mp hwS0).1 gab
    have he_xw : edgeCount G {x1, w} ≤ 1 := by
      have := edgeCount_le_choose2 G {x1, w}; rw [Finset.card_pair hx1w] at this; clear * - this; omega
    have hu := edgeCount_union_disjoint G hd2
    clear * - hu he_py he_xw hcross0 h3; omega
  have h9_u1K3 : ¬ (U2I.card + U1.card = 7 ∧ 1 ≤ Dp.t3 ∧ U1.card = 2 ∧ eU1 = 1) := by
    rintro ⟨hsum7, ht31, hu12, heU1_1⟩
    obtain ⟨x1, hx1U1, x2, hx2U1, hx12⟩ := exists_two_of_card_ge_two (by clear * - hu12; omega : 2 ≤ U1.card)
    have hU1_eq : U1 = {x1, x2} := (Finset.eq_of_subset_of_card_le
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hx12, hu12])).symm
    have gx12 : G.Adj x1 x2 := by
      have hcl := clique_of_edgeCount_eq_choose2 G (B := U1) (by rw [hu12]; exact heU1_1)
      exact hcl x1 hx1U1 x2 hx2U1 hx12
    obtain ⟨nx, hnxN, gx1n, hnx1_uniq⟩ := hU1_uniq x1 hx1U1
    obtain ⟨nx2, hnx2N, gx2n, hnx2_uniq⟩ := hU1_uniq x2 hx2U1
    have hnx_eq : nx = nx2 := hU1_edge_same_N x1 hx1U1 x2 hx2U1 gx12 nx hnxN nx2 hnx2N gx1n gx2n
    obtain ⟨a, haT, b, hbT, c, hcT, hab, hac, hbc, _, _, _⟩ := Dp.has_k3_of_t3 ht31
    have hex2 : ∃ y1 ∈ T, ∃ y2 ∈ T, y1 ≠ y2 ∧ y1 ≠ nx ∧ y2 ≠ nx := by
      by_cases h1 : a = nx
      · exact ⟨b, hbT, c, hcT, hbc, h1 ▸ hab.symm, h1 ▸ hac.symm⟩
      · by_cases h2 : b = nx
        · exact ⟨a, haT, c, hcT, hac, h1, h2 ▸ hbc.symm⟩
        · exact ⟨a, haT, b, hbT, hab, h1, h2⟩
    obtain ⟨y1, hy1T, y2, hy2T, hy12, hy1n, hy2n⟩ := hex2
    have hd1 : Disjoint U2I U1 := Finset.disjoint_of_subset_left hU2I_sub_U2 hdisj_U2_U1
    have hd2 : Disjoint (U2I ∪ U1) {y1, y2} := by
      rw [Finset.disjoint_right]; intro z hz hzU
      have hzN : z ∈ N := by simp at hz; rcases hz with rfl | rfl <;> exact hTN ‹_›
      rcases Finset.mem_union.mp hzU with hI | h1
      · exact Finset.disjoint_left.mp hdisj_NU hzN (Finset.mem_filter.mp (hU2I_sub_U2 hI)).1
      · exact Finset.disjoint_left.mp hdisj_NU hzN (Finset.mem_filter.mp h1).1
    have h9card : ((U2I ∪ U1) ∪ {y1, y2}).card = 9 := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_pair hy12]; clear * - hsum7; omega
    have h3 := h9 _ h9card
    have hcross0 : crossEdges G (U2I ∪ U1) {y1, y2} = 0 := by
      refine crossEdges_eq_zero G fun u hu z hz guz => ?_
      simp at hz
      rcases Finset.mem_union.mp hu with huI | hu1
      · rcases hz with heq | heq <;> subst z
        · exact hU2_no_T u (hU2I_sub_U2 huI) y1 hy1T guz
        · exact hU2_no_T u (hU2I_sub_U2 huI) y2 hy2T guz
      · rw [hU1_eq] at hu1; simp at hu1
        rcases hu1 with heq | heq <;> subst u <;> rcases hz with hz' | hz' <;> subst z
        · exact hy1n (hnx1_uniq y1 (hTN hy1T) guz)
        · exact hy2n (hnx1_uniq y2 (hTN hy2T) guz)
        · exact hy1n ((hnx2_uniq y1 (hTN hy1T) guz).trans hnx_eq.symm)
        · exact hy2n ((hnx2_uniq y2 (hTN hy2T) guz).trans hnx_eq.symm)
    have he1 := edgeCount_union_disjoint G hd2
    have he2 := edgeCount_union_disjoint G hd1
    rw [edgeCount_indep_eq_zero G (fun a ha b hb => hU2_indep a (hU2I_sub_U2 ha) b (hU2I_sub_U2 hb)),
        crossEdges_eq_zero G (fun a ha b hb => hU2U1_no a (hU2I_sub_U2 ha) b hb)] at he2
    have he_y : edgeCount G {y1, y2} ≤ 1 := by
      have := edgeCount_le_choose2 G {y1, y2}; rw [Finset.card_pair hy12] at this; clear * - this; omega
    clear * - he1 he2 he_y hcross0 h3 heU1_1; omega
  -- 9d: R0, eS2S0, eU0, xp, degree bounds!
  have hr_le : R0.card ≤ (if 0 < S2.card then S0.card else 0) := by
    split_ifs with hs2
    · exact Finset.card_le_card (Finset.filter_subset _ _)
    · have hS2e : S2 = ∅ := Finset.card_eq_zero.mp (by clear * - hs2; omega)
      have hR0e : R0 = ∅ := Finset.filter_eq_empty_iff.mpr fun w _ h => by
        rw [hS2e] at h; unfold degIn at h; simp at h
      rw [hR0e]; rfl
  have heS2S0_eq_R0 : eS2S0 = crossEdges G S2 R0 := by
    unfold eS2S0; rw [crossEdges_comm, crossEdges_eq_sum_deg, crossEdges_comm, crossEdges_eq_sum_deg]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w hwS0 hwnR0 => ?_
    simp only [R0, Finset.mem_filter, not_and] at hwnR0
    have := hwnR0 hwS0; clear * - this; omega
  have heS2S0_lo : R0.card ≤ eS2S0 := by
    rw [heS2S0_eq_R0, crossEdges_comm, crossEdges_eq_sum_deg]
    calc R0.card = ∑ _w ∈ R0, 1 := by simp
      _ ≤ ∑ w ∈ R0, degIn G S2 w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
  have heS2S0_hi : eS2S0 ≤ S2.card * R0.card := heS2S0_eq_R0 ▸ crossEdges_le_mul G S2 R0
  have heU0_eq_split : eU0 = edgeCount G S1 + eS0 + crossEdges G S1 S0 + eS2S0 := by
    have h1 := edgeCount_union_disjoint G (Finset.disjoint_union_left.mpr ⟨hdisj_S20, hdisj_S10⟩)
    rw [hun_U0, crossEdges_union_left G hdisj_S21] at h1
    have h2 := edgeCount_union_disjoint G hdisj_S21
    rw [edgeCount_indep_eq_zero G hS2_indep, crossEdges_eq_zero G hS2S1_no] at h2
    clear * - h1 h2; omega
  have heU0_lo : eS0 + eS2S0 ≤ eU0 := by clear * - heU0_eq_split; omega
  have heU0_sum : eU0 ≤ (if S1.card ≤ 1 then 0 else if S1.card = 2 then 1 else if S1.card = 4 then 3 else S1.card) + eS0 + S1.card * S0.card + eS2S0 := by
    have := crossEdges_le_mul G S1 S0; clear * - heU0_eq_split heS1_hi this; omega
  have hxp_eq : xp = crossEdges G U2Plus S2 + S1.card := by
    unfold xp; rw [← hun_U0,
      crossEdges_union_right G (Finset.disjoint_union_left.mpr ⟨hdisj_S20, hdisj_S10⟩),
      crossEdges_union_right G hdisj_S21,
      crossEdges_eq_zero G hU2P_S0_no, add_zero]
    have hS1_P : crossEdges G U2Plus S1 = S1.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_deg]
      calc ∑ w ∈ S1, degIn G U2Plus w = ∑ _w ∈ S1, 1 := Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
        _ = S1.card := by simp
    clear * - hS1_P; omega
  have hxp_lo : 2 * S2.card + S1.card ≤ xp := by
    rw [hxp_eq, crossEdges_comm, crossEdges_eq_sum_deg]
    have : 2 * S2.card ≤ ∑ w ∈ S2, degIn G U2Plus w := by
      calc 2 * S2.card = ∑ _w ∈ S2, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ S2, degIn G U2Plus w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    clear * - this; omega
  have hxp_hi : xp ≤ U2Plus.card * S2.card + S1.card := by
    have := crossEdges_le_mul G U2Plus S2; clear * - this hxp_eq; omega
  have hdeg_u0 : 2 * eU0 + xp + xrest + y ≤ (S2.card + S1.card + S0.card) * D := by
    have hdisj_U2_U1' : Disjoint U2 U1 := hdisj_U2_U1
    have hdisj_U0_rest : Disjoint U0 (U2 ∪ U1) := Finset.disjoint_union_right.mpr ⟨hdisj_U2_U0.symm, hdisj_U1_U0.symm⟩
    have hsum : 2 * eU0 + xp + xrest + y = ∑ w ∈ U0, degIn G (U0 ∪ (U2 ∪ U1)) w := by
      have h1 : ∀ w ∈ U0, degIn G (U0 ∪ (U2 ∪ U1)) w = degIn G U0 w + degIn G (U2 ∪ U1) w := fun w _ => by
        unfold degIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_U0_rest)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← orderedEdgesIn_eq_sum_deg, ← two_mul_edgeCount,
          ← crossEdges_eq_sum_deg, crossEdges_comm, crossEdges_union_left G hdisj_U2_U1',
          hcross_U2_U0]
      clear * -; omega
    rw [hsum]
    calc ∑ w ∈ U0, degIn G (U0 ∪ (U2 ∪ U1)) w ≤ ∑ _w ∈ U0, D := Finset.sum_le_sum fun w _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg_all w)
      _ = (S2.card + S1.card + S0.card) * D := by rw [Finset.sum_const, smul_eq_mul, hU0_card]
  have hdeg_u1 : 2 * eU1 + y ≤ U1.card * (D - 1) := by
    have hsum : 2 * eU1 + y + U1.card ≤ U1.card * D := by
      have hdisj_1 : Disjoint U1 U0 := hdisj_U1_U0
      have hdisj_2 : Disjoint (U1 ∪ U0) N := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_NU.symm,
         Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_NU.symm⟩
      have heq : 2 * eU1 + y + U1.card = ∑ u ∈ U1, degIn G ((U1 ∪ U0) ∪ N) u := by
        have h1 : ∀ u ∈ U1, degIn G ((U1 ∪ U0) ∪ N) u = degIn G U1 u + degIn G U0 u + degIn G N u := fun u _ => by
          unfold degIn; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_2),
            Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_1)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← orderedEdgesIn_eq_sum_deg, ← two_mul_edgeCount, ← crossEdges_eq_sum_deg,
            ← crossEdges_eq_sum_deg, he_U1_N]
      rw [heq]
      calc ∑ u ∈ U1, degIn G ((U1 ∪ U0) ∪ N) u ≤ ∑ _u ∈ U1, D := Finset.sum_le_sum fun u _ =>
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg_all u)
        _ = U1.card * D := by simp
    have : U1.card * (D - 1) = U1.card * D - U1.card := by rw [Nat.mul_sub, mul_one]
    clear * - this hsum; omega
  have hxrest_deg : xrest ≤ (U2Mid.card + U2Lo.card + U2M.card) * (D - 2) := by
    let R2 := U2Mid ∪ U2Lo ∪ U2M
    have hR2_card : R2.card = U2Mid.card + U2Lo.card + U2M.card := by
      have hd1 : Disjoint U2Mid U2Lo := hdisj_ML
      have hd2 : Disjoint (U2Mid ∪ U2Lo) U2M := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM,
         Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj_U2IM⟩
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hR2_sub_U2 : R2 ⊆ U2 := Finset.union_subset
      (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2)
        ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hU2I_sub_U2)) hU2M_sub_U2
    have hdisj_NU0 : Disjoint N U0 := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_NU
    unfold xrest; rw [crossEdges_eq_sum_deg]
    calc ∑ u ∈ R2, degIn G U0 u ≤ ∑ _u ∈ R2, (D - 2) := Finset.sum_le_sum fun u hu => by
          have h2 : 2 ≤ degIn G N u := (Finset.mem_filter.mp (hR2_sub_U2 hu)).2
          have hsum : degIn G N u + degIn G U0 u ≤ D := by
            have heq : degIn G (N ∪ U0) u = degIn G N u + degIn G U0 u := by
              unfold degIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_NU0)]
            exact heq ▸ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg_all u)
          clear * - hsum h2; omega
      _ = (U2Mid.card + U2Lo.card + U2M.card) * (D - 2) := by rw [Finset.sum_const, smul_eq_mul, hR2_card]
  have hxrest_ex : eU0 + xp + xrest ≤ exC5 (U2I.card + U2M.card + (S2.card + S1.card + S0.card)) := by
    have h1 := edgeCount_union_disjoint G hdisj_U2_U0
    rw [edgeCount_indep_eq_zero G hU2_indep, hcross_U2_U0] at h1
    have hcard : (U2 ∪ U0).card = U2I.card + U2M.card + (S2.card + S1.card + S0.card) := by
      rw [Finset.card_union_of_disjoint hdisj_U2_U0, hU2_card, hU0_card]
    have hle := ex_c5_le' G hc5 (U2 ∪ U0) (by clear * - hcard hU_sum hD6; omega)
    rw [hcard] at hle; clear * - h1 hle; omega
  have hy_exU : eU1 + eU0 + xp + xrest + y ≤ exC5 (16 - D) := by
    have hle := ex_c5_le' G hc5 U (by clear * - hU_card hD6; omega)
    rw [hU_card, he_U_split] at hle; clear * - hle; omega
  -- 9e: Clique U0 bounds (`hK4_s`, `hK3_s`, `hK2_s`, `hxp_K4`, `hxp_K3`, `hxp_K2`)!
  have hclique_s : IsClique G U0 → S2.card ≤ 1 ∧ (S2.card = 1 → S1.card = 0) := by
    intro hcl
    have hno_21 : ∀ w1 ∈ S2, ∀ w2 ∈ U0, w1 ≠ w2 → degIn G U2Plus w2 = 0 := by
      intro w1 hw1 w2 hw2 h12
      by_contra hpos
      exact hno_S2_S21 w1 hw1 w2 hw2 (by clear * - hpos; omega) (hcl w1 (Finset.mem_filter.mp hw1).1 w2 hw2 h12)
    constructor
    · by_contra hgt
      obtain ⟨w1, hw1, w2, hw2, h12⟩ := exists_two_of_card_ge_two (by clear * - hgt; omega : 2 ≤ S2.card)
      have h0 := hno_21 w1 hw1 w2 (Finset.mem_filter.mp hw2).1 h12
      have h2 := (Finset.mem_filter.mp hw2).2; clear * - h0 h2; omega
    · intro hs21; by_contra hs1pos
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by clear * - hs21; omega : 0 < S2.card)
      obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by clear * - hs1pos; omega : 0 < S1.card)
      have h12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hdisj_S21 hw1 (h ▸ hw2)
      have h0 := hno_21 w1 hw1 w2 (Finset.mem_filter.mp hw2).1 h12
      have h1 := (Finset.mem_filter.mp hw2).2; clear * - h0 h1; omega
  have hK4_s : S2.card + S1.card + S0.card = 4 → eU0 = 6 → S2.card ≤ 1 ∧ (S2.card = 1 → S1.card = 0) := fun h4 h6 =>
    hclique_s (clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h4]; exact h6))
  have hK3_s : S2.card + S1.card + S0.card = 3 → eU0 = 3 → S2.card ≤ 1 ∧ (S2.card = 1 → S1.card = 0) := fun h3 h3e =>
    hclique_s (clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h3]; exact h3e))
  have hK2_s : S2.card + S1.card + S0.card = 2 → eU0 = 1 → S2.card ≤ 1 ∧ (S2.card = 1 → S1.card = 0) := fun h2 h1e =>
    hclique_s (clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h2]; exact h1e))
  -- General clique U0 + U2Plus (and U2Plus ∪ U2Mid when xp ≥ 1) bound!
  have hdeg_in_U0_clique : ∀ k : ℕ, U0.card = k → IsClique G U0 → ∀ w ∈ U0, ∀ A : Finset (Fin 17), Disjoint A U0 →
      degIn G A w ≤ D - (k - 1) := by
    intro k hk hcl w hw A hdisjA
    have hdisj1 : Disjoint (U0.erase w) (A.filter (G.Adj w)) :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjA.symm)
    have hsub : U0.erase w ∪ A.filter (G.Adj w) ⊆ Finset.univ.filter (G.Adj w) := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨hxw, hxU⟩ := Finset.mem_erase.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcl w hw x hxU hxw.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp h2).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_erase_of_mem hw, hk] at hle
    have hd := hdeg_all w; unfold degIn at hd ⊢; clear * - hd hle; omega
  have hxp_clique : ∀ k : ℕ, U0.card = k → IsClique G U0 →
      xp ≤ (if U2Plus.card = 0 then 0 else max (min U2Plus.card (D - (k - 1))) k) := by
    intro k hk hcl
    split_ifs with hp0
    · have hPe : U2Plus = ∅ := Finset.card_eq_zero.mp hp0
      unfold xp; rw [hPe]; simp [crossEdges]
    · have hdisjPU0 : Disjoint U2Plus U0 := Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hU2I_sub_U2) hdisj_U2_U0
      have hle := cross_no_matching_all G (A := U2Plus) (B := U0)
        (fun a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 g1 g2 =>
          hno_match_PM_U0 a1 ha1 a2 (Finset.mem_union_left _ ha2) h12 b1 hb1 b2 hb2 (hcl b1 hb1 b2 hb2 hb12) g1 g2)
        (cap := D - (k - 1)) (fun b hb => hdeg_in_U0_clique k hk hcl b hb U2Plus hdisjPU0)
      rw [hk] at hle; exact hle
  have hxp_K4 : S2.card + S1.card + S0.card = 4 → eU0 = 6 → xp ≤ min U2Plus.card (D - 3) := by
    intro h4 h6
    have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h4]; exact h6)
    have hdisjPU0 : Disjoint U2Plus U0 := Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hU2I_sub_U2) hdisj_U2_U0
    by_cases hxp0 : xp = 0
    · clear * - hxp0; omega
    · have hpos : 0 < ((U2Plus ×ˢ U0).filter (fun q => G.Adj q.1 q.2)).card := by unfold xp crossEdges at hxp0; clear * - hxp0; omega
      obtain ⟨⟨u0', w0⟩, hmem⟩ := Finset.card_pos.mp hpos
      obtain ⟨hPU, guw⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hu0P, hw0U⟩ := Finset.mem_product.mp hPU
      -- Since U0 is K_4, u0' has ONLY w0 as neighbor in U0, so ALL of U2Plus can ONLY touch w0!
      have hzero : ∀ w ∈ U0, w ≠ w0 → degIn G U2Plus w = 0 := by
        intro w hw hne
        unfold degIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu gwu
        by_cases huu0 : u = u0'
        · subst u
          have h1 : degIn G U0 u0' ≤ 1 := degG_le_one_of_clique4 hc5 (hU0_card.symm.trans h4) hcl
            (fun h => Finset.disjoint_left.mp hdisjPU0 hu0P h)
          have h2 : 2 ≤ degIn G U0 u0' := by
            have hs : ({w0, w} : Finset (Fin 17)) ⊆ U0.filter (G.Adj u0') := fun z hz => by
              simp at hz; rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hw0U, guw⟩
              · exact Finset.mem_filter.mpr ⟨hw, gwu.symm⟩
            have hc := Finset.card_le_card hs; rw [Finset.card_pair hne.symm] at hc; exact hc
          clear * - h1 h2; omega
        · exact hno_match_PM_U0 u0' hu0P u (Finset.mem_union_left _ hu) (Ne.symm huu0)
            w0 hw0U w hw (hcl w0 hw0U w hw hne.symm) guw gwu.symm
      have heq : xp = degIn G U2Plus w0 := by
        unfold xp; rw [crossEdges_comm, crossEdges_eq_sum_deg, Finset.sum_eq_single w0]
        · intro w hw hne; exact hzero w hw hne
        · intro h; exact absurd hw0U h
      rw [heq]
      exact le_min (degIn_le_card G U2Plus w0) (hdeg_in_U0_clique 4 (by clear * - h4 hU0_card; omega) hcl w0 hw0U U2Plus hdisjPU0)
  have hxp_K3 : S2.card + S1.card + S0.card = 3 → eU0 = 3 → xp ≤ (if U2Plus.card = 0 then 0 else max (min U2Plus.card (D - 2)) 3) := fun h3 h3e =>
    hxp_clique 3 (by clear * - h3 hU0_card; omega) (clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h3]; exact h3e))
  have hxp_K2 : S2.card + S1.card + S0.card = 2 → eU0 = 1 → xp ≤ (if U2Plus.card = 0 then 0 else max (min U2Plus.card (D - 1)) 2) := fun h2 h1e =>
    hxp_clique 2 (by clear * - h2 hU0_card; omega) (clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h2]; exact h1e))
  -- 9f: `all_share` pigeonhole witness (`∃ u* ∈ U2Plus` complete to `S2`)!
  have hall_share_witness : 2 ≤ S2.card → U2Plus.card * (S2.card - 1) < xp - S1.card → ∃ ustar ∈ U2Plus, ∀ z ∈ S2, G.Adj ustar z := by
    intro hs2 hlt
    by_contra hnone; push Not at hnone
    have hle : crossEdges G U2Plus S2 ≤ U2Plus.card * (S2.card - 1) := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ u ∈ U2Plus, degIn G S2 u ≤ ∑ _u ∈ U2Plus, (S2.card - 1) := Finset.sum_le_sum fun u hu => by
            obtain ⟨z, hzS2, hna⟩ := hnone u hu
            have hsub : S2.filter (G.Adj u) ⊆ S2.erase z := fun w hw => by
              obtain ⟨hw2, guw⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_erase.mpr ⟨fun h => hna (h ▸ guw), hw2⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hzS2] at hc; exact hc
        _ = U2Plus.card * (S2.card - 1) := by simp
    clear * - hle hxp_eq hlt; omega
  have hL2_share : 2 ≤ S2.card → U2Plus.card * (S2.card - 1) < xp - S1.card → S0.card = 2 → eS0 = 1 → eS2S0 ≤ max S2.card 2 := by
    intro hs2 hlt hs02 heS01
    obtain ⟨ustar, hustarP, hustarS2⟩ := hall_share_witness hs2 hlt
    have hclS0 : IsClique G S0 := clique_of_edgeCount_eq_choose2 G (by rw [hs02]; exact heS01)
    have hu2 : ustar ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hustarP).1
    have hle := cross_common_nbr_clique_le G hc5 hdisj_S20 hclS0
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (Finset.mem_filter.mp h).1)
      (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (Finset.mem_filter.mp h).1) hustarS2
    rw [hs02] at hle; exact hle
  -- 9g: `hxrest_st : xrest ≤ xrestStruct ...`!
  have hxrest_split : xrest = crossEdges G U2Mid U0 + crossEdges G U2Lo U0 + crossEdges G U2M U0 := by
    unfold xrest
    have hd1 : Disjoint (U2Mid ∪ U2Lo) U2M := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM,
       Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj_U2IM⟩
    rw [crossEdges_union_left G hd1, crossEdges_union_left G hdisj_ML]
  have hxU2M_le_m2u0 : crossEdges G U2M U0 ≤ Dp.m2 * U0.card := by
    rw [crossEdges_comm, crossEdges_eq_sum_deg]
    calc ∑ w ∈ U0, degIn G U2M w ≤ ∑ _w ∈ U0, Dp.m2 := Finset.sum_le_sum fun w hw => (hU2M_deg_w_le w hw).trans (Nat.min_le_right _ _)
      _ = Dp.m2 * U0.card := by simp [mul_comm]
  have hU2Mid_R0_zero : 1 ≤ U2Plus.card → crossEdges G U2Mid R0 = 0 := by
    intro _
    refine crossEdges_eq_zero G fun u hu w hw guw => ?_
    obtain ⟨hwS0, hdS2⟩ := Finset.mem_filter.mp hw
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (show 0 < (S2.filter (G.Adj w)).card by unfold degIn at hdS2; clear * - hdS2; omega)
    obtain ⟨hz2S2, gwz2⟩ := Finset.mem_filter.mp hz2
    have hdz2 := (Finset.mem_filter.mp hz2S2).2
    obtain ⟨uP, huP⟩ := Finset.card_pos.mp (show 0 < (U2Plus.filter (G.Adj z2)).card by unfold degIn at hdz2; clear * - hdz2; omega)
    obtain ⟨huPP, gz2uP⟩ := Finset.mem_filter.mp huP
    have hne : uP ≠ u := fun h => Finset.disjoint_left.mp hdisj_PM huPP (h ▸ hu)
    exact hno_match_PM_U0 uP huPP u (Finset.mem_union_right _ hu) hne
      z2 (Finset.mem_filter.mp hz2S2).1 w (Finset.mem_filter.mp hwS0).1 gwz2.symm gz2uP.symm guw
  -- Helper: when `all_share`, any vertex `x ∉ U2Plus ∪ U0` has `degIn G U0 x ≤ u0 - 1` (if `r ≥ 1`)
  -- and `degIn G U0 x ≤ u0 - 2` (if `2 ≤ r ∧ r < eS2S0`)!
  have hall_share_deg_cap : 2 ≤ S2.card → U2Plus.card * (S2.card - 1) < xp - S1.card →
      ∀ x : Fin 17, x ∉ U2Plus → x ∉ U0 →
        (1 ≤ R0.card → degIn G U0 x ≤ U0.card - 1) ∧
        (2 ≤ R0.card → R0.card < eS2S0 → degIn G U0 x ≤ U0.card - 2) := by
    intro hs2 hlt x hxP hxU0
    obtain ⟨ustar, hustarP, hustarS2⟩ := hall_share_witness hs2 hlt
    have hx_not_both : ∀ w ∈ R0, ∀ z1 ∈ S2, ∀ z2 ∈ S2, z1 ≠ z2 → G.Adj w z1 →
        ¬ (G.Adj x w ∧ G.Adj x z2) := by
      intro w hw z1 hz1 z2 hz2 h12 gwz1 ⟨gxw, gxz2⟩
      have hu2 : ustar ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hustarP).1
      have hwU0 : w ∈ U0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
      have hz1U0 : z1 ∈ U0 := (Finset.mem_filter.mp hz1).1
      have hz2U0 : z2 ∈ U0 := (Finset.mem_filter.mp hz2).1
      have hnd : [x, w, z1, ustar, z2].Nodup := nodup5
        (fun h => hxU0 (h ▸ hwU0)) (fun h => hxU0 (h ▸ hz1U0))
        (fun h => hxP (h ▸ hustarP)) (fun h => hxU0 (h ▸ hz2U0))
        gwz1.ne (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ hwU0))
        (fun h => Finset.disjoint_left.mp hdisj_S20 hz2 (h.symm ▸ (Finset.mem_filter.mp hw).1))
        (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ hz1U0)) h12
        (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h ▸ hz2U0))
      exact hc5 (has_c5_of_nodup x w z1 ustar z2 hnd gxw gwz1 (hustarS2 z1 hz1).symm (hustarS2 z2 hz2) gxz2.symm)
    have hnon_nbrs : (U0.filter (fun w => ¬ G.Adj x w)).card + degIn G U0 x = U0.card := by
      have hdisj : Disjoint (U0.filter (fun w => ¬ G.Adj x w)) (U0.filter (G.Adj x)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hun : U0.filter (fun w => ¬ G.Adj x w) ∪ U0.filter (G.Adj x) = U0 := by
        rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq _ _
      unfold degIn; rw [← Finset.card_union_of_disjoint hdisj, hun]
    constructor
    · intro hr1
      obtain ⟨w, hwR0⟩ := Finset.card_pos.mp (by clear * - hr1; omega : 0 < R0.card)
      have hd := (Finset.mem_filter.mp hwR0).2
      obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (show 0 < (S2.filter (G.Adj w)).card by unfold degIn at hd; clear * - hd; omega)
      obtain ⟨hz1S2, gwz1⟩ := Finset.mem_filter.mp hz1
      obtain ⟨z2, hz2S2, h21⟩ := exists_mem_not_eq hs2 z1
      have hmiss : 1 ≤ (U0.filter (fun w' => ¬ G.Adj x w')).card := by
        by_cases gxw : G.Adj x w
        · exact Finset.card_pos.mpr ⟨z2, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz2S2).1, fun gxz2 => hx_not_both w hwR0 z1 hz1S2 z2 hz2S2 h21.symm gwz1 ⟨gxw, gxz2⟩⟩⟩
        · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hwR0).1).1, gxw⟩⟩
      clear * - hmiss hnon_nbrs; omega
    · intro hr2 hlt_e
      suffices hmiss2 : 2 ≤ (U0.filter (fun w' => ¬ G.Adj x w')).card by clear * - hmiss2 hnon_nbrs; omega
      let M_S2 := S2.filter (fun z => ¬ G.Adj x z)
      by_cases hM2 : 2 ≤ M_S2.card
      · exact hM2.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      · by_cases hM0 : M_S2.card = 0
        · -- x is adjacent to ALL of S2 -> x misses ALL of R0 (size R0.card ≥ 2)!
          have hsub : R0 ⊆ U0.filter (fun w' => ¬ G.Adj x w') := fun w hwR0 => by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hwR0).1).1, fun gxw => ?_⟩
            have hd := (Finset.mem_filter.mp hwR0).2
            obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (show 0 < (S2.filter (G.Adj w)).card by unfold degIn at hd; clear * - hd; omega)
            obtain ⟨hz1S2, gwz1⟩ := Finset.mem_filter.mp hz1
            obtain ⟨z2, hz2S2, h21⟩ := exists_mem_not_eq hs2 z1
            have gxz2 : G.Adj x z2 := by
              by_contra hna
              have hpos : 0 < M_S2.card := Finset.card_pos.mpr ⟨z2, Finset.mem_filter.mpr ⟨hz2S2, hna⟩⟩
              clear * - hpos hM0; omega
            exact hx_not_both w hwR0 z1 hz1S2 z2 hz2S2 h21.symm gwz1 ⟨gxw, gxz2⟩
          exact hr2.trans (Finset.card_le_card hsub)
        · -- M_S2.card = 1: x misses a unique z0 ∈ S2!
          have hM1 : M_S2.card = 1 := by clear * - hM2 hM0; omega
          obtain ⟨z0, hz0M⟩ := Finset.card_pos.mp (by clear * - hM1; omega : 0 < M_S2.card)
          obtain ⟨hz0S2, hna_z0⟩ := Finset.mem_filter.mp hz0M
          have hx_adj_other : ∀ z ∈ S2, z ≠ z0 → G.Adj x z := fun z hz hne => by
            by_contra hna
            have h2 : 2 ≤ M_S2.card := by
              have hs : ({z0, z} : Finset (Fin 17)) ⊆ M_S2 := fun a ha => by
                simp at ha; rcases ha with rfl | rfl
                · exact hz0M
                · exact Finset.mem_filter.mpr ⟨hz, hna⟩
              have hc := Finset.card_le_card hs; rw [Finset.card_pair hne.symm] at hc; exact hc
            clear * - h2 hM1; omega
          -- If ∃ w ∈ R0 with ¬ G.Adj x w, then {z0, w} are 2 missed vertices in U0!
          by_cases hexW : ∃ w ∈ R0, ¬ G.Adj x w
          · obtain ⟨w, hwR0, hna_w⟩ := hexW
            have hzw : z0 ≠ w := fun h => Finset.disjoint_left.mp hdisj_S20 hz0S2 (h ▸ (Finset.mem_filter.mp hwR0).1)
            have hs : ({z0, w} : Finset (Fin 17)) ⊆ U0.filter (fun w' => ¬ G.Adj x w') := fun a ha => by
              simp at ha; rcases ha with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz0S2).1, hna_z0⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hwR0).1).1, hna_w⟩
            have hc := Finset.card_le_card hs; rw [Finset.card_pair hzw] at hc; exact hc
          · -- Else x is adjacent to ALL of R0 AND ALL of S2 \ {z0}!
            -- Then NO w ∈ R0 can be adj to z0, and if s2 ≥ 3 no w ∈ R0 can have ANY edge to S2;
            -- even for s2 = 2, each w ∈ R0 has degIn G S2 w ≤ 1 -> eS2S0 ≤ r, contradicting r < eS2S0!
            push Not at hexW
            have hle_r : eS2S0 ≤ R0.card := by
              rw [heS2S0_eq_R0, crossEdges_comm, crossEdges_eq_sum_deg]
              calc ∑ w ∈ R0, degIn G S2 w ≤ ∑ _w ∈ R0, 1 := Finset.sum_le_sum fun w hwR0 => by
                    by_contra h2
                    obtain ⟨za, hza, zb, hzb, hab⟩ := exists_two_of_card_ge_two (show 2 ≤ (S2.filter (G.Adj w)).card by unfold degIn at h2; clear * - h2; omega)
                    obtain ⟨hzaS2, gwza⟩ := Finset.mem_filter.mp hza
                    obtain ⟨hzbS2, gwzb⟩ := Finset.mem_filter.mp hzb
                    by_cases hza0 : za = z0
                    · exact hx_not_both w hwR0 za hzaS2 zb hzbS2 hab gwza ⟨hexW w hwR0, hx_adj_other zb hzbS2 (hza0 ▸ hab.symm)⟩
                    · exact hx_not_both w hwR0 zb hzbS2 za hzaS2 hab.symm gwzb ⟨hexW w hwR0, hx_adj_other za hzaS2 hza0⟩
                _ = R0.card := by simp
            clear * - hle_r hlt_e; omega
  -- Now prove `hxrest_st : xrest ≤ xrestStruct ...`!
  have hxrest_st : xrest ≤ xrestStruct D Dp.m2 U2M.card U2Plus.card U2Mid.card U2Lo.card (S2.card + S1.card + S0.card) S2.card S1.card S0.card eU0 R0.card eS2S0 xp := by
    unfold xrestStruct
    dsimp only
    split <;> [skip; split <;> split]
    · rename_i hK4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hK4
      have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, hK4.1]; exact hK4.2)
      have hdisjU2_U0 : ∀ A : Finset (Fin 17), A ⊆ U2 → Disjoint A U0 := fun A hA =>
        Finset.disjoint_of_subset_left hA hdisj_U2_U0
      have hdeg1 : ∀ u ∈ U2, degIn G U0 u ≤ 1 := fun u hu =>
        degG_le_one_of_clique4 hc5 (by clear * - hK4 hU0_card; omega : U0.card = 4) hcl (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu h)
      have hxLo : crossEdges G U2Lo U0 ≤ U2Lo.card := by
        rw [crossEdges_eq_sum_deg]
        calc ∑ u ∈ U2Lo, degIn G U0 u ≤ ∑ _u ∈ U2Lo, 1 := Finset.sum_le_sum fun u hu =>
              hdeg1 u (hU2I_sub_U2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1)
          _ = U2Lo.card := by simp
      have hxM : crossEdges G U2M U0 ≤ min U2M.card Dp.m2 := by
        let W := U2M.filter (fun u => 1 ≤ degIn G U0 u)
        have heq : crossEdges G U2M U0 = ∑ u ∈ W, degIn G U0 u := by
          rw [crossEdges_eq_sum_deg]; symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hwn => ?_
          simp only [W, Finset.mem_filter, not_and] at hwn; have := hwn hu; clear * - this; omega
        have hleW : crossEdges G U2M U0 ≤ W.card := by
          rw [heq]; calc _ ≤ ∑ _u ∈ W, 1 := Finset.sum_le_sum fun u hu => hdeg1 u (hU2M_sub_U2 (Finset.mem_filter.mp hu).1)
            _ = W.card := by simp
        refine hleW.trans (le_min (Finset.card_le_card (Finset.filter_subset _ _)) ?_)
        refine hU2M_disj_le_m2 W (Finset.filter_subset _ _) fun a ha b hb hab x hxM gax gbx => ?_
        obtain ⟨haM, hda⟩ := Finset.mem_filter.mp ha; obtain ⟨hbM, hdb⟩ := Finset.mem_filter.mp hb
        obtain ⟨wa, hwa⟩ := Finset.card_pos.mp (show 0 < (U0.filter (G.Adj a)).card by unfold degIn at hda; clear * - hda; omega)
        obtain ⟨wb, hwb⟩ := Finset.card_pos.mp (show 0 < (U0.filter (G.Adj b)).card by unfold degIn at hdb; clear * - hdb; omega)
        obtain ⟨hwaU, gawa⟩ := Finset.mem_filter.mp hwa; obtain ⟨hwbU, gbwb⟩ := Finset.mem_filter.mp hwb
        by_cases hww : wa = wb
        · subst wb
          obtain ⟨y, hyM, gxy, heqb⟩ := hU2_M_pair b (hU2M_sub_U2 hbM) x hxM gbx
          have gby : G.Adj b y := by
            have hy : y ∈ N.filter (G.Adj b) := by rw [heqb]; simp
            exact (Finset.mem_filter.mp hy).2
          have hnd : [wa, a, x, y, b].Nodup := nodup5 gawa.ne.symm
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp hwaU).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ (Finset.mem_filter.mp hwaU).1)) gbwb.ne.symm
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 haM)).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 haM)).1)) hab
            gxy.ne
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 hbM)).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hyM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 hbM)).1))
          exact hc5 (has_c5_of_nodup wa a x y b hnd gawa.symm gax gxy gby.symm gbwb)
        · -- wa ≠ wb -> wa - wb - b - x - a - wa is C_5!
          have hnd : [wa, wb, b, x, a].Nodup := nodup5 hww
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 hbM) (h.symm ▸ hwaU))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp hwaU).1))
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 haM) (h.symm ▸ hwaU))
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 hbM) (h.symm ▸ hwbU))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp hwbU).1))
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 haM) (h.symm ▸ hwbU))
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 hbM)).1))
            hab.symm
            (fun h => Finset.disjoint_left.mp hdisj_NU (hMN hxM) (h.symm ▸ (Finset.mem_filter.mp (hU2M_sub_U2 haM)).1))
          exact hc5 (has_c5_of_nodup wa wb b x a hnd (hcl wa hwaU wb hwbU hww) gbwb.symm gbx gax.symm gawa)
      have hxMid_q : crossEdges G U2Mid U0 ≤ U2Mid.card := by
        rw [crossEdges_eq_sum_deg]
        calc ∑ u ∈ U2Mid, degIn G U0 u ≤ ∑ _u ∈ U2Mid, 1 := Finset.sum_le_sum fun u hu =>
              hdeg1 u (hU2I_sub_U2 (Finset.mem_filter.mp hu).1)
          _ = U2Mid.card := by simp
      have hxMid : crossEdges G U2Mid U0 ≤ (if 1 ≤ xp then min U2Mid.card (min (U2Plus.card + U2Mid.card) (D - 3) - xp) else U2Mid.card) := by
        split_ifs with hxp1
        · refine le_min hxMid_q ?_
          have hpos : 0 < ((U2Plus ×ˢ U0).filter (fun q => G.Adj q.1 q.2)).card := by unfold xp crossEdges at hxp1; clear * - hxp1; omega
          obtain ⟨⟨u0', w0⟩, hmem⟩ := Finset.card_pos.mp hpos
          obtain ⟨hPU, guw⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hu0P, hw0U⟩ := Finset.mem_product.mp hPU
          have hdisjPM_U0 : Disjoint (U2Plus ∪ U2Mid) U0 := hdisjU2_U0 _ (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2) ((Finset.filter_subset _ _).trans hU2I_sub_U2))
          have hzero : ∀ w ∈ U0, w ≠ w0 → degIn G (U2Plus ∪ U2Mid) w = 0 := by
            intro w hw hne; unfold degIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu gwu
            by_cases huu0 : u = u0'
            · subst u
              have h1 := hdeg1 u0' (hU2I_sub_U2 (Finset.mem_filter.mp hu0P).1)
              have h2 : 2 ≤ degIn G U0 u0' := by
                have hs : ({w0, w} : Finset (Fin 17)) ⊆ U0.filter (G.Adj u0') := fun z hz => by
                  simp at hz; rcases hz with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hw0U, guw⟩
                  · exact Finset.mem_filter.mpr ⟨hw, gwu.symm⟩
                have hc := Finset.card_le_card hs; rw [Finset.card_pair hne.symm] at hc; exact hc
              clear * - h1 h2; omega
            · exact hno_match_PM_U0 u0' hu0P u hu (Ne.symm huu0) w0 hw0U w hw (hcl w0 hw0U w hw hne.symm) guw gwu.symm
          have hsum_eq : xp + crossEdges G U2Mid U0 = degIn G (U2Plus ∪ U2Mid) w0 := by
            rw [← crossEdges_union_left G hdisj_PM, crossEdges_comm, crossEdges_eq_sum_deg, Finset.sum_eq_single w0]
            · intro w hw hne; exact hzero w hw hne
            · intro h; exact absurd hw0U h
          have hle1 : degIn G (U2Plus ∪ U2Mid) w0 ≤ U2Plus.card + U2Mid.card := by
            have := degIn_le_card G (U2Plus ∪ U2Mid) w0; rw [Finset.card_union_of_disjoint hdisj_PM] at this; exact this
          have hle2 := hdeg_in_U0_clique 4 (by clear * - hK4 hU0_card; omega) hcl w0 hw0U (U2Plus ∪ U2Mid) hdisjPM_U0
          clear * - hsum_eq hle1 hle2; omega
        · exact hxMid_q
      clear * - hxrest_split hxLo hxM hxMid; omega
    · rename_i hK3 hs2_1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hK3
      have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, hK3.1]; exact hK3.2)
      have hs1_0 : S1.card = 0 := (hK3_s hK3.1 hK3.2).2 hs2_1
      obtain ⟨z2, hz2S2⟩ := Finset.card_pos.mp (by clear * - hs2_1; omega : 0 < S2.card)
      have hS2_eq : S2 = {z2} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz2S2)
        (by rw [Finset.card_singleton]; exact hs2_1.le)).symm
      have hS1_eq : S1 = ∅ := Finset.card_eq_zero.mp hs1_0
      have hz2U0 : z2 ∈ U0 := (Finset.mem_filter.mp hz2S2).1
      have hU0_split : U0 = insert z2 S0 := by
        rw [← hun_U0, hS2_eq, hS1_eq, Finset.union_empty]; ext x; simp
      have hz2_not_S0 : z2 ∉ S0 := fun h => Finset.disjoint_left.mp hdisj_S20 hz2S2 h
      -- Every w ∈ S0 is adjacent to z2 (since U0 is K_3) -> S0 = R0 -> crossEdges G U2Mid S0 = 0!
      have hS0_sub_R0 : S0 ⊆ R0 := fun w hw => Finset.mem_filter.mpr ⟨hw, by
        have hwU0 := (Finset.mem_filter.mp hw).1
        have hne : w ≠ z2 := fun h => hz2_not_S0 (h ▸ hw)
        exact Finset.card_pos.mpr ⟨z2, Finset.mem_filter.mpr ⟨hz2S2, hcl w hwU0 z2 hz2U0 hne⟩⟩⟩
      have hMid_S0 : crossEdges G U2Mid S0 = 0 := by
        have h1 : 1 ≤ U2Plus.card := le_trans (by decide : 1 ≤ 2) (hs2_p hs2_1.ge)
        have h0 := hU2Mid_R0_zero h1
        have hle : crossEdges G U2Mid S0 ≤ crossEdges G U2Mid R0 := by
          rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg]
          exact Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hS0_sub_R0)
        clear * - h0 hle; omega
      -- Degree of z2 into U2Mid ∪ U2Lo ∪ U2M is ≤ min (q_mid + q_lo + min uM m2) (D - 2 - xp)!
      let R2 := U2Mid ∪ U2Lo ∪ U2M
      have hdisj_R2_S0 : Disjoint ({z2} : Finset (Fin 17)) S0 := Finset.disjoint_singleton_left.mpr hz2_not_S0
      have hxrest_z2_S0 : xrest = degIn G R2 z2 + crossEdges G R2 S0 := by
        unfold xrest; rw [crossEdges_comm, hU0_split, ← Finset.singleton_union,
          crossEdges_union_left G hdisj_R2_S0, crossEdges_eq_sum_deg, Finset.sum_singleton, crossEdges_comm]
      have hR2_z2_le1 : degIn G R2 z2 ≤ U2Mid.card + U2Lo.card + min U2M.card Dp.m2 := by
        have hd1 : Disjoint (U2Mid ∪ U2Lo) U2M := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM,
           Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj_U2IM⟩
        have heq : degIn G R2 z2 = degIn G U2Mid z2 + degIn G U2Lo z2 + degIn G U2M z2 := by
          unfold R2 degIn; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
            Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_ML)]
        have h1 := degIn_le_card G U2Mid z2; have h2 := degIn_le_card G U2Lo z2; have h3 := hU2M_deg_w_le z2 hz2U0
        clear * - heq h1 h2 h3; omega
      have hR2_z2_le2 : degIn G R2 z2 ≤ D - 2 - xp := by
        have hxp_z2 : xp = degIn G U2Plus z2 := by
          rw [hxp_eq, hS2_eq, hs1_0, add_zero, crossEdges_comm, crossEdges_eq_sum_deg, Finset.sum_singleton]
        have hdisj_P_R2 : Disjoint U2Plus R2 := Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj_PM, hdisj_PL⟩,
           Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM⟩
        have hR2_sub_U2 : R2 ⊆ U2 := Finset.union_subset
          (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2)
            ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hU2I_sub_U2)) hU2M_sub_U2
        have hPR2_U0 : Disjoint (U2Plus ∪ R2) U0 := Finset.disjoint_of_subset_left
          (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2) hR2_sub_U2) hdisj_U2_U0
        have hle := hdeg_in_U0_clique 3 (by clear * - hK3 hU0_card; omega) hcl z2 hz2U0 (U2Plus ∪ R2) hPR2_U0
        have heq : degIn G (U2Plus ∪ R2) z2 = degIn G U2Plus z2 + degIn G R2 z2 := by
          unfold degIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_P_R2)]
        clear * - heq hle hxp_z2; omega
      have hR2_S0_le : crossEdges G R2 S0 ≤ 2 * (U2Lo.card + min U2M.card Dp.m2) := by
        have hd1 : Disjoint (U2Mid ∪ U2Lo) U2M := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_U2IM,
           Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj_U2IM⟩
        unfold R2; rw [crossEdges_union_left G hd1, crossEdges_union_left G hdisj_ML, hMid_S0, zero_add]
        have h1 : crossEdges G U2Lo S0 ≤ 2 * U2Lo.card := by
          have hle := crossEdges_le_mul G U2Lo S0
          have hsz : S0.card = 2 := by clear * - hs2_1 hs1_0 hK3; omega
          rw [hsz, mul_comm] at hle
          exact hle
        have h2 : crossEdges G U2M S0 ≤ 2 * min U2M.card Dp.m2 := by
          rw [crossEdges_comm, crossEdges_eq_sum_deg]
          calc ∑ w ∈ S0, degIn G U2M w ≤ ∑ _w ∈ S0, min U2M.card Dp.m2 :=
                Finset.sum_le_sum fun w hw => hU2M_deg_w_le w (Finset.mem_filter.mp hw).1
            _ = S0.card * min U2M.card Dp.m2 := by simp
            _ = 2 * min U2M.card Dp.m2 := by
              have : S0.card = 2 := by clear * - hs2_1 hs1_0 hK3; omega
              rw [this]
        clear * - h1 h2; omega
      clear * - hxrest_z2_S0 hR2_z2_le1 hR2_z2_le2 hR2_S0_le; omega
    · rename_i hK3 _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hK3
      have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, hK3.1]; exact hK3.2)
      have hxLo : crossEdges G U2Lo U0 ≤ U2Lo.card * 3 := by
        have := crossEdges_le_mul G U2Lo U0
        rw [← hU0_card, hK3.1] at this; exact this
      have hxM : crossEdges G U2M U0 ≤ min U2M.card Dp.m2 * 3 := by
        rw [crossEdges_comm, crossEdges_eq_sum_deg]
        calc ∑ w ∈ U0, degIn G U2M w ≤ ∑ _w ∈ U0, min U2M.card Dp.m2 := Finset.sum_le_sum fun w hw => hU2M_deg_w_le w hw
          _ = U0.card * min U2M.card Dp.m2 := by simp
          _ = min U2M.card Dp.m2 * 3 := by rw [← hU0_card, hK3.1, mul_comm]
      have hxMid_triv : crossEdges G U2Mid U0 ≤ U2Mid.card * 3 := by
        have := crossEdges_le_mul G U2Mid U0
        rw [← hU0_card, hK3.1] at this; exact this
      have hxMid : crossEdges G U2Mid U0 ≤ (if 1 ≤ xp then min (U2Mid.card * 3) (max (min (U2Plus.card + U2Mid.card) (D - 2)) 3 - xp) else U2Mid.card * 3) := by
        split_ifs with hxp1
        · refine le_min hxMid_triv ?_
          have hpos : 0 < ((U2Plus ×ˢ U0).filter (fun q => G.Adj q.1 q.2)).card := by unfold xp crossEdges at hxp1; clear * - hxp1; omega
          obtain ⟨⟨u0', w0⟩, hmem⟩ := Finset.card_pos.mp hpos
          obtain ⟨hPU, guw⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hu0P, hw0U⟩ := Finset.mem_product.mp hPU
          have hdisjPM_U0 : Disjoint (U2Plus ∪ U2Mid) U0 := Finset.disjoint_of_subset_left
            (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2) ((Finset.filter_subset _ _).trans hU2I_sub_U2)) hdisj_U2_U0
          have hle := cross_no_matching_witness G (A := U2Plus ∪ U2Mid) (B := U0)
            (Finset.mem_union_left _ hu0P) hw0U guw
            (fun a ha hne b1 hb1 b2 hb2 h12 g1 g2 =>
              hno_match_PM_U0 u0' hu0P a ha (Ne.symm hne) b1 hb1 b2 hb2 (hcl b1 hb1 b2 hb2 h12) g1 g2)
            (cap := D - 2) (hdeg_in_U0_clique 3 (by clear * - hK3 hU0_card; omega) hcl w0 hw0U (U2Plus ∪ U2Mid) hdisjPM_U0)
          rw [Finset.card_union_of_disjoint hdisj_PM, crossEdges_union_left G hdisj_PM] at hle
          have : U0.card = 3 := by clear * - hK3 hU0_card; omega
          rw [this] at hle; clear * - hle; omega
        · exact hxMid_triv
      clear * - hxrest_split hxLo hxM hxMid; omega
    · rename_i hK2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hK2
      have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, hK2.1]; exact hK2.2)
      have hxLo : crossEdges G U2Lo U0 ≤ U2Lo.card * 2 := by
        have := crossEdges_le_mul G U2Lo U0
        rw [← hU0_card, hK2.1] at this; exact this
      have hxM : crossEdges G U2M U0 ≤ min U2M.card Dp.m2 * 2 := by
        rw [crossEdges_comm, crossEdges_eq_sum_deg]
        calc ∑ w ∈ U0, degIn G U2M w ≤ ∑ _w ∈ U0, min U2M.card Dp.m2 := Finset.sum_le_sum fun w hw => hU2M_deg_w_le w hw
          _ = U0.card * min U2M.card Dp.m2 := by simp
          _ = min U2M.card Dp.m2 * 2 := by rw [← hU0_card, hK2.1, mul_comm]
      have hxMid_triv : crossEdges G U2Mid U0 ≤ U2Mid.card * 2 := by
        have := crossEdges_le_mul G U2Mid U0
        rw [← hU0_card, hK2.1] at this; exact this
      have hxMid : crossEdges G U2Mid U0 ≤ (if 1 ≤ xp then min (U2Mid.card * 2) (max (min (U2Plus.card + U2Mid.card) (D - 1)) 2 - xp) else U2Mid.card * 2) := by
        split_ifs with hxp1
        · refine le_min hxMid_triv ?_
          have hpos : 0 < ((U2Plus ×ˢ U0).filter (fun q => G.Adj q.1 q.2)).card := by unfold xp crossEdges at hxp1; clear * - hxp1; omega
          obtain ⟨⟨u0', w0⟩, hmem⟩ := Finset.card_pos.mp hpos
          obtain ⟨hPU, guw⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hu0P, hw0U⟩ := Finset.mem_product.mp hPU
          have hdisjPM_U0 : Disjoint (U2Plus ∪ U2Mid) U0 := Finset.disjoint_of_subset_left
            (Finset.union_subset ((Finset.filter_subset _ _).trans hU2I_sub_U2) ((Finset.filter_subset _ _).trans hU2I_sub_U2)) hdisj_U2_U0
          have hle := cross_no_matching_witness G (A := U2Plus ∪ U2Mid) (B := U0)
            (Finset.mem_union_left _ hu0P) hw0U guw
            (fun a ha hne b1 hb1 b2 hb2 h12 g1 g2 =>
              hno_match_PM_U0 u0' hu0P a ha (Ne.symm hne) b1 hb1 b2 hb2 (hcl b1 hb1 b2 hb2 h12) g1 g2)
            (cap := D - 1) (hdeg_in_U0_clique 2 (by clear * - hK2 hU0_card; omega) hcl w0 hw0U (U2Plus ∪ U2Mid) hdisjPM_U0)
          rw [Finset.card_union_of_disjoint hdisj_PM, crossEdges_union_left G hdisj_PM] at hle
          have : U0.card = 2 := by clear * - hK2 hU0_card; omega
          rw [this] at hle; clear * - hle; omega
        · exact hxMid_triv
      clear * - hxrest_split hxLo hxM hxMid; omega
    · -- Case 5: General U0
      have hxMid : crossEdges G U2Mid U0 ≤
          (if (decide (1 ≤ U2Plus.card) && decide (S1.card = 3) && decide (S0.card = 0) && decide (eU0 = 3)) = true then U2Mid.card * S2.card
           else U2Mid.card * (S2.card + S1.card + S0.card - (if 1 ≤ U2Plus.card then R0.card else 0))) := by
        split_ifs with hS1K3 hp1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hS1K3
          have hS0e : S0 = ∅ := Finset.card_eq_zero.mp hS1K3.1.2
          have heS1_3 : edgeCount G S1 = 3 := by
            have he0 : eS0 = 0 := by unfold eS0; rw [hS0e]; exact edgeCount_indep_eq_zero G (by simp)
            have he20 : eS2S0 = 0 := by unfold eS2S0; rw [hS0e]; exact crossEdges_eq_zero G (by simp)
            have he10 : crossEdges G S1 S0 = 0 := by rw [hS0e]; exact crossEdges_eq_zero G (by simp)
            clear * - he0 he20 he10 hS1K3 heU0_eq_split; omega
          have hclS1 : IsClique G S1 := clique_of_edgeCount_eq_choose2 G (by rw [hS1K3.1.1.2]; exact heS1_3)
          have hno_Mid_S1 : crossEdges G U2Mid S1 = 0 := by
            refine crossEdges_eq_zero G fun u hu w hw guw => ?_
            obtain ⟨w', hw'S1, hw'w⟩ := exists_mem_not_eq (by clear * - hS1K3; omega : 2 ≤ S1.card) w
            obtain ⟨pw', hpw'P, gpw'w', _⟩ := hS1_uniq w' hw'S1
            have hne : pw' ≠ u := fun h => Finset.disjoint_left.mp hdisj_PM hpw'P (h ▸ hu)
            exact hno_match_PM_U0 pw' hpw'P u (Finset.mem_union_right _ hu) hne
              w' (Finset.mem_filter.mp hw'S1).1 w (Finset.mem_filter.mp hw).1
              (hclS1 w' hw'S1 w hw hw'w) gpw'w' guw
          have hun2 : S2 ∪ S1 = U0 := by rw [← hun_U0, hS0e, Finset.union_empty]
          rw [← hun2, crossEdges_union_right G hdisj_S21, hno_Mid_S1, add_zero]
          exact crossEdges_le_mul G U2Mid S2
        · have hR0_sub : R0 ⊆ U0 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hdisj_R0 : Disjoint R0 (U0 \ R0) := Finset.disjoint_sdiff
          have hun_R0 : R0 ∪ (U0 \ R0) = U0 := Finset.union_sdiff_of_subset hR0_sub
          rw [← hun_R0, crossEdges_union_right G hdisj_R0, hU2Mid_R0_zero hp1, zero_add]
          have hle := crossEdges_le_mul G U2Mid (U0 \ R0)
          rw [Finset.card_sdiff_of_subset hR0_sub, ← hU0_card] at hle; exact hle
        · rw [Nat.sub_zero, hU0_card]; exact crossEdges_le_mul G U2Mid U0
      have hxLo : crossEdges G U2Lo U0 ≤ U2Lo.card * (S2.card + S1.card + S0.card) := by
        rw [hU0_card]; exact crossEdges_le_mul G U2Lo U0
      have hxM : crossEdges G U2M U0 ≤
          min (U2M.card * (if ((decide (2 ≤ S2.card) && decide (U2Plus.card * (S2.card - 1) < xp - S1.card)) && decide (2 ≤ R0.card) && decide (R0.card < eS2S0)) = true
                     then S2.card + S1.card + S0.card - 2
                     else if ((decide (2 ≤ S2.card) && decide (U2Plus.card * (S2.card - 1) < xp - S1.card)) && decide (1 ≤ R0.card)) = true
                     then S2.card + S1.card + S0.card - 1
                     else S2.card + S1.card + S0.card))
              (Dp.m2 * (S2.card + S1.card + S0.card)) := by
        refine le_min ?_ (by rw [hU0_card]; exact hxU2M_le_m2u0)
        split_ifs with hsh2 hsh1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh2
          rw [crossEdges_eq_sum_deg]
          calc ∑ u ∈ U2M, degIn G U0 u ≤ ∑ _u ∈ U2M, (S2.card + S1.card + S0.card - 2) := Finset.sum_le_sum fun u hu => by
                have := (hall_share_deg_cap hsh2.1.1.1 hsh2.1.1.2 u
                  (fun h => Finset.disjoint_left.mp hdisj_U2IM (Finset.mem_filter.mp h).1 hu)
                  (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 hu) h)).2 hsh2.1.2 hsh2.2
                clear * - this hU0_card; omega
            _ = U2M.card * (S2.card + S1.card + S0.card - 2) := by simp
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh1
          rw [crossEdges_eq_sum_deg]
          calc ∑ u ∈ U2M, degIn G U0 u ≤ ∑ _u ∈ U2M, (S2.card + S1.card + S0.card - 1) := Finset.sum_le_sum fun u hu => by
                have := (hall_share_deg_cap hsh1.1.1 hsh1.1.2 u
                  (fun h => Finset.disjoint_left.mp hdisj_U2IM (Finset.mem_filter.mp h).1 hu)
                  (fun h => Finset.disjoint_left.mp hdisj_U2_U0 (hU2M_sub_U2 hu) h)).1 hsh1.2
                clear * - this hU0_card; omega
            _ = U2M.card * (S2.card + S1.card + S0.card - 1) := by simp
        · rw [hU0_card]; exact crossEdges_le_mul G U2M U0
      clear * - hxrest_split hxLo hxM hxMid; omega
  -- 9h: `hy_st : y ≤ yStruct ...`!
  have hy_st : y ≤ yStruct U1.card eU1 U2Plus.card (S2.card + S1.card + S0.card) S2.card S1.card S0.card eU0 R0.card eS2S0 xp := by
    have hshare : ∀ a ∈ U1, ∀ b ∈ U1, G.Adj a b →
        ∃ x, x ∉ U1 ∧ x ∉ U0 ∧ G.Adj x a ∧ G.Adj x b ∧
          ∀ c ∈ U1, ∀ d ∈ U1, G.Adj x c → G.Adj c d → G.Adj x d := by
      intro a ha b hb gab
      obtain ⟨x, hxN, gax, _⟩ := hU1_uniq a ha
      have hclosed : ∀ c ∈ U1, ∀ d ∈ U1, G.Adj x c → G.Adj c d → G.Adj x d := by
        intro c hc d hd gxc gcd
        obtain ⟨z, hzN, gdz, _⟩ := hU1_uniq d hd
        rw [hU1_edge_same_N c hc d hd gcd x hxN z hzN gxc.symm gdz]
        exact gdz.symm
      exact ⟨x, fun h => Finset.disjoint_left.mp hdisj_NU hxN (Finset.mem_filter.mp h).1,
        fun h => Finset.disjoint_left.mp hdisj_NU hxN (Finset.mem_filter.mp h).1,
        gax.symm, hclosed a ha b hb gax.symm gab, hclosed⟩
    have hsmall := fun (hk : U0.card = 2 ∨ U0.card = 3) (hcl : IsClique G U0)
        (hn : U1.card ≤ 4) (he : 1 ≤ eU1) (h4 : U1.card = 4 → 2 ≤ eU1) =>
      cross_small_clique G hc5 hdisj_U1_U0 hcl hk hn he h4 hshare
    unfold yStruct
    dsimp only
    let base : ℕ :=
        (if (decide (U1.card = 3) && decide (eU1 = 3)) = true then S2.card + S1.card + S0.card
         else if (decide (S2.card + S1.card + S0.card = 4) && decide (eU0 = 6)) = true then U1.card
         else if (decide (S2.card + S1.card + S0.card = 3) && decide (eU0 = 3)) = true then
           if ((decide (U1.card = 2) && decide (eU1 = 1)) || (decide (U1.card = 3) && decide (2 ≤ eU1))) = true then 3
           else if ((decide (U1.card = 3) && decide (eU1 = 1)) || (decide (U1.card = 4) && decide (2 ≤ eU1))) = true then 6
           else U1.card * 3
         else if (decide (S2.card + S1.card + S0.card = 2) && decide (eU0 = 1)) = true then
           if (decide (U1.card = 2) && decide (eU1 = 1)) = true then 2
           else if (decide (U1.card = 4) && decide (eU1 = 3)) = true then 4
           else if (decide (U1.card = 4) && decide (eU1 = 2)) = true then 5
           else U1.card * 2
         else U1.card * (S2.card + S1.card + S0.card))
    have hy_base : y ≤ base := by
      unfold base
      split_ifs with h1 h2 h3 h3a h3b h4 h4a h4b h4c
      · -- U1.card = 3, eU1 = 3 -> U1 ∪ {nx} is a K_4!
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hclU1 : IsClique G U1 := clique_of_edgeCount_eq_choose2 G (by rw [h1.1]; exact h1.2)
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by clear * - h1; omega : 0 < U1.card)
        obtain ⟨nx, hnxN, gx0n, _⟩ := hU1_uniq x0 hx0
        have hall_nx : ∀ x ∈ U1, G.Adj nx x := fun x hx => by
          by_cases hxx0 : x = x0
          · exact hxx0 ▸ gx0n.symm
          · obtain ⟨nx', hnx'N, gxn', _⟩ := hU1_uniq x hx
            have heq := hU1_edge_same_N x0 hx0 x hx (hclU1 x0 hx0 x hx (Ne.symm hxx0)) nx hnxN nx' hnx'N gx0n gxn'
            rw [heq]; exact gxn'.symm
        have hnx_not_U1 : nx ∉ U1 := fun h => Finset.disjoint_left.mp hdisj_NU hnxN (Finset.mem_filter.mp h).1
        have hnx_not_U0 : nx ∉ U0 := fun h => Finset.disjoint_left.mp hdisj_NU hnxN (Finset.mem_filter.mp h).1
        rw [hU0_card]
        exact cross_triangle_with_neighbor G hc5 hdisj_U1_U0 h1.1 h1.2 hnx_not_U1 hnx_not_U0 hall_nx
      · -- U0 = K_4
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have hcl := clique_of_edgeCount_eq_choose2 G (B := U0) (by rw [← hU0_card, h2.1]; exact h2.2)
        unfold y; rw [crossEdges_eq_sum_deg]
        calc ∑ u ∈ U1, degIn G U0 u ≤ ∑ _u ∈ U1, 1 := Finset.sum_le_sum fun u hu =>
              degG_le_one_of_clique4 hc5 (by clear * - h2 hU0_card; omega : U0.card = 4) hcl (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hu h)
          _ = U1.card := by simp
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3 h3a
        have hk := hU0_card.symm.trans h3.1
        have hcl : IsClique G U0 := clique_of_edgeCount_eq_choose2 G (by rw [hk]; exact h3.2)
        have hle := hsmall (.inr hk) hcl (by clear * - h3a; omega)
          (by clear * - h3a; omega) (by clear * - h3a; omega)
        clear * - hle h3a hk; split_ifs at hle <;> omega
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3 h3b
        have hk := hU0_card.symm.trans h3.1
        have hcl : IsClique G U0 := clique_of_edgeCount_eq_choose2 G (by rw [hk]; exact h3.2)
        have hle := hsmall (.inr hk) hcl (by clear * - h3b; omega)
          (by clear * - h3b; omega) (by clear * - h3b; omega)
        clear * - hle h3b hk; split_ifs at hle <;> omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        have hle := crossEdges_le_mul G U1 U0
        rw [← hU0_card, h3.1] at hle; exact hle
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4 h4a
        have hk := hU0_card.symm.trans h4.1
        have hcl : IsClique G U0 := clique_of_edgeCount_eq_choose2 G (by rw [hk]; exact h4.2)
        have hle := hsmall (.inl hk) hcl (by clear * - h4a; omega)
          (by clear * - h4a; omega) (by clear * - h4a; omega)
        clear * - hle h4a hk; split_ifs at hle <;> omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4 h4b
        have hk := hU0_card.symm.trans h4.1
        have hcl : IsClique G U0 := clique_of_edgeCount_eq_choose2 G (by rw [hk]; exact h4.2)
        have hle := hsmall (.inl hk) hcl (by clear * - h4b; omega)
          (by clear * - h4b; omega) (by clear * - h4b; omega)
        clear * - hle h4b hk; split_ifs at hle <;> omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4 h4c
        have hk := hU0_card.symm.trans h4.1
        have hcl : IsClique G U0 := clique_of_edgeCount_eq_choose2 G (by rw [hk]; exact h4.2)
        have hle := hsmall (.inl hk) hcl (by clear * - h4c; omega)
          (by clear * - h4c; omega) (by clear * - h4c; omega)
        clear * - hle h4c hk; split_ifs at hle <;> omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        have hle := crossEdges_le_mul G U1 U0
        rw [← hU0_card, h4.1] at hle; exact hle
      · rw [hU0_card]; exact crossEdges_le_mul G U1 U0
    -- Now apply the `all_share` refinements (`y_s1` and `y_struct`)!
    have hy_s1 : y ≤
        (if ((decide (2 ≤ S2.card) && decide (U2Plus.card * (S2.card - 1) < xp - S1.card)) && decide (2 ≤ R0.card) && decide (R0.card < eS2S0)) = true
         then min base (U1.card * (S2.card + S1.card + S0.card - 2))
         else if ((decide (2 ≤ S2.card) && decide (U2Plus.card * (S2.card - 1) < xp - S1.card)) && decide (1 ≤ R0.card)) = true then
           if (decide (U1.card = 2) && decide (eU1 = 1) && decide (S2.card + S1.card + S0.card = 3) && decide (S2.card = 2) && decide (S0.card = 1) && decide (eS2S0 = 2)) = true
           then min base 2
           else min base (U1.card * (S2.card + S1.card + S0.card - 1))
         else base) := by
      split_ifs with hsh2 hsh1 h221
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh2
        refine le_min hy_base ?_
        unfold y; rw [crossEdges_eq_sum_deg]
        calc ∑ u ∈ U1, degIn G U0 u ≤ ∑ _u ∈ U1, (S2.card + S1.card + S0.card - 2) := Finset.sum_le_sum fun u hu => by
              have := (hall_share_deg_cap hsh2.1.1.1 hsh2.1.1.2 u
                (fun h => Finset.disjoint_left.mp hdisj_U2_U1 (hU2I_sub_U2 (Finset.mem_filter.mp h).1) hu)
                (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hu h)).2 hsh2.1.2 hsh2.2
              clear * - this hU0_card; omega
          _ = U1.card * (S2.card + S1.card + S0.card - 2) := by simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh1 h221
        refine le_min hy_base ?_
        -- Special tight case: u1 = 2, eU1 = 1, U0 = {z1, z2, w}, w adj to BOTH z1, z2, ustar adj to BOTH z1, z2!
        obtain ⟨ustar, hustarP, hustarS2⟩ := hall_share_witness hsh1.1.1 hsh1.1.2
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_of_card_ge_two (by clear * - h221; omega : 2 ≤ U1.card)
        have hU1_eq : U1 = {x1, x2} := (Finset.eq_of_subset_of_card_le
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hx12, h221.1.1.1.1.1])).symm
        have gx12 := clique_of_edgeCount_eq_choose2 G (by rw [h221.1.1.1.1.1]; exact h221.1.1.1.1.2) x1 hx1 x2 hx2 hx12
        obtain ⟨nx, hnxN, gx1n, _⟩ := hU1_uniq x1 hx1
        obtain ⟨nx2, hnx2N, gx2n, _⟩ := hU1_uniq x2 hx2
        have hnx_eq := hU1_edge_same_N x1 hx1 x2 hx2 gx12 nx hnxN nx2 hnx2N gx1n gx2n
        obtain ⟨z1, hz1S2, z2, hz2S2, hz12⟩ := exists_two_of_card_ge_two (by clear * - h221; omega : 2 ≤ S2.card)
        have hS2_eq : S2 = {z1, z2} := (Finset.eq_of_subset_of_card_le
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hz12, h221.1.1.2])).symm
        obtain ⟨w, hwS0⟩ := Finset.card_pos.mp (by clear * - h221; omega : 0 < S0.card)
        have hS0_eq : S0 = {w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwS0)
          (by rw [Finset.card_singleton, h221.1.2])).symm
        have hS1_eq : S1 = ∅ := Finset.card_eq_zero.mp (by clear * - h221; omega)
        -- eS2S0 = 2 -> w is adj to BOTH z1 and z2!
        have hwz : G.Adj w z1 ∧ G.Adj w z2 := by
          have he2 : degIn G S2 w = 2 := by
            have := h221.2; unfold eS2S0 at this
            rw [hS0_eq, crossEdges_comm, crossEdges_eq_sum_deg, Finset.sum_singleton] at this; exact this
          have hfull : S2.filter (G.Adj w) = S2 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by unfold degIn at he2; clear * - he2 h221; omega)
          exact ⟨(Finset.mem_filter.mp (hfull.symm ▸ hz1S2)).2, (Finset.mem_filter.mp (hfull.symm ▸ hz2S2)).2⟩
        have hu2 : ustar ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hustarP).1
        -- No x ∈ U1 can touch BOTH w and z1 (or z2), AND if x1 touches w then x2 cannot touch z1 or z2!
        have hno_same_wz : ∀ x ∈ U1, ∀ z ∈ S2, ¬ (G.Adj x w ∧ G.Adj x z) := by
          intro x hx z hz ⟨gxw, gxz⟩
          obtain ⟨z', hz'S2, hz'z⟩ := exists_mem_not_eq (by clear * - h221; omega : 2 ≤ S2.card) z
          have gwz' : G.Adj w z' := by rw [hS2_eq] at hz'S2; simp at hz'S2; rcases hz'S2 with rfl | rfl; exact hwz.1; exact hwz.2
          have hnd : [x, w, z', ustar, z].Nodup := nodup5
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hx (h ▸ (Finset.mem_filter.mp hwS0).1))
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hx (h ▸ (Finset.mem_filter.mp hz'S2).1))
            (fun h => Finset.disjoint_left.mp hdisj_U2_U1 hu2 (h.symm ▸ hx))
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hx (h ▸ (Finset.mem_filter.mp hz).1))
            gwz'.ne (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ (Finset.mem_filter.mp hwS0).1))
            (fun h => Finset.disjoint_left.mp hdisj_S20 hz (h.symm ▸ hwS0))
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ (Finset.mem_filter.mp hz'S2).1)) hz'z
            (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h ▸ (Finset.mem_filter.mp hz).1))
          exact hc5 (has_c5_of_nodup x w z' ustar z hnd gxw gwz' (hustarS2 z' hz'S2).symm (hustarS2 z hz) gxz.symm)
        have hno_diff_wz : ∀ a ∈ U1, ∀ b ∈ U1, a ≠ b → ∀ z ∈ S2, ¬ (G.Adj a w ∧ G.Adj b z) := by
          intro a ha b hb hab z hz ⟨gaw, gbz⟩
          have gwz : G.Adj w z := by rw [hS2_eq] at hz; simp at hz; rcases hz with rfl | rfl; exact hwz.1; exact hwz.2
          have gnxa : G.Adj nx a := by rw [hU1_eq] at ha; simp at ha; rcases ha with rfl | rfl; exact gx1n.symm; exact (hnx_eq ▸ gx2n).symm
          have gnxb : G.Adj nx b := by rw [hU1_eq] at hb; simp at hb; rcases hb with rfl | rfl; exact gx1n.symm; exact (hnx_eq ▸ gx2n).symm
          have hnd : [nx, a, w, z, b].Nodup := nodup5
            (fun h => Finset.disjoint_left.mp hdisj_NU hnxN (h ▸ (Finset.mem_filter.mp ha).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU hnxN (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hwS0).1).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU hnxN (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
            (fun h => Finset.disjoint_left.mp hdisj_NU hnxN (h ▸ (Finset.mem_filter.mp hb).1))
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha (h ▸ (Finset.mem_filter.mp hwS0).1))
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha (h ▸ (Finset.mem_filter.mp hz).1)) hab
            gwz.ne (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hb (h.symm ▸ (Finset.mem_filter.mp hwS0).1))
            (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hb (h.symm ▸ (Finset.mem_filter.mp hz).1))
          exact hc5 (has_c5_of_nodup nx a w z b hnd gnxa gaw gwz gbz.symm gnxb.symm)
        have hdisj_S2w : Disjoint S2 S0 := hdisj_S20
        have hun_U0' : S2 ∪ S0 = U0 := by rw [← hun_U0, hS1_eq, Finset.union_empty]
        unfold y; rw [← hun_U0', crossEdges_union_right G hdisj_S2w]
        by_cases htw : ∃ x ∈ U1, G.Adj x w
        · obtain ⟨x, hxU1, gxw⟩ := htw
          have h0 : crossEdges G U1 S2 = 0 := crossEdges_eq_zero G fun u hu z hz guz => by
            by_cases hux : u = x
            · exact hno_same_wz x hxU1 z hz ⟨gxw, hux ▸ guz⟩
            · exact hno_diff_wz x hxU1 u hu (Ne.symm hux) z hz ⟨gxw, guz⟩
          have hle := crossEdges_le_mul G U1 S0
          rw [h221.1.1.1.1.1, h221.1.2] at hle
          rw [h0, zero_add]; exact hle
        · push Not at htw
          have h0 : crossEdges G U1 S0 = 0 := crossEdges_eq_zero G fun u hu v' hv' guv => by
            rw [hS0_eq] at hv'; simp at hv'; rw [hv'] at guv; exact htw u hu guv
          -- No matching between U1 = {x1, x2} and S2 = {z1, z2} (x1 - x2 - z2 - ustar - z1 - x1 is C_5!)
          have hnom : ∀ a1 ∈ U1, ∀ a2 ∈ U1, a1 ≠ a2 → ∀ b1 ∈ S2, ∀ b2 ∈ S2, b1 ≠ b2 → G.Adj a1 b1 → ¬ G.Adj a2 b2 := by
            intro a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 g1 g2
            have ga12 : G.Adj a1 a2 := by
              rw [hU1_eq] at ha1 ha2; simp at ha1 ha2
              rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
              · exact absurd rfl h12
              · exact gx12
              · exact gx12.symm
              · exact absurd rfl h12
            have hnd : [a1, a2, b2, ustar, b1].Nodup := nodup5 h12
              (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha1 (h ▸ (Finset.mem_filter.mp hb2).1))
              (fun h => Finset.disjoint_left.mp hdisj_U2_U1 hu2 (h.symm ▸ ha1))
              (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha1 (h ▸ (Finset.mem_filter.mp hb1).1))
              (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha2 (h ▸ (Finset.mem_filter.mp hb2).1))
              (fun h => Finset.disjoint_left.mp hdisj_U2_U1 hu2 (h.symm ▸ ha2))
              (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha2 (h ▸ (Finset.mem_filter.mp hb1).1))
              (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ (Finset.mem_filter.mp hb2).1)) hb12.symm
              (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h ▸ (Finset.mem_filter.mp hb1).1))
            exact hc5 (has_c5_of_nodup a1 a2 b2 ustar b1 hnd ga12 g2 (hustarS2 b2 hb2).symm (hustarS2 b1 hb1) g1.symm)
          have hle := cross_no_matching_all G hnom (cap := 2) (fun b _ => (degIn_le_card G U1 b).trans (by clear * - h221; omega))
          clear * - h0 hle h221; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh1
        refine le_min hy_base ?_
        unfold y; rw [crossEdges_eq_sum_deg]
        calc ∑ u ∈ U1, degIn G U0 u ≤ ∑ _u ∈ U1, (S2.card + S1.card + S0.card - 1) := Finset.sum_le_sum fun u hu => by
              have := (hall_share_deg_cap hsh1.1.1 hsh1.1.2 u
                (fun h => Finset.disjoint_left.mp hdisj_U2_U1 (hU2I_sub_U2 (Finset.mem_filter.mp h).1) hu)
                (fun h => Finset.disjoint_left.mp hdisj_U1_U0 hu h)).1 hsh1.2
              clear * - this hU0_card; omega
          _ = U1.card * (S2.card + S1.card + S0.card - 1) := by simp
      · exact hy_base
    by_cases hshK2 : ((decide (2 ≤ S2.card) && decide (U2Plus.card * (S2.card - 1) < xp - S1.card)) &&
        decide (U1.card = 2) && decide (eU1 = 1)) = true
    · rw [if_pos hshK2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshK2
      refine le_min hy_s1 ?_
      obtain ⟨ustar, hustarP, hustarS2⟩ := hall_share_witness hshK2.1.1.1 hshK2.1.1.2
      have hcl1 := clique_of_edgeCount_eq_choose2 G (B := U1) (by rw [hshK2.1.2]; exact hshK2.2)
      have hu2 : ustar ∈ U2 := hU2I_sub_U2 (Finset.mem_filter.mp hustarP).1
      have hnom : ∀ a1 ∈ U1, ∀ a2 ∈ U1, a1 ≠ a2 → ∀ b1 ∈ S2, ∀ b2 ∈ S2, b1 ≠ b2 → G.Adj a1 b1 → ¬ G.Adj a2 b2 := by
        intro a1 ha1 a2 ha2 h12 b1 hb1 b2 hb2 hb12 g1 g2
        have hnd : [a1, a2, b2, ustar, b1].Nodup := nodup5 h12
          (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha1 (h ▸ (Finset.mem_filter.mp hb2).1))
          (fun h => Finset.disjoint_left.mp hdisj_U2_U1 hu2 (h.symm ▸ ha1))
          (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha1 (h ▸ (Finset.mem_filter.mp hb1).1))
          (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha2 (h ▸ (Finset.mem_filter.mp hb2).1))
          (fun h => Finset.disjoint_left.mp hdisj_U2_U1 hu2 (h.symm ▸ ha2))
          (fun h => Finset.disjoint_left.mp hdisj_U1_U0 ha2 (h ▸ (Finset.mem_filter.mp hb1).1))
          (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h.symm ▸ (Finset.mem_filter.mp hb2).1)) hb12.symm
          (fun h => Finset.disjoint_left.mp hdisj_U2_U0 hu2 (h ▸ (Finset.mem_filter.mp hb1).1))
        exact hc5 (has_c5_of_nodup a1 a2 b2 ustar b1 hnd (hcl1 a1 ha1 a2 ha2 h12) g2
          (hustarS2 b2 hb2).symm (hustarS2 b1 hb1) g1.symm)
      have h1 := cross_no_matching_all G hnom (cap := 2) (fun b _ => (degIn_le_card G U1 b).trans (by clear * - hshK2; omega))
      have hdisj_rest : Disjoint S2 (S1 ∪ S0) := Finset.disjoint_union_right.mpr ⟨hdisj_S21, hdisj_S20⟩
      have hun_U0' : S2 ∪ (S1 ∪ S0) = U0 := by rw [← Finset.union_assoc, hun_U0]
      have h2 := crossEdges_le_mul G U1 (S1 ∪ S0)
      rw [Finset.card_union_of_disjoint hdisj_S10, hshK2.1.2] at h2
      unfold y; rw [← hun_U0', crossEdges_union_right G hdisj_rest]
      rw [hshK2.1.2] at h1; clear * - h1 h2 hU0_card; omega
    · rw [if_neg hshK2]; exact hy_s1
  -- Step 10: Invoke `c5_arith_master`!
  rw [he_tot]
  exact c5_arith_master D I0.card Dp.m2 Dp.t3 Dp.S.card Dp.ks
    U2I.card U2M.card U1.card U2Plus.card U2Mid.card U2Lo.card S2.card S1.card S0.card
    eS0 R0.card eS2S0 eU0 xp xrest eU1 z y
    hD6 hD_le16 hN_sum Dp.ks_valid haN huI_i0 huI_aRest huM_m2 huM_deg hu2_le6 hu2_ts
    hU_sum hu1_alpha heU1_hi huI_part hqmid_even hqlo_i0 hz_lo hz_N hz_I0 hz_p hxp_pD hz_u2D
    hs2_p hs2_aN hs1_p hs1_alpha
    (fun h => by have ha := hPv_suite.1 h; have := hPR_suite.1 h; clear * - ha this; omega)
    (fun h => by have ha := hPv_suite.2.1 h; have := hPR_suite.2.1 h; clear * - ha this; omega)
    hNU0_suite.1 hNU0_suite.2.1 h9_uI6 h9_p5t3
    (ex_c5_le' G hc5 S0 (by clear * - hU_sum hD6; omega))
    hPR_suite.2.2.1 hPv_suite.2.2.1
    (fun h => by have ha := hPv_suite.2.2.2.1 h; have := hPR_suite.2.2.2.1 h; clear * - ha this; omega)
    (fun h1 h2 => by have ha := hPv_suite.2.2.2.2.1 h1 h2; have := hPR_suite.2.2.2.2.1 h1 h2; clear * - ha this; omega)
    (fun h1 h2 => by have ha := hPv_suite.2.2.2.2.2 h1 h2; have := hPR_suite.2.2.2.2.2 h1 h2; clear * - ha this; omega)
    hr_le heS2S0_lo heS2S0_hi heU0_lo
    (by have := ex_c5_le' G hc5 U0 (by clear * - hU0_card hU_sum hD6; omega); rw [← hU0_card] at this; exact this)
    heU0_sum hNU0_suite.2.2.1 hNU0_suite.2.2.2.2.1 hNU0_suite.2.2.2.1 hNU0_suite.2.2.2.2.2
    hK4_s hK3_s hK2_s hdeg_u0 hxp_lo hxp_hi hxp_K4 hxp_K3 hxp_K2 hL2_share
    hxrest_deg hxrest_ex hxrest_st
    hU2U1_suite.2.2.1 hU2U1_suite.2.2.2.1 hU2U1_suite.2.2.2.2.2
    (fun h1 h2 => hU2U1_suite.2.2.2.2.1 (by clear * - h1 h2; omega) (by rw [h1]; clear * - h1 h2; omega))
    h9_u1K3 hdeg_u1 hy_exU hy_st (by rw [← he_tot]; exact htot_deg_all)

/-! ## 3. `R_3(C_5) ≤ 17`, `R_3(C_5) = 17`, and Definition-Free Referee Theorems -/

/-- Upper bound `R_3(C_5) ≤ 17`: every 3-coloring of `K_{17}` contains a monochromatic `C_5`. -/
theorem r3_c5_upper_bound_17 :
    ∀ c : Fin 3 → SimpleGraph (Fin 17),
      IsEdgeColouring (⊤ : SimpleGraph (Fin 17)) c →
      ∃ i : Fin 3, cycleGraph 5 ⊑ c i := by
  classical
  intro c hcol
  by_contra hnone
  have hnone : ∀ i, ¬ (cycleGraph 5 ⊑ c i) := fun i hi => hnone ⟨i, hi⟩
  obtain ⟨col, hdense⟩ := exists_dense_colour 17 c ((isEdgeColouring_top_iff c).mp hcol).1
  have he45 := c5_free_edge_le_45 (c col) (hnone col)
    (fun I hind => alpha_le_seven_k17 c hcol hnone col I hind)
    (fun S hS9 => k9_minus_le2_edges_ramsey c hcol hnone col S hS9)
  have h1 := edgeCount_univ (c col)
  omega

/-- Exact 3-color Ramsey number `R_3(C_5) = 17` (`k = 2`). -/
theorem r3_c5_eq_17 : multicolourRamsey (cycleGraph 5) 3 = 17 :=
  r3_odd_eq_of_upper 2 (by omega) r3_c5_upper_bound_17

/-- Definition-free raw upper bound for `R_3(C_5) ≤ 17`. -/
theorem referee_raw_r3_c5_upper
    (f : Fin 17 → Fin 17 → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 5 → Fin 17),
      Function.Injective v ∧
      ∀ i : Fin 5, f (v i) (v (i + 1)) = col := by
  obtain ⟨col, v, hinj, hstep⟩ :=
    referee_raw_r3_odd_upper_of_upper 2 (by decide) r3_c5_upper_bound_17 f hsym
  exact ⟨col, v, hinj, fun i => (hstep i).2⟩

/-- Definition-free raw lower bound for `17 ≤ R_3(C_5)` (explicit 3-coloring of `K_{16}`). -/
theorem referee_raw_r3_c5_lower :
    ∃ (f : Fin 16 → Fin 16 → Fin 3),
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin 5 → Fin 16),
        Function.Injective v →
        ∃ i : Fin 5, f (v i) (v (i + 1)) ≠ col := by
  obtain ⟨f, hsym, hfree⟩ := referee_raw_r3_odd_lower 2 (by decide)
  refine ⟨f, hsym, fun col v hinj => ?_⟩
  obtain ⟨i, hi⟩ := hfree col v hinj
  have hne : ∀ j : Fin 5, j ≠ j + 1 := by decide
  exact ⟨i, fun h => hi ⟨fun heq => hne i (hinj heq), h⟩⟩

end R3OddSmall
