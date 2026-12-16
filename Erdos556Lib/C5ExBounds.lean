module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C5Stability

@[expose] public section

/-!
# Extremal `ex(n, C_5)` (`n ≤ 10`) and `P_4`-Free Structure Theorem

Self-contained elementary proofs:
1. `ex_c5_le`: Any `C_5`-free graph on `S : Finset V` with `S.card ≤ 10` has
   `edgeCount G S ≤ (if S.card ≤ 4 then S.card * (S.card - 1) / 2 else if S.card = 5 then 7 else S.card * S.card / 4)`.
2. `p4_free_decomp`: Any `P_4`-free graph on `N : Finset V` decomposes cleanly into
   isolated vertices `I0`, `m2` disjoint `K_2`'s, `t3` disjoint `K_3`'s, and `ks` disjoint stars `K_{1, s}` (`s ≥ 2`).
3. Elementary `C_5`-free independence / edge-cap helpers used directly by `C5Upper17.lean`.
-/

open SimpleGraph Finset

namespace R3OddSmall

def exC5Val : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | n => n * n / 4

/-! ## 1. Mantel's Theorem (10 lines) & `ex(5, C_5) ≤ 7` (20 lines) & `ex(n, C_5)` (`n ≤ 10`) -/

lemma mantel_triangle_free {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    edgeCount G S ≤ S.card * S.card / 4 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp [edgeCount, orderedEdgesIn]
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S (fun u => degIn G S u)
    (Finset.card_pos.mp (by omega))
  let N := S.filter (G.Adj x)
  let M := S \ N
  have hNS : N ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint N M := Finset.disjoint_sdiff
  have hun : N ∪ M = S := Finset.union_sdiff_of_subset hNS
  have hN_indep : ∀ u ∈ N, ∀ v ∈ N, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact htri x hxS u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hu).2 huv (Finset.mem_filter.mp hv).2
  have h1 : edgeCount G S = edgeCount G M + crossEdges G M N := by
    have hu := edgeCount_union_disjoint G hdisj
    rw [hun, edgeCount_indep_eq_zero G hN_indep, crossEdges_comm G N M] at hu
    omega
  have h2 : 2 * edgeCount G M + crossEdges G M N ≤ M.card * N.card := by
    have hsum : ∑ u ∈ M, degIn G S u ≤ M.card * N.card := by
      calc ∑ u ∈ M, degIn G S u
          ≤ ∑ _u ∈ M, degIn G S x := Finset.sum_le_sum fun u hu => hmax u (Finset.sdiff_subset hu)
        _ = M.card * N.card := by simp [degIn, N]
    have hsplit : ∑ u ∈ M, degIn G S u = orderedEdgesIn G M + crossEdges G M N := by
      rw [orderedEdgesIn_eq_sum_deg, crossEdges_eq_sum_deg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hd' : Disjoint (M.filter (G.Adj u)) (N.filter (G.Adj u)) :=
        Finset.disjoint_filter_filter hdisj.symm
      have hu' : M.filter (G.Adj u) ∪ N.filter (G.Adj u) = S.filter (G.Adj u) := by
        rw [← Finset.filter_union, Finset.union_comm, hun]
      unfold degIn; rw [← Finset.card_union_of_disjoint hd', hu']
    have h2e := two_mul_edgeCount G M
    omega
  have hcard : M.card + N.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj.symm, Finset.union_comm, hun]
  have hAMGM : 4 * (M.card * N.card) ≤ S.card * S.card := by
    rw [← hcard]
    zify
    nlinarith [sq_nonneg ((M.card : ℤ) - (N.card : ℤ))]
  omega

lemma ex_c5_five {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (h5 : S.card = 5)
    (hc5 : ¬ (cycleGraph 5 ⊑ G)) : edgeCount G S ≤ 7 := by
  by_contra hgt
  have h8 : 8 ≤ edgeCount G S := by omega
  -- Total non-adjacent ordered pairs (u ≠ v in S) = 20 - 2*e ≤ 4, so at most 2 missing undirected edges!
  let M : Finset (V × V) := S.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)
  have hdisj : Disjoint (S.offDiag.filter (fun p => G.Adj p.1 p.2)) M :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : S.offDiag.filter (fun p => G.Adj p.1 p.2) ∪ M = S.offDiag :=
    Finset.filter_union_filter_not_eq _ _
  have hord_eq : (S.offDiag.filter (fun p => G.Adj p.1 p.2)).card = orderedEdgesIn G S := by
    unfold orderedEdgesIn; congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    exact ⟨fun ⟨⟨ha, hb, _⟩, hadj⟩ => ⟨⟨ha, hb⟩, hadj⟩, fun ⟨⟨ha, hb⟩, hadj⟩ => ⟨⟨ha, hb, hadj.ne⟩, hadj⟩⟩
  have hM_le4 : M.card ≤ 4 := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.offDiag_card, h5, hord_eq] at htot
    have h2 := two_mul_edgeCount G S
    omega
  -- Helper: if S = {a, b, c, d, e} pairwise distinct and all 5 cycle edges hold -> C_5!
  -- Pick a vertex v0 maximizing non-edges in S!
  let nonDeg : V → ℕ := fun u => ((S.erase u).filter (fun w => ¬ G.Adj u w)).card
  have hsum_non : ∑ u ∈ S, nonDeg u = M.card := by
    have hbi : M = S.biUnion (fun u => ((S.erase u).filter (fun w => ¬ G.Adj u w)).map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨a, b⟩
      simp only [M, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨ha, hb, hab⟩, hna⟩; exact ⟨a, ha, b, ⟨⟨hab.symm, hb⟩, hna⟩, rfl⟩
      · rintro ⟨u, hu, w, ⟨⟨hwu, hw⟩, hna⟩, heq⟩
        have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
        subst h1; subst h2; exact ⟨⟨hu, hw, hwu.symm⟩, hna⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => (Finset.card_map _).symm
    · intro u1 _ u2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, e1⟩ := h1; obtain ⟨_, _, e2⟩ := h2
      exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  obtain ⟨v0, hv0S, hv0max⟩ := Finset.exists_max_image S nonDeg (Finset.card_pos.mp (by omega))
  by_cases hnd2 : 2 ≤ nonDeg v0
  · -- v0 has 2 non-neighbors v1, v2; since ∑ nonDeg ≤ 4 and nonDeg v0 ≥ 2, nonDeg v1 ≥ 1, nonDeg v2 ≥ 1,
    -- ALL remaining pairs in S \ {v0} AND (v0, v3), (v0, v4) MUST be edges -> v0 - v3 - v1 - v2 - v4 - v0 is C_5!
    have hnd2_eq : nonDeg v0 = 2 := by
      -- Each non-nbr of v0 contributes ≥ 1 to ∑ nonDeg, so nonDeg v0 + nonDeg v0 ≤ M.card ≤ 4!
      have hge : nonDeg v0 + ((S.erase v0).filter (fun w => ¬ G.Adj v0 w)).card ≤ ∑ u ∈ S, nonDeg u := by
        have hsub : insert v0 ((S.erase v0).filter (fun w => ¬ G.Adj v0 w)) ⊆ S :=
          Finset.insert_subset hv0S ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        have hnot : v0 ∉ (S.erase v0).filter (fun w => ¬ G.Adj v0 w) := fun h =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hle := Finset.sum_le_sum_of_subset (f := nonDeg) hsub
        rw [Finset.sum_insert hnot] at hle
        have h1s : ((S.erase v0).filter (fun w => ¬ G.Adj v0 w)).card ≤
            ∑ u ∈ (S.erase v0).filter (fun w => ¬ G.Adj v0 w), nonDeg u := by
          calc _ = ∑ _u ∈ (S.erase v0).filter (fun w => ¬ G.Adj v0 w), 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun w hw => by
              have hwS := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
              have hw0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
              have hna := (Finset.mem_filter.mp hw).2
              exact Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hw0.symm, hv0S⟩, fun h => hna h.symm⟩⟩
        omega
      dsimp only [nonDeg] at hge hnd2 hsum_non ⊢; omega
    obtain ⟨v1, hv1, v2, hv2, h12⟩ := exists_two_of_card_ge_two (show 2 ≤ ((S.erase v0).filter (fun w => ¬ G.Adj v0 w)).card by omega)
    obtain ⟨hv1e, hna01⟩ := Finset.mem_filter.mp hv1
    obtain ⟨hv2e, hna02⟩ := Finset.mem_filter.mp hv2
    obtain ⟨h10, hv1S⟩ := Finset.mem_erase.mp hv1e
    obtain ⟨h20, hv2S⟩ := Finset.mem_erase.mp hv2e
    -- Remaining 2 vertices v3, v4 in S \ {v0, v1, v2}
    let R := S \ {v0, v1, v2}
    have hR2 : R.card = 2 := by
      have hsub := subset_three_of_mem hv0S hv1S hv2S
      rw [Finset.card_sdiff_of_subset hsub, card_three_of_ne h10.symm h20.symm h12, h5]
    obtain ⟨v3, hv3, v4, hv4, h34⟩ := exists_two_of_card_ge_two (by omega : 2 ≤ R.card)
    obtain ⟨hv3S, hv3n⟩ := Finset.mem_sdiff.mp hv3
    obtain ⟨hv4S, hv4n⟩ := Finset.mem_sdiff.mp hv4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv3n hv4n
    -- The ONLY non-edges in S are {v0, v1} and {v0, v2} (4 ordered pairs in M)!
    have hM4 : ({(v0, v1), (v1, v0), (v0, v2), (v2, v0)} : Finset (V × V)) = M := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv0S, hv1S, h10.symm⟩, hna01⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv1S, hv0S, h10⟩, fun h => hna01 h.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv0S, hv2S, h20.symm⟩, hna02⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv2S, hv0S, h20⟩, fun h => hna02 h.symm⟩
      · rw [card_four_of_ne]
        · omega
        · intro h; exact h10.symm (Prod.mk.inj h).1
        · intro h; exact h12 (Prod.mk.inj h).2
        · intro h; exact h20.symm (Prod.mk.inj h).1
        · intro h; exact h10 (Prod.mk.inj h).1
        · intro h; exact h12 (Prod.mk.inj h).1
        · intro h; exact h20.symm (Prod.mk.inj h).1
    have hadj_of : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ≠ v0 ∨ (b ≠ v1 ∧ b ≠ v2)) → (b ≠ v0 ∨ (a ≠ v1 ∧ a ≠ v2)) → G.Adj a b := by
      intro a ha b hb hab h1 h2
      by_contra hna
      have hm : (a, b) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, hna⟩
      rw [← hM4] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1.elim (fun h => h rfl) (fun h => h.1 rfl)
      · exact h2.elim (fun h => h rfl) (fun h => h.1 rfl)
      · exact h1.elim (fun h => h rfl) (fun h => h.2 rfl)
      · exact h2.elim (fun h => h rfl) (fun h => h.2 rfl)
    have hnd : [v0, v3, v1, v2, v4].Nodup := nodup5
      (Ne.symm hv3n.1) h10.symm h20.symm (Ne.symm hv4n.1)
      hv3n.2.1 hv3n.2.2 h34 h12 (Ne.symm hv4n.2.1) (Ne.symm hv4n.2.2)
    exact hc5 (has_c5_of_nodup v0 v3 v1 v2 v4 hnd
      (hadj_of v0 hv0S v3 hv3S (Ne.symm hv3n.1) (Or.inr ⟨hv3n.2.1, hv3n.2.2⟩) (Or.inl hv3n.1))
      (hadj_of v3 hv3S v1 hv1S hv3n.2.1 (Or.inl hv3n.1) (Or.inl h10))
      (hadj_of v1 hv1S v2 hv2S h12 (Or.inl h10) (Or.inl h20))
      (hadj_of v2 hv2S v4 hv4S (Ne.symm hv4n.2.2) (Or.inl h20) (Or.inl hv4n.1))
      (hadj_of v4 hv4S v0 hv0S hv4n.1 (Or.inl hv4n.1) (Or.inr ⟨hv4n.2.1, hv4n.2.2⟩)))
  · -- Every vertex in S has nonDeg ≤ 1! So missing edges are a matching of size ≤ 2!
    have hnd1 : ∀ u ∈ S, nonDeg u ≤ 1 := fun u hu => by have := hv0max u hu; omega
    -- If M is nonempty, pick missing pair (v0, v1); if remaining 3 verts have a missing pair, pick (v2, v3); else arbitrary!
    obtain ⟨v0, hv0S, v1, hv1S, v2, hv2S, v3, hv3S, h01, h02, h03, h12, h13, h23, hdisjM⟩ :
        ∃ v0 ∈ S, ∃ v1 ∈ S, ∃ v2 ∈ S, ∃ v3 ∈ S,
          v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b →
            (a = v0 ∧ b = v1) ∨ (a = v1 ∧ b = v0) ∨ (a = v2 ∧ b = v3) ∨ (a = v3 ∧ b = v2)) := by
      by_cases hM0 : M.card = 0
      · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
          exists_four_of_card_ge_four (by omega : 4 ≤ S.card)
        refine ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, fun x hx y hy hxy hna => ?_⟩
        exfalso
        have hm : (x, y) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, hna⟩
        rw [Finset.card_eq_zero.mp hM0] at hm; exact Finset.notMem_empty _ hm
      · obtain ⟨⟨a, b⟩, habM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        obtain ⟨habO, hnaab⟩ := Finset.mem_filter.mp habM
        obtain ⟨haS, hbS, hab⟩ := Finset.mem_offDiag.mp habO
        let M' := M \ {(a, b), (b, a)}
        by_cases hM'0 : M'.card = 0
        · let R := S \ {a, b}
          have hR3 : R.card = 3 := by
            rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
                Finset.card_pair hab, h5]
          obtain ⟨c, hc, d, hd, hcd⟩ := exists_two_of_card_ge_two (by omega : 2 ≤ R.card)
          obtain ⟨hcS, hcn⟩ := Finset.mem_sdiff.mp hc; obtain ⟨hdS, hdn⟩ := Finset.mem_sdiff.mp hd
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn hdn
          refine ⟨a, haS, b, hbS, c, hcS, d, hdS, hab, Ne.symm hcn.1, Ne.symm hdn.1,
            Ne.symm hcn.2, Ne.symm hdn.2, hcd, fun x hx y hy hxy hna => ?_⟩
          have hm : (x, y) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, hna⟩
          have hnm : (x, y) ∉ M' := by rw [Finset.card_eq_zero.mp hM'0]; exact Finset.notMem_empty _
          have hin : (x, y) ∈ ({(a, b), (b, a)} : Finset (V × V)) := by
            by_contra hnin; exact hnm (Finset.mem_sdiff.mpr ⟨hm, hnin⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hin
          rcases hin with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · obtain ⟨⟨c, d⟩, hcdM'⟩ := Finset.card_pos.mp (by omega : 0 < M'.card)
          obtain ⟨hcdM, hcdn⟩ := Finset.mem_sdiff.mp hcdM'
          obtain ⟨hcdO, hnacd⟩ := Finset.mem_filter.mp hcdM
          obtain ⟨hcS, hdS, hcd⟩ := Finset.mem_offDiag.mp hcdO
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hcdn
          -- Since nonDeg ≤ 1 for all u ∈ S, {c, d} must be DISJOINT from {a, b}!
          have huniq : ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, u ≠ x → u ≠ y → ¬ G.Adj u x → ¬ G.Adj u y → x = y := by
            intro u hu x hx y hy hux huy hnax hnay
            by_contra hxy
            have h2 : 2 ≤ nonDeg u := by
              have hs : ({x, y} : Finset V) ⊆ (S.erase u).filter (fun w => ¬ G.Adj u w) := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hux.symm, hx⟩, hnax⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huy.symm, hy⟩, hnay⟩
              have hc := Finset.card_le_card hs; rw [Finset.card_pair hxy] at hc; exact hc
            have := hnd1 u hu; omega
          have hac : a ≠ c := fun h => hcdn.1 ⟨h.symm, (huniq a haS b hbS d hdS hab (h ▸ hcd) hnaab (h ▸ hnacd)).symm⟩
          have had : a ≠ d := fun h => hcdn.2 ⟨(huniq a haS b hbS c hcS hab (h ▸ hcd.symm) hnaab (fun g => hnacd (h ▸ g.symm))).symm, h.symm⟩
          have hbc : b ≠ c := fun h => hcdn.2 ⟨h.symm, (huniq b hbS a haS d hdS hab.symm (h ▸ hcd) (fun g => hnaab g.symm) (h ▸ hnacd)).symm⟩
          have hbd : b ≠ d := fun h => hcdn.1 ⟨(huniq b hbS a haS c hcS hab.symm (h ▸ hcd.symm) (fun g => hnaab g.symm) (fun g => hnacd (h ▸ g.symm))).symm, h.symm⟩
          have hM4 : ({(a, b), (b, a), (c, d), (d, c)} : Finset (V × V)) = M := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact habM
              · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hbS, haS, hab.symm⟩, fun h => hnaab h.symm⟩
              · exact hcdM
              · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hdS, hcS, hcd.symm⟩, fun h => hnacd h.symm⟩
            · rw [card_four_of_ne]
              · omega
              · intro h; exact hab (Prod.mk.inj h).1
              · intro h; exact hac (Prod.mk.inj h).1
              · intro h; exact had (Prod.mk.inj h).1
              · intro h; exact hbc (Prod.mk.inj h).1
              · intro h; exact hbd (Prod.mk.inj h).1
              · intro h; exact hcd (Prod.mk.inj h).1
          refine ⟨a, haS, b, hbS, c, hcS, d, hdS, hab, hac, had, hbc, hbd, hcd, fun x hx y hy hxy hna => ?_⟩
          have hm : (x, y) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, hna⟩
          rw [← hM4] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; exact hm
    -- Pick the 5th vertex v4 ∈ S \ {v0, v1, v2, v3} -> v0 - v2 - v1 - v3 - v4 - v0 is C_5!
    have hR1 : (S \ {v0, v1, v2, v3}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (subset_four_of_mem hv0S hv1S hv2S hv3S),
          card_four_of_ne h01 h02 h03 h12 h13 h23, h5]
    obtain ⟨v4, hv4⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {v0, v1, v2, v3}).card)
    obtain ⟨hv4S, hv4n⟩ := Finset.mem_sdiff.mp hv4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv4n
    have hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ¬ ((x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨ (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2)) →
        G.Adj x y := fun x hx y hy hxy hnot => by
      by_contra hna; exact hnot (hdisjM x hx y hy hxy hna)
    have hnd : [v0, v2, v1, v3, v4].Nodup := nodup5
      h02 h01 h03 (Ne.symm hv4n.1) h12.symm h23 (Ne.symm hv4n.2.2.1) h13
      (Ne.symm hv4n.2.1) (Ne.symm hv4n.2.2.2)
    exact hc5 (has_c5_of_nodup v0 v2 v1 v3 v4 hnd
      (hadj v0 hv0S v2 hv2S h02 (by rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact h12.symm h | exact h01 h | exact h02 h | exact h03 h))
      (hadj v2 hv2S v1 hv1S h12.symm (by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> first | exact h02 h.symm | exact h12 h.symm | exact h13 h | exact h23 h))
      (hadj v1 hv1S v3 hv3S h13 (by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> first | exact h01 h.symm | exact h03 h.symm | exact h12 h | exact h23 h.symm))
      (hadj v3 hv3S v4 hv4S (Ne.symm hv4n.2.2.2) (by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> first | exact h03 h.symm | exact h13 h.symm | exact h23 h.symm | exact hv4n.2.2.1 h))
      (hadj v4 hv4S v0 hv0S hv4n.1 (by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact hv4n.1 h | exact hv4n.2.1 h | exact hv4n.2.2.1 h | exact hv4n.2.2.2 h)))

theorem ex_c5_tri_arith (a b c d : ℕ)
    (ha6 : 6 ≤ a) (ha10 : a ≤ 10) (hsum : b + c + d = a - 3)
    (hnot : ¬ ((a = 9 ∧ b = 3 ∧ c = 0 ∧ d = 3) ∨
               (a = 10 ∧ b = 3 ∧ c = 0 ∧ d = 4) ∨
               (a = 10 ∧ b = 4 ∧ c = 0 ∧ d = 3))) :
    3 + 2 * b + c + b * d + (if c + d = 4 then 5 else exC5Val (c + d)) ≤ exC5Val a := by
  have hcd : c + d = a - 3 - b := by omega
  rw [hcd]
  have ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [exC5Val, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false]; omega)

/-- Sharp `ex(n, C_5)` for ALL `n ≤ 10` (`0, 0, 1, 3, 6, 7, 9, 12, 16, 20, 25`). -/
theorem ex_c5_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc5 : ¬ (cycleGraph 5 ⊑ G)) :
    ∀ n : ℕ, n ≤ 10 → ∀ S : Finset V, S.card = n → edgeCount G S ≤ exC5Val n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn10 S hSn
    by_cases hn4 : n ≤ 4
    · have h2 := edgeCount_le_choose2 G S
      rw [hSn] at h2
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (simp only [exC5Val]; omega)
    by_cases hn5 : n = 5
    · subst hn5; exact ex_c5_five G S hSn hc5
    have hn6 : 6 ≤ n := by omega
    -- Case 1: G[S] is triangle-free -> Mantel gives n * n / 4 = exC5Val n!
    by_cases htri : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
    · -- Case 2: G[S] contains a K_4 -> peel K_4 (`6 + (n - 4) + exC5Val (n - 4) ≤ exC5Val n`)!
      by_cases hk4 : ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ IsClique G K
      · obtain ⟨K, hKS, hK4, hKG⟩ := hk4
        let R := S \ K
        have hdisj : Disjoint K R := Finset.disjoint_sdiff
        have hun : K ∪ R = S := Finset.union_sdiff_of_subset hKS
        have hRcard : R.card = n - 4 := by rw [Finset.card_sdiff_of_subset hKS, hSn, hK4]
        have heK : edgeCount G K ≤ 6 := by have := edgeCount_le_choose2 G K; rw [hK4] at this; omega
        have heKR : crossEdges G K R ≤ R.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_deg]
          calc ∑ u ∈ R, degIn G K u
              ≤ ∑ _u ∈ R, 1 := Finset.sum_le_sum fun u hu =>
                degG_le_one_of_clique4 hc5 hK4 hKG (Finset.mem_sdiff.mp hu).2
            _ = R.card := by simp
        have heR : edgeCount G R ≤ exC5Val (n - 4) := ih (n - 4) (by omega) (by omega) R hRcard
        have htot := edgeCount_union_disjoint G hdisj
        rw [hun] at htot
        have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (simp only [exC5Val, Nat.reduceSub] at heR ⊢; omega)
      · -- Case 3: G[S] has a triangle T = {a, b, c} and NO K_4!
        obtain ⟨a, haS, b, hbS, c, hcS, hab, hbc, hac⟩ := htri
        let T : Finset V := {a, b, c}
        have hTS : T ⊆ S := subset_three_of_mem haS hbS hcS
        have hT3 : T.card = 3 := card_three_of_ne hab.ne hac.ne hbc.ne
        have hTG : IsClique G T := isClique_three hab hac hbc
        let R := S \ T
        have hRcard : R.card = n - 3 := by rw [Finset.card_sdiff_of_subset hTS, hSn, hT3]
        have hdeg_le2 : ∀ x ∈ R, degIn G T x ≤ 2 := by
          intro x hx
          by_contra h3
          have h3' : degIn G T x = 3 := by have := degIn_le_card G T x; omega
          have heq : T.filter (G.Adj x) = T := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset _ _) (show T.card ≤ (T.filter (G.Adj x)).card by unfold degIn at h3'; omega)
          have hxS := (Finset.mem_sdiff.mp hx).1; have hxT := (Finset.mem_sdiff.mp hx).2
          apply hk4
          refine ⟨insert x T, Finset.insert_subset hxS hTS, by rw [Finset.card_insert_of_notMem hxT, hT3], ?_⟩
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with hux | huT <;> rcases Finset.mem_insert.mp hv with hvx | hvT
          · exact absurd (hux.trans hvx.symm) huv
          · rw [hux]; exact (Finset.mem_filter.mp (show v ∈ T.filter (G.Adj x) by rw [heq]; exact hvT)).2
          · rw [hvx]; exact (Finset.mem_filter.mp (show u ∈ T.filter (G.Adj x) by rw [heq]; exact huT)).2.symm
          · exact hTG u huT v hvT huv
        -- Helper: any subset R' ⊆ S of size 4 has edgeCount ≤ 5 (since no K_4!)
        have hnoK4_e4 : ∀ A : Finset V, A ⊆ S → A.card = 4 → edgeCount G A ≤ 5 := by
          intro A hAS hA4
          by_contra h6
          have he6 : edgeCount G A = 6 := by have := edgeCount_le_choose2 G A; rw [hA4] at this; omega
          apply hk4
          refine ⟨A, hAS, hA4, fun u hu v hv huv => ?_⟩
          by_contra hna
          have hsub : (A ×ˢ A).filter (fun p => G.Adj p.1 p.2) ⊆ A.offDiag.erase (u, v) := by
            intro ⟨x, y⟩ hp
            obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp hp
            obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
            exact Finset.mem_erase.mpr ⟨fun heq => by
              have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
              subst h1; subst h2; exact hna hadj, Finset.mem_offDiag.mpr ⟨hx, hy, hadj.ne⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩), Finset.offDiag_card, hA4] at hle
          have h2 := two_mul_edgeCount G A; unfold orderedEdgesIn at h2; omega
        let R2 := R.filter (fun x => degIn G T x = 2)
        let R1 := R.filter (fun x => degIn G T x = 1)
        let R0 := R.filter (fun x => degIn G T x = 0)
        have hdis12 : Disjoint R2 R1 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hdis20 : Disjoint R2 R0 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hdis10 : Disjoint R1 R0 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hdis_2_10 : Disjoint R2 (R1 ∪ R0) := Finset.disjoint_union_right.mpr ⟨hdis12, hdis20⟩
        have hunR : R2 ∪ (R1 ∪ R0) = R := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, R2, R1, R0]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hle := hdeg_le2 x hx
            by_cases h2 : degIn G T x = 2
            · exact Or.inl ⟨hx, h2⟩
            · by_cases h1 : degIn G T x = 1
              · exact Or.inr (Or.inl ⟨hx, h1⟩)
              · exact Or.inr (Or.inr ⟨hx, by omega⟩)
        have hcardR : R2.card + R1.card + R0.card = n - 3 := by
          have := Finset.card_union_of_disjoint hdis_2_10
          rw [Finset.card_union_of_disjoint hdis10, hunR, hRcard] at this; omega
        -- No edge between R2 and R2 ∪ R1!
        have hno_R2_R21 : ∀ x ∈ R2, ∀ y ∈ R, 1 ≤ degIn G T y → ¬ G.Adj x y := by
          intro x hx y hy hy1 gxy
          have hxR := (Finset.mem_filter.mp hx).1; have hx2 := (Finset.mem_filter.mp hx).2
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj y)).card by unfold degIn at hy1; omega)
          obtain ⟨hvT, gyv⟩ := Finset.mem_filter.mp hv
          obtain ⟨u, hu, huv⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (G.Adj x)).card by unfold degIn at hx2; omega) v
          obtain ⟨huT, gxu⟩ := Finset.mem_filter.mp hu
          obtain ⟨w, hwT, hwu, hwv⟩ := exists_mem_not_two (by omega : 3 ≤ T.card) u v
          have hxT := (Finset.mem_sdiff.mp hxR).2; have hyT := (Finset.mem_sdiff.mp hy).2
          have hnd : [x, y, v, w, u].Nodup := nodup5 gxy.ne
            (fun h => hxT (h ▸ hvT)) (fun h => hxT (h ▸ hwT)) (fun h => hxT (h ▸ huT))
            (fun h => hyT (h ▸ hvT)) (fun h => hyT (h ▸ hwT)) (fun h => hyT (h ▸ huT))
            hwv.symm huv.symm hwu
          exact hc5 (has_c5_of_nodup x y v w u hnd gxy gyv (hTG v hvT w hwT hwv.symm)
            (hTG w hwT u huT hwu) gxu.symm)
        have heR2_0 : edgeCount G R2 = 0 := edgeCount_indep_eq_zero G fun x hx y hy =>
          hno_R2_R21 x hx y (Finset.mem_filter.mp hy).1 (by rw [(Finset.mem_filter.mp hy).2]; omega)
        have heR2R1_0 : crossEdges G R2 R1 = 0 := crossEdges_eq_zero G fun x hx y hy =>
          hno_R2_R21 x hx y (Finset.mem_filter.mp hy).1 (by rw [(Finset.mem_filter.mp hy).2])
        -- Total edge count: edgeCount G S = 3 + (2*R2.card + R1.card) + crossEdges G R2 R0 + edgeCount G (R1 ∪ R0)!
        have heT : edgeCount G T = 3 := by
          have h2 := edgeCount_le_choose2 G T
          rw [hT3] at h2
          have hord : orderedEdgesIn G T = 6 := by
            have hsub : T.offDiag ⊆ (T ×ˢ T).filter (fun p => G.Adj p.1 p.2) := by
              intro ⟨u, v⟩ hp
              obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hTG u hu v hv huv⟩
            have hle1 := Finset.card_le_card hsub
            rw [Finset.offDiag_card, hT3] at hle1
            have := two_mul_edgeCount G T; unfold orderedEdgesIn at this ⊢; omega
          have := two_mul_edgeCount G T; omega
        have heTR : crossEdges G T R = 2 * R2.card + R1.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_deg, ← hunR,
              Finset.sum_union hdis_2_10, Finset.sum_union hdis10]
          have s2 : ∑ x ∈ R2, degIn G T x = 2 * R2.card := by
            calc ∑ x ∈ R2, degIn G T x = ∑ _x ∈ R2, 2 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = 2 * R2.card := by simp [mul_comm]
          have s1 : ∑ x ∈ R1, degIn G T x = R1.card := by
            calc ∑ x ∈ R1, degIn G T x = ∑ _x ∈ R1, 1 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = R1.card := by simp
          have s0 : ∑ x ∈ R0, degIn G T x = 0 := by
            calc ∑ x ∈ R0, degIn G T x = ∑ _x ∈ R0, 0 := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = 0 := by simp
          omega
        have htot : edgeCount G S = 3 + 2 * R2.card + R1.card + crossEdges G R2 R0 + edgeCount G (R1 ∪ R0) := by
          have h1 := edgeCount_union_disjoint G (Finset.disjoint_sdiff (s := T) (t := S))
          rw [Finset.union_sdiff_of_subset hTS] at h1
          change edgeCount G S = edgeCount G T + edgeCount G R + crossEdges G T R at h1
          have h2 := edgeCount_union_disjoint G hdis_2_10
          rw [hunR, heR2_0, crossEdges_union_right G hdis10, heR2R1_0] at h2
          omega
        have hR10_card : (R1 ∪ R0).card = R1.card + R0.card := Finset.card_union_of_disjoint hdis10
        have heR10_le : edgeCount G (R1 ∪ R0) ≤ (if R1.card + R0.card = 4 then 5 else exC5Val (R1.card + R0.card)) := by
          by_cases h4 : R1.card + R0.card = 4
          · rw [if_pos h4]
            exact hnoK4_e4 (R1 ∪ R0) ((Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)).trans Finset.sdiff_subset) (by omega)
          · rw [if_neg h4]
            exact ih (R1.card + R0.card) (by omega) (by omega) (R1 ∪ R0) hR10_card
        -- Key 2-line edge bound between R2 (size ≥ 2) and R0 when e(R0) ≥ 1:
        -- Any edge w1-w2 in R0 cannot be cross-hit by x1 ≠ x2 in R2 (since x1, x2 share a ∈ T -> C_5!),
        -- so crossEdges G R2 {w1, w2} ≤ R2.card -> crossEdges G R2 R0 ≤ R2.card * (R0.card - 1)!
        have hR2R0_tight : 2 ≤ R2.card → 1 ≤ edgeCount G R0 → crossEdges G R2 R0 ≤ R2.card * (R0.card - 1) := by
          intro hR2ge2 heR0pos
          have hord_pos : 0 < orderedEdgesIn G R0 := by have := two_mul_edgeCount G R0; omega
          obtain ⟨⟨w1, w2⟩, hp⟩ := Finset.card_pos.mp hord_pos
          obtain ⟨hpM, hw12⟩ := Finset.mem_filter.mp hp
          obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hpM
          have hwne : w1 ≠ w2 := hw12.ne
          have hno_cross : ∀ x1 ∈ R2, ∀ x2 ∈ R2, x1 ≠ x2 → G.Adj x1 w1 → ¬ G.Adj x2 w2 := by
            intro x1 hx1 x2 hx2 h12 gx1w1 gx2w2
            have hx1R := (Finset.mem_filter.mp hx1).1; have hx2R := (Finset.mem_filter.mp hx2).1
            have hx1d := (Finset.mem_filter.mp hx1).2; have hx2d := (Finset.mem_filter.mp hx2).2
            have hint : 0 < ((T.filter (G.Adj x1)) ∩ (T.filter (G.Adj x2))).card := by
              have hle := inter_card_ge (Finset.filter_subset (G.Adj x1) T) (Finset.filter_subset (G.Adj x2) T)
              unfold degIn at hx1d hx2d; omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp hint
            obtain ⟨ht1, ht2⟩ := Finset.mem_inter.mp ht
            have htT := (Finset.mem_filter.mp ht1).1
            have gx1t := (Finset.mem_filter.mp ht1).2; have gx2t := (Finset.mem_filter.mp ht2).2
            have hR2R0_ne : ∀ x ∈ R2, ∀ w ∈ R0, x ≠ w := fun x hx w hw h =>
              Finset.disjoint_left.mp hdis20 hx (h ▸ hw)
            have hw1T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2
            have hw2T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2
            have hnd : [t, x1, w1, w2, x2].Nodup := nodup5
              (fun h => (Finset.mem_sdiff.mp hx1R).2 (h.symm ▸ htT))
              (fun h => hw1T (h.symm ▸ htT)) (fun h => hw2T (h.symm ▸ htT))
              (fun h => (Finset.mem_sdiff.mp hx2R).2 (h.symm ▸ htT))
              (hR2R0_ne x1 hx1 w1 hw1) (hR2R0_ne x1 hx1 w2 hw2) h12
              hwne (hR2R0_ne x2 hx2 w1 hw1).symm (hR2R0_ne x2 hx2 w2 hw2).symm
            exact hc5 (has_c5_of_nodup t x1 w1 w2 x2 hnd gx1t.symm gx1w1 hw12 gx2w2.symm gx2t)
          -- Thus crossEdges G R2 {w1, w2} ≤ R2.card!
          have hpair_le : crossEdges G R2 {w1, w2} ≤ R2.card := by
            by_cases hex1 : ∃ x1 ∈ R2, G.Adj x1 w1
            · obtain ⟨x1, hx1, gx1w1⟩ := hex1
              by_cases hex2 : ∃ x2 ∈ R2, x2 ≠ x1 ∧ G.Adj x2 w2
              · obtain ⟨x2, hx2, h21, gx2w2⟩ := hex2
                exact absurd gx2w2 (hno_cross x1 hx1 x2 hx2 h21.symm gx1w1)
              · push Not at hex2
                -- Every x ∈ R2 \ {x1} misses w2 (so deg_{w1,w2}(x) ≤ 1); and if ∃ x2 ≠ x1 adj w1 then x1 misses w2 too!
                by_cases hex1b : ∃ x2 ∈ R2, x2 ≠ x1 ∧ G.Adj x2 w1
                · obtain ⟨x2, hx2, h21, gx2w1⟩ := hex1b
                  have hxw2 : ∀ x ∈ R2, ¬ G.Adj x w2 := fun x hx gxw2 => by
                    by_cases hx1' : x = x1
                    · exact hno_cross x2 hx2 x1 hx1 h21 gx2w1 (hx1' ▸ gxw2)
                    · exact hex2 x hx hx1' gxw2
                  rw [crossEdges_eq_sum_deg]
                  calc ∑ x ∈ R2, degIn G {w1, w2} x
                      ≤ ∑ _x ∈ R2, 1 := Finset.sum_le_sum fun x hx => by
                        have hs : ({w1, w2} : Finset V).filter (G.Adj x) ⊆ {w1} := by
                          intro w hw; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                          rcases hw.1 with rfl | rfl
                          · rfl
                          · exact absurd hw.2 (hxw2 x hx)
                        exact (Finset.card_le_card hs).trans (by simp)
                    _ = R2.card := by simp
                · push Not at hex1b
                  -- ONLY x1 can touch w1 or w2! So crossEdges ≤ 2 ≤ R2.card!
                  rw [crossEdges_eq_sum_deg]
                  have hsum2 : ∑ x ∈ R2, degIn G {w1, w2} x = degIn G {w1, w2} x1 := by
                    rw [← Finset.add_sum_erase _ _ hx1]
                    have h0 : ∑ x ∈ R2.erase x1, degIn G {w1, w2} x = 0 :=
                      Finset.sum_eq_zero fun x hx => by
                        obtain ⟨hne, hxR2⟩ := Finset.mem_erase.mp hx
                        unfold degIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                        rcases hw with rfl | rfl
                        · exact hex1b x hxR2 hne
                        · exact hex2 x hxR2 hne
                    omega
                  have hd2 : degIn G {w1, w2} x1 ≤ 2 := (degIn_le_card G {w1, w2} x1).trans (by rw [Finset.card_pair hwne])
                  omega
            · push Not at hex1
              rw [crossEdges_eq_sum_deg]
              calc ∑ x ∈ R2, degIn G {w1, w2} x
                  ≤ ∑ _x ∈ R2, 1 := Finset.sum_le_sum fun x hx => by
                    have hs : ({w1, w2} : Finset V).filter (G.Adj x) ⊆ {w2} := by
                      intro w hw; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                      rcases hw.1 with rfl | rfl
                      · exact absurd hw.2 (hex1 x hx)
                      · rfl
                    exact (Finset.card_le_card hs).trans (by simp)
                _ = R2.card := by simp
          -- Combine {w1, w2} with R0 \ {w1, w2}!
          have hsub : ({w1, w2} : Finset V) ⊆ R0 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hun0 : {w1, w2} ∪ (R0 \ {w1, w2}) = R0 := Finset.union_sdiff_of_subset hsub
          have hcard0 : (R0 \ {w1, w2}).card = R0.card - 2 := by
            rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hwne]
          have hsplit := crossEdges_union_right G (S := R2) (Finset.disjoint_sdiff (s := {w1, w2}) (t := R0))
          rw [hun0] at hsplit
          have hrest := crossEdges_le_mul G R2 (R0 \ {w1, w2})
          rw [hcard0] at hrest
          have hR0ge2 : 2 ≤ R0.card := by
            have := Finset.card_le_card hsub; rw [Finset.card_pair hwne] at this; exact this
          have hmul : R2.card + R2.card * (R0.card - 2) = R2.card * (R0.card - 1) := by
            have : R0.card - 1 = (R0.card - 2) + 1 := by omega
            rw [this, mul_add, mul_one]; omega
          omega
        have hR2R0_triv : crossEdges G R2 R0 ≤ R2.card * R0.card := crossEdges_le_mul G R2 R0
        -- Finish by tiny arithmetic split on n ∈ {6, 7, 8, 9, 10} and R1.card = 0 vs ≥ 1!
        by_cases hcase3 : (n = 9 ∧ R2.card = 3 ∧ R1.card = 0 ∧ R0.card = 3) ∨
                          (n = 10 ∧ R2.card = 3 ∧ R1.card = 0 ∧ R0.card = 4) ∨
                          (n = 10 ∧ R2.card = 4 ∧ R1.card = 0 ∧ R0.card = 3)
        · rcases hcase3 with ⟨rfl, hr2, hr1, hr0⟩ | ⟨rfl, hr2, hr1, hr0⟩ | ⟨rfl, hr2, hr1, hr0⟩
          · have hR1e : R1 = ∅ := Finset.card_eq_zero.mp hr1
            rw [hR1e, Finset.empty_union] at htot heR10_le
            by_cases he0 : edgeCount G R0 = 0
            · simp only [exC5Val]; rw [hr2, hr0] at hR2R0_triv; simp at htot; omega
            · have ht := hR2R0_tight (by omega) (by omega); rw [hr2, hr0] at ht
              simp only [exC5Val, hr0] at heR10_le ⊢; simp at htot heR10_le; omega
          · have hR1e : R1 = ∅ := Finset.card_eq_zero.mp hr1
            rw [hR1e, Finset.empty_union] at htot heR10_le
            by_cases he0 : edgeCount G R0 = 0
            · simp only [exC5Val]; rw [hr2, hr0] at hR2R0_triv; simp at htot; omega
            · have ht := hR2R0_tight (by omega) (by omega); rw [hr2, hr0] at ht
              simp only [exC5Val, hr0] at heR10_le ⊢; simp at htot heR10_le; omega
          · have hR1e : R1 = ∅ := Finset.card_eq_zero.mp hr1
            rw [hR1e, Finset.empty_union] at htot heR10_le
            by_cases he0 : edgeCount G R0 = 0
            · simp only [exC5Val]; rw [hr2, hr0] at hR2R0_triv; simp at htot; omega
            · have ht := hR2R0_tight (by omega) (by omega); rw [hr2, hr0] at ht
              simp only [exC5Val, hr0] at heR10_le ⊢; simp at htot heR10_le; omega
        · -- All remaining (n, r2, r1, r0) tuples pass directly from hR2R0_triv + heR10_le!
          have hfin := ex_c5_tri_arith n R2.card R1.card R0.card hn6 hn10 hcardR hcase3
          clear * - htot hR2R0_triv heR10_le hfin
          omega
    · push Not at htri
      have hm := mantel_triangle_free G S htri
      rw [hSn] at hm
      have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (unfold exC5Val; exact hm)

/-! ## 2. `P_4`-Free Structure Theorem (35-line strong induction!) -/

def IsP4Free {V : Type*} (G : SimpleGraph V) (N : Finset V) : Prop :=
  ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ d ∈ N,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → ¬ G.Adj c d

/-- Clean inductive decomposition of any `P_4`-free graph `G[N]` into:
- `I0` (`i0` isolated vertices),
- `M` (`m2` disjoint `K_2` edges, captured as a finset of `m2` pairs / partition),
- `T` (`t3` disjoint `K_3` triangles),
- `S` (`ks` disjoint stars `K_{1, s}` with `s ≥ 2`, `sV` total vertices),
with exact edge count, exact independent sets (`I_N`, `I_rest`, `I_TS`), and exact
classification of `2`-neighborhoods (`N_N(u) ⊆ I0` or `N_N(u)` = a `K_2` in `M`). -/
structure P4Decomp {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) where
  I0 : Finset V
  M : Finset V
  T : Finset V
  S : Finset V
  m2 : ℕ
  t3 : ℕ
  ks : ℕ
  Irest : Finset V
  ITS : Finset V
  disj_I0_M : Disjoint I0 M
  disj_I0_T : Disjoint I0 T
  disj_I0_S : Disjoint I0 S
  disj_M_T : Disjoint M T
  disj_M_S : Disjoint M S
  disj_T_S : Disjoint T S
  union_eq : I0 ∪ M ∪ T ∪ S = N
  card_M : M.card = 2 * m2
  card_T : T.card = 3 * t3
  ks_valid : (S.card = 0 ∧ ks = 0) ∨ (1 ≤ ks ∧ 3 * ks ≤ S.card)
  edges_eq : edgeCount G N = m2 + 3 * t3 + (S.card - ks)
  Irest_sub : Irest ⊆ M ∪ T ∪ S
  Irest_card : Irest.card = m2 + t3 + (S.card - ks)
  Irest_indep : ∀ u ∈ Irest, ∀ v ∈ Irest, ¬ G.Adj u v
  ITS_sub : ITS ⊆ T ∪ S
  ITS_card : ITS.card = t3 + (S.card - ks)
  ITS_indep : ∀ u ∈ ITS, ∀ v ∈ ITS, ¬ G.Adj u v
  -- No edges between I0 and N, or between M, T, S
  I0_iso : ∀ x ∈ I0, ∀ y ∈ N, ¬ G.Adj x y
  M_deg1 : ∀ x ∈ M, degIn G N x = 1 ∧ ∃ y ∈ M, G.Adj x y
  M_partner_unique : ∀ x ∈ M, ∀ y ∈ N, G.Adj x y → y ∈ M
  -- Every vertex in T belongs to a K_3 inside T, and every vertex in S belongs to a K_{1,s} (s≥2) inside S
  T_in_k3 : ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z
  S_in_star : ∀ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ((G.Adj x a ∧ G.Adj x b) ∨ (G.Adj x a ∧ G.Adj a b ∧ x ≠ b))
  -- Any K_3 inside T gives a 3-element clique (useful when t3 ≥ 1!)
  has_k3_of_t3 : 1 ≤ t3 → ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  -- Any edge in M when m2 ≥ 1
  has_edge_of_m2 : 1 ≤ m2 → ∃ a ∈ M, ∃ b ∈ M, G.Adj a b

set_option maxHeartbeats 600000 in
/-- Construct a `P4Decomp` for ANY `P_4`-free graph `G` on `N : Finset V`! -/
noncomputable def p4_free_decomp {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) (hp4 : IsP4Free G N) :
    P4Decomp G N := by
  suffices h : ∀ n : ℕ, ∀ A : Finset V, A.card = n → IsP4Free G A → Nonempty (P4Decomp G A) from
    Classical.choice (h N.card N rfl hp4)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hAn hp4A
    by_cases h0 : n = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hAe
      exact ⟨{
        I0 := ∅, M := ∅, T := ∅, S := ∅, m2 := 0, t3 := 0, ks := 0,
        Irest := ∅, ITS := ∅,
        disj_I0_M := by simp, disj_I0_T := by simp, disj_I0_S := by simp,
        disj_M_T := by simp, disj_M_S := by simp, disj_T_S := by simp,
        union_eq := by simp, card_M := rfl, card_T := rfl,
        ks_valid := Or.inl ⟨rfl, rfl⟩,
        edges_eq := by simp [edgeCount, orderedEdgesIn],
        Irest_sub := by simp, Irest_card := rfl, Irest_indep := by simp,
        ITS_sub := by simp, ITS_card := rfl, ITS_indep := by simp,
        I0_iso := by simp, M_deg1 := by simp, M_partner_unique := by simp,
        T_in_k3 := by simp, S_in_star := by simp,
        has_k3_of_t3 := by omega, has_edge_of_m2 := by omega
      }⟩
    -- Pick max-degree vertex r ∈ A!
    obtain ⟨r, hrA, hrmax⟩ := Finset.exists_max_image A (fun u => degIn G A u)
      (Finset.card_pos.mp (by omega))
    let d := degIn G A r
    by_cases hd0 : d = 0
    · -- All of A is isolated!
      have hiso : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy gxy => by
        have hpos : 0 < degIn G A x := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, gxy⟩⟩
        have hle := hrmax x hx
        dsimp only [d] at hd0; omega
      exact ⟨{
        I0 := A, M := ∅, T := ∅, S := ∅, m2 := 0, t3 := 0, ks := 0,
        Irest := ∅, ITS := ∅,
        disj_I0_M := by simp, disj_I0_T := by simp, disj_I0_S := by simp,
        disj_M_T := by simp, disj_M_S := by simp, disj_T_S := by simp,
        union_eq := by simp, card_M := rfl, card_T := rfl,
        ks_valid := Or.inl ⟨rfl, rfl⟩,
        edges_eq := by simp [edgeCount_indep_eq_zero G hiso],
        Irest_sub := by simp, Irest_card := rfl, Irest_indep := by simp,
        ITS_sub := by simp, ITS_card := rfl, ITS_indep := by simp,
        I0_iso := hiso, M_deg1 := by simp, M_partner_unique := by simp,
        T_in_k3 := by simp, S_in_star := by simp,
        has_k3_of_t3 := by omega, has_edge_of_m2 := by omega
      }⟩
    by_cases hd1 : d = 1
    · -- Peel isolated K_2 = {r, r'}!
      obtain ⟨r', hr'⟩ := Finset.card_pos.mp (show 0 < (A.filter (G.Adj r)).card by dsimp only [d, degIn] at hd1; omega)
      obtain ⟨hr'A, grr'⟩ := Finset.mem_filter.mp hr'
      have hne : r ≠ r' := grr'.ne
      let C : Finset V := {r, r'}
      have hCA : C ⊆ A := by intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hC2 : C.card = 2 := Finset.card_pair hne
      let A' := A \ C
      have hA'card : A'.card = n - 2 := by rw [Finset.card_sdiff_of_subset hCA, hAn, hC2]
      -- No edges between C and A' (since max degree in A is 1!)
      have hno_cross : ∀ x ∈ C, ∀ y ∈ A', ¬ G.Adj x y := by
        intro x hx y hy gxy
        obtain ⟨hyA, hyC⟩ := Finset.mem_sdiff.mp hy
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hyC
        push Not at hyC
        rcases hx with hxr | hxr'
        · rw [hxr] at gxy
          have h2 : 2 ≤ degIn G A r := by
            have hs : ({r', y} : Finset V) ⊆ A.filter (G.Adj r) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hr'A, grr'⟩
              · exact Finset.mem_filter.mpr ⟨hyA, gxy⟩
            have hc := Finset.card_le_card hs; rw [Finset.card_pair (Ne.symm hyC.2)] at hc; exact hc
          dsimp only [d] at hd1; omega
        · rw [hxr'] at gxy
          have h2 : 2 ≤ degIn G A r' := by
            have hs : ({r, y} : Finset V) ⊆ A.filter (G.Adj r') := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hrA, grr'.symm⟩
              · exact Finset.mem_filter.mpr ⟨hyA, gxy⟩
            have hc := Finset.card_le_card hs; rw [Finset.card_pair (Ne.symm hyC.1)] at hc; exact hc
          have := hrmax r' hr'A; dsimp only [d] at hd1; omega
      obtain ⟨D'⟩ := ih (n - 2) (by omega) A' hA'card
        (fun a ha b hb c hc e he => hp4A a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb) c (Finset.sdiff_subset hc) e (Finset.sdiff_subset he))
      have hdisjC : Disjoint C A' := Finset.disjoint_sdiff
      have hCA'_un : C ∪ A' = A := Finset.union_sdiff_of_subset hCA
      have hC_sub_disj : ∀ X : Finset V, X ⊆ A' → Disjoint C X := fun X hX =>
        Finset.disjoint_of_subset_right hX hdisjC
      have hI0A' : D'.I0 ⊆ A' :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans D'.union_eq.subset))
      have hMA' : D'.M ⊆ A' :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans D'.union_eq.subset))
      have hTA' : D'.T ⊆ A' :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans D'.union_eq.subset)
      have hSA' : D'.S ⊆ A' := Finset.subset_union_right.trans D'.union_eq.subset
      have hIrestA' : D'.Irest ⊆ A' :=
        D'.Irest_sub.trans (Finset.union_subset (Finset.union_subset hMA' hTA') hSA')
      have heC : edgeCount G C = 1 := by
        have hord : orderedEdgesIn G C = 2 := by
          have heq : (C ×ˢ C).filter (fun p => G.Adj p.1 p.2) = {(r, r'), (r', r)} := by
            ext ⟨a, b⟩; simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hab⟩
              · exact absurd hab (G.loopless.irrefl _)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd hab (G.loopless.irrefl _)
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, grr'⟩
              · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, grr'.symm⟩
          unfold orderedEdgesIn; rw [heq, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
        have := two_mul_edgeCount G C; omega
      have hmemA' : ∀ x, x ∈ A' ↔ x ∈ D'.I0 ∨ x ∈ D'.M ∨ x ∈ D'.T ∨ x ∈ D'.S := fun x => by
        have h1 : x ∈ D'.I0 ∪ D'.M ∪ D'.T ∪ D'.S ↔ x ∈ A' := by rw [D'.union_eq]
        simp only [Finset.mem_union] at h1; tauto
      have hr_not_Irest : r ∉ D'.Irest := fun h =>
        Finset.disjoint_left.mp hdisjC (by simp [C]) (hIrestA' h)
      exact ⟨{
        I0 := D'.I0, M := C ∪ D'.M, T := D'.T, S := D'.S,
        m2 := D'.m2 + 1, t3 := D'.t3, ks := D'.ks,
        Irest := insert r D'.Irest, ITS := D'.ITS,
        disj_I0_M := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hI0A').symm, D'.disj_I0_M⟩,
        disj_I0_T := D'.disj_I0_T, disj_I0_S := D'.disj_I0_S,
        disj_M_T := Finset.disjoint_union_left.mpr ⟨hC_sub_disj _ hTA', D'.disj_M_T⟩,
        disj_M_S := Finset.disjoint_union_left.mpr ⟨hC_sub_disj _ hSA', D'.disj_M_S⟩,
        disj_T_S := D'.disj_T_S,
        union_eq := by
          ext x; rw [← hCA'_un]; simp only [Finset.mem_union, hmemA']; tauto,
        card_M := by rw [Finset.card_union_of_disjoint (hC_sub_disj _ hMA'), hC2, D'.card_M]; omega,
        card_T := D'.card_T, ks_valid := D'.ks_valid,
        edges_eq := by
          have hu := edgeCount_union_disjoint G hdisjC
          rw [hCA'_un, heC, crossEdges_eq_zero G hno_cross, D'.edges_eq] at hu; omega,
        Irest_sub := by
          intro x hx; rcases Finset.mem_insert.mp hx with hxr | hx'
          · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [C])))
          · have := D'.Irest_sub hx'; simp only [Finset.mem_union] at this ⊢; tauto,
        Irest_card := by rw [Finset.card_insert_of_notMem hr_not_Irest, D'.Irest_card]; omega,
        Irest_indep := by
          intro u hu v hv guv
          rcases Finset.mem_insert.mp hu with hur | hu' <;> rcases Finset.mem_insert.mp hv with hvr | hv'
          · rw [hur, hvr] at guv; exact G.loopless.irrefl r guv
          · rw [hur] at guv; exact hno_cross r (by simp [C]) v (hIrestA' hv') guv
          · rw [hvr] at guv; exact hno_cross r (by simp [C]) u (hIrestA' hu') guv.symm
          · exact D'.Irest_indep u hu' v hv' guv,
        ITS_sub := D'.ITS_sub, ITS_card := D'.ITS_card, ITS_indep := D'.ITS_indep,
        I0_iso := fun x hx y hy gxy => by
          rw [← hCA'_un] at hy
          rcases Finset.mem_union.mp hy with hyC | hyA'
          · exact hno_cross y hyC x (hI0A' hx) gxy.symm
          · exact D'.I0_iso x hx y hyA' gxy,
        M_deg1 := fun x hx => by
          rcases Finset.mem_union.mp hx with hxC | hxM'
          · have hx_eq : x = r ∨ x = r' := by simpa [C] using hxC
            rcases hx_eq with hxr | hxr'
            · rw [hxr]; exact ⟨by dsimp only [d] at hd1; exact hd1, r', Finset.mem_union_left _ (by simp [C]), grr'⟩
            · rw [hxr']; refine ⟨?_, r, Finset.mem_union_left _ (by simp [C]), grr'.symm⟩
              have hle := hrmax r' hr'A; have hpos : 0 < degIn G A r' :=
                Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrA, grr'.symm⟩⟩
              dsimp only [d] at hd1; omega
          · obtain ⟨hd1', y, hyM', gxy⟩ := D'.M_deg1 x hxM'
            have hdeg_eq : degIn G A x = degIn G A' x := by
              unfold degIn; congr 1; ext z
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨hzA, gxz⟩ => ⟨by
                  rw [← hCA'_un] at hzA
                  exact (Finset.mem_union.mp hzA).resolve_left fun hzC => hno_cross z hzC x (hMA' hxM') gxz.symm, gxz⟩,
                fun ⟨hzA', gxz⟩ => ⟨Finset.sdiff_subset hzA', gxz⟩⟩
            exact ⟨hdeg_eq ▸ hd1', y, Finset.mem_union_right _ hyM', gxy⟩,
        M_partner_unique := fun x hx y hy gxy => by
          rcases Finset.mem_union.mp hx with hxC | hxM'
          · rw [← hCA'_un] at hy
            rcases Finset.mem_union.mp hy with hyC | hyA'
            · exact Finset.mem_union_left _ hyC
            · exact absurd gxy (hno_cross x hxC y hyA')
          · rw [← hCA'_un] at hy
            rcases Finset.mem_union.mp hy with hyC | hyA'
            · exact absurd gxy.symm (hno_cross y hyC x (hMA' hxM'))
            · exact Finset.mem_union_right _ (D'.M_partner_unique x hxM' y hyA' gxy),
        T_in_k3 := D'.T_in_k3, S_in_star := D'.S_in_star,
        has_k3_of_t3 := D'.has_k3_of_t3,
        has_edge_of_m2 := fun _ => ⟨r, Finset.mem_union_left _ (by simp [C]),
          r', Finset.mem_union_left _ (by simp [C]), grr'⟩
      }⟩
    -- Now d ≥ 2! Let Nr = A.filter (G.Adj r) (|Nr| = d ≥ 2), C = insert r Nr (|C| = d + 1 ≥ 3)!
    let Nr := A.filter (G.Adj r)
    have hNr_card : Nr.card = d := rfl
    have hNr_ge2 : 2 ≤ Nr.card := by omega
    have hr_not_Nr : r ∉ Nr := fun h => G.loopless.irrefl r (Finset.mem_filter.mp h).2
    let C := insert r Nr
    have hCA : C ⊆ A := Finset.insert_subset hrA (Finset.filter_subset _ _)
    have hCcard : C.card = d + 1 := by rw [Finset.card_insert_of_notMem hr_not_Nr, hNr_card]
    let A' := A \ C
    have hA'card : A'.card = n - (d + 1) := by rw [Finset.card_sdiff_of_subset hCA, hAn, hCcard]
    -- NO vertex in A' can be adjacent to ANY vertex in C (for r: Nr ⊆ C; for a ∈ Nr: pick b ∈ Nr \ {a} -> y-a-r-b is P_4!)
    have hno_cross : ∀ x ∈ C, ∀ y ∈ A', ¬ G.Adj x y := by
      intro x hx y hy gxy
      obtain ⟨hyA, hyC⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp hx with rfl | hxNr
      · exact hyC (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyA, gxy⟩))
      · obtain ⟨b, hbNr, hbx⟩ := exists_mem_not_eq hNr_ge2 x
        obtain ⟨hxA, grx⟩ := Finset.mem_filter.mp hxNr
        obtain ⟨hbA, grb⟩ := Finset.mem_filter.mp hbNr
        have hby : b ≠ y := fun h => hyC (h ▸ Finset.mem_insert_of_mem hbNr)
        have hry : r ≠ y := fun h => hyC (h ▸ Finset.mem_insert_self r Nr)
        have hrb : r ≠ b := grb.ne
        have hrx : r ≠ x := grx.ne
        exact hp4A y hyA x hxA r hrA b hbA gxy.ne.symm hry.symm hby.symm hrx.symm hbx.symm hrb gxy.symm grx.symm grb
    obtain ⟨D'⟩ := ih (n - (d + 1)) (by omega) A' hA'card
      (fun a ha b hb c hc e he => hp4A a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb) c (Finset.sdiff_subset hc) e (Finset.sdiff_subset he))
    have hdisjC : Disjoint C A' := Finset.disjoint_sdiff
    have hCA'_un : C ∪ A' = A := Finset.union_sdiff_of_subset hCA
    have hC_sub_disj : ∀ X : Finset V, X ⊆ A' → Disjoint C X := fun X hX =>
      Finset.disjoint_of_subset_right hX hdisjC
    have hI0A' : D'.I0 ⊆ A' :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans D'.union_eq.subset))
    have hMA' : D'.M ⊆ A' :=
      Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans D'.union_eq.subset))
    have hTA' : D'.T ⊆ A' :=
      Finset.subset_union_right.trans (Finset.subset_union_left.trans D'.union_eq.subset)
    have hSA' : D'.S ⊆ A' := Finset.subset_union_right.trans D'.union_eq.subset
    have hmemA' : ∀ x, x ∈ A' ↔ x ∈ D'.I0 ∨ x ∈ D'.M ∨ x ∈ D'.T ∨ x ∈ D'.S := fun x => by
      have h1 : x ∈ D'.I0 ∪ D'.M ∪ D'.T ∪ D'.S ↔ x ∈ A' := by rw [D'.union_eq]
      simp only [Finset.mem_union] at h1; tauto
    have hIrestA' : D'.Irest ⊆ A' :=
      D'.Irest_sub.trans (Finset.union_subset (Finset.union_subset hMA' hTA') hSA')
    have hITSA' : D'.ITS ⊆ A' :=
      D'.ITS_sub.trans (Finset.union_subset hTA' hSA')
    -- Split: either d = 2 and the 2 neighbors {a, b} of r are adjacent (K_3!), OR Nr is independent (star K_{1, d}!)
    by_cases hk3 : d = 2 ∧ ∃ a ∈ Nr, ∃ b ∈ Nr, G.Adj a b
    · obtain ⟨hd2, a, haNr, b, hbNr, gab⟩ := hk3
      have hNr_eq : Nr = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair gab.ne, hNr_card, hd2]
      have hC_eq : C = {r, a, b} := by rw [show C = insert r Nr from rfl, hNr_eq]
      have gra := (Finset.mem_filter.mp haNr).2; have grb := (Finset.mem_filter.mp hbNr).2
      have hC_cliq : IsClique G C := hC_eq ▸ isClique_three gra grb gab
      have heC : edgeCount G C = 3 := by
        have hord : orderedEdgesIn G C = 6 := by
          have heq : (C ×ˢ C).filter (fun p => G.Adj p.1 p.2) = C.offDiag := by
            ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
            exact ⟨fun ⟨⟨hx, hy⟩, h⟩ => ⟨hx, hy, h.ne⟩, fun ⟨hx, hy, hne⟩ => ⟨⟨hx, hy⟩, hC_cliq x hx y hy hne⟩⟩
          unfold orderedEdgesIn; rw [heq, Finset.offDiag_card, hCcard, hd2]
        have := two_mul_edgeCount G C; omega
      have hr_not_Irest : r ∉ D'.Irest := fun h => Finset.disjoint_left.mp hdisjC (Finset.mem_insert_self r Nr) (hIrestA' h)
      have hr_not_ITS : r ∉ D'.ITS := fun h => Finset.disjoint_left.mp hdisjC (Finset.mem_insert_self r Nr) (hITSA' h)
      exact ⟨{
        I0 := D'.I0, M := D'.M, T := C ∪ D'.T, S := D'.S,
        m2 := D'.m2, t3 := D'.t3 + 1, ks := D'.ks,
        Irest := insert r D'.Irest, ITS := insert r D'.ITS,
        disj_I0_M := D'.disj_I0_M,
        disj_I0_T := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hI0A').symm, D'.disj_I0_T⟩,
        disj_I0_S := D'.disj_I0_S,
        disj_M_T := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hMA').symm, D'.disj_M_T⟩,
        disj_M_S := D'.disj_M_S,
        disj_T_S := Finset.disjoint_union_left.mpr ⟨hC_sub_disj _ hSA', D'.disj_T_S⟩,
        union_eq := by
          ext x; rw [← hCA'_un]; simp only [Finset.mem_union, hmemA']; tauto,
        card_M := D'.card_M,
        card_T := by rw [Finset.card_union_of_disjoint (hC_sub_disj _ hTA'), hCcard, hd2, D'.card_T]; omega,
        ks_valid := D'.ks_valid,
        edges_eq := by
          have hu := edgeCount_union_disjoint G hdisjC
          rw [hCA'_un, heC, crossEdges_eq_zero G hno_cross, D'.edges_eq] at hu; omega,
        Irest_sub := by
          intro x hx; rcases Finset.mem_insert.mp hx with hxr | hx'
          · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_self r Nr)))
          · have := D'.Irest_sub hx'; simp only [Finset.mem_union] at this ⊢; tauto,
        Irest_card := by rw [Finset.card_insert_of_notMem hr_not_Irest, D'.Irest_card]; omega,
        Irest_indep := by
          intro u hu v hv guv
          rcases Finset.mem_insert.mp hu with hur | hu' <;> rcases Finset.mem_insert.mp hv with hvr | hv'
          · rw [hur, hvr] at guv; exact G.loopless.irrefl r guv
          · rw [hur] at guv; exact hno_cross r (Finset.mem_insert_self r Nr) v (hIrestA' hv') guv
          · rw [hvr] at guv; exact hno_cross r (Finset.mem_insert_self r Nr) u (hIrestA' hu') guv.symm
          · exact D'.Irest_indep u hu' v hv' guv,
        ITS_sub := by
          intro x hx; rcases Finset.mem_insert.mp hx with hxr | hx'
          · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self r Nr))
          · have := D'.ITS_sub hx'; simp only [Finset.mem_union] at this ⊢; tauto,
        ITS_card := by rw [Finset.card_insert_of_notMem hr_not_ITS, D'.ITS_card]; omega,
        ITS_indep := by
          intro u hu v hv guv
          rcases Finset.mem_insert.mp hu with hur | hu' <;> rcases Finset.mem_insert.mp hv with hvr | hv'
          · rw [hur, hvr] at guv; exact G.loopless.irrefl r guv
          · rw [hur] at guv; exact hno_cross r (Finset.mem_insert_self r Nr) v (hITSA' hv') guv
          · rw [hvr] at guv; exact hno_cross r (Finset.mem_insert_self r Nr) u (hITSA' hu') guv.symm
          · exact D'.ITS_indep u hu' v hv' guv,
        I0_iso := fun x hx y hy gxy => by
          rw [← hCA'_un] at hy
          rcases Finset.mem_union.mp hy with hyC | hyA'
          · exact hno_cross y hyC x (hI0A' hx) gxy.symm
          · exact D'.I0_iso x hx y hyA' gxy,
        M_deg1 := fun x hx => by
          obtain ⟨hd1', y, hyM', gxy⟩ := D'.M_deg1 x hx
          have hdeg_eq : degIn G A x = degIn G A' x := by
            unfold degIn; congr 1; ext z; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hzA, gxz⟩ => ⟨(Finset.mem_union.mp (hCA'_un ▸ hzA)).resolve_left
                (fun hzC => hno_cross z hzC x (hMA' hx) gxz.symm), gxz⟩,
              fun ⟨hzA', gxz⟩ => ⟨Finset.sdiff_subset hzA', gxz⟩⟩
          exact ⟨hdeg_eq ▸ hd1', y, hyM', gxy⟩,
        M_partner_unique := fun x hx y hy gxy => by
          rw [← hCA'_un] at hy
          rcases Finset.mem_union.mp hy with hyC | hyA'
          · exact absurd gxy.symm (hno_cross y hyC x (hMA' hx))
          · exact D'.M_partner_unique x hx y hyA' gxy,
        T_in_k3 := fun x hx => by
          rcases Finset.mem_union.mp hx with hxC | hxT'
          · rw [hC_eq] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
            have hrC : r ∈ C ∪ D'.T := Finset.mem_union_left _ (by rw [hC_eq]; simp)
            have haC : a ∈ C ∪ D'.T := Finset.mem_union_left _ (by rw [hC_eq]; simp)
            have hbC : b ∈ C ∪ D'.T := Finset.mem_union_left _ (by rw [hC_eq]; simp)
            rcases hxC with rfl | rfl | rfl
            · exact ⟨a, haC, b, hbC, gra.ne, grb.ne, gab.ne, gra, gab, grb⟩
            · exact ⟨r, hrC, b, hbC, gra.ne.symm, gab.ne, grb.ne, gra.symm, grb, gab⟩
            · exact ⟨r, hrC, a, haC, grb.ne.symm, gab.ne.symm, gra.ne, grb.symm, gra, gab.symm⟩
          · obtain ⟨y, hy, z, hz, hxy, hxz, hyz, g1, g2, g3⟩ := D'.T_in_k3 x hxT'
            exact ⟨y, Finset.mem_union_right _ hy, z, Finset.mem_union_right _ hz, hxy, hxz, hyz, g1, g2, g3⟩,
        S_in_star := D'.S_in_star,
        has_k3_of_t3 := fun _ => ⟨r, Finset.mem_union_left _ (by rw [hC_eq]; simp),
          a, Finset.mem_union_left _ (by rw [hC_eq]; simp),
          b, Finset.mem_union_left _ (by rw [hC_eq]; simp),
          gra.ne, grb.ne, gab.ne, gra, gab, grb⟩,
        has_edge_of_m2 := D'.has_edge_of_m2
      }⟩
    · -- Otherwise Nr is INDEPENDENT, so C = {r} ∪ Nr is a star K_{1, d} (d ≥ 2)!
      have hNr_indep : ∀ a ∈ Nr, ∀ b ∈ Nr, ¬ G.Adj a b := by
        intro a ha b hb gab
        by_cases hd2 : d = 2
        · exact hk3 ⟨hd2, a, ha, b, hb, gab⟩
        · have hNr3 : 3 ≤ Nr.card := by omega
          obtain ⟨c, hcNr, hca, hcb⟩ := exists_mem_not_two hNr3 a b
          obtain ⟨haA, gra⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbA, grb⟩ := Finset.mem_filter.mp hb
          obtain ⟨hcA, grc⟩ := Finset.mem_filter.mp hcNr
          exact hp4A c hcA r hrA a haA b hbA grc.ne.symm hca hcb gra.ne grb.ne gab.ne grc.symm gra gab
      have heC : edgeCount G C = d := by
        have h1 := edgeCount_insert G hr_not_Nr
        rw [edgeCount_indep_eq_zero G hNr_indep] at h1
        change edgeCount G C = 0 + degIn G Nr r at h1
        have hd_eq : degIn G Nr r = d := by
          unfold degIn; rw [Finset.filter_true_of_mem (fun x hx => (Finset.mem_filter.mp hx).2), hNr_card]
        omega
      have hdisj_Nr_Irest : Disjoint Nr D'.Irest :=
        Finset.disjoint_of_subset_left (Finset.subset_insert r Nr) (hC_sub_disj _ hIrestA')
      have hdisj_Nr_ITS : Disjoint Nr D'.ITS :=
        Finset.disjoint_of_subset_left (Finset.subset_insert r Nr) (hC_sub_disj _ hITSA')
      have hks_new : (C ∪ D'.S).card = 0 ∧ D'.ks + 1 = 0 ∨ 1 ≤ D'.ks + 1 ∧ 3 * (D'.ks + 1) ≤ (C ∪ D'.S).card := by
        right
        rw [Finset.card_union_of_disjoint (hC_sub_disj _ hSA'), hCcard]
        rcases D'.ks_valid with ⟨hS0, hks0⟩ | ⟨h1, h3⟩
        · omega
        · omega
      have hSk_eq : (C ∪ D'.S).card - (D'.ks + 1) = d + (D'.S.card - D'.ks) := by
        rw [Finset.card_union_of_disjoint (hC_sub_disj _ hSA'), hCcard]
        rcases D'.ks_valid with ⟨hS0, hks0⟩ | ⟨h1, h3⟩ <;> omega
      exact ⟨{
        I0 := D'.I0, M := D'.M, T := D'.T, S := C ∪ D'.S,
        m2 := D'.m2, t3 := D'.t3, ks := D'.ks + 1,
        Irest := Nr ∪ D'.Irest, ITS := Nr ∪ D'.ITS,
        disj_I0_M := D'.disj_I0_M, disj_I0_T := D'.disj_I0_T,
        disj_I0_S := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hI0A').symm, D'.disj_I0_S⟩,
        disj_M_T := D'.disj_M_T,
        disj_M_S := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hMA').symm, D'.disj_M_S⟩,
        disj_T_S := Finset.disjoint_union_right.mpr ⟨(hC_sub_disj _ hTA').symm, D'.disj_T_S⟩,
        union_eq := by
          ext x; rw [← hCA'_un]; simp only [Finset.mem_union, hmemA']; tauto,
        card_M := D'.card_M, card_T := D'.card_T, ks_valid := hks_new,
        edges_eq := by
          have hu := edgeCount_union_disjoint G hdisjC
          rw [hCA'_un, heC, crossEdges_eq_zero G hno_cross, D'.edges_eq] at hu
          rw [hSk_eq]; omega,
        Irest_sub := by
          intro x hx; rcases Finset.mem_union.mp hx with hxNr | hx'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxNr))
          · have := D'.Irest_sub hx'; simp only [Finset.mem_union] at this ⊢; tauto,
        Irest_card := by rw [Finset.card_union_of_disjoint hdisj_Nr_Irest, hNr_card, D'.Irest_card, hSk_eq]; omega,
        Irest_indep := by
          intro u hu v hv guv
          rcases Finset.mem_union.mp hu with huN | hu' <;> rcases Finset.mem_union.mp hv with hvN | hv'
          · exact hNr_indep u huN v hvN guv
          · exact hno_cross u (Finset.mem_insert_of_mem huN) v (hIrestA' hv') guv
          · exact hno_cross v (Finset.mem_insert_of_mem hvN) u (hIrestA' hu') guv.symm
          · exact D'.Irest_indep u hu' v hv' guv,
        ITS_sub := by
          intro x hx; rcases Finset.mem_union.mp hx with hxNr | hx'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxNr))
          · have := D'.ITS_sub hx'; simp only [Finset.mem_union] at this ⊢; tauto,
        ITS_card := by rw [Finset.card_union_of_disjoint hdisj_Nr_ITS, hNr_card, D'.ITS_card, hSk_eq]; omega,
        ITS_indep := by
          intro u hu v hv guv
          rcases Finset.mem_union.mp hu with huN | hu' <;> rcases Finset.mem_union.mp hv with hvN | hv'
          · exact hNr_indep u huN v hvN guv
          · exact hno_cross u (Finset.mem_insert_of_mem huN) v (hITSA' hv') guv
          · exact hno_cross v (Finset.mem_insert_of_mem hvN) u (hITSA' hu') guv.symm
          · exact D'.ITS_indep u hu' v hv' guv,
        I0_iso := fun x hx y hy gxy => by
          rw [← hCA'_un] at hy
          rcases Finset.mem_union.mp hy with hyC | hyA'
          · exact hno_cross y hyC x (hI0A' hx) gxy.symm
          · exact D'.I0_iso x hx y hyA' gxy,
        M_deg1 := fun x hx => by
          obtain ⟨hd1', y, hyM', gxy⟩ := D'.M_deg1 x hx
          have hdeg_eq : degIn G A x = degIn G A' x := by
            unfold degIn; congr 1; ext z; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hzA, gxz⟩ => ⟨(Finset.mem_union.mp (hCA'_un ▸ hzA)).resolve_left
                (fun hzC => hno_cross z hzC x (hMA' hx) gxz.symm), gxz⟩,
              fun ⟨hzA', gxz⟩ => ⟨Finset.sdiff_subset hzA', gxz⟩⟩
          exact ⟨hdeg_eq ▸ hd1', y, hyM', gxy⟩,
        M_partner_unique := fun x hx y hy gxy => by
          rw [← hCA'_un] at hy
          rcases Finset.mem_union.mp hy with hyC | hyA'
          · exact absurd gxy.symm (hno_cross y hyC x (hMA' hx))
          · exact D'.M_partner_unique x hx y hyA' gxy,
        T_in_k3 := D'.T_in_k3,
        S_in_star := fun x hx => by
          rcases Finset.mem_union.mp hx with hxC | hxS'
          · rcases Finset.mem_insert.mp hxC with rfl | hxNr
            · obtain ⟨a, ha, b, hb, hab⟩ := exists_two_of_card_ge_two hNr_ge2
              exact ⟨a, Finset.mem_union_left _ (Finset.mem_insert_of_mem ha),
                b, Finset.mem_union_left _ (Finset.mem_insert_of_mem hb), hab,
                Or.inl ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩
            · obtain ⟨b, hb, hbx⟩ := exists_mem_not_eq hNr_ge2 x
              exact ⟨r, Finset.mem_union_left _ (Finset.mem_insert_self r Nr),
                b, Finset.mem_union_left _ (Finset.mem_insert_of_mem hb), (Finset.mem_filter.mp hb).2.ne,
                Or.inr ⟨(Finset.mem_filter.mp hxNr).2.symm, (Finset.mem_filter.mp hb).2, hbx.symm⟩⟩
          · obtain ⟨a, ha, b, hb, hab, hor⟩ := D'.S_in_star x hxS'
            exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, hab, hor⟩,
        has_k3_of_t3 := D'.has_k3_of_t3, has_edge_of_m2 := D'.has_edge_of_m2
      }⟩

/-- Corollaries of `P4Decomp` for any `P_4`-free graph on `H : Finset V`:
1. `edgeCount G H ≤ (if H.card ≤ 1 then 0 else if H.card = 2 then 1 else if H.card = 4 then 3 else H.card)`.
2. `∃ I ⊆ H` independent with `H.card ≤ 3 * I.card` (i.e. `(H.card + 2) / 3 ≤ I.card`). -/
lemma p4_free_edge_and_alpha {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (hp4 : IsP4Free G H) :
    edgeCount G H ≤ (if H.card ≤ 1 then 0 else if H.card = 2 then 1 else if H.card = 4 then 3 else H.card) ∧
    ∃ I : Finset V, I ⊆ H ∧ (H.card + 2) / 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) := by
  let D := p4_free_decomp G H hp4
  have hcard : D.I0.card + 2 * D.m2 + 3 * D.t3 + D.S.card = H.card := by
    have h1 := Finset.card_union_of_disjoint D.disj_I0_M
    have h2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.disj_I0_T, D.disj_M_T⟩)
    have h3 := Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨D.disj_I0_S, D.disj_M_S⟩, D.disj_T_S⟩)
    rw [D.union_eq] at h3
    have := D.card_M; have := D.card_T; omega
  have he : edgeCount G H = D.m2 + 3 * D.t3 + (D.S.card - D.ks) := D.edges_eq
  have hks := D.ks_valid
  constructor
  · split_ifs with h1 h2 h4
    · rcases hks with ⟨hS0, hks0⟩ | ⟨h1', h3'⟩ <;> omega
    · rcases hks with ⟨hS0, hks0⟩ | ⟨h1', h3'⟩ <;> omega
    · rcases hks with ⟨hS0, hks0⟩ | ⟨h1', h3'⟩ <;> omega
    · rcases hks with ⟨hS0, hks0⟩ | ⟨h1', h3'⟩ <;> omega
  · have hdisj_I : Disjoint D.I0 D.Irest :=
      Finset.disjoint_of_subset_right D.Irest_sub
        (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨D.disj_I0_M, D.disj_I0_T⟩, D.disj_I0_S⟩)
    refine ⟨D.I0 ∪ D.Irest, ?_, ?_, ?_⟩
    · intro x hx; rw [← D.union_eq]; rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · have := D.Irest_sub h; simp only [Finset.mem_union] at this ⊢; tauto
    · rw [Finset.card_union_of_disjoint hdisj_I, D.Irest_card]
      rcases hks with ⟨hS0, hks0⟩ | ⟨h1', h3'⟩ <;> omega
    · intro u hu v hv guv
      have hH : ∀ w ∈ D.Irest, w ∈ H := fun w hw => by
        rw [← D.union_eq]; have := D.Irest_sub hw; simp only [Finset.mem_union] at this ⊢; tauto
      rcases Finset.mem_union.mp hu with hu0 | huR <;> rcases Finset.mem_union.mp hv with hv0 | hvR
      · exact D.I0_iso u hu0 v (by rw [← D.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv0))) guv
      · exact D.I0_iso u hu0 v (hH v hvR) guv
      · exact D.I0_iso v hv0 u (hH u huR) guv.symm
      · exact D.Irest_indep u huR v hvR guv

end R3OddSmall
