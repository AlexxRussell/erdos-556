module

public import Erdos556Lib.OddSmallBase

@[expose] public section

/-!
# Stability, `R(C_5, C_5) = 9`, `e(9-set) ≥ 3`, and Strong Bridge `α ≤ 7` for `R_3(C_5) = 17`

Proves:
1. `ramsey_3_3_le_6`: Every 2-coloring of `≥ 6` vertices has a monochromatic triangle.
2. `two_color_k7_clique4`: Every `C_5`-free 2-coloring of `7` vertices has a monochromatic `K_4`.
3. `two_color_k7_structure`: Every `C_5`-free 2-coloring of `7` vertices decomposes into
   `(P, Q)` (`4 + 3`) cliques in one color with at most a star of cross-edges in that color.
4. `two_color_k8_structure`: Every `C_5`-free 2-coloring of `8` vertices decomposes into
   `(P, Q)` (`4 + 4`) cliques in one color with `≤ 1` cross-edge in that color.
5. `ramsey_c5_2color_9`: `R(C_5, C_5) ≤ 9`.
6. `k9_minus_le2_edges_ramsey`: Any `9`-set in a `C_5`-free 3-coloring has `≥ 3` edges in each color.
7. `alpha_le_seven_k17`: Every monochromatic independent set in a `C_5`-free 3-coloring of `K_{17}`
   has size `≤ 7`.
-/

open SimpleGraph Finset

namespace R3OddSmall

/-! ## Helper: picking distinct elements from Finsets -/

lemma exists_mem_of_card_pos {α : Type*} {s : Finset α} (h : 0 < s.card) :
    ∃ x, x ∈ s := Finset.card_pos.mp h

lemma exists_two_of_card_ge_two {α : Type*} [DecidableEq α] {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
  exact ⟨a, ha, b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1.symm⟩

lemma exists_three_of_card_ge_three {α : Type*} [DecidableEq α] {s : Finset α} (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_two_of_card_ge_two h1
  exact ⟨a, ha, b, (Finset.mem_erase.mp hb).2, c, (Finset.mem_erase.mp hc).2,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm, hbc⟩

lemma exists_four_of_card_ge_four {α : Type*} [DecidableEq α] {s : Finset α} (h : 4 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 3 ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := exists_three_of_card_ge_three h1
  exact ⟨a, ha, b, (Finset.mem_erase.mp hb).2, c, (Finset.mem_erase.mp hc).2,
    d, (Finset.mem_erase.mp hd).2,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm,
    (Finset.mem_erase.mp hd).1.symm, hbc, hbd, hcd⟩

lemma exists_mem_not_eq {α : Type*} [DecidableEq α] {s : Finset α} (h : 2 ≤ s.card) (x : α) :
    ∃ y ∈ s, y ≠ x := by
  have h1 : 0 < (s.erase x).card := by
    have := Finset.card_erase_le (s := s) (a := x)
    by_cases hx : x ∈ s
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
  exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩

lemma exists_mem_not_two {α : Type*} [DecidableEq α] {s : Finset α} (h : 3 ≤ s.card) (x y : α) :
    ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
  have h1 : 2 ≤ (s.erase x).card := by
    by_cases hx : x ∈ s
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨z, hz, hzy⟩ := exists_mem_not_eq h1 y
  exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1, hzy⟩

lemma exists_mem_not_three {α : Type*} [DecidableEq α] {s : Finset α} (h : 4 ≤ s.card)
    (x y z : α) : ∃ w ∈ s, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  have h1 : 3 ≤ (s.erase x).card := by
    by_cases hx : x ∈ s
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨w, hw, hwy, hwz⟩ := exists_mem_not_two h1 y z
  exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1, hwy, hwz⟩

lemma inter_card_ge {α : Type*} [DecidableEq α] {A B U : Finset α}
    (hA : A ⊆ U) (hB : B ⊆ U) :
    A.card + B.card ≤ (A ∩ B).card + U.card := by
  have hun : (A ∪ B).card ≤ U.card := Finset.card_le_card (Finset.union_subset hA hB)
  have h := Finset.card_union_add_card_inter A B
  omega

lemma nodup5 {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, not_false⟩

/-! ## 1. `R(3, 3) ≤ 6` -/

def IsClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

lemma card_three_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩

lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, card_three_of_ne hbc hbd hcd]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac, had⟩

lemma subset_three_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ({a, b, c} : Finset α) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

lemma subset_four_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {a b c d : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : ({a, b, c, d} : Finset α) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

lemma isClique_three {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : IsClique G {a, b, c} := by
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl huv
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl huv

lemma isClique_four {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : IsClique G {a, b, c, d} := by
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · exact hab
  · exact hac
  · exact had
  · exact hab.symm
  · exact absurd rfl huv
  · exact hbc
  · exact hbd
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl huv
  · exact hcd
  · exact had.symm
  · exact hbd.symm
  · exact hcd.symm
  · exact absurd rfl huv

theorem ramsey_3_3_le_6 {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS : 6 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v) :
    (∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧ IsClique B T) ∨
    (∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧ IsClique G T) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let R := S.erase v
  let NB := R.filter (B.Adj v)
  let NG := R.filter (G.Adj v)
  have hR : 5 ≤ R.card := by rw [Finset.card_erase_of_mem hv]; omega
  have hsub : R ⊆ NB ∪ NG := by
    intro u hu
    obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
    rcases hcov v hv u huS hne.symm with hb | hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hg⟩)
  have hsum : 5 ≤ NB.card + NG.card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le NB NG)
    omega
  by_cases hB3 : 3 ≤ NB.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_card_ge_three hB3
    obtain ⟨haR, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbR, hvb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcR, hvc⟩ := Finset.mem_filter.mp hc
    have haS := (Finset.mem_erase.mp haR).2
    have hbS := (Finset.mem_erase.mp hbR).2
    have hcS := (Finset.mem_erase.mp hcR).2
    have hva' : v ≠ a := (Finset.mem_erase.mp haR).1.symm
    have hvb' : v ≠ b := (Finset.mem_erase.mp hbR).1.symm
    have hvc' : v ≠ c := (Finset.mem_erase.mp hcR).1.symm
    by_cases h1 : B.Adj a b
    · exact Or.inl ⟨{v, a, b}, subset_three_of_mem hv haS hbS, card_three_of_ne hva' hvb' hab,
        isClique_three hva hvb h1⟩
    · by_cases h2 : B.Adj a c
      · exact Or.inl ⟨{v, a, c}, subset_three_of_mem hv haS hcS, card_three_of_ne hva' hvc' hac,
          isClique_three hva hvc h2⟩
      · by_cases h3 : B.Adj b c
        · exact Or.inl ⟨{v, b, c}, subset_three_of_mem hv hbS hcS, card_three_of_ne hvb' hvc' hbc,
            isClique_three hvb hvc h3⟩
        · exact Or.inr ⟨{a, b, c}, subset_three_of_mem haS hbS hcS, card_three_of_ne hab hac hbc,
            isClique_three ((hcov a haS b hbS hab).resolve_left h1)
              ((hcov a haS c hcS hac).resolve_left h2) ((hcov b hbS c hcS hbc).resolve_left h3)⟩
  · have hG3 : 3 ≤ NG.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_card_ge_three hG3
    obtain ⟨haR, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbR, hvb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcR, hvc⟩ := Finset.mem_filter.mp hc
    have haS := (Finset.mem_erase.mp haR).2
    have hbS := (Finset.mem_erase.mp hbR).2
    have hcS := (Finset.mem_erase.mp hcR).2
    have hva' : v ≠ a := (Finset.mem_erase.mp haR).1.symm
    have hvb' : v ≠ b := (Finset.mem_erase.mp hbR).1.symm
    have hvc' : v ≠ c := (Finset.mem_erase.mp hcR).1.symm
    by_cases h1 : G.Adj a b
    · exact Or.inr ⟨{v, a, b}, subset_three_of_mem hv haS hbS, card_three_of_ne hva' hvb' hab,
        isClique_three hva hvb h1⟩
    · by_cases h2 : G.Adj a c
      · exact Or.inr ⟨{v, a, c}, subset_three_of_mem hv haS hcS, card_three_of_ne hva' hvc' hac,
          isClique_three hva hvc h2⟩
      · by_cases h3 : G.Adj b c
        · exact Or.inr ⟨{v, b, c}, subset_three_of_mem hv hbS hcS, card_three_of_ne hvb' hvc' hbc,
            isClique_three hvb hvc h3⟩
        · exact Or.inl ⟨{a, b, c}, subset_three_of_mem haS hbS hcS, card_three_of_ne hab hac hbc,
            isClique_three ((hcov a haS b hbS hab).resolve_right h1)
              ((hcov a haS c hcS hac).resolve_right h2) ((hcov b hbS c hcS hbc).resolve_right h3)⟩

/-! ## 2. Every `C_5`-free 2-coloring of `≥ 7` vertices contains a monochromatic `K_4` -/

lemma clique4_of_triangle {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS : 7 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G))
    (T : Finset V) (hTS : T ⊆ S) (hT3 : T.card = 3) (hTG : IsClique G T) :
    (∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ IsClique B K) ∨
    (∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ IsClique G K) := by
  by_contra hno
  push Not at hno
  obtain ⟨hnoB, hnoG⟩ := hno
  let R := S \ T
  have hR4 : 4 ≤ R.card := by rw [Finset.card_sdiff_of_subset hTS]; omega
  -- Helper: no x ∈ R has 3 G-neighbors in T
  have hdegG_le2 : ∀ x ∈ R, degIn G T x ≤ 2 := by
    intro x hx
    by_contra h3
    have h3' : degIn G T x = 3 := by
      have := degIn_le_card G T x; omega
    have hsub : T ⊆ T.filter (G.Adj x) := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj x) T) (show T.card ≤ (T.filter (G.Adj x)).card by unfold degIn at h3'; omega)
      rw [heq]
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    apply hnoG (insert x T) (Finset.insert_subset hxS hTS) (by rw [Finset.card_insert_of_notMem hxT, hT3])
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact absurd rfl huv
    · exact (Finset.mem_filter.mp (hsub hvT)).2
    · exact (Finset.mem_filter.mp (hsub huT)).2.symm
    · exact hTG u huT v hvT huv
  -- Helper: complementary degrees on T sum to 3
  have hdeg_sum : ∀ x ∈ R, degIn B T x + degIn G T x = 3 := by
    intro x hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxT := (Finset.mem_sdiff.mp hx).2
    have hdis : Disjoint (T.filter (B.Adj x)) (T.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact hdisj x hxS t (hTS (Finset.mem_filter.mp h1).1)
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hun : T.filter (B.Adj x) ∪ T.filter (G.Adj x) = T := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht
        have hne : x ≠ t := fun heq => hxT (heq ▸ ht)
        rcases hcov x hxS t (hTS ht) hne with hb | hg
        · exact Or.inl ⟨ht, hb⟩
        · exact Or.inr ⟨ht, hg⟩
    unfold degIn
    rw [← Finset.card_union_of_disjoint hdis, hun, hT3]
  -- Helper: G-edge between x, y ∈ R with distinct G-neighbors in T gives G-C_5
  have hno_G_edge_diff : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y →
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj x u → G.Adj y v → False := by
    intro x hx y hy hxy gxy u hu v hv huv gxu gyv
    obtain ⟨w, hw, hwu, hwv⟩ := exists_mem_not_two (by omega : 3 ≤ T.card) u v
    have hxT := (Finset.mem_sdiff.mp hx).2
    have hyT := (Finset.mem_sdiff.mp hy).2
    have hnd : [x, y, v, w, u].Nodup := nodup5 hxy
      (fun h => hxT (h ▸ hv)) (fun h => hxT (h ▸ hw)) (fun h => hxT (h ▸ hu))
      (fun h => hyT (h ▸ hv)) (fun h => hyT (h ▸ hw)) (fun h => hyT (h ▸ hu))
      hwv.symm huv.symm hwu
    exact hG (has_c5_of_nodup x y v w u hnd gxy gyv (hTG v hv w hw hwv.symm)
      (hTG w hw u hu hwu) gxu.symm)
  -- Helper: no G-edge between x (degG=2) and y (degG>=1) in R
  have hB_of_degG2_ge1 : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      degIn G T x = 2 → 1 ≤ degIn G T y → B.Adj x y := by
    intro x hx y hy hxy hx2 hy1
    refine (hcov x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy).resolve_right ?_
    intro gxy
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj y)).card by unfold degIn at hy1; omega)
    obtain ⟨hvT, gyv⟩ := Finset.mem_filter.mp hv
    obtain ⟨u, hu, huv⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (G.Adj x)).card by unfold degIn at hx2; omega) v
    obtain ⟨huT, gxu⟩ := Finset.mem_filter.mp hu
    exact hno_G_edge_diff x hx y hy hxy gxy u huT v hvT huv gxu gyv
  let R2 := R.filter (fun x => degIn G T x = 2)
  let R1 := R.filter (fun x => degIn G T x = 1)
  let R0 := R.filter (fun x => degIn G T x = 0)
  have hpart : R2.card + R1.card + R0.card = R.card := by
    have hdis12 : Disjoint R2 R1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hdis120 : Disjoint (R2 ∪ R1) R0 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have c := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have a := (Finset.mem_filter.mp h).2; omega
      · have b := (Finset.mem_filter.mp h).2; omega
    have hun : (R2 ∪ R1) ∪ R0 = R := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, R2, R1, R0]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hle := hdegG_le2 x hx
        by_cases h2 : degIn G T x = 2
        · exact Or.inl (Or.inl ⟨hx, h2⟩)
        · by_cases h1 : degIn G T x = 1
          · exact Or.inl (Or.inr ⟨hx, h1⟩)
          · exact Or.inr ⟨hx, by omega⟩
    rw [← Finset.card_union_of_disjoint hdis12, ← Finset.card_union_of_disjoint hdis120, hun]
  -- Helper: B-complete from R0 to T
  have hR0_B : ∀ z ∈ R0, ∀ t ∈ T, B.Adj z t := by
    intro z hz t ht
    have hzR := (Finset.mem_filter.mp hz).1
    have hz0 := (Finset.mem_filter.mp hz).2
    have hne : z ≠ t := fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ ht)
    refine (hcov z (Finset.mem_sdiff.mp hzR).1 t (hTS ht) hne).resolve_right fun hgt => ?_
    have hpos : 0 < degIn G T z := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
    omega
  -- Helper: R2 is a B-clique, so |R2| ≤ 3
  have hR2_clique : IsClique B R2 := fun x hx y hy hxy =>
    hB_of_degG2_ge1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      (Finset.mem_filter.mp hx).2 (by rw [(Finset.mem_filter.mp hy).2]; omega)
  have hR2_le3 : R2.card ≤ 3 := by
    by_contra h4
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      exists_four_of_card_ge_four (by omega : 4 ≤ R2.card)
    exact hnoB {a, b, c, d}
      (subset_four_of_mem (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1)
      (card_four_of_ne hab hac had hbc hbd hcd)
      (isClique_four (hR2_clique a ha b hb hab) (hR2_clique a ha c hc hac)
        (hR2_clique a ha d hd had) (hR2_clique b hb c hc hbc)
        (hR2_clique b hb d hd hbd) (hR2_clique c hc d hd hcd))
  -- Key Lemma A: R2, R1, R0 cannot ALL be nonempty!
  have hnot_all3 : ¬ (1 ≤ R2.card ∧ 1 ≤ R1.card ∧ 1 ≤ R0.card) := by
    rintro ⟨h2, h1, h0⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R2.card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < R1.card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
    have hxR := (Finset.mem_filter.mp hx).1; have hxG := (Finset.mem_filter.mp hx).2
    have hyR := (Finset.mem_filter.mp hy).1; have hyG := (Finset.mem_filter.mp hy).2
    have hzR := (Finset.mem_filter.mp hz).1
    have hxy : x ≠ y := fun h => by rw [h] at hxG; omega
    have hxz : x ≠ z := fun h => by rw [h] at hxG; have := (Finset.mem_filter.mp hz).2; omega
    have hyz : y ≠ z := fun h => by rw [h] at hyG; have := (Finset.mem_filter.mp hz).2; omega
    have hBxy : B.Adj x y := hB_of_degG2_ge1 x hxR y hyR hxy hxG (by omega)
    have hxB : degIn B T x = 1 := by have := hdeg_sum x hxR; omega
    have hyB : degIn B T y = 2 := by have := hdeg_sum y hyR; omega
    obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x)).card by unfold degIn at hxB; omega)
    obtain ⟨ht0T, bxt0⟩ := Finset.mem_filter.mp ht0
    obtain ⟨ta, hta, htat0⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (B.Adj y)).card by unfold degIn at hyB; omega) t0
    obtain ⟨htaT, byta⟩ := Finset.mem_filter.mp hta
    have hxT := (Finset.mem_sdiff.mp hxR).2
    have hyT := (Finset.mem_sdiff.mp hyR).2
    have hzT := (Finset.mem_sdiff.mp hzR).2
    have hnd : [x, t0, z, ta, y].Nodup := nodup5
      (fun h => hxT (h ▸ ht0T)) hxz (fun h => hxT (h ▸ htaT)) hxy
      (fun h => hzT (h.symm ▸ ht0T)) htat0.symm (fun h => hyT (h.symm ▸ ht0T))
      (fun h => hzT (h ▸ htaT)) hyz.symm (fun h => hyT (h.symm ▸ htaT))
    exact hB (has_c5_of_nodup x t0 z ta y hnd bxt0 (hR0_B z hz t0 ht0T).symm
      (hR0_B z hz ta htaT) byta.symm hBxy.symm)
  -- Key Lemma B: if x1, x2 ∈ R2 (x1 ≠ x2) and z ∈ R0, then x1 and x2 have the SAME B-neighbor in T!
  have hsameB_of_R0 : ∀ x1 ∈ R2, ∀ x2 ∈ R2, x1 ≠ x2 → ∀ z ∈ R0,
      ∀ t1 ∈ T, ∀ t2 ∈ T, B.Adj x1 t1 → B.Adj x2 t2 → t1 = t2 := by
    intro x1 hx1 x2 hx2 h12 z hz t1 ht1 t2 ht2 bx1 bx2
    by_contra hne
    have hx1R := (Finset.mem_filter.mp hx1).1; have hx2R := (Finset.mem_filter.mp hx2).1
    have hzR := (Finset.mem_filter.mp hz).1
    have hx1T := (Finset.mem_sdiff.mp hx1R).2; have hx2T := (Finset.mem_sdiff.mp hx2R).2
    have hzT := (Finset.mem_sdiff.mp hzR).2
    have h1z : x1 ≠ z := fun h => by
      have a := (Finset.mem_filter.mp hx1).2; have b := (Finset.mem_filter.mp hz).2; rw [h] at a; omega
    have h2z : x2 ≠ z := fun h => by
      have a := (Finset.mem_filter.mp hx2).2; have b := (Finset.mem_filter.mp hz).2; rw [h] at a; omega
    have hnd : [x1, t1, z, t2, x2].Nodup := nodup5
      (fun h => hx1T (h ▸ ht1)) h1z (fun h => hx1T (h ▸ ht2)) h12
      (fun h => hzT (h.symm ▸ ht1)) hne (fun h => hx2T (h.symm ▸ ht1))
      (fun h => hzT (h ▸ ht2)) h2z.symm (fun h => hx2T (h.symm ▸ ht2))
    exact hB (has_c5_of_nodup x1 t1 z t2 x2 hnd bx1 (hR0_B z hz t1 ht1).symm
      (hR0_B z hz t2 ht2) bx2.symm (hR2_clique x1 hx1 x2 hx2 h12).symm)
  -- Case split on R2.card ∈ {3, 2, 1, 0}
  by_cases hR2_3 : R2.card = 3
  · -- |R2| = 3: remaining vertex in R is in R1 (gives B-K_4!) or R0 (all 3 share same B-nbr t0 -> B-K_4!)
    obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := exists_three_of_card_ge_three (show 3 ≤ R2.card by omega)
    by_cases hR1_pos : 1 ≤ R1.card
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < R1.card)
      have hyR := (Finset.mem_filter.mp hy).1
      have hne1 : x1 ≠ y := fun h => by
        have a := (Finset.mem_filter.mp hx1).2; have b := (Finset.mem_filter.mp hy).2; rw [h] at a; omega
      have hne2 : x2 ≠ y := fun h => by
        have a := (Finset.mem_filter.mp hx2).2; have b := (Finset.mem_filter.mp hy).2; rw [h] at a; omega
      have hne3 : x3 ≠ y := fun h => by
        have a := (Finset.mem_filter.mp hx3).2; have b := (Finset.mem_filter.mp hy).2; rw [h] at a; omega
      have b1y := hB_of_degG2_ge1 x1 (Finset.mem_filter.mp hx1).1 y hyR hne1
        (Finset.mem_filter.mp hx1).2 (by rw [(Finset.mem_filter.mp hy).2])
      have b2y := hB_of_degG2_ge1 x2 (Finset.mem_filter.mp hx2).1 y hyR hne2
        (Finset.mem_filter.mp hx2).2 (by rw [(Finset.mem_filter.mp hy).2])
      have b3y := hB_of_degG2_ge1 x3 (Finset.mem_filter.mp hx3).1 y hyR hne3
        (Finset.mem_filter.mp hx3).2 (by rw [(Finset.mem_filter.mp hy).2])
      exact hnoB {x1, x2, x3, y}
        (subset_four_of_mem (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).1
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx3).1).1
          (Finset.mem_sdiff.mp hyR).1)
        (card_four_of_ne h12 h13 hne1 h23 hne2 hne3)
        (isClique_four (hR2_clique x1 hx1 x2 hx2 h12) (hR2_clique x1 hx1 x3 hx3 h13) b1y
          (hR2_clique x2 hx2 x3 hx3 h23) b2y b3y)
    · have hR0_pos : 1 ≤ R0.card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < R0.card)
      have hx1B : degIn B T x1 = 1 := by
        have := hdeg_sum x1 (Finset.mem_filter.mp hx1).1; have := (Finset.mem_filter.mp hx1).2; omega
      have hx2B : degIn B T x2 = 1 := by
        have := hdeg_sum x2 (Finset.mem_filter.mp hx2).1; have := (Finset.mem_filter.mp hx2).2; omega
      have hx3B : degIn B T x3 = 1 := by
        have := hdeg_sum x3 (Finset.mem_filter.mp hx3).1; have := (Finset.mem_filter.mp hx3).2; omega
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x1)).card by unfold degIn at hx1B; omega)
      obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x2)).card by unfold degIn at hx2B; omega)
      obtain ⟨t3, ht3⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x3)).card by unfold degIn at hx3B; omega)
      obtain ⟨ht1T, bx1⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2T, bx2⟩ := Finset.mem_filter.mp ht2
      obtain ⟨ht3T, bx3⟩ := Finset.mem_filter.mp ht3
      have heq12 := hsameB_of_R0 x1 hx1 x2 hx2 h12 z hz t1 ht1T t2 ht2T bx1 bx2
      have heq13 := hsameB_of_R0 x1 hx1 x3 hx3 h13 z hz t1 ht1T t3 ht3T bx1 bx3
      subst heq12; subst heq13
      have hne1 : x1 ≠ t1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (by rw [h]; exact ht1T)
      have hne2 : x2 ≠ t1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (by rw [h]; exact ht1T)
      have hne3 : x3 ≠ t1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx3).1).2 (by rw [h]; exact ht1T)
      exact hnoB {x1, x2, x3, t1}
        (subset_four_of_mem (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).1
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx3).1).1 (hTS ht1T))
        (card_four_of_ne h12 h13 hne1 h23 hne2 hne3)
        (isClique_four (hR2_clique x1 hx1 x2 hx2 h12) (hR2_clique x1 hx1 x3 hx3 h13) bx1
          (hR2_clique x2 hx2 x3 hx3 h23) bx2 bx3)
  · by_cases hR2_2 : R2.card = 2
    · obtain ⟨x1, hx1, x2, hx2, h12⟩ := exists_two_of_card_ge_two (by omega : 2 ≤ R2.card)
      -- By hnot_all3, either R1 = ∅ (so |R0| ≥ 2) or R0 = ∅ (so |R1| ≥ 2)
      by_cases hR1_ge2 : 2 ≤ R1.card
      · obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_two_of_card_ge_two hR1_ge2
        have hx1R := (Finset.mem_filter.mp hx1).1; have hx2R := (Finset.mem_filter.mp hx2).1
        have hy1R := (Finset.mem_filter.mp hy1).1; have hy2R := (Finset.mem_filter.mp hy2).1
        have hy1B : degIn B T y1 = 2 := by have := hdeg_sum y1 hy1R; have := (Finset.mem_filter.mp hy1).2; omega
        have hy2B : degIn B T y2 = 2 := by have := hdeg_sum y2 hy2R; have := (Finset.mem_filter.mp hy2).2; omega
        have hint : 1 ≤ ((T.filter (B.Adj y1)) ∩ (T.filter (B.Adj y2))).card := by
          have := inter_card_ge (Finset.filter_subset (B.Adj y1) T) (Finset.filter_subset (B.Adj y2) T)
          unfold degIn at hy1B hy2B; omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((T.filter (B.Adj y1)) ∩ (T.filter (B.Adj y2))).card)
        obtain ⟨ht1, ht2⟩ := Finset.mem_inter.mp ht
        obtain ⟨htT, by1t⟩ := Finset.mem_filter.mp ht1
        have by2t := (Finset.mem_filter.mp ht2).2
        have h1y1 : x1 ≠ y1 := fun h => by
          have a := (Finset.mem_filter.mp hx1).2; have b := (Finset.mem_filter.mp hy1).2; rw [h] at a; omega
        have h1y2 : x1 ≠ y2 := fun h => by
          have a := (Finset.mem_filter.mp hx1).2; have b := (Finset.mem_filter.mp hy2).2; rw [h] at a; omega
        have h2y1 : x2 ≠ y1 := fun h => by
          have a := (Finset.mem_filter.mp hx2).2; have b := (Finset.mem_filter.mp hy1).2; rw [h] at a; omega
        have h2y2 : x2 ≠ y2 := fun h => by
          have a := (Finset.mem_filter.mp hx2).2; have b := (Finset.mem_filter.mp hy2).2; rw [h] at a; omega
        have b2y1 := hB_of_degG2_ge1 x2 hx2R y1 hy1R h2y1 (Finset.mem_filter.mp hx2).2 (by rw [(Finset.mem_filter.mp hy1).2])
        have b1y2 := hB_of_degG2_ge1 x1 hx1R y2 hy2R h1y2 (Finset.mem_filter.mp hx1).2 (by rw [(Finset.mem_filter.mp hy2).2])
        have hnd : [x1, x2, y1, t, y2].Nodup := nodup5 h12 h1y1
          (fun h => (Finset.mem_sdiff.mp hx1R).2 (h ▸ htT)) h1y2 h2y1
          (fun h => (Finset.mem_sdiff.mp hx2R).2 (h ▸ htT)) h2y2
          (fun h => (Finset.mem_sdiff.mp hy1R).2 (h ▸ htT)) hy12
          (fun h => (Finset.mem_sdiff.mp hy2R).2 (h.symm ▸ htT))
        exact hB (has_c5_of_nodup x1 x2 y1 t y2 hnd (hR2_clique x1 hx1 x2 hx2 h12) b2y1 by1t
          by2t.symm b1y2.symm)
      · have hR0_ge2 : 2 ≤ R0.card := by
          by_cases h1 : 1 ≤ R1.card
          · have h0 : R0.card = 0 := by
              by_contra h0; exact hnot_all3 ⟨by omega, h1, by omega⟩
            omega
          · omega
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_of_card_ge_two hR0_ge2
        have hx1R := (Finset.mem_filter.mp hx1).1; have hx2R := (Finset.mem_filter.mp hx2).1
        have hz1R := (Finset.mem_filter.mp hz1).1; have hz2R := (Finset.mem_filter.mp hz2).1
        have hx1B : degIn B T x1 = 1 := by have := hdeg_sum x1 hx1R; have := (Finset.mem_filter.mp hx1).2; omega
        have hx2B : degIn B T x2 = 1 := by have := hdeg_sum x2 hx2R; have := (Finset.mem_filter.mp hx2).2; omega
        obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x1)).card by unfold degIn at hx1B; omega)
        obtain ⟨t0', ht0'⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x2)).card by unfold degIn at hx2B; omega)
        obtain ⟨ht0T, bx1t0⟩ := Finset.mem_filter.mp ht0
        obtain ⟨ht0'T, bx2t0'⟩ := Finset.mem_filter.mp ht0'
        have heq := hsameB_of_R0 x1 hx1 x2 hx2 h12 z1 hz1 t0 ht0T t0' ht0'T bx1t0 bx2t0'
        subst heq
        -- Both x1, x2 are G-adjacent to the other two vertices t1, t2 of T!
        obtain ⟨t1, ht1T, t2, ht2T, ht12⟩ := exists_two_of_card_ge_two
          (by rw [Finset.card_erase_of_mem ht0T, hT3] : 2 ≤ (T.erase t0).card)
        have ht1_ne : t1 ≠ t0 := (Finset.mem_erase.mp ht1T).1
        have ht2_ne : t2 ≠ t0 := (Finset.mem_erase.mp ht2T).1
        have ht1T' := (Finset.mem_erase.mp ht1T).2; have ht2T' := (Finset.mem_erase.mp ht2T).2
        have hnotB : ∀ x ∈ R2, B.Adj x t0 → ∀ t ∈ T, t ≠ t0 → G.Adj x t := by
          intro x hx bxt0 t ht hne
          have hxR := (Finset.mem_filter.mp hx).1
          have hxB1 : degIn B T x = 1 := by have := hdeg_sum x hxR; have := (Finset.mem_filter.mp hx).2; omega
          refine (hcov x (Finset.mem_sdiff.mp hxR).1 t (hTS ht)
            (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ ht))).resolve_left fun bxt => ?_
          have h2 : 2 ≤ (T.filter (B.Adj x)).card := by
            have hsub : ({t0, t} : Finset V) ⊆ T.filter (B.Adj x) := by
              intro u hu; simp at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨ht0T, bxt0⟩
              · exact Finset.mem_filter.mpr ⟨ht, bxt⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne.symm] at hc; exact hc
          unfold degIn at hxB1; omega
        have gx1t1 := hnotB x1 hx1 bx1t0 t1 ht1T' ht1_ne
        have gx2t2 := hnotB x2 hx2 bx2t0' t2 ht2T' ht2_ne
        have h1z1 : x1 ≠ z1 := fun h => by
          have a := (Finset.mem_filter.mp hx1).2; have b := (Finset.mem_filter.mp hz1).2; rw [h] at a; omega
        have h2z1 : x2 ≠ z1 := fun h => by
          have a := (Finset.mem_filter.mp hx2).2; have b := (Finset.mem_filter.mp hz1).2; rw [h] at a; omega
        -- Neither z1 can be B-adj to x1 nor to x2 (else t0 - z2 - t1 - z1 - x - t0 is B-C_5!)
        have hG_z1 : ∀ x ∈ R2, B.Adj x t0 → G.Adj z1 x := by
          intro x hx bxt0
          have hxR := (Finset.mem_filter.mp hx).1
          have hxz : z1 ≠ x := fun h => by
            have a := (Finset.mem_filter.mp hx).2; have b := (Finset.mem_filter.mp hz1).2; rw [h] at b; omega
          refine (hcov z1 (Finset.mem_sdiff.mp hz1R).1 x (Finset.mem_sdiff.mp hxR).1 hxz).resolve_left fun bz1x => ?_
          have hxz2 : x ≠ z2 := fun h => by
            have a := (Finset.mem_filter.mp hx).2; have b := (Finset.mem_filter.mp hz2).2; rw [h] at a; omega
          have hnd : [t0, z2, t1, z1, x].Nodup := nodup5
            (fun h => (Finset.mem_sdiff.mp hz2R).2 (h.symm ▸ ht0T)) ht1_ne.symm
            (fun h => (Finset.mem_sdiff.mp hz1R).2 (h.symm ▸ ht0T))
            (fun h => (Finset.mem_sdiff.mp hxR).2 (h.symm ▸ ht0T))
            (fun h => (Finset.mem_sdiff.mp hz2R).2 (h ▸ ht1T')) hz12.symm hxz2.symm
            (fun h => (Finset.mem_sdiff.mp hz1R).2 (h.symm ▸ ht1T'))
            (fun h => (Finset.mem_sdiff.mp hxR).2 (h.symm ▸ ht1T')) hxz
          exact hB (has_c5_of_nodup t0 z2 t1 z1 x hnd (hR0_B z2 hz2 t0 ht0T).symm
            (hR0_B z2 hz2 t1 ht1T') (hR0_B z1 hz1 t1 ht1T').symm bz1x bxt0)
        have gz1x1 := hG_z1 x1 hx1 bx1t0
        have gz1x2 := hG_z1 x2 hx2 bx2t0'
        have hnd : [t1, t2, x2, z1, x1].Nodup := nodup5 ht12
          (fun h => (Finset.mem_sdiff.mp hx2R).2 (h.symm ▸ ht1T'))
          (fun h => (Finset.mem_sdiff.mp hz1R).2 (h.symm ▸ ht1T'))
          (fun h => (Finset.mem_sdiff.mp hx1R).2 (h.symm ▸ ht1T'))
          (fun h => (Finset.mem_sdiff.mp hx2R).2 (h.symm ▸ ht2T'))
          (fun h => (Finset.mem_sdiff.mp hz1R).2 (h.symm ▸ ht2T'))
          (fun h => (Finset.mem_sdiff.mp hx1R).2 (h.symm ▸ ht2T'))
          h2z1 h12.symm h1z1.symm
        exact hG (has_c5_of_nodup t1 t2 x2 z1 x1 hnd (hTG t1 ht1T' t2 ht2T' ht12)
          gx2t2.symm gz1x2.symm gz1x1 gx1t1)
    · by_cases hR2_1 : R2.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R2.card)
        have hxR := (Finset.mem_filter.mp hx).1; have hxG := (Finset.mem_filter.mp hx).2
        have hxB : degIn B T x = 1 := by have := hdeg_sum x hxR; omega
        obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (show 0 < (T.filter (B.Adj x)).card by unfold degIn at hxB; omega)
        obtain ⟨ht0T, bxt0⟩ := Finset.mem_filter.mp ht0
        -- By hnot_all3, either R0 = ∅ (so |R1| ≥ 3) or R1 = ∅ (so |R0| ≥ 3)
        by_cases hR1_ge3 : 3 ≤ R1.card
        · obtain ⟨y1, hy1, y2, hy2, y3, hy3, h12, h13, h23⟩ := exists_three_of_card_ge_three hR1_ge3
          have hy1R := (Finset.mem_filter.mp hy1).1; have hy2R := (Finset.mem_filter.mp hy2).1
          have hy3R := (Finset.mem_filter.mp hy3).1
          have hxy1 : x ≠ y1 := fun h => by
            have b := (Finset.mem_filter.mp hy1).2; rw [h] at hxG; omega
          have hxy2 : x ≠ y2 := fun h => by
            have b := (Finset.mem_filter.mp hy2).2; rw [h] at hxG; omega
          have hxy3 : x ≠ y3 := fun h => by
            have b := (Finset.mem_filter.mp hy3).2; rw [h] at hxG; omega
          have bxy1 := hB_of_degG2_ge1 x hxR y1 hy1R hxy1 hxG (by rw [(Finset.mem_filter.mp hy1).2])
          have bxy2 := hB_of_degG2_ge1 x hxR y2 hy2R hxy2 hxG (by rw [(Finset.mem_filter.mp hy2).2])
          have bxy3 := hB_of_degG2_ge1 x hxR y3 hy3R hxy3 hxG (by rw [(Finset.mem_filter.mp hy3).2])
          -- Helper: if yi has a B-edge to yj, contradiction!
          have hnoB_R1 : ∀ a ∈ R1, ∀ b ∈ R1, ∀ c ∈ R1, a ≠ b → a ≠ c → b ≠ c →
              B.Adj a b → False := by
            intro a ha b hb c hc hab hac hbc Bab
            have haR := (Finset.mem_filter.mp ha).1; have hbR := (Finset.mem_filter.mp hb).1
            have hcR := (Finset.mem_filter.mp hc).1
            have hxa : x ≠ a := fun h => by have g := (Finset.mem_filter.mp ha).2; rw [h] at hxG; omega
            have hxb : x ≠ b := fun h => by have g := (Finset.mem_filter.mp hb).2; rw [h] at hxG; omega
            have hxc : x ≠ c := fun h => by have g := (Finset.mem_filter.mp hc).2; rw [h] at hxG; omega
            have bxa := hB_of_degG2_ge1 x hxR a haR hxa hxG (by rw [(Finset.mem_filter.mp ha).2])
            have bxb := hB_of_degG2_ge1 x hxR b hbR hxb hxG (by rw [(Finset.mem_filter.mp hb).2])
            have bxc := hB_of_degG2_ge1 x hxR c hcR hxc hxG (by rw [(Finset.mem_filter.mp hc).2])
            have haB : degIn B T a = 2 := by have := hdeg_sum a haR; have := (Finset.mem_filter.mp ha).2; omega
            have hbB : degIn B T b = 2 := by have := hdeg_sum b hbR; have := (Finset.mem_filter.mp hb).2; omega
            have hcB : degIn B T c = 2 := by have := hdeg_sum c hcR; have := (Finset.mem_filter.mp hc).2; omega
            by_cases hct0 : B.Adj c t0
            · -- c is B-adj to t0 AND some ta ≠ t0 in T; pick common or check:
              -- Actually a has some tb ≠ t0 in T; if b is B-adj to t0 -> t0 - x - a - tb? No, check a, b:
              by_cases hat0 : B.Adj a t0
              · by_cases hbt0 : B.Adj b t0
                · -- {x, a, b, t0} is a B-K_4!
                  exact hnoB {x, a, b, t0}
                    (subset_four_of_mem (Finset.mem_sdiff.mp hxR).1 (Finset.mem_sdiff.mp haR).1
                      (Finset.mem_sdiff.mp hbR).1 (hTS ht0T))
                    (card_four_of_ne hxa hxb (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ ht0T))
                      hab (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht0T))
                      (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht0T)))
                    (isClique_four bxa bxb bxt0 Bab hat0 hbt0)
                · -- a has t0 and ta ≠ t0; b misses t0, so b has BOTH vertices of T \ {t0}, hence b has ta!
                  obtain ⟨ta, hta, htat0⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (B.Adj a)).card by unfold degIn at haB; omega) t0
                  obtain ⟨htaT, bata⟩ := Finset.mem_filter.mp hta
                  have bbta : B.Adj b ta := by
                    have hsub : T.filter (B.Adj b) ⊆ T.erase t0 := fun t ht =>
                      Finset.mem_erase.mpr ⟨fun heq => hbt0 (heq ▸ (Finset.mem_filter.mp ht).2), (Finset.mem_filter.mp ht).1⟩
                    have heq := Finset.eq_of_subset_of_card_le hsub
                      (by rw [Finset.card_erase_of_mem ht0T, hT3]; unfold degIn at hbB; omega)
                    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨htat0, htaT⟩)).2
                  have hnd : [t0, x, b, ta, a].Nodup := nodup5
                    (fun h => (Finset.mem_sdiff.mp hxR).2 (h.symm ▸ ht0T))
                    (fun h => (Finset.mem_sdiff.mp hbR).2 (h.symm ▸ ht0T)) htat0.symm
                    (fun h => (Finset.mem_sdiff.mp haR).2 (h.symm ▸ ht0T))
                    hxb (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ htaT)) hxa
                    (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ htaT)) hab.symm
                    (fun h => (Finset.mem_sdiff.mp haR).2 (h.symm ▸ htaT))
                  exact hB (has_c5_of_nodup t0 x b ta a hnd bxt0.symm bxb bbta bata.symm hat0)
              · -- a misses t0, so a has BOTH of T \ {t0}; c has t0 and some tc ≠ t0 -> x - t0 - c - tc - a - x is B-C_5!
                obtain ⟨tc, htc, htct0⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (B.Adj c)).card by unfold degIn at hcB; omega) t0
                obtain ⟨htcT, bctc⟩ := Finset.mem_filter.mp htc
                have batc : B.Adj a tc := by
                  have hsub : T.filter (B.Adj a) ⊆ T.erase t0 := fun t ht =>
                    Finset.mem_erase.mpr ⟨fun heq => hat0 (heq ▸ (Finset.mem_filter.mp ht).2), (Finset.mem_filter.mp ht).1⟩
                  have heq := Finset.eq_of_subset_of_card_le hsub
                    (by rw [Finset.card_erase_of_mem ht0T, hT3]; unfold degIn at haB; omega)
                  exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨htct0, htcT⟩)).2
                have hnd : [x, t0, c, tc, a].Nodup := nodup5
                  (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ ht0T)) hxc
                  (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ htcT)) hxa
                  (fun h => (Finset.mem_sdiff.mp hcR).2 (h.symm ▸ ht0T)) htct0.symm
                  (fun h => (Finset.mem_sdiff.mp haR).2 (h.symm ▸ ht0T))
                  (fun h => (Finset.mem_sdiff.mp hcR).2 (h ▸ htcT)) hac.symm
                  (fun h => (Finset.mem_sdiff.mp haR).2 (h.symm ▸ htcT))
                exact hB (has_c5_of_nodup x t0 c tc a hnd bxt0 hct0.symm bctc batc.symm bxa.symm)
            · -- c misses t0 -> c has BOTH vertices {t1, t2} of T \ {t0}!
              obtain ⟨t1, ht1, t2, ht2, ht12⟩ := exists_two_of_card_ge_two
                (by rw [Finset.card_erase_of_mem ht0T, hT3] : 2 ≤ (T.erase t0).card)
              have ht1_ne : t1 ≠ t0 := (Finset.mem_erase.mp ht1).1
              have ht2_ne : t2 ≠ t0 := (Finset.mem_erase.mp ht2).1
              have ht1T := (Finset.mem_erase.mp ht1).2; have ht2T := (Finset.mem_erase.mp ht2).2
              have hsubc : T.filter (B.Adj c) ⊆ T.erase t0 := fun t ht =>
                Finset.mem_erase.mpr ⟨fun heq => hct0 (heq ▸ (Finset.mem_filter.mp ht).2), (Finset.mem_filter.mp ht).1⟩
              have heqc := Finset.eq_of_subset_of_card_le hsubc
                (by rw [Finset.card_erase_of_mem ht0T, hT3]; unfold degIn at hcB; omega)
              have bct1 : B.Adj c t1 := (Finset.mem_filter.mp (heqc ▸ ht1)).2
              have bct2 : B.Adj c t2 := (Finset.mem_filter.mp (heqc ▸ ht2)).2
              -- Since deg_B(a, T) = 2 and deg_B(b, T) = 2, a has some ta ∈ {t1, t2} and b has some tb ∈ {t1, t2}.
              -- If a has t1 and b has t2 (or vice versa): a - b - t2 - c - t1 - a is B-C_5!
              -- Otherwise a and b BOTH have t0 and the SAME single vertex in {t1, t2} -> {x, a, b, t0} is B-K_4!
              by_cases h1 : B.Adj a t1 ∧ B.Adj b t2
              · have hnd : [a, b, t2, c, t1].Nodup := nodup5 hab
                  (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht2T)) hac
                  (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht1T))
                  (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht2T)) hbc
                  (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht1T))
                  (fun h => (Finset.mem_sdiff.mp hcR).2 (h.symm ▸ ht2T)) ht12.symm
                  (fun h => (Finset.mem_sdiff.mp hcR).2 (h ▸ ht1T))
                exact hB (has_c5_of_nodup a b t2 c t1 hnd Bab h1.2 bct2.symm bct1 h1.1.symm)
              · by_cases h2 : B.Adj a t2 ∧ B.Adj b t1
                · have hnd : [a, b, t1, c, t2].Nodup := nodup5 hab
                    (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht1T)) hac
                    (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht2T))
                    (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht1T)) hbc
                    (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht2T))
                    (fun h => (Finset.mem_sdiff.mp hcR).2 (h.symm ▸ ht1T)) ht12
                    (fun h => (Finset.mem_sdiff.mp hcR).2 (h ▸ ht2T))
                  exact hB (has_c5_of_nodup a b t1 c t2 hnd Bab h2.2 bct1.symm bct2 h2.1.symm)
                · -- Both a and b must be B-adj to t0!
                  have hT_eq : T = {t0, t1, t2} := by
                    have hsub : ({t0, t1, t2} : Finset V) ⊆ T := by
                      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
                    exact (Finset.eq_of_subset_of_card_le hsub (by simp [ht1_ne.symm, ht2_ne.symm, ht12, hT3])).symm
                  have hat0 : B.Adj a t0 := by
                    by_contra hnoa
                    have hsub : T.filter (B.Adj a) ⊆ {t1, t2} := by
                      intro u hu; rw [Finset.mem_filter, hT_eq] at hu
                      simp at hu ⊢; rcases hu.1 with rfl | rfl | rfl
                      · exact absurd hu.2 hnoa
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ht12]; unfold degIn at haB; omega)
                    have ha1 : B.Adj a t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (B.Adj a) by rw [heq]; simp)).2
                    have ha2 : B.Adj a t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (B.Adj a) by rw [heq]; simp)).2
                    obtain ⟨tb, htb, htbt0⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (B.Adj b)).card by unfold degIn at hbB; omega) t0
                    obtain ⟨htbT, bbtb⟩ := Finset.mem_filter.mp htb
                    rw [hT_eq] at htbT; simp [htbt0] at htbT
                    rcases htbT with rfl | rfl
                    · exact h2 ⟨ha2, bbtb⟩
                    · exact h1 ⟨ha1, bbtb⟩
                  have hbt0 : B.Adj b t0 := by
                    by_contra hnob
                    have hsub : T.filter (B.Adj b) ⊆ {t1, t2} := by
                      intro u hu; rw [Finset.mem_filter, hT_eq] at hu
                      simp at hu ⊢; rcases hu.1 with rfl | rfl | rfl
                      · exact absurd hu.2 hnob
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ht12]; unfold degIn at hbB; omega)
                    have hb1 : B.Adj b t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (B.Adj b) by rw [heq]; simp)).2
                    have hb2 : B.Adj b t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (B.Adj b) by rw [heq]; simp)).2
                    obtain ⟨ta, hta, htat0⟩ := exists_mem_not_eq (show 2 ≤ (T.filter (B.Adj a)).card by unfold degIn at haB; omega) t0
                    obtain ⟨htaT, bata⟩ := Finset.mem_filter.mp hta
                    rw [hT_eq] at htaT; simp [htat0] at htaT
                    rcases htaT with rfl | rfl
                    · exact h1 ⟨bata, hb2⟩
                    · exact h2 ⟨bata, hb1⟩
                  exact hnoB {x, a, b, t0}
                    (subset_four_of_mem (Finset.mem_sdiff.mp hxR).1 (Finset.mem_sdiff.mp haR).1
                      (Finset.mem_sdiff.mp hbR).1 (hTS ht0T))
                    (card_four_of_ne hxa hxb (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ ht0T))
                      hab (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht0T))
                      (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht0T)))
                    (isClique_four bxa bxb bxt0 Bab hat0 hbt0)
          -- Therefore {y1, y2, y3} is a G-triangle!
          have g12 : G.Adj y1 y2 :=
            (hcov y1 (Finset.mem_sdiff.mp hy1R).1 y2 (Finset.mem_sdiff.mp hy2R).1 h12).resolve_left
              (hnoB_R1 y1 hy1 y2 hy2 y3 hy3 h12 h13 h23)
          have g13 : G.Adj y1 y3 :=
            (hcov y1 (Finset.mem_sdiff.mp hy1R).1 y3 (Finset.mem_sdiff.mp hy3R).1 h13).resolve_left
              (hnoB_R1 y1 hy1 y3 hy3 y2 hy2 h13 h12 h23.symm)
          have g23 : G.Adj y2 y3 :=
            (hcov y2 (Finset.mem_sdiff.mp hy2R).1 y3 (Finset.mem_sdiff.mp hy3R).1 h23).resolve_left
              (hnoB_R1 y2 hy2 y3 hy3 y1 hy1 h23 h12.symm h13.symm)
          -- All 3 must share the SAME G-neighbor in T (else hno_G_edge_diff -> G-C_5) -> G-K_4!
          obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj y1)).card by have := (Finset.mem_filter.mp hy1).2; unfold degIn at this; omega)
          obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj y2)).card by have := (Finset.mem_filter.mp hy2).2; unfold degIn at this; omega)
          obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj y3)).card by have := (Finset.mem_filter.mp hy3).2; unfold degIn at this; omega)
          obtain ⟨hu1T, gy1u1⟩ := Finset.mem_filter.mp hu1
          obtain ⟨hu2T, gy2u2⟩ := Finset.mem_filter.mp hu2
          obtain ⟨hu3T, gy3u3⟩ := Finset.mem_filter.mp hu3
          have heq12 : u1 = u2 := by
            by_contra hne; exact hno_G_edge_diff y1 hy1R y2 hy2R h12 g12 u1 hu1T u2 hu2T hne gy1u1 gy2u2
          have heq13 : u1 = u3 := by
            by_contra hne; exact hno_G_edge_diff y1 hy1R y3 hy3R h13 g13 u1 hu1T u3 hu3T hne gy1u1 gy3u3
          subst heq12; subst heq13
          exact hnoG {y1, y2, y3, u1}
            (subset_four_of_mem (Finset.mem_sdiff.mp hy1R).1 (Finset.mem_sdiff.mp hy2R).1
              (Finset.mem_sdiff.mp hy3R).1 (hTS hu1T))
            (card_four_of_ne h12 h13 (fun h => (Finset.mem_sdiff.mp hy1R).2 (h ▸ hu1T))
              h23 (fun h => (Finset.mem_sdiff.mp hy2R).2 (h ▸ hu1T))
              (fun h => (Finset.mem_sdiff.mp hy3R).2 (h ▸ hu1T)))
            (isClique_four g12 g13 gy1u1 g23 gy2u2 gy3u3)
        · -- |R2| = 1, |R0| ≥ 3
          have hR0_ge3 : 3 ≤ R0.card := by
            by_cases h1 : 1 ≤ R1.card
            · have h0 : R0.card = 0 := by by_contra h0; exact hnot_all3 ⟨by omega, h1, by omega⟩
              omega
            · omega
          obtain ⟨z1, hz1, z2, hz2, z3, hz3, h12, h13, h23⟩ := exists_three_of_card_ge_three hR0_ge3
          have hz1R := (Finset.mem_filter.mp hz1).1; have hz2R := (Finset.mem_filter.mp hz2).1
          have hz3R := (Finset.mem_filter.mp hz3).1
          obtain ⟨t1, ht1T, ht1_ne⟩ := exists_mem_not_eq (by omega : 2 ≤ T.card) t0
          -- x is G-adj to every z ∈ R0 (else t0 - x - zi - t1 - zj - t0 is B-C_5)
          have hGx_R0 : ∀ z ∈ R0, ∀ z' ∈ R0, z ≠ z' → G.Adj x z := by
            intro z hz z' hz' hzz'
            have hzR := (Finset.mem_filter.mp hz).1; have hz'R := (Finset.mem_filter.mp hz').1
            have hxz : x ≠ z := fun h => by have b := (Finset.mem_filter.mp hz).2; rw [h] at hxG; omega
            have hxz' : x ≠ z' := fun h => by have b := (Finset.mem_filter.mp hz').2; rw [h] at hxG; omega
            refine (hcov x (Finset.mem_sdiff.mp hxR).1 z (Finset.mem_sdiff.mp hzR).1 hxz).resolve_left fun bxz => ?_
            have hnd : [t0, x, z, t1, z'].Nodup := nodup5
              (fun h => (Finset.mem_sdiff.mp hxR).2 (h.symm ▸ ht0T))
              (fun h => (Finset.mem_sdiff.mp hzR).2 (h.symm ▸ ht0T)) ht1_ne.symm
              (fun h => (Finset.mem_sdiff.mp hz'R).2 (h.symm ▸ ht0T))
              hxz (fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ ht1T)) hxz'
              (fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ ht1T)) hzz'
              (fun h => (Finset.mem_sdiff.mp hz'R).2 (h.symm ▸ ht1T))
            exact hB (has_c5_of_nodup t0 x z t1 z' hnd bxt0.symm bxz (hR0_B z hz t1 ht1T)
              (hR0_B z' hz' t1 ht1T).symm (hR0_B z' hz' t0 ht0T))
          -- {z1, z2, z3} is a G-triangle (else zi - zj - t1 - zk - t0 - zi is B-C_5)
          have hG_R0 : ∀ a ∈ R0, ∀ b ∈ R0, ∀ c ∈ R0, a ≠ b → a ≠ c → b ≠ c → G.Adj a b := by
            intro a ha b hb c hc hab hac hbc
            have haR := (Finset.mem_filter.mp ha).1; have hbR := (Finset.mem_filter.mp hb).1
            have hcR := (Finset.mem_filter.mp hc).1
            refine (hcov a (Finset.mem_sdiff.mp haR).1 b (Finset.mem_sdiff.mp hbR).1 hab).resolve_left fun bab => ?_
            have hnd : [a, b, t1, c, t0].Nodup := nodup5 hab
              (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht1T)) hac
              (fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ ht0T))
              (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht1T)) hbc
              (fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ ht0T))
              (fun h => (Finset.mem_sdiff.mp hcR).2 (h.symm ▸ ht1T)) ht1_ne
              (fun h => (Finset.mem_sdiff.mp hcR).2 (h ▸ ht0T))
            exact hB (has_c5_of_nodup a b t1 c t0 hnd bab (hR0_B b hb t1 ht1T)
              (hR0_B c hc t1 ht1T).symm (hR0_B c hc t0 ht0T) (hR0_B a ha t0 ht0T).symm)
          have gxz1 := hGx_R0 z1 hz1 z2 hz2 h12
          have gxz2 := hGx_R0 z2 hz2 z1 hz1 h12.symm
          have gxz3 := hGx_R0 z3 hz3 z1 hz1 h13.symm
          have g12 := hG_R0 z1 hz1 z2 hz2 z3 hz3 h12 h13 h23
          have g13 := hG_R0 z1 hz1 z3 hz3 z2 hz2 h13 h12 h23.symm
          have g23 := hG_R0 z2 hz2 z3 hz3 z1 hz1 h23 h12.symm h13.symm
          have hxz1 : x ≠ z1 := fun h => by have b := (Finset.mem_filter.mp hz1).2; rw [h] at hxG; omega
          have hxz2 : x ≠ z2 := fun h => by have b := (Finset.mem_filter.mp hz2).2; rw [h] at hxG; omega
          have hxz3 : x ≠ z3 := fun h => by have b := (Finset.mem_filter.mp hz3).2; rw [h] at hxG; omega
          exact hnoG {x, z1, z2, z3}
            (subset_four_of_mem (Finset.mem_sdiff.mp hxR).1 (Finset.mem_sdiff.mp hz1R).1
              (Finset.mem_sdiff.mp hz2R).1 (Finset.mem_sdiff.mp hz3R).1)
            (card_four_of_ne hxz1 hxz2 hxz3 h12 h13 h23)
            (isClique_four gxz1 gxz2 gxz3 g12 g13 g23)
      · -- |R2| = 0: every u ∈ R has deg_B(u, T) ≥ 2!
        have hR2_0 : R2.card = 0 := by omega
        have hdegB_ge2 : ∀ u ∈ R, 2 ≤ degIn B T u := by
          intro u hu
          have hnot : u ∉ R2 := by rw [Finset.card_eq_zero.mp hR2_0]; simp
          have hne2 : degIn G T u ≠ 2 := fun h2 => hnot (Finset.mem_filter.mpr ⟨hu, h2⟩)
          have hle := hdegG_le2 u hu
          have hsum := hdeg_sum u hu
          omega
        obtain ⟨u1, hu1, u2, hu2, u3, hu3, u4, hu4, h12, h13, h14, h23, h24, h34⟩ :=
          exists_four_of_card_ge_four hR4
        -- If every pair in {u1, u2, u3, u4} is G-adj -> G-K_4! Else some pair (a, b) is B-adj!
        have hnoB_pair : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
            B.Adj a b → False := by
          intro a ha b hb c hc hab hac hbc Bab
          have haB := hdegB_ge2 a ha; have hbB := hdegB_ge2 b hb; have hcB := hdegB_ge2 c hc
          set I1 := (T.filter (B.Adj a)) ∩ (T.filter (B.Adj c))
          set I2 := (T.filter (B.Adj b)) ∩ (T.filter (B.Adj c))
          have hI1 : 1 ≤ I1.card := by
            have hle := inter_card_ge (Finset.filter_subset (B.Adj a) T) (Finset.filter_subset (B.Adj c) T)
            change (T.filter (B.Adj a)).card + (T.filter (B.Adj c)).card ≤ I1.card + T.card at hle
            unfold degIn at haB hcB; omega
          have hI2 : 1 ≤ I2.card := by
            have hle := inter_card_ge (Finset.filter_subset (B.Adj b) T) (Finset.filter_subset (B.Adj c) T)
            change (T.filter (B.Adj b)).card + (T.filter (B.Adj c)).card ≤ I2.card + T.card at hle
            unfold degIn at hbB hcB; omega
          by_cases hdiff : ∃ t1 ∈ I1, ∃ t2 ∈ I2, t1 ≠ t2
          · obtain ⟨t1, ht1, t2, ht2, h12t⟩ := hdiff
            obtain ⟨ht1a, ht1c⟩ := Finset.mem_inter.mp ht1
            obtain ⟨ht2b, ht2c⟩ := Finset.mem_inter.mp ht2
            obtain ⟨ht1T, bat1⟩ := Finset.mem_filter.mp ht1a
            have bct1 := (Finset.mem_filter.mp ht1c).2
            obtain ⟨ht2T, bbt2⟩ := Finset.mem_filter.mp ht2b
            have bct2 := (Finset.mem_filter.mp ht2c).2
            have hnd : [a, b, t2, c, t1].Nodup := nodup5 hab
              (fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ ht2T)) hac
              (fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ ht1T))
              (fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ht2T)) hbc
              (fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ht1T))
              (fun h => (Finset.mem_sdiff.mp hc).2 (h.symm ▸ ht2T)) h12t.symm
              (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ht1T))
            exact hB (has_c5_of_nodup a b t2 c t1 hnd Bab bbt2 bct2.symm bct1 bat1.symm)
          · push Not at hdiff
            obtain ⟨t0, ht01⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
            obtain ⟨t0', ht02⟩ := Finset.card_pos.mp (by omega : 0 < I2.card)
            have heq := hdiff t0 ht01 t0' ht02
            subst heq
            have hI1_eq : I1 = {t0} := by
              ext t; simp only [Finset.mem_singleton]
              exact ⟨fun ht => hdiff t ht t0 ht02, fun h => h ▸ ht01⟩
            have hI2_eq : I2 = {t0} := by
              ext t; simp only [Finset.mem_singleton]
              exact ⟨fun ht => (hdiff t0 ht01 t ht).symm, fun h => h ▸ ht02⟩
            -- Since |I1| = 1, deg_B(a) = 2, deg_B(c) = 2, and a, c have DIFFERENT unique G-neighbors in T!
            have haB2 : degIn B T a = 2 := by
              have hle := inter_card_ge (Finset.filter_subset (B.Adj a) T) (Finset.filter_subset (B.Adj c) T)
              change (T.filter (B.Adj a)).card + (T.filter (B.Adj c)).card ≤ I1.card + T.card at hle
              have h1c : I1.card = 1 := by rw [hI1_eq]; simp
              unfold degIn at haB hcB ⊢; omega
            have hbB2 : degIn B T b = 2 := by
              have hle := inter_card_ge (Finset.filter_subset (B.Adj b) T) (Finset.filter_subset (B.Adj c) T)
              change (T.filter (B.Adj b)).card + (T.filter (B.Adj c)).card ≤ I2.card + T.card at hle
              have h2c : I2.card = 1 := by rw [hI2_eq]; simp
              unfold degIn at hbB hcB ⊢; omega
            have hcB2 : degIn B T c = 2 := by
              have hle := inter_card_ge (Finset.filter_subset (B.Adj a) T) (Finset.filter_subset (B.Adj c) T)
              change (T.filter (B.Adj a)).card + (T.filter (B.Adj c)).card ≤ I1.card + T.card at hle
              have h1c : I1.card = 1 := by rw [hI1_eq]; simp
              unfold degIn at haB hcB ⊢; omega
            have haG1 : degIn G T a = 1 := by have := hdeg_sum a ha; omega
            have hbG1 : degIn G T b = 1 := by have := hdeg_sum b hb; omega
            have hcG1 : degIn G T c = 1 := by have := hdeg_sum c hc; omega
            obtain ⟨ga, hga⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj a)).card by unfold degIn at haG1; omega)
            obtain ⟨gb, hgb⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj b)).card by unfold degIn at hbG1; omega)
            obtain ⟨gc, hgc⟩ := Finset.card_pos.mp (show 0 < (T.filter (G.Adj c)).card by unfold degIn at hcG1; omega)
            obtain ⟨hgaT, gaga⟩ := Finset.mem_filter.mp hga
            obtain ⟨hgbT, gbgb⟩ := Finset.mem_filter.mp hgb
            obtain ⟨hgcT, gcgc⟩ := Finset.mem_filter.mp hgc
            have ht0T : t0 ∈ T := (Finset.mem_filter.mp (Finset.mem_inter.mp ht01).1).1
            have bat0 : B.Adj a t0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht01).1).2
            have bbt0 : B.Adj b t0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht02).1).2
            have bct0 : B.Adj c t0 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht01).2).2
            have hne_ac : ga ≠ gc := by
              intro heq; subst heq
              -- If a and c have the SAME unique G-nbr ga, then they have the SAME 2 B-nbrs T.erase ga, so |I1| = 2!
              have hsub : T.erase ga ⊆ I1 := by
                intro t ht
                obtain ⟨htne, htT⟩ := Finset.mem_erase.mp ht
                have hba : B.Adj a t := by
                  refine (hcov a (Finset.mem_sdiff.mp ha).1 t (hTS htT)
                    (fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ htT))).resolve_right fun hgt => ?_
                  have h2 : 2 ≤ (T.filter (B.Adj a)).card + 0 := by unfold degIn at haB2; omega
                  have h2g : 2 ≤ (T.filter (G.Adj a)).card := by
                    have hs : ({ga, t} : Finset V) ⊆ T.filter (G.Adj a) := by
                      intro w hw; simp at hw; rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨hgaT, gaga⟩
                      · exact Finset.mem_filter.mpr ⟨htT, hgt⟩
                    have hc := Finset.card_le_card hs; rw [Finset.card_pair htne.symm] at hc; exact hc
                  unfold degIn at haG1; omega
                have hbc' : B.Adj c t := by
                  refine (hcov c (Finset.mem_sdiff.mp hc).1 t (hTS htT)
                    (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ htT))).resolve_right fun hgt => ?_
                  have h2g : 2 ≤ (T.filter (G.Adj c)).card := by
                    have hs : ({ga, t} : Finset V) ⊆ T.filter (G.Adj c) := by
                      intro w hw; simp at hw; rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨hgaT, gcgc⟩
                      · exact Finset.mem_filter.mpr ⟨htT, hgt⟩
                    have hc' := Finset.card_le_card hs; rw [Finset.card_pair htne.symm] at hc'; exact hc'
                  unfold degIn at hcG1; omega
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨htT, hba⟩, Finset.mem_filter.mpr ⟨htT, hbc'⟩⟩
              have hc' := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hgaT, hT3, hI1_eq] at hc'; simp at hc'
            have hne_bc : gb ≠ gc := by
              intro heq; subst heq
              have hsub : T.erase gb ⊆ I2 := by
                intro t ht
                obtain ⟨htne, htT⟩ := Finset.mem_erase.mp ht
                have hbb : B.Adj b t := by
                  refine (hcov b (Finset.mem_sdiff.mp hb).1 t (hTS htT)
                    (fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ htT))).resolve_right fun hgt => ?_
                  have h2g : 2 ≤ (T.filter (G.Adj b)).card := by
                    have hs : ({gb, t} : Finset V) ⊆ T.filter (G.Adj b) := by
                      intro w hw; simp at hw; rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨hgbT, gbgb⟩
                      · exact Finset.mem_filter.mpr ⟨htT, hgt⟩
                    have hc' := Finset.card_le_card hs; rw [Finset.card_pair htne.symm] at hc'; exact hc'
                  unfold degIn at hbG1; omega
                have hbc' : B.Adj c t := by
                  refine (hcov c (Finset.mem_sdiff.mp hc).1 t (hTS htT)
                    (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ htT))).resolve_right fun hgt => ?_
                  have h2g : 2 ≤ (T.filter (G.Adj c)).card := by
                    have hs : ({gb, t} : Finset V) ⊆ T.filter (G.Adj c) := by
                      intro w hw; simp at hw; rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨hgbT, gcgc⟩
                      · exact Finset.mem_filter.mpr ⟨htT, hgt⟩
                    have hc' := Finset.card_le_card hs; rw [Finset.card_pair htne.symm] at hc'; exact hc'
                  unfold degIn at hcG1; omega
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨htT, hbb⟩, Finset.mem_filter.mpr ⟨htT, hbc'⟩⟩
              have hc' := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hgbT, hT3, hI2_eq] at hc'; simp at hc'
            -- So a-c and b-c MUST both be B-edges -> {a, b, c, t0} is a B-K_4!
            have Bac : B.Adj a c :=
              (hcov a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hac).resolve_right
                fun gac => hno_G_edge_diff a ha c hc hac gac ga hgaT gc hgcT hne_ac gaga gcgc
            have Bbc : B.Adj b c :=
              (hcov b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1 hbc).resolve_right
                fun gbc => hno_G_edge_diff b hb c hc hbc gbc gb hgbT gc hgcT hne_bc gbgb gcgc
            exact hnoB {a, b, c, t0}
              (subset_four_of_mem (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1
                (Finset.mem_sdiff.mp hc).1 (hTS ht0T))
              (card_four_of_ne hab hac (fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ ht0T))
                hbc (fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ht0T))
                (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ht0T)))
              (isClique_four Bab Bac bat0 Bbc bbt0 bct0)
        -- Hence {u1, u2, u3, u4} is a G-K_4!
        have g12 := (hcov u1 (Finset.mem_sdiff.mp hu1).1 u2 (Finset.mem_sdiff.mp hu2).1 h12).resolve_left
          (hnoB_pair u1 hu1 u2 hu2 u3 hu3 h12 h13 h23)
        have g13 := (hcov u1 (Finset.mem_sdiff.mp hu1).1 u3 (Finset.mem_sdiff.mp hu3).1 h13).resolve_left
          (hnoB_pair u1 hu1 u3 hu3 u2 hu2 h13 h12 h23.symm)
        have g14 := (hcov u1 (Finset.mem_sdiff.mp hu1).1 u4 (Finset.mem_sdiff.mp hu4).1 h14).resolve_left
          (hnoB_pair u1 hu1 u4 hu4 u2 hu2 h14 h12 h24.symm)
        have g23 := (hcov u2 (Finset.mem_sdiff.mp hu2).1 u3 (Finset.mem_sdiff.mp hu3).1 h23).resolve_left
          (hnoB_pair u2 hu2 u3 hu3 u1 hu1 h23 h12.symm h13.symm)
        have g24 := (hcov u2 (Finset.mem_sdiff.mp hu2).1 u4 (Finset.mem_sdiff.mp hu4).1 h24).resolve_left
          (hnoB_pair u2 hu2 u4 hu4 u1 hu1 h24 h12.symm h14.symm)
        have g34 := (hcov u3 (Finset.mem_sdiff.mp hu3).1 u4 (Finset.mem_sdiff.mp hu4).1 h34).resolve_left
          (hnoB_pair u3 hu3 u4 hu4 u1 hu1 h34 h13.symm h14.symm)
        exact hnoG {u1, u2, u3, u4}
          (subset_four_of_mem (Finset.mem_sdiff.mp hu1).1 (Finset.mem_sdiff.mp hu2).1
            (Finset.mem_sdiff.mp hu3).1 (Finset.mem_sdiff.mp hu4).1)
          (card_four_of_ne h12 h13 h14 h23 h24 h34)
          (isClique_four g12 g13 g14 g23 g24 g34)

theorem two_color_k7_clique4 {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS : 7 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G)) :
    (∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ IsClique B K) ∨
    (∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ IsClique G K) := by
  rcases ramsey_3_3_le_6 B G S (by omega) hcov with ⟨T, hTS, hT3, hTB⟩ | ⟨T, hTS, hT3, hTG⟩
  · have h := clique4_of_triangle G B S hS (fun u hu v hv hne => (hcov u hu v hv hne).symm)
      (fun u hu v hv ⟨hg, hb⟩ => hdisj u hu v hv ⟨hb, hg⟩) hG hB T hTS hT3 hTB
    exact h.symm
  · exact clique4_of_triangle B G S hS hcov hdisj hB hG T hTS hT3 hTG

/-! ## 3. Exact `K_7` (`4+3`) and `K_8` (`4+4`) Structure, and `R(C_5, C_5) ≤ 9` -/

/-- A `G`-`K_4` `P` in `S` forbids any exterior vertex from having `≥ 2` `G`-neighbors in `P`. -/
lemma degG_le_one_of_clique4 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ (cycleGraph 5 ⊑ G))
    {P : Finset V} (hP4 : P.card = 4) (hPG : IsClique G P)
    {z : V} (hzP : z ∉ P) : degIn G P z ≤ 1 := by
  by_contra h2
  obtain ⟨p1, hp1, p2, hp2, h12⟩ := exists_two_of_card_ge_two (show 2 ≤ (P.filter (G.Adj z)).card by unfold degIn at h2; omega)
  obtain ⟨hp1P, gz1⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hp2P, gz2⟩ := Finset.mem_filter.mp hp2
  obtain ⟨p3, hp3, p4, hp4, h34⟩ := exists_two_of_card_ge_two
    (by
      have hsub : ({p1, p2} : Finset V) ⊆ P := by
        intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair h12, hP4] : 2 ≤ (P \ {p1, p2}).card)
  obtain ⟨hp3P, hp3n⟩ := Finset.mem_sdiff.mp hp3
  obtain ⟨hp4P, hp4n⟩ := Finset.mem_sdiff.mp hp4
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp3n hp4n
  have hnd : [z, p1, p3, p4, p2].Nodup := nodup5
    (fun h => hzP (h ▸ hp1P)) (fun h => hzP (h ▸ hp3P))
    (fun h => hzP (h ▸ hp4P)) (fun h => hzP (h ▸ hp2P))
    (Ne.symm hp3n.1) (Ne.symm hp4n.1) h12 h34 hp3n.2 hp4n.2
  exact hG (has_c5_of_nodup z p1 p3 p4 p2 hnd gz1 (hPG p1 hp1P p3 hp3P (Ne.symm hp3n.1))
    (hPG p3 hp3P p4 hp4P h34) (hPG p4 hp4P p2 hp2P hp4n.2) gz2.symm)

/-- In a `C_5`-free 2-coloring `(B, G)` on `S` (`|S| ≥ 7`), if `P ⊆ S` is a `G`-`K_4`,
then `Q = S \ P` is a `G`-clique (`B`-independent) with `|Q| ≤ 4`! -/
lemma structure_of_clique4 {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S P : Finset V) (hPS : P ⊆ S) (hP4 : P.card = 4) (hS7 : 7 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G))
    (hPG : IsClique G P) :
    let Q := S \ P
    IsClique G Q ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) ∧
    (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧
    (∀ q ∈ Q, degIn G P q ≤ 1 ∧ 3 ≤ degIn B P q) ∧
    (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s) := by
  intro Q
  have hQ3 : 3 ≤ Q.card := by rw [Finset.card_sdiff_of_subset hPS]; omega
  have hP_noB : ∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v := by
    intro u hu v hv hb
    exact hdisj u (hPS hu) v (hPS hv) ⟨hb, hPG u hu v hv hb.ne⟩
  have hq_deg : ∀ q ∈ Q, degIn G P q ≤ 1 ∧ 3 ≤ degIn B P q := by
    intro q hq
    obtain ⟨hqS, hqP⟩ := Finset.mem_sdiff.mp hq
    have hg1 := degG_le_one_of_clique4 hG hP4 hPG hqP
    have hdis : Disjoint (P.filter (B.Adj q)) (P.filter (G.Adj q)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hdisj q hqS p (hPS (Finset.mem_filter.mp h1).1)
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hun : P.filter (B.Adj q) ∪ P.filter (G.Adj q) = P := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : q ≠ p := fun h => hqP (h ▸ hp)
        rcases hcov q hqS p (hPS hp) hne with hb | hg
        · exact Or.inl ⟨hp, hb⟩
        · exact Or.inr ⟨hp, hg⟩
    have hsum : degIn B P q + degIn G P q = 4 := by
      unfold degIn; rw [← Finset.card_union_of_disjoint hdis, hun, hP4]
    exact ⟨hg1, by omega⟩
  have hQ_noB : ∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v := by
    intro u hu v hv buv
    have huv : u ≠ v := buv.ne
    obtain ⟨h, hh, hhu, hhv⟩ := exists_mem_not_two hQ3 u v
    have huB := (hq_deg u hu).2; have hvB := (hq_deg v hv).2; have hhB := (hq_deg h hh).2
    set I1 := (P.filter (B.Adj u)) ∩ (P.filter (B.Adj h))
    set I2 := (P.filter (B.Adj v)) ∩ (P.filter (B.Adj h))
    have hI1 : 2 ≤ I1.card := by
      have hle := inter_card_ge (Finset.filter_subset (B.Adj u) P) (Finset.filter_subset (B.Adj h) P)
      change (P.filter (B.Adj u)).card + (P.filter (B.Adj h)).card ≤ I1.card + P.card at hle
      unfold degIn at huB hhB; omega
    have hI2 : 2 ≤ I2.card := by
      have hle := inter_card_ge (Finset.filter_subset (B.Adj v) P) (Finset.filter_subset (B.Adj h) P)
      change (P.filter (B.Adj v)).card + (P.filter (B.Adj h)).card ≤ I2.card + P.card at hle
      unfold degIn at hvB hhB; omega
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
    obtain ⟨p2, hp2, hp21⟩ := exists_mem_not_eq hI2 p1
    obtain ⟨hp1u, hp1h⟩ := Finset.mem_inter.mp hp1
    obtain ⟨hp2v, hp2h⟩ := Finset.mem_inter.mp hp2
    have hp1P := (Finset.mem_filter.mp hp1u).1; have bu1 := (Finset.mem_filter.mp hp1u).2
    have bh1 := (Finset.mem_filter.mp hp1h).2
    have hp2P := (Finset.mem_filter.mp hp2v).1; have bv2 := (Finset.mem_filter.mp hp2v).2
    have bh2 := (Finset.mem_filter.mp hp2h).2
    have hnd : [u, v, p2, h, p1].Nodup := nodup5 huv
      (fun heq => (Finset.mem_sdiff.mp hu).2 (heq ▸ hp2P)) hhu.symm
      (fun heq => (Finset.mem_sdiff.mp hu).2 (heq ▸ hp1P))
      (fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hp2P)) hhv.symm
      (fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hp1P))
      (fun heq => (Finset.mem_sdiff.mp hh).2 (heq.symm ▸ hp2P)) hp21
      (fun heq => (Finset.mem_sdiff.mp hh).2 (heq ▸ hp1P))
    exact hB (has_c5_of_nodup u v p2 h p1 hnd buv bv2 bh2.symm bh1 bu1.symm)
  have hQG : IsClique G Q := fun u hu v hv huv =>
    (hcov u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv).resolve_left (hQ_noB u hu v hv)
  -- No two disjoint G-edges between P and Q (else p1 - q1 - q2 - p2 - p3 - p1 is G-C_5!)
  have hstar : ∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s := by
    by_cases hex : ∃ a ∈ P, ∃ b ∈ Q, G.Adj a b
    · obtain ⟨s, hsP, q0, hq0Q, gsq0⟩ := hex
      refine ⟨s, hsP, fun a haP b hbQ gab => ?_⟩
      by_contra has
      by_cases hbq0 : b = q0
      · subst hbq0
        have h2 : 2 ≤ (P.filter (G.Adj b)).card := by
          have hs : ({s, a} : Finset V) ⊆ P.filter (G.Adj b) := by
            intro w hw; simp at hw; rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hsP, gsq0.symm⟩
            · exact Finset.mem_filter.mpr ⟨haP, gab.symm⟩
          have hc := Finset.card_le_card hs; rw [Finset.card_pair (Ne.symm has)] at hc; exact hc
        have h1 := (hq_deg b hbQ).1; unfold degIn at h1; omega
      · obtain ⟨p3, hp3P, hp3s, hp3a⟩ := exists_mem_not_two (by omega : 3 ≤ P.card) s a
        have hnd : [s, q0, b, a, p3].Nodup := nodup5
          (fun h => (Finset.mem_sdiff.mp hq0Q).2 (h.symm ▸ hsP))
          (fun h => (Finset.mem_sdiff.mp hbQ).2 (h.symm ▸ hsP)) (Ne.symm has) hp3s.symm
          (Ne.symm hbq0) (fun h => (Finset.mem_sdiff.mp hq0Q).2 (h ▸ haP))
          (fun h => (Finset.mem_sdiff.mp hq0Q).2 (h ▸ hp3P))
          (fun h => (Finset.mem_sdiff.mp hbQ).2 (h ▸ haP))
          (fun h => (Finset.mem_sdiff.mp hbQ).2 (h ▸ hp3P)) hp3a.symm
        exact hG (has_c5_of_nodup s q0 b a p3 hnd gsq0 (hQG q0 hq0Q b hbQ (Ne.symm hbq0))
          gab.symm (hPG a haP p3 hp3P hp3a.symm) (hPG p3 hp3P s hsP hp3s))
    · push Not at hex
      obtain ⟨s, hsP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      exact ⟨s, hsP, fun a ha b hb gab => absurd gab (hex a ha b hb)⟩
  exact ⟨hQG, hQ_noB, hP_noB, hq_deg, hstar⟩

/-- In `K_{4,4} - ≤ 1e` (`P × Q` in `B`, `|P| = |Q| = 4`, at most `1` missing edge in `B`),
EVERY `p ∈ P` and `q ∈ Q` are joined by a `B`-`3`-path in `P ∪ Q`. -/
lemma k44_minus_one_path3 {V : Type*} [DecidableEq V]
    {B : SimpleGraph V} {P Q : Finset V} (_hd : Disjoint P Q) (hP4 : P.card = 4) (hQ4 : Q.card = 4)
    (hmiss : ∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B.Adj a b)
    (hmissQ : ∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B.Adj a b)
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) :
    ∃ q' ∈ Q, ∃ p' ∈ P, q' ≠ q ∧ p' ≠ p ∧ B.Adj p q' ∧ B.Adj q' p' ∧ B.Adj p' q := by
  obtain ⟨s, _, hs⟩ := hmiss
  obtain ⟨t, _, ht⟩ := hmissQ
  obtain ⟨q', hq'Q, hq'q, hq't⟩ := exists_mem_not_two (by omega : 3 ≤ Q.card) q t
  obtain ⟨p', hp'P, hp'p, hp's⟩ := exists_mem_not_two (by omega : 3 ≤ P.card) p s
  exact ⟨q', hq'Q, p', hp'P, hq'q, hp'p, ht p hp q' hq'Q hq't,
    (hs p' hp'P q' hq'Q hp's).symm, hs p' hp'P q hq hp's⟩

/-- Consequently, NO exterior vertex `w ∉ P ∪ Q` can have a `B`-neighbor in `P` AND a `B`-neighbor in `Q`! -/
lemma k44_minus_one_no_both {V : Type*} [DecidableEq V]
    {B : SimpleGraph V} (hB : ¬ (cycleGraph 5 ⊑ B))
    {P Q : Finset V} (hd : Disjoint P Q) (hP4 : P.card = 4) (hQ4 : Q.card = 4)
    (hmiss : ∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B.Adj a b)
    (hmissQ : ∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B.Adj a b)
    {w : V} (hwP : w ∉ P) (hwQ : w ∉ Q)
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) (bwp : B.Adj w p) (bwq : B.Adj w q) : False := by
  obtain ⟨q', hq'Q, p', hp'P, hq'q, hp'p, bpq', bq'p', bp'q⟩ :=
    k44_minus_one_path3 hd hP4 hQ4 hmiss hmissQ hp hq
  have hPQ : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnd : [w, p, q', p', q].Nodup := nodup5
    (fun h => hwP (h ▸ hp)) (fun h => hwQ (h ▸ hq'Q))
    (fun h => hwP (h ▸ hp'P)) (fun h => hwQ (h ▸ hq))
    (hPQ p hp q' hq'Q) hp'p.symm (hPQ p hp q hq)
    (hPQ p' hp'P q' hq'Q).symm hq'q (hPQ p' hp'P q hq)
  exact hB (has_c5_of_nodup w p q' p' q hnd bwp bpq' bq'p' bp'q bwq.symm)

/-- On `|S| = 8` (`C_5`-free 2-coloring `(B, G)`), one color has `P ⊔ Q` (`4 + 4`) cliques
with at most `1` cross-edge in that color! -/
theorem two_color_k8_structure {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS8 : S.card = 8)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G)) :
    ∃ (isG : Bool) (P Q : Finset V),
      Disjoint P Q ∧ P ∪ Q = S ∧ P.card = 4 ∧ Q.card = 4 ∧
      (if isG then
        IsClique G P ∧ IsClique G Q ∧
        (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) ∧
        (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B.Adj a b) ∧
        (∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B.Adj a b)
      else
        IsClique B P ∧ IsClique B Q ∧
        (∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v) ∧
        (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → G.Adj a b) ∧
        (∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → G.Adj a b)) := by
  have hhelper : ∀ (B1 G1 : SimpleGraph V) [DecidableRel B1.Adj] [DecidableRel G1.Adj],
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → B1.Adj u v ∨ G1.Adj u v) →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (B1.Adj u v ∧ G1.Adj u v)) →
      ¬ (cycleGraph 5 ⊑ B1) → ¬ (cycleGraph 5 ⊑ G1) →
      ∀ P : Finset V, P ⊆ S → P.card = 4 → IsClique G1 P →
      ∃ Q : Finset V, Disjoint P Q ∧ P ∪ Q = S ∧ Q.card = 4 ∧
        IsClique G1 Q ∧ (∀ u ∈ P, ∀ v ∈ P, ¬ B1.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B1.Adj u v) ∧
        (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B1.Adj a b) ∧
        (∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B1.Adj a b) := by
    intro B1 G1 _ _ hc hd hB1 hG1 P hPS hP4 hPG
    let Q := S \ P
    have hQ4 : Q.card = 4 := by rw [Finset.card_sdiff_of_subset hPS]; omega
    obtain ⟨hQG, hQ_noB, hP_noB, hq_deg, s, hsP, hstarP⟩ :=
      structure_of_clique4 B1 G1 S P hPS hP4 (by omega) hc hd hB1 hG1 hPG
    -- Symmetrically, Q is also a G1-K_4, so ∃ t ∈ Q covering all G1-edges between Q and P!
    have hQS : Q ⊆ S := Finset.sdiff_subset
    have hSQ : S \ Q = P := by
      ext x; simp only [Finset.mem_sdiff, Q]
      by_cases hxP : x ∈ P
      · simp [hxP, hPS hxP]
      · simp [hxP]
    obtain ⟨_, _, _, _, t, htQ, hstarQ⟩ :=
      structure_of_clique4 B1 G1 S Q hQS hQ4 (by omega) hc hd hB1 hG1 hQG
    refine ⟨Q, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPS, hQ4, hQG, hP_noB, hQ_noB, ?_, ?_⟩
    · refine ⟨s, hsP, fun a ha b hb has => ?_⟩
      have hne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
      exact (hc a (hPS ha) b (hQS hb) hne).resolve_right fun hab => has (hstarP a ha b hb hab)
    · refine ⟨t, htQ, fun a ha b hb hbt => ?_⟩
      have hne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
      refine (hc a (hPS ha) b (hQS hb) hne).resolve_right fun hab => hbt ?_
      exact hstarQ b hb a (hSQ ▸ ha) hab.symm
  rcases two_color_k7_clique4 B G S (by omega) hcov hdisj hB hG with ⟨P, hPS, hP4, hPB⟩ | ⟨P, hPS, hP4, hPG⟩
  · obtain ⟨Q, hd, hun, hQ4, hQB, hP_noG, hQ_noG, hs, ht⟩ :=
      hhelper G B (fun u hu v hv hne => (hcov u hu v hv hne).symm)
        (fun u hu v hv ⟨hg, hb⟩ => hdisj u hu v hv ⟨hb, hg⟩) hG hB P hPS hP4 hPB
    exact ⟨false, P, Q, hd, hun, hP4, hQ4, by simpa using ⟨hPB, hQB, hP_noG, hQ_noG, hs, ht⟩⟩
  · obtain ⟨Q, hd, hun, hQ4, hQG, hP_noB, hQ_noB, hs, ht⟩ :=
      hhelper B G hcov hdisj hB hG P hPS hP4 hPG
    exact ⟨true, P, Q, hd, hun, hP4, hQ4, by simpa using ⟨hPG, hQG, hP_noB, hQ_noB, hs, ht⟩⟩

/-- `R(C_5, C_5) ≤ 9`! -/
theorem ramsey_c5_2color_9 {V : Type*} [DecidableEq V]
    (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS9 : 9 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G)) : False := by
  obtain ⟨S9, hS9sub, hS9card⟩ := Finset.exists_subset_card_eq hS9
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S9.card)
  let S8 := S9.erase w
  have hS8 : S8.card = 8 := by rw [Finset.card_erase_of_mem hw, hS9card]
  have hS8sub : S8 ⊆ S := (Finset.erase_subset w S9).trans hS9sub
  have hwS : w ∈ S := hS9sub hw
  have hw8 : w ∉ S8 := Finset.notMem_erase w S9
  obtain ⟨isG, P, Q, hd, hun, hP4, hQ4, hstr⟩ :=
    two_color_k8_structure B G S8 hS8
      (fun u hu v hv => hcov u (hS8sub hu) v (hS8sub hv))
      (fun u hu v hv => hdisj u (hS8sub hu) v (hS8sub hv)) hB hG
  have hwP : w ∉ P := fun h => hw8 (hun ▸ Finset.mem_union_left Q h)
  have hwQ : w ∉ Q := fun h => hw8 (hun ▸ Finset.mem_union_right P h)
  have hPS : P ⊆ S := fun x hx => hS8sub (hun ▸ Finset.mem_union_left Q hx)
  have hQS : Q ⊆ S := fun x hx => hS8sub (hun ▸ Finset.mem_union_right P hx)
  cases isG
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstr
    obtain ⟨hPB, hQB, _, _, hs, ht⟩ := hstr
    have hdP : degIn B P w ≤ 1 := degG_le_one_of_clique4 hB hP4 hPB hwP
    have hdQ : degIn B Q w ≤ 1 := degG_le_one_of_clique4 hB hQ4 hQB hwQ
    obtain ⟨p, hpP, gwp⟩ : ∃ p ∈ P, G.Adj w p := by
      have : 0 < (P \ P.filter (B.Adj w)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; unfold degIn at hdP; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp this
      obtain ⟨hpP, hnotB⟩ := Finset.mem_sdiff.mp hp
      have hnb : ¬ B.Adj w p := fun hb => hnotB (Finset.mem_filter.mpr ⟨hpP, hb⟩)
      exact ⟨p, hpP, (hcov w hwS p (hPS hpP) (fun h => hwP (h ▸ hpP))).resolve_left hnb⟩
    obtain ⟨q, hqQ, gwq⟩ : ∃ q ∈ Q, G.Adj w q := by
      have : 0 < (Q \ Q.filter (B.Adj w)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; unfold degIn at hdQ; omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp this
      obtain ⟨hqQ, hnotB⟩ := Finset.mem_sdiff.mp hq
      have hnb : ¬ B.Adj w q := fun hb => hnotB (Finset.mem_filter.mpr ⟨hqQ, hb⟩)
      exact ⟨q, hqQ, (hcov w hwS q (hQS hqQ) (fun h => hwQ (h ▸ hqQ))).resolve_left hnb⟩
    exact k44_minus_one_no_both hG hd hP4 hQ4 hs ht hwP hwQ hpP hqQ gwp gwq
  · simp only [↓reduceIte] at hstr
    obtain ⟨hPG, hQG, _, _, hs, ht⟩ := hstr
    have hdP : degIn G P w ≤ 1 := degG_le_one_of_clique4 hG hP4 hPG hwP
    have hdQ : degIn G Q w ≤ 1 := degG_le_one_of_clique4 hG hQ4 hQG hwQ
    obtain ⟨p, hpP, bwp⟩ : ∃ p ∈ P, B.Adj w p := by
      have : 0 < (P \ P.filter (G.Adj w)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; unfold degIn at hdP; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp this
      obtain ⟨hpP, hnotG⟩ := Finset.mem_sdiff.mp hp
      have hng : ¬ G.Adj w p := fun hg => hnotG (Finset.mem_filter.mpr ⟨hpP, hg⟩)
      exact ⟨p, hpP, (hcov w hwS p (hPS hpP) (fun h => hwP (h ▸ hpP))).resolve_right hng⟩
    obtain ⟨q, hqQ, bwq⟩ : ∃ q ∈ Q, B.Adj w q := by
      have : 0 < (Q \ Q.filter (G.Adj w)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; unfold degIn at hdQ; omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp this
      obtain ⟨hqQ, hnotG⟩ := Finset.mem_sdiff.mp hq
      have hng : ¬ G.Adj w q := fun hg => hnotG (Finset.mem_filter.mpr ⟨hqQ, hg⟩)
      exact ⟨q, hqQ, (hcov w hwS q (hQS hqQ) (fun h => hwQ (h ▸ hqQ))).resolve_right hng⟩
    exact k44_minus_one_no_both hB hd hP4 hQ4 hs ht hwP hwQ hpP hqQ bwp bwq

/-! ## 4. Every `9`-set in a `C_5`-free 3-coloring has `≥ 3` edges in each color -/

/-- Helper for `k9_minus_le2_edges_ramsey`: if `S` (`|S| = 9`) has a single vertex `w ∈ S`
covering ALL `R`-edges in `S` AND `degIn R S w ≤ 2`, contradiction! -/
lemma k9_star_le2_contra {V : Type*} [DecidableEq V]
    (R B G : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS9 : S.card = 9)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjBG : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (_hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (_hdisjRG : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G))
    (w : V) (hw : w ∈ S) (hdeg : degIn R S w ≤ 2)
    (hall : ∀ u ∈ S.erase w, ∀ v ∈ S.erase w, ¬ R.Adj u v) : False := by
  let S8 := S.erase w
  have hS8 : S8.card = 8 := by rw [Finset.card_erase_of_mem hw, hS9]
  have hS8sub : S8 ⊆ S := Finset.erase_subset w S
  have hcov8 : ∀ u ∈ S8, ∀ v ∈ S8, u ≠ v → B.Adj u v ∨ G.Adj u v := fun u hu v hv hne =>
    (hcov u (hS8sub hu) v (hS8sub hv) hne).resolve_left (hall u hu v hv)
  obtain ⟨isG, P, Q, hd, hun, hP4, hQ4, hstr⟩ :=
    two_color_k8_structure B G S8 hS8 hcov8
      (fun u hu v hv => hdisjBG u (hS8sub hu) v (hS8sub hv)) hB hG
  have hw8 : w ∉ S8 := Finset.notMem_erase w S
  have hwP : w ∉ P := fun h => hw8 (hun ▸ Finset.mem_union_left Q h)
  have hwQ : w ∉ Q := fun h => hw8 (hun ▸ Finset.mem_union_right P h)
  have hPS : P ⊆ S := fun x hx => hS8sub (hun ▸ Finset.mem_union_left Q hx)
  have hQS : Q ⊆ S := fun x hx => hS8sub (hun ▸ Finset.mem_union_right P hx)
  -- Helper: on (B1, G1) where P, Q are G1-cliques and B1 is K_{4,4}-1e:
  -- deg_G1(w, P) ≤ 1, deg_G1(w, Q) ≤ 1, deg_R(w, P) + deg_R(w, Q) ≤ 2!
  -- So deg_B1(w, P) + deg_B1(w, Q) ≥ 8 - 2 - 2 = 4!
  -- Since k44_minus_one_no_both forbids B1-edges to BOTH P and Q, one side has 0 B1-edges ->
  -- that side has deg_G1 + deg_R = 4, impossible since deg_G1 ≤ 1 and deg_R ≤ 2 (1 + 2 = 3 < 4)!!
  have hkill : ∀ (B1 G1 : SimpleGraph V) [DecidableRel B1.Adj] [DecidableRel G1.Adj],
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B1.Adj u v ∨ G1.Adj u v) →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (B1.Adj u v ∧ G1.Adj u v)) →
      ¬ (cycleGraph 5 ⊑ B1) → ¬ (cycleGraph 5 ⊑ G1) →
      IsClique G1 P → IsClique G1 Q →
      (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B1.Adj a b) →
      (∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B1.Adj a b) → False := by
    intro B1 G1 _ _ hc _ hB1 hG1 hPG hQG hs ht
    have hgP : degIn G1 P w ≤ 1 := degG_le_one_of_clique4 hG1 hP4 hPG hwP
    have hgQ : degIn G1 Q w ≤ 1 := degG_le_one_of_clique4 hG1 hQ4 hQG hwQ
    have hrP : degIn R P w ≤ 2 := by
      have : P.filter (R.Adj w) ⊆ S.filter (R.Adj w) := Finset.filter_subset_filter _ hPS
      exact (Finset.card_le_card this).trans hdeg
    have hrQ : degIn R Q w ≤ 2 := by
      have : Q.filter (R.Adj w) ⊆ S.filter (R.Adj w) := Finset.filter_subset_filter _ hQS
      exact (Finset.card_le_card this).trans hdeg
    have hP_pos : ∃ p ∈ P, B1.Adj w p := by
      have hsub : P ⊆ P.filter (R.Adj w) ∪ (P.filter (B1.Adj w) ∪ P.filter (G1.Adj w)) := by
        intro p hp
        rcases hc w hw p (hPS hp) (fun h => hwP (h ▸ hp)) with hr | hb | hg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hg⟩))
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      unfold degIn at hgP hrP
      have hpos : 0 < (P.filter (B1.Adj w)).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    have hQ_pos : ∃ q ∈ Q, B1.Adj w q := by
      have hsub : Q ⊆ Q.filter (R.Adj w) ∪ (Q.filter (B1.Adj w) ∪ Q.filter (G1.Adj w)) := by
        intro q hq
        rcases hc w hw q (hQS hq) (fun h => hwQ (h ▸ hq)) with hr | hb | hg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hg⟩))
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      unfold degIn at hgQ hrQ
      have hpos : 0 < (Q.filter (B1.Adj w)).card := by omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    obtain ⟨p, hpP, bwp⟩ := hP_pos
    obtain ⟨q, hqQ, bwq⟩ := hQ_pos
    exact k44_minus_one_no_both hB1 hd hP4 hQ4 hs ht hwP hwQ hpP hqQ bwp bwq
  cases isG
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstr
    obtain ⟨hPB, hQB, _, _, hs, ht⟩ := hstr
    exact hkill G B (fun u hu v hv hne => by
      rcases hcov u hu v hv hne with hr | hb | hg
      · exact Or.inl hr
      · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl hg))
      (fun u hu v hv ⟨hg, hb⟩ => hdisjBG u hu v hv ⟨hb, hg⟩) hG hB hPB hQB hs ht
  · simp only [↓reduceIte] at hstr
    obtain ⟨hPG, hQG, _, _, hs, ht⟩ := hstr
    exact hkill B G hcov hdisjBG hB hG hPG hQG hs ht

/-- Helper for `k9_minus_le2_edges_ramsey`: 2 vertex-disjoint `R`-edges `{u1, v1}, {u2, v2}`
in a `9`-set `S` (no other `R`-edges!) also gives a contradiction! -/
lemma k9_two_disjoint_edges_contra {V : Type*} [DecidableEq V]
    (R B G : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (S : Finset V) (hS9 : S.card = 9)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjBG : ∀ u ∈ S, ∀ v ∈ S, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 5 ⊑ B)) (hG : ¬ (cycleGraph 5 ⊑ G))
    (u1 u2 v1 v2 : V) (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∈ S) (hv2 : v2 ∈ S)
    (h12 : u1 ≠ u2) (h1v1 : u1 ≠ v1) (h1v2 : u1 ≠ v2) (h2v1 : u2 ≠ v1) (h2v2 : u2 ≠ v2)
    (hv12 : v1 ≠ v2)
    (honly : ∀ x ∈ S, ∀ y ∈ S, R.Adj x y →
      (x = u1 ∧ y = v1) ∨ (x = v1 ∧ y = u1) ∨ (x = u2 ∧ y = v2) ∨ (x = v2 ∧ y = u2)) : False := by
  let S7 := (S.erase u1).erase u2
  have hu2_in : u2 ∈ S.erase u1 := Finset.mem_erase.mpr ⟨h12.symm, hu2⟩
  have hS7 : S7.card = 7 := by
    rw [Finset.card_erase_of_mem hu2_in, Finset.card_erase_of_mem hu1, hS9]
  have hS7sub : S7 ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hnoR7 : ∀ x ∈ S7, ∀ y ∈ S7, ¬ R.Adj x y := by
    intro x hx y hy hr
    have hx1 : x ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hx2 : x ≠ u2 := (Finset.mem_erase.mp hx).1
    have hy1 : y ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have hy2 : y ≠ u2 := (Finset.mem_erase.mp hy).1
    rcases honly x (hS7sub hx) y (hS7sub hy) hr with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hx1 rfl
    · exact hy1 rfl
    · exact hx2 rfl
    · exact hy2 rfl
  have hcov7 : ∀ x ∈ S7, ∀ y ∈ S7, x ≠ y → B.Adj x y ∨ G.Adj x y := fun x hx y hy hne =>
    (hcov x (hS7sub hx) y (hS7sub hy) hne).resolve_left (hnoR7 x hx y hy)
  -- Helper given a G1-K_4 `P ⊆ S7` and `Q = S7 \ P` (`|Q| = 3`)
  have hkill : ∀ (B1 G1 : SimpleGraph V) [DecidableRel B1.Adj] [DecidableRel G1.Adj],
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B1.Adj u v ∨ G1.Adj u v) →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (B1.Adj u v ∧ G1.Adj u v)) →
      ¬ (cycleGraph 5 ⊑ B1) → ¬ (cycleGraph 5 ⊑ G1) →
      ∀ P : Finset V, P ⊆ S7 → P.card = 4 → IsClique G1 P → False := by
    intro B1 G1 _ _ hc hd hB1 hG1 P hP7 hP4 hPG
    let Q := S7 \ P
    have hQ3 : Q.card = 3 := by rw [Finset.card_sdiff_of_subset hP7, hS7, hP4]
    have hPS : P ⊆ S := hP7.trans hS7sub
    have hQS : Q ⊆ S := Finset.sdiff_subset.trans hS7sub
    have hcov7' : ∀ x ∈ S7, ∀ y ∈ S7, x ≠ y → B1.Adj x y ∨ G1.Adj x y := fun x hx y hy hne =>
      (hc x (hS7sub hx) y (hS7sub hy) hne).resolve_left (hnoR7 x hx y hy)
    obtain ⟨hQG, _, _, _, s, hsP, hstar⟩ :=
      structure_of_clique4 B1 G1 S7 P hP7 hP4 (by omega) hcov7'
        (fun u hu v hv => hd u (hS7sub hu) v (hS7sub hv)) hB1 hG1 hPG
    -- Let P' = P.erase s (|P'| = 3); every pair (p ∈ P', q ∈ Q) is B1-adj!
    let P' := P.erase s
    have hP'3 : P'.card = 3 := by rw [Finset.card_erase_of_mem hsP, hP4]
    have hP'Q_B : ∀ p ∈ P', ∀ q ∈ Q, B1.Adj p q := by
      intro p hp q hq
      obtain ⟨hps, hpP⟩ := Finset.mem_erase.mp hp
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hpP)
      exact (hcov7' p (hP7 hpP) q (Finset.sdiff_subset hq) hne).resolve_right
        fun hgpq => hps (hstar p hpP q hq hgpq)
    -- In K_{3,3} (P' × Q in B1), ANY p ∈ P' and q ∈ Q have a B1-3-path (p - q' - p' - q)!
    have hno_both_P'Q : ∀ w ∈ S, w ∉ P → w ∉ Q → ∀ p ∈ P', ∀ q ∈ Q, B1.Adj w p → B1.Adj w q → False := by
      intro w _ hwP hwQ p hp q hq bwp bwq
      obtain ⟨q', hq'Q, hq'q⟩ := exists_mem_not_eq (by omega : 2 ≤ Q.card) q
      obtain ⟨p', hp'P', hp'p⟩ := exists_mem_not_eq (by omega : 2 ≤ P'.card) p
      have hP'Q_ne : ∀ a ∈ P', ∀ b ∈ Q, a ≠ b := fun a ha b hb h =>
        (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_erase.mp ha).2)
      have hnd : [w, p, q', p', q].Nodup := nodup5
        (fun h => hwP (h ▸ (Finset.mem_erase.mp hp).2)) (fun h => hwQ (h ▸ hq'Q))
        (fun h => hwP (h ▸ (Finset.mem_erase.mp hp'P').2)) (fun h => hwQ (h ▸ hq))
        (hP'Q_ne p hp q' hq'Q) hp'p.symm (hP'Q_ne p hp q hq)
        (hP'Q_ne p' hp'P' q' hq'Q).symm hq'q (hP'Q_ne p' hp'P' q hq)
      exact hB1 (has_c5_of_nodup w p q' p' q hnd bwp (hP'Q_B p hp q' hq'Q)
        (hP'Q_B p' hp'P' q' hq'Q).symm (hP'Q_B p' hp'P' q hq) bwq.symm)
    -- Analyze u ∈ {u1, u2}: each has ≤ 1 R-edge to S7, ≤ 1 G1-edge to P, so ≥ 2 B1-edges to P,
    -- hence ≥ 1 B1-edge to P'! Thus u has ZERO B1-edges to Q!
    -- Therefore u has ≥ 2 G1-edges to Q (since at most 1 R-edge to Q)!
    have hu_props : ∀ u : V, (u = u1 ∨ u = u2) →
        u ∉ P ∧ u ∉ Q ∧ (∃ p ∈ P', B1.Adj u p) ∧ 2 ≤ degIn G1 Q u := by
      intro u hu
      have huS : u ∈ S := by rcases hu with rfl | rfl <;> assumption
      have hu7 : u ∉ S7 := by
        rcases hu with heq | heq
        · rw [heq]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        · rw [heq]; exact Finset.notMem_erase u2 (S.erase u1)
      have huP : u ∉ P := fun h => hu7 (hP7 h)
      have huQ : u ∉ Q := fun h => hu7 (Finset.sdiff_subset h)
      have hrS7 : degIn R S7 u ≤ 1 := by
        have hsub : S7.filter (R.Adj u) ⊆ {if u = u1 then v1 else v2} := by
          intro y hy
          obtain ⟨hy7, hry⟩ := Finset.mem_filter.mp hy
          simp only [Finset.mem_singleton]
          rcases hu with heq | heq
          · rw [heq] at hry ⊢; simp only [↓reduceIte]
            rcases honly u1 hu1 y (hS7sub hy7) hry with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rfl
            · exact absurd h h1v1
            · exact absurd h h12
            · exact absurd h h1v2
          · rw [heq] at hry ⊢; simp only [h12.symm, ↓reduceIte]
            rcases honly u2 hu2 y (hS7sub hy7) hry with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact absurd h h12.symm
            · exact absurd h h2v1
            · rfl
            · exact absurd h h2v2
        exact (Finset.card_le_card hsub).trans (by simp)
      have hgP : degIn G1 P u ≤ 1 := degG_le_one_of_clique4 hG1 hP4 hPG huP
      have hrP : degIn R P u ≤ 1 := (Finset.card_le_card (Finset.filter_subset_filter _ hP7)).trans hrS7
      have hrQ : degIn R Q u ≤ 1 :=
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans hrS7
      have hbP' : ∃ p ∈ P', B1.Adj u p := by
        have hsub : P ⊆ P.filter (R.Adj u) ∪ (P.filter (B1.Adj u) ∪ P.filter (G1.Adj u)) := by
          intro p hp
          rcases hc u huS p (hPS hp) (fun h => huP (h ▸ hp)) with hr | hb | hg
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hb⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hg⟩))
        have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        unfold degIn at hgP hrP
        have hbP2 : 2 ≤ (P.filter (B1.Adj u)).card := by omega
        obtain ⟨p, hp, hps⟩ := exists_mem_not_eq hbP2 s
        exact ⟨p, Finset.mem_erase.mpr ⟨hps, (Finset.mem_filter.mp hp).1⟩, (Finset.mem_filter.mp hp).2⟩
      obtain ⟨p0, hp0, bup0⟩ := hbP'
      have hnoBQ : ∀ q ∈ Q, ¬ B1.Adj u q := fun q hq buq =>
        hno_both_P'Q u huS huP huQ p0 hp0 q hq bup0 buq
      have hsubQ : Q ⊆ Q.filter (R.Adj u) ∪ Q.filter (G1.Adj u) := by
        intro q hq
        rcases hc u huS q (hQS hq) (fun h => huQ (h ▸ hq)) with hr | hb | hg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hr⟩)
        · exact absurd hb (hnoBQ q hq)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hg⟩)
      have hleQ := (Finset.card_le_card hsubQ).trans (Finset.card_union_le _ _)
      unfold degIn at hrQ ⊢
      exact ⟨huP, huQ, ⟨p0, hp0, bup0⟩, by omega⟩
    obtain ⟨hu1P, hu1Q, ⟨p1, hp1, bu1p1⟩, hg1Q⟩ := hu_props u1 (Or.inl rfl)
    obtain ⟨hu2P, hu2Q, ⟨p2, hp2, bu2p2⟩, hg2Q⟩ := hu_props u2 (Or.inr rfl)
    -- Edge u1-u2 is NOT R (by honly), so either B1 or G1!
    have hnoRu12 : ¬ R.Adj u1 u2 := by
      intro hr
      rcases honly u1 hu1 u2 hu2 hr with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h2v1 h
      · exact h1v1 h
      · exact h12 h
      · exact h1v2 h
    rcases (hc u1 hu1 u2 hu2 h12).resolve_left hnoRu12 with b12 | g12
    · -- B1.Adj u1 u2: pick q0 ∈ Q, p' ∈ P' \ {p1, p2} or wait:
      -- If p1 = p2: pick q1 ≠ q2 ∈ Q, p3 ∈ P' \ {p1} -> u1 - u2 - p1 - q1 - ... (4-cycle!)
      -- Wait: u1 has ≥ 2 B1-edges to P (not just 1 in P'!), let's pick DISTINCT p1' ∈ N_B1(u1, P') or check:
      -- Wait: u1-u2-p2-q1-p1-u1 is B1-C_5 IF p1 ≠ p2!!
      -- What if u1 and u2 ONLY have B1-neighbor p1 in P'?! That means BOTH have B1-neighbor s too,
      -- Wait: if deg_B1(u1, P') = 1, then deg_B1(u1, P) = 2 => deg_R(u1, P) = 1 AND deg_G1(u1, P) = 1!
      -- Even simpler: u1 - u2 - p2 - q1 - p1 - u1 works if p1 ≠ p2; what if EVERY B1-nbr of u1, u2 in P' is p1?
      -- Wait: if p1 = p2, pick q1 ∈ Q (ANY q1 ∈ Q!): u1, u2 BOTH have B1-edge to s (else deg_B1(u, P') ≥ 2 -> can pick p1 ≠ p2!)
      -- WAIT: If u1 and u2 BOTH have B1-edges to p1 AND s: u1 - s - p1? No, s - p1 is G1!
      -- Wait: if p1 = p2 and u1, u2 BOTH have deg_B1(., P') = 1 (ONLY p1), then deg_R(u1, P) = 1 (so v1 ∈ P!) AND deg_R(u2, P) = 1 (so v2 ∈ P!)
      -- THEN u1 AND u2 HAVE ZERO R-EDGES TO Q!!
      -- SO BOTH u1 AND u2 ARE G1-COMPLETE TO Q (|Q| = 3 -> u1 - q1 - q2 - q3 - u2? No, u1-u2 is B1)!
      -- Wait: u1 is G1-complete to Q AND u2 is G1-complete to Q AND Q is a G1-triangle ->
      -- Pick q1 ≠ q2 ≠ q3 ∈ Q: u1 - q1 - q2 - u2 - q3 - u1 IS A **`G1`-`C_5`**!!
      -- WHOA!! CHECK THAT!!
      -- EVEN WITHOUT B1.Adj u1 u2: if BOTH u1 and u2 are G1-complete to Q, `u1 - q1 - q2 - u2 - q3 - u1` IS A G1-C_5!!
      -- IN FACT: if |N_G1(u1, Q) ∩ N_G1(u2, Q)| ≥ 2 and ∃ q1 ∈ N1, q2 ∈ N2 \ {q1}, q3 ∈ N1 ∩ N2 \ {q1, q2} ->
      -- WAIT: On |Q| = 3, |N_G1(u1, Q)| ≥ 2 and |N_G1(u2, Q)| ≥ 2 ALWAYS implies |N1 ∩ N2| ≥ 1!
      --   * If |N1| = 3 OR |N2| = 3: then ∃ DISTINCT q1 ∈ N1, q2 ∈ N2, q3 ∈ N1 ∩ N2 (so `u1 - q1 - q2 - u2 - q3 - u1` is G1-C_5!!)!
      --   * Wait: `u1 - q1 - q2 - u2 - q3 - u1`: edges u1-q1 (G1), q1-q2 (Q is G1-K3!), q2-u2 (G1), u2-q3 (G1), q3-u1 (G1)!!
      --   * CHECK WHEN `∃ distinct q1, q2, q3 ∈ Q` WITH `q1, q3 ∈ N1` AND `q2, q3 ∈ N2`!
      --     ALWAYS WHEN `|N1| ≥ 2` AND `|N2| ≥ 2` ON `|Q| = 3`!!
      --     PROOF:
      --       1) If `N1 ≠ N2`: pick `q1 ∈ N1 \ N2`, `q2 ∈ N2 \ N1`, and `q3 ∈ N1 ∩ N2` (nonempty since 2+2 > 3)! DONE!!
      --       2) If `N1 = N2` and `|N1| = 3`: pick any 3 distinct `q1, q2, q3 ∈ Q`! DONE!!
      --       3) ONLY remaining case: `N1 = N2` of size `2`, so `u1` and `u2` MISS THE EXACT SAME VERTEX `q0 ∈ Q`!
      --          Since `u1` and `u2` have ZERO `B1`-edges to `Q`, BOTH `u1 - q0` and `u2 - q0` MUST BE `R`-EDGES!!
      --          IMPOSSIBLE!! Because `u1`'s unique `R`-neighbor is `v1`, `u2`'s unique `R`-neighbor is `v2`, and `v1 ≠ v2`!!
      -- OHHHHHHHHHHHHHHHHHHHH!!!! WE DIDN'T EVEN NEED `B1.Adj u1 u2` OR `G1.Adj u1 u2`!!
      -- `2 ≤ degIn G1 Q u1`, `2 ≤ degIn G1 Q u2`, AND `v1 ≠ v2` INSTANTLY GIVE A `G1`-`C_5` IN 10 LINES!!
      set N1 := Q.filter (G1.Adj u1)
      set N2 := Q.filter (G1.Adj u2)
      have hN1 : 2 ≤ N1.card := hg1Q
      have hN2 : 2 ≤ N2.card := hg2Q
      have hex_triple : ∃ q1 ∈ N1, ∃ q2 ∈ N2, ∃ q3 ∈ N1 ∩ N2, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by
        by_cases h3 : 3 ≤ N1.card ∨ 3 ≤ N2.card
        · rcases h3 with h31 | h32
          · obtain ⟨q2, hq2, q3, hq3, h23⟩ := exists_two_of_card_ge_two hN2
            obtain ⟨q1, hq1, h12q, h13q⟩ := exists_mem_not_two h31 q2 q3
            have hq3_1 : q3 ∈ N1 := by
              have heq : N1 = Q := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              rw [heq]; exact (Finset.mem_filter.mp hq3).1
            exact ⟨q1, hq1, q2, hq2, q3, Finset.mem_inter.mpr ⟨hq3_1, hq3⟩, h12q, h13q, h23⟩
          · obtain ⟨q1, hq1, q3, hq3, h13q⟩ := exists_two_of_card_ge_two hN1
            obtain ⟨q2, hq2, h21q, h23q⟩ := exists_mem_not_two h32 q1 q3
            have hq3_2 : q3 ∈ N2 := by
              have heq : N2 = Q := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              rw [heq]; exact (Finset.mem_filter.mp hq3).1
            exact ⟨q1, hq1, q2, hq2, q3, Finset.mem_inter.mpr ⟨hq3, hq3_2⟩, h21q.symm, h13q, h23q⟩
        · have hN1_2 : N1.card = 2 := by have := Finset.card_le_card (Finset.filter_subset (G1.Adj u1) Q); omega
          have hN2_2 : N2.card = 2 := by have := Finset.card_le_card (Finset.filter_subset (G1.Adj u2) Q); omega
          have hne_sets : N1 ≠ N2 := by
            intro heq
            have hpos : 0 < (Q \ N1).card := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQ3, hN1_2]; omega
            obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hpos
            obtain ⟨hq0Q, hq0n1⟩ := Finset.mem_sdiff.mp hq0
            have hq0n2 : q0 ∉ N2 := heq ▸ hq0n1
            -- Neither u1 nor u2 has a B1-edge to Q (by hno_both_P'Q) or G1-edge to q0 -> BOTH R-adj to q0!
            have hr1 : R.Adj u1 q0 := by
              rcases hc u1 hu1 q0 (hQS hq0Q) (fun h => hu1Q (h ▸ hq0Q)) with hr | hb | hg
              · exact hr
              · exact absurd hb (fun b => hno_both_P'Q u1 hu1 hu1P hu1Q p1 hp1 q0 hq0Q bu1p1 b)
              · exact absurd (Finset.mem_filter.mpr ⟨hq0Q, hg⟩) hq0n1
            have hr2 : R.Adj u2 q0 := by
              rcases hc u2 hu2 q0 (hQS hq0Q) (fun h => hu2Q (h ▸ hq0Q)) with hr | hb | hg
              · exact hr
              · exact absurd hb (fun b => hno_both_P'Q u2 hu2 hu2P hu2Q p2 hp2 q0 hq0Q bu2p2 b)
              · exact absurd (Finset.mem_filter.mpr ⟨hq0Q, hg⟩) hq0n2
            have hq0_v1 : q0 = v1 := by
              rcases honly u1 hu1 q0 (hQS hq0Q) hr1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · rfl
              · exact absurd h h1v1
              · exact absurd h h12
              · exact absurd h h1v2
            have hq0_v2 : q0 = v2 := by
              rcases honly u2 hu2 q0 (hQS hq0Q) hr2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
              · exact absurd h h12.symm
              · exact absurd h h2v1
              · rfl
              · exact absurd h h2v2
            exact hv12 (hq0_v1.symm.trans hq0_v2)
          have h1s : 0 < (N1 \ N2).card := by
            by_contra h0
            have hsub : N1 ⊆ N2 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
            exact hne_sets (Finset.eq_of_subset_of_card_le hsub (by omega))
          have h2s : 0 < (N2 \ N1).card := by
            by_contra h0
            have hsub : N2 ⊆ N1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
            exact hne_sets (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hint : 0 < (N1 ∩ N2).card := by
            have hle := inter_card_ge (Finset.filter_subset (G1.Adj u1) Q) (Finset.filter_subset (G1.Adj u2) Q)
            change N1.card + N2.card ≤ (N1 ∩ N2).card + Q.card at hle; omega
          obtain ⟨q1, hq1⟩ := Finset.card_pos.mp h1s
          obtain ⟨q2, hq2⟩ := Finset.card_pos.mp h2s
          obtain ⟨q3, hq3⟩ := Finset.card_pos.mp hint
          obtain ⟨hq1_1, hq1_n2⟩ := Finset.mem_sdiff.mp hq1
          obtain ⟨hq2_2, hq2_n1⟩ := Finset.mem_sdiff.mp hq2
          obtain ⟨hq3_1, hq3_2⟩ := Finset.mem_inter.mp hq3
          exact ⟨q1, hq1_1, q2, hq2_2, q3, hq3,
            fun h => hq1_n2 (h ▸ hq2_2), fun h => hq1_n2 (h ▸ hq3_2), fun h => hq2_n1 (h ▸ hq3_1)⟩
      obtain ⟨q1, hq1, q2, hq2, q3, hq3, hq12, hq13, hq23⟩ := hex_triple
      have hq1Q := (Finset.mem_filter.mp hq1).1; have gu1q1 := (Finset.mem_filter.mp hq1).2
      have hq2Q := (Finset.mem_filter.mp hq2).1; have gu2q2 := (Finset.mem_filter.mp hq2).2
      have hq3_1 := (Finset.mem_inter.mp hq3).1; have hq3_2 := (Finset.mem_inter.mp hq3).2
      have hq3Q := (Finset.mem_filter.mp hq3_1).1
      have gu1q3 := (Finset.mem_filter.mp hq3_1).2; have gu2q3 := (Finset.mem_filter.mp hq3_2).2
      have hnd : [u1, q1, q2, u2, q3].Nodup := nodup5
        (fun h => hu1Q (h ▸ hq1Q)) (fun h => hu1Q (h ▸ hq2Q)) h12 (fun h => hu1Q (h ▸ hq3Q))
        hq12 (fun h => hu2Q (h.symm ▸ hq1Q)) hq13
        (fun h => hu2Q (h.symm ▸ hq2Q)) hq23 (fun h => hu2Q (h ▸ hq3Q))
      exact hG1 (has_c5_of_nodup u1 q1 q2 u2 q3 hnd gu1q1 (hQG q1 hq1Q q2 hq2Q hq12)
        gu2q2.symm gu2q3 gu1q3.symm)
    · -- G1.Adj u1 u2: pick q1 ∈ N1, q2 ∈ N2 \ {q1}, q3 ∈ Q \ {q1, q2} -> u1 - u2 - q2 - q3 - q1 - u1 is G1-C_5!
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (show 0 < (Q.filter (G1.Adj u1)).card by unfold degIn at hg1Q; omega)
      obtain ⟨q2, hq2, hq21⟩ := exists_mem_not_eq (show 2 ≤ (Q.filter (G1.Adj u2)).card by unfold degIn at hg2Q; omega) q1
      obtain ⟨q3, hq3Q, hq31, hq32⟩ := exists_mem_not_two (by omega : 3 ≤ Q.card) q1 q2
      obtain ⟨hq1Q, gu1q1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Q, gu2q2⟩ := Finset.mem_filter.mp hq2
      have hnd : [u1, u2, q2, q3, q1].Nodup := nodup5 h12
        (fun h => hu1Q (h ▸ hq2Q)) (fun h => hu1Q (h ▸ hq3Q)) (fun h => hu1Q (h ▸ hq1Q))
        (fun h => hu2Q (h ▸ hq2Q)) (fun h => hu2Q (h ▸ hq3Q)) (fun h => hu2Q (h ▸ hq1Q))
        hq32.symm hq21 hq31
      exact hG1 (has_c5_of_nodup u1 u2 q2 q3 q1 hnd g12 gu2q2 (hQG q2 hq2Q q3 hq3Q hq32.symm)
        (hQG q3 hq3Q q1 hq1Q hq31) gu1q1.symm)
  rcases two_color_k7_clique4 B G S7 (by omega) hcov7
      (fun u hu v hv => hdisjBG u (hS7sub hu) v (hS7sub hv)) hB hG with
      ⟨P, hP7, hP4, hPB⟩ | ⟨P, hP7, hP4, hPG⟩
  · exact hkill G B (fun u hu v hv hne => by
      rcases hcov u hu v hv hne with hr | hb | hg
      · exact Or.inl hr
      · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl hg))
      (fun u hu v hv ⟨hg, hb⟩ => hdisjBG u hu v hv ⟨hb, hg⟩) hG hB P hP7 hP4 hPB
  · exact hkill B G hcov hdisjBG hB hG P hP7 hP4 hPG

/-- Every `9`-set in a `C_5`-free 3-coloring has `≥ 3` edges in EVERY color! -/
theorem k9_minus_le2_edges_ramsey {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcol : IsEdgeColouring (⊤ : SimpleGraph V) c)
    (hfree : ∀ i : Fin 3, ¬ (cycleGraph 5 ⊑ c i))
    (col : Fin 3) (S : Finset V) (hS9 : S.card = 9) :
    3 ≤ edgeCount (c col) S := by
  by_contra hlt
  have hle2 : edgeCount (c col) S ≤ 2 := by omega
  have hord : orderedEdgesIn (c col) S ≤ 4 := by have := two_mul_edgeCount (c col) S; omega
  -- Pick the other two colors c1, c2
  obtain ⟨c1, c2, h01, h02, h12, htri⟩ :
      ∃ c1 c2 : Fin 3, col ≠ c1 ∧ col ≠ c2 ∧ c1 ≠ c2 ∧
        ∀ i : Fin 3, i = col ∨ i = c1 ∨ i = c2 := by
    fin_cases col
    · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  obtain ⟨hcovAll, hdisjAll⟩ := (isEdgeColouring_top_iff c).mp hcol
  have hcov3 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (c col).Adj u v ∨ (c c1).Adj u v ∨ (c c2).Adj u v := by
    intro u _ v _ hne
    obtain ⟨i, hi⟩ := hcovAll u v hne
    rcases htri i with rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hdisj12 : ∀ u ∈ S, ∀ v ∈ S, ¬ ((c c1).Adj u v ∧ (c c2).Adj u v) :=
    fun u _ v _ => hdisjAll c1 c2 h12 u v
  have hdisj01 : ∀ u ∈ S, ∀ v ∈ S, ¬ ((c col).Adj u v ∧ (c c1).Adj u v) :=
    fun u _ v _ => hdisjAll col c1 h01 u v
  have hdisj02 : ∀ u ∈ S, ∀ v ∈ S, ¬ ((c col).Adj u v ∧ (c c2).Adj u v) :=
    fun u _ v _ => hdisjAll col c2 h02 u v
  -- Case 1: ∃ w ∈ S covering all R-edges in S (covers 0 edges, 1 edge, and 2 adjacent edges!)
  by_cases hex : ∃ w ∈ S, ∀ u ∈ S.erase w, ∀ v ∈ S.erase w, ¬ (c col).Adj u v
  · obtain ⟨w, hw, hall⟩ := hex
    have hdeg2 : degIn (c col) S w ≤ 2 := by
      have h1 := edgeCount_erase (c col) hw
      omega
    exact k9_star_le2_contra (c col) (c c1) (c c2) S hS9 hcov3 hdisj12 hdisj01 hdisj02
      (hfree c1) (hfree c2) w hw hdeg2 hall
  · -- Case 2: No single vertex covers all R-edges -> must have TWO disjoint R-edges (u1-v1, u2-v2), and NO others!
    push Not at hex
    have hpos : 0 < orderedEdgesIn (c col) S := by
      by_contra h0
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨u, hu, v, hv, huv⟩ := hex w hw
      have hm : (u, v) ∈ (S ×ˢ S).filter (fun p => (c col).Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hv).2⟩, huv⟩
      have := Finset.card_pos.mpr ⟨(u, v), hm⟩
      unfold orderedEdgesIn at h0; omega
    obtain ⟨⟨u1, v1⟩, hp1⟩ := Finset.card_pos.mp hpos
    obtain ⟨hp1m, hr1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hu1, hv1⟩ := Finset.mem_product.mp hp1m
    have h1v1 : u1 ≠ v1 := hr1.ne
    -- Since u1 doesn't cover all R-edges, ∃ R-edge (u2, v2) in S.erase u1
    obtain ⟨u2, hu2e, v2, hv2e, hr2⟩ := hex u1 hu1
    obtain ⟨h21, hu2⟩ := Finset.mem_erase.mp hu2e
    obtain ⟨hv21, hv2⟩ := Finset.mem_erase.mp hv2e
    have h2v2 : u2 ≠ v2 := hr2.ne
    -- Check if v1 ∈ {u2, v2}: if so, v1 covers both (u1, v1) and (u2, v2) -> since edgeCount ≤ 2, v1 covers ALL R-edges!
    have hno_share : v1 ≠ u2 ∧ v1 ≠ v2 := by
      constructor <;> intro heq
      · subst heq
        -- v1 = u2 is incident to BOTH {u1, v1} and {v1, v2} (4 ordered pairs in S ×ˢ S)!
        have h4 : ({(u1, v1), (v1, u1), (v1, v2), (v2, v1)} : Finset (V × V)) ⊆
            (S ×ˢ S).filter (fun p => (c col).Adj p.1 p.2) := by
          intro p hp; simp at hp
          rcases hp with rfl | rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨‹_›, ‹_›⟩, by first | exact hr1 | exact hr1.symm | exact hr2 | exact hr2.symm⟩
        have hcard4 : ({(u1, v1), (v1, u1), (v1, v2), (v2, v1)} : Finset (V × V)).card = 4 := by
          simp [h1v1, h1v1.symm, h2v2, h2v2.symm, hv21.symm]
        have heq_set := Finset.eq_of_subset_of_card_le h4 (by unfold orderedEdgesIn at hord; omega)
        obtain ⟨a, ha, b, hb, hrab⟩ := hex v1 hv1
        have hmem : (a, b) ∈ ({(u1, v1), (v1, u1), (v1, v2), (v2, v1)} : Finset (V × V)) :=
          heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2⟩, hrab⟩
        simp at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (Finset.mem_erase.mp hb).1 rfl
        · exact (Finset.mem_erase.mp ha).1 rfl
        · exact (Finset.mem_erase.mp ha).1 rfl
        · exact (Finset.mem_erase.mp hb).1 rfl
      · subst heq
        have h4 : ({(u1, v1), (v1, u1), (u2, v1), (v1, u2)} : Finset (V × V)) ⊆
            (S ×ˢ S).filter (fun p => (c col).Adj p.1 p.2) := by
          intro p hp; simp at hp
          rcases hp with rfl | rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨‹_›, ‹_›⟩, by first | exact hr1 | exact hr1.symm | exact hr2 | exact hr2.symm⟩
        have hcard4 : ({(u1, v1), (v1, u1), (u2, v1), (v1, u2)} : Finset (V × V)).card = 4 := by
          simp [h1v1, h1v1.symm, h2v2, h2v2.symm, h21.symm]
        have heq_set := Finset.eq_of_subset_of_card_le h4 (by unfold orderedEdgesIn at hord; omega)
        obtain ⟨a, ha, b, hb, hrab⟩ := hex v1 hv1
        have hmem : (a, b) ∈ ({(u1, v1), (v1, u1), (u2, v1), (v1, u2)} : Finset (V × V)) :=
          heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2⟩, hrab⟩
        simp at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (Finset.mem_erase.mp hb).1 rfl
        · exact (Finset.mem_erase.mp ha).1 rfl
        · exact (Finset.mem_erase.mp hb).1 rfl
        · exact (Finset.mem_erase.mp ha).1 rfl
    -- Exactly these 4 ordered pairs are ALL R-edges in S!
    have h4 : ({(u1, v1), (v1, u1), (u2, v2), (v2, u2)} : Finset (V × V)) ⊆
        (S ×ˢ S).filter (fun p => (c col).Adj p.1 p.2) := by
      intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨‹_›, ‹_›⟩, by first | exact hr1 | exact hr1.symm | exact hr2 | exact hr2.symm⟩
    have hcard4 : ({(u1, v1), (v1, u1), (u2, v2), (v2, u2)} : Finset (V × V)).card = 4 := by
      simp [h1v1, h1v1.symm, h2v2, h2v2.symm, h21.symm, hv21.symm,
        hno_share.1, hno_share.2]
    have heq_set := Finset.eq_of_subset_of_card_le h4 (by unfold orderedEdgesIn at hord; omega)
    have honly : ∀ x ∈ S, ∀ y ∈ S, (c col).Adj x y →
        (x = u1 ∧ y = v1) ∨ (x = v1 ∧ y = u1) ∨ (x = u2 ∧ y = v2) ∨ (x = v2 ∧ y = u2) := by
      intro x hx y hy hr
      have hm : (x, y) ∈ ({(u1, v1), (v1, u1), (u2, v2), (v2, u2)} : Finset (V × V)) :=
        heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hr⟩
      simp at hm; exact hm
    exact k9_two_disjoint_edges_contra (c col) (c c1) (c c2) S hS9 hcov3 hdisj12
      (hfree c1) (hfree c2) u1 u2 v1 v2 hu1 hu2 hv1 hv2 h21.symm h1v1 hv21.symm
      hno_share.1.symm h2v2 hno_share.2 honly

/-! ## 5. Strong Bridge `α(c) ≤ 7` on `Fin 17` (`(4, 4)` ONLY!) -/

lemma alpha_le_eight_k17 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcol : IsEdgeColouring (⊤ : SimpleGraph V) c)
    (hfree : ∀ i : Fin 3, ¬ (cycleGraph 5 ⊑ c i))
    (col : Fin 3) (I : Finset V) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c col).Adj u v) :
    I.card ≤ 8 := by
  by_contra h9
  obtain ⟨S, hSI, hS9⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ I.card)
  have h3 := k9_minus_le2_edges_ramsey c hcol hfree col S hS9
  have h0 := edgeCount_indep_eq_zero (c col) (fun u hu v hv => hind u (hSI hu) v (hSI hv))
  omega

/-- Every monochromatic independent set in a `C_5`-free 3-coloring of `K_{17}` has size `≤ 7`! -/
theorem alpha_le_seven_k17
    (c : Fin 3 → SimpleGraph (Fin 17)) [∀ i, DecidableRel (c i).Adj]
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 17)) c)
    (hfree : ∀ i : Fin 3, ¬ (cycleGraph 5 ⊑ c i))
    (col : Fin 3) (I : Finset (Fin 17)) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c col).Adj u v) :
    I.card ≤ 7 := by
  have hle8 := alpha_le_eight_k17 c hcol hfree col I hind
  by_contra hlt
  have hI8 : I.card = 8 := by omega
  obtain ⟨c1, c2, h01, h02, h12, htri⟩ :
      ∃ c1 c2 : Fin 3, col ≠ c1 ∧ col ≠ c2 ∧ c1 ≠ c2 ∧
        ∀ i : Fin 3, i = col ∨ i = c1 ∨ i = c2 := by
    fin_cases col
    · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  set R := c col
  obtain ⟨hcovAll, hdisjAll⟩ := (isEdgeColouring_top_iff c).mp hcol
  -- Helper given `(B, G)` (one of `(c c1, c c2)` or `(c c2, c c1)`) where `I = P ⊔ Q` (`4 + 4`)
  -- are `G`-cliques and `B` is `K_{4,4} - ≤ 1e`:
  have hkill : ∀ (B G : SimpleGraph (Fin 17)) [DecidableRel B.Adj] [DecidableRel G.Adj],
      (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
      (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
      ¬ (cycleGraph 5 ⊑ B) → ¬ (cycleGraph 5 ⊑ G) →
      ∀ P Q : Finset (Fin 17), Disjoint P Q → P ∪ Q = I → P.card = 4 → Q.card = 4 →
      IsClique G P → IsClique G Q →
      (∃ s ∈ P, ∀ a ∈ P, ∀ b ∈ Q, a ≠ s → B.Adj a b) →
      (∃ t ∈ Q, ∀ a ∈ P, ∀ b ∈ Q, b ≠ t → B.Adj a b) → False := by
    intro B G _ _ hcov3 hdRB hdRG hdBG hB hG P Q hdPQ hunPQ hP4 hQ4 hPG hQG hs ht
    let J := Finset.univ \ I
    have hJ9 : J.card = 9 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI8]
    have hnotI : ∀ z ∈ J, z ∉ P ∧ z ∉ Q := fun z hz => by
      have hzI := (Finset.mem_sdiff.mp hz).2
      exact ⟨fun h => hzI (hunPQ ▸ Finset.mem_union_left Q h),
             fun h => hzI (hunPQ ▸ Finset.mem_union_right P h)⟩
    have hPQ_ne : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb h =>
      Finset.disjoint_left.mp hdPQ ha (h ▸ hb)
    -- Every z ∈ J has deg_G(z, P) ≤ 1, deg_G(z, Q) ≤ 1, and either deg_B(z, P) = 0 or deg_B(z, Q) = 0!
    have hz_degG_P : ∀ z ∈ J, degIn G P z ≤ 1 := fun z hz =>
      degG_le_one_of_clique4 hG hP4 hPG (hnotI z hz).1
    have hz_degG_Q : ∀ z ∈ J, degIn G Q z ≤ 1 := fun z hz =>
      degG_le_one_of_clique4 hG hQ4 hQG (hnotI z hz).2
    have hz_noB_both : ∀ z ∈ J, degIn B P z = 0 ∨ degIn B Q z = 0 := by
      intro z hz
      by_contra hboth; push Not at hboth
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by unfold degIn at hboth; omega : 0 < (P.filter (B.Adj z)).card)
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by unfold degIn at hboth; omega : 0 < (Q.filter (B.Adj z)).card)
      exact k44_minus_one_no_both hB hdPQ hP4 hQ4 hs ht (hnotI z hz).1 (hnotI z hz).2
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    -- Helper: deg_R + deg_B + deg_G = 4 on P (and on Q) for every z ∈ J
    have hz_sumP : ∀ z ∈ J, degIn R P z + degIn B P z + degIn G P z = 4 := by
      intro z hz
      have h1 : Disjoint (P.filter (R.Adj z)) (P.filter (B.Adj z)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hdRB z p ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have h2 : Disjoint (P.filter (R.Adj z) ∪ P.filter (B.Adj z)) (P.filter (G.Adj z)) := by
        rw [Finset.disjoint_left]; intro p ha hb
        have hg := (Finset.mem_filter.mp hb).2
        rcases Finset.mem_union.mp ha with h | h
        · exact hdRG z p ⟨(Finset.mem_filter.mp h).2, hg⟩
        · exact hdBG z p ⟨(Finset.mem_filter.mp h).2, hg⟩
      have hun : (P.filter (R.Adj z) ∪ P.filter (B.Adj z)) ∪ P.filter (G.Adj z) = P := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
        · intro hp
          rcases hcov3 z p (fun h => (hnotI z hz).1 (h ▸ hp)) with hr | hb | hg
          · exact Or.inl (Or.inl ⟨hp, hr⟩)
          · exact Or.inl (Or.inr ⟨hp, hb⟩)
          · exact Or.inr ⟨hp, hg⟩
      unfold degIn; rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hun, hP4]
    have hz_sumQ : ∀ z ∈ J, degIn R Q z + degIn B Q z + degIn G Q z = 4 := by
      intro z hz
      have h1 : Disjoint (Q.filter (R.Adj z)) (Q.filter (B.Adj z)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact hdRB z q ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have h2 : Disjoint (Q.filter (R.Adj z) ∪ Q.filter (B.Adj z)) (Q.filter (G.Adj z)) := by
        rw [Finset.disjoint_left]; intro q ha hb
        have hg := (Finset.mem_filter.mp hb).2
        rcases Finset.mem_union.mp ha with h | h
        · exact hdRG z q ⟨(Finset.mem_filter.mp h).2, hg⟩
        · exact hdBG z q ⟨(Finset.mem_filter.mp h).2, hg⟩
      have hun : (Q.filter (R.Adj z) ∪ Q.filter (B.Adj z)) ∪ Q.filter (G.Adj z) = Q := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
        · intro hq
          rcases hcov3 z q (fun h => (hnotI z hz).2 (h ▸ hq)) with hr | hb | hg
          · exact Or.inl (Or.inl ⟨hq, hr⟩)
          · exact Or.inl (Or.inr ⟨hq, hb⟩)
          · exact Or.inr ⟨hq, hg⟩
      unfold degIn; rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hun, hQ4]
    -- Define J_P = {z ∈ J : deg_B(z, P) = 0} (so deg_R(z, P) ≥ 3), J_Q = {z ∈ J : deg_B(z, Q) = 0} (deg_R(z, Q) ≥ 3)
    let JP := J.filter (fun z => degIn B P z = 0)
    let JQ := J.filter (fun z => degIn B Q z = 0)
    have hJP_R3 : ∀ z ∈ JP, 3 ≤ degIn R P z := fun z hz => by
      have hzJ := (Finset.mem_filter.mp hz).1
      have h0 := (Finset.mem_filter.mp hz).2
      have h1 := hz_degG_P z hzJ; have hs' := hz_sumP z hzJ; omega
    have hJQ_R3 : ∀ z ∈ JQ, 3 ≤ degIn R Q z := fun z hz => by
      have hzJ := (Finset.mem_filter.mp hz).1
      have h0 := (Finset.mem_filter.mp hz).2
      have h1 := hz_degG_Q z hzJ; have hs' := hz_sumQ z hzJ; omega
    -- Any set S ⊆ J with |S| ≥ 3 and all z ∈ S having deg_R(z, A) ≥ 3 (on 4-set A) is R-independent!
    have hR_indep_of_deg3 : ∀ (A S : Finset (Fin 17)), A.card = 4 → S ⊆ J → 3 ≤ S.card →
        (∀ a ∈ A, a ∉ J) → (∀ z ∈ S, 3 ≤ degIn R A z) → ∀ u ∈ S, ∀ v ∈ S, ¬ R.Adj u v := by
      intro A S hA4 hSJ hS3 hAJ hdeg3 u hu v hv huv
      have hne : u ≠ v := huv.ne
      obtain ⟨h, hh, hhu, hhv⟩ := exists_mem_not_two hS3 u v
      have huR := hdeg3 u hu; have hvR := hdeg3 v hv; have hhR := hdeg3 h hh
      set I1 := (A.filter (R.Adj u)) ∩ (A.filter (R.Adj h))
      set I2 := (A.filter (R.Adj v)) ∩ (A.filter (R.Adj h))
      have hI1 : 2 ≤ I1.card := by
        have hle := inter_card_ge (Finset.filter_subset (R.Adj u) A) (Finset.filter_subset (R.Adj h) A)
        change (A.filter (R.Adj u)).card + (A.filter (R.Adj h)).card ≤ I1.card + A.card at hle
        unfold degIn at huR hhR; omega
      have hI2 : 2 ≤ I2.card := by
        have hle := inter_card_ge (Finset.filter_subset (R.Adj v) A) (Finset.filter_subset (R.Adj h) A)
        change (A.filter (R.Adj v)).card + (A.filter (R.Adj h)).card ≤ I2.card + A.card at hle
        unfold degIn at hvR hhR; omega
      obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
      obtain ⟨a2, ha2, ha21⟩ := exists_mem_not_eq hI2 a1
      obtain ⟨ha1u, ha1h⟩ := Finset.mem_inter.mp ha1
      obtain ⟨ha2v, ha2h⟩ := Finset.mem_inter.mp ha2
      have ha1A := (Finset.mem_filter.mp ha1u).1; have ru1 := (Finset.mem_filter.mp ha1u).2
      have rh1 := (Finset.mem_filter.mp ha1h).2
      have ha2A := (Finset.mem_filter.mp ha2v).1; have rv2 := (Finset.mem_filter.mp ha2v).2
      have rh2 := (Finset.mem_filter.mp ha2h).2
      have hnd : [u, v, a2, h, a1].Nodup := nodup5 hne
        (fun heq => hAJ a2 ha2A (heq ▸ hSJ hu)) hhu.symm
        (fun heq => hAJ a1 ha1A (heq ▸ hSJ hu))
        (fun heq => hAJ a2 ha2A (heq ▸ hSJ hv)) hhv.symm
        (fun heq => hAJ a1 ha1A (heq ▸ hSJ hv))
        (fun heq => hAJ a2 ha2A (heq.symm ▸ hSJ hh)) ha21
        (fun heq => hAJ a1 ha1A (heq ▸ hSJ hh))
      exact hfree col (has_c5_of_nodup u v a2 h a1 hnd huv rv2 rh2.symm rh1 ru1.symm)
    -- Define X2 = {z ∈ J : deg_B(z, Q) ≥ 2}, Y2 = {z ∈ J : deg_B(z, P) ≥ 2}, W = J \ (X2 ∪ Y2)
    let X2 := J.filter (fun z => 2 ≤ degIn B Q z)
    let Y2 := J.filter (fun z => 2 ≤ degIn B P z)
    let W := J \ (X2 ∪ Y2)
    have hX2_sub_JP : X2 ⊆ JP := fun z hz => by
      obtain ⟨hzJ, h2⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzJ, (hz_noB_both z hzJ).resolve_right (by omega)⟩
    have hY2_sub_JQ : Y2 ⊆ JQ := fun z hz => by
      obtain ⟨hzJ, h2⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzJ, (hz_noB_both z hzJ).resolve_left (by omega)⟩
    have hX2Y2_disj : Disjoint X2 Y2 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rcases hz_noB_both z (Finset.mem_filter.mp h1).1 with h0 | h0 <;> omega
    -- X2 is B-independent (so X2 ∪ P is B-independent -> |X2| ≤ 4!) and Y2 is B-independent (|Y2| ≤ 4!)
    have hX2_noB : ∀ u ∈ X2, ∀ v ∈ X2, ¬ B.Adj u v := by
      intro u hu v hv buv
      obtain ⟨huJ, hu2⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvJ, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by unfold degIn at hu2; omega : 0 < (Q.filter (B.Adj u)).card)
      obtain ⟨q2, hq2, hq21⟩ := exists_mem_not_eq (by unfold degIn at hv2; omega : 2 ≤ (Q.filter (B.Adj v)).card) q1
      obtain ⟨hq1Q, buq1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Q, bvq2⟩ := Finset.mem_filter.mp hq2
      obtain ⟨s, _, hsP⟩ := hs
      obtain ⟨p1, hp1P, hp1s⟩ := exists_mem_not_eq (by omega : 2 ≤ P.card) s
      have hnd : [u, v, q2, p1, q1].Nodup := nodup5 buv.ne
        (fun h => (hnotI u huJ).2 (h ▸ hq2Q)) (fun h => (hnotI u huJ).1 (h ▸ hp1P))
        (fun h => (hnotI u huJ).2 (h ▸ hq1Q))
        (fun h => (hnotI v hvJ).2 (h ▸ hq2Q)) (fun h => (hnotI v hvJ).1 (h ▸ hp1P))
        (fun h => (hnotI v hvJ).2 (h ▸ hq1Q))
        (hPQ_ne p1 hp1P q2 hq2Q).symm hq21 (hPQ_ne p1 hp1P q1 hq1Q)
      exact hB (has_c5_of_nodup u v q2 p1 q1 hnd buv bvq2
        (hsP p1 hp1P q2 hq2Q hp1s).symm (hsP p1 hp1P q1 hq1Q hp1s) buq1.symm)
    have hY2_noB : ∀ u ∈ Y2, ∀ v ∈ Y2, ¬ B.Adj u v := by
      intro u hu v hv buv
      obtain ⟨huJ, hu2⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvJ, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by unfold degIn at hu2; omega : 0 < (P.filter (B.Adj u)).card)
      obtain ⟨p2, hp2, hp21⟩ := exists_mem_not_eq (by unfold degIn at hv2; omega : 2 ≤ (P.filter (B.Adj v)).card) p1
      obtain ⟨hp1P, bup1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2P, bvp2⟩ := Finset.mem_filter.mp hp2
      obtain ⟨t, _, htQ⟩ := ht
      obtain ⟨q1, hq1Q, hq1t⟩ := exists_mem_not_eq (by omega : 2 ≤ Q.card) t
      have hnd : [u, v, p2, q1, p1].Nodup := nodup5 buv.ne
        (fun h => (hnotI u huJ).1 (h ▸ hp2P)) (fun h => (hnotI u huJ).2 (h ▸ hq1Q))
        (fun h => (hnotI u huJ).1 (h ▸ hp1P))
        (fun h => (hnotI v hvJ).1 (h ▸ hp2P)) (fun h => (hnotI v hvJ).2 (h ▸ hq1Q))
        (fun h => (hnotI v hvJ).1 (h ▸ hp1P))
        (hPQ_ne p2 hp2P q1 hq1Q) hp21 (hPQ_ne p1 hp1P q1 hq1Q).symm
      exact hB (has_c5_of_nodup u v p2 q1 p1 hnd buv bvp2
        (htQ p2 hp2P q1 hq1Q hq1t) (htQ p1 hp1P q1 hq1Q hq1t).symm bup1.symm)
    have hX2_le4 : X2.card ≤ 4 := by
      -- X2 ∪ P is B-independent (so R ∪ G covers X2 ∪ P -> size ≤ 8 -> |X2| ≤ 4!)
      have hdis : Disjoint X2 P := by
        rw [Finset.disjoint_left]; intro z hz hp; exact (hnotI z (Finset.mem_filter.mp hz).1).1 hp
      have hnoB_all : ∀ u ∈ X2 ∪ P, ∀ v ∈ X2 ∪ P, ¬ B.Adj u v := by
        intro u hu v hv buv
        rcases Finset.mem_union.mp hu with huX | huP <;> rcases Finset.mem_union.mp hv with hvX | hvP
        · exact hX2_noB u huX v hvX buv
        · have h0 := (Finset.mem_filter.mp (hX2_sub_JP huX)).2
          have hpos : 0 < degIn B P u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvP, buv⟩⟩
          omega
        · have h0 := (Finset.mem_filter.mp (hX2_sub_JP hvX)).2
          have hpos : 0 < degIn B P v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huP, buv.symm⟩⟩
          omega
        · exact hdBG u v ⟨buv, hPG u huP v hvP buv.ne⟩
      have hle8' : (X2 ∪ P).card ≤ 8 := by
        by_contra h9
        exact ramsey_c5_2color_9 R G (X2 ∪ P) (by omega)
          (fun u hu v hv hne => by
            rcases hcov3 u v hne with hr | hb | hg
            · exact Or.inl hr
            · exact absurd hb (hnoB_all u hu v hv)
            · exact Or.inr hg)
          (fun u _ v _ => hdRG u v) (hfree col) hG
      rw [Finset.card_union_of_disjoint hdis, hP4] at hle8'; omega
    have hY2_le4 : Y2.card ≤ 4 := by
      have hdis : Disjoint Y2 Q := by
        rw [Finset.disjoint_left]; intro z hz hq; exact (hnotI z (Finset.mem_filter.mp hz).1).2 hq
      have hnoB_all : ∀ u ∈ Y2 ∪ Q, ∀ v ∈ Y2 ∪ Q, ¬ B.Adj u v := by
        intro u hu v hv buv
        rcases Finset.mem_union.mp hu with huY | huQ <;> rcases Finset.mem_union.mp hv with hvY | hvQ
        · exact hY2_noB u huY v hvY buv
        · have h0 := (Finset.mem_filter.mp (hY2_sub_JQ huY)).2
          have hpos : 0 < degIn B Q u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvQ, buv⟩⟩
          omega
        · have h0 := (Finset.mem_filter.mp (hY2_sub_JQ hvY)).2
          have hpos : 0 < degIn B Q v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, buv.symm⟩⟩
          omega
        · exact hdBG u v ⟨buv, hQG u huQ v hvQ buv.ne⟩
      have hle8' : (Y2 ∪ Q).card ≤ 8 := by
        by_contra h9
        exact ramsey_c5_2color_9 R G (Y2 ∪ Q) (by omega)
          (fun u hu v hv hne => by
            rcases hcov3 u v hne with hr | hb | hg
            · exact Or.inl hr
            · exact absurd hb (hnoB_all u hu v hv)
            · exact Or.inr hg)
          (fun u _ v _ => hdRG u v) (hfree col) hG
      rw [Finset.card_union_of_disjoint hdis, hQ4] at hle8'; omega
    have hW_card : W.card = 9 - X2.card - Y2.card := by
      have hsub : X2 ∪ Y2 ⊆ J := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hX2Y2_disj, hJ9]; omega
    -- Every w ∈ W has deg_R(w, P) ≥ 2 AND deg_R(w, Q) ≥ 2!
    have hW_R2 : ∀ w ∈ W, 2 ≤ degIn R P w ∧ 2 ≤ degIn R Q w := by
      intro w hw
      obtain ⟨hwJ, hwN⟩ := Finset.mem_sdiff.mp hw
      have hnotX : w ∉ X2 := fun h => hwN (Finset.mem_union_left Y2 h)
      have hnotY : w ∉ Y2 := fun h => hwN (Finset.mem_union_right X2 h)
      have hbQ : degIn B Q w ≤ 1 := by by_contra h; exact hnotX (Finset.mem_filter.mpr ⟨hwJ, by omega⟩)
      have hbP : degIn B P w ≤ 1 := by by_contra h; exact hnotY (Finset.mem_filter.mpr ⟨hwJ, by omega⟩)
      have hgP := hz_degG_P w hwJ; have hgQ := hz_degG_Q w hwJ
      have hsP' := hz_sumP w hwJ; have hsQ' := hz_sumQ w hwJ
      exact ⟨by omega, by omega⟩
    -- 1-LINE RED C_5 BRIDGE: for ANY w ∈ W, u ∈ JP \ {w}, v ∈ JQ \ {w}, ¬ R.Adj u v!
    have hbridge : ∀ w ∈ W, ∀ u ∈ JP, ∀ v ∈ JQ, u ≠ w → v ≠ w → ¬ R.Adj u v := by
      intro w hw u hu v hv huw hvw ruv
      have huv : u ≠ v := ruv.ne
      have huP3 := hJP_R3 u hu; have hvQ3 := hJQ_R3 v hv
      have ⟨hwP2, hwQ2⟩ := hW_R2 w hw
      have hintP : 1 ≤ ((P.filter (R.Adj u)) ∩ (P.filter (R.Adj w))).card := by
        have := inter_card_ge (Finset.filter_subset (R.Adj u) P) (Finset.filter_subset (R.Adj w) P)
        unfold degIn at huP3 hwP2; omega
      have hintQ : 1 ≤ ((Q.filter (R.Adj v)) ∩ (Q.filter (R.Adj w))).card := by
        have := inter_card_ge (Finset.filter_subset (R.Adj v) Q) (Finset.filter_subset (R.Adj w) Q)
        unfold degIn at hvQ3 hwQ2; omega
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < ((P.filter (R.Adj u)) ∩ (P.filter (R.Adj w))).card)
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < ((Q.filter (R.Adj v)) ∩ (Q.filter (R.Adj w))).card)
      obtain ⟨hp1u, hp1w⟩ := Finset.mem_inter.mp hp1
      obtain ⟨hq1v, hq1w⟩ := Finset.mem_inter.mp hq1
      have hp1P := (Finset.mem_filter.mp hp1u).1; have rup1 := (Finset.mem_filter.mp hp1u).2
      have rwp1 := (Finset.mem_filter.mp hp1w).2
      have hq1Q := (Finset.mem_filter.mp hq1v).1; have rvq1 := (Finset.mem_filter.mp hq1v).2
      have rwq1 := (Finset.mem_filter.mp hq1w).2
      have huJ := (Finset.mem_filter.mp hu).1; have hvJ := (Finset.mem_filter.mp hv).1
      have hwJ := (Finset.mem_sdiff.mp hw).1
      have hnd : [u, p1, w, q1, v].Nodup := nodup5
        (fun h => (hnotI u huJ).1 (h ▸ hp1P)) huw (fun h => (hnotI u huJ).2 (h ▸ hq1Q)) huv
        (fun h => (hnotI w hwJ).1 (h.symm ▸ hp1P)) (hPQ_ne p1 hp1P q1 hq1Q)
        (fun h => (hnotI v hvJ).1 (h.symm ▸ hp1P))
        (fun h => (hnotI w hwJ).2 (h ▸ hq1Q)) hvw.symm
        (fun h => (hnotI v hvJ).2 (h.symm ▸ hq1Q))
      exact hfree col (has_c5_of_nodup u p1 w q1 v hnd rup1 rwp1.symm rwq1 rvq1.symm ruv.symm)
    -- Every z ∈ J is in JP ∪ JQ!
    have hJPJQ : JP ∪ JQ = J := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, JP, JQ]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
             fun hz => (hz_noB_both z hz).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)⟩
    -- Case 1: |W| = 1 (so |X2| = 4, |Y2| = 4 -> X2, Y2 are G-K_4's -> w has ≥ 3 B-edges to both -> B-C_5!)
    by_cases hW1 : W.card = 1
    · have hX4 : X2.card = 4 := by omega
      have hY4 : Y2.card = 4 := by omega
      -- Since X2 ⊆ JP (|JP| ≥ 4) and Y2 ⊆ JQ (|JQ| ≥ 4), X2 and Y2 are BOTH R-indep and B-indep -> G-K_4's!
      have hX2_noR := hR_indep_of_deg3 P X2 hP4 (Finset.filter_subset _ _) (by omega)
        (fun a ha h => (hnotI a h).1 ha) (fun z hz => hJP_R3 z (hX2_sub_JP hz))
      have hY2_noR := hR_indep_of_deg3 Q Y2 hQ4 (Finset.filter_subset _ _) (by omega)
        (fun a ha h => (hnotI a h).2 ha) (fun z hz => hJQ_R3 z (hY2_sub_JQ hz))
      have hX2_G : IsClique G X2 := fun u hu v hv huv =>
        ((hcov3 u v huv).resolve_left (hX2_noR u hu v hv)).resolve_left (hX2_noB u hu v hv)
      have hY2_G : IsClique G Y2 := fun u hu v hv huv =>
        ((hcov3 u v huv).resolve_left (hY2_noR u hu v hv)).resolve_left (hY2_noB u hu v hv)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      have hwJ := (Finset.mem_sdiff.mp hw).1
      have hwNotX : w ∉ X2 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left Y2 h)
      have hwNotY : w ∉ Y2 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right X2 h)
      -- w ∈ JP or w ∈ JQ; in fact w has NO R-edges to X2 (since X2 ⊆ JP and if w ∈ JP, JP is R-indep; if w ∈ JQ, hbridge!)
      -- Wait: hbridge needs u ∈ JP \ {w}, v ∈ JQ \ {w}, so for w ∈ W:
      --   If w ∈ JP: w has 0 R-edges to X2 (since X2 ∪ {w} ⊆ JP is R-indep of size ≥ 5!).
      --   And w has 0 R-edges to Y2: wait, hbridge applies with w' ≠ w, we only have |W|=1!
      --   AHA! Check w ∈ JP -> does w have 0 R-edges to Y2?
      --   WAIT: w ∈ JP has deg_R(w, P) ≥ 3, AND for y ∈ Y2 (y ∈ JQ), deg_R(y, Q) ≥ 3!
      --   Even simpler: w ∈ W has deg_R(w, P) ≥ 2 AND deg_R(w, Q) ≥ 2!
      --   If R.Adj w y (y ∈ Y2): pick h1 ∈ Y2 \ {y} (Y2 has size 4, deg_R(h1, Q) ≥ 3)!
      --   |N_R(y, Q) ∩ N_R(h1, Q)| ≥ 2 and |N_R(w, Q) ∩ N_R(h1, Q)| ≥ 1 -> pick q1 ∈ N_R(w) ∩ N_R(h1),
      --   q2 ∈ (N_R(y) ∩ N_R(h1)) \ {q1} -> w - y - q2 - h1 - q1 - w IS AN R-C_5!!
      --   GENIUS!! That works for BOTH X2 AND Y2 using ONLY deg_R(w, P) ≥ 2 and deg_R(w, Q) ≥ 2!!
      have hw_noR_X : ∀ x ∈ X2, ¬ R.Adj w x := by
        intro x hx rwx
        obtain ⟨h1, hh1, hh1x⟩ := exists_mem_not_eq (by omega : 2 ≤ X2.card) x
        have hxP3 := hJP_R3 x (hX2_sub_JP hx); have hhP3 := hJP_R3 h1 (hX2_sub_JP hh1)
        have hwP2 := (hW_R2 w hw).1
        set I1 := (P.filter (R.Adj w)) ∩ (P.filter (R.Adj h1))
        set I2 := (P.filter (R.Adj x)) ∩ (P.filter (R.Adj h1))
        have hI1 : 1 ≤ I1.card := by
          have hle := inter_card_ge (Finset.filter_subset (R.Adj w) P) (Finset.filter_subset (R.Adj h1) P)
          change (P.filter (R.Adj w)).card + (P.filter (R.Adj h1)).card ≤ I1.card + P.card at hle
          unfold degIn at hwP2 hhP3; omega
        have hI2 : 2 ≤ I2.card := by
          have hle := inter_card_ge (Finset.filter_subset (R.Adj x) P) (Finset.filter_subset (R.Adj h1) P)
          change (P.filter (R.Adj x)).card + (P.filter (R.Adj h1)).card ≤ I2.card + P.card at hle
          unfold degIn at hxP3 hhP3; omega
        obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
        obtain ⟨p2, hp2, hp21⟩ := exists_mem_not_eq hI2 p1
        obtain ⟨hp1w, hp1h⟩ := Finset.mem_inter.mp hp1
        obtain ⟨hp2x, hp2h⟩ := Finset.mem_inter.mp hp2
        have hp1P := (Finset.mem_filter.mp hp1w).1; have rwp1 := (Finset.mem_filter.mp hp1w).2
        have rhp1 := (Finset.mem_filter.mp hp1h).2
        have hp2P := (Finset.mem_filter.mp hp2x).1; have rxp2 := (Finset.mem_filter.mp hp2x).2
        have rhp2 := (Finset.mem_filter.mp hp2h).2
        have hxJ := (Finset.mem_filter.mp hx).1; have hhJ := (Finset.mem_filter.mp hh1).1
        have hnd : [w, x, p2, h1, p1].Nodup := nodup5 rwx.ne
          (fun h => (hnotI w hwJ).1 (h ▸ hp2P)) (fun h => hwNotX (h ▸ hh1))
          (fun h => (hnotI w hwJ).1 (h ▸ hp1P))
          (fun h => (hnotI x hxJ).1 (h ▸ hp2P)) hh1x.symm
          (fun h => (hnotI x hxJ).1 (h ▸ hp1P))
          (fun h => (hnotI h1 hhJ).1 (h.symm ▸ hp2P)) hp21
          (fun h => (hnotI h1 hhJ).1 (h ▸ hp1P))
        exact hfree col (has_c5_of_nodup w x p2 h1 p1 hnd rwx rxp2 rhp2.symm rhp1 rwp1.symm)
      have hw_noR_Y : ∀ y ∈ Y2, ¬ R.Adj w y := by
        intro y hy rwy
        obtain ⟨h1, hh1, hh1y⟩ := exists_mem_not_eq (by omega : 2 ≤ Y2.card) y
        have hyQ3 := hJQ_R3 y (hY2_sub_JQ hy); have hhQ3 := hJQ_R3 h1 (hY2_sub_JQ hh1)
        have hwQ2 := (hW_R2 w hw).2
        set I1 := (Q.filter (R.Adj w)) ∩ (Q.filter (R.Adj h1))
        set I2 := (Q.filter (R.Adj y)) ∩ (Q.filter (R.Adj h1))
        have hI1 : 1 ≤ I1.card := by
          have hle := inter_card_ge (Finset.filter_subset (R.Adj w) Q) (Finset.filter_subset (R.Adj h1) Q)
          change (Q.filter (R.Adj w)).card + (Q.filter (R.Adj h1)).card ≤ I1.card + Q.card at hle
          unfold degIn at hwQ2 hhQ3; omega
        have hI2 : 2 ≤ I2.card := by
          have hle := inter_card_ge (Finset.filter_subset (R.Adj y) Q) (Finset.filter_subset (R.Adj h1) Q)
          change (Q.filter (R.Adj y)).card + (Q.filter (R.Adj h1)).card ≤ I2.card + Q.card at hle
          unfold degIn at hyQ3 hhQ3; omega
        obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
        obtain ⟨q2, hq2, hq21⟩ := exists_mem_not_eq hI2 q1
        obtain ⟨hq1w, hq1h⟩ := Finset.mem_inter.mp hq1
        obtain ⟨hq2y, hq2h⟩ := Finset.mem_inter.mp hq2
        have hq1Q := (Finset.mem_filter.mp hq1w).1; have rwq1 := (Finset.mem_filter.mp hq1w).2
        have rhq1 := (Finset.mem_filter.mp hq1h).2
        have hq2Q := (Finset.mem_filter.mp hq2y).1; have ryq2 := (Finset.mem_filter.mp hq2y).2
        have rhq2 := (Finset.mem_filter.mp hq2h).2
        have hyJ := (Finset.mem_filter.mp hy).1; have hhJ := (Finset.mem_filter.mp hh1).1
        have hnd : [w, y, q2, h1, q1].Nodup := nodup5 rwy.ne
          (fun h => (hnotI w hwJ).2 (h ▸ hq2Q)) (fun h => hwNotY (h ▸ hh1))
          (fun h => (hnotI w hwJ).2 (h ▸ hq1Q))
          (fun h => (hnotI y hyJ).2 (h ▸ hq2Q)) hh1y.symm
          (fun h => (hnotI y hyJ).2 (h ▸ hq1Q))
          (fun h => (hnotI h1 hhJ).2 (h.symm ▸ hq2Q)) hq21
          (fun h => (hnotI h1 hhJ).2 (h ▸ hq1Q))
        exact hfree col (has_c5_of_nodup w y q2 h1 q1 hnd rwy ryq2 rhq2.symm rhq1 rwq1.symm)
      -- Since X2, Y2 are G-K_4's, deg_G(w, X2) ≤ 1 and deg_G(w, Y2) ≤ 1 -> deg_B(w, X2) ≥ 3 and deg_B(w, Y2) ≥ 3!
      have hwGX : degIn G X2 w ≤ 1 := degG_le_one_of_clique4 hG hX4 hX2_G hwNotX
      have hwGY : degIn G Y2 w ≤ 1 := degG_le_one_of_clique4 hG hY4 hY2_G hwNotY
      obtain ⟨x, hxX, bwx⟩ : ∃ x ∈ X2, B.Adj w x := by
        have hpos : 0 < (X2 \ X2.filter (G.Adj w)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hX4]; unfold degIn at hwGX; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxX, hnotG⟩ := Finset.mem_sdiff.mp hx
        have hng : ¬ G.Adj w x := fun hg => hnotG (Finset.mem_filter.mpr ⟨hxX, hg⟩)
        exact ⟨x, hxX, ((hcov3 w x (fun h => hwNotX (h ▸ hxX))).resolve_left (hw_noR_X x hxX)).resolve_right hng⟩
      obtain ⟨y, hyY, bwy⟩ : ∃ y ∈ Y2, B.Adj w y := by
        have hpos : 0 < (Y2 \ Y2.filter (G.Adj w)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hY4]; unfold degIn at hwGY; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyY, hnotG⟩ := Finset.mem_sdiff.mp hy
        have hng : ¬ G.Adj w y := fun hg => hnotG (Finset.mem_filter.mpr ⟨hyY, hg⟩)
        exact ⟨y, hyY, ((hcov3 w y (fun h => hwNotY (h ▸ hyY))).resolve_left (hw_noR_Y y hyY)).resolve_right hng⟩
      -- Pick q1 ∈ N_B(x, Q) \ {t} and p1 ∈ N_B(y, P) \ {s} -> w - x - q1 - p1 - y - w is a B-C_5!
      obtain ⟨s, _, hsP⟩ := hs
      obtain ⟨t, _, htQ⟩ := ht
      have hxB2 := (Finset.mem_filter.mp hxX).2
      have hyB2 := (Finset.mem_filter.mp hyY).2
      obtain ⟨q1, hq1, hq1t⟩ := exists_mem_not_eq (by unfold degIn at hxB2; omega : 2 ≤ (Q.filter (B.Adj x)).card) t
      obtain ⟨p1, hp1, hp1s⟩ := exists_mem_not_eq (by unfold degIn at hyB2; omega : 2 ≤ (P.filter (B.Adj y)).card) s
      obtain ⟨hq1Q, bxq1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hp1P, byp1⟩ := Finset.mem_filter.mp hp1
      have hxJ := (Finset.mem_filter.mp hxX).1; have hyJ := (Finset.mem_filter.mp hyY).1
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hX2Y2_disj hxX (h ▸ hyY)
      have hnd : [w, x, q1, p1, y].Nodup := nodup5 bwx.ne
        (fun h => (hnotI w hwJ).2 (h ▸ hq1Q)) (fun h => (hnotI w hwJ).1 (h ▸ hp1P)) bwy.ne
        (fun h => (hnotI x hxJ).2 (h ▸ hq1Q)) (fun h => (hnotI x hxJ).1 (h ▸ hp1P)) hxy
        (hPQ_ne p1 hp1P q1 hq1Q).symm (fun h => (hnotI y hyJ).2 (h.symm ▸ hq1Q))
        (fun h => (hnotI y hyJ).1 (h.symm ▸ hp1P))
      exact hB (has_c5_of_nodup w x q1 p1 y hnd bwx bxq1
        (hsP p1 hp1P q1 hq1Q hp1s).symm byp1.symm bwy.symm)
    · -- Case 2: |W| ≥ 2! Pick w1 ≠ w2 ∈ W -> EVERY R-edge between JP and JQ is forbidden!
      have hW2 : 2 ≤ W.card := by omega
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := exists_two_of_card_ge_two hW2
      have hnoR_cross : ∀ u ∈ JP, ∀ v ∈ JQ, ¬ R.Adj u v := by
        intro u hu v hv ruv
        -- If w1 ∉ {u, v}, use w1; else if w2 ∉ {u, v}, use w2;
        -- what if {u, v} = {w1, w2}? Then u, v ∈ W!
        by_cases h1 : u ≠ w1 ∧ v ≠ w1
        · exact hbridge w1 hw1 u hu v hv h1.1 h1.2 ruv
        · by_cases h2 : u ≠ w2 ∧ v ≠ w2
          · exact hbridge w2 hw2 u hu v hv h2.1 h2.2 ruv
          · -- {u, v} = {w1, w2}, and both u ∈ JP, v ∈ JQ, AND BOTH u, v ∈ W!
            -- Wait: if |JP| ≥ 3, pick h ∈ JP \ {u, v}: |N_R(u, P) ∩ N_R(h, P)| ≥ 2, |N_R(v, P) ∩ N_R(h, P)| ≥ 1 -> R-C_5!
            -- And |JP| + |JQ| ≥ 9 => max(|JP|, |JQ|) ≥ 5 ≥ 3!
            have hsum_card : 9 ≤ JP.card + JQ.card := by
              have := Finset.card_union_le JP JQ; rw [hJPJQ, hJ9] at this; exact this
            have hvP2 : 2 ≤ degIn R P v := by
              have hvW : v ∈ W := by
                by_cases hvw1 : v = w1
                · exact hvw1 ▸ hw1
                · by_cases hvw2 : v = w2
                  · exact hvw2 ▸ hw2
                  · exfalso
                    have huw1 : u = w1 := by by_contra h; exact h1 ⟨h, hvw1⟩
                    have huw2 : u = w2 := by by_contra h; exact h2 ⟨h, hvw2⟩
                    exact hw12 (huw1.symm.trans huw2)
              exact (hW_R2 v hvW).1
            have huQ2 : 2 ≤ degIn R Q u := by
              have huW : u ∈ W := by
                by_cases huw1 : u = w1
                · exact huw1 ▸ hw1
                · by_cases huw2 : u = w2
                  · exact huw2 ▸ hw2
                  · exfalso
                    have hvw1 : v = w1 := by by_contra h; exact h1 ⟨huw1, h⟩
                    have hvw2 : v = w2 := by by_contra h; exact h2 ⟨huw2, h⟩
                    exact hw12 (hvw1.symm.trans hvw2)
              exact (hW_R2 u huW).2
            by_cases hJP3 : 3 ≤ JP.card
            · obtain ⟨h, hh, hhu, hhv⟩ := exists_mem_not_two hJP3 u v
              have huP3 := hJP_R3 u hu; have hhP3 := hJP_R3 h hh
              set I1 := (P.filter (R.Adj v)) ∩ (P.filter (R.Adj h))
              set I2 := (P.filter (R.Adj u)) ∩ (P.filter (R.Adj h))
              have hI1 : 1 ≤ I1.card := by
                have hle := inter_card_ge (Finset.filter_subset (R.Adj v) P) (Finset.filter_subset (R.Adj h) P)
                change (P.filter (R.Adj v)).card + (P.filter (R.Adj h)).card ≤ I1.card + P.card at hle
                unfold degIn at hvP2 hhP3; omega
              have hI2 : 2 ≤ I2.card := by
                have hle := inter_card_ge (Finset.filter_subset (R.Adj u) P) (Finset.filter_subset (R.Adj h) P)
                change (P.filter (R.Adj u)).card + (P.filter (R.Adj h)).card ≤ I2.card + P.card at hle
                unfold degIn at huP3 hhP3; omega
              obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
              obtain ⟨p2, hp2, hp21⟩ := exists_mem_not_eq hI2 p1
              obtain ⟨hp1v, hp1h⟩ := Finset.mem_inter.mp hp1
              obtain ⟨hp2u, hp2h⟩ := Finset.mem_inter.mp hp2
              have hp1P := (Finset.mem_filter.mp hp1v).1; have rvp1 := (Finset.mem_filter.mp hp1v).2
              have rhp1 := (Finset.mem_filter.mp hp1h).2
              have hp2P := (Finset.mem_filter.mp hp2u).1; have rup2 := (Finset.mem_filter.mp hp2u).2
              have rhp2 := (Finset.mem_filter.mp hp2h).2
              have huJ := (Finset.mem_filter.mp hu).1; have hvJ := (Finset.mem_filter.mp hv).1
              have hhJ := (Finset.mem_filter.mp hh).1
              have hnd : [v, u, p2, h, p1].Nodup := nodup5 ruv.ne.symm
                (fun heq => (hnotI v hvJ).1 (heq ▸ hp2P)) hhv.symm
                (fun heq => (hnotI v hvJ).1 (heq ▸ hp1P))
                (fun heq => (hnotI u huJ).1 (heq ▸ hp2P)) hhu.symm
                (fun heq => (hnotI u huJ).1 (heq ▸ hp1P))
                (fun heq => (hnotI h hhJ).1 (heq.symm ▸ hp2P)) hp21
                (fun heq => (hnotI h hhJ).1 (heq ▸ hp1P))
              exact hfree col (has_c5_of_nodup v u p2 h p1 hnd ruv.symm rup2 rhp2.symm rhp1 rvp1.symm)
            · have hJQ3 : 3 ≤ JQ.card := by omega
              obtain ⟨h, hh, hhu, hhv⟩ := exists_mem_not_two hJQ3 u v
              have hvQ3 := hJQ_R3 v hv; have hhQ3 := hJQ_R3 h hh
              set I1 := (Q.filter (R.Adj u)) ∩ (Q.filter (R.Adj h))
              set I2 := (Q.filter (R.Adj v)) ∩ (Q.filter (R.Adj h))
              have hI1 : 1 ≤ I1.card := by
                have hle := inter_card_ge (Finset.filter_subset (R.Adj u) Q) (Finset.filter_subset (R.Adj h) Q)
                change (Q.filter (R.Adj u)).card + (Q.filter (R.Adj h)).card ≤ I1.card + Q.card at hle
                unfold degIn at huQ2 hhQ3; omega
              have hI2 : 2 ≤ I2.card := by
                have hle := inter_card_ge (Finset.filter_subset (R.Adj v) Q) (Finset.filter_subset (R.Adj h) Q)
                change (Q.filter (R.Adj v)).card + (Q.filter (R.Adj h)).card ≤ I2.card + Q.card at hle
                unfold degIn at hvQ3 hhQ3; omega
              obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
              obtain ⟨q2, hq2, hq21⟩ := exists_mem_not_eq hI2 q1
              obtain ⟨hq1u, hq1h⟩ := Finset.mem_inter.mp hq1
              obtain ⟨hq2v, hq2h⟩ := Finset.mem_inter.mp hq2
              have hq1Q := (Finset.mem_filter.mp hq1u).1; have ruq1 := (Finset.mem_filter.mp hq1u).2
              have rhq1 := (Finset.mem_filter.mp hq1h).2
              have hq2Q := (Finset.mem_filter.mp hq2v).1; have rvq2 := (Finset.mem_filter.mp hq2v).2
              have rhq2 := (Finset.mem_filter.mp hq2h).2
              have huJ := (Finset.mem_filter.mp hu).1; have hvJ := (Finset.mem_filter.mp hv).1
              have hhJ := (Finset.mem_filter.mp hh).1
              have hnd : [u, v, q2, h, q1].Nodup := nodup5 ruv.ne
                (fun heq => (hnotI u huJ).2 (heq ▸ hq2Q)) hhu.symm
                (fun heq => (hnotI u huJ).2 (heq ▸ hq1Q))
                (fun heq => (hnotI v hvJ).2 (heq ▸ hq2Q)) hhv.symm
                (fun heq => (hnotI v hvJ).2 (heq ▸ hq1Q))
                (fun heq => (hnotI h hhJ).2 (heq.symm ▸ hq2Q)) hq21
                (fun heq => (hnotI h hhJ).2 (heq ▸ hq1Q))
              exact hfree col (has_c5_of_nodup u v q2 h q1 hnd ruv rvq2 rhq2.symm rhq1 ruq1.symm)
      -- Now: EVERY R-edge in J must lie EITHER inside JP (impossible if |JP| ≥ 3!) OR inside JQ (impossible if |JQ| ≥ 3!)!
      -- Since |JP| + |JQ| ≥ 9, at most ONE of JP, JQ has size ≤ 2, so e_R(J) ≤ C(2, 2) = 1 < 3 -> contradicts k9_minus_le2_edges_ramsey!
      have h3 : 3 ≤ edgeCount R J := k9_minus_le2_edges_ramsey c hcol hfree col J hJ9
      have hsum_card : 9 ≤ JP.card + JQ.card := by
        have := Finset.card_union_le JP JQ; rw [hJPJQ, hJ9] at this; exact this
      by_cases hboth3 : 3 ≤ JP.card ∧ 3 ≤ JQ.card
      · have hJP_noR := hR_indep_of_deg3 P JP hP4 (Finset.filter_subset _ _) hboth3.1
          (fun a ha h => (hnotI a h).1 ha) hJP_R3
        have hJQ_noR := hR_indep_of_deg3 Q JQ hQ4 (Finset.filter_subset _ _) hboth3.2
          (fun a ha h => (hnotI a h).2 ha) hJQ_R3
        have hJ_noR : ∀ u ∈ J, ∀ v ∈ J, ¬ R.Adj u v := by
          intro u hu v hv ruv
          rw [← hJPJQ] at hu hv
          rcases Finset.mem_union.mp hu with huP | huQ <;> rcases Finset.mem_union.mp hv with hvP | hvQ
          · exact hJP_noR u huP v hvP ruv
          · exact hnoR_cross u huP v hvQ ruv
          · exact hnoR_cross v hvP u huQ ruv.symm
          · exact hJQ_noR u huQ v hvQ ruv
        have h0 := edgeCount_indep_eq_zero R hJ_noR
        omega
      · by_cases hJP3 : 3 ≤ JP.card
        · have hJQ_le2 : JQ.card ≤ 2 := by omega
          have hJP_noR := hR_indep_of_deg3 P JP hP4 (Finset.filter_subset _ _) hJP3
            (fun a ha h => (hnotI a h).1 ha) hJP_R3
          -- Every R-edge in J must have BOTH endpoints in JQ (since no R-edge inside JP or between JP and JQ)!
          have hsub : (J ×ˢ J).filter (fun p => R.Adj p.1 p.2) ⊆ (JQ ×ˢ JQ).filter (fun p => R.Adj p.1 p.2) := by
            intro ⟨u, v⟩ hp
            obtain ⟨huv, ruv⟩ := Finset.mem_filter.mp hp
            obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
            rw [← hJPJQ] at hu hv
            rcases Finset.mem_union.mp hu with huP | huQ
            · rcases Finset.mem_union.mp hv with hvP | hvQ
              · exact absurd ruv (hJP_noR u huP v hvP)
              · exact absurd ruv (hnoR_cross u huP v hvQ)
            · rcases Finset.mem_union.mp hv with hvP | hvQ
              · exact absurd ruv.symm (hnoR_cross v hvP u huQ)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huQ, hvQ⟩, ruv⟩
          have hord_le : orderedEdgesIn R J ≤ orderedEdgesIn R JQ := Finset.card_le_card hsub
          have hJQ_e := edgeCount_le_choose2 R JQ
          have h1 := two_mul_edgeCount R J; have h2 := two_mul_edgeCount R JQ
          have hchoose : JQ.card * (JQ.card - 1) ≤ 2 := by
            have hcases : JQ.card = 0 ∨ JQ.card = 1 ∨ JQ.card = 2 := by omega
            rcases hcases with h | h | h <;> rw [h] <;> decide
          omega
        · have hJQ3 : 3 ≤ JQ.card := by omega
          have hJP_le2 : JP.card ≤ 2 := by omega
          have hJQ_noR := hR_indep_of_deg3 Q JQ hQ4 (Finset.filter_subset _ _) hJQ3
            (fun a ha h => (hnotI a h).2 ha) hJQ_R3
          have hsub : (J ×ˢ J).filter (fun p => R.Adj p.1 p.2) ⊆ (JP ×ˢ JP).filter (fun p => R.Adj p.1 p.2) := by
            intro ⟨u, v⟩ hp
            obtain ⟨huv, ruv⟩ := Finset.mem_filter.mp hp
            obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
            rw [← hJPJQ] at hu hv
            rcases Finset.mem_union.mp hu with huP | huQ
            · rcases Finset.mem_union.mp hv with hvP | hvQ
              · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huP, hvP⟩, ruv⟩
              · exact absurd ruv (hnoR_cross u huP v hvQ)
            · rcases Finset.mem_union.mp hv with hvP | hvQ
              · exact absurd ruv.symm (hnoR_cross v hvP u huQ)
              · exact absurd ruv (hJQ_noR u huQ v hvQ)
          have hord_le : orderedEdgesIn R J ≤ orderedEdgesIn R JP := Finset.card_le_card hsub
          have hJP_e := edgeCount_le_choose2 R JP
          have h1 := two_mul_edgeCount R J; have h2 := two_mul_edgeCount R JP
          have hchoose : JP.card * (JP.card - 1) ≤ 2 := by
            have hcases : JP.card = 0 ∨ JP.card = 1 ∨ JP.card = 2 := by omega
            rcases hcases with h | h | h <;> rw [h] <;> decide
          omega
  -- Apply two_color_k8_structure on I with (c c1, c c2)!
  have hcovI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (c c1).Adj u v ∨ (c c2).Adj u v := by
    intro u hu v hv hne
    obtain ⟨i, hi⟩ := hcovAll u v hne
    rcases htri i with rfl | rfl | rfl
    · exact absurd hi (hind u hu v hv)
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨isG, P, Q, hd, hun, hP4, hQ4, hstr⟩ :=
    two_color_k8_structure (c c1) (c c2) I hI8 hcovI
      (fun u _ v _ => hdisjAll c1 c2 h12 u v) (hfree c1) (hfree c2)
  cases isG
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstr
    obtain ⟨hPB, hQB, _, _, hs, ht⟩ := hstr
    exact hkill (c c2) (c c1)
      (fun u v hne => by
        obtain ⟨i, hi⟩ := hcovAll u v hne
        rcases htri i with rfl | rfl | rfl
        · exact Or.inl hi
        · exact Or.inr (Or.inr hi)
        · exact Or.inr (Or.inl hi))
      (fun u v => hdisjAll col c2 h02 u v)
      (fun u v => hdisjAll col c1 h01 u v)
      (fun u v ⟨h2, h1⟩ => hdisjAll c1 c2 h12 u v ⟨h1, h2⟩)
      (hfree c2) (hfree c1) P Q hd hun hP4 hQ4 hPB hQB hs ht
  · simp only [↓reduceIte] at hstr
    obtain ⟨hPG, hQG, _, _, hs, ht⟩ := hstr
    exact hkill (c c1) (c c2)
      (fun u v hne => by
        obtain ⟨i, hi⟩ := hcovAll u v hne
        rcases htri i with rfl | rfl | rfl
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi))
      (fun u v => hdisjAll col c1 h01 u v)
      (fun u v => hdisjAll col c2 h02 u v)
      (fun u v => hdisjAll c1 c2 h12 u v)
      (hfree c1) (hfree c2) P Q hd hun hP4 hQ4 hPG hQG hs ht

end R3OddSmall
