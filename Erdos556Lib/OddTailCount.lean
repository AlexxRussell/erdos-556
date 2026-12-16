module

public import Erdos556Lib.OddTailEnomoto

@[expose] public section

/-!
# OddTailCount — Hereditary Predicates, `Qcap`/`diagSum` Counting, & Shortest Odd Cycles

Self-contained Part IV §§4.2–4.3 & §4.5 foundation:
1. `IsSeed`, `SeedFree`, `AlphaLe`, `Good`, `Good.mono`, `disconnected_split`,
   `min_deg_ge_three_of_threeOn`, `not_threeOn_cut2`.
2. `Qcap`, `diagSum`, `sum_Qcap_two_eq_diagSum`, `card_le_Qcap`,
   `card_le_Qcap_of_forbid_dist`, `card_le_Qcap_tf`, `Qcap_mul_le`.
3. `cyc_of_two_paths`, `has_odd_cycle_or_bipartite`, `exists_shortest_odd_cycle`,
   `shortest_odd_cycle_induced`, `shortest_odd_cycle_ext_deg`, `odd_girth_deg_bound`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

/-! ## 1. Hereditary Predicates & Connectivity Helpers -/

section Predicates
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma sliceFwd_subset {P : List V} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
    {x : V} (hx : x ∈ Kopylov.sliceFwd P a b) : x ∈ P := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [Kopylov.sliceFwd_length hab hb] at hk
  rw [Kopylov.sliceFwd_getElem hab hb]
  exact List.getElem_mem (by omega)

lemma getLast_tail_eq {α : Type} (L : List α) (hL : L ≠ []) (ht : L.tail ≠ []) :
    L.tail.getLast ht = L.getLast hL := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t => exact (List.getLast_cons ht).symm

/-- A **seed** inside `S` (§4.2): disjoint independent sets `A, B ⊆ S` with `|A ∪ B| ≥ 4k`
such that every distinct pair `u ≠ v ∈ A ∪ B` is joined inside `A ∪ B` by a simple path
of every applicable length `ℓ ∈ [2k - 6, 2k - 1]` (even on same side, odd across sides). -/
def IsSeed (G : SimpleGraph V) (S : Finset V) (k : ℕ) (A B : Finset V) : Prop :=
  A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ Ind G A ∧ Ind G B ∧ 4 * k ≤ (A ∪ B).card ∧
  ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u ≠ v →
    ∀ ℓ, 2 * k - 6 ≤ ℓ → ℓ ≤ 2 * k - 1 →
      (((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) → ℓ % 2 = 0 → HasPathIn G (A ∪ B) u v ℓ) ∧
      (((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) → ℓ % 2 = 1 → HasPathIn G (A ∪ B) u v ℓ)

def SeedFree (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ A B, ¬ IsSeed G S k A B

def AlphaLe (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∀ I : Finset V, I ⊆ S → Ind G I → I.card ≤ m

/-- Hereditary triple of §4.2: `C_{2k+1}`-free, `α(G[S]) ≤ 3k`, and seed-free. -/
def Good (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ¬ HasC G S (2 * k + 1) ∧ AlphaLe G S (3 * k) ∧ SeedFree G S k

lemma HasPathIn.mono {S T : Finset V} {u v : V} {ℓ : ℕ}
    (h : HasPathIn G S u v ℓ) (hST : S ⊆ T) : HasPathIn G T u v ℓ := by
  obtain ⟨L, hp, hsub, hlen, hne, hhd, htl⟩ := h
  exact ⟨L, hp, fun x hx => hST (hsub x hx), hlen, hne, hhd, htl⟩

lemma HasPathIn.symm {S : Finset V} {u v : V} {ℓ : ℕ}
    (h : HasPathIn G S u v ℓ) : HasPathIn G S v u ℓ := by
  obtain ⟨L, hp, hsub, hlen, hne, hhd, htl⟩ := h
  have hrev_ne : L.reverse ≠ [] := by simp [hne]
  refine ⟨L.reverse, Kopylov.isSimplePath_reverse hp, fun x hx => hsub x (List.mem_reverse.mp hx),
    by simpa using hlen, hrev_ne, by rw [List.head_reverse]; exact htl,
    by rw [List.getLast_reverse]; exact hhd⟩

lemma Good.mono {T S : Finset V} {k : ℕ} (hG : Good G S k) (hTS : T ⊆ S) : Good G T k := by
  refine ⟨fun hc => hG.1 (hc.mono hTS), fun I hIT hI => hG.2.1 I (hIT.trans hTS) hI, ?_⟩
  rintro A B ⟨hAT, hBT, hdisj, hA, hB, hcard, hpaths⟩
  exact hG.2.2 A B ⟨hAT.trans hTS, hBT.trans hTS, hdisj, hA, hB, hcard, hpaths⟩

/-- Disconnected `S` splits into two nonempty disjoint parts with no crossing edges,
the smaller having size `≤ S.card / 2`. -/
lemma disconnected_split {S : Finset V} (_hcard : 2 ≤ S.card) (hnc : ¬ ConnOn G S) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧
      1 ≤ A.card ∧ A.card ≤ S.card / 2 ∧ edges G S = edges G A + edges G B := by
  have hnot : ∃ u ∈ S, ∃ v ∈ S, ¬ ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
    by_contra! hh; exact hnc (connOn_iff.mpr hh)
  obtain ⟨u, hu, v, hv, hno⟩ := hnot
  let H : SimpleGraph S := G.comap Subtype.val
  have hnoH : ¬ ∃ L : List S, IsSimplePath H L ∧ (∀ _ ∈ L, True) ∧
      ∃ e : L ≠ [], L.head e = ⟨u, hu⟩ ∧ L.getLast e = ⟨v, hv⟩ := by
    rintro ⟨L, hLp, _, hne, hhd, htl⟩
    have hL' : L.map Subtype.val ≠ [] :=
      List.ne_nil_of_length_pos (by simp [List.length_pos_iff.mpr hne])
    apply hno
    refine ⟨L.map Subtype.val, ⟨hLp.1.map Subtype.val_injective, ?_⟩, ?_, hL',
      by rw [List.head_map, hhd], by rw [List.getLast_map, htl]⟩
    · rw [Kopylov.isChain_iff_get]
      intro i hi; rw [List.length_map] at hi; simp only [List.getElem_map]
      exact (Kopylov.isChain_iff_get L).mp hLp.2 i hi
    · intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.prop
  obtain ⟨T, hvT, huT, _, hcl⟩ := reach_avoid H (fun _ => True) ⟨v, hv⟩ ⟨u, hu⟩ trivial hnoH
  let A0 := T.image Subtype.val
  let B0 := S \ A0
  have hA0sub : A0 ⊆ S := image_subset_iff.mpr fun y _ => y.prop
  have hA0ne : 1 ≤ A0.card := card_pos.mpr ⟨v, mem_image_of_mem _ hvT⟩
  have huB0 : u ∈ B0 := mem_sdiff.mpr ⟨hu, by simp [A0, huT]⟩
  have hB0ne : 1 ≤ B0.card := card_pos.mpr ⟨u, huB0⟩
  have hAB0 : A0 ∪ B0 = S := union_sdiff_of_subset hA0sub
  have hdisj0 : Disjoint A0 B0 := disjoint_sdiff
  have hno_cross : ∀ a ∈ A0, ∀ b ∈ B0, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨a', ha'T, rfl⟩ := mem_image.mp ha
    have hbS : b ∈ S := (mem_sdiff.mp hb).1
    have hbT : (⟨b, hbS⟩ : S) ∈ T := hcl a' ha'T ⟨b, hbS⟩ hab trivial
    exact (mem_sdiff.mp hb).2 (mem_image_of_mem _ hbT)
  have hedges0 : edges G S = edges G A0 + edges G B0 := by
    rw [← hAB0, split_edges G hdisj0, cut_zero G hno_cross, add_zero]
  have hsum : A0.card + B0.card = S.card := by
    rw [← card_union_of_disjoint hdisj0, hAB0]
  by_cases hle : A0.card ≤ S.card / 2
  · exact ⟨A0, B0, hA0sub, sdiff_subset, hdisj0, hAB0, hA0ne, hle, hedges0⟩
  · exact ⟨B0, A0, sdiff_subset, hA0sub, hdisj0.symm, by rw [union_comm, hAB0],
      hB0ne, by omega, by omega⟩

/-- Every vertex of a 3-connected graph on `≥ 5` vertices has degree at least 3. -/
lemma min_deg_ge_three_of_threeOn {S : Finset V} (hcard : 5 ≤ S.card) (h3 : ThreeOn G S) :
    ∀ v ∈ S, 3 ≤ deg G S v := by
  intro v hv
  by_contra hlt
  push Not at hlt
  let Nv := S.filter (G.Adj v)
  have hNv_le : Nv.card ≤ 2 := by change deg G S v ≤ 2; omega
  have hNv_sub : Nv ⊆ S := filter_subset _ _
  have hv_notN : v ∉ Nv := fun hm => (mem_filter.mp hm).2.ne rfl
  -- Pick `w ∈ S \ insert v Nv` (exists since `|S| ≥ 5` and `|insert v Nv| ≤ 3`)!
  have hrem_pos : 0 < (S \ insert v Nv).card := by
    have h1 := card_sdiff_add_card_eq_card (insert_subset hv hNv_sub)
    have h2 : (insert v Nv).card ≤ 3 := by rw [card_insert_of_notMem hv_notN]; omega
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hrem_pos
  obtain ⟨hwS, hw_not⟩ := mem_sdiff.mp hw
  have hwv : w ≠ v := fun e => hw_not (e ▸ mem_insert_self v Nv)
  have hw_notN : w ∉ Nv := fun hm => hw_not (mem_insert_of_mem hm)
  -- Pick `x, y ∈ S \ {v, w}` covering `Nv` (since `|Nv| ≤ 2` and `|S \ {v, w}| ≥ 3`)!
  have hex_xy : ∃ x ∈ S, ∃ y ∈ S, x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w ∧ ∀ z ∈ Nv, z = x ∨ z = y := by
    have hrest : 0 < (S \ ({v, w} : Finset V)).card := by
      have h1 := card_sdiff_add_card_eq_card (insert_subset hv (singleton_subset_iff.mpr hwS))
      have h2 : ({v, w} : Finset V).card ≤ 2 := card_le_two
      omega
    obtain ⟨d0, hd0⟩ := card_pos.mp hrest
    obtain ⟨hd0S, hd0not⟩ := mem_sdiff.mp hd0
    simp only [mem_insert, mem_singleton, not_or] at hd0not
    by_cases h0 : Nv.card = 0
    · exact ⟨d0, hd0S, d0, hd0S, hd0not.1, hd0not.2, hd0not.1, hd0not.2,
        fun z hz => by rw [card_eq_zero.mp h0] at hz; exact absurd hz (notMem_empty z)⟩
    · by_cases h1 : Nv.card = 1
      · obtain ⟨a, haeq⟩ := card_eq_one.mp h1
        have haN : a ∈ Nv := haeq ▸ mem_singleton_self a
        exact ⟨a, hNv_sub haN, d0, hd0S, fun e => hv_notN (e ▸ haN), fun e => hw_notN (e ▸ haN),
          hd0not.1, hd0not.2, fun z hz => .inl (mem_singleton.mp (haeq ▸ hz))⟩
      · have h2 : Nv.card = 2 := by omega
        obtain ⟨a, b, _, habeq⟩ := card_eq_two.mp h2
        have haN : a ∈ Nv := habeq ▸ mem_insert_self a {b}
        have hbN : b ∈ Nv := habeq ▸ mem_insert_of_mem (mem_singleton_self b)
        exact ⟨a, hNv_sub haN, b, hNv_sub hbN, fun e => hv_notN (e ▸ haN), fun e => hw_notN (e ▸ haN),
          fun e => hv_notN (e ▸ hbN), fun e => hw_notN (e ▸ hbN), fun z hz => by
            rw [habeq, mem_insert, mem_singleton] at hz; exact hz⟩
  obtain ⟨x, hxS, y, hyS, hxv, hxw, hyv, hyw, hcov⟩ := hex_xy
  obtain ⟨L, hLp, hxL, hyL, hne, hhd, htl⟩ :=
    h3.2 ⟨x, hxS⟩ ⟨y, hyS⟩ ⟨v, hv⟩ ⟨w, hwS⟩
      (fun e => hxv (congrArg Subtype.val e).symm)
      (fun e => hyv (congrArg Subtype.val e).symm)
      (fun e => hxw (congrArg Subtype.val e).symm)
      (fun e => hyw (congrArg Subtype.val e).symm)
  -- `L` has length ≥ 2 (since `v ≠ w`), so `L[1]` is a neighbor of `v` in `S`, hence `∈ Nv`, hence `x` or `y`!
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt2
    have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hne; omega
    have heq : L.head hne = L.getLast hne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    exact hwv (congrArg Subtype.val (htl.symm.trans (heq.symm.trans hhd)))
  have hadj01 := (Kopylov.isChain_iff_get L).mp hLp.2 0 (by omega)
  have h0 : L[0]'(by omega) = ⟨v, hv⟩ := by rw [← List.head_eq_getElem_zero hne]; exact hhd
  rw [h0] at hadj01
  have h1N : (L[1]'(by omega)).val ∈ Nv := mem_filter.mpr ⟨(L[1]'(by omega)).prop, hadj01⟩
  rcases hcov _ h1N with h1x | h1y
  · exact hxL (by
      have heq : L[1]'(by omega) = ⟨x, hxS⟩ := Subtype.ext h1x
      rw [← heq]; exact List.getElem_mem (by omega))
  · exact hyL (by
      have heq : L[1]'(by omega) = ⟨y, hyS⟩ := Subtype.ext h1y
      rw [← heq]; exact List.getElem_mem (by omega))

/-- Lifting `reach_cut2` to `Finset V`: a non-3-connected subset `S` (`|S| ≥ 4`) splits as
`K ∪ A ∪ B` (pairwise disjoint) with `|K| ≤ 2`, `A, B` nonempty, and no `A–B` edges. -/
lemma not_threeOn_cut2 {S : Finset V} (hcard : 4 ≤ S.card) (hn3 : ¬ ThreeOn G S) :
    ∃ K A B : Finset V, K ⊆ S ∧ A ⊆ S ∧ B ⊆ S ∧ K.card ≤ 2 ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint K A ∧ Disjoint K B ∧ Disjoint A B ∧ K ∪ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨A', K', hA'ne, hK'le, hdisj', hlt', hsep'⟩ :=
    reach_cut2 H (by rw [Fintype.card_coe]; omega) hn3
  let K := K'.image Subtype.val
  let A := A'.image Subtype.val
  let B := S \ (K ∪ A)
  have hKsub : K ⊆ S := image_subset_iff.mpr fun y _ => y.prop
  have hAsub : A ⊆ S := image_subset_iff.mpr fun y _ => y.prop
  have hBsub : B ⊆ S := sdiff_subset
  have hKcard : K.card ≤ 2 := by rw [card_image_of_injective _ Subtype.val_injective]; exact hK'le
  have hAne : A.Nonempty := hA'ne.image Subtype.val
  have hdisjKA : Disjoint K A := by
    rw [Finset.disjoint_left]; intro x hxK hxA
    obtain ⟨a, haK', rfl⟩ := mem_image.mp hxK
    obtain ⟨b, hbA', hba⟩ := mem_image.mp hxA
    exact Finset.disjoint_left.mp hdisj' (Subtype.ext hba ▸ hbA') haK'
  have hKAcard : (K ∪ A).card < S.card := by
    rw [card_union_of_disjoint hdisjKA, card_image_of_injective _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective]
    have h1 : (A' ∪ K').card = A'.card + K'.card := card_union_of_disjoint hdisj'
    rw [Fintype.card_coe] at hlt'; omega
  have hBne : B.Nonempty := by
    apply card_pos.mp
    have h1 := card_sdiff_add_card_eq_card (union_subset hKsub hAsub)
    change B.card + (K ∪ A).card = S.card at h1
    omega
  have hdisj_union : Disjoint (K ∪ A) B := disjoint_sdiff
  have hdisjKB : Disjoint K B := hdisj_union.mono_left subset_union_left
  have hdisjAB : Disjoint A B := hdisj_union.mono_left subset_union_right
  have hunion : K ∪ A ∪ B = S := union_sdiff_of_subset (union_subset hKsub hAsub)
  refine ⟨K, A, B, hKsub, hAsub, hBsub, hKcard, hAne, hBne, hdisjKA, hdisjKB, hdisjAB, hunion, ?_⟩
  intro a ha b hb hab
  obtain ⟨a', ha'A', rfl⟩ := mem_image.mp ha
  have hbS : b ∈ S := hBsub hb
  rcases hsep' a' ha'A' ⟨b, hbS⟩ hab with hbA' | hbK'
  · exact (mem_sdiff.mp hb).2 (mem_union_right _ (mem_image_of_mem _ hbA'))
  · exact (mem_sdiff.mp hb).2 (mem_union_left _ (mem_image_of_mem _ hbK'))

end Predicates

/-! ## 2. `Qcap`, `diagSum`, and Forbidden-Distance Counting (§4.5) -/

/-- `Qcap v L c = c * (v / L) + min c (v % L)`: max size of a subset of `range v`
with at most `c` elements in every `L` consecutive indices. -/
def Qcap (v L c : ℕ) : ℕ :=
  if L = 0 then v else c * (v / L) + min c (v % L)

/-- Closed-form sum `∑ i ∈ range M, Qcap (i + 1) w 2` (paper §4.5, line 372). -/
def diagSum (M w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    let A := M / w
    let B := M % w
    w * A * (A - 1) + A * (2 * w - 1) + 2 * A * B + (if B = 0 then 0 else 2 * B - 1)

lemma Qcap_le_self {v L c : ℕ} (hc : c ≤ L) : Qcap v L c ≤ v := by
  unfold Qcap
  split_ifs with hL
  · exact le_rfl
  · have hdiv := Nat.div_add_mod v L
    have h1 : c * (v / L) ≤ L * (v / L) := Nat.mul_le_mul_right _ hc
    have h2 : min c (v % L) ≤ v % L := Nat.min_le_right _ _
    omega

lemma Qcap_mul_le (v L c : ℕ) : Qcap v L c * L ≤ c * v + c * L := by
  unfold Qcap
  split_ifs with hL
  · subst hL; simp
  · have hdiv : L * (v / L) + v % L = v := Nat.div_add_mod v L
    have h1 : min c (v % L) * L ≤ c * L := Nat.mul_le_mul_right L (Nat.min_le_left _ _)
    have h2 : c * (v / L) * L = c * (L * (v / L)) := by ring
    have h3 : c * (L * (v / L)) ≤ c * v := Nat.mul_le_mul_left c (by omega)
    nlinarith

lemma Qcap_step {v L c : ℕ} (hL : 0 < L) (hv : L ≤ v) :
    Qcap v L c = Qcap (v - L) L c + c := by
  unfold Qcap
  have hLne : L ≠ 0 := by omega
  simp only [hLne, ↓reduceIte]
  have hdiv : v / L = (v - L) / L + 1 := by
    have := Nat.div_eq_sub_div hL hv; omega
  have hmod : v % L = (v - L) % L := by
    rw [Nat.mod_eq_sub_mod hv]
  rw [hdiv, hmod, Nat.mul_add, Nat.mul_one]
  omega

/-- Exact closed form for `∑ i ∈ range M, Qcap (i + 1) w 2` (`w ≥ 2`). -/
lemma sum_Qcap_two_eq_diagSum (M : ℕ) {w : ℕ} (hw : 2 ≤ w) :
    ∑ i ∈ range M, Qcap (i + 1) w 2 = diagSum M w := by
  induction M with
  | zero => simp [diagSum, show w ≠ 0 by omega]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold diagSum Qcap
    have hw0 : w ≠ 0 := by omega
    simp only [hw0, ↓reduceIte]
    set A := m / w
    set B := m % w
    have hB_lt : B < w := Nat.mod_lt m (by omega)
    have hm_eq : m = w * A + B := (Nat.div_add_mod m w).symm
    by_cases hBmax : B + 1 = w
    · -- Carry: `m + 1 = w * (A + 1) + 0`!
      have hm1 : m + 1 = w * (A + 1) := by nlinarith
      have hdiv1 : (m + 1) / w = A + 1 := by rw [hm1, Nat.mul_div_right _ (by omega)]
      have hmod1 : (m + 1) % w = 0 := by rw [hm1, Nat.mul_mod_right]
      rw [hdiv1, hmod1]
      have hBne : B ≠ 0 := by omega
      simp only [hBne, ↓reduceIte]
      have hmin0 : min 2 0 = 0 := rfl
      rw [hmin0]
      change (w * A * (A - 1) + A * (2 * w - 1) + 2 * A * B + (2 * B - 1)) + (2 * (A + 1) + 0) =
        w * (A + 1) * (A + 1 - 1) + (A + 1) * (2 * w - 1) + 2 * (A + 1) * 0 + 0
      cases A with
      | zero => simp; omega
      | succ A' =>
        simp only [Nat.add_sub_cancel]
        have h1 : 1 ≤ 2 * w := by omega
        have h2 : 1 ≤ 2 * B := by omega
        zify [h1, h2]
        nlinarith
    · -- No carry: `(m + 1) / w = A`, `(m + 1) % w = B + 1`!
      have hB1_lt : B + 1 < w := by omega
      have hdiv1 : (m + 1) / w = A := by
        have : m + 1 = (B + 1) + w * A := by omega
        rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hB1_lt, zero_add]
      have hmod1 : (m + 1) % w = B + 1 := by
        have : m + 1 = (B + 1) + w * A := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1_lt]
      rw [hdiv1, hmod1]
      have hB1ne : B + 1 ≠ 0 := by omega
      simp only [hB1ne, ↓reduceIte]
      by_cases hB0 : B = 0
      · simp only [hB0, ↓reduceIte, zero_add, Nat.mul_zero, add_zero]
        have : min 2 1 = 1 := rfl
        rw [this]
        change w * A * (A - 1) + A * (2 * w - 1) + (2 * A + 1) =
          w * A * (A - 1) + A * (2 * w - 1) + 2 * A * 1 + 1
        omega
      · simp only [hB0, ↓reduceIte]
        have hmin2 : min 2 (B + 1) = 2 := by omega
        rw [hmin2]
        change (w * A * (A - 1) + A * (2 * w - 1) + 2 * A * B + (2 * B - 1)) + (2 * A + 2) =
          w * A * (A - 1) + A * (2 * w - 1) + 2 * A * (B + 1) + (2 * (B + 1) - 1)
        have : 2 * A * (B + 1) = 2 * A * B + 2 * A := by ring
        omega

/-- Core window-packing lemma: if `A ⊆ range v` has `≤ c` elements in every `L`-window,
then `A.card ≤ Qcap v L c`. -/
lemma card_le_Qcap {v L c : ℕ} (hL : 0 < L) {A : Finset ℕ} (hsub : A ⊆ range v)
    (hwin : ∀ a : ℕ, (A ∩ Ico a (a + L)).card ≤ c) :
    A.card ≤ Qcap v L c := by
  induction v using Nat.strong_induction_on generalizing A with
  | ind v ih =>
    by_cases hv : v < L
    · unfold Qcap
      have hLne : L ≠ 0 := by omega
      simp only [hLne, ↓reduceIte, Nat.div_eq_of_lt hv, Nat.mul_zero, zero_add, Nat.mod_eq_of_lt hv]
      have hle_c : A.card ≤ c := by
        have h1 : A ∩ Ico 0 (0 + L) = A := by
          ext x; simp only [mem_inter, mem_Ico, zero_add, zero_le, true_and, and_iff_left_iff_imp]
          intro hx; have := mem_range.mp (hsub hx); omega
        rw [← h1]; exact hwin 0
      have hle_v : A.card ≤ v := by simpa using card_le_card hsub
      exact le_min hle_c hle_v
    · push Not at hv
      rw [Qcap_step hL hv]
      let A1 := A ∩ range (v - L)
      let A2 := A ∩ Ico (v - L) v
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := mem_range.mp (mem_inter.mp h1).2
        have := (mem_Ico.mp (mem_inter.mp h2).2).1
        omega
      have hunion : A = A1 ∪ A2 := by
        ext x; simp only [A1, A2, mem_union, mem_inter, mem_range, mem_Ico]
        constructor
        · intro hx
          have hxv := mem_range.mp (hsub hx)
          by_cases hlt : x < v - L
          · exact .inl ⟨hx, hlt⟩
          · exact .inr ⟨hx, by omega, hxv⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hunion, card_union_of_disjoint hdisj]
      have h1 : A1.card ≤ Qcap (v - L) L c := by
        apply ih (v - L) (by omega) inter_subset_right
        intro a
        have hsubA : A1 ∩ Ico a (a + L) ⊆ A ∩ Ico a (a + L) := fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
        exact (card_le_card hsubA).trans (hwin a)
      have h2 : A2.card ≤ c := by
        have heq : A2 = A ∩ Ico (v - L) ((v - L) + L) := by
          dsimp only [A2]; rw [show v - L + L = v by omega]
        rw [heq]; exact hwin (v - L)
      exact Nat.add_le_add h1 h2

/-- Forbidden distances `[D, L - 1]` (`1 ≤ D ≤ L`) force `≤ D` elements per `L`-window,
hence `A.card ≤ Qcap v L D`. -/
lemma card_le_Qcap_of_forbid_dist {v L D : ℕ} (hD : 1 ≤ D) (hDL : D ≤ L)
    {A : Finset ℕ} (hsub : A ⊆ range v)
    (hforb : ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ (D ≤ y - x ∧ y - x ≤ L - 1)) :
    A.card ≤ Qcap v L D := by
  apply card_le_Qcap (by omega) hsub
  intro a
  set B := A ∩ Ico a (a + L)
  by_cases hne : B.Nonempty
  · let m := B.min' hne
    have hmB : m ∈ B := B.min'_mem hne
    have hmA : m ∈ A := (mem_inter.mp hmB).1
    have hma : a ≤ m := (mem_Ico.mp (mem_inter.mp hmB).2).1
    have hBsub : B ⊆ Ico m (m + D) := by
      intro y hy
      have hyA : y ∈ A := (mem_inter.mp hy).1
      have hya : y < a + L := (mem_Ico.mp (mem_inter.mp hy).2).2
      have hmy : m ≤ y := B.min'_le y hy
      rw [mem_Ico]
      refine ⟨hmy, ?_⟩
      by_contra hge
      exact hforb m hmA y hyA (by omega) ⟨by omega, by omega⟩
    exact (card_le_card hBsub).trans (by rw [Nat.card_Ico]; omega)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-- Triangle-free forbidden distances `{1} ∪ [3, L - 1]` (`3 ≤ L`) force `≤ 2` elements
per `L`-window, hence `A.card ≤ Qcap v L 2`. -/
lemma card_le_Qcap_tf {v L : ℕ} (hL : 3 ≤ L) {A : Finset ℕ} (hsub : A ⊆ range v)
    (hno1 : ∀ x ∈ A, ∀ y ∈ A, x < y → y - x ≠ 1)
    (hforb : ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ (3 ≤ y - x ∧ y - x ≤ L - 1)) :
    A.card ≤ Qcap v L 2 := by
  apply card_le_Qcap (by omega) hsub
  intro a
  set B := A ∩ Ico a (a + L)
  by_cases hne : B.Nonempty
  · let m := B.min' hne
    have hmB : m ∈ B := B.min'_mem hne
    have hmA : m ∈ A := (mem_inter.mp hmB).1
    have hma : a ≤ m := (mem_Ico.mp (mem_inter.mp hmB).2).1
    have hBsub : B ⊆ ({m, m + 2} : Finset ℕ) := by
      intro y hy
      have hyA : y ∈ A := (mem_inter.mp hy).1
      have hya : y < a + L := (mem_Ico.mp (mem_inter.mp hy).2).2
      have hmy : m ≤ y := B.min'_le y hy
      simp only [mem_insert, mem_singleton]
      by_cases heq : y = m
      · exact .inl heq
      · have hne1 := hno1 m hmA y hyA (by omega)
        have hlt3 : y - m < 3 := by
          by_contra hge
          exact hforb m hmA y hyA (by omega) ⟨by omega, by omega⟩
        right; omega
    exact (card_le_card hBsub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-! ## 3. Cycle Assembly & Shortest Odd Cycles (§4.3) -/

section OddCycles
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Joining two internally disjoint simple `u, v`-paths `P` (length `a + 1 ≥ 2`) and
`Q` (length `b + 1 ≥ 2`) with `a + b ≥ 3` yields a simple cycle of length `a + b` in `S`. -/
lemma cyc_of_two_paths {S : Finset V} {u v : V} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_hab : 3 ≤ a + b)
    {P Q : List V} (hPp : IsSimplePath G P) (hPsub : ∀ x ∈ P, x ∈ S) (hPlen : P.length = a + 1)
    (hPne : P ≠ []) (hPhd : P.head hPne = u) (hPtl : P.getLast hPne = v)
    (hQp : IsSimplePath G Q) (hQsub : ∀ x ∈ Q, x ∈ S) (hQlen : Q.length = b + 1)
    (hQne : Q ≠ []) (hQhd : Q.head hQne = u) (hQtl : Q.getLast hQne = v)
    (hdisj : ∀ x ∈ P, x ∈ Q → x = u ∨ x = v) :
    HasC G S (a + b) := by
  let Qr := Q.reverse
  have hQr_p := Kopylov.isSimplePath_reverse hQp
  have hQr_len : Qr.length = b + 1 := by simp [Qr, hQlen]
  have hQr_ne : Qr ≠ [] := by simp [Qr, hQne]
  have hQr_hd : Qr.head hQr_ne = v := by simp [Qr, List.head_reverse, hQtl]
  have hQr_tl : Qr.getLast hQr_ne = u := by simp [Qr, List.getLast_reverse, hQhd]
  -- Cycle vertex function `f : Fin (a + b) → V`:
  -- `i < a` → `P[i]`, `i ≥ a` → `Qr[i - a]` (so `f a = Qr[0] = v = P[a]`, `f (a + b - 1) = Qr[b - 1] ~ Qr[b] = u = P[0]`)!
  let f : Fin (a + b) → V := fun i =>
    if h : i.val < a then P[i.val]'(by omega) else Qr[i.val - a]'(by omega)
  have hP0 : P[0]'(by omega) = u := by rw [← List.head_eq_getElem_zero hPne]; exact hPhd
  have hPa : P[a]'(by omega) = v := by
    rw [← hPtl, List.getLast_eq_getElem]; congr 1; omega
  have hQr0 : Qr[0]'(by omega) = v := by rw [← List.head_eq_getElem_zero hQr_ne]; exact hQr_hd
  have hQrb : Qr[b]'(by omega) = u := by
    rw [← hQr_tl, List.getLast_eq_getElem]; congr 1; omega
  have hP_ne_v : ∀ i (hi : i < a), P[i]'(by omega) ≠ v := by
    intro i hi heq
    have := (hPp.1.getElem_inj_iff).mp (heq.trans hPa.symm)
    omega
  have hQr_ne_u : ∀ j (hj : j < b), Qr[j]'(by omega) ≠ u := by
    intro j hj heq
    have := (hQr_p.1.getElem_inj_iff).mp (heq.trans hQrb.symm)
    omega
  refine ⟨f, ⟨?_, ?_, ?_⟩⟩
  · -- Injectivity!
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext ((hPp.1.getElem_inj_iff).mp hij)
    · exfalso
      have hmP : P[i.val]'(by omega) ∈ P := List.getElem_mem _
      have hmQ : P[i.val]'(by omega) ∈ Q := by
        rw [hij]; exact List.mem_reverse.mp (List.getElem_mem _)
      rcases hdisj _ hmP hmQ with h1 | h2
      · exact hQr_ne_u (j.val - a) (by omega) (hij.symm.trans h1)
      · exact hP_ne_v i.val hi h2
    · exfalso
      have hmP : P[j.val]'(by omega) ∈ P := List.getElem_mem _
      have hmQ : P[j.val]'(by omega) ∈ Q := by
        rw [← hij]; exact List.mem_reverse.mp (List.getElem_mem _)
      rcases hdisj _ hmP hmQ with h1 | h2
      · exact hQr_ne_u (i.val - a) (by omega) (hij.trans h1)
      · exact hP_ne_v j.val (by omega) h2
    · have := (hQr_p.1.getElem_inj_iff).mp hij
      exact Fin.ext (by omega)
  · -- Membership in `S`!
    intro i; dsimp only [f]; split_ifs with hi
    · exact hPsub _ (List.getElem_mem _)
    · exact hQsub _ (List.mem_reverse.mp (List.getElem_mem _))
  · -- Adjacency `f i ~ f (step i)`!
    intro i
    dsimp only [f, step]
    by_cases h1 : i.val + 1 < a
    · have hmod : (i.val + 1) % (a + b) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show i.val < a by omega, hmod, h1, ↓reduceDIte]
      exact (Kopylov.isChain_iff_get P).mp hPp.2 i.val (by omega)
    · by_cases h2 : i.val + 1 = a
      · have hmod : (i.val + 1) % (a + b) = a := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        simp only [show i.val < a by omega, hmod, show ¬ a < a by omega, Nat.sub_self, ↓reduceDIte]
        rw [hQr0, ← hPa]
        have := (Kopylov.isChain_iff_get P).mp hPp.2 i.val (by omega)
        convert this using 2; omega
      · by_cases h3 : i.val + 1 < a + b
        · have hmod : (i.val + 1) % (a + b) = i.val + 1 := Nat.mod_eq_of_lt h3
          simp only [show ¬ i.val < a by omega, hmod, show ¬ i.val + 1 < a by omega, ↓reduceDIte]
          have := (Kopylov.isChain_iff_get Qr).mp hQr_p.2 (i.val - a) (by omega)
          convert this using 2; omega
        · have hlast : i.val + 1 = a + b := by omega
          have hmod : (i.val + 1) % (a + b) = 0 := by rw [hlast, Nat.mod_self]
          simp only [show ¬ i.val < a by omega, hmod, show 0 < a by omega, ↓reduceDIte]
          rw [hP0, ← hQrb]
          have := (Kopylov.isChain_iff_get Qr).mp hQr_p.2 (b - 1) (by omega)
          convert this using 2 <;> omega

/-- A connected nonempty graph is either bipartite or contains a simple odd cycle of length `≥ 3`. -/
theorem has_odd_cycle_or_bipartite {S : Finset V} (hconn : ConnOn G S) (hne : S.Nonempty) :
    Bip G S ∨ ∃ ℓ, 3 ≤ ℓ ∧ ℓ % 2 = 1 ∧ HasC G S ℓ := by
  obtain ⟨r, hr⟩ := hne
  -- Minimum simple path length from `r` to `v` inside `S`:
  have hex_dist : ∀ v ∈ S, ∃ d, HasPathIn G S r v d ∧ ∀ d', HasPathIn G S r v d' → d ≤ d' := by
    intro v hv
    let ds := (range S.card).filter (fun d => HasPathIn G S r v d)
    have hds_ne : ds.Nonempty := by
      obtain ⟨L, hLp, hLsub, hneL, hhd, htl⟩ := (connOn_iff.mp hconn) r hr v hv
      have hpos : 1 ≤ L.length := List.length_pos_iff.mpr hneL
      have hle : L.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hLp.1]
        exact card_le_card (fun x hx => hLsub x (List.mem_toFinset.mp hx))
      exact ⟨L.length - 1, mem_filter.mpr ⟨mem_range.mpr (by omega),
        L, hLp, hLsub, by omega, hneL, hhd, htl⟩⟩
    obtain ⟨d, hd_mem, hd_min⟩ := ds.exists_min_image id hds_ne
    refine ⟨d, (mem_filter.mp hd_mem).2, fun d' hp' => ?_⟩
    obtain ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hp'
    have hQle : Q.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hQp.1]
      exact card_le_card (fun x hx => hQsub x (List.mem_toFinset.mp hx))
    exact hd_min d' (mem_filter.mpr ⟨mem_range.mpr (by omega),
      Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩)
  choose dist hdist_path hdist_min using hex_dist
  let A := S.filter (fun v => ∃ hv : v ∈ S, dist v hv % 2 = 0)
  let B := S.filter (fun v => ∃ hv : v ∈ S, dist v hv % 2 = 1)
  by_cases hbip : Ind G A ∧ Ind G B
  · left
    refine ⟨A, B, ?_, ?_, hbip.1, hbip.2⟩
    · rw [Finset.disjoint_left]; intro x hA hB
      obtain ⟨_, hxS, h0⟩ := mem_filter.mp hA
      obtain ⟨_, _, h1⟩ := mem_filter.mp hB
      omega
    · ext x; simp only [A, B, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h0 : dist x hx % 2 = 0
        · exact .inl ⟨hx, hx, h0⟩
        · exact .inr ⟨hx, hx, by omega⟩
  · -- There is a same-parity edge `u ~ v` in `S`!
    right
    have hex_edge : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧
        ∃ hu : u ∈ S, ∃ hv : v ∈ S, dist u hu % 2 = dist v hv % 2 := by
      by_contra! hno
      apply hbip; constructor
      · intro u huA v hvA hadj
        obtain ⟨huS, _, hu0⟩ := mem_filter.mp huA
        obtain ⟨hvS, _, hv0⟩ := mem_filter.mp hvA
        exact hno u huS v hvS hadj huS hvS (by omega)
      · intro u huB v hvB hadj
        obtain ⟨huS, _, hu1⟩ := mem_filter.mp huB
        obtain ⟨hvS, _, hv1⟩ := mem_filter.mp hvB
        exact hno u huS v hvS hadj huS hvS (by omega)
    obtain ⟨u, huS, v, hvS, huv, _, _, hpar⟩ := hex_edge
    obtain ⟨Pu, hPup, hPusub, hPulen, hPune, hPuhd, hPutl⟩ := hdist_path u huS
    obtain ⟨Pv, hPvp, hPvsub, hPvlen, hPvne, hPvhd, hPvtl⟩ := hdist_path v hvS
    -- Pick the LAST index `iu` on `Pu` whose vertex lies on `Pv`!
    let common := (range Pu.length).filter (fun i => ∃ hi : i < Pu.length, Pu[i]'hi ∈ Pv)
    have h0_mem : 0 ∈ common := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by
      rw [← List.head_eq_getElem_zero hPune, hPuhd, ← hPvhd]; exact List.head_mem hPvne⟩
    let iu := common.max' ⟨0, h0_mem⟩
    obtain ⟨hiu_lt, hPiu_in_Pv⟩ := (mem_filter.mp (common.max'_mem ⟨0, h0_mem⟩)).2
    obtain ⟨iv, hiv_lt, hPeq⟩ := List.mem_iff_getElem.mp hPiu_in_Pv
    -- Subpaths `Pu[0..iu]` and `Pv[0..iv]` give `iu = iv`!
    let w := Pu[iu]'hiu_lt
    have hwS : w ∈ S := hPusub w (List.getElem_mem _)
    have hiu_le_iv : iu ≤ iv := by
      by_contra hlt
      let L1 := Kopylov.sliceFwd Pv 0 iv
      let L2 := Kopylov.sliceFwd Pu iu (Pu.length - 1)
      have hL1p := Kopylov.sliceFwd_isSimplePath (a := 0) (b := iv) hPvp (by omega) (by omega)
      have hL2p := Kopylov.sliceFwd_isSimplePath (a := iu) (b := Pu.length - 1) hPup (by omega) (by omega)
      have hL1len : L1.length = iv + 1 := Kopylov.sliceFwd_length (a := 0) (b := iv) (by omega) (by omega)
      have hL2len : L2.length = Pu.length - iu := by
        dsimp only [L2]; rw [Kopylov.sliceFwd_length (a := iu) (b := Pu.length - 1) (by omega) (by omega)]; omega
      have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hjoin : L1.getLast hL1ne = L2.head hL2ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero,
            Kopylov.sliceFwd_getElem (a := 0) (b := iv) (by omega) (by omega),
            Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)]
        have h1 : Pv[0 + (L1.length - 1)]'(by omega) = Pv[iv]'hiv_lt := by congr 1; omega
        have h2 : Pu[iu + 0]'(by omega) = Pu[iu]'hiu_lt := by congr 1
        rw [h1, h2]; exact hPeq
      have hdisj12 : ∀ x ∈ L1, x ∈ L2.tail → False := by
        intro x hx1 hx2
        obtain ⟨k2, hk2_lt, hk2_eq⟩ := List.mem_iff_getElem.mp hx2
        rw [List.length_tail] at hk2_lt
        rw [List.getElem_tail] at hk2_eq
        rw [Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)] at hk2_eq
        have hxPv : x ∈ Pv := sliceFwd_subset (a := 0) (b := iv) (by omega) (by omega) hx1
        have hmem_c : iu + (k2 + 1) ∈ common :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hk2_eq ▸ hxPv⟩
        have := common.le_max' _ hmem_c; omega
      have hcat := Kopylov.isSimplePath_append_tail hL1p hL2p hL1ne hL2ne hjoin hdisj12
      let L := L1 ++ L2.tail
      have hLne : L ≠ [] := by intro h; exact hL1ne (List.append_eq_nil_iff.mp h).1
      have hLlen : L.length = iv + (Pu.length - iu) := by simp only [L, List.length_append, List.length_tail]; omega
      have hle := hdist_min u huS (L.length - 1) ⟨L, hcat, ?_, by omega, hLne, ?_, ?_⟩
      · omega
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPvsub x (sliceFwd_subset (a := 0) (b := iv) (by omega) (by omega) h1)
        · exact hPusub x (sliceFwd_subset (a := iu) (b := Pu.length - 1) (by omega) (by omega) (List.mem_of_mem_tail h2))
      · rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
            Kopylov.sliceFwd_getElem (a := 0) (b := iv) (by omega) (by omega)]
        simpa [← List.head_eq_getElem_zero hPvne] using hPvhd
      · by_cases ht : L2.tail = []
        · have hiu_last : iu = Pu.length - 1 := by
            have := @List.length_tail V L2; rw [ht] at this; simp at this; omega
          simp only [L, ht, List.append_nil]; rw [hjoin, List.head_eq_getElem_zero,
            Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)]
          have heq' : Pu[iu + 0]'(by omega) = Pu[Pu.length - 1]'(by omega) := by congr 1
          rw [heq', ← List.getLast_eq_getElem hPune]; exact hPutl
        · rw [List.getLast_append_of_ne_nil _ ht, getLast_tail_eq L2 hL2ne ht,
              List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)]
          have heq' : Pu[iu + (L2.length - 1)]'(by omega) = Pu[Pu.length - 1]'(by omega) := by congr 1; omega
          rw [heq', ← List.getLast_eq_getElem hPune]; exact hPutl
    have hiv_le_iu : iv ≤ iu := by
      by_contra hlt
      let L1 := Kopylov.sliceFwd Pu 0 iu
      let L2 := Kopylov.sliceFwd Pv iv (Pv.length - 1)
      have hL1p := Kopylov.sliceFwd_isSimplePath (a := 0) (b := iu) hPup (by omega) (by omega)
      have hL2p := Kopylov.sliceFwd_isSimplePath (a := iv) (b := Pv.length - 1) hPvp (by omega) (by omega)
      have hL1len : L1.length = iu + 1 := Kopylov.sliceFwd_length (a := 0) (b := iu) (by omega) (by omega)
      have hL2len : L2.length = Pv.length - iv := by
        dsimp only [L2]; rw [Kopylov.sliceFwd_length (a := iv) (b := Pv.length - 1) (by omega) (by omega)]; omega
      have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      let raw := L1 ++ L2.tail
      have hraw_ne : raw ≠ [] := by intro h; exact hL1ne (List.append_eq_nil_iff.mp h).1
      have hraw_ch : raw.IsChain G.Adj := by
        rw [Kopylov.isChain_iff_get]
        intro i hi; rw [List.length_append] at hi
        by_cases h1 : i + 1 < L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact (Kopylov.isChain_iff_get L1).mp hL1p.2 i h1
        · by_cases h2 : i + 1 = L1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : i + 1 - L1.length = 0 := by omega
            simp only [h0, List.getElem_tail]
            have hLi : L1[i]'(by omega) = L2[0]'(by omega) := by
              rw [Kopylov.sliceFwd_getElem (a := 0) (b := iu) (by omega) (by omega),
                  Kopylov.sliceFwd_getElem (a := iv) (b := Pv.length - 1) (by omega) (by omega)]
              have h1' : Pu[0 + i]'(by omega) = Pu[iu]'hiu_lt := by congr 1; omega
              have h2' : Pv[iv + 0]'(by omega) = Pv[iv]'hiv_lt := by congr 1
              rw [h1', h2']; exact hPeq.symm
            rw [hLi]
            exact (Kopylov.isChain_iff_get L2).mp hL2p.2 0 (by rw [List.length_tail] at hi; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_tail]
            have := (Kopylov.isChain_iff_get L2).mp hL2p.2 (i - L1.length + 1) (by rw [List.length_tail] at hi; omega)
            convert this using 2; omega
      obtain ⟨Q, hQp, hQsubL, hQne, hQhd, hQtl⟩ := Kopylov.simplify_chain raw hraw_ne hraw_ch
      have hQle : Q.length ≤ raw.length := by
        rw [← List.toFinset_card_of_nodup hQp.1]
        calc Q.toFinset.card ≤ raw.toFinset.card :=
              card_le_card (fun x hx => List.mem_toFinset.mpr (hQsubL x (List.mem_toFinset.mp hx)))
          _ ≤ raw.length := List.toFinset_card_le raw
      have hQhd_r : Q.head hQne = r := by
        rw [hQhd, List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
            Kopylov.sliceFwd_getElem (a := 0) (b := iu) (by omega) (by omega)]
        simpa [← List.head_eq_getElem_zero hPune] using hPuhd
      have hQtl_v : Q.getLast hQne = v := by
        rw [hQtl]
        by_cases ht : L2.tail = []
        · have hiv_last : iv = Pv.length - 1 := by
            have := @List.length_tail V L2; rw [ht] at this; simp at this; omega
          simp only [raw, ht, List.append_nil, List.getLast_eq_getElem]
          rw [Kopylov.sliceFwd_getElem (a := 0) (b := iu) (by omega) (by omega)]
          have h1' : Pu[0 + (L1.length - 1)]'(by omega) = Pu[iu]'hiu_lt := by congr 1; omega
          have h2' : Pv[iv]'hiv_lt = Pv[Pv.length - 1]'(by omega) := by congr 1
          rw [h1', ← hPeq, h2', ← List.getLast_eq_getElem hPvne]; exact hPvtl
        · rw [List.getLast_append_of_ne_nil _ ht, getLast_tail_eq L2 hL2ne ht,
              List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := iv) (b := Pv.length - 1) (by omega) (by omega)]
          have h2' : Pv[iv + (L2.length - 1)]'(by omega) = Pv[Pv.length - 1]'(by omega) := by congr 1; omega
          rw [h2', ← List.getLast_eq_getElem hPvne]; exact hPvtl
      have hQpos : 1 ≤ Q.length := List.length_pos_iff.mpr hQne
      have hle := hdist_min v hvS (Q.length - 1) ⟨Q, hQp, ?_, by omega, hQne, hQhd_r, hQtl_v⟩
      · have : raw.length = iu + (Pv.length - iv) := by simp only [raw, List.length_append, List.length_tail]; omega
        omega
      · intro x hx
        rcases List.mem_append.mp (hQsubL x hx) with h1 | h2
        · exact hPusub x (sliceFwd_subset (a := 0) (b := iu) (by omega) (by omega) h1)
        · exact hPvsub x (sliceFwd_subset (a := iv) (b := Pv.length - 1) (by omega) (by omega) (List.mem_of_mem_tail h2))
    have hi_eq : iu = iv := by omega
    -- Now the suffixes `Su = Pu[iu..dist u]` (len `a + 1`) and `Sv = Pv[iv..dist v]` (len `b + 1`)
    -- share ONLY `w`, and `a + b = (dist u - iu) + (dist v - iv)` is EVEN and `≥ 2`!
    let a := dist u huS - iu
    let b := dist v hvS - iv
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have hequ : w = u := by
        dsimp only [w]; rw [← hPutl, List.getLast_eq_getElem]; congr 1; omega
      have hdv_le : dist v hvS ≤ dist u huS + 1 := by
        by_cases hvPu : v ∈ Pu
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hvPu
          have hle := hdist_min v hvS k ⟨Kopylov.sliceFwd Pu 0 k,
            Kopylov.sliceFwd_isSimplePath (a := 0) (b := k) hPup (by omega) (by omega),
            fun x hx => hPusub x (sliceFwd_subset (a := 0) (b := k) (by omega) (by omega) hx),
            Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega),
            List.ne_nil_of_length_pos (by rw [Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega)]; omega),
            by rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := 0) (b := k) (by omega) (by omega)]; simpa [← List.head_eq_getElem_zero hPune] using hPuhd,
            by rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := 0) (b := k) (by omega) (by omega)]; simp [Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega), hkeq]⟩
          omega
        · have hle := hdist_min v hvS (dist u huS + 1) ⟨Pu ++ [v],
            ⟨List.nodup_append.mpr ⟨hPup.1, List.nodup_singleton v, fun x hx y hy hxy => hvPu ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩,
             by rw [Kopylov.isChain_iff_get]; intro i hi; simp at hi
                by_cases h1 : i + 1 < Pu.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
                  exact (Kopylov.isChain_iff_get Pu).mp hPup.2 i h1
                · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  simp only [show i + 1 - Pu.length = 0 by omega, List.getElem_singleton]
                  have : Pu[i]'(by omega) = u := by rw [← hPutl, List.getLast_eq_getElem]; congr 1; omega
                  rw [this]; exact huv⟩,
            fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hPusub x h1; exact (List.mem_singleton.mp h2) ▸ hvS,
            by simp [hPulen], by simp, by rw [List.head_append_of_ne_nil hPune]; exact hPuhd, by simp⟩
          omega
      have heqv : w = v := by
        dsimp only [w]; rw [← hPeq, ← hPvtl, List.getLast_eq_getElem]; congr 1; omega
      exact huv.ne (hequ.symm.trans heqv)
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have heqv : w = v := by
        dsimp only [w]; rw [← hPeq, ← hPvtl, List.getLast_eq_getElem]; congr 1; omega
      have hdu_le : dist u huS ≤ dist v hvS + 1 := by
        by_cases huPv : u ∈ Pv
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp huPv
          have hle := hdist_min u huS k ⟨Kopylov.sliceFwd Pv 0 k,
            Kopylov.sliceFwd_isSimplePath (a := 0) (b := k) hPvp (by omega) (by omega),
            fun x hx => hPvsub x (sliceFwd_subset (a := 0) (b := k) (by omega) (by omega) hx),
            Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega),
            List.ne_nil_of_length_pos (by rw [Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega)]; omega),
            by rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := 0) (b := k) (by omega) (by omega)]; simpa [← List.head_eq_getElem_zero hPvne] using hPvhd,
            by rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := 0) (b := k) (by omega) (by omega)]; simp [Kopylov.sliceFwd_length (a := 0) (b := k) (by omega) (by omega), hkeq]⟩
          omega
        · have hle := hdist_min u huS (dist v hvS + 1) ⟨Pv ++ [u],
            ⟨List.nodup_append.mpr ⟨hPvp.1, List.nodup_singleton u, fun x hx y hy hxy => huPv ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩,
             by rw [Kopylov.isChain_iff_get]; intro i hi; simp at hi
                by_cases h1 : i + 1 < Pv.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
                  exact (Kopylov.isChain_iff_get Pv).mp hPvp.2 i h1
                · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  simp only [show i + 1 - Pv.length = 0 by omega, List.getElem_singleton]
                  have : Pv[i]'(by omega) = v := by rw [← hPvtl, List.getLast_eq_getElem]; congr 1; omega
                  rw [this]; exact huv.symm⟩,
            fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hPvsub x h1; exact (List.mem_singleton.mp h2) ▸ huS,
            by simp [hPvlen], by simp, by rw [List.head_append_of_ne_nil hPvne]; exact hPvhd, by simp⟩
          omega
      have hequ : w = u := by
        dsimp only [w]; rw [← hPutl, List.getLast_eq_getElem]; congr 1; omega
      exact huv.ne (hequ.symm.trans heqv)
    -- Concatenate `Su.reverse ++ Sv.tail` (length `a + b + 1` from `u` to `v`) and edge `[u, v]` (length `2`)!
    let Su := Kopylov.sliceFwd Pu iu (Pu.length - 1)
    let Sv := Kopylov.sliceFwd Pv iv (Pv.length - 1)
    have hSup := Kopylov.sliceFwd_isSimplePath (a := iu) (b := Pu.length - 1) hPup (by omega) (by omega)
    have hSvp := Kopylov.sliceFwd_isSimplePath (a := iv) (b := Pv.length - 1) hPvp (by omega) (by omega)
    have hSulen : Su.length = a + 1 := by
      dsimp only [Su]; rw [Kopylov.sliceFwd_length (a := iu) (b := Pu.length - 1) (by omega) (by omega)]; omega
    have hSvlen : Sv.length = b + 1 := by
      dsimp only [Sv]; rw [Kopylov.sliceFwd_length (a := iv) (b := Pv.length - 1) (by omega) (by omega)]; omega
    have hSune : Su ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hSvne : Sv ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hSuhd : Su.head hSune = w := by
      rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)]; simp [w]
    have hSutl : Su.getLast hSune = u := by
      rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)]
      have heq' : Pu[iu + (Su.length - 1)]'(by omega) = Pu[Pu.length - 1]'(by omega) := by congr 1; omega
      rw [heq', ← List.getLast_eq_getElem hPune]; exact hPutl
    have hSvhd : Sv.head hSvne = w := by
      rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := iv) (b := Pv.length - 1) (by omega) (by omega)]
      have : Pv[iv + 0]'(by omega) = Pv[iv]'hiv_lt := by congr 1
      rw [this]; exact hPeq
    have hSvtl : Sv.getLast hSvne = v := by
      rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := iv) (b := Pv.length - 1) (by omega) (by omega)]
      have heq' : Pv[iv + (Sv.length - 1)]'(by omega) = Pv[Pv.length - 1]'(by omega) := by congr 1; omega
      rw [heq', ← List.getLast_eq_getElem hPvne]; exact hPvtl
    -- Disjointness: `Su.reverse` and `Sv.tail` are disjoint!
    have hdisj_uv : ∀ x ∈ Su.reverse, x ∈ Sv.tail → False := by
      intro x hx1 hx2
      have hxSu := List.mem_reverse.mp hx1
      obtain ⟨k1, hk1_lt, hk1_eq⟩ := List.mem_iff_getElem.mp hxSu
      rw [Kopylov.sliceFwd_getElem (a := iu) (b := Pu.length - 1) (by omega) (by omega)] at hk1_eq
      have hxPv : x ∈ Pv := sliceFwd_subset (a := iv) (b := Pv.length - 1) (by omega) (by omega) (List.mem_of_mem_tail hx2)
      by_cases hk1_0 : k1 = 0
      · subst hk1_0
        have hxw : x = w := by simpa [w] using hk1_eq.symm
        rw [hxw] at hx2
        cases hSv : Sv with
        | nil => exact absurd hSv hSvne
        | cons hd tl =>
          have : hd = w := by rw [← hSvhd]; simp [hSv]
          have hSvp' : IsSimplePath G Sv := hSvp
          subst this; rw [hSv, List.tail_cons] at hx2; rw [hSv] at hSvp'
          exact (List.nodup_cons.mp hSvp'.1).1 hx2
      · have hmem_c : iu + k1 ∈ common :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hk1_eq ▸ hxPv⟩
        have := common.le_max' _ hmem_c; omega
    have hSur_ne : Su.reverse ≠ [] := by simp [hSune]
    have hcat := Kopylov.isSimplePath_append_tail (Kopylov.isSimplePath_reverse hSup) hSvp hSur_ne hSvne
      (by rw [List.getLast_reverse, hSuhd, hSvhd]) hdisj_uv
    let Q := Su.reverse ++ Sv.tail
    have hQne : Q ≠ [] := by intro h; exact hSur_ne (List.append_eq_nil_iff.mp h).1
    have hQlen : Q.length = (a + b) + 1 := by simp only [Q, List.length_append, List.length_reverse, List.length_tail]; omega
    have hSv_tail_ne : Sv.tail ≠ [] := by
      intro ht; have := @List.length_tail V Sv; rw [ht] at this; simp at this; omega
    have hQhd : Q.head hQne = u := by
      rw [List.head_append_of_ne_nil hSur_ne, List.head_reverse]; exact hSutl
    have hQtl : Q.getLast hQne = v := by
      rw [List.getLast_append_of_ne_nil _ hSv_tail_ne, getLast_tail_eq Sv hSvne hSv_tail_ne]; exact hSvtl
    refine ⟨(a + b) + 1, by omega, by omega, ?_⟩
    exact cyc_of_two_paths (a := a + b) (b := 1) (P := Q) (Q := [u, v]) (by omega) le_rfl (by omega)
      hcat (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPusub x (sliceFwd_subset (a := iu) (b := Pu.length - 1) (by omega) (by omega) (List.mem_reverse.mp h1))
        · exact hPvsub x (sliceFwd_subset (a := iv) (b := Pv.length - 1) (by omega) (by omega) (List.mem_of_mem_tail h2)))
      hQlen hQne hQhd hQtl
      ⟨by simp [huv.ne], by simp [huv]⟩
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      rfl (by simp) rfl rfl
      (fun x _ hx2 => by simp at hx2; exact hx2)

/-- Existence of a shortest odd cycle `2*t + 1` (`t ≥ 1`) in any connected non-bipartite `S`. -/
lemma exists_shortest_odd_cycle {S : Finset V} (hconn : ConnOn G S) (hne : S.Nonempty)
    (hnb : ¬ Bip G S) :
    ∃ t : ℕ, 1 ≤ t ∧ HasC G S (2 * t + 1) ∧ ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1) := by
  have hodd := (has_odd_cycle_or_bipartite hconn hne).resolve_left hnb
  obtain ⟨ℓ0, hℓ0_ge, hℓ0_odd, hC0⟩ := hodd
  let ts := (range (S.card + 1)).filter (fun t => 1 ≤ t ∧ HasC G S (2 * t + 1))
  have hts_ne : ts.Nonempty := by
    obtain ⟨f, cf⟩ := hC0
    have hle := cf.le
    exact ⟨ℓ0 / 2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by
      have : 2 * (ℓ0 / 2) + 1 = ℓ0 := by omega
      rw [this]; exact ⟨f, cf⟩⟩⟩
  obtain ⟨t, ht_mem, ht_min⟩ := ts.exists_min_image id hts_ne
  obtain ⟨_, ht1, hCt⟩ := mem_filter.mp ht_mem
  refine ⟨t, ht1, hCt, fun t' ht'1 ht'lt hc' => ?_⟩
  obtain ⟨f', cf'⟩ := hc'
  have hle' := cf'.le
  have hmem' : t' ∈ ts := mem_filter.mpr ⟨mem_range.mpr (by omega), ht'1, ⟨f', cf'⟩⟩
  have := ht_min t' hmem'; dsimp only [id] at this; omega

/-- Helper: cyclic arc along a cycle `f : Fin m → V` from index `i` of length `d` (`1 ≤ d < m`). -/
lemma cyc_arc_path {S : Finset V} {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V} (cf : Cyc G S f)
    (i : Fin m) {d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) :
    ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ verts f) ∧ L.length = d + 1 ∧
      (∀ r (hr : r < L.length), L[r]'hr = f ⟨(i.val + r) % m, Nat.mod_lt _ (by omega)⟩) ∧
      ∃ hne : L ≠ [], L.head hne = f i ∧ L.getLast hne = f ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩ := by
  let L : List V := (List.range (d + 1)).map (fun r => f ⟨(i.val + r) % m, Nat.mod_lt _ (by omega)⟩)
  have hlen : L.length = d + 1 := by simp [L]
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hget : ∀ r (hr : r < L.length), L[r]'hr = f ⟨(i.val + r) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro r hr; simp [L]
  refine ⟨L, ⟨?_, ?_⟩, ?_, hlen, hget, hne, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    have hfa := hget a.val a.isLt
    have hfb := hget b.val b.isLt
    have hval : (i.val + a.val) % m = (i.val + b.val) % m :=
      congrArg Fin.val (cf.inj (by simpa [hfa, hfb] using hab))
    have ha_lt : a.val ≤ d := by have := a.isLt; omega
    have hb_lt : b.val ≤ d := by have := b.isLt; omega
    have hEq : a.val = b.val := by
      have hi_lt := i.isLt
      have h1 : (i.val + a.val) % m = if i.val + a.val < m then i.val + a.val else i.val + a.val - m := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + b.val) % m = if i.val + b.val < m then i.val + b.val else i.val + b.val - m := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hval; split_ifs at hval <;> omega
    exact Fin.ext hEq
  · rw [Kopylov.isChain_iff_get]
    intro r hr
    rw [hget r (by omega), hget (r + 1) hr]
    have hst : step (⟨(i.val + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(i.val + (r + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [← hst]; exact cf.adj _
  · intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact vm f _
  · rw [List.head_eq_getElem_zero, hget 0 (by omega)]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  · rw [List.getLast_eq_getElem, hget (L.length - 1) (by omega)]
    congr 1; apply Fin.ext; dsimp; congr 2; omega

/-- A shortest odd cycle `C` (`2t + 1`) is induced (has no chords). -/
lemma shortest_odd_cycle_induced {S : Finset V} {t : ℕ} (ht : 1 ≤ t)
    {f : Fin (2 * t + 1) → V} (cf : Cyc G S f)
    (hmin : ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1)) :
    ∀ i j : Fin (2 * t + 1), G.Adj (f i) (f j) → j = step i ∨ i = step j := by
  intro i j hadj
  by_contra hno
  push Not at hno
  have hij : i ≠ j := fun e => hadj.ne (congrArg f e)
  -- Cyclic forward distance `d1 = (j - i) mod (2t+1)` and backward distance `d2 = 2t + 1 - d1`:
  let m := 2 * t + 1
  let d1 := (j.val + m - i.val) % m
  have hd1_pos : 0 < d1 := by
    by_contra h0
    have : d1 = 0 := by omega
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hdiv : (j.val + m - i.val) % m = if i.val ≤ j.val then j.val - i.val else j.val + m - i.val := by
      split_ifs with h
      · have : j.val + m - i.val = (j.val - i.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    dsimp only [d1] at this; rw [hdiv] at this; split_ifs at this <;> exact hij (Fin.ext (by omega))
  have hd1_lt : d1 < m := Nat.mod_lt _ (by omega)
  have hj_eq : (⟨(i.val + d1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext; dsimp [d1]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + (j.val + m - i.val) = j.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
  have hd1_ne1 : d1 ≠ 1 := by
    intro h1; apply hno.1; rw [← hj_eq, h1]; rfl
  have hd1_nem : d1 ≠ m - 1 := by
    intro hm1; apply hno.2
    have hst : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hjv : j.val = (i.val + (m - 1)) % m := by rw [← hm1]; exact (congrArg Fin.val hj_eq).symm
      apply Fin.ext; dsimp
      rw [hjv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i.val + (m - 1) + 1 = i.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    exact hst.symm
  -- So `2 ≤ d1 ≤ m - 2`, and `d2 = m - d1` satisfies `2 ≤ d2 ≤ m - 2`, with `d1 + d2 = 2t + 1` (odd)!
  -- Hence one of `d1, d2` is EVEN (≥ 2, ≤ 2t - 2), giving an odd cycle of length `d_even + 1 ≤ 2t - 1`!
  let d2 := m - d1
  have hi_eq : (⟨(j.val + d2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
    apply Fin.ext; dsimp [d2]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hjv : j.val = (i.val + d1) % m := (congrArg Fin.val hj_eq).symm
    rw [hjv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + d1 + (m - d1) = i.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
  by_cases heven : d1 % 2 = 0
  · obtain ⟨L, hLp, hLsub, hLlen, _, hLne, hLhd, hLtl⟩ := cyc_arc_path (by omega) cf i (by omega) hd1_lt
    rw [hj_eq] at hLtl
    have hc := cyc_of_two_paths (a := d1) (b := 1) (P := L) (Q := [f i, f j]) (by omega) le_rfl (by omega)
      hLp (fun x hx => cf.sub (hLsub x hx)) hLlen hLne hLhd hLtl
      ⟨by simp [hadj.ne], by simp [hadj]⟩
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact cf.mem _)
      rfl (by simp) rfl rfl (fun x _ hx2 => by simp at hx2; exact hx2)
    have ht' : 2 * (d1 / 2) + 1 = d1 + 1 := by omega
    exact hmin (d1 / 2) (by omega) (by omega) (ht'.symm ▸ hc)
  · have hd2_even : d2 % 2 = 0 := by omega
    obtain ⟨L, hLp, hLsub, hLlen, _, hLne, hLhd, hLtl⟩ := cyc_arc_path (by omega) cf j (by omega) (by omega : d2 < m)
    rw [hi_eq] at hLtl
    have hc := cyc_of_two_paths (a := d2) (b := 1) (P := L) (Q := [f j, f i]) (by omega) le_rfl (by omega)
      hLp (fun x hx => cf.sub (hLsub x hx)) hLlen hLne hLhd hLtl
      ⟨by simp [hadj.ne.symm], by simp [hadj.symm]⟩
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact cf.mem _)
      rfl (by simp) rfl rfl (fun x _ hx2 => by simp at hx2; exact hx2)
    have ht' : 2 * (d2 / 2) + 1 = d2 + 1 := by omega
    exact hmin (d2 / 2) (by omega) (by omega) (ht'.symm ▸ hc)

/-- For a shortest odd cycle `C` of length `2t + 1` with `t ≥ 2`, EVERY vertex `y ∈ S`
has at most 2 neighbors on `C`. -/
lemma shortest_odd_cycle_deg_le_two {S : Finset V} {t : ℕ} (ht : 2 ≤ t)
    {f : Fin (2 * t + 1) → V} (cf : Cyc G S f)
    (hmin : ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1)) :
    ∀ y ∈ S, deg G (verts f) y ≤ 2 := by
  intro y hyS
  by_cases hyC : y ∈ verts f
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hyC
    have hsub : (verts f).filter (G.Adj (f i)) ⊆ {f (step i), f ⟨(i.val + 2 * t) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩} := by
      intro x hx
      obtain ⟨hxC, hadj⟩ := mem_filter.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hxC
      rcases shortest_odd_cycle_induced (by omega) cf hmin i j hadj with rfl | hi
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_singleton.mpr (congrArg f ?_))
        apply Fin.ext; dsimp
        have hi_eq : i.val = (j.val + 1) % (2 * t + 1) := congrArg Fin.val hi
        rw [hi_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + 1 + 2 * t = j.val + (2 * t + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact (card_le_card hsub).trans card_le_two
  · -- `y ∉ verts f`: if `deg ≥ 3`, 3 cyclic neighbors on `C` yield an odd gap `≤ 2t - 3`, closing a shorter odd cycle!
    by_contra hgt
    let m := 2 * t + 1
    let idx := (univ : Finset (Fin m)).filter (fun i => G.Adj y (f i))
    have hcard3 : 3 ≤ idx.card := by
      have heq : idx.card = deg G (verts f) y := by
        rw [deg, verts, filter_image, card_image_of_injective _ cf.inj]
      omega
    let emb := idx.orderEmbOfFin rfl
    let i0 : Fin m := emb ⟨0, by omega⟩
    let i1 : Fin m := emb ⟨1, by omega⟩
    let i2 : Fin m := emb ⟨2, by omega⟩
    have hi01 : i0.val < i1.val := emb.strictMono (by simp [Fin.lt_def])
    have hi12 : i1.val < i2.val := emb.strictMono (by simp [Fin.lt_def])
    have hne_adj : ∀ a b : Fin m, G.Adj y (f a) → G.Adj y (f b) → b ≠ step a := by
      intro a b ha hb hst
      subst hst
      -- Triangle `y, f a, f (step a)` contradicts `hmin 1`!
      have hc3 : HasC G S 3 := by
        have h1 : G.Adj (f a) (f (step a)) := cf.adj a
        let g : Fin 3 → V := ![y, f a, f (step a)]
        refine ⟨g, ⟨?_, ?_, ?_⟩⟩
        · intro u v huv
          have hya : y ≠ f a := ha.ne
          have hyb : y ≠ f (step a) := hb.ne
          have hab : f a ≠ f (step a) := h1.ne
          fin_cases u <;> fin_cases v <;> simp [g] at huv ⊢ <;> first | exact absurd huv hya | exact absurd huv hyb | exact absurd huv.symm hya | exact absurd huv.symm hyb | exact absurd huv hab | exact absurd huv.symm hab
        · intro u; fin_cases u <;> simp [g, hyS, cf.mem]
        · intro u; fin_cases u
          · exact ha
          · exact h1
          · exact hb.symm
      exact hmin 1 le_rfl (by omega) hc3
    have ha0 : G.Adj y (f i0) := (mem_filter.mp (idx.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).2
    have ha1 : G.Adj y (f i1) := (mem_filter.mp (idx.orderEmbOfFin_mem rfl ⟨1, by omega⟩)).2
    have ha2 : G.Adj y (f i2) := (mem_filter.mp (idx.orderEmbOfFin_mem rfl ⟨2, by omega⟩)).2
    let g0 := i1.val - i0.val
    let g1 := i2.val - i1.val
    let g2 := m + i0.val - i2.val
    have hg0_ge2 : 2 ≤ g0 := by
      have : g0 ≠ 1 := by
        intro h1; apply hne_adj i0 i1 ha0 ha1
        apply Fin.ext; dsimp [step]; rw [Nat.mod_eq_of_lt (by have := i1.isLt; omega)]; omega
      omega
    have hg1_ge2 : 2 ≤ g1 := by
      have : g1 ≠ 1 := by
        intro h1; apply hne_adj i1 i2 ha1 ha2
        apply Fin.ext; dsimp [step]; rw [Nat.mod_eq_of_lt (by have := i2.isLt; omega)]; omega
      omega
    have hg2_ge2 : 2 ≤ g2 := by
      have hi2_lt := i2.isLt
      have : g2 ≠ 1 := by
        intro h1; apply hne_adj i2 i0 ha2 ha0
        apply Fin.ext; dsimp [step]
        have : i2.val + 1 = m + i0.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i0.isLt]
      omega
    have hg_sum : g0 + g1 + g2 = m := by have := i2.isLt; omega
    -- Helper: any odd gap `g ∈ [3, 2t - 3]` between adjacent-in-order `a, b` with `b = (a + g) % m` closes a `(g + 2)`-cycle!
    have hclose : ∀ (a b : Fin m) (g : ℕ), G.Adj y (f a) → G.Adj y (f b) →
        3 ≤ g → g ≤ 2 * t - 3 → g % 2 = 1 → (a.val + g) % m = b.val → False := by
      intro a b g ha hb hg3 hgle hgodd hab
      obtain ⟨L, hLp, hLsub, hLlen, _, hLne, hLhd, hLtl⟩ := cyc_arc_path (by omega) cf a (by omega) (by omega : g < m)
      have hLtl' : L.getLast hLne = f b := by rw [hLtl]; congr 1; exact Fin.ext hab
      have hya : y ≠ f a := ha.ne
      have hyb : y ≠ f b := hb.ne
      have hab_ne : f a ≠ f b := by
        intro heq; have := congrArg Fin.val (cf.inj heq)
        have ha_lt := a.isLt; have hb_lt := b.isLt
        have : (a.val + g) % m = if a.val + g < m then a.val + g else a.val + g - m := by
          split_ifs with h; exact Nat.mod_eq_of_lt h
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [this] at hab; split_ifs at hab <;> omega
      have hQ : IsSimplePath G [f a, y, f b] :=
        ⟨by simp [hya.symm, hab_ne, hyb], by simp [ha.symm, hb]⟩
      have hc := cyc_of_two_paths (a := g) (b := 2) (by omega) (by omega) (by omega)
        hLp (fun x hx => cf.sub (hLsub x hx)) hLlen hLne hLhd hLtl'
        hQ (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact hyS | exact cf.mem _)
        rfl (by simp) rfl rfl
        (fun x hxL hxQ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ
          rcases hxQ with hxa | hxy | hxb
          · exact .inl hxa
          · exact absurd (hxy ▸ hLsub x hxL) hyC
          · exact .inr hxb)
      have ht' : 2 * ((g + 2) / 2) + 1 = g + 2 := by omega
      exact hmin ((g + 2) / 2) (by omega) (by omega) (ht'.symm ▸ hc)
    by_cases h0 : g0 % 2 = 1
    · exact hclose i0 i1 g0 ha0 ha1 (by omega) (by omega) h0 (by rw [show i0.val + g0 = i1.val by omega, Nat.mod_eq_of_lt i1.isLt])
    · by_cases h1 : g1 % 2 = 1
      · exact hclose i1 i2 g1 ha1 ha2 (by omega) (by omega) h1 (by rw [show i1.val + g1 = i2.val by omega, Nat.mod_eq_of_lt i2.isLt])
      · exact hclose i2 i0 g2 ha2 ha0 (by omega) (by omega) (by omega) (by
          have : i2.val + g2 = m + i0.val := by have := i2.isLt; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i0.isLt])

/-- Inequality (1): for a shortest odd cycle `C` of length `2t + 1` (`t ≥ 2`),
`∑ v ∈ C, deg G S v ≤ 2 * |S|`, hence `(2t + 1) * δ ≤ 2 * |S|` AND some vertex of `C`
has degree `≤ (2 * |S|) / (2t + 1)`. -/
lemma odd_girth_deg_bound {S : Finset V} {t : ℕ} (ht : 2 ≤ t)
    {f : Fin (2 * t + 1) → V} (cf : Cyc G S f)
    (hmin : ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1)) :
    (∑ v ∈ verts f, deg G S v) ≤ 2 * S.card := by
  have hsum : ∑ v ∈ verts f, deg G S v = crossEdges G (verts f) S :=
    (crossEdges_eq_sum_deg G (verts f) S).symm
  rw [hsum, crossEdges_comm]
  exact (cut_bound G (shortest_odd_cycle_deg_le_two ht cf hmin)).trans (by omega)

lemma odd_girth_min_deg_le {S : Finset V} {t : ℕ} (ht : 2 ≤ t)
    {f : Fin (2 * t + 1) → V} (cf : Cyc G S f)
    (hmin : ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1)) :
    ∃ v ∈ verts f, (2 * t + 1) * deg G S v ≤ 2 * S.card := by
  have hne : (verts f).Nonempty := ⟨f ⟨0, by omega⟩, vm f _⟩
  obtain ⟨v, hvC, hv_min⟩ := (verts f).exists_min_image (deg G S) hne
  have h1 : (2 * t + 1) * deg G S v ≤ ∑ u ∈ verts f, deg G S u := by
    calc (2 * t + 1) * deg G S v = (verts f).card * deg G S v := by rw [vc cf.inj]
      _ = ∑ _ ∈ verts f, deg G S v := by simp
      _ ≤ ∑ u ∈ verts f, deg G S u := sum_le_sum hv_min
  exact ⟨v, hvC, h1.trans (odd_girth_deg_bound ht cf hmin)⟩

end OddCycles

end OddTail556
