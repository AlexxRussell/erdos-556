import OddMidBase
import OddMidBridge

/-!
# Dual-Parity `(x, y)`-Path Engine for Voss–Zuluaga (1977)

Proves from first principles on top of `OddMidBridge`:
1. `dual_parity_xy_path_core`: Given a 2-connected graph `H`, distinct vertices `x ≠ y`, `d ≥ 2`,
   and a simple path `P` in `H - y` starting at `x` whose end `v_p` satisfies `¬ H.Adj v_p y`
   and `d ≤ deg H P.toFinset v_p`:
   there exists `w` with `H.Adj w y` and `w ≠ x` such that in `H - y`, either
   - there is a simple `(x, w)`-path of edge-length `≥ 2 * d - 2`, or
   - there are two simple `(x, w)`-paths of opposite parity (each of edge-length `≥ 1`)
     whose edge-lengths sum to `≥ 2 * d - 1`.
2. `dual_parity_xy_path`: For any 2-connected graph `H` on `|W| ≥ 3` vertices, `x ≠ y`, `d ≥ 2`,
   with `d ≤ deg H univ v` for all `v ∉ {x, y}`: either there is a simple `(x, y)`-path of
   edge-length `≥ 2 * d - 2`, or there are opposite-parity simple `(x, y)`-paths whose
   edge-lengths sum to `≥ 2 * d - 1`.
-/

open SimpleGraph Finset OddMid OddMid.Kopylov

namespace OddMidVoss
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

/-! ## 1. Parity Counting Helpers on `Finset ℕ` -/

lemma card_parity_Icc_le (a b r : ℕ) (hab : a ≤ b) :
    2 * ((Finset.Icc a b).filter (fun i => i % 2 = r % 2)).card ≤ b - a + 2 := by
  set S := (Finset.Icc a b).filter (fun i => i % 2 = r % 2)
  have hle : S.card ≤ (Finset.range ((b - a) / 2 + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i - a) / 2) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · intro i hi j hj hij
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi hj
      dsimp at hij; omega
  rw [Finset.card_range] at hle
  omega

lemma card_parity_Icc_le_of_ne_right (a b r : ℕ) (hab : a ≤ b) (hb : b % 2 ≠ r % 2) :
    2 * ((Finset.Icc a b).filter (fun i => i % 2 = r % 2)).card ≤ b - a + 1 := by
  by_cases heq : a = b
  · subst heq
    have hemp : (Finset.Icc a a).filter (fun i => i % 2 = r % 2) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩; omega
    rw [hemp]; simp
  · have hsub : (Finset.Icc a b).filter (fun i => i % 2 = r % 2) ⊆
        (Finset.Icc a (b - 1)).filter (fun i => i % 2 = r % 2) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      refine ⟨⟨hi.1.1, ?_⟩, hi.2⟩
      by_contra hgt; have : i = b := by omega
      subst this; exact hb hi.2
    have h1 := Finset.card_le_card hsub
    have h2 := card_parity_Icc_le a (b - 1) r (by omega)
    omega

lemma card_parity_subset_Icc {I : Finset ℕ} {a b r : ℕ} (hab : a ≤ b)
    (hsub : ∀ i ∈ I, a ≤ i ∧ i ≤ b) (hpar : ∀ i ∈ I, i % 2 = r % 2) :
    2 * I.card ≤ b - a + 2 := by
  have hs : I ⊆ (Finset.Icc a b).filter (fun i => i % 2 = r % 2) := by
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hsub i hi), hpar i hi⟩
  have h1 := Finset.card_le_card hs
  have h2 := card_parity_Icc_le a b r hab
  omega

lemma card_parity_subset_Icc_ne_right {I : Finset ℕ} {a b r : ℕ} (hab : a ≤ b)
    (hsub : ∀ i ∈ I, a ≤ i ∧ i ≤ b) (hpar : ∀ i ∈ I, i % 2 = r % 2) (hb : b % 2 ≠ r % 2) :
    2 * I.card ≤ b - a + 1 := by
  have hs : I ⊆ (Finset.Icc a b).filter (fun i => i % 2 = r % 2) := by
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hsub i hi), hpar i hi⟩
  have h1 := Finset.card_le_card hs
  have h2 := card_parity_Icc_le_of_ne_right a b r hab hb
  omega

/-- General 2-parity upper bound on `I ⊆ [a, b]`: if `m ∈ I` is the largest element of `I`
    with parity `r`, then every element above `m` has parity `r + 1`, giving
    `2 * I.card ≤ (b - a) + (m - a) + 3` (and if `b % 2 = r % 2`, `≤ (b - a) + (m - a) + 2`). -/
lemma card_split_at_max_parity {I : Finset ℕ} {a b m r : ℕ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hsub : ∀ i ∈ I, a ≤ i ∧ i ≤ b)
    (hmax : ∀ i ∈ I, m < i → i % 2 = (r + 1) % 2) :
    2 * I.card ≤ (b - a) + (m - a) + 3 := by
  let I1 := I.filter (fun i => i ≤ m)
  let I2 := I.filter (fun i => m < i)
  have hpart : I = I1 ∪ I2 := by
    ext i; simp only [I1, I2, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hi; by_cases h : i ≤ m; exact .inl ⟨hi, h⟩; exact .inr ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hI1 : I1.card ≤ m - a + 1 := by
    have hs : I1 ⊆ Finset.Icc a m := by
      intro i hi; exact Finset.mem_Icc.mpr ⟨(hsub i (Finset.mem_filter.mp hi).1).1,
        (Finset.mem_filter.mp hi).2⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Icc] at hc; omega
  have hI2 : 2 * I2.card ≤ b - m + 1 := by
    by_cases hmb' : m = b
    · subst hmb'
      have hemp : I2 = ∅ := by
        ext i; simp only [I2, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hi, hgt⟩; have := (hsub i hi).2; omega
      rw [hemp]; simp
    · have := card_parity_subset_Icc (I := I2) (a := m + 1) (b := b) (r := r + 1) (by omega)
        (fun i hi => ⟨by have := (Finset.mem_filter.mp hi).2; omega,
          (hsub i (Finset.mem_filter.mp hi).1).2⟩)
        (fun i hi => hmax i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  omega

/-! ## 2. Path Predicate and Basic Gluing Helpers -/

/-- A simple `(x, w)`-path in `H` avoiding a forbidden vertex `y`, of edge-length `len`
    (so `L.length = len + 1`). -/
def AvoidPath {W : Type} (H : SimpleGraph W) (y x w : W) (L : List W) : Prop :=
  IsSimplePath H L ∧ y ∉ L ∧ ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = w

lemma avoidPath_reverse {W : Type} {H : SimpleGraph W} {y x w : W} {L : List W}
    (h : AvoidPath H y x w L) : AvoidPath H y w x L.reverse := by
  obtain ⟨hp, hy, hne, hhd, htl⟩ := h
  refine ⟨isSimplePath_reverse hp, by simpa using hy, by simpa using hne, ?_, ?_⟩
  · simpa [List.head_reverse] using htl
  · simpa [List.getLast_reverse] using hhd

lemma avoidPath_len_pos {W : Type} {H : SimpleGraph W} {y x w : W} {L : List W}
    (h : AvoidPath H y x w L) (hne : x ≠ w) : 2 ≤ L.length := by
  obtain ⟨_, _, hLne, hhd, htl⟩ := h
  by_contra hlt
  have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hLne; omega
  have heq : L.head hLne = L.getLast hLne := by
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
  exact hne (hhd.symm.trans (heq.trans htl))

/-- Simple `(x, y)`-path in `H` (without avoiding any vertex). -/
def XYPath {W : Type} (H : SimpleGraph W) (x y : W) (L : List W) : Prop :=
  IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = y

lemma xyPath_append_end {W : Type} {H : SimpleGraph W} {x w y : W} {L : List W}
    (h : AvoidPath H y x w L) (hwy : H.Adj w y) :
    XYPath H x y (L ++ [y]) := by
  obtain ⟨hp, hy, hne, hhd, htl⟩ := h
  have hnd : (L ++ [y]).Nodup :=
    List.nodup_append.mpr ⟨hp.1, List.nodup_singleton _,
      fun a ha b hb hab => hy (by rw [List.mem_singleton.mp hb] at hab; exact hab ▸ ha)⟩
  have hch : (L ++ [y]).IsChain H.Adj := by
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L).mp hp.2 i hlt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : i + 1 - L.length = 0 := by omega
      have hil : L[i]'(by omega) = L.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      simp only [h0, List.getElem_singleton, hil, htl]
      exact hwy
  refine ⟨⟨hnd, hch⟩, by simp, ?_, by simp⟩
  rw [List.head_append_of_ne_nil hne]; exact hhd

/-- Join two completely vertex-disjoint simple paths `A` and `B` via an edge `A.last ~ B.head`. -/
lemma isSimplePath_append_edge {W : Type} {H : SimpleGraph W} {A B : List W}
    (hA : IsSimplePath H A) (hB : IsSimplePath H B)
    (hneA : A ≠ []) (hneB : B ≠ [])
    (hedge : H.Adj (A.getLast hneA) (B.head hneB))
    (hdisj : ∀ z ∈ A, z ∉ B) :
    IsSimplePath H (A ++ B) := by
  refine ⟨List.nodup_append.mpr ⟨hA.1, hB.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact (isChain_iff_get A).mp hA.2 i h1
  · by_cases h2 : i + 1 = A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hAl : A[i]'(by omega) = A.getLast hneA := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hBh : B[i + 1 - A.length]'(by omega) = B.head hneB := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hAl, hBh]; exact hedge
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (isChain_iff_get B).mp hB.2 (i - A.length) (by omega)
      have hidx : i + 1 - A.length = i - A.length + 1 := by omega
      simpa [hidx] using hstep

/-- Slice `P` backwards from index `b` down to `a` (`a ≤ b < P.length`). -/
def sliceBwd {W : Type} (P : List W) (a b : ℕ) : List W :=
  (sliceFwd P a b).reverse

lemma sliceBwd_length {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceBwd P a b).length = b - a + 1 := by
  simp only [sliceBwd, List.length_reverse, sliceFwd_length hab hb]

lemma sliceBwd_isSimplePath {W : Type} {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePath H P) {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsSimplePath H (sliceBwd P a b) :=
  isSimplePath_reverse (sliceFwd_isSimplePath hP hab hb)

lemma mem_sliceBwd_iff {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
    {x : W} :
    x ∈ sliceBwd P a b ↔ ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < P.length, P[i]'hi = x := by
  simp only [sliceBwd, List.mem_reverse, mem_sliceFwd_iff hab hb]

lemma sliceFwd_ne_nil {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    sliceFwd P a b ≠ [] := by
  intro h; have := congrArg List.length h
  rw [sliceFwd_length hab hb, List.length_nil] at this; omega

lemma sliceBwd_ne_nil {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    sliceBwd P a b ≠ [] := by
  simp [sliceBwd, sliceFwd_ne_nil hab hb]

lemma sliceFwd_head {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).head (sliceFwd_ne_nil hab hb) = P[a]'(by omega) := by
  rw [List.head_eq_getElem_zero, sliceFwd_getElem hab hb]; simp

lemma sliceFwd_getLast {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).getLast (sliceFwd_ne_nil hab hb) = P[b]'hb := by
  rw [List.getLast_eq_getElem, sliceFwd_getElem hab hb]
  congr 1; rw [sliceFwd_length hab hb]; omega

lemma sliceBwd_head {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceBwd P a b).head (sliceBwd_ne_nil hab hb) = P[b]'hb := by
  simp only [sliceBwd, List.head_reverse, sliceFwd_getLast hab hb]

lemma sliceBwd_getLast {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceBwd P a b).getLast (sliceBwd_ne_nil hab hb) = P[a]'(by omega) := by
  simp only [sliceBwd, List.getLast_reverse, sliceFwd_head hab hb]

/-! ## 3. Two-Path Swap Induction for Subcase 2B (`two_disjoint_paths_of_bridge_chain`) -/

/-- From a minimal bridge chain `cs` spanning `[j, r₀]` (`0 < j ≤ r₀ < P.length - 1`) and a path `R`
    from `y` to `P[j]` whose vertices (other than `P[j]`) are disjoint from `P` and from all
    internal vertices of `cs`, builds two completely vertex-disjoint simple paths `U` and `L`
    in `H - y` such that:
    - `{U.head, L.head} = {P[0], R[1]}`,
    - `U.last = P[cs.last.b]`, `L.last = P[r₀]`,
    - `(U.length - 1) + (L.length - 1) ≥ 1`,
    - every `P[idx] ∈ L` has `idx ≤ r₀`,
    - every `P[idx] ∈ U` has `idx ≤ r₀ ∨ idx = cs.last.b`. -/
lemma two_disjoint_paths_of_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    {P R : List W} {y : W} {j r₀ : ℕ}
    (hP : IsSimplePath H P) (hyP : y ∉ P)
    (_hj0 : 0 < j) (hjr : j ≤ r₀) (hr0 : r₀ + 1 < P.length)
    (hR : IsSimplePath H R) (hRlen : 2 ≤ R.length)
    (hRstart : R[0]'(by omega) = y)
    (hRend : R[R.length - 1]'(by omega) = P[j]'(by omega))
    (hRint : ∀ (q : ℕ) (hq : q + 1 < R.length), R[q]'(by omega) ∉ P)
    (cs : List (Bridge H P)) (hne : 0 < cs.length)
    (hstart : cs[0].a < j) (hend : r₀ < cs[cs.length - 1].b)
    (hmono : ∀ (t : ℕ) (ht : t + 1 < cs.length),
      cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b)
    (hskip : ∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a)
    (h2bd : ∀ (h2 : 1 < cs.length), j ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ r₀)
    (hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (_hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (_hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
      (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega))
    (hB_disj_R : ∀ (t : ℕ) (ht : t < cs.length) (q : ℕ), 0 < q →
      ∀ (_hq : q + 1 < (cs[t]'ht).path.length), (cs[t]'ht).path[q]'(by omega) ∉ R) :
    ∃ U L : List W,
      IsSimplePath H U ∧ IsSimplePath H L ∧
      y ∉ U ∧ y ∉ L ∧
      ∃ hUne : U ≠ [], ∃ hLne : L ≠ [],
      ((U.head hUne = P[0]'(by omega) ∧ L.head hLne = R[1]'(by omega) ∧ 2 ≤ U.length) ∨
       (U.head hUne = R[1]'(by omega) ∧ L.head hLne = P[0]'(by omega) ∧ 2 ≤ L.length)) ∧
      U.getLast hUne = P[cs[cs.length - 1].b]'(cs[cs.length - 1].hb) ∧
      L.getLast hLne = P[r₀]'(by omega) ∧
      (∀ z ∈ U, z ∉ L) ∧
      (∀ (idx : ℕ) (hidx : idx < P.length), r₀ < idx → P[idx]'hidx ∉ L) ∧
      (∀ (idx : ℕ) (hidx : idx < P.length), r₀ < idx → idx ≠ cs[cs.length - 1].b →
        P[idx]'hidx ∉ U) := by
  let Rtail := R.tail
  have hRt_len : Rtail.length = R.length - 1 := List.length_tail
  have hRt_ne : Rtail ≠ [] := by
    intro h; have := congrArg List.length h; rw [hRt_len, List.length_nil] at this; omega
  have hRt_p : IsSimplePath H Rtail := ⟨hR.1.tail, hR.2.tail⟩
  have hRt_head : Rtail.head hRt_ne = R[1]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [Rtail]
  have hRt_last : Rtail.getLast hRt_ne = P[j]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [Rtail, List.getElem_tail, List.length_tail]
    convert hRend using 2; omega
  have hy_not_Rt : y ∉ Rtail := by
    intro hmem
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    simp only [Rtail, List.getElem_tail, List.length_tail] at hk hkeq
    have hEq : R[k + 1]'(by omega) = R[0]'(by omega) := hkeq.trans hRstart.symm
    have hfin : (⟨k + 1, by omega⟩ : Fin R.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hR.1 hEq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hRt_mem_R : ∀ z ∈ Rtail, z ∈ R := fun z hz => List.mem_of_mem_tail hz
  have hR_inter_P : ∀ z ∈ R, z ∈ P → z = P[j]'(by omega) := by
    intro z hzR hzP
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hzR
    by_cases hql : q + 1 < R.length
    · exact (hRint q hql hzP).elim
    · have : q = R.length - 1 := by omega
      subst this; exact hRend
  -- Helper: `cs[0].b > j` and `cs[t].b` is strictly increasing, so `cs[t].b > j` for all `t`!
  have hb_gt_j : ∀ (t : ℕ) (ht : t < cs.length), j < (cs[t]'ht).b := by
    intro t
    induction t with
    | zero =>
      intro ht0
      by_cases h1 : 1 < cs.length
      · have h1a := (h2bd h1).1
        have hm0 := (hmono 0 h1).2.1; dsimp at hm0
        omega
      · have heq : 0 = cs.length - 1 := by omega
        have hB : cs[0]'ht0 = cs[cs.length - 1]'(by omega) := by congr 1
        rw [hB]; omega
    | succ t ih =>
      intro ht1
      have hprev := ih (by omega)
      have hm := (hmono t ht1).2.2
      omega
  -- Helper: for all `t < cs.length - 1`, `cs[t].b ≤ r₀`!
  have hb_le_r0 : ∀ (t : ℕ) (ht : t + 1 < cs.length), (cs[t]'(by omega)).b ≤ r₀ := by
    have hrec : ∀ d : ℕ, ∀ (t : ℕ) (ht : t + 2 + d = cs.length), (cs[t]'(by omega)).b ≤ r₀ := by
      intro d
      induction d with
      | zero =>
        intro t ht
        have h2 : 1 < cs.length := by omega
        have hle := (h2bd h2).2
        have hB : cs[t]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1; omega
        rw [hB]; exact hle
      | succ d ih =>
        intro t ht
        have hnext := ih (t + 1) (by omega)
        have hm := (hmono t (by omega)).2.2
        omega
    intro t ht
    exact hrec (cs.length - (t + 2)) t (by omega)
  let target (t : ℕ) : ℕ :=
    if ht : t + 1 < cs.length then (cs[t + 1]'ht).a else r₀
  have htarget_lt : ∀ (t : ℕ) (ht : t < cs.length), target t < (cs[t]'ht).b := by
    intro t ht
    dsimp only [target]
    split_ifs with h1
    · exact (hmono t h1).2.1
    · have hB : cs[t]'ht = cs[cs.length - 1]'(by omega) := by congr 1; omega
      rw [hB]; exact hend
  have htarget_ge_j : j ≤ target 0 := by
    dsimp only [target]
    split_ifs with h1
    · exact (h2bd h1).1
    · exact hjr
  have htarget_step : ∀ (t : ℕ) (ht : t + 1 < cs.length), (cs[t]'(by omega)).b ≤ target (t + 1) := by
    intro t ht
    dsimp only [target]
    split_ifs with h2
    · exact hskip t h2
    · exact hb_le_r0 t ht
  -- `InUsed t bound x`: vertex `x` lies in `P[0..bound]`, `Rtail`, or internal vertices of bridges `0..t`.
  let InUsed (t : ℕ) (bound : ℕ) (x : W) : Prop :=
    (∃ i ≤ bound, ∃ hi : i < P.length, P[i]'hi = x) ∨
    x ∈ Rtail ∨
    (∃ u ≤ t, ∃ hu : u < cs.length, ∃ q : ℕ, 0 < q ∧ ∃ hq : q + 1 < (cs[u]'hu).path.length,
      (cs[u]'hu).path[q]'(by omega) = x)
  have hP_not_inUsed : ∀ (t bound idx : ℕ) (hidx : idx < P.length),
      j < idx → bound < idx → ¬ InUsed t bound (P[idx]'hidx) := by
    intro t bound idx hidx hj_lt hbd_lt hmem
    rcases hmem with ⟨i, hi_le, hi_lt, heq⟩ | hRmem | ⟨u, _, hu, q, hq1, hq2, heq⟩
    · have hfin : (⟨i, hi_lt⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
        List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · have hEq := hR_inter_P _ (hRt_mem_R _ hRmem) (List.getElem_mem hidx)
      have hfin : (⟨idx, hidx⟩ : Fin P.length) = ⟨j, by omega⟩ :=
        List.nodup_iff_injective_get.mp hP.1 hEq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exact (cs[u]'hu).hint q hq1 hq2 (heq ▸ List.getElem_mem hidx)
  have hB_not_inUsed : ∀ (t bound : ℕ) (ht1 : t + 1 < cs.length)
      (q : ℕ) (hq1 : 0 < q) (hq2 : q + 1 < (cs[t + 1]'ht1).path.length),
      ¬ InUsed t bound ((cs[t + 1]'ht1).path[q]'(by omega)) := by
    intro t bound ht1 q hq1 hq2 hmem
    rcases hmem with ⟨i, _, hi_lt, heq⟩ | hRmem | ⟨u, hu_le, hu, q0, hq0a, hq0b, heq⟩
    · exact (cs[t + 1]'ht1).hint q hq1 hq2 (heq ▸ List.getElem_mem hi_lt)
    · exact hB_disj_R (t + 1) ht1 q hq1 hq2 (hRt_mem_R _ hRmem)
    · exact hdisj u (t + 1) hu ht1 (by omega) q0 hq0a hq0b q hq1 hq2 heq
  have hy_not_inUsed : ∀ (t bound : ℕ), ¬ InUsed t bound y := by
    intro t bound hmem
    rcases hmem with ⟨i, _, hi_lt, heq⟩ | hRmem | ⟨u, _, hu, q, hq1, hq2, heq⟩
    · exact hyP (heq ▸ List.getElem_mem hi_lt)
    · exact hy_not_Rt hRmem
    · exact hB_disj_R u hu q hq1 hq2 (heq.symm ▸ hRstart ▸ List.getElem_mem (by omega : 0 < R.length))
  -- Inductive swap invariant over `t = 0 .. cs.length - 1`!
  have hind : ∀ (t : ℕ) (ht : t < cs.length),
      ∃ U L : List W,
        IsSimplePath H U ∧ IsSimplePath H L ∧
        ∃ hUne : U ≠ [], ∃ hLne : L ≠ [],
        ((U.head hUne = P[0]'(by omega) ∧ L.head hLne = R[1]'(by omega) ∧ 2 ≤ U.length) ∨
         (U.head hUne = R[1]'(by omega) ∧ L.head hLne = P[0]'(by omega) ∧ 2 ≤ L.length)) ∧
        U.getLast hUne = P[(cs[t]'ht).b]'(cs[t]'ht).hb ∧
        L.getLast hLne = P[target t]'(by have := htarget_lt t ht; have := (cs[t]'ht).hb; omega) ∧
        (∀ z ∈ U, z ∉ L) ∧
        (∀ z ∈ U, InUsed t (cs[t]'ht).b z) ∧
        (∀ z ∈ L, InUsed t (cs[t]'ht).b z) ∧
        (t = cs.length - 1 → ∀ (idx : ℕ) (hidx : idx < P.length), r₀ < idx → P[idx]'hidx ∉ L) ∧
        (t = cs.length - 1 → ∀ (idx : ℕ) (hidx : idx < P.length), r₀ < idx →
          idx ≠ (cs[t]'ht).b → P[idx]'hidx ∉ U) := by
    intro t
    induction t with
    | zero =>
      intro ht0
      let B0 := cs[0]'ht0
      have hB0_a : B0.a = (cs[0]'ht0).a := rfl
      have hB0_b : B0.b = (cs[0]'ht0).b := rfl
      have hB0_plen : 2 ≤ B0.path.length := B0.hlen
      have hB0_plen_eq : B0.path.length = (cs[0]'ht0).path.length := rfl
      have hB0a_lt : B0.a < P.length := by have := B0.ha; have := B0.hb; omega
      let U1 := sliceFwd P 0 B0.a
      let U := U1 ++ B0.path.tail
      have hU1p := sliceFwd_isSimplePath hP (a := 0) (b := B0.a) (by omega) hB0a_lt
      have hU1ne := sliceFwd_ne_nil (P := P) (a := 0) (b := B0.a) (by omega) hB0a_lt
      have hU1len : U1.length = B0.a + 1 := by
        simpa [U1] using sliceFwd_length (P := P) (a := 0) (b := B0.a) (by omega) hB0a_lt
      have hB0ne : B0.path ≠ [] := by intro h; have := B0.hlen; rw [h] at this; simp at this
      have hU_join : U1.getLast hU1ne = B0.path.head hB0ne := by
        rw [sliceFwd_getLast (by omega) hB0a_lt, List.head_eq_getElem_zero]; exact B0.hstart.symm
      have hU_disj : ∀ x ∈ U1, x ∈ B0.path.tail → False := by
        intro x hx1 hx2
        obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hx1
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hx2
        simp only [List.getElem_tail, List.length_tail] at hq hqeq
        by_cases hqend : q + 1 = B0.path.length - 1
        · have hEq : P[B0.b]'B0.hb = P[i]'hiP := by rw [← B0.hend, ← hqeq]; congr 1; omega
          have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨i, hiP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; have := B0.ha; omega
        · exact B0.hint (q + 1) (by omega) (by omega) (hqeq.symm ▸ List.getElem_mem hiP)
      have hUp : IsSimplePath H U := isSimplePath_append_tail hU1p B0.hpath hU1ne hB0ne hU_join hU_disj
      have hUlen : 2 ≤ U.length := by
        have htl := @List.length_tail W B0.path
        simp only [U, List.length_append]; omega
      have hUne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen
      have ht0_lt : target 0 < P.length := by have := htarget_lt 0 ht0; have := B0.hb; omega
      let seg0 := sliceFwd P j (target 0)
      let L := Rtail ++ seg0.tail
      have hseg0p := sliceFwd_isSimplePath hP htarget_ge_j ht0_lt
      have hseg0ne := sliceFwd_ne_nil (P := P) htarget_ge_j ht0_lt
      have hL_join : Rtail.getLast hRt_ne = seg0.head hseg0ne := by
        rw [hRt_last, sliceFwd_head htarget_ge_j ht0_lt]
      have hL_disj : ∀ x ∈ Rtail, x ∈ seg0.tail → False := by
        intro x hxR hxS
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hxS
        simp only [List.getElem_tail, List.length_tail] at hq hqeq
        rw [sliceFwd_getElem htarget_ge_j ht0_lt] at hqeq
        have hEq := hR_inter_P x (hRt_mem_R x hxR) (hqeq ▸ List.getElem_mem _)
        have hEq2 : P[j + (q + 1)]'(by rw [sliceFwd_length htarget_ge_j ht0_lt] at hq; omega) =
            P[j]'(by omega) := hqeq.trans hEq
        have hfin : (⟨j + (q + 1), by rw [sliceFwd_length htarget_ge_j ht0_lt] at hq; omega⟩ : Fin P.length) =
            ⟨j, by omega⟩ := List.nodup_iff_injective_get.mp hP.1 hEq2
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hLp : IsSimplePath H L := isSimplePath_append_tail hRt_p hseg0p hRt_ne hseg0ne hL_join hL_disj
      have hLne : L ≠ [] := by simp [L, hRt_ne]
      have hU_head : U.head hUne = P[0]'(by omega) := by
        rw [List.head_append_of_ne_nil hU1ne, sliceFwd_head (by omega) hB0a_lt]
      have hL_head : L.head hLne = R[1]'(by omega) := by
        rw [List.head_append_of_ne_nil hRt_ne, hRt_head]
      have hU_last : U.getLast hUne = P[B0.b]'B0.hb := by
        have hBt_ne : B0.path.tail ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_tail, List.length_nil] at this; omega
        rw [List.getLast_append_of_ne_nil _ hBt_ne, List.getLast_eq_getElem]
        simp only [List.getElem_tail, List.length_tail]
        have hidx : B0.path.length - 1 - 1 + 1 = B0.path.length - 1 := by have := B0.hlen; omega
        have h1 : B0.path[B0.path.length - 1 - 1 + 1]'(by have := B0.hlen; omega) =
            B0.path[B0.path.length - 1]'(by have := B0.hlen; omega) := by congr 1
        rw [h1, B0.hend]
      have hL_last : L.getLast hLne = P[target 0]'ht0_lt := by
        by_cases hst0 : seg0.tail = []
        · have hjeq : j = target 0 := by
            have := congrArg List.length hst0
            rw [List.length_tail, sliceFwd_length htarget_ge_j ht0_lt, List.length_nil] at this; omega
          simp only [L, hst0, List.append_nil]; rw [hRt_last]; congr 1
        · rw [List.getLast_append_of_ne_nil _ hst0, List.getLast_eq_getElem]
          simp only [List.getElem_tail, List.length_tail]
          rw [sliceFwd_getElem htarget_ge_j ht0_lt]
          congr 1; rw [sliceFwd_length htarget_ge_j ht0_lt]
          have : 0 < seg0.tail.length := List.length_pos_iff.mpr hst0
          rw [List.length_tail, sliceFwd_length htarget_ge_j ht0_lt] at this; omega
      refine ⟨U, L, hUp, hLp, hUne, hLne, .inl ⟨hU_head, hL_head, hUlen⟩, hU_last, hL_last, ?_, ?_, ?_, ?_, ?_⟩
      · -- `U` and `L` are completely disjoint!
        intro z hzU hzL
        rcases List.mem_append.mp hzU with hzU1 | hzB0
        · obtain ⟨iU, _, hiUa, hiUP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hzU1
          rcases List.mem_append.mp hzL with hzR | hzS
          · have hEq := hR_inter_P _ (hRt_mem_R _ hzR) (List.getElem_mem hiUP)
            have hfin : (⟨iU, hiUP⟩ : Fin P.length) = ⟨j, by omega⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
          · obtain ⟨iL, hiLj, _, hiLP, hEq⟩ := (mem_sliceFwd_iff htarget_ge_j ht0_lt).mp (List.mem_of_mem_tail hzS)
            have hfin : (⟨iL, hiLP⟩ : Fin P.length) = ⟨iU, hiUP⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB0
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B0.path.length - 1
          · have hz_eq : z = P[B0.b]'B0.hb := by rw [← hqeq, ← B0.hend]; congr 1
            subst hz_eq
            rcases List.mem_append.mp hzL with hzR | hzS
            · have hEq := hR_inter_P _ (hRt_mem_R _ hzR) (List.getElem_mem B0.hb)
              have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨j, by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; have := hb_gt_j 0 ht0; omega
            · obtain ⟨iL, _, hiLt, hiLP, hEq⟩ := (mem_sliceFwd_iff htarget_ge_j ht0_lt).mp (List.mem_of_mem_tail hzS)
              have hfin : (⟨iL, hiLP⟩ : Fin P.length) = ⟨B0.b, B0.hb⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; have := htarget_lt 0 ht0; omega
          · rcases List.mem_append.mp hzL with hzR | hzS
            · exact hB_disj_R 0 ht0 (q + 1) (by omega) (by omega) (hqeq ▸ hRt_mem_R _ hzR)
            · obtain ⟨iL, _, _, hiLP, hEq⟩ := (mem_sliceFwd_iff htarget_ge_j ht0_lt).mp (List.mem_of_mem_tail hzS)
              exact B0.hint (q + 1) (by omega) (by omega) (hqeq ▸ hEq ▸ List.getElem_mem hiLP)
      · -- `U ⊆ InUsed 0 B0.b`
        intro z hzU
        rcases List.mem_append.mp hzU with hzU1 | hzB0
        · obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hzU1
          exact .inl ⟨i, by have := B0.ha; omega, hiP, rfl⟩
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB0
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B0.path.length - 1
          · exact .inl ⟨B0.b, le_refl _, B0.hb, by rw [← B0.hend, ← hqeq]; congr 1; omega⟩
          · exact .inr (.inr ⟨0, le_refl _, ht0, q + 1, by omega, by omega, hqeq⟩)
      · -- `L ⊆ InUsed 0 B0.b`
        intro z hzL
        rcases List.mem_append.mp hzL with hzR | hzS
        · exact .inr (.inl hzR)
        · obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_j ht0_lt).mp (List.mem_of_mem_tail hzS)
          exact .inl ⟨i, by have := htarget_lt 0 ht0; omega, hiP, rfl⟩
      · -- If `0 = cs.length - 1`, `P[idx]` (`idx > r₀`) is not in `L`
        intro hlast idx hidx hgt hzL
        have ht0_eq : target 0 = r₀ := by dsimp only [target]; rw [dif_neg (by omega)]
        rcases List.mem_append.mp hzL with hzR | hzS
        · have hEq := hR_inter_P _ (hRt_mem_R _ hzR) (List.getElem_mem hidx)
          have hfin : (⟨idx, hidx⟩ : Fin P.length) = ⟨j, by omega⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · obtain ⟨i, _, hit, hiP, hEq⟩ := (mem_sliceFwd_iff htarget_ge_j ht0_lt).mp (List.mem_of_mem_tail hzS)
          have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
      · -- If `0 = cs.length - 1`, `P[idx]` (`idx > r₀, idx ≠ B0.b`) is not in `U`
        intro hlast idx hidx hgt hne_b hzU
        rcases List.mem_append.mp hzU with hzU1 | hzB0
        · obtain ⟨i, _, hia, hiP, hEq⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hzU1
          have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB0
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B0.path.length - 1
          · have hEq : P[B0.b]'B0.hb = P[idx]'hidx := by rw [← B0.hend, ← hqeq]; congr 1; omega
            have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; exact hne_b this.symm
          · exact B0.hint (q + 1) (by omega) (by omega) (hqeq.symm ▸ List.getElem_mem hidx)
    | succ t ih =>
      intro ht1
      obtain ⟨U, L, hUp, hLp, hUne, hLne, hheads, hUend, hLend, hULdisj, hUused, hLused, _, _⟩ :=
        ih (by omega)
      let Bt := cs[t]'(by omega)
      let B1 := cs[t + 1]'ht1
      have hBt_b : Bt.b = (cs[t]'(by omega)).b := rfl
      have hB1_a : B1.a = (cs[t + 1]'ht1).a := rfl
      have hB1_b : B1.b = (cs[t + 1]'ht1).b := rfl
      have hB1_plen : 2 ≤ B1.path.length := B1.hlen
      have hB1_plen_eq : B1.path.length = (cs[t + 1]'ht1).path.length := rfl
      have hBt_lt_B1 : Bt.b < B1.b := (hmono t ht1).2.2
      have hBt_gt_j : j < Bt.b := hb_gt_j t (by omega)
      have hB1_gt_j : j < B1.b := hb_gt_j (t + 1) ht1
      have hBt_le_r0 : Bt.b ≤ r₀ := hb_le_r0 t ht1
      have htarg_t_eq : target t = B1.a := by dsimp only [target]; rw [dif_pos ht1]
      have hBt_le_targ1 : Bt.b ≤ target (t + 1) := htarget_step t ht1
      have htarg1_lt_B1 : target (t + 1) < B1.b := htarget_lt (t + 1) ht1
      have htarg1_lt_P : target (t + 1) < P.length := by have := B1.hb; omega
      let U' := L ++ B1.path.tail
      let seg := sliceFwd P Bt.b (target (t + 1))
      let L' := U ++ seg.tail
      have hB1ne : B1.path ≠ [] := by intro h; have := B1.hlen; rw [h] at this; simp at this
      have hsegp := sliceFwd_isSimplePath hP hBt_le_targ1 htarg1_lt_P
      have hsegne := sliceFwd_ne_nil (P := P) hBt_le_targ1 htarg1_lt_P
      have hU'_join : L.getLast hLne = B1.path.head hB1ne := by
        rw [hLend, List.head_eq_getElem_zero, B1.hstart]; congr 1
      have hU'_disj : ∀ x ∈ L, x ∈ B1.path.tail → False := by
        intro x hxL hxB
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hxB
        simp only [List.getElem_tail, List.length_tail] at hq hqeq
        by_cases hqend : q + 1 = B1.path.length - 1
        · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hqeq, ← B1.hend]; congr 1
          exact hP_not_inUsed t Bt.b B1.b B1.hb hB1_gt_j hBt_lt_B1 (hx_eq ▸ hLused x hxL)
        · exact hB_not_inUsed t Bt.b ht1 (q + 1) (by omega) (by omega) (hqeq ▸ hLused x hxL)
      have hU'p : IsSimplePath H U' := isSimplePath_append_tail hLp B1.hpath hLne hB1ne hU'_join hU'_disj
      have hL'_join : U.getLast hUne = seg.head hsegne := by
        rw [hUend, sliceFwd_head hBt_le_targ1 htarg1_lt_P]
      have hL'_disj : ∀ x ∈ U, x ∈ seg.tail → False := by
        intro x hxU hxS
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hxS
        simp only [List.getElem_tail, List.length_tail] at hq hqeq
        rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hqeq
        have hidx_lt : Bt.b + (q + 1) < P.length := by
          rw [sliceFwd_length hBt_le_targ1 htarg1_lt_P] at hq; omega
        exact hP_not_inUsed t Bt.b (Bt.b + (q + 1)) hidx_lt (by omega) (by omega) (hqeq ▸ hUused x hxU)
      have hL'p : IsSimplePath H L' := isSimplePath_append_tail hUp hsegp hUne hsegne hL'_join hL'_disj
      have hU'ne : U' ≠ [] := by simp [U', hLne]
      have hL'ne : L' ≠ [] := by simp [L', hUne]
      have hU'_head : U'.head hU'ne = L.head hLne := List.head_append_of_ne_nil hLne
      have hL'_head : L'.head hL'ne = U.head hUne := List.head_append_of_ne_nil hUne
      have hU'_last : U'.getLast hU'ne = P[B1.b]'B1.hb := by
        have hB1t_ne : B1.path.tail ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_tail, List.length_nil] at this; omega
        rw [List.getLast_append_of_ne_nil _ hB1t_ne, List.getLast_eq_getElem]
        simp only [List.getElem_tail, List.length_tail]
        have h1 : B1.path[B1.path.length - 1 - 1 + 1]'(by have := B1.hlen; omega) =
            B1.path[B1.path.length - 1]'(by have := B1.hlen; omega) := by congr 1; have := B1.hlen; omega
        rw [h1, B1.hend]
      have hL'_last : L'.getLast hL'ne = P[target (t + 1)]'htarg1_lt_P := by
        by_cases hst : seg.tail = []
        · have heq : Bt.b = target (t + 1) := by
            have := congrArg List.length hst
            rw [List.length_tail, sliceFwd_length hBt_le_targ1 htarg1_lt_P, List.length_nil] at this; omega
          simp only [L', hst, List.append_nil]; rw [hUend]; congr 1
        · rw [List.getLast_append_of_ne_nil _ hst, List.getLast_eq_getElem]
          simp only [List.getElem_tail, List.length_tail]
          rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
          congr 1; rw [sliceFwd_length hBt_le_targ1 htarg1_lt_P]
          have : 0 < seg.tail.length := List.length_pos_iff.mpr hst
          rw [List.length_tail, sliceFwd_length hBt_le_targ1 htarg1_lt_P] at this; omega
      have hheads' :
          (U'.head hU'ne = P[0]'(by omega) ∧ L'.head hL'ne = R[1]'(by omega) ∧ 2 ≤ U'.length) ∨
          (U'.head hU'ne = R[1]'(by omega) ∧ L'.head hL'ne = P[0]'(by omega) ∧ 2 ≤ L'.length) := by
        rcases hheads with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact .inr ⟨hU'_head.trans h2, hL'_head.trans h1, by simp only [L', List.length_append]; omega⟩
        · exact .inl ⟨hU'_head.trans h2, hL'_head.trans h1, by simp only [U', List.length_append]; omega⟩
      refine ⟨U', L', hU'p, hL'p, hU'ne, hL'ne, hheads', hU'_last, hL'_last, ?_, ?_, ?_, ?_, ?_⟩
      · -- Disjointness of `U'` and `L'`
        intro z hzU' hzL'
        rcases List.mem_append.mp hzU' with hzL | hzB1 <;> rcases List.mem_append.mp hzL' with hzU | hzS
        · exact hULdisj z hzU hzL
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzS
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hqeq
          have hidx_lt : Bt.b + (q + 1) < P.length := by
            rw [sliceFwd_length hBt_le_targ1 htarg1_lt_P] at hq; omega
          exact hP_not_inUsed t Bt.b (Bt.b + (q + 1)) hidx_lt (by omega) (by omega) (hqeq ▸ hLused z hzL)
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB1
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B1.path.length - 1
          · have hz_eq : z = P[B1.b]'B1.hb := by rw [← hqeq, ← B1.hend]; congr 1
            exact hP_not_inUsed t Bt.b B1.b B1.hb hB1_gt_j hBt_lt_B1 (hz_eq ▸ hUused z hzU)
          · exact hB_not_inUsed t Bt.b ht1 (q + 1) (by omega) (by omega) (hqeq ▸ hUused z hzU)
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB1
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          obtain ⟨i, _, hit, hiP, hEq⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp (List.mem_of_mem_tail hzS)
          by_cases hqend : q + 1 = B1.path.length - 1
          · have hEq2 : P[B1.b]'B1.hb = P[i]'hiP := by rw [← B1.hend, hEq, ← hqeq]; congr 1; omega
            have hfin : (⟨B1.b, B1.hb⟩ : Fin P.length) = ⟨i, hiP⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq2
            have := congrArg Fin.val hfin; dsimp at this; omega
          · exact B1.hint (q + 1) (by omega) (by omega) (hqeq ▸ hEq ▸ List.getElem_mem hiP)
      · -- `U' ⊆ InUsed (t + 1) B1.b`
        intro z hzU'
        rcases List.mem_append.mp hzU' with hzL | hzB1
        · rcases hLused z hzL with ⟨i, hi_le, hiP, rfl⟩ | hzR | ⟨u, hu_le, hu, q, hq1, hq2, rfl⟩
          · exact .inl ⟨i, by omega, hiP, rfl⟩
          · exact .inr (.inl hzR)
          · exact .inr (.inr ⟨u, by omega, hu, q, hq1, hq2, rfl⟩)
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB1
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B1.path.length - 1
          · exact .inl ⟨B1.b, le_refl _, B1.hb, by rw [← B1.hend, ← hqeq]; congr 1; omega⟩
          · exact .inr (.inr ⟨t + 1, le_refl _, ht1, q + 1, by omega, by omega, hqeq⟩)
      · -- `L' ⊆ InUsed (t + 1) B1.b`
        intro z hzL'
        rcases List.mem_append.mp hzL' with hzU | hzS
        · rcases hUused z hzU with ⟨i, hi_le, hiP, rfl⟩ | hzR | ⟨u, hu_le, hu, q, hq1, hq2, rfl⟩
          · exact .inl ⟨i, by omega, hiP, rfl⟩
          · exact .inr (.inl hzR)
          · exact .inr (.inr ⟨u, by omega, hu, q, hq1, hq2, rfl⟩)
        · obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp (List.mem_of_mem_tail hzS)
          exact .inl ⟨i, by omega, hiP, rfl⟩
      · -- If `t + 1 = cs.length - 1`, `P[idx]` (`idx > r₀`) is not in `L'`
        intro hlast idx hidx hgt hzL'
        have htarg_eq : target (t + 1) = r₀ := by dsimp only [target]; rw [dif_neg (by omega)]
        rcases List.mem_append.mp hzL' with hzU | hzS
        · exact hP_not_inUsed t Bt.b idx hidx (by omega) (by omega) (hUused _ hzU)
        · obtain ⟨i, _, hit, hiP, hEq⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp (List.mem_of_mem_tail hzS)
          have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
      · -- If `t + 1 = cs.length - 1`, `P[idx]` (`idx > r₀, idx ≠ B1.b`) is not in `U'`
        intro hlast idx hidx hgt hne_b hzU'
        rcases List.mem_append.mp hzU' with hzL | hzB1
        · exact hP_not_inUsed t Bt.b idx hidx (by omega) (by omega) (hLused _ hzL)
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzB1
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          by_cases hqend : q + 1 = B1.path.length - 1
          · have hEq : P[B1.b]'B1.hb = P[idx]'hidx := by rw [← B1.hend, ← hqeq]; congr 1; omega
            have hfin : (⟨B1.b, B1.hb⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; exact hne_b this.symm
          · exact B1.hint (q + 1) (by omega) (by omega) (hqeq.symm ▸ List.getElem_mem hidx)
  obtain ⟨U, L, hUp, hLp, hUne, hLne, hheads, hUend, hLend, hULdisj, hUused, hLused, hLno, hUno⟩ :=
    hind (cs.length - 1) (by omega)
  have htarg_last : target (cs.length - 1) = r₀ := by dsimp only [target]; rw [dif_neg (by omega)]
  refine ⟨U, L, hUp, hLp,
    fun hy => hy_not_inUsed (cs.length - 1) (cs[cs.length - 1]'(by omega)).b (hUused y hy),
    fun hy => hy_not_inUsed (cs.length - 1) (cs[cs.length - 1]'(by omega)).b (hLused y hy),
    hUne, hLne, hheads, hUend, by simpa [htarg_last] using hLend, hULdisj,
    hLno rfl, hUno rfl⟩

/-! ## 4. Core Dual-Parity `(x, w)`-Path Engine (`dual_parity_xy_path_core`) -/

/-- Helper: given a path `P` in `H` (`y ∉ P`) and `h2c : IsTwoConnected H`, there exists a simple
    path `R` from `y` to `P[j]` (`1 ≤ j < P.length`) internally disjoint from `P`, maximizing `j`. -/
lemma exists_max_R_path {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P) (hPlen : 2 ≤ P.length)
    {y : W} (hyP : y ∉ P) :
    ∃ (j : ℕ) (_ : 0 < j) (hj2 : j < P.length) (R : List W),
      IsSimplePath H R ∧ ∃ hRlen : 2 ≤ R.length,
      R[0]'(by omega) = y ∧ R[R.length - 1]'(by omega) = P[j]'hj2 ∧
      (∀ (q : ℕ) (hq : q + 1 < R.length), R[q]'(by omega) ∉ P) ∧
      (∀ (j' : ℕ) (hj' : j' < P.length) (R' : List W),
        IsSimplePath H R' → ∀ hR'len : 2 ≤ R'.length,
        R'[0]'(by omega) = y → R'[R'.length - 1]'(by omega) = P[j']'hj' →
        (∀ (q : ℕ) (hq : q + 1 < R'.length), R'[q]'(by omega) ∉ P) → j' ≤ j) := by
  classical
  have hy_ne0 : y ≠ P[0]'(by omega) := fun h => hyP (h ▸ List.getElem_mem _)
  have hlast_ne0 : P[P.length - 1]'(by omega) ≠ P[0]'(by omega) := by
    intro h
    have hfin : (⟨P.length - 1, by omega⟩ : Fin P.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 h
    have := congrArg Fin.val hfin; dsimp at this; omega
  obtain ⟨Q0, hQ0p, h0notQ, hQ0ne, hQ0hd, hQ0tl⟩ :=
    h2c.2 (P[0]'(by omega)) y (P[P.length - 1]'(by omega)) hy_ne0 hlast_ne0
  have hex_hit : ∃ q : ℕ, ∃ hq : q < Q0.length, Q0[q]'hq ∈ P :=
    ⟨Q0.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQ0ne) (by omega), by
      rw [← List.getLast_eq_getElem hQ0ne, hQ0tl]; exact List.getElem_mem _⟩
  let q0 := Nat.find hex_hit
  obtain ⟨hq0_lt, hQ0_in⟩ := Nat.find_spec hex_hit
  have hq0_pos : 0 < q0 := by
    by_contra h0
    have hEq : Q0[q0]'hq0_lt = y := by
      rw [show Q0[q0]'hq0_lt = Q0[0]'(by omega) by congr 1; omega]
      simpa [List.head_eq_getElem_zero] using hQ0hd
    exact hyP (hEq ▸ hQ0_in)
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp hQ0_in
  have hj0_pos : 0 < j0 := by
    by_contra h0
    apply h0notQ
    have : P[0]'(by omega) = Q0[q0]'hq0_lt := by
      rw [← hj0_eq]; congr 1; omega
    rw [this]; exact List.getElem_mem hq0_lt
  let R0 := sliceFwd Q0 0 q0
  have hR0_len : 2 ≤ R0.length := by rw [sliceFwd_length (by omega) hq0_lt]; omega
  let validJ : Finset ℕ := (Finset.range P.length).filter (fun j =>
    0 < j ∧ ∃ hj : j < P.length, ∃ R : List W,
      IsSimplePath H R ∧ ∃ hRlen : 2 ≤ R.length,
      R[0]'(by omega) = y ∧ R[R.length - 1]'(by omega) = P[j]'hj ∧
      (∀ (q : ℕ) (hq : q + 1 < R.length), R[q]'(by omega) ∉ P))
  have hj0_mem : j0 ∈ validJ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, hj0_pos, hj0_lt, R0,
      sliceFwd_isSimplePath hQ0p (by omega) hq0_lt, hR0_len, ?_, ?_, ?_⟩
    · rw [sliceFwd_getElem (by omega) hq0_lt]; simpa [List.head_eq_getElem_zero] using hQ0hd
    · rw [sliceFwd_getElem (by omega) hq0_lt]
      have hidx : 0 + (R0.length - 1) = q0 := by rw [sliceFwd_length (by omega) hq0_lt]; omega
      simpa [hidx] using hj0_eq.symm
    · intro q hq hmemP
      rw [sliceFwd_getElem (by omega) hq0_lt] at hmemP
      rw [sliceFwd_length (by omega) hq0_lt] at hq
      exact Nat.find_min hex_hit (by omega : 0 + q < q0) ⟨by omega, hmemP⟩
  let j := validJ.max' ⟨j0, hj0_mem⟩
  have hj_mem : j ∈ validJ := Finset.max'_mem validJ ⟨j0, hj0_mem⟩
  obtain ⟨_, hj_pos, hj_lt, R, hRp, hRlen, hRhd, hRtl, hRint⟩ := Finset.mem_filter.mp hj_mem
  refine ⟨j, hj_pos, hj_lt, R, hRp, hRlen, hRhd, hRtl, hRint, ?_⟩
  intro j' hj' R' hR'p hR'len hR'hd hR'tl hR'int
  by_cases hj'0 : j' = 0
  · omega
  · exact Finset.le_max' validJ j'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', by omega, hj', R',
        hR'p, hR'len, hR'hd, hR'tl, hR'int⟩)

/-- **Core Dual-Parity Engine:**
    In a 2-connected graph `H` with `x ≠ y` and `d ≥ 2`, let `P` be a simple path in `H - y`
    starting at `x` whose end `v_p` satisfies `¬ H.Adj v_p y` and `d ≤ deg H P.toFinset v_p`.
    Then there exists `w ≠ x` with `H.Adj w y` such that in `H - y`, either
    - there is a simple `(x, w)`-path of edge-length `≥ 2 * d - 2`, or
    - there are two simple `(x, w)`-paths of opposite parity (each of edge-length `≥ 1`)
      whose edge-lengths sum to `≥ 2 * d - 1`. -/
theorem dual_parity_xy_path_core {W : Type} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {x y : W} {d : ℕ} (hd : 2 ≤ d)
    {P : List W} (hP : IsSimplePath H P) (hyP : y ∉ P)
    (hPne : P ≠ []) (hP0 : P.head hPne = x)
    (hny : ¬ H.Adj (P.getLast hPne) y)
    (hdeg : d ≤ deg H P.toFinset (P.getLast hPne)) :
    ∃ w : W, H.Adj w y ∧ w ≠ x ∧
      ((∃ L : List W, AvoidPath H y x w L ∧ 2 * d - 2 ≤ L.length - 1) ∨
       (∃ L₁ L₂ : List W, AvoidPath H y x w L₁ ∧ AvoidPath H y x w L₂ ∧
         2 ≤ L₁.length ∧ 2 ≤ L₂.length ∧
         (L₁.length - 1) % 2 ≠ (L₂.length - 1) % 2 ∧
         2 * d - 1 ≤ (L₁.length - 1) + (L₂.length - 1))) := by
  classical
  have hPpos : 0 < P.length := List.length_pos_iff.mpr hPne
  let p := P.length - 1
  have hp_eq : P.length = p + 1 := by omega
  have hvp_eq : P.getLast hPne = P[p]'(by omega) := List.getLast_eq_getElem hPne
  have hx_eq : P[0]'(by omega) = x := by simpa [List.head_eq_getElem_zero] using hP0
  let I : Finset ℕ := (Finset.range p).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[p]'(by omega)) (P[i]'hi))
  have hI_card : I.card = deg H P.toFinset (P.getLast hPne) := by
    unfold deg; rw [hvp_eq]
    refine Finset.card_bij (fun i hi => P[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩
    · intro i1 hi1 i2 hi2 heq
      have h1 : i1 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1; omega
      have h2 : i2 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1; omega
      exact congrArg Fin.val (List.nodup_iff_injective_get.mp hP.1 heq : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩)
    · intro w hw
      obtain ⟨hwP, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwP)
      have hip : i < p := by
        by_contra hge
        have : i = p := by omega
        subst this; exact H.loopless.irrefl _ hadj
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hip, hi, hadj⟩, rfl⟩
  have hI_ge_d : d ≤ I.card := by omega
  have hp_ge_d : d ≤ p := by
    have hle : I.card ≤ p := by simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range p))
    omega
  have hPlen : 2 ≤ P.length := by omega
  have hpm1_mem : p - 1 ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    have hstep := (isChain_iff_get P).mp hP.2 (p - 1) (by omega)
    have h1 : p - 1 + 1 = p := by omega
    simpa [h1] using hstep.symm
  -- Find `R` from `y` to `P[j]` (`1 ≤ j ≤ p`) internally disjoint from `P`, maximizing `j`.
  obtain ⟨j, hj_pos, hj_lt, R, hRp, hRlen, hRstart, hRend, hRint, hj_max⟩ :=
    exists_max_R_path h2c hP hPlen hyP
  let w := R[1]'(by omega)
  have hwy : H.Adj w y := by
    have := (isChain_iff_get R).mp hRp.2 0 (by omega)
    simpa [w, hRstart] using this.symm
  have hw_ne_x : w ≠ x := by
    rw [← hx_eq]
    by_cases hR2 : R.length = 2
    · have hwj : w = P[j]'hj_lt := by
        dsimp only [w]; convert hRend using 2; omega
      rw [hwj]; intro heq
      have hfin : (⟨j, hj_lt⟩ : Fin P.length) = ⟨0, by omega⟩ :=
        List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · intro heq; exact hRint 1 (by omega) (heq ▸ List.getElem_mem _)
  let Rtail := R.tail
  have hRt_len : Rtail.length = R.length - 1 := List.length_tail
  have hRt_ne : Rtail ≠ [] := by
    intro h; have := congrArg List.length h; rw [hRt_len, List.length_nil] at this; omega
  have hRt_p : IsSimplePath H Rtail := ⟨hRp.1.tail, hRp.2.tail⟩
  have hRt_head : Rtail.head hRt_ne = w := by rw [List.head_eq_getElem_zero]; simp [Rtail, w]
  have hRt_last : Rtail.getLast hRt_ne = P[j]'hj_lt := by
    rw [List.getLast_eq_getElem]; simp only [Rtail, List.getElem_tail, List.length_tail]
    convert hRend using 2; omega
  have hy_not_Rt : y ∉ Rtail := by
    intro hmem
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    simp only [Rtail, List.getElem_tail, List.length_tail] at hk hkeq
    have hEq : R[k + 1]'(by omega) = R[0]'(by omega) := hkeq.trans hRstart.symm
    have hfin : (⟨k + 1, by omega⟩ : Fin R.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hRp.1 hEq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hRt_disj_P : ∀ z ∈ Rtail, z ∈ P → z = P[j]'hj_lt := by
    intro z hzRt hzP
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_tail hzRt)
    by_cases hql : q + 1 < R.length
    · exact (hRint q hql hzP).elim
    · have : q = R.length - 1 := by omega
      subst this; exact hRend
  refine ⟨w, hwy, hw_ne_x, ?_⟩
  -- **Branch 1: `j = p`!**
  by_cases hjp : j = p
  · have hR3 : 3 ≤ R.length := by
      by_contra hlt
      have h2 : R.length = 2 := by omega
      have hstep := (isChain_iff_get R).mp hRp.2 0 (by omega)
      have h1 : R[1]'(by omega) = P[p]'(by omega) := by
        calc R[1]'(by omega) = R[R.length - 1]'(by omega) := by congr 1; omega
          _ = P[j]'hj_lt := hRend
          _ = P[p]'(by omega) := by congr 1
      rw [hRstart, h1] at hstep
      exact hny (hvp_eq ▸ hstep.symm)
    -- `Rrev = Rtail.reverse` goes from `P[p]` to `w`, avoiding `y` and disjoint from `P` except `P[p]`.
    have hPj_Pp : P[j]'hj_lt = P[p]'(by omega) := by congr 1
    let Rrev := Rtail.reverse
    have hRr_ne : Rrev ≠ [] := by simpa [Rrev] using hRt_ne
    have hRr_p : IsSimplePath H Rrev := isSimplePath_reverse hRt_p
    have hRr_hd : Rrev.head hRr_ne = P[p]'(by omega) := by
      simp only [Rrev, List.head_reverse, hRt_last, hPj_Pp]
    have hRr_tl : Rrev.getLast hRr_ne = w := by
      simp only [Rrev, List.getLast_reverse, hRt_head]
    have hRr_tail_not_P : ∀ z ∈ Rrev.tail, z ∉ P := by
      intro z hzR hzP
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hzR
      simp only [List.getElem_tail, List.length_tail] at hk hkeq
      have hzm : z ∈ Rtail := List.mem_reverse.mp (List.mem_of_mem_tail hzR)
      have hzEq := hRt_disj_P z hzm hzP
      have hEq : Rrev[k + 1]'(by omega) = Rrev[0]'(by omega) := by
        rw [hkeq, hzEq, hPj_Pp, ← hRr_hd, List.head_eq_getElem_zero hRr_ne]
      have hfin : (⟨k + 1, by omega⟩ : Fin Rrev.length) = ⟨0, by omega⟩ :=
        List.nodup_iff_injective_get.mp hRr_p.1 hEq
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hy_not_Rr : y ∉ Rrev := by simpa [Rrev] using hy_not_Rt
    -- Main path `Lfull = P ++ Rrev.tail` has edge-length `p + (R.length - 2)`!
    have hLfull : AvoidPath H y x w (P ++ Rrev.tail) := by
      refine ⟨isSimplePath_append_tail hP hRr_p hPne hRr_ne (hvp_eq.trans hRr_hd.symm)
        (fun z hzP hzR => hRr_tail_not_P z hzR hzP), ?_, by simp [hPne], ?_, ?_⟩
      · intro hy; rcases List.mem_append.mp hy with h1 | h2
        · exact hyP h1
        · exact hy_not_Rr (List.mem_of_mem_tail h2)
      · rw [List.head_append_of_ne_nil hPne, hP0]
      · have hne_t : Rrev.tail ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [Rrev, List.length_tail, List.length_reverse, hRt_len, List.length_nil] at this; omega
        rw [List.getLast_append_of_ne_nil _ hne_t, List.getLast_tail, hRr_tl]
    have hLfull_len : (P ++ Rrev.tail).length = p + R.length - 1 := by
      simp only [Rrev, List.length_append, List.length_tail, List.length_reverse, hRt_len]; omega
    by_cases hsame : ∃ i ∈ I, i % 2 = p % 2
    · right
      let Ieven := I.filter (fun i => i % 2 = p % 2)
      have hIe_ne : Ieven.Nonempty := by
        obtain ⟨i, hi, hpar⟩ := hsame; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
      let m := Ieven.max' hIe_ne
      have hm_mem : m ∈ Ieven := Finset.max'_mem Ieven hIe_ne
      have hm_I : m ∈ I := (Finset.mem_filter.mp hm_mem).1
      have hm_par : m % 2 = p % 2 := (Finset.mem_filter.mp hm_mem).2
      have hm_lt : m < p := Finset.mem_range.mp (Finset.mem_filter.mp hm_I).1
      obtain ⟨_, hm_P, hm_adj⟩ := Finset.mem_filter.mp hm_I
      have hI_bd : 2 * I.card ≤ p + m + 2 := by
        have h := card_split_at_max_parity (I := I) (a := 0) (b := p - 1) (m := m) (r := p)
          (by omega) (by omega)
          (fun i hi => ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩)
          (fun i hi hgt => by
            by_contra hne
            have hi_mem : i ∈ Ieven := Finset.mem_filter.mpr ⟨hi, by omega⟩
            have := Finset.le_max' Ieven i hi_mem; omega)
        omega
      -- Shortcut path `Lshort = sliceFwd P 0 m ++ Rrev` (since `P[m] ~ P[p] = Rrev.head`)!
      let A := sliceFwd P 0 m
      have hAp := sliceFwd_isSimplePath hP (a := 0) (b := m) (by omega) hm_P
      have hAne := sliceFwd_ne_nil (P := P) (a := 0) (b := m) (by omega) hm_P
      have hLshort_p : IsSimplePath H (A ++ Rrev) := by
        apply isSimplePath_append_edge hAp hRr_p hAne hRr_ne
        · rw [sliceFwd_getLast (by omega) hm_P, hRr_hd]; exact hm_adj.symm
        · intro z hzA hzR
          obtain ⟨i, _, him, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hm_P).mp hzA
          have hzEq := hRt_disj_P _ (List.mem_reverse.mp hzR) (List.getElem_mem hiP)
          rw [hPj_Pp] at hzEq
          have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hzEq
          have := congrArg Fin.val hfin; dsimp at this; omega
      have hLshort : AvoidPath H y x w (A ++ Rrev) := by
        refine ⟨hLshort_p, ?_, List.append_ne_nil_of_left_ne_nil hAne _, ?_, ?_⟩
        · intro hy; rcases List.mem_append.mp hy with h1 | h2
          · obtain ⟨i, _, _, hiP, hEq⟩ := (mem_sliceFwd_iff (by omega) hm_P).mp h1
            exact hyP (hEq ▸ List.getElem_mem hiP)
          · exact hy_not_Rr h2
        · rw [List.head_append_of_ne_nil hAne, sliceFwd_head (by omega) hm_P, hx_eq]
        · rw [List.getLast_append_of_ne_nil _ hRr_ne, hRr_tl]
      have hLshort_len : (A ++ Rrev).length = m + R.length := by
        have hAlen : A.length = m + 1 := sliceFwd_length (by omega) hm_P
        simp only [Rrev, List.length_append, hAlen, List.length_reverse, hRt_len]; omega
      exact ⟨P ++ Rrev.tail, A ++ Rrev, hLfull, hLshort, by omega, by omega, by omega, by omega⟩
    · left
      push Not at hsame
      have hI_bd : 2 * I.card ≤ p + 1 := by
        have h := card_parity_subset_Icc (I := I) (a := 0) (b := p - 1) (r := p + 1) (by omega)
          (fun i hi => ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩)
          (fun i hi => by have := hsame i hi; omega)
        omega
      exact ⟨P ++ Rrev.tail, hLfull, by omega⟩
  -- **Branch 2: `1 ≤ j < p`!**
  have hj_lt_p : j < p := by omega
  let Rrev := Rtail.reverse
  have hRr_ne : Rrev ≠ [] := by simpa [Rrev] using hRt_ne
  have hRr_p : IsSimplePath H Rrev := isSimplePath_reverse hRt_p
  have hRr_hd : Rrev.head hRr_ne = P[j]'hj_lt := by
    simp only [Rrev, List.head_reverse, hRt_last]
  have hRr_tl : Rrev.getLast hRr_ne = w := by
    simp only [Rrev, List.getLast_reverse, hRt_head]
  have hy_not_Rr : y ∉ Rrev := by simpa [Rrev] using hy_not_Rt
  have hRr_tail_not_P : ∀ z ∈ Rrev.tail, z ∉ P := by
    intro z hzR hzP
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hzR
    simp only [List.getElem_tail, List.length_tail] at hk hkeq
    have hzEq := hRt_disj_P z (List.mem_reverse.mp (List.mem_of_mem_tail hzR)) hzP
    have hEq : Rrev[k + 1]'(by omega) = Rrev[0]'(by omega) := by
      rw [hkeq, hzEq, ← List.head_eq_getElem_zero hRr_ne, hRr_hd]
    have hfin : (⟨k + 1, by omega⟩ : Fin Rrev.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hRr_p.1 hEq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hI_ne : I.Nonempty := ⟨p - 1, hpm1_mem⟩
  let r₀ := I.min' hI_ne
  have hr0_mem : r₀ ∈ I := Finset.min'_mem I hI_ne
  have hr0_le : ∀ i ∈ I, r₀ ≤ i := fun i hi => Finset.min'_le I i hi
  -- **Subcase 2A: `r₀ < j`!**
  by_cases h2A : r₀ < j
  · let Ilo := I.filter (fun i => i < j)
    let Ihi := I.filter (fun i => j ≤ i)
    have hIlo_ne : Ilo.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr0_mem, h2A⟩⟩
    have hI_split : I.card = Ilo.card + Ihi.card := by
      have hpart : I = Ilo ∪ Ihi := by
        ext i; simp only [Ilo, Ihi, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hi; by_cases h : i < j; exact .inl ⟨hi, h⟩; exact .inr ⟨hi, by omega⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hdisj : Disjoint Ilo Ihi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    -- Helper: for any `i ∈ Ilo`, build `Q_i = sliceFwd P 0 i ++ sliceBwd P j p ++ Rrev.tail`
    -- of length `i + 1 + (p - j + 1) + (R.length - 2) = i + p - j + R.length`!
    have hbuild_Qi : ∀ i ∈ Ilo, ∃ L : List W, AvoidPath H y x w L ∧
        L.length - 1 = i + 1 + (p - j) + (R.length - 2) := by
      intro i hi
      obtain ⟨hiI, hij⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hiP, hadj_i⟩ := Finset.mem_filter.mp hiI
      let A := sliceFwd P 0 i
      let B := sliceBwd P j p
      have hAp := sliceFwd_isSimplePath hP (a := 0) (b := i) (by omega) hiP
      have hBp := sliceBwd_isSimplePath hP (a := j) (b := p) (by omega) (by omega)
      have hAne := sliceFwd_ne_nil (P := P) (a := 0) (b := i) (by omega) hiP
      have hBne := sliceBwd_ne_nil (P := P) (a := j) (b := p) (by omega) (by omega)
      have hABp : IsSimplePath H (A ++ B) := by
        apply isSimplePath_append_edge hAp hBp hAne hBne
        · rw [sliceFwd_getLast (by omega) hiP, sliceBwd_head (by omega) (by omega)]; exact hadj_i.symm
        · intro z hzA hzB
          obtain ⟨a, _, hai, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) hiP).mp hzA
          obtain ⟨b, hbj, _, hbP, hEq⟩ := (mem_sliceBwd_iff (by omega) (by omega)).mp hzB
          have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
      have hABne : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hAne _
      have hAB_last : (A ++ B).getLast hABne = P[j]'hj_lt := by
        rw [List.getLast_append_of_ne_nil _ hBne, sliceBwd_getLast (by omega) (by omega)]
      have hLp : IsSimplePath H ((A ++ B) ++ Rrev.tail) := by
        apply isSimplePath_append_tail hABp hRr_p hABne hRr_ne (hAB_last.trans hRr_hd.symm)
        intro z hzAB hzR
        apply hRr_tail_not_P z hzR
        rcases List.mem_append.mp hzAB with hzA | hzB
        · obtain ⟨a, _, _, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) hiP).mp hzA
          exact List.getElem_mem haP
        · obtain ⟨b, _, _, hbP, rfl⟩ := (mem_sliceBwd_iff (by omega) (by omega)).mp hzB
          exact List.getElem_mem hbP
      refine ⟨(A ++ B) ++ Rrev.tail, ⟨hLp, ?_, List.append_ne_nil_of_left_ne_nil hABne _, ?_, ?_⟩, ?_⟩
      · intro hy; rcases List.mem_append.mp hy with h1 | h2
        · rcases List.mem_append.mp h1 with hA | hB
          · obtain ⟨a, _, _, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hiP).mp hA
            exact hyP (hEq ▸ List.getElem_mem haP)
          · obtain ⟨b, _, _, hbP, hEq⟩ := (mem_sliceBwd_iff (by omega) (by omega)).mp hB
            exact hyP (hEq ▸ List.getElem_mem hbP)
        · exact hy_not_Rr (List.mem_of_mem_tail h2)
      · rw [List.head_append_of_ne_nil hABne, List.head_append_of_ne_nil hAne,
            sliceFwd_head (by omega) hiP, hx_eq]
      · by_cases hRt0 : Rrev.tail = []
        · have hR2 : R.length = 2 := by
            have := congrArg List.length hRt0
            simp only [Rrev, List.length_tail, List.length_reverse, hRt_len, List.length_nil] at this; omega
          have hwj : w = P[j]'hj_lt := by
            dsimp only [w]; convert hRend using 2; omega
          simp only [hRt0, List.append_nil]; rw [hAB_last, hwj]
        · rw [List.getLast_append_of_ne_nil _ hRt0, List.getLast_tail, hRr_tl]
      · have hAlen : A.length = i + 1 := sliceFwd_length (by omega) hiP
        have hBlen : B.length = p - j + 1 := sliceBwd_length (by omega) (by omega)
        simp only [Rrev, List.length_append, hAlen, hBlen,
          List.length_tail, List.length_reverse, hRt_len]
        omega
    let u := Ilo.max' hIlo_ne
    have hu_mem : u ∈ Ilo := Finset.max'_mem Ilo hIlo_ne
    have hu_lt_j : u < j := (Finset.mem_filter.mp hu_mem).2
    have hu_le : ∀ i ∈ Ilo, i ≤ u := fun i hi => Finset.le_max' Ilo i hi
    -- Does `Ilo` have both parities?
    by_cases hIlo_both : ∃ i ∈ Ilo, i % 2 ≠ u % 2
    · right
      let Ilo_opp := Ilo.filter (fun i => i % 2 ≠ u % 2)
      have hopp_ne : Ilo_opp.Nonempty := by
        obtain ⟨i, hi, hpar⟩ := hIlo_both; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
      let w0 := Ilo_opp.max' hopp_ne
      have hw0_mem : w0 ∈ Ilo_opp := Finset.max'_mem Ilo_opp hopp_ne
      have hw0_Ilo : w0 ∈ Ilo := (Finset.mem_filter.mp hw0_mem).1
      have hw0_par : w0 % 2 ≠ u % 2 := (Finset.mem_filter.mp hw0_mem).2
      have hw0_le_u : w0 ≤ u := hu_le w0 hw0_Ilo
      have hIlo_bd : 2 * Ilo.card ≤ u + w0 + 3 := by
        have h := card_split_at_max_parity (I := Ilo) (a := 0) (b := u) (m := w0) (r := w0)
          (by omega) hw0_le_u
          (fun i hi => ⟨by omega, hu_le i hi⟩)
          (fun i hi hgt => by
            by_contra hne
            have : i ∈ Ilo_opp := Finset.mem_filter.mpr ⟨hi, by omega⟩
            have := Finset.le_max' Ilo_opp i this; omega)
        omega
      have hIhi_bd : Ihi.card ≤ p - j := by
        have hs : Ihi ⊆ Finset.Ico j p := by
          intro i hi
          obtain ⟨hiI, hji⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_Ico.mpr ⟨hji, Finset.mem_range.mp (Finset.mem_filter.mp hiI).1⟩
        simpa [Nat.card_Ico] using Finset.card_le_card hs
      obtain ⟨Lu, hLu, hLu_len⟩ := hbuild_Qi u hu_mem
      obtain ⟨Lw, hLw, hLw_len⟩ := hbuild_Qi w0 hw0_Ilo
      exact ⟨Lu, Lw, hLu, hLw, by omega, by omega, by omega, by omega⟩
    · -- All elements of `Ilo` have the SAME parity `u % 2`!
      push Not at hIlo_both
      have hIlo_bd : 2 * Ilo.card ≤ u + 2 := by
        have h := card_parity_subset_Icc (I := Ilo) (a := 0) (b := u) (r := u) (by omega)
          (fun i hi => ⟨by omega, hu_le i hi⟩) (fun i hi => hIlo_both i hi)
        omega
      by_cases hIhi_same : ∃ i ∈ Ihi, i % 2 = p % 2
      · right
        let Ihi_p := Ihi.filter (fun i => i % 2 = p % 2)
        have hIp_ne : Ihi_p.Nonempty := by
          obtain ⟨i, hi, hpar⟩ := hIhi_same; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
        let m := Ihi_p.max' hIp_ne
        have hm_mem : m ∈ Ihi_p := Finset.max'_mem Ihi_p hIp_ne
        have hm_Ihi : m ∈ Ihi := (Finset.mem_filter.mp hm_mem).1
        have hm_par : m % 2 = p % 2 := (Finset.mem_filter.mp hm_mem).2
        obtain ⟨hm_I, hm_ge_j⟩ := Finset.mem_filter.mp hm_Ihi
        obtain ⟨hm_rng, hm_P, hadj_m⟩ := Finset.mem_filter.mp hm_I
        have hm_lt_p : m < p := Finset.mem_range.mp hm_rng
        have hIhi_bd : 2 * Ihi.card ≤ p + m - 2 * j + 2 := by
          have h := card_split_at_max_parity (I := Ihi) (a := j) (b := p - 1) (m := m) (r := p)
            hm_ge_j (by omega)
            (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
              by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega⟩)
            (fun i hi hgt => by
              by_contra hne
              have : i ∈ Ihi_p := Finset.mem_filter.mpr ⟨hi, by omega⟩
              have := Finset.le_max' Ihi_p i this; omega)
          omega
        -- Build `Q_{u, m} = sliceFwd P 0 u ++ [P[p]] ++ sliceBwd P j m ++ Rrev.tail`!
        obtain ⟨hu_I, _⟩ := Finset.mem_filter.mp hu_mem
        obtain ⟨_, hu_P, hadj_u⟩ := Finset.mem_filter.mp hu_I
        let A := sliceFwd P 0 u
        let B := sliceBwd P j m
        have hAp := sliceFwd_isSimplePath hP (a := 0) (b := u) (by omega) hu_P
        have hBp := sliceBwd_isSimplePath hP (a := j) (b := m) hm_ge_j hm_P
        have hAne := sliceFwd_ne_nil (P := P) (a := 0) (b := u) (by omega) hu_P
        have hBne := sliceBwd_ne_nil (P := P) (a := j) (b := m) hm_ge_j hm_P
        have hPp_p : IsSimplePath H ([P[p]'(by omega)]) := ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        have hAP_p : IsSimplePath H (A ++ [P[p]'(by omega)]) := by
          apply isSimplePath_append_edge hAp hPp_p hAne (by simp)
          · rw [sliceFwd_getLast (by omega) hu_P]; simpa using hadj_u.symm
          · intro z hzA hzP
            rw [List.mem_singleton.mp hzP] at hzA
            obtain ⟨a, _, hau, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hu_P).mp hzA
            have hfin : (⟨a, haP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
        have hAPne : A ++ [P[p]'(by omega)] ≠ [] := by simp
        have hAPB_p : IsSimplePath H ((A ++ [P[p]'(by omega)]) ++ B) := by
          apply isSimplePath_append_edge hAP_p hBp hAPne hBne
          · rw [List.getLast_append_singleton, sliceBwd_head hm_ge_j hm_P]; exact hadj_m
          · intro z hzAP hzB
            obtain ⟨b, hbj, hbm, hbP, hEq⟩ := (mem_sliceBwd_iff hm_ge_j hm_P).mp hzB
            rcases List.mem_append.mp hzAP with hzA | hzP
            · obtain ⟨a, _, hau, haP, hEqA⟩ := (mem_sliceFwd_iff (by omega) hu_P).mp hzA
              have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ :=
                List.nodup_iff_injective_get.mp hP.1 (hEq.trans hEqA.symm)
              have := congrArg Fin.val hfin; dsimp at this; omega
            · rw [List.mem_singleton.mp hzP] at hEq
              have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; omega
        have hAPBne : (A ++ [P[p]'(by omega)]) ++ B ≠ [] := by simp
        have hAPB_last : ((A ++ [P[p]'(by omega)]) ++ B).getLast hAPBne = P[j]'hj_lt := by
          rw [List.getLast_append_of_ne_nil _ hBne, sliceBwd_getLast hm_ge_j hm_P]
        let Qum := ((A ++ [P[p]'(by omega)]) ++ B) ++ Rrev.tail
        have hQum_p : IsSimplePath H Qum := by
          apply isSimplePath_append_tail hAPB_p hRr_p hAPBne hRr_ne (hAPB_last.trans hRr_hd.symm)
          intro z hz hzR
          apply hRr_tail_not_P z hzR
          rcases List.mem_append.mp hz with hzAP | hzB
          · rcases List.mem_append.mp hzAP with hzA | hzP
            · obtain ⟨a, _, _, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) hu_P).mp hzA
              exact List.getElem_mem haP
            · rw [List.mem_singleton.mp hzP]; exact List.getElem_mem _
          · obtain ⟨b, _, _, hbP, rfl⟩ := (mem_sliceBwd_iff hm_ge_j hm_P).mp hzB
            exact List.getElem_mem hbP
        have hQum : AvoidPath H y x w Qum := by
          refine ⟨hQum_p, ?_, by simp [Qum], ?_, ?_⟩
          · intro hy; rcases List.mem_append.mp hy with h1 | h2
            · rcases List.mem_append.mp h1 with hAP | hB
              · rcases List.mem_append.mp hAP with hA | hP'
                · obtain ⟨a, _, _, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hu_P).mp hA
                  exact hyP (hEq ▸ List.getElem_mem haP)
                · exact hyP ((List.mem_singleton.mp hP') ▸ List.getElem_mem _)
              · obtain ⟨b, _, _, hbP, hEq⟩ := (mem_sliceBwd_iff hm_ge_j hm_P).mp hB
                exact hyP (hEq ▸ List.getElem_mem hbP)
            · exact hy_not_Rr (List.mem_of_mem_tail h2)
          · simp only [Qum]
            rw [List.head_append_of_ne_nil hAPBne, List.head_append_of_ne_nil hAPne,
                List.head_append_of_ne_nil hAne, sliceFwd_head (by omega) hu_P, hx_eq]
          · simp only [Qum]
            by_cases hRt0 : Rrev.tail = []
            · have hR2 : R.length = 2 := by
                have := congrArg List.length hRt0
                simp only [Rrev, List.length_tail, List.length_reverse, hRt_len, List.length_nil] at this; omega
              have hwj : w = P[j]'hj_lt := by
                dsimp only [w]; convert hRend using 2; omega
              simp only [hRt0, List.append_nil]; rw [hAPB_last, hwj]
            · rw [List.getLast_append_of_ne_nil _ hRt0, List.getLast_tail, hRr_tl]
        have hQum_len : Qum.length - 1 = u + 2 + (m - j) + (R.length - 2) := by
          have hAlen : A.length = u + 1 := sliceFwd_length (by omega) hu_P
          have hBlen : B.length = m - j + 1 := sliceBwd_length hm_ge_j hm_P
          simp only [Qum, Rrev, List.length_append, List.length_singleton,
            hAlen, hBlen, List.length_tail, List.length_reverse, hRt_len]
          omega
        obtain ⟨Lu, hLu, hLu_len⟩ := hbuild_Qi u hu_mem
        exact ⟨Lu, Qum, hLu, hQum, by omega, by omega, by omega, by omega⟩
      · -- All of `Ihi` has parity `(p + 1) % 2`!
        left
        push Not at hIhi_same
        have hIhi_bd : 2 * Ihi.card ≤ p - j + 1 := by
          have h := card_parity_subset_Icc (I := Ihi) (a := j) (b := p - 1) (r := p + 1) (by omega)
            (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
              by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega⟩)
            (fun i hi => by have := hIhi_same i hi; omega)
          omega
        obtain ⟨Lu, hLu, hLu_len⟩ := hbuild_Qi u hu_mem
        exact ⟨Lu, hLu, by omega⟩
  -- **Subcase 2B: `j ≤ r₀`!**
  · have hjr : j ≤ r₀ := by omega
    have hr0_lt : r₀ + 1 < P.length := by
      -- Since `I.card ≥ d ≥ 2` and `I ⊆ range p`, `r₀ = min I ≤ p - 2`!
      have hne_pm1 : ∃ i ∈ I, i ≠ p - 1 := by
        by_contra hall; push Not at hall
        have hsub : I ⊆ {p - 1} := fun i hi => Finset.mem_singleton.mpr (hall i hi)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨i, hiI, hine⟩ := hne_pm1
      have hilt : i < p := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
      have hle := hr0_le i hiI
      omega
    obtain ⟨cs, hcs_ne, hcs_start, hcs_end, hcs_mono, hcs_skip, hcs_2bd, hcs_disj⟩ :=
      exists_minimal_bridge_chain h2c hP hj_pos hjr hr0_lt
    -- Helper: `cs[t].b > j` for every `t < cs.length`!
    have hcs_b_gt_j : ∀ (t : ℕ) (ht : t < cs.length), j < (cs[t]'ht).b := by
      intro t
      induction t with
      | zero =>
        intro ht0
        by_cases h1 : 1 < cs.length
        · have h1a := (hcs_2bd h1).1; have hm0 := (hcs_mono 0 h1).2.1; dsimp at hm0; omega
        · have hB : cs[0]'ht0 = cs[cs.length - 1]'(by omega) := by congr 1; omega
          rw [hB]; omega
      | succ t ih =>
        intro ht1; have := ih (by omega); have := (hcs_mono t ht1).2.2; omega
    -- No internal vertex of any bridge in `cs` can lie in `R` (else contradicts maximality of `j`)!
    have hB_disj_R : ∀ (t : ℕ) (ht : t < cs.length) (q : ℕ), 0 < q →
        ∀ (_hq : q + 1 < (cs[t]'ht).path.length), (cs[t]'ht).path[q]'(by omega) ∉ R := by
      intro t ht q hq1 hq2 hmemR
      obtain ⟨qR, hqR_lt, hqR_eq⟩ := List.mem_iff_getElem.mp hmemR
      have hqR_not_end : qR + 1 < R.length := by
        by_contra hge
        have : qR = R.length - 1 := by omega
        subst this
        have hEq : (cs[t]'ht).path[q]'(by omega) = P[j]'hj_lt := hqR_eq.symm.trans hRend
        exact (cs[t]'ht).hint q hq1 hq2 (hEq ▸ List.getElem_mem hj_lt)
      -- Concatenate `R[0..qR]` with `B[q..last]`, simplify to a simple path from `y` to `P[cs[t].b]`!
      let L1 := sliceFwd R 0 qR
      let L2 := sliceFwd (cs[t]'ht).path q ((cs[t]'ht).path.length - 1)
      have hL1p := sliceFwd_isSimplePath hRp (a := 0) (b := qR) (by omega) hqR_lt
      have hL2p := sliceFwd_isSimplePath (cs[t]'ht).hpath (a := q) (b := (cs[t]'ht).path.length - 1)
        (by omega) (by omega)
      let raw := L1 ++ L2.tail
      have hL1ne := sliceFwd_ne_nil (P := R) (a := 0) (b := qR) (by omega) hqR_lt
      have hL2ne := sliceFwd_ne_nil (P := (cs[t]'ht).path) (a := q)
        (b := (cs[t]'ht).path.length - 1) (by omega) (by omega)
      have hraw_ne : raw ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne _
      have hraw_ch : raw.IsChain H.Adj := by
        rw [isChain_iff_get]
        intro idx hi
        rw [List.length_append] at hi
        by_cases h1 : idx + 1 < L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact (isChain_iff_get L1).mp hL1p.2 idx h1
        · by_cases h2 : idx + 1 = L1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_tail]
            have h1e : L1[idx]'(by omega) = (cs[t]'ht).path[q]'(by omega) := by
              rw [sliceFwd_getElem (by omega) hqR_lt]
              have : 0 + idx = qR := by rw [sliceFwd_length (by omega) hqR_lt] at h2; omega
              simpa [this] using hqR_eq
            have h2e : L2[idx + 1 - L1.length + 1]'(by
                have := @List.length_tail W L2; omega) = (cs[t]'ht).path[q + 1]'(by omega) := by
              rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
            rw [h1e, h2e]
            exact (isChain_iff_get _).mp (cs[t]'ht).hpath.2 q (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_tail]
            have hstep := (isChain_iff_get L2).mp hL2p.2 (idx - L1.length + 1) (by
              have := @List.length_tail W L2; omega)
            have hidx : idx + 1 - L1.length + 1 = idx - L1.length + 1 + 1 := by omega
            simpa [hidx] using hstep
      obtain ⟨R', hR'p, hR'sub, hR'ne, hR'hd, hR'tl⟩ := simplify_chain raw hraw_ne hraw_ch
      have hR'hd_eq : R'.head hR'ne = y := by
        rw [hR'hd, List.head_append_of_ne_nil hL1ne, sliceFwd_head (by omega) hqR_lt]; exact hRstart
      have hR'tl_eq : R'.getLast hR'ne = P[(cs[t]'ht).b]'(cs[t]'ht).hb := by
        have hL2t_ne : L2.tail ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_tail, sliceFwd_length (by omega) (by omega), List.length_nil] at this; omega
        rw [hR'tl, List.getLast_append_of_ne_nil _ hL2t_ne, List.getLast_tail,
            sliceFwd_getLast (by omega) (by omega)]
        exact (cs[t]'ht).hend
      have hR'len : 2 ≤ R'.length := by
        by_contra hlt
        have h1 : R'.length = 1 := by have := List.length_pos_iff.mpr hR'ne; omega
        have hEq : R'.head hR'ne = R'.getLast hR'ne := by
          rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        rw [hR'hd_eq, hR'tl_eq] at hEq
        exact hyP (hEq ▸ List.getElem_mem _)
      have hR'int : ∀ (k : ℕ) (hk : k + 1 < R'.length), R'[k]'(by omega) ∉ P := by
        intro k hk hmemP
        have hmem_raw : R'[k]'(by omega) ∈ raw := hR'sub _ (List.getElem_mem _)
        rcases List.mem_append.mp hmem_raw with hL1m | hL2m
        · obtain ⟨a, _, haq, haR, hEq⟩ := (mem_sliceFwd_iff (by omega) hqR_lt).mp hL1m
          exact hRint a (by omega) (hEq ▸ hmemP)
        · obtain ⟨a, haq, _, haB, hEq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_of_mem_tail hL2m)
          by_cases haend : a = (cs[t]'ht).path.length - 1
          · have hEq2 : R'[k]'(by omega) = R'[R'.length - 1]'(by omega) := by
              rw [← List.getLast_eq_getElem hR'ne, hR'tl_eq, ← (cs[t]'ht).hend, ← hEq]; congr 1
            have hfin : (⟨k, by omega⟩ : Fin R'.length) = ⟨R'.length - 1, by omega⟩ :=
              List.nodup_iff_injective_get.mp hR'p.1 hEq2
            have := congrArg Fin.val hfin; dsimp at this; omega
          · exact (cs[t]'ht).hint a (by omega) (by omega) (hEq ▸ hmemP)
      have hle := hj_max (cs[t]'ht).b (cs[t]'ht).hb R' hR'p hR'len
        (by simpa [List.head_eq_getElem_zero] using hR'hd_eq)
        (by simpa [List.getLast_eq_getElem] using hR'tl_eq) hR'int
      have := hcs_b_gt_j t ht
      omega
    -- Run the two-path swap induction!
    obtain ⟨U, L, hUp, hLp, hyU, hyL, hUne, hLne, hheads, hUend, hLend, hULdisj, hLno, hUno⟩ :=
      two_disjoint_paths_of_bridge_chain hP hyP hj_pos hjr hr0_lt hRp hRlen hRstart hRend hRint
        cs hcs_ne hcs_start hcs_end hcs_mono hcs_skip hcs_2bd hcs_disj hB_disj_R
    let b_last := cs[cs.length - 1].b
    have hb_gt_r0 : r₀ < b_last := hcs_end
    have hb_le_p : b_last ≤ p := by have := (cs[cs.length - 1]'(by omega)).hb; omega
    have hCconst : 1 ≤ (U.length - 1) + (L.length - 1) := by
      rcases hheads with ⟨_, _, hU2⟩ | ⟨_, _, hL2⟩ <;> omega
    -- Helper: orient any `AvoidPath` between `U.head` and `L.head` to be from `x = P[0]` to `w = R[1]`!
    have horient : ∀ Q : List W, IsSimplePath H Q → y ∉ Q →
        (∃ hQne : Q ≠ [], Q.head hQne = U.head hUne ∧ Q.getLast hQne = L.head hLne) →
        ∃ Q' : List W, AvoidPath H y x w Q' ∧ Q'.length = Q.length := by
      intro Q hQp hyQ ⟨hQne, hQhd, hQtl⟩
      rcases hheads with ⟨hUx, hLw, _⟩ | ⟨hUw, hLx, _⟩
      · exact ⟨Q, ⟨hQp, hyQ, hQne, hQhd.trans (hUx.trans hx_eq), hQtl.trans hLw⟩, rfl⟩
      · exact ⟨Q.reverse, avoidPath_reverse ⟨hQp, hyQ, hQne, hQhd.trans hUw, hQtl.trans (hLx.trans hx_eq)⟩,
          List.length_reverse⟩
    let I1 := I.filter (fun i => i < b_last)
    let I2 := I.filter (fun i => b_last ≤ i)
    have hI1_ne : I1.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr0_mem, hb_gt_r0⟩⟩
    have hI12_split : I.card = I1.card + I2.card := by
      have hpart : I = I1 ∪ I2 := by
        ext i; simp only [I1, I2, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hi; by_cases h : i < b_last; exact .inl ⟨hi, h⟩; exact .inr ⟨hi, by omega⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hdisj : Disjoint I1 I2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    -- Helper: extend `L` along `P[r₀ .. k]` for any `k ∈ I1`!
    have hext_L : ∀ (k : ℕ) (hk : k ∈ I1), ∃ Lext : List W,
        IsSimplePath H Lext ∧ y ∉ Lext ∧
        (∃ hne : Lext ≠ [], Lext.head hne = L.head hLne ∧ Lext.getLast hne = P[k]'(by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1; omega)) ∧
        Lext.length = L.length + (k - r₀) ∧
        (∀ z ∈ Lext, z ∈ L ∨ ∃ i, r₀ < i ∧ i ≤ k ∧ ∃ hi : i < P.length, P[i]'hi = z) := by
      intro k hk
      obtain ⟨hkI, hkb⟩ := Finset.mem_filter.mp hk
      have hkr0 : r₀ ≤ k := hr0_le k hkI
      have hkP : k < P.length := (Finset.mem_filter.mp hkI).2.1
      let segL := sliceFwd P r₀ k
      have hsegLp := sliceFwd_isSimplePath hP hkr0 hkP
      have hsegLne := sliceFwd_ne_nil (P := P) hkr0 hkP
      let Lext := L ++ segL.tail
      have hLext_p : IsSimplePath H Lext := by
        apply isSimplePath_append_tail hLp hsegLp hLne hsegLne (hLend.trans (sliceFwd_head hkr0 hkP).symm)
        intro z hzL hzS
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzS
        simp only [List.getElem_tail, List.length_tail] at hq hqeq
        rw [sliceFwd_getElem hkr0 hkP] at hqeq
        have hidx_lt : r₀ + (q + 1) < P.length := by rw [sliceFwd_length hkr0 hkP] at hq; omega
        exact hLno (r₀ + (q + 1)) hidx_lt (by omega) (hqeq ▸ hzL)
      have hLext_ne : Lext ≠ [] := by simp [Lext, hLne]
      refine ⟨Lext, hLext_p, ?_, ⟨hLext_ne, List.head_append_of_ne_nil hLne, ?_⟩, ?_, ?_⟩
      · intro hy; rcases List.mem_append.mp hy with h1 | h2
        · exact hyL h1
        · obtain ⟨i, _, _, hiP, hEq⟩ := (mem_sliceFwd_iff hkr0 hkP).mp (List.mem_of_mem_tail h2)
          exact hyP (hEq ▸ List.getElem_mem hiP)
      · by_cases hst : segL.tail = []
        · have heq : r₀ = k := by
            have := congrArg List.length hst
            rw [List.length_tail, sliceFwd_length hkr0 hkP, List.length_nil] at this; omega
          simp only [Lext, hst, List.append_nil]; rw [hLend]; congr 1
        · rw [List.getLast_append_of_ne_nil _ hst, List.getLast_tail, sliceFwd_getLast hkr0 hkP]
      · have hSlen : segL.length = k - r₀ + 1 := sliceFwd_length hkr0 hkP
        simp only [Lext, List.length_append, List.length_tail, hSlen]; omega
      · intro z hz
        rcases List.mem_append.mp hz with hzL | hzS
        · exact .inl hzL
        · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzS
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          rw [sliceFwd_getElem hkr0 hkP] at hqeq
          rw [sliceFwd_length hkr0 hkP] at hq
          exact .inr ⟨r₀ + (q + 1), by omega, by omega, by omega, hqeq⟩
    -- **Case 2B-1: `b_last = p`!**
    by_cases hbp : b_last = p
    · have hI2_empty : I2 = ∅ := by
        ext i; simp only [I2, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hiI, hge⟩; have := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1; omega
      have hI1_ge_d : d ≤ I1.card := by rw [hI2_empty, Finset.card_empty, add_zero] at hI12_split; omega
      -- For any `k ∈ I1`, `U ++ Lext.reverse` connects `U.head` to `L.head` with edge-length
      -- `(U.length - 1) + (L.length - 1) + (k - r₀) + 1`!
      have hbuild_bp : ∀ k ∈ I1, ∃ Q : List W, AvoidPath H y x w Q ∧
          Q.length - 1 = (U.length - 1) + (L.length - 1) + (k - r₀) + 1 := by
        intro k hk
        obtain ⟨Lext, hLext_p, hyLext, ⟨hLext_ne, hLext_hd, hLext_tl⟩, hLext_len, hLext_mem⟩ := hext_L k hk
        obtain ⟨hkI, hkb⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hkP, hadj_k⟩ := Finset.mem_filter.mp hkI
        have hQ_p : IsSimplePath H (U ++ Lext.reverse) := by
          apply isSimplePath_append_edge hUp (isSimplePath_reverse hLext_p) hUne (by simpa using hLext_ne)
          · rw [hUend, List.head_reverse, hLext_tl]
            have h1 : P[cs[cs.length - 1].b]'(cs[cs.length - 1].hb) = P[p]'(by omega) := by congr 1
            rw [h1]; exact hadj_k
          · intro z hzU hzLr
            rcases hLext_mem z (List.mem_reverse.mp hzLr) with hzL | ⟨i, hir0, hik, hiP, rfl⟩
            · exact hULdisj z hzU hzL
            · exact hUno i hiP hir0 (by omega) hzU
        have hQne : U ++ Lext.reverse ≠ [] := by simp [hUne]
        obtain ⟨Q', hQ', hQ'len⟩ := horient (U ++ Lext.reverse) hQ_p
          (by intro hy; rcases List.mem_append.mp hy with h1 | h2; exact hyU h1; exact hyLext (List.mem_reverse.mp h2))
          ⟨hQne, List.head_append_of_ne_nil hUne, by
            rw [List.getLast_append_of_ne_nil _ (by simpa using hLext_ne), List.getLast_reverse, hLext_hd]⟩
        refine ⟨Q', hQ', ?_⟩
        rw [hQ'len, List.length_append, List.length_reverse, hLext_len]
        have hUpos : 0 < U.length := List.length_pos_iff.mpr hUne
        have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
        omega
      let k1 := I1.max' hI1_ne
      have hk1_mem : k1 ∈ I1 := Finset.max'_mem I1 hI1_ne
      have hk1_le : ∀ i ∈ I1, i ≤ k1 := fun i hi => Finset.le_max' I1 i hi
      by_cases hI1_both : ∃ i ∈ I1, i % 2 ≠ k1 % 2
      · right
        let I1_opp := I1.filter (fun i => i % 2 ≠ k1 % 2)
        have hopp_ne : I1_opp.Nonempty := by
          obtain ⟨i, hi, hpar⟩ := hI1_both; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
        let k2 := I1_opp.max' hopp_ne
        have hk2_mem : k2 ∈ I1_opp := Finset.max'_mem I1_opp hopp_ne
        have hk2_I1 : k2 ∈ I1 := (Finset.mem_filter.mp hk2_mem).1
        have hk2_par : k2 % 2 ≠ k1 % 2 := (Finset.mem_filter.mp hk2_mem).2
        have hk2_ge : r₀ ≤ k2 := hr0_le k2 (Finset.mem_filter.mp hk2_I1).1
        have hk2_le : k2 ≤ k1 := hk1_le k2 hk2_I1
        have hI1_bd : 2 * I1.card ≤ (k1 - r₀) + (k2 - r₀) + 3 :=
          card_split_at_max_parity (r := k2) hk2_ge hk2_le
            (fun i hi => ⟨hr0_le i (Finset.mem_filter.mp hi).1, hk1_le i hi⟩)
            (fun i hi hgt => by
              by_contra hne
              have : i ∈ I1_opp := Finset.mem_filter.mpr ⟨hi, by omega⟩
              have := Finset.le_max' I1_opp i this; omega)
        obtain ⟨Q1, hQ1, hQ1_len⟩ := hbuild_bp k1 hk1_mem
        obtain ⟨Q2, hQ2, hQ2_len⟩ := hbuild_bp k2 hk2_I1
        exact ⟨Q1, Q2, hQ1, hQ2, by omega, by omega, by omega, by omega⟩
      · left
        push Not at hI1_both
        have hk1_ge : r₀ ≤ k1 := hr0_le k1 (Finset.mem_filter.mp hk1_mem).1
        have hI1_bd : 2 * I1.card ≤ k1 - r₀ + 2 :=
          card_parity_subset_Icc hk1_ge
            (fun i hi => ⟨hr0_le i (Finset.mem_filter.mp hi).1, hk1_le i hi⟩)
            (fun i hi => hI1_both i hi)
        obtain ⟨Q1, hQ1, hQ1_len⟩ := hbuild_bp k1 hk1_mem
        exact ⟨Q1, hQ1, by omega⟩
    -- **Case 2B-2: `b_last < p`!**
    · have hb_lt_p : b_last < p := by omega
      have hpm1_I2 : p - 1 ∈ I2 := Finset.mem_filter.mpr ⟨hpm1_mem, by omega⟩
      -- For any `k ∈ I1` and `m ∈ I2`, build `U ++ (sliceFwd P b_last m).tail ++ [P[p]] ++ Lext.reverse`!
      have hbuild_km : ∀ k ∈ I1, ∀ m ∈ I2, ∃ Q : List W, AvoidPath H y x w Q ∧
          Q.length - 1 = (U.length - 1) + (L.length - 1) + (k - r₀) + (m - b_last) + 2 := by
        intro k hk m hm
        obtain ⟨Lext, hLext_p, hyLext, ⟨hLext_ne, hLext_hd, hLext_tl⟩, hLext_len, hLext_mem⟩ := hext_L k hk
        obtain ⟨hkI, hkb⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hkP, hadj_k⟩ := Finset.mem_filter.mp hkI
        obtain ⟨hmI, hmb⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm_rng, hmP, hadj_m⟩ := Finset.mem_filter.mp hmI
        have hm_lt_p : m < p := Finset.mem_range.mp hm_rng
        let segU := sliceFwd P b_last m
        have hsegUp := sliceFwd_isSimplePath hP hmb hmP
        have hsegUne := sliceFwd_ne_nil (P := P) hmb hmP
        let Uext := U ++ segU.tail
        have hUext_p : IsSimplePath H Uext := by
          apply isSimplePath_append_tail hUp hsegUp hUne hsegUne (hUend.trans (sliceFwd_head hmb hmP).symm)
          intro z hzU hzS
          obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzS
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          rw [sliceFwd_getElem hmb hmP] at hqeq
          have hidx_lt : b_last + (q + 1) < P.length := by rw [sliceFwd_length hmb hmP] at hq; omega
          exact hUno (b_last + (q + 1)) hidx_lt (by omega) (by omega) (hqeq ▸ hzU)
        have hUext_ne : Uext ≠ [] := by simp [Uext, hUne]
        have hUext_last : Uext.getLast hUext_ne = P[m]'hmP := by
          by_cases hst : segU.tail = []
          · have heq : b_last = m := by
              have := congrArg List.length hst
              rw [List.length_tail, sliceFwd_length hmb hmP, List.length_nil] at this; omega
            simp only [Uext, hst, List.append_nil]; rw [hUend]; congr 1
          · rw [List.getLast_append_of_ne_nil _ hst, List.getLast_tail, sliceFwd_getLast hmb hmP]
        have hUext_mem : ∀ z ∈ Uext, z ∈ U ∨ ∃ i, b_last < i ∧ i ≤ m ∧ ∃ hi : i < P.length, P[i]'hi = z := by
          intro z hz
          rcases List.mem_append.mp hz with hzU | hzS
          · exact .inl hzU
          · obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hzS
            simp only [List.getElem_tail, List.length_tail] at hq hqeq
            rw [sliceFwd_getElem hmb hmP] at hqeq
            rw [sliceFwd_length hmb hmP] at hq
            exact .inr ⟨b_last + (q + 1), by omega, by omega, by omega, hqeq⟩
        have hUext_len : Uext.length = U.length + (m - b_last) := by
          have hSlen : segU.length = m - b_last + 1 := sliceFwd_length hmb hmP
          simp only [Uext, List.length_append, List.length_tail, hSlen]; omega
        have hPp_p : IsSimplePath H ([P[p]'(by omega)]) := ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        have hUP_p : IsSimplePath H (Uext ++ [P[p]'(by omega)]) := by
          apply isSimplePath_append_edge hUext_p hPp_p hUext_ne (by simp)
          · rw [hUext_last]; simpa using hadj_m.symm
          · intro z hzU hzP
            rw [List.mem_singleton.mp hzP] at hzU
            rcases hUext_mem _ hzU with hzU0 | ⟨i, _, him, hiP, hEq⟩
            · exact hUno p (by omega) (by omega) (by omega) hzU0
            · have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; omega
        have hUPne : Uext ++ [P[p]'(by omega)] ≠ [] := by simp
        have hQ_p : IsSimplePath H ((Uext ++ [P[p]'(by omega)]) ++ Lext.reverse) := by
          apply isSimplePath_append_edge hUP_p (isSimplePath_reverse hLext_p) hUPne (by simpa using hLext_ne)
          · rw [List.getLast_append_singleton, List.head_reverse, hLext_tl]; exact hadj_k
          · intro z hzUP hzLr
            rcases hLext_mem z (List.mem_reverse.mp hzLr) with hzL | ⟨j1, hj1r, hj1k, hj1P, rfl⟩
            · rcases List.mem_append.mp hzUP with hzUext | hzP
              · rcases hUext_mem z hzUext with hzU0 | ⟨i, hib, _, hiP, rfl⟩
                · exact hULdisj z hzU0 hzL
                · exact hLno i hiP (by omega) hzL
              · rw [List.mem_singleton.mp hzP] at hzL
                exact hLno p (by omega) (by omega) hzL
            · rcases List.mem_append.mp hzUP with hzUext | hzP
              · rcases hUext_mem _ hzUext with hzU0 | ⟨i, hib, _, hiP, hEq⟩
                · exact hUno j1 hj1P hj1r (by omega) hzU0
                · have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨j1, hj1P⟩ :=
                    List.nodup_iff_injective_get.mp hP.1 hEq
                  have := congrArg Fin.val hfin; dsimp at this; omega
              · have hEq : P[j1]'hj1P = P[p]'(by omega) := List.mem_singleton.mp hzP
                have hfin : (⟨j1, hj1P⟩ : Fin P.length) = ⟨p, by omega⟩ :=
                  List.nodup_iff_injective_get.mp hP.1 hEq
                have := congrArg Fin.val hfin; dsimp at this; omega
        have hQne : (Uext ++ [P[p]'(by omega)]) ++ Lext.reverse ≠ [] := by simp
        have hyQ : y ∉ (Uext ++ [P[p]'(by omega)]) ++ Lext.reverse := by
          intro hy
          rcases List.mem_append.mp hy with h1 | h2
          · rcases List.mem_append.mp h1 with hU | hP'
            · rcases hUext_mem y hU with hU0 | ⟨i, _, _, hiP, hEq⟩
              · exact hyU hU0
              · exact hyP (hEq ▸ List.getElem_mem hiP)
            · exact hyP ((List.mem_singleton.mp hP') ▸ List.getElem_mem _)
          · exact hyLext (List.mem_reverse.mp h2)
        obtain ⟨Q', hQ', hQ'len⟩ := horient ((Uext ++ [P[p]'(by omega)]) ++ Lext.reverse) hQ_p hyQ
          ⟨hQne, by rw [List.head_append_of_ne_nil hUPne, List.head_append_of_ne_nil hUext_ne,
              List.head_append_of_ne_nil hUne],
            by rw [List.getLast_append_of_ne_nil _ (by simpa using hLext_ne),
              List.getLast_reverse, hLext_hd]⟩
        refine ⟨Q', hQ', ?_⟩
        rw [hQ'len, List.length_append, List.length_append, List.length_singleton,
            List.length_reverse, hUext_len, hLext_len]
        have hUpos : 0 < U.length := List.length_pos_iff.mpr hUne
        have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
        omega
      let k1 := I1.max' hI1_ne
      have hk1_mem : k1 ∈ I1 := Finset.max'_mem I1 hI1_ne
      have hk1_le : ∀ i ∈ I1, i ≤ k1 := fun i hi => Finset.le_max' I1 i hi
      have hk1_ge : r₀ ≤ k1 := hr0_le k1 (Finset.mem_filter.mp hk1_mem).1
      -- Case (i): `I1` has both parities!
      by_cases hI1_both : ∃ i ∈ I1, i % 2 ≠ k1 % 2
      · right
        let I1_opp := I1.filter (fun i => i % 2 ≠ k1 % 2)
        have hopp_ne : I1_opp.Nonempty := by
          obtain ⟨i, hi, hpar⟩ := hI1_both; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
        let k2 := I1_opp.max' hopp_ne
        have hk2_mem : k2 ∈ I1_opp := Finset.max'_mem I1_opp hopp_ne
        have hk2_I1 : k2 ∈ I1 := (Finset.mem_filter.mp hk2_mem).1
        have hk2_par : k2 % 2 ≠ k1 % 2 := (Finset.mem_filter.mp hk2_mem).2
        have hk2_ge : r₀ ≤ k2 := hr0_le k2 (Finset.mem_filter.mp hk2_I1).1
        have hk2_le : k2 ≤ k1 := hk1_le k2 hk2_I1
        have hI1_bd : 2 * I1.card ≤ (k1 - r₀) + (k2 - r₀) + 3 :=
          card_split_at_max_parity (r := k2) hk2_ge hk2_le
            (fun i hi => ⟨hr0_le i (Finset.mem_filter.mp hi).1, hk1_le i hi⟩)
            (fun i hi hgt => by
              by_contra hne
              have : i ∈ I1_opp := Finset.mem_filter.mpr ⟨hi, by omega⟩
              have := Finset.le_max' I1_opp i this; omega)
        have hI2_bd : I2.card ≤ p - b_last := by
          have hs : I2 ⊆ Finset.Ico b_last p := by
            intro i hi
            obtain ⟨hiI, hbi⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_Ico.mpr ⟨hbi, Finset.mem_range.mp (Finset.mem_filter.mp hiI).1⟩
          simpa [Nat.card_Ico] using Finset.card_le_card hs
        obtain ⟨Q1, hQ1, hQ1_len⟩ := hbuild_km k1 hk1_mem (p - 1) hpm1_I2
        obtain ⟨Q2, hQ2, hQ2_len⟩ := hbuild_km k2 hk2_I1 (p - 1) hpm1_I2
        exact ⟨Q1, Q2, hQ1, hQ2, by omega, by omega, by omega, by omega⟩
      · -- `I1` has single parity `k1 % 2`!
        push Not at hI1_both
        have hI1_bd : 2 * I1.card ≤ k1 - r₀ + 2 :=
          card_parity_subset_Icc hk1_ge
            (fun i hi => ⟨hr0_le i (Finset.mem_filter.mp hi).1, hk1_le i hi⟩)
            (fun i hi => hI1_both i hi)
        -- Case (ii): `I2` has an element of parity `p % 2` (opposite to `p - 1`)!
        by_cases hI2_same : ∃ i ∈ I2, i % 2 = p % 2
        · right
          let I2_p := I2.filter (fun i => i % 2 = p % 2)
          have hIp_ne : I2_p.Nonempty := by
            obtain ⟨i, hi, hpar⟩ := hI2_same; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
          let m2 := I2_p.max' hIp_ne
          have hm2_mem : m2 ∈ I2_p := Finset.max'_mem I2_p hIp_ne
          have hm2_I2 : m2 ∈ I2 := (Finset.mem_filter.mp hm2_mem).1
          have hm2_par : m2 % 2 = p % 2 := (Finset.mem_filter.mp hm2_mem).2
          have hm2_ge : b_last ≤ m2 := (Finset.mem_filter.mp hm2_I2).2
          have hm2_le : m2 ≤ p - 1 := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm2_I2).1).1; omega
          have hI2_bd : 2 * I2.card ≤ (p - 1 - b_last) + (m2 - b_last) + 3 :=
            card_split_at_max_parity (r := p) hm2_ge hm2_le
              (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
                by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega⟩)
              (fun i hi hgt => by
                by_contra hne
                have : i ∈ I2_p := Finset.mem_filter.mpr ⟨hi, by omega⟩
                have := Finset.le_max' I2_p i this; omega)
          obtain ⟨Q1, hQ1, hQ1_len⟩ := hbuild_km k1 hk1_mem (p - 1) hpm1_I2
          obtain ⟨Q2, hQ2, hQ2_len⟩ := hbuild_km k1 hk1_mem m2 hm2_I2
          exact ⟨Q1, Q2, hQ1, hQ2, by omega, by omega, by omega, by omega⟩
        · -- Case (iii): both `I1` and `I2` have single parity!
          left
          push Not at hI2_same
          have hI2_bd : 2 * I2.card ≤ p - 1 - b_last + 2 :=
            card_parity_subset_Icc (r := p + 1) (by omega : b_last ≤ p - 1)
              (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
                by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega⟩)
              (fun i hi => by have := hI2_same i hi; omega)
          obtain ⟨Q1, hQ1, hQ1_len⟩ := hbuild_km k1 hk1_mem (p - 1) hpm1_I2
          exact ⟨Q1, hQ1, by omega⟩

/-! ## 5. Full Dual-Parity `(x, y)`-Path Theorem (`dual_parity_xy_path`) -/

/-- **Dual-Parity `(x, y)`-Path Theorem:**
    For any 2-connected graph `H` on `|W| ≥ 3` vertices, distinct `x ≠ y`, `d ≥ 2`,
    if `d ≤ deg H univ v` for all `v ∉ {x, y}`, then either
    - `H` contains a simple `(x, y)`-path of edge-length `≥ 2 * d - 2`, or
    - `H` contains two simple `(x, y)`-paths of opposite parity whose edge-lengths sum to `≥ 2 * d - 1`. -/
theorem dual_parity_xy_path {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 3 ≤ Fintype.card W) (h2c : IsTwoConnected H)
    {x y : W} (hxy : x ≠ y) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : W, v ≠ x → v ≠ y → d ≤ deg H Finset.univ v) :
    (∃ L : List W, XYPath H x y L ∧ 2 * d - 2 ≤ L.length - 1) ∨
    (∃ L₁ L₂ : List W, XYPath H x y L₁ ∧ XYPath H x y L₂ ∧
      (L₁.length - 1) % 2 ≠ (L₂.length - 1) % 2 ∧
      2 * d - 1 ≤ (L₁.length - 1) + (L₂.length - 1)) := by
  classical
  -- Pick a longest simple path `P` in `H - y` starting at `x`.
  have hlen_le : ∀ L : List W, IsSimplePath H L → L.length ≤ Fintype.card W := by
    intro L hL
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.1).symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  let validLens : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter (fun m =>
    ∃ P : List W, IsSimplePath H P ∧ y ∉ P ∧ ∃ hne : P ≠ [], P.head hne = x ∧ P.length = m)
  have h1_mem : 1 ∈ validLens :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      [x], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, by simp [hxy.symm], by simp, rfl, rfl⟩
  let m0 := validLens.max' ⟨1, h1_mem⟩
  have hm0_mem : m0 ∈ validLens := Finset.max'_mem validLens ⟨1, h1_mem⟩
  obtain ⟨P, hP, hyP, hPne, hP0, hPlen_eq⟩ := (Finset.mem_filter.mp hm0_mem).2
  have hPmax : ∀ L : List W, IsSimplePath H L → y ∉ L → ∀ hne : L ≠ [], L.head hne = x →
      L.length ≤ P.length := by
    intro L hL hyL hLne hL0
    rw [hPlen_eq]
    exact Finset.le_max' validLens L.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hL)),
        L, hL, hyL, hLne, hL0, rfl⟩)
  -- Since `|W| ≥ 3` and `H` is 2-connected, `2 ≤ P.length`.
  have hP2 : 2 ≤ P.length := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ ({x, y} : Finset W)).card by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hxy]; omega)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
      not_or] at hz
    obtain ⟨Q, hQp, hyQ, hQne, hQhd, hQtl⟩ := h2c.2 y x z hxy hz.2
    have hQ2 : 2 ≤ Q.length := by
      by_contra hlt
      have h1 : Q.length = 1 := by have := List.length_pos_iff.mpr hQne; omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      exact hz.1 (hQtl.symm.trans (hEq.symm.trans hQhd))
    exact hQ2.trans (hPmax Q hQp hyQ hQne hQhd)
  let p := P.length - 1
  have hp_pos : 0 < p := by omega
  have hvp_eq : P.getLast hPne = P[p]'(by omega) := List.getLast_eq_getElem hPne
  have hvp_ne_x : P.getLast hPne ≠ x := by
    intro hEq
    have hEq2 : P[p]'(by omega) = P[0]'(by omega) :=
      hvp_eq.symm.trans (hEq.trans (hP0.symm.trans (List.head_eq_getElem_zero hPne)))
    have hfin : (⟨p, by omega⟩ : Fin P.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 hEq2
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hvp_ne_y : P.getLast hPne ≠ y := fun h => hyP (h ▸ List.getLast_mem hPne)
  -- Every neighbor of `P.getLast` other than `y` lies on `P`!
  have hN_in_P : ∀ z : W, H.Adj (P.getLast hPne) z → z ≠ y → z ∈ P := by
    intro z hadj hzy
    by_contra hzP
    have hPz : IsSimplePath H (P ++ [z]) :=
      isSimplePath_append_edge hP ⟨List.nodup_singleton _, List.isChain_singleton _⟩
        hPne (by simp) (by simpa using hadj)
        (fun a ha hb => hzP ((List.mem_singleton.mp hb) ▸ ha))
    have hyPz : y ∉ P ++ [z] := by simp [hyP, hzy.symm]
    have hle := hPmax (P ++ [z]) hPz hyPz (by simp) (by rw [List.head_append_of_ne_nil hPne, hP0])
    simp at hle
  have hdeg_vp : d ≤ deg H Finset.univ (P.getLast hPne) := hdeg _ hvp_ne_x hvp_ne_y
  by_cases hadj_y : H.Adj (P.getLast hPne) y
  · -- **Case 1: `P.getLast ~ y`!**
    have hdeg_P : d - 1 ≤ deg H P.toFinset (P.getLast hPne) := by
      have hsub : (Finset.univ.filter (H.Adj (P.getLast hPne))).erase y ⊆
          P.toFinset.filter (H.Adj (P.getLast hPne)) := by
        intro z hz
        obtain ⟨hzy, hzF⟩ := Finset.mem_erase.mp hz
        have hadj := (Finset.mem_filter.mp hzF).2
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hN_in_P z hadj hzy), hadj⟩
      have hy_mem : y ∈ Finset.univ.filter (H.Adj (P.getLast hPne)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_y⟩
      have hcard_e := Finset.card_erase_of_mem hy_mem
      have hle := Finset.card_le_card hsub
      unfold deg at hdeg_vp ⊢; omega
    let I : Finset ℕ := (Finset.range p).filter (fun i =>
      ∃ hi : i < P.length, H.Adj (P[p]'(by omega)) (P[i]'hi))
    have hI_card : I.card = deg H P.toFinset (P.getLast hPne) := by
      unfold deg; rw [hvp_eq]
      refine Finset.card_bij (fun i hi => P[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
      · intro i hi
        obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩
      · intro i1 hi1 i2 hi2 heq
        have h1 : i1 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1; omega
        have h2 : i2 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1; omega
        exact congrArg Fin.val (List.nodup_iff_injective_get.mp hP.1 heq : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩)
      · intro z hz
        obtain ⟨hzP, hadj⟩ := Finset.mem_filter.mp hz
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzP)
        have hip : i < p := by
          by_contra hge; have : i = p := by omega
          subst this; exact H.loopless.irrefl _ hadj
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hip, hi, hadj⟩, rfl⟩
    have hPy : XYPath H x y (P ++ [y]) := xyPath_append_end ⟨hP, hyP, hPne, hP0, rfl⟩ hadj_y
    by_cases hsame : ∃ i ∈ I, i % 2 = p % 2
    · right
      let Ip := I.filter (fun i => i % 2 = p % 2)
      have hIp_ne : Ip.Nonempty := by
        obtain ⟨i, hi, hpar⟩ := hsame; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpar⟩⟩
      let m := Ip.max' hIp_ne
      have hm_mem : m ∈ Ip := Finset.max'_mem Ip hIp_ne
      have hm_I : m ∈ I := (Finset.mem_filter.mp hm_mem).1
      have hm_par : m % 2 = p % 2 := (Finset.mem_filter.mp hm_mem).2
      have hm_lt : m < p := Finset.mem_range.mp (Finset.mem_filter.mp hm_I).1
      obtain ⟨_, hm_P, hm_adj⟩ := Finset.mem_filter.mp hm_I
      have hI_bd : 2 * I.card ≤ p + m + 2 := by
        have h := card_split_at_max_parity (I := I) (a := 0) (b := p - 1) (m := m) (r := p)
          (by omega) (by omega)
          (fun i hi => ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩)
          (fun i hi hgt => by
            by_contra hne
            have : i ∈ Ip := Finset.mem_filter.mpr ⟨hi, by omega⟩
            have := Finset.le_max' Ip i this; omega)
        omega
      let A := sliceFwd P 0 m
      have hAp := sliceFwd_isSimplePath hP (a := 0) (b := m) (by omega) hm_P
      have hAne := sliceFwd_ne_nil (P := P) (a := 0) (b := m) (by omega) hm_P
      have hAP_p : IsSimplePath H (A ++ [P[p]'(by omega)]) := by
        apply isSimplePath_append_edge hAp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hAne (by simp)
        · rw [sliceFwd_getLast (by omega) hm_P]; simpa using hm_adj.symm
        · intro z hzA hzP
          rw [List.mem_singleton.mp hzP] at hzA
          obtain ⟨a, _, ham, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hm_P).mp hzA
          have hfin : (⟨a, haP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
      have hAP_av : AvoidPath H y x (P.getLast hPne) (A ++ [P[p]'(by omega)]) := by
        refine ⟨hAP_p, ?_, by simp, ?_, ?_⟩
        · intro hy; rcases List.mem_append.mp hy with h1 | h2
          · obtain ⟨a, _, _, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hm_P).mp h1
            exact hyP (hEq ▸ List.getElem_mem haP)
          · exact hyP ((List.mem_singleton.mp h2) ▸ List.getElem_mem _)
        · rw [List.head_append_of_ne_nil hAne, sliceFwd_head (by omega) hm_P,
              ← List.head_eq_getElem_zero hPne, hP0]
        · rw [List.getLast_append_singleton, hvp_eq]
      let L2 := (A ++ [P[p]'(by omega)]) ++ [y]
      have hL2 : XYPath H x y L2 := xyPath_append_end hAP_av hadj_y
      have hPy_len : (P ++ [y]).length - 1 = p + 1 := by simp [p]; omega
      have hL2_len : L2.length - 1 = m + 2 := by
        have hAlen : A.length = m + 1 := sliceFwd_length (by omega) hm_P
        simp only [L2, List.length_append, List.length_singleton, hAlen]; omega
      exact ⟨P ++ [y], L2, hPy, hL2, by omega, by omega⟩
    · left
      push Not at hsame
      have hI_bd : 2 * I.card ≤ p + 1 := by
        have h := card_parity_subset_Icc (I := I) (a := 0) (b := p - 1) (r := p + 1) (by omega)
          (fun i hi => ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩)
          (fun i hi => by have := hsame i hi; omega)
        omega
      have hPy_len : (P ++ [y]).length - 1 = p + 1 := by simp [p]; omega
      exact ⟨P ++ [y], hPy, by omega⟩
  · -- **Case 2: `¬ H.Adj P.getLast y`!** Use `dual_parity_xy_path_core`!
    have hdeg_P : d ≤ deg H P.toFinset (P.getLast hPne) := by
      apply hdeg_vp.trans
      refine Finset.card_le_card fun z hz => ?_
      have hadj := (Finset.mem_filter.mp hz).2
      have hzy : z ≠ y := fun h => hadj_y (h ▸ hadj)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hN_in_P z hadj hzy), hadj⟩
    obtain ⟨w, hwy, _, hres⟩ := dual_parity_xy_path_core h2c hd hP hyP hPne hP0 hadj_y hdeg_P
    rcases hres with ⟨L, hL, hLlen⟩ | ⟨L₁, L₂, hL₁, hL₂, h1len, h2len, hpar, hsum⟩
    · left
      refine ⟨L ++ [y], xyPath_append_end hL hwy, ?_⟩
      have hpos : 0 < L.length := List.length_pos_iff.mpr hL.2.2.1
      simp only [List.length_append, List.length_singleton]; omega
    · right
      refine ⟨L₁ ++ [y], L₂ ++ [y], xyPath_append_end hL₁ hwy, xyPath_append_end hL₂ hwy, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega

#print axioms dual_parity_xy_path_core
#print axioms dual_parity_xy_path

end OddMidVoss
