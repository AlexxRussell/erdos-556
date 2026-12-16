import OddMidBase

/-!
# Uniform Lemma 8: Prescribed-Endpoint Alternating Paths in Dense Bipartite Seeds

For any `m ≥ 4` and any `K_{m,m}` missing at most `m - 2` cross-edges (`H.card ≤ m - 2`):
- Any two distinct vertices on the same side admit a simple alternating path of every
  even length `2, 4, ..., 2*m - 4`.
- Any two vertices on opposite sides admit a simple alternating path of every
  odd length `3, 5, ..., 2*m - 3`.

Proved uniformly for all `m ≥ 4` via minimum-hole reversal and replacement counting
(zero finite case enumeration).
-/

open SimpleGraph Finset

namespace OddMid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

/-- Simple path of `len` edges (`len + 1` distinct vertices) inside `S : Finset V` from `u` to `v`. -/
def HasSimplePathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (len : ℕ) (u v : V) : Prop :=
  ∃ f : Fin (len + 1) → V,
    Function.Injective f ∧
    (∀ i : Fin (len + 1), f i ∈ S) ∧
    f 0 = u ∧
    f ⟨len, Nat.lt_succ_self len⟩ = v ∧
    ∀ i : Fin len, G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

lemma hasSimplePathIn_symm {V : Type} {G : SimpleGraph V} {S : Finset V} {len : ℕ} {u v : V}
    (h : HasSimplePathIn G S len u v) : HasSimplePathIn G S len v u := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := h
  let g : Fin (len + 1) → V := fun i => f ⟨len - i.val, by omega⟩
  refine ⟨g, ?_, fun i => hmem _, ?_, ?_, ?_⟩
  · intro a b hab
    have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · simpa [g] using hk
  · simpa [g] using h0
  · intro i
    have hi := hadj ⟨len - 1 - i.val, by omega⟩
    have h1 : (⟨(len - 1 - i.val) + 1, by omega⟩ : Fin (len + 1)) = ⟨len - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨len - 1 - i.val, by omega⟩ : Fin (len + 1)) = ⟨len - (i.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp only [g]; rw [← h1, ← h2]; exact hi.symm

lemma hasSimplePathIn_mono {V : Type} {G : SimpleGraph V} {S T : Finset V} {len : ℕ} {u v : V}
    (hsub : S ⊆ T) (h : HasSimplePathIn G S len u v) : HasSimplePathIn G T len u v := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := h
  exact ⟨f, hinj, fun i => hsub (hmem i), h0, hk, hadj⟩

lemma hasSimplePathIn_cons {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {len : ℕ}
    {x u v : V} (hx : x ∉ S) (hxu : G.Adj x u) (hp : HasSimplePathIn G S len u v) :
    HasSimplePathIn G (insert x S) (len + 1) x v := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := hp
  let g : Fin (len + 2) → V := fun i =>
    if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩
  refine ⟨g, ?_, ?_, by simp [g], ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hx
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hx
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i; dsimp [g]
    split_ifs
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hmem _)
  · dsimp [g]; simp [hk]
  · intro i
    by_cases hi0 : i.val = 0
    · simp only [g, hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have : (⟨0 + 1 - 1, by omega⟩ : Fin (len + 1)) = 0 := Fin.ext (by dsimp)
      rw [this, h0]; exact hxu
    · simp only [g, hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have h2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (len + 1)) = ⟨(i.val - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2]; exact hadj ⟨i.val - 1, by omega⟩

namespace SeedRepair

/-- An alternating path on `Fin m ⊕ Fin m` of length `L`, represented as a sequence
`v : Fin (L + 1) → Fin m` where even indices lie in the left part (`A`) and odd indices
lie in the right part (`B`). -/
structure AltPath (m L : ℕ) where
  v : Fin (L + 1) → Fin m
  injEven : ∀ i j : Fin (L + 1), i.val % 2 = 0 → j.val % 2 = 0 → v i = v j → i = j
  injOdd : ∀ i j : Fin (L + 1), i.val % 2 = 1 → j.val % 2 = 1 → v i = v j → i = j

/-- The canonical left-to-right pair `(a, b) ∈ Fin m × Fin m` of edge `e` (`0 ≤ e < L`). -/
def edgeOf {m L : ℕ} (P : AltPath m L) (e : Fin L) : Fin m × Fin m :=
  if e.val % 2 = 0 then
    (P.v ⟨e.val, by omega⟩, P.v ⟨e.val + 1, by omega⟩)
  else
    (P.v ⟨e.val + 1, by omega⟩, P.v ⟨e.val, by omega⟩)

/-- Number of holes (edges in `H`) used by `P`. -/
def holeCount {m L : ℕ} (H : Finset (Fin m × Fin m)) (P : AltPath m L) : ℕ :=
  (Finset.univ.filter (fun e : Fin L => edgeOf P e ∈ H)).card

/-- Replace an internal vertex at position `t` (`0 < t < L`) by an unused vertex `w`
in its part. -/
def replaceVertex {m L : ℕ} (P : AltPath m L) (t : Fin (L + 1)) (w : Fin m)
    (hw : ∀ j : Fin (L + 1), j.val % 2 = t.val % 2 → P.v j ≠ w) : AltPath m L where
  v := fun j => if j = t then w else P.v j
  injEven := by
    intro i j hi hj heq
    by_cases hit : i = t <;> by_cases hjt : j = t
    · exact hit.trans hjt.symm
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact (hw j (by omega) heq.symm).elim
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact (hw i (by omega) heq).elim
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact P.injEven i j hi hj heq
  injOdd := by
    intro i j hi hj heq
    by_cases hit : i = t <;> by_cases hjt : j = t
    · exact hit.trans hjt.symm
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact (hw j (by omega) heq.symm).elim
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact (hw i (by omega) heq).elim
    · simp only [hit, hjt, ↓reduceIte] at heq
      exact P.injOdd i j hi hj heq

/-- Reverse the subsegment `[a, b]` (`a < b`, `a % 2 ≠ b % 2`, i.e., `b - a` odd) of `P`,
Wait: to preserve parity of every position `x ∈ [a, b]`, we need `(a + b - x) % 2 = x % 2`,
which holds iff `a + b` is EVEN, i.e., `a % 2 = b % 2`!
Specifically, for edges `e1 < e2` with `e2 - e1` odd (`≥ 3`), reversing positions
`a = e1 + 1` through `b = e2` has `a + b = e1 + e2 + 1`, which is EVEN!
Every vertex in `[e1 + 1, e2]` stays in its own part, endpoints `0` and `L` are untouched
(since `0 < e1 + 1` and `e2 < L`), and ONLY edges `e1` and `e2` change! -/
def reverseSeg {m L : ℕ} (P : AltPath m L) (e1 e2 : Fin L)
    (hlt : e1.val + 1 < e2.val) (hodd : (e2.val - e1.val) % 2 = 1) : AltPath m L where
  v := fun j =>
    if h : e1.val + 1 ≤ j.val ∧ j.val ≤ e2.val then
      P.v ⟨e1.val + 1 + e2.val - j.val, by omega⟩
    else
      P.v j
  injEven := by
    intro i j hi hj heq
    by_cases hi' : e1.val + 1 ≤ i.val ∧ i.val ≤ e2.val <;>
      by_cases hj' : e1.val + 1 ≤ j.val ∧ j.val ≤ e2.val
    · rw [dif_pos hi', dif_pos hj'] at heq
      have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) (by dsimp; omega) heq)
      dsimp at this; exact Fin.ext (by omega)
    · rw [dif_pos hi', dif_neg hj'] at heq
      have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) hj heq)
      dsimp at this; omega
    · rw [dif_neg hi', dif_pos hj'] at heq
      have := congrArg Fin.val (P.injEven _ _ hi (by dsimp; omega) heq)
      dsimp at this; omega
    · rw [dif_neg hi', dif_neg hj'] at heq
      exact P.injEven i j hi hj heq
  injOdd := by
    intro i j hi hj heq
    by_cases hi' : e1.val + 1 ≤ i.val ∧ i.val ≤ e2.val <;>
      by_cases hj' : e1.val + 1 ≤ j.val ∧ j.val ≤ e2.val
    · rw [dif_pos hi', dif_pos hj'] at heq
      have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) (by dsimp; omega) heq)
      dsimp at this; exact Fin.ext (by omega)
    · rw [dif_pos hi', dif_neg hj'] at heq
      have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) hj heq)
      dsimp at this; omega
    · rw [dif_neg hi', dif_pos hj'] at heq
      have := congrArg Fin.val (P.injOdd _ _ hi (by dsimp; omega) heq)
      dsimp at this; omega
    · rw [dif_neg hi', dif_neg hj'] at heq
      exact P.injOdd i j hi hj heq

lemma replace_endpoints {m L : ℕ} (P : AltPath m L) (t : Fin (L + 1))
    (ht0 : 0 < t.val) (htL : t.val < L) (w : Fin m)
    (hw : ∀ j : Fin (L + 1), j.val % 2 = t.val % 2 → P.v j ≠ w) :
    (replaceVertex P t w hw).v 0 = P.v 0 ∧
    (replaceVertex P t w hw).v ⟨L, Nat.lt_succ_self L⟩ = P.v ⟨L, Nat.lt_succ_self L⟩ := by
  constructor
  · simp [replaceVertex, show (0 : Fin (L + 1)) ≠ t from fun h => by have := congrArg Fin.val h; simp at this; omega]
  · simp [replaceVertex, show (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ≠ t from fun h => by
      have := congrArg Fin.val h; dsimp at this; omega]

lemma reverse_endpoints {m L : ℕ} (P : AltPath m L) (e1 e2 : Fin L)
    (hlt : e1.val + 1 < e2.val) (hodd : (e2.val - e1.val) % 2 = 1) :
    (reverseSeg P e1 e2 hlt hodd).v 0 = P.v 0 ∧
    (reverseSeg P e1 e2 hlt hodd).v ⟨L, Nat.lt_succ_self L⟩ = P.v ⟨L, Nat.lt_succ_self L⟩ := by
  have h2 := e2.isLt
  constructor
  · simp [reverseSeg]
  · simp only [reverseSeg, dite_eq_right_iff]
    intro h; omega

/-- If replacing internal vertex `t` does not reduce `holeCount`, and edge `e` (incident to `t`)
is a hole, then one of the two newly introduced edges touching `w` must be a hole! -/
lemma replace_forces_hole {m L : ℕ} (H : Finset (Fin m × Fin m)) (P : AltPath m L)
    (t : Fin (L + 1)) (ht0 : 0 < t.val) (htL : t.val < L) (w : Fin m)
    (hw : ∀ j : Fin (L + 1), j.val % 2 = t.val % 2 → P.v j ≠ w)
    (hmin : holeCount H P ≤ holeCount H (replaceVertex P t w hw))
    (e : Fin L) (heH : edgeOf P e ∈ H) (he_inc : e.val = t.val ∨ e.val + 1 = t.val) :
    let P' := replaceVertex P t w hw
    edgeOf P' ⟨t.val - 1, by omega⟩ ∈ H ∨ edgeOf P' ⟨t.val, htL⟩ ∈ H := by
  intro P'
  by_contra hneither
  push Not at hneither
  let eL : Fin L := ⟨t.val - 1, by omega⟩
  let eR : Fin L := ⟨t.val, htL⟩
  let S := Finset.univ.filter (fun x : Fin L => edgeOf P x ∈ H)
  let S' := Finset.univ.filter (fun x : Fin L => edgeOf P' x ∈ H)
  have hsub : S' ⊆ S.erase e := by
    intro x hx
    have hxH : edgeOf P' x ∈ H := (mem_filter.mp hx).2
    have hneL : x ≠ eL := fun h => hneither.1 (by simpa [eL, h] using hxH)
    have hneR : x ≠ eR := fun h => hneither.2 (by simpa [eR, h] using hxH)
    have hne_e : x ≠ e := by
      intro h; subst h
      rcases he_inc with h1 | h2
      · exact hneR (Fin.ext h1)
      · exact hneL (Fin.ext (by dsimp [eL]; omega))
    have hxt1 : (⟨x.val, by omega⟩ : Fin (L + 1)) ≠ t := by
      intro h; have := congrArg Fin.val h; dsimp at this; exact hneR (Fin.ext this)
    have hxt2 : (⟨x.val + 1, by omega⟩ : Fin (L + 1)) ≠ t := by
      intro h; have := congrArg Fin.val h; dsimp at this; exact hneL (Fin.ext (by dsimp [eL]; omega))
    have heq : edgeOf P' x = edgeOf P x := by
      unfold edgeOf P' replaceVertex
      simp only [hxt1, hxt2, ↓reduceIte]
    exact mem_erase.mpr ⟨hne_e, mem_filter.mpr ⟨mem_univ _, heq ▸ hxH⟩⟩
  have hcard := card_le_card hsub
  have heS : e ∈ S := mem_filter.mpr ⟨mem_univ _, heH⟩
  rw [card_erase_of_mem heS] at hcard
  have hpos : 0 < S.card := card_pos.mpr ⟨e, heS⟩
  change S.card ≤ S'.card at hmin
  omega

/-- Reversing `[e1 + 1, e2]` leaves every edge outside `{e1, e2}` in bijection with the old edges
(reversing the interior edge indices!), so if `e1` or `e2` is a hole and `holeCount` doesn't
decrease, at least one of the two new edges at `e1, e2` must be a hole! -/
lemma reverse_forces_hole {m L : ℕ} (H : Finset (Fin m × Fin m)) (P : AltPath m L)
    (e1 e2 : Fin L) (hlt : e1.val + 1 < e2.val) (hodd : (e2.val - e1.val) % 2 = 1)
    (hmin : holeCount H P ≤ holeCount H (reverseSeg P e1 e2 hlt hodd))
    (hHole : edgeOf P e1 ∈ H ∨ edgeOf P e2 ∈ H) :
    let P' := reverseSeg P e1 e2 hlt hodd
    edgeOf P' e1 ∈ H ∨ edgeOf P' e2 ∈ H := by
  intro P'
  by_contra hneither
  push Not at hneither
  -- Involution on Fin L swapping interior edges `x ∈ (e1, e2)` to `e1 + e2 - x` and fixing exterior edges
  let φ : Fin L → Fin L := fun x =>
    if h : e1.val < x.val ∧ x.val < e2.val then ⟨e1.val + e2.val - x.val, by omega⟩ else x
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : e1.val < x.val ∧ x.val < e2.val <;>
      by_cases hy : e1.val < y.val ∧ y.val < e2.val
    · rw [show φ x = ⟨e1.val + e2.val - x.val, by omega⟩ from dif_pos hx,
          show φ y = ⟨e1.val + e2.val - y.val, by omega⟩ from dif_pos hy] at hxy
      have := congrArg Fin.val hxy; dsimp at this; exact Fin.ext (by omega)
    · rw [show φ x = ⟨e1.val + e2.val - x.val, by omega⟩ from dif_pos hx,
          show φ y = y from dif_neg hy] at hxy
      have := congrArg Fin.val hxy; dsimp at this; omega
    · rw [show φ x = x from dif_neg hx,
          show φ y = ⟨e1.val + e2.val - y.val, by omega⟩ from dif_pos hy] at hxy
      have := congrArg Fin.val hxy; dsimp at this; omega
    · rw [show φ x = x from dif_neg hx, show φ y = y from dif_neg hy] at hxy; exact hxy
  have hφ_edge : ∀ x : Fin L, x ≠ e1 → x ≠ e2 → edgeOf P' x = edgeOf P (φ x) := by
    intro x hx1 hx2
    have hxv1 : x.val ≠ e1.val := fun h => hx1 (Fin.ext h)
    have hxv2 : x.val ≠ e2.val := fun h => hx2 (Fin.ext h)
    by_cases hmid : e1.val < x.val ∧ x.val < e2.val
    · have h1 : e1.val + 1 ≤ x.val ∧ x.val ≤ e2.val := by omega
      have h2 : e1.val + 1 ≤ x.val + 1 ∧ x.val + 1 ≤ e2.val := by omega
      have hφ_eq : φ x = ⟨e1.val + e2.val - x.val, by omega⟩ := dif_pos hmid
      have hφv : (φ x).val = e1.val + e2.val - x.val := congrArg Fin.val hφ_eq
      have hpar : (φ x).val % 2 ≠ x.val % 2 := by rw [hφv]; omega
      unfold edgeOf
      dsimp only [P', reverseSeg]
      rw [dif_pos h1, dif_pos h2]
      have ha : (⟨e1.val + 1 + e2.val - x.val, by omega⟩ : Fin (L + 1)) =
          ⟨(φ x).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb : (⟨e1.val + 1 + e2.val - (x.val + 1), by omega⟩ : Fin (L + 1)) =
          ⟨(φ x).val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hb]
      by_cases hx0 : x.val % 2 = 0
      · rw [if_pos hx0, if_neg (by omega)]
      · rw [if_neg hx0, if_pos (by omega)]
    · have hφx : φ x = x := dif_neg hmid
      have h1 : ¬ (e1.val + 1 ≤ x.val ∧ x.val ≤ e2.val) := by omega
      have h2 : ¬ (e1.val + 1 ≤ x.val + 1 ∧ x.val + 1 ≤ e2.val) := by omega
      rw [hφx]; unfold edgeOf; dsimp only [P', reverseSeg]; rw [dif_neg h1, dif_neg h2]
  let S := Finset.univ.filter (fun x : Fin L => edgeOf P x ∈ H)
  let S' := Finset.univ.filter (fun x : Fin L => edgeOf P' x ∈ H)
  have himg : S'.image φ ⊆ S \ {e1, e2} := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxH : edgeOf P' x ∈ H := (mem_filter.mp hx).2
    have hx1 : x ≠ e1 := fun h => hneither.1 (h ▸ hxH)
    have hx2 : x ≠ e2 := fun h => hneither.2 (h ▸ hxH)
    have hφ1 : φ x ≠ e1 := by
      intro h; by_cases hm : e1.val < x.val ∧ x.val < e2.val
      · rw [show φ x = ⟨e1.val + e2.val - x.val, by omega⟩ from dif_pos hm] at h
        have := congrArg Fin.val h; dsimp at this; omega
      · rw [show φ x = x from dif_neg hm] at h; exact hx1 h
    have hφ2 : φ x ≠ e2 := by
      intro h; by_cases hm : e1.val < x.val ∧ x.val < e2.val
      · rw [show φ x = ⟨e1.val + e2.val - x.val, by omega⟩ from dif_pos hm] at h
        have := congrArg Fin.val h; dsimp at this; omega
      · rw [show φ x = x from dif_neg hm] at h; exact hx2 h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hφ_edge x hx1 hx2 ▸ hxH⟩, ?_⟩
    simp [hφ1, hφ2]
  have hle := card_le_card himg
  rw [card_image_of_injective _ hφ_inj] at hle
  have hltS : (S \ {e1, e2}).card < S.card := by
    rcases hHole with h1 | h2
    · have hm : e1 ∈ S := mem_filter.mpr ⟨mem_univ _, h1⟩
      have hsub' : S \ {e1, e2} ⊆ S.erase e1 := by
        intro z hz; obtain ⟨hzS, hzN⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨by simp at hzN; exact hzN.1, hzS⟩
      have := (card_le_card hsub').trans_eq (card_erase_of_mem hm)
      have hpos : 0 < S.card := card_pos.mpr ⟨e1, hm⟩
      omega
    · have hm : e2 ∈ S := mem_filter.mpr ⟨mem_univ _, h2⟩
      have hsub' : S \ {e1, e2} ⊆ S.erase e2 := by
        intro z hz; obtain ⟨hzS, hzN⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨by simp at hzN; exact hzN.2, hzS⟩
      have := (card_le_card hsub').trans_eq (card_erase_of_mem hm)
      have hpos : 0 < S.card := card_pos.mpr ⟨e2, hm⟩
      omega
  change S.card ≤ S'.card at hmin
  omega

/-- Exact new edge values produced by `reverseSeg` at `e1` and `e2`. -/
lemma reverse_new_edges {m L : ℕ} (P : AltPath m L)
    (e1 e2 : Fin L) (hlt : e1.val + 1 < e2.val) (hodd : (e2.val - e1.val) % 2 = 1) :
    let P' := reverseSeg P e1 e2 hlt hodd
    (e1.val % 2 = 0 →
      edgeOf P' e1 = (P.v ⟨e1.val, by omega⟩, P.v ⟨e2.val, by omega⟩) ∧
      edgeOf P' e2 = (P.v ⟨e2.val + 1, by omega⟩, P.v ⟨e1.val + 1, by omega⟩)) ∧
    (e1.val % 2 = 1 →
      edgeOf P' e1 = (P.v ⟨e2.val, by omega⟩, P.v ⟨e1.val, by omega⟩) ∧
      edgeOf P' e2 = (P.v ⟨e1.val + 1, by omega⟩, P.v ⟨e2.val + 1, by omega⟩)) := by
  intro P'
  have h1a : ¬ (e1.val + 1 ≤ e1.val ∧ e1.val ≤ e2.val) := by omega
  have h1b : e1.val + 1 ≤ e1.val + 1 ∧ e1.val + 1 ≤ e2.val := by omega
  have h2a : e1.val + 1 ≤ e2.val ∧ e2.val ≤ e2.val := by omega
  have h2b : ¬ (e1.val + 1 ≤ e2.val + 1 ∧ e2.val + 1 ≤ e2.val) := by omega
  have hidx1 : (⟨e1.val + 1 + e2.val - (e1.val + 1), by omega⟩ : Fin (L + 1)) =
      ⟨e2.val, by omega⟩ := Fin.ext (by dsimp; omega)
  have hidx2 : (⟨e1.val + 1 + e2.val - e2.val, by omega⟩ : Fin (L + 1)) =
      ⟨e1.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  constructor
  · intro he0
    have he2 : e2.val % 2 = 1 := by omega
    constructor
    · unfold edgeOf; rw [if_pos he0]; dsimp only [P', reverseSeg]; rw [dif_neg h1a, dif_pos h1b, hidx1]
    · unfold edgeOf; rw [if_neg (by omega)]; dsimp only [P', reverseSeg]; rw [dif_pos h2a, dif_neg h2b, hidx2]
  · intro he1
    have he2 : e2.val % 2 = 0 := by omega
    constructor
    · unfold edgeOf; rw [if_neg (by omega)]; dsimp only [P', reverseSeg]; rw [dif_neg h1a, dif_pos h1b, hidx1]
    · unfold edgeOf; rw [if_pos he2]; dsimp only [P', reverseSeg]; rw [dif_pos h2a, dif_neg h2b, hidx2]

/-- Core uniform theorem: if `2 ≤ L ≤ 2*m - 3` (with `L ≤ 2*m - 4` when `L` is even),
`a, b : Fin m` (with `a ≠ b` when `L` is even), and `H.card ≤ m - 2`, then there exists an
`AltPath m L` from `a` to `b` with `holeCount H P = 0`! -/
theorem exists_hole_free_alt_path {m L : ℕ} (hm : 4 ≤ m) (hL2 : 2 ≤ L)
    (hLhi : if L % 2 = 0 then L ≤ 2 * m - 4 else L ≤ 2 * m - 3)
    (a b : Fin m) (hab : L % 2 = 0 → a ≠ b)
    (H : Finset (Fin m × Fin m)) (hH : H.card ≤ m - 2) :
    ∃ P : AltPath m L, P.v 0 = a ∧ P.v ⟨L, Nat.lt_succ_self L⟩ = b ∧ holeCount H P = 0 := by
  classical
  -- Step 1: Exhibit at least one AltPath from `a` to `b` (ignoring holes).
  have hex : ∃ P : AltPath m L, P.v 0 = a ∧ P.v ⟨L, Nat.lt_succ_self L⟩ = b := by
    let numEven := L / 2 + 1
    let numOdd := (L + 1) / 2
    have hne_le : numEven ≤ m := by dsimp [numEven]; split_ifs at hLhi <;> omega
    have hno_le : numOdd ≤ m := by dsimp [numOdd]; split_ifs at hLhi <;> omega
    -- Build injection for even slots mapping 0 ↦ a (and L/2 ↦ b if L is even)
    have hE : ∃ fE : Fin numEven → Fin m, Function.Injective fE ∧ fE ⟨0, by omega⟩ = a ∧
        (∀ h : L % 2 = 0, fE ⟨L / 2, by omega⟩ = b) := by
      by_cases hpar : L % 2 = 0
      · have hab' : a ≠ b := hab hpar
        have hpos : 0 < L / 2 := by omega
        let τ1 := Equiv.swap (⟨0, by omega⟩ : Fin m) a
        let w := τ1.symm b
        have hw0 : w ≠ ⟨0, by omega⟩ := by
          intro h; apply hab'
          have := congrArg τ1 h; simpa [τ1, w] using this.symm
        let τ2 := Equiv.swap (⟨L / 2, by omega⟩ : Fin m) w
        let σ := τ2.trans τ1
        refine ⟨fun i => σ ⟨i.val, by omega⟩, fun i j h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext this, ?_, ?_⟩
        · have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨L / 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [σ, Equiv.trans_apply, τ2, Equiv.swap_apply_of_ne_of_ne hne hw0.symm, τ1]
        · intro _; simp [σ, Equiv.trans_apply, τ2, w]
      · let σ := Equiv.swap (⟨0, by omega⟩ : Fin m) a
        refine ⟨fun i => σ ⟨i.val, by omega⟩, fun i j h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext this, ?_, ?_⟩
        · simp [σ]
        · intro h; exact (hpar h).elim
    -- Build injection for odd slots mapping (L-1)/2 ↦ b if L is odd
    have hO : ∃ fO : Fin numOdd → Fin m, Function.Injective fO ∧
        (∀ h : L % 2 = 1, fO ⟨(L - 1) / 2, by omega⟩ = b) := by
      by_cases hpar : L % 2 = 1
      · let σ := Equiv.swap (⟨(L - 1) / 2, by omega⟩ : Fin m) b
        refine ⟨fun i => σ ⟨i.val, by omega⟩, fun i j h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext this, ?_⟩
        intro _; simp [σ]
      · refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext this, ?_⟩
        intro h; exact (hpar h).elim
    obtain ⟨fE, hfE_inj, hfE0, hfEL⟩ := hE
    obtain ⟨fO, hfO_inj, hfOL⟩ := hO
    refine ⟨⟨fun i => if hi : i.val % 2 = 0 then fE ⟨i.val / 2, by omega⟩ else fO ⟨i.val / 2, by omega⟩,
      ?_, ?_⟩, ?_, ?_⟩
    · intro i j hi hj heq
      rw [dif_pos hi, dif_pos hj] at heq
      have := congrArg Fin.val (hfE_inj heq); dsimp at this; exact Fin.ext (by omega)
    · intro i j hi hj heq
      rw [dif_neg (by omega), dif_neg (by omega)] at heq
      have := congrArg Fin.val (hfO_inj heq); dsimp at this; exact Fin.ext (by omega)
    · dsimp; exact hfE0
    · dsimp
      by_cases hpar : L % 2 = 0
      · rw [dif_pos hpar]; exact hfEL hpar
      · rw [dif_neg hpar]
        have hodd : L % 2 = 1 := by omega
        have heq : (⟨L / 2, by omega⟩ : Fin numOdd) = ⟨(L - 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hfOL hodd
  -- Step 2: Choose an AltPath `P` minimizing `holeCount H P` via `Nat.find`.
  have hExK : ∃ k : ℕ, ∃ P : AltPath m L, P.v 0 = a ∧ P.v ⟨L, Nat.lt_succ_self L⟩ = b ∧ holeCount H P = k := by
    obtain ⟨P, h0, hL⟩ := hex; exact ⟨holeCount H P, P, h0, hL, rfl⟩
  let kmin := Nat.find hExK
  obtain ⟨P, hP0, hPL, hPcnt⟩ := Nat.find_spec hExK
  have hmin : ∀ Q : AltPath m L, Q.v 0 = a → Q.v ⟨L, Nat.lt_succ_self L⟩ = b →
      holeCount H P ≤ holeCount H Q := by
    intro Q hQ0 hQL
    rw [hPcnt]
    exact Nat.find_min' hExK ⟨Q, hQ0, hQL, rfl⟩
  -- Step 3: Assume for contradiction `0 < holeCount H P` and pick a hole edge `i`.
  by_cases hzero : holeCount H P = 0
  · exact ⟨P, hP0, hPL, hzero⟩
  exfalso
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
  have hiH : edgeOf P i ∈ H := (mem_filter.mp hi).2
  -- Define the used sets in left (`usedA`) and right (`usedB`) parts.
  let evenPos : Finset (Fin (L + 1)) := Finset.univ.filter (fun t => t.val % 2 = 0)
  let oddPos : Finset (Fin (L + 1)) := Finset.univ.filter (fun t => t.val % 2 = 1)
  let usedA : Finset (Fin m) := evenPos.image P.v
  let usedB : Finset (Fin m) := oddPos.image P.v
  have hcard_even : evenPos.card = L / 2 + 1 := by
    have : evenPos = (Finset.univ : Finset (Fin (L / 2 + 1))).image (fun j => ⟨2 * j.val, by omega⟩) := by
      ext t; simp only [evenPos, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro ht; exact ⟨⟨t.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [this, card_image_of_injective]
    · simp
    · intro x y h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  have hcard_odd : oddPos.card = (L + 1) / 2 := by
    have : oddPos = (Finset.univ : Finset (Fin ((L + 1) / 2))).image (fun j => ⟨2 * j.val + 1, by omega⟩) := by
      ext t; simp only [oddPos, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro ht; exact ⟨⟨t.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [this, card_image_of_injective]
    · simp
    · intro x y h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  have hcardA : usedA.card = L / 2 + 1 := by
    rw [← hcard_even]; exact card_image_of_injOn fun x hx y hy h =>
      P.injEven x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 h
  have hcardB : usedB.card = (L + 1) / 2 := by
    rw [← hcard_odd]; exact card_image_of_injOn fun x hx y hy h =>
      P.injOdd x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 h
  -- Partition `H` into 4 pairwise disjoint buckets:
  --   B0 = {edgeOf P i}                              (card = 1)
  --   B1 = {h ∈ H | h.1 ∈ usedA ∧ h.2 ∉ usedB}       (unused right-part replacements if right end of `i` is internal)
  --   B2 = {h ∈ H | h.1 ∉ usedA ∧ h.2 ∈ usedB}       (unused left-part replacements if left end of `i` is internal)
  --   B3 = {h ∈ H | h.1 ∈ usedA ∧ h.2 ∈ usedB ∧ h ≠ edgeOf P i}  (reversals)
  let B0 : Finset (Fin m × Fin m) := {edgeOf P i}
  let B1 : Finset (Fin m × Fin m) := H.filter (fun h => h.1 ∈ usedA ∧ h.2 ∉ usedB)
  let B2 : Finset (Fin m × Fin m) := H.filter (fun h => h.1 ∉ usedA ∧ h.2 ∈ usedB)
  let B3 : Finset (Fin m × Fin m) := H.filter (fun h => h.1 ∈ usedA ∧ h.2 ∈ usedB ∧ h ≠ edgeOf P i)
  have hhi_used : (edgeOf P i).1 ∈ usedA ∧ (edgeOf P i).2 ∈ usedB := by
    unfold edgeOf; split_ifs with h0
    · exact ⟨mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, h0⟩, rfl⟩,
             mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩⟩
    · exact ⟨mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩,
             mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩⟩
  have hsum_le : B0.card + B1.card + B2.card + B3.card ≤ H.card := by
    have h01 : Disjoint B0 B1 := disjoint_left.mpr fun h h0 h1 => by
      rw [mem_singleton.mp h0] at h1; exact (mem_filter.mp h1).2.2 hhi_used.2
    have h01_2 : Disjoint (B0 ∪ B1) B2 := disjoint_left.mpr fun h h01' h2 => by
      have h2' := (mem_filter.mp h2).2
      rcases mem_union.mp h01' with h0 | h1
      · rw [mem_singleton.mp h0] at h2'; exact h2'.1 hhi_used.1
      · exact h2'.1 (mem_filter.mp h1).2.1
    have h012_3 : Disjoint (B0 ∪ B1 ∪ B2) B3 := disjoint_left.mpr fun h h012' h3 => by
      have h3' := (mem_filter.mp h3).2
      rcases mem_union.mp h012' with h01' | h2
      · rcases mem_union.mp h01' with h0 | h1
        · exact h3'.2.2 (mem_singleton.mp h0)
        · exact (mem_filter.mp h1).2.2 h3'.2.1
      · exact (mem_filter.mp h2).2.1 h3'.1
    have hsub : B0 ∪ B1 ∪ B2 ∪ B3 ⊆ H := by
      intro h hh
      rcases mem_union.mp hh with h012 | h3
      · rcases mem_union.mp h012 with h01' | h2
        · rcases mem_union.mp h01' with h0 | h1
          · exact mem_singleton.mp h0 ▸ hiH
          · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
      · exact (mem_filter.mp h3).1
    have hc := card_le_card hsub
    rw [card_union_of_disjoint h012_3, card_union_of_disjoint h01_2, card_union_of_disjoint h01] at hc
    exact hc
  -- Helper: if internal position `t` is in the RIGHT part (`t % 2 = 1`) and incident to `i`, then `m - usedB.card ≤ B1.card`.
  have hB1_of_int : ∀ t : Fin (L + 1), 0 < t.val → t.val < L → t.val % 2 = 1 →
      (i.val = t.val ∨ i.val + 1 = t.val) → m - usedB.card ≤ B1.card := by
    intro t ht0 htL ht1 hinc
    let unusedB : Finset (Fin m) := Finset.univ \ usedB
    have huB_card : unusedB.card = m - usedB.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [← huB_card]
    have hsurj : unusedB ⊆ B1.image Prod.snd := by
      intro w hw
      have hwNot : w ∉ usedB := (mem_sdiff.mp hw).2
      have hne : ∀ j : Fin (L + 1), j.val % 2 = t.val % 2 → P.v j ≠ w := fun j hj heq =>
        hwNot (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, heq⟩)
      have hepts := replace_endpoints P t ht0 htL w hne
      have hforced := replace_forces_hole H P t ht0 htL w hne
        (hmin _ (hepts.1.trans hP0) (hepts.2.trans hPL)) i hiH hinc
      rcases hforced with hL' | hR'
      · refine mem_image.mpr ⟨edgeOf (replaceVertex P t w hne) ⟨t.val - 1, by omega⟩,
          mem_filter.mpr ⟨hL', ?_, ?_⟩, ?_⟩
        · unfold edgeOf replaceVertex
          rw [if_pos (by dsimp; omega)]
          have hne0 : (⟨t.val - 1, by omega⟩ : Fin (L + 1)) ≠ t := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne0, ↓reduceIte]
          exact mem_image.mpr ⟨⟨t.val - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
        · unfold edgeOf replaceVertex; rw [if_pos (by dsimp; omega)]
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
          simp only [heq, ↓reduceIte]; exact hwNot
        · unfold edgeOf replaceVertex; rw [if_pos (by dsimp; omega)]
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
          simp only [heq, ↓reduceIte]
      · refine mem_image.mpr ⟨edgeOf (replaceVertex P t w hne) ⟨t.val, htL⟩,
          mem_filter.mpr ⟨hR', ?_, ?_⟩, ?_⟩
        · unfold edgeOf replaceVertex
          rw [if_neg (by dsimp; omega)]
          have hne1 : (⟨t.val + 1, by omega⟩ : Fin (L + 1)) ≠ t := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne1, ↓reduceIte]
          exact mem_image.mpr ⟨⟨t.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
        · unfold edgeOf replaceVertex; rw [if_neg (by dsimp; omega)]
          have heq : (⟨t.val, by omega⟩ : Fin (L + 1)) = t := Fin.ext rfl
          simp only [heq, ↓reduceIte]; exact hwNot
        · unfold edgeOf replaceVertex; rw [if_neg (by dsimp; omega)]
          have heq : (⟨t.val, by omega⟩ : Fin (L + 1)) = t := Fin.ext rfl
          simp only [heq, ↓reduceIte]
    exact (card_le_card hsurj).trans card_image_le
  -- Symmetric helper for internal left-part position `t` (`t % 2 = 0`): `m - usedA.card ≤ B2.card`.
  have hB2_of_int : ∀ t : Fin (L + 1), 0 < t.val → t.val < L → t.val % 2 = 0 →
      (i.val = t.val ∨ i.val + 1 = t.val) → m - usedA.card ≤ B2.card := by
    intro t ht0 htL ht0' hinc
    let unusedA : Finset (Fin m) := Finset.univ \ usedA
    have huA_card : unusedA.card = m - usedA.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [← huA_card]
    have hsurj : unusedA ⊆ B2.image Prod.fst := by
      intro w hw
      have hwNot : w ∉ usedA := (mem_sdiff.mp hw).2
      have hne : ∀ j : Fin (L + 1), j.val % 2 = t.val % 2 → P.v j ≠ w := fun j hj heq =>
        hwNot (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, heq⟩)
      have hepts := replace_endpoints P t ht0 htL w hne
      have hforced := replace_forces_hole H P t ht0 htL w hne
        (hmin _ (hepts.1.trans hP0) (hepts.2.trans hPL)) i hiH hinc
      rcases hforced with hL' | hR'
      · refine mem_image.mpr ⟨edgeOf (replaceVertex P t w hne) ⟨t.val - 1, by omega⟩,
          mem_filter.mpr ⟨hL', ?_, ?_⟩, ?_⟩
        · unfold edgeOf replaceVertex; rw [if_neg (by dsimp; omega)]
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
          simp only [heq, ↓reduceIte]; exact hwNot
        · unfold edgeOf replaceVertex; rw [if_neg (by dsimp; omega)]
          have hne0 : (⟨t.val - 1, by omega⟩ : Fin (L + 1)) ≠ t := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne0, ↓reduceIte]
          exact mem_image.mpr ⟨⟨t.val - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
        · unfold edgeOf replaceVertex; rw [if_neg (by dsimp; omega)]
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
          simp only [heq, ↓reduceIte]
      · refine mem_image.mpr ⟨edgeOf (replaceVertex P t w hne) ⟨t.val, htL⟩,
          mem_filter.mpr ⟨hR', ?_, ?_⟩, ?_⟩
        · unfold edgeOf replaceVertex; rw [if_pos ht0']
          have heq : (⟨t.val, by omega⟩ : Fin (L + 1)) = t := Fin.ext rfl
          simp only [heq, ↓reduceIte]; exact hwNot
        · unfold edgeOf replaceVertex; rw [if_pos ht0']
          have hne1 : (⟨t.val + 1, by omega⟩ : Fin (L + 1)) ≠ t := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne1, ↓reduceIte]
          exact mem_image.mpr ⟨⟨t.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
        · unfold edgeOf replaceVertex; rw [if_pos ht0']
          have heq : (⟨t.val, by omega⟩ : Fin (L + 1)) = t := Fin.ext rfl
          simp only [heq, ↓reduceIte]
    exact (card_le_card hsurj).trans card_image_le
  -- Helper for reversals: every `j : Fin L` with `j.val % 2 ≠ i.val % 2` and `j.val + 1 ≠ i.val`
  -- and `i.val + 1 ≠ j.val` gives a DISTINCT hole in `B3`!
  let revIdx : Finset (Fin L) := Finset.univ.filter (fun j : Fin L =>
    j.val % 2 ≠ i.val % 2 ∧ j.val + 1 ≠ i.val ∧ i.val + 1 ≠ j.val)
  have hB3_ge : revIdx.card ≤ B3.card := by
    -- For each `j ∈ revIdx`, reverse between `min i j` and `max i j` to extract a hole `f j ∈ B3`
    have hex_j : ∀ j ∈ revIdx, ∃ h ∈ B3,
        (i.val < j.val ∧
          ((i.val % 2 = 0 ∧ (h = (P.v ⟨i.val, by omega⟩, P.v ⟨j.val, by omega⟩) ∨
                             h = (P.v ⟨j.val + 1, by omega⟩, P.v ⟨i.val + 1, by omega⟩))) ∨
           (i.val % 2 = 1 ∧ (h = (P.v ⟨j.val, by omega⟩, P.v ⟨i.val, by omega⟩) ∨
                             h = (P.v ⟨i.val + 1, by omega⟩, P.v ⟨j.val + 1, by omega⟩))))) ∨
        (j.val < i.val ∧
          ((j.val % 2 = 0 ∧ (h = (P.v ⟨j.val, by omega⟩, P.v ⟨i.val, by omega⟩) ∨
                             h = (P.v ⟨i.val + 1, by omega⟩, P.v ⟨j.val + 1, by omega⟩))) ∨
           (j.val % 2 = 1 ∧ (h = (P.v ⟨i.val, by omega⟩, P.v ⟨j.val, by omega⟩) ∨
                             h = (P.v ⟨j.val + 1, by omega⟩, P.v ⟨i.val + 1, by omega⟩))))) := by
      intro j hj
      obtain ⟨hpar, hne1, hne2⟩ := (mem_filter.mp hj).2
      have hneij : i.val ≠ j.val := fun h => hpar (by rw [h])
      by_cases hlt : i.val < j.val
      · have hlt' : i.val + 1 < j.val := by omega
        have hodd : (j.val - i.val) % 2 = 1 := by omega
        have hepts := reverse_endpoints P i j hlt' hodd
        have hfor := reverse_forces_hole H P i j hlt' hodd
          (hmin _ (hepts.1.trans hP0) (hepts.2.trans hPL)) (.inl hiH)
        have hed := reverse_new_edges P i j hlt' hodd
        by_cases hi0 : i.val % 2 = 0
        · obtain ⟨he1, he2⟩ := hed.1 hi0
          dsimp only at hfor he1 he2
          rw [he1, he2] at hfor
          rcases hfor with h1 | h2
          · refine ⟨(P.v ⟨i.val, by omega⟩, P.v ⟨j.val, by omega⟩), mem_filter.mpr ⟨h1, ?_, ?_, ?_⟩,
              .inl ⟨hlt, .inl ⟨hi0, .inl rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi0⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_pos hi0] at h
              have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj h).2)
              dsimp at this; omega
          · refine ⟨(P.v ⟨j.val + 1, by omega⟩, P.v ⟨i.val + 1, by omega⟩), mem_filter.mpr ⟨h2, ?_, ?_, ?_⟩,
              .inl ⟨hlt, .inl ⟨hi0, .inr rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_pos hi0] at h
              have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) hi0 (Prod.mk.inj h).1)
              dsimp at this; omega
        · have hi1 : i.val % 2 = 1 := by omega
          obtain ⟨he1, he2⟩ := hed.2 hi1
          dsimp only at hfor he1 he2
          rw [he1, he2] at hfor
          rcases hfor with h1 | h2
          · refine ⟨(P.v ⟨j.val, by omega⟩, P.v ⟨i.val, by omega⟩), mem_filter.mpr ⟨h1, ?_, ?_, ?_⟩,
              .inl ⟨hlt, .inr ⟨hi1, .inl rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi1⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_neg (by omega)] at h
              have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj h).1)
              dsimp at this; omega
          · refine ⟨(P.v ⟨i.val + 1, by omega⟩, P.v ⟨j.val + 1, by omega⟩), mem_filter.mpr ⟨h2, ?_, ?_, ?_⟩,
              .inl ⟨hlt, .inr ⟨hi1, .inr rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_neg (by omega)] at h
              have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) hi1 (Prod.mk.inj h).2)
              dsimp at this; omega
      · have hgt : j.val < i.val := by omega
        have hlt' : j.val + 1 < i.val := by omega
        have hodd : (i.val - j.val) % 2 = 1 := by omega
        have hepts := reverse_endpoints P j i hlt' hodd
        have hfor := reverse_forces_hole H P j i hlt' hodd
          (hmin _ (hepts.1.trans hP0) (hepts.2.trans hPL)) (.inr hiH)
        have hed := reverse_new_edges P j i hlt' hodd
        by_cases hj0 : j.val % 2 = 0
        · obtain ⟨he1, he2⟩ := hed.1 hj0
          dsimp only at hfor he1 he2
          rw [he1, he2] at hfor
          rcases hfor with h1 | h2
          · refine ⟨(P.v ⟨j.val, by omega⟩, P.v ⟨i.val, by omega⟩), mem_filter.mpr ⟨h1, ?_, ?_, ?_⟩,
              .inr ⟨hgt, .inl ⟨hj0, .inl rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hj0⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_neg (by omega)] at h
              have := congrArg Fin.val (P.injEven _ _ hj0 (by dsimp; omega) (Prod.mk.inj h).1)
              dsimp at this; omega
          · refine ⟨(P.v ⟨i.val + 1, by omega⟩, P.v ⟨j.val + 1, by omega⟩), mem_filter.mpr ⟨h2, ?_, ?_, ?_⟩,
              .inr ⟨hgt, .inl ⟨hj0, .inr rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_neg (by omega)] at h
              have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj h).2)
              dsimp at this; omega
        · have hj1 : j.val % 2 = 1 := by omega
          obtain ⟨he1, he2⟩ := hed.2 hj1
          dsimp only at hfor he1 he2
          rw [he1, he2] at hfor
          rcases hfor with h1 | h2
          · refine ⟨(P.v ⟨i.val, by omega⟩, P.v ⟨j.val, by omega⟩), mem_filter.mpr ⟨h1, ?_, ?_, ?_⟩,
              .inr ⟨hgt, .inr ⟨hj1, .inl rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hj1⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_pos (by omega)] at h
              have := congrArg Fin.val (P.injOdd _ _ hj1 (by dsimp; omega) (Prod.mk.inj h).2)
              dsimp at this; omega
          · refine ⟨(P.v ⟨j.val + 1, by omega⟩, P.v ⟨i.val + 1, by omega⟩), mem_filter.mpr ⟨h2, ?_, ?_, ?_⟩,
              .inr ⟨hgt, .inr ⟨hj1, .inr rfl⟩⟩⟩
            · exact mem_image.mpr ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · exact mem_image.mpr ⟨⟨i.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            · intro h; unfold edgeOf at h; rw [if_pos (by omega)] at h
              have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj h).1)
              dsimp at this; omega
    -- Choose `f : Fin L → Fin m × Fin m` via Classical.choose and prove injective on `revIdx`
    choose f hfB3 hfSpec using hex_j
    -- Notice EVERY `f j` has EITHER `(P.v i, P.v j)` / `(P.v (j+1), P.v (i+1))` (if i%2=0)
    -- or `(P.v j, P.v i)` / `(P.v (i+1), P.v (j+1))` (if i%2=1)!
    have hf_form : ∀ j (hj : j ∈ revIdx),
        (i.val % 2 = 0 →
          f j hj = (P.v ⟨i.val, by omega⟩, P.v ⟨j.val, by omega⟩) ∨
          f j hj = (P.v ⟨j.val + 1, by omega⟩, P.v ⟨i.val + 1, by omega⟩)) ∧
        (i.val % 2 = 1 →
          f j hj = (P.v ⟨j.val, by omega⟩, P.v ⟨i.val, by omega⟩) ∨
          f j hj = (P.v ⟨i.val + 1, by omega⟩, P.v ⟨j.val + 1, by omega⟩)) := by
      intro j hj
      have hsp := hfSpec j hj
      have hpar := (mem_filter.mp hj).2.1
      constructor
      · intro hi0
        rcases hsp with ⟨_, ⟨_, h⟩ | ⟨hi1, _⟩⟩ | ⟨_, ⟨hj0, _⟩ | ⟨_, h⟩⟩
        · exact h
        · omega
        · omega
        · exact h
      · intro hi1
        rcases hsp with ⟨_, ⟨hi0, _⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨hj1, _⟩⟩
        · omega
        · exact h
        · exact h
        · omega
    refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ revIdx then f j hj else edgeOf P i) ?_ ?_
    · intro j hj; simp only [Finset.mem_coe] at hj ⊢; rw [dif_pos hj]; exact hfB3 j hj
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_coe] at hj1 hj2
      dsimp only at heq
      rw [dif_pos hj1, dif_pos hj2] at heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      by_cases hi0 : i.val % 2 = 0
      · rcases (hf_form j1 hj1).1 hi0 with e1 | e1 <;> rcases (hf_form j2 hj2).1 hi0 with e2 | e2 <;>
          rw [e1, e2] at heq
        · have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj heq).2)
          dsimp at this; exact Fin.ext this
        · have := congrArg Fin.val (P.injEven _ _ hi0 (by dsimp; omega) (Prod.mk.inj heq).1)
          dsimp at this; omega
        · have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) hi0 (Prod.mk.inj heq).1)
          dsimp at this; omega
        · have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj heq).1)
          dsimp at this; exact Fin.ext (by omega)
      · have hi1 : i.val % 2 = 1 := by omega
        rcases (hf_form j1 hj1).2 hi1 with e1 | e1 <;> rcases (hf_form j2 hj2).2 hi1 with e2 | e2 <;>
          rw [e1, e2] at heq
        · have := congrArg Fin.val (P.injEven _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj heq).1)
          dsimp at this; exact Fin.ext this
        · have := congrArg Fin.val (P.injOdd _ _ hi1 (by dsimp; omega) (Prod.mk.inj heq).2)
          dsimp at this; omega
        · have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) hi1 (Prod.mk.inj heq).2)
          dsimp at this; omega
        · have := congrArg Fin.val (P.injOdd _ _ (by dsimp; omega) (by dsimp; omega) (Prod.mk.inj heq).2)
          dsimp at this; exact Fin.ext (by omega)
  -- Compute exact cardinality of `revIdx`!
  have hrev_card : revIdx.card =
      (if i.val % 2 = 0 then L / 2 else (L + 1) / 2) -
      (if 0 < i.val then 1 else 0) - (if i.val + 1 < L then 1 else 0) := by
    let opp : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => j.val % 2 ≠ i.val % 2)
    have hopp_card : opp.card = if i.val % 2 = 0 then L / 2 else (L + 1) / 2 := by
      by_cases hi0 : i.val % 2 = 0
      · rw [if_pos hi0]
        have : opp = (Finset.univ : Finset (Fin (L / 2))).image (fun r => ⟨2 * r.val + 1, by omega⟩) := by
          ext j; simp only [opp, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨r, rfl⟩; dsimp; omega
        rw [this, card_image_of_injective]
        · simp
        · intro x y h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · rw [if_neg hi0]
        have : opp = (Finset.univ : Finset (Fin ((L + 1) / 2))).image (fun r => ⟨2 * r.val, by omega⟩) := by
          ext j; simp only [opp, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨r, rfl⟩; dsimp; omega
        rw [this, card_image_of_injective]
        · simp
        · intro x y h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    let excl : Finset (Fin L) := opp.filter (fun j => j.val + 1 = i.val ∨ i.val + 1 = j.val)
    have hpart : revIdx.card + excl.card = opp.card := by
      have hu : revIdx ∪ excl = opp := by
        ext j; simp only [revIdx, excl, opp, mem_union, mem_filter, mem_univ, true_and]; tauto
      have hd : Disjoint revIdx excl := disjoint_left.mpr fun j h1 h2 => by
        simp only [revIdx, excl, mem_filter, mem_univ, true_and] at h1 h2; tauto
      rw [← card_union_of_disjoint hd, hu]
    have hexcl_card : excl.card = (if 0 < i.val then 1 else 0) + (if i.val + 1 < L then 1 else 0) := by
      let E1 : Finset (Fin L) := opp.filter (fun j => j.val + 1 = i.val)
      let E2 : Finset (Fin L) := opp.filter (fun j => i.val + 1 = j.val)
      have hu : E1 ∪ E2 = excl := by
        ext j; simp only [E1, E2, excl, mem_union, mem_filter]; tauto
      have hd : Disjoint E1 E2 := disjoint_left.mpr fun j h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hE1 : E1.card = if 0 < i.val then 1 else 0 := by
        by_cases h : 0 < i.val
        · rw [if_pos h]
          have : E1 = {⟨i.val - 1, by omega⟩} := by
            ext j; simp only [E1, opp, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
            constructor
            · intro hj; omega
            · intro hj; exact ⟨by omega, by omega⟩
          rw [this, card_singleton]
        · rw [if_neg h, card_eq_zero, filter_eq_empty_iff]; intro j _ hj; omega
      have hE2 : E2.card = if i.val + 1 < L then 1 else 0 := by
        by_cases h : i.val + 1 < L
        · rw [if_pos h]
          have : E2 = {⟨i.val + 1, h⟩} := by
            ext j; simp only [E2, opp, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
            constructor
            · intro hj; omega
            · intro hj; exact ⟨by omega, by omega⟩
          rw [this, card_singleton]
        · rw [if_neg h, card_eq_zero, filter_eq_empty_iff]; intro j _ hj; omega
      rw [← hu, card_union_of_disjoint hd, hE1, hE2]
    omega
  -- Final arithmetic check across all 4 boundary/internal cases of `i`!
  have hB0 : B0.card = 1 := card_singleton _
  have hlti : i.val < L := i.isLt
  by_cases hi0 : i.val = 0
  · -- First edge: position `1` (`i + 1`) is internal (since `2 ≤ L`) and in the RIGHT part (`1 % 2 = 1`)!
    have h1 := hB1_of_int ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp) (.inr (by dsimp; omega))
    simp only [hi0, Nat.zero_mod, ↓reduceIte, lt_self_iff_false, zero_add, Nat.sub_zero] at hrev_card
    rw [if_pos (by omega : 1 < L)] at hrev_card
    split_ifs at hLhi <;> omega
  · by_cases hiL : i.val + 1 = L
    · -- Last edge: position `i` is internal (`0 < i < L`).
      by_cases hp : i.val % 2 = 0
      · -- `i` is in LEFT part (so `L` is odd!)
        have h2 := hB2_of_int ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) hp (.inl rfl)
        rw [if_pos hp, if_pos (by omega : 0 < i.val), if_neg (by omega : ¬ i.val + 1 < L)] at hrev_card
        split_ifs at hLhi <;> omega
      · -- `i` is in RIGHT part (so `L` is even!)
        have h1 := hB1_of_int ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (.inl rfl)
        rw [if_neg hp, if_pos (by omega : 0 < i.val), if_neg (by omega : ¬ i.val + 1 < L)] at hrev_card
        split_ifs at hLhi <;> omega
    · -- Fully internal edge: BOTH `i` and `i + 1` are internal, one in LEFT part and one in RIGHT part!
      by_cases hp : i.val % 2 = 0
      · have h2 := hB2_of_int ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) hp (.inl rfl)
        have h1 := hB1_of_int ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (.inr rfl)
        rw [if_pos hp, if_pos (by omega : 0 < i.val), if_pos (by omega : i.val + 1 < L)] at hrev_card
        split_ifs at hLhi <;> omega
      · have h1 := hB1_of_int ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (.inl rfl)
        have h2 := hB2_of_int ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (.inr rfl)
        rw [if_neg hp, if_pos (by omega : 0 < i.val), if_pos (by omega : i.val + 1 < L)] at hrev_card
        split_ifs at hLhi <;> omega

end SeedRepair

/-- A bipartite core `(P, Q)` for odd cycle parameter `k` with guaranteed simple paths
inside `P ∪ Q` of all even lengths in `[L, 2*k - 2]` (same side) and odd lengths in
`[L + 1, 2*k - 1]` (opposite sides). -/
structure CorePaths {V : Type} [DecidableEq V] (k : ℕ) (G : SimpleGraph V)
    (P Q : Finset V) (L : ℕ) : Prop where
  disj : Disjoint P Q
  indP : Ind G P
  indQ : Ind G Q
  sameP : ∀ len : ℕ, L ≤ len → len ≤ 2 * k - 2 → Even len →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → HasSimplePathIn G (P ∪ Q) len u v
  sameQ : ∀ len : ℕ, L ≤ len → len ≤ 2 * k - 2 → Even len →
    ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → HasSimplePathIn G (P ∪ Q) len u v
  opp : ∀ len : ℕ, L + 1 ≤ len → len ≤ 2 * k - 1 → Odd len →
    ∀ u ∈ P, ∀ v ∈ Q, HasSimplePathIn G (P ∪ Q) len u v

lemma CorePaths.symm {V : Type} [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    {P Q : Finset V} {L : ℕ} (hc : CorePaths k G P Q L) : CorePaths k G Q P L where
  disj := hc.disj.symm
  indP := hc.indQ
  indQ := hc.indP
  sameP := fun len h1 h2 hev u hu v hv hne => by
    rw [union_comm]; exact hc.sameQ len h1 h2 hev u hu v hv hne
  sameQ := fun len h1 h2 hev u hu v hv hne => by
    rw [union_comm]; exact hc.sameP len h1 h2 hev u hu v hv hne
  opp := fun len h1 h2 hodd u hu v hv => by
    rw [union_comm]; exact hasSimplePathIn_symm (hc.opp len h1 h2 hodd v hv u hu)

private lemma lift_alt_path {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m L : ℕ} {A B : Finset V} (hdisj : Disjoint A B)
    (eA : Fin m ≃ {x // x ∈ A}) (eB : Fin m ≃ {x // x ∈ B})
    (P : SeedRepair.AltPath m L)
    (hzero : SeedRepair.holeCount
      (Finset.univ.filter (fun pq : Fin m × Fin m => ¬ G.Adj (eA pq.1).val (eB pq.2).val)) P = 0) :
    HasSimplePathIn G (A ∪ B) L (eA (P.v 0)).val
      (if L % 2 = 0 then (eA (P.v ⟨L, Nat.lt_succ_self L⟩)).val
       else (eB (P.v ⟨L, Nat.lt_succ_self L⟩)).val) := by
  let f : Fin (L + 1) → V := fun i =>
    if i.val % 2 = 0 then (eA (P.v i)).val else (eB (P.v i)).val
  refine ⟨f, ?_, ?_, by simp [f], ?_, ?_⟩
  · intro i j heq
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [f, hi, hj, ↓reduceIte] at heq
      exact P.injEven i j hi hj (eA.injective (Subtype.ext heq))
    · simp only [f, hi, hj, ↓reduceIte] at heq
      exact absurd (heq ▸ (eB (P.v j)).2) (disjoint_left.mp hdisj (eA (P.v i)).2)
    · simp only [f, hi, hj, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ (eB (P.v i)).2) (disjoint_left.mp hdisj (eA (P.v j)).2)
    · simp only [f, hi, hj, ↓reduceIte] at heq
      exact P.injOdd i j (by omega) (by omega) (eB.injective (Subtype.ext heq))
  · intro i; dsimp [f]
    split_ifs
    · exact mem_union_left _ (eA _).2
    · exact mem_union_right _ (eB _).2
  · dsimp [f]
  · intro i
    have hnot : SeedRepair.edgeOf P i ∉
        Finset.univ.filter (fun pq : Fin m × Fin m => ¬ G.Adj (eA pq.1).val (eB pq.2).val) := by
      intro hmem
      have : 0 < SeedRepair.holeCount _ P := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
      omega
    have hadj : G.Adj (eA (SeedRepair.edgeOf P i).1).val (eB (SeedRepair.edgeOf P i).2).val := by
      by_contra hn; exact hnot (mem_filter.mpr ⟨mem_univ _, hn⟩)
    dsimp only [f]
    unfold SeedRepair.edgeOf at hadj
    by_cases hi0 : i.val % 2 = 0
    · rw [if_pos hi0] at hadj
      rw [if_pos hi0, if_neg (by omega)]
      exact hadj
    · rw [if_neg hi0] at hadj
      rw [if_neg hi0, if_pos (by omega)]
      exact hadj.symm

/-- **Uniform Lemma 8:** Every `DenseSeed k G P Q` (`k ≥ 3`) yields `CorePaths k G P Q 2`. -/
theorem DenseSeed.corePaths {V : Type} [DecidableEq V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finset V}
    (hs : DenseSeed k G P Q) : CorePaths k G P Q 2 := by
  obtain ⟨hdisj, hP, hQ, hindP, hindQ, hdense⟩ := hs
  have hm4 : 4 ≤ k + 1 := by omega
  have hmiss_card : ∀ (A B : Finset V) (eA : Fin (k + 1) ≃ {x // x ∈ A})
      (eB : Fin (k + 1) ≃ {x // x ∈ B}),
      (k + 1) ^ 2 - k + 1 ≤ crossEdges G A B →
      (Finset.univ.filter (fun pq : Fin (k + 1) × Fin (k + 1) =>
        ¬ G.Adj (eA pq.1).val (eB pq.2).val)).card ≤ (k + 1) - 2 := by
    intro A B eA eB hd
    let present := Finset.univ.filter (fun pq : Fin (k + 1) × Fin (k + 1) =>
      G.Adj (eA pq.1).val (eB pq.2).val)
    let missing := Finset.univ.filter (fun pq : Fin (k + 1) × Fin (k + 1) =>
      ¬ G.Adj (eA pq.1).val (eB pq.2).val)
    have htot : present.card + missing.card = (k + 1) * (k + 1) := by
      have := card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))))
        (fun pq => G.Adj (eA pq.1).val (eB pq.2).val)
      simpa [present, missing] using this
    have hbij : present.card = crossEdges G A B := by
      unfold crossEdges present
      refine card_bij (fun pq _ => ((eA pq.1).val, (eB pq.2).val)) ?_ ?_ ?_
      · intro pq hpq
        rw [mem_filter] at hpq ⊢
        exact ⟨mem_product.mpr ⟨(eA pq.1).2, (eB pq.2).2⟩, hpq.2⟩
      · intro p1 _ p2 _ heq
        rw [Prod.mk.injEq] at heq
        exact Prod.ext (eA.injective (Subtype.ext heq.1)) (eB.injective (Subtype.ext heq.2))
      · intro ab hab
        rw [mem_filter, mem_product] at hab
        refine ⟨(eA.symm ⟨ab.1, hab.1.1⟩, eB.symm ⟨ab.2, hab.1.2⟩), ?_, by simp⟩
        rw [mem_filter]; exact ⟨mem_univ _, by simpa using hab.2⟩
    have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := sq (k + 1)
    change missing.card ≤ (k + 1) - 2
    omega
  have hsame : ∀ (A B : Finset V), Disjoint A B → A.card = k + 1 → B.card = k + 1 →
      (k + 1) ^ 2 - k + 1 ≤ crossEdges G A B →
      ∀ len : ℕ, 2 ≤ len → len ≤ 2 * k - 2 → Even len →
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → HasSimplePathIn G (A ∪ B) len u v := by
    intro A B hAB hA hB hd len h2 hhi hev u hu v hv huv
    let eA : Fin (k + 1) ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB : Fin (k + 1) ≃ {x // x ∈ B} := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let H := Finset.univ.filter (fun pq : Fin (k + 1) × Fin (k + 1) =>
      ¬ G.Adj (eA pq.1).val (eB pq.2).val)
    have hlen0 : len % 2 = 0 := Nat.even_iff.mp hev
    have ha_ne_b : eA.symm ⟨u, hu⟩ ≠ eA.symm ⟨v, hv⟩ := fun h =>
      huv (congrArg Subtype.val (eA.symm.injective h))
    obtain ⟨ap, h0, hL, hz⟩ := SeedRepair.exists_hole_free_alt_path hm4 h2
      (by rw [if_pos hlen0]; omega) (eA.symm ⟨u, hu⟩) (eA.symm ⟨v, hv⟩)
      (fun _ => ha_ne_b) H (hmiss_card A B eA eB hd)
    have hlift := lift_alt_path hAB eA eB ap hz
    rw [if_pos hlen0, h0, hL] at hlift
    simpa using hlift
  refine ⟨hdisj, hindP, hindQ, hsame P Q hdisj hP hQ hdense, ?_, ?_⟩
  · intro len h2 hhi hev u hu v hv hne
    rw [union_comm]
    have hd' : (k + 1) ^ 2 - k + 1 ≤ crossEdges G Q P := by rw [crossEdges_comm]; exact hdense
    exact hsame Q P hdisj.symm hQ hP hd' len h2 hhi hev u hu v hv hne
  · intro len h3 hhi hodd u hu v hv
    let eP : Fin (k + 1) ≃ {x // x ∈ P} := (Fintype.equivFinOfCardEq (by simpa using hP)).symm
    let eQ : Fin (k + 1) ≃ {x // x ∈ Q} := (Fintype.equivFinOfCardEq (by simpa using hQ)).symm
    let H := Finset.univ.filter (fun pq : Fin (k + 1) × Fin (k + 1) =>
      ¬ G.Adj (eP pq.1).val (eQ pq.2).val)
    have hlen1 : len % 2 = 1 := Nat.odd_iff.mp hodd
    have hlenne0 : len % 2 ≠ 0 := by omega
    obtain ⟨ap, h0, hL, hz⟩ := SeedRepair.exists_hole_free_alt_path hm4 (by omega)
      (by rw [if_neg hlenne0]; omega) (eP.symm ⟨u, hu⟩) (eQ.symm ⟨v, hv⟩)
      (fun h => (hlenne0 h).elim) H (hmiss_card P Q eP eQ hdense)
    have hlift := lift_alt_path hdisj eP eQ ap hz
    rw [if_neg hlenne0, h0, hL] at hlift
    simpa using hlift

#print axioms SeedRepair.exists_hole_free_alt_path
#print axioms DenseSeed.corePaths

end OddMid
