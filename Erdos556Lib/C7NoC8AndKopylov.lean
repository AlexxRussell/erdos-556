module

public import Erdos556Lib.OddSmallBase

@[expose] public section

/-!
# Kopylov `c ≤ 6` Circumference Bound and `{C_7, C_8}`-Free Edge Bound `M14`

Self-contained Lean 4.33.1 proof (importing only `OddSmallBase`) of:
1. `kopylov_c6`: Every 2-connected `C_{\ge 7}`-free graph on `S : Finset V` (`7 ≤ S.card`)
   satisfies `edgeCount G S ≤ max (2 * S.card) (3 * S.card - 6)`.
2. `c7_c8_free_le_M14`: Every `{C_7, C_8}`-free graph on `S : Finset V` (`S.card ≤ 25`)
   satisfies `edgeCount G S ≤ M14 S.card`.
-/

open SimpleGraph Finset

namespace R3OddSmall

def M14 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15
  | 7 => 16 | 8 => 18 | 9 => 21 | 10 => 25 | 11 => 30 | 12 => 31
  | 13 => 33 | 14 => 37 | 15 => 42 | 16 => 47 | 17 => 52 | 18 => 58
  | 19 => 64 | 20 => 70 | 21 => 76 | 22 => 81 | 23 => 87 | 24 => 93 | 25 => 99
  | n => n * n / 4

def IsTwoConnectedOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ ∀ x ∈ S, (G.induce ((S.erase x : Finset V) : Set V)).Connected

/-! ## Section 1: Arithmetic Facts for `M14` -/

private lemma M14_base (t : ℕ) (ht : t ≤ 6) : t * (t - 1) ≤ 2 * M14 t := by
  interval_cases t <;> decide

private lemma M14_cut (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b - 1 ≤ 25) :
    M14 a + M14 b ≤ M14 (a + b - 1) := by
  have hdec : ∀ x : Fin 25, ∀ y : Fin 25,
      2 ≤ x.val → 2 ≤ y.val → x.val + y.val - 1 ≤ 25 →
      M14 x.val + M14 y.val ≤ M14 (x.val + y.val - 1) := by decide
  exact hdec ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb hab

private lemma M14_kopylov (t : ℕ) (h7 : 7 ≤ t) (h25 : t ≤ 25) :
    max (2 * t) (3 * t - 6) ≤ M14 t := by
  interval_cases t <;> decide

private lemma c9_ch1_arith (t wl : ℕ) (h9 : 9 ≤ t) (h25 : t ≤ 25) (hwl : wl ≤ t - 9)
    (hb : 4 * (M14 t - M14 (t - 1) + 1) ≤ 8 + 2 * wl) :
    10 + (3 * (t - 9) - wl) + M14 (t - 9) ≤ M14 t := by
  interval_cases t <;> simp only [M14] at hb ⊢ <;> omega

private lemma c9_ch2_arith (t wl : ℕ) (h9 : 9 ≤ t) (h25 : t ≤ 25) (hwl : wl ≤ t - 9)
    (hb : 5 * (M14 t - M14 (t - 1) + 1) ≤ 12 + 2 * wl) :
    11 + (3 * (t - 9) - wl) + M14 (t - 9) ≤ M14 t := by
  interval_cases t <;> simp only [M14] at hb ⊢ <;> omega

private lemma fin5_dist2_to_fin10 (a b : Fin 5) (h : b - a = 2 ∨ b - a = 3) :
    let ra : Fin 10 := ⟨a.val, by omega⟩
    let rb : Fin 10 := ⟨b.val, by omega⟩
    let rb5 : Fin 10 := ⟨b.val + 5, by omega⟩
    ((ra + 2 = rb ∧ ra + 2 + 5 = rb5) ∨ (ra + 2 = rb5 ∧ ra + 2 + 5 = rb)) ∨
    ((ra + 3 = rb ∧ ra + 3 + 5 = rb5) ∨ (ra + 3 = rb5 ∧ ra + 3 + 5 = rb)) := by
  revert a b h; decide

/-! ## Section 2: Self-Contained 2-Connectivity, Separator Split, and `kopylov_c6` -/

section KopylovC6
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

private def IsSimplePath {W : Type*} (H : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

private def IsConnectedG {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ u v : W, ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

private def IsTwoConnectedG {W : Type*} (H : SimpleGraph W) : Prop :=
  IsConnectedG H ∧
  ∀ x u v : W, u ≠ x → v ≠ x →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

private def IsSimpleCycle {W : Type*} (H : SimpleGraph W) (C : List W) : Prop :=
  ∃ _hlen : 3 ≤ C.length, C.Nodup ∧
    ∀ i : Fin C.length, H.Adj (C.get i) (C.get ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)

private def stepFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def singleEdge {W : Type*} (x y : W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma degIn_mono {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {A B : Finset W} (h : A ⊆ B) (x : W) :
    degIn H A x ≤ degIn H B x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma edgeCount_sdiff_split {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hsub : T ⊆ S) :
    edgeCount G S = edgeCount G T + edgeCount G (S \ T) + crossEdges G (S \ T) T := by
  have h := edgeCount_union_disjoint G (disjoint_sdiff : Disjoint T (S \ T))
  rw [Finset.union_sdiff_of_subset hsub, crossEdges_comm G T (S \ T)] at h
  exact h

private lemma isChain_iff_get {W : Type*} {H : SimpleGraph W} (L : List W) :
    L.IsChain H.Adj ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj (L[i]) (L[i + 1]) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ j => exact hrest j (by simpa using hi)
      · intro hall
        exact ⟨hall 0 (by simp), fun j hj => hall (j + 1) (by simpa using hj)⟩

private lemma isSimplePath_reverse {W : Type*} {H : SimpleGraph W} {L : List W}
    (hL : IsSimplePath H L) : IsSimplePath H L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hget := (isChain_iff_get L).mp hL.2 (L.length - 1 - (i + 1)) (by omega)
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [h1] using hget.symm

private def sliceFwd {W : Type*} (P : List W) (a b : ℕ) : List W :=
  (P.drop a).take (b - a + 1)

private lemma sliceFwd_length {W : Type*} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).length = b - a + 1 := by
  simp only [sliceFwd, List.length_take, List.length_drop]; omega

private lemma sliceFwd_getElem {W : Type*} {P : List W} {a b i : ℕ} (hab : a ≤ b)
    (hb : b < P.length) (hi : i < (sliceFwd P a b).length) :
    (sliceFwd P a b)[i] = P[a + i]'(by rw [sliceFwd_length hab hb] at hi; omega) := by
  simp only [sliceFwd, List.getElem_take, List.getElem_drop]

private lemma mem_sliceFwd_iff {W : Type*} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
    {x : W} :
    x ∈ sliceFwd P a b ↔ ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < P.length, P[i]'hi = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [sliceFwd_getElem hab hb hj]
    rw [sliceFwd_length hab hb] at hj
    exact ⟨a + j, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, hai, hib, hi, rfl⟩
    refine ⟨i - a, ?_, ?_⟩
    · rw [sliceFwd_length hab hb]; omega
    · rw [sliceFwd_getElem hab hb]; congr 1; omega

private lemma sliceFwd_isSimplePath {W : Type*} {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePath H P) {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsSimplePath H (sliceFwd P a b) := by
  refine ⟨hP.1.drop.take, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [sliceFwd_getElem hab hb (by omega), sliceFwd_getElem hab hb hi]
  rw [sliceFwd_length hab hb] at hi
  have h := (isChain_iff_get P).mp hP.2 (a + i) (by omega)
  simpa [Nat.add_assoc] using h

private lemma isSimplePath_append_tail {W : Type*} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ [])
    (hjoin : L1.getLast hne1 = L2.head hne2)
    (hdisj : ∀ x ∈ L1, x ∈ L2.tail → False) :
    IsSimplePath H (L1 ++ L2.tail) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.1, h2.1.tail, fun x hx1 y hy2 hxy => hdisj x hx1 (hxy ▸ hy2)⟩
  · rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast : L1[i]'(by omega) = L1.getLast hne1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast, hjoin]
        have hlen2 : 1 < L2.length := by
          have := @List.length_tail W L2; omega
        have hidx : i + 1 - L1.length = 0 := by omega
        simp only [hidx, List.getElem_tail]
        have hhd : L2.head hne2 = L2[0]'(by omega) := List.head_eq_getElem_zero hne2
        rw [hhd]
        exact (isChain_iff_get L2).mp h2.2 0 hlen2
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2.2 (i - L1.length + 1) (by
          have := @List.length_tail W L2; omega)
        have hidx1 : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [hidx1] using hstep

private lemma isSimpleCycle_of_two_paths {W : Type*} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (h1len : 2 ≤ L1.length) (h2len : 2 ≤ L2.length)
    (hlen5 : 5 ≤ L1.length + L2.length)
    (hstart : L1[0]'(by omega) = L2[0]'(by omega))
    (hend : L1[L1.length - 1]'(by omega) = L2[L2.length - 1]'(by omega))
    (hint : ∀ x ∈ L1, ∀ (j : ℕ), 0 < j → ∀ (_hj2 : j + 1 < L2.length), L2[j]'(by omega) ≠ x) :
    IsSimpleCycle H (L1 ++ (L2.reverse.tail.take (L2.length - 2))) := by
  let M := L2.reverse.tail.take (L2.length - 2)
  have hMlen : M.length = L2.length - 2 := by
    simp only [M, List.length_take, List.length_tail, List.length_reverse]; omega
  have hMget : ∀ (k : ℕ) (hk : k < M.length),
      M[k]'hk = L2[L2.length - 2 - k]'(by omega) := by
    intro k hk
    simp only [M, List.getElem_take, List.getElem_tail, List.getElem_reverse]
    congr 1; omega
  have hMnodup : M.Nodup := (List.nodup_reverse.mpr h2.1).tail.take
  have hMdisj : ∀ x ∈ L1, x ∉ M := by
    intro x hx1 hxM
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxM
    rw [hMget k hk] at hkx
    exact hint x hx1 (L2.length - 2 - k) (by omega) (by omega) hkx
  have hCnodup : (L1 ++ M).Nodup :=
    List.nodup_append.mpr ⟨h1.1, hMnodup, fun x hx1 y hyM hxy => hMdisj x hx1 (hxy ▸ hyM)⟩
  have hClen : (L1 ++ M).length = L1.length + L2.length - 2 := by
    rw [List.length_append, hMlen]; omega
  refine ⟨by change 3 ≤ (L1 ++ M).length; omega, hCnodup, ?_⟩
  rintro ⟨iv, hiv⟩
  have hiv' : iv < (L1 ++ M).length := hiv
  change H.Adj ((L1 ++ M)[iv]'hiv')
    ((L1 ++ M)[(iv + 1) % (L1 ++ M).length]'(Nat.mod_lt _ (by omega)))
  have hlen_app : (L1 ++ M).length = L1.length + M.length := List.length_append
  by_cases hM0 : M.length = 0
  · have hL2_2 : L2.length = 2 := by omega
    have hst : H.Adj (L1[0]'(by omega)) (L1[L1.length - 1]'(by omega)) := by
      rw [hstart, hend]
      have hstep := (isChain_iff_get L2).mp h2.2 0 (by omega)
      have h1' : L2[L2.length - 1]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']; exact hstep
    have hi_lt1 : iv < L1.length := by omega
    by_cases hlast : iv + 1 = L1.length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlen_app, hM0, add_zero, hlast, Nat.mod_self]
      rw [List.getElem_append_left hi_lt1,
          List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      have hl : L1[iv]'hi_lt1 = L1[L1.length - 1]'(by omega) := by congr 1; omega
      rw [h0, hl]; exact hst.symm
    · have hlt : iv + 1 < L1.length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left hi_lt1,
          List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hlt := by congr 1
      rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hlt
  · have hMpos : 0 < M.length := Nat.pos_of_ne_zero hM0
    by_cases hlast : iv + 1 = (L1 ++ M).length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlast, Nat.mod_self]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      rw [h0, hMget (iv - L1.length) (by omega), hstart]
      have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']
      exact ((isChain_iff_get L2).mp h2.2 0 (by omega)).symm
    · have hlt : iv + 1 < (L1 ++ M).length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt hlt
      by_cases hi1 : iv + 1 < L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hi1 := by congr 1
        rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hi1
      · by_cases hi2 : iv + 1 = L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast1 : L1[iv]'(by omega) = L1[L1.length - 1]'(by omega) := by congr 1; omega
          rw [hlast1, hend, hMget _ (by omega)]
          have hM0' : L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)]'(by omega) =
              L2[L2.length - 2]'(by omega) := by congr 1; omega
          rw [hM0']
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2) (by omega)
          have h2' : L2.length - 2 + 1 = L2.length - 1 := by omega
          simpa [h2'] using hstep.symm
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          rw [hMget (iv - L1.length) (by omega), hMget _ (by omega)]
          have hstep := (isChain_iff_get L2).mp h2.2
            (L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)) (by omega)
          have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) =
              L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length) + 1]'(by omega) := by
            congr 1; omega
          rw [h1']; exact hstep.symm

private lemma simplify_chain {W : Type*} [DecidableEq W] {H : SimpleGraph W} :
    ∀ (L : List W) (hne : L ≠ []), L.IsChain H.Adj →
      ∃ L' : List W, IsSimplePath H L' ∧ (∀ x ∈ L', x ∈ L) ∧
        ∃ hne' : L' ≠ [], L'.head hne' = L.head hne ∧ L'.getLast hne' = L.getLast hne := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hne hch
    by_cases hnd : L.Nodup
    · exact ⟨L, ⟨hnd, hch⟩, fun _ h => h, hne, rfl, rfl⟩
    · have hdup : ∃ i j : Fin L.length, i.val < j.val ∧ L.get i = L.get j := by
        by_contra hall; push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_get]
        intro a b hab
        by_contra hneab
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hneab) with hlt | hgt
        · exact hall a b hlt hab
        · exact hall b a hgt hab.symm
      obtain ⟨i, j, hij, hEq⟩ := hdup
      let L1 := L.take (i.val + 1) ++ L.drop (j.val + 1)
      have hL1_len : L1.length < L.length := by
        simp only [L1, List.length_append, List.length_take, List.length_drop]; omega
      have hL1_ne : L1 ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [L1, List.length_append, List.length_take, List.length_drop, List.length_nil] at this
        omega
      have hL1_sub : ∀ x ∈ L1, x ∈ L := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have hL1_head : L1.head hL1_ne = L.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        have htl : 0 < (L.take (i.val + 1)).length := by simp only [List.length_take]; omega
        simp only [L1, List.getElem_append_left htl, List.getElem_take]
      have hL1_last : L1.getLast hL1_ne = L.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        by_cases hjend : j.val + 1 = L.length
        · have hdrop : L.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [L1, hdrop, List.append_nil, List.length_take, List.getElem_take]
          have h1 : min (i.val + 1) L.length - 1 = i.val := by omega
          have h2 : L.length - 1 = j.val := by omega
          simpa [h1, h2] using hEq
        · rw [List.getElem_append_right (by simp only [L1, List.length_append, List.length_take, List.length_drop]; omega)]
          simp only [List.getElem_drop]
          congr 1; simp only [L1, List.length_append, List.length_take, List.length_drop]; omega
      have hL1_ch : L1.IsChain H.Adj := by
        rw [isChain_iff_get]
        intro k hk
        have htlen : (L.take (i.val + 1)).length = i.val + 1 := by simp only [List.length_take]; omega
        by_cases hk1 : k + 1 < i.val + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]
          exact (isChain_iff_get L).mp hch k (by omega)
        · by_cases hk2 : k + 1 = i.val + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_take, List.getElem_drop]
            have hki : k = i.val := by omega
            have hLi : L[k]'(by omega) = L[j.val]'j.isLt := by simpa [hki] using hEq
            have hLj1 : L[j.val + 1 + (k + 1 - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1]'(by simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by
              congr 1; omega
            rw [hLi, hLj1]
            exact (isChain_iff_get L).mp hch j.val (by
              simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_drop]
            have hstep := (isChain_iff_get L).mp hch (j.val + 1 + (k - (i.val + 1))) (by
              simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega)
            have ha1 : L[j.val + 1 + (k - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1))]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by
              congr 1; omega
            have ha2 : L[j.val + 1 + (k + 1 - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1)) + 1]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by
              congr 1; omega
            rw [ha1, ha2]; exact hstep
      obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := ih L1.length (by omega) L1 rfl hL1_ne hL1_ch
      exact ⟨L', hL'p, fun x hx => hL1_sub x (hL'sub x hx), hne', hhd'.trans hL1_head, htl'.trans hL1_last⟩

private lemma walk_to_chain {W : Type*} {H : SimpleGraph W} {u v : W} (w : H.Walk u v) :
    ∃ L : List W, L.IsChain H.Adj ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  induction w with
  | nil => exact ⟨[_], List.isChain_singleton _, List.cons_ne_nil _ _, rfl, rfl⟩
  | @cons a b c hab _ ih =>
    obtain ⟨L, hch, hne, hhd, htl⟩ := ih
    refine ⟨a :: L, ?_, List.cons_ne_nil _ _, rfl, ?_⟩
    · cases L with
      | nil => exact absurd rfl hne
      | cons x xs =>
        change x = b at hhd
        exact List.isChain_cons_cons.mpr ⟨hhd.symm ▸ hab, hch⟩
    · simpa [List.getLast_cons hne] using htl

private lemma chain_to_reachable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x : V} :
    ∀ (M : List (S : Set V)) (hMne : M ≠ [])
      (u v : ((S.erase x : Finset V) : Set V)),
      M.IsChain (G.induce (S : Set V)).Adj →
      (∀ z ∈ M, z.1 ≠ x) →
      (M.head hMne).1 = u.1 → (M.getLast hMne).1 = v.1 →
      (G.induce ((S.erase x : Finset V) : Set V)).Reachable u v := by
  intro M
  induction M with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro hne u v hch hnot hhd htl
    cases t with
    | nil =>
      have huv : u = v := Subtype.ext (hhd.symm.trans htl)
      rw [huv]
    | cons b r =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      have hbne : b.1 ≠ x := hnot b (by simp)
      let b' : ((S.erase x : Finset V) : Set V) := ⟨b.1, Finset.mem_erase.mpr ⟨hbne, b.2⟩⟩
      have h1 : (G.induce ((S.erase x : Finset V) : Set V)).Adj u b' := by
        change G.Adj u.1 b.1
        rw [← hhd]; exact hab
      have h2 := ih (List.cons_ne_nil b r) b' v hrest
        (fun z hz => hnot z (List.mem_cons_of_mem a hz))
        rfl (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using htl)
      exact h1.reachable.trans h2

private lemma isTwoConnectedG_of_on {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (h2c : IsTwoConnectedOn G S) :
    IsTwoConnectedG (G.induce (S : Set V)) := by
  have hpath_avoid : ∀ (x u v : (S : Set V)), u ≠ x → v ≠ x →
      ∃ L : List (S : Set V), IsSimplePath (G.induce (S : Set V)) L ∧ x ∉ L ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
    intro x u v hux hvx
    have hconn := h2c.2 x.1 x.2
    let u' : ((S.erase x.1 : Finset V) : Set V) :=
      ⟨u.1, Finset.mem_erase.mpr ⟨fun e => hux (Subtype.ext e), u.2⟩⟩
    let v' : ((S.erase x.1 : Finset V) : Set V) :=
      ⟨v.1, Finset.mem_erase.mpr ⟨fun e => hvx (Subtype.ext e), v.2⟩⟩
    obtain ⟨w⟩ := hconn.preconnected u' v'
    obtain ⟨L0, hch0, hne0, hhd0, htl0⟩ := walk_to_chain w
    let lift : ((S.erase x.1 : Finset V) : Set V) → (S : Set V) :=
      fun z => ⟨z.1, Finset.mem_of_mem_erase z.2⟩
    let L1 : List (S : Set V) := L0.map lift
    have hne1 : L1 ≠ [] := by simpa [L1] using hne0
    have hch1 : L1.IsChain (G.induce (S : Set V)).Adj := by
      rw [isChain_iff_get]
      intro i hi
      simp only [L1, List.length_map] at hi
      simp only [L1, List.getElem_map]
      exact (isChain_iff_get L0).mp hch0 i hi
    have hxnot1 : x ∉ L1 := by
      intro hmem
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
      have hne : z.1 ≠ x.1 := (Finset.mem_erase.mp z.2).1
      exact hne (congrArg Subtype.val hz)
    have hhd1 : L1.head hne1 = u := by
      rw [List.head_eq_getElem_zero]
      simp only [L1, List.getElem_map]
      have h0 : L0[0]'(List.length_pos_iff.mpr hne0) = u' := by
        simpa [List.head_eq_getElem_zero] using hhd0
      rw [h0]
    have htl1 : L1.getLast hne1 = v := by
      rw [List.getLast_eq_getElem]
      simp only [L1, List.length_map, List.getElem_map]
      have hl : L0[L0.length - 1]'(by have := List.length_pos_iff.mpr hne0; omega) = v' := by
        simpa [List.getLast_eq_getElem] using htl0
      rw [hl]
    obtain ⟨L, hLp, hLsub, hneL, hhdL, htlL⟩ := simplify_chain L1 hne1 hch1
    exact ⟨L, hLp, fun hxL => hxnot1 (hLsub x hxL), hneL, hhdL.trans hhd1, htlL.trans htl1⟩
  refine ⟨fun u v => ?_, hpath_avoid⟩
  have hcard : 0 < ((S.erase u.1).erase v.1).card := by
    have h1 := Finset.card_erase_of_mem u.2
    by_cases huv : v.1 ∈ S.erase u.1
    · have h2 := Finset.card_erase_of_mem huv
      have := h2c.1; omega
    · rw [Finset.erase_eq_of_notMem huv]
      have := h2c.1; omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hcard
  have hxv : x0 ≠ v.1 := (Finset.mem_erase.mp hx0).1
  have hxu : x0 ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx0).2).1
  have hxS : x0 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx0).2).2
  obtain ⟨L, hLp, _, hne, hhd, htl⟩ :=
    hpath_avoid ⟨x0, hxS⟩ u v (fun e => hxu (congrArg Subtype.val e).symm)
      (fun e => hxv (congrArg Subtype.val e).symm)
  exact ⟨L, hLp, hne, hhd, htl⟩

private lemma isTwoConnectedOn_of_G {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (h3 : 3 ≤ S.card)
    (h2c : IsTwoConnectedG (G.induce (S : Set V))) :
    IsTwoConnectedOn G S := by
  refine ⟨h3, fun x hx => ?_⟩
  have hne : Nonempty ((S.erase x : Finset V) : Set V) := by
    have hpos : 0 < (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨y, hy⟩⟩
  refine ⟨fun u v => ?_⟩
  let uS : (S : Set V) := ⟨u.1, Finset.mem_of_mem_erase u.2⟩
  let vS : (S : Set V) := ⟨v.1, Finset.mem_of_mem_erase v.2⟩
  let xS : (S : Set V) := ⟨x, hx⟩
  have hux : uS ≠ xS := fun e => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val e)
  have hvx : vS ≠ xS := fun e => (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val e)
  obtain ⟨L, hLp, hxnot, hneL, hhd, htl⟩ := h2c.2 xS uS vS hux hvx
  exact chain_to_reachable L hneL u v hLp.2
    (fun z hz heq => hxnot ((Subtype.ext (show z.1 = xS.1 from heq)) ▸ hz))
    (congrArg Subtype.val hhd) (congrArg Subtype.val htl)

private lemma reach_cut {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (sz : 3 ≤ Fintype.card W) (h : ¬ IsTwoConnectedG H) :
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

private lemma separate_on {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hn : 3 ≤ S.card) (nc : ¬ IsTwoConnectedOn G S) :
    ∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card - 1 = S.card ∧ edgeCount G S = edgeCount G A + edgeCount G B := by
  have ncG : ¬ IsTwoConnectedG (G.induce (S : Set V)) := fun h => nc (isTwoConnectedOn_of_G hn h)
  let H : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hcardS : Fintype.card (S : Set V) = S.card := by simp
  obtain ⟨R, z, u, v, hu, uz, hv, vz, sep⟩ := reach_cut H (by omega) ncG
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
    let j : (S : Set V) := ⟨b, sb (mem_of_mem_erase hb)⟩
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
  have p := edgeCount_sdiff_split G ts
  change edgeCount G S = edgeCount G T + edgeCount G B + crossEdges G B T at p
  have a := edgeCount_erase G (mem_insert_self z.val T)
  rw [erase_insert zt,
    show degIn G (insert z.val T) z.val = degIn G T z.val by simp [degIn, filter_insert]] at a
  have l : crossEdges G B T = degIn G T z.val := by
    rw [crossEdges_eq_sum_deg, sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne, hb⟩) e.symm)
  rw [eq]; omega

/-! ### Bridge chain and path lemma -/

private structure Bridge {W : Type*} (H : SimpleGraph W) (P : List W) where
  a : ℕ
  b : ℕ
  ha : a < b
  hb : b < P.length
  path : List W
  hpath : IsSimplePath H path
  hlen : 2 ≤ path.length
  hstart : path[0]'(by omega) = P[a]'(by omega)
  hend : path[path.length - 1]'(by omega) = P[b]'hb
  hint : ∀ (j : ℕ), 0 < j → ∀ (_hj2 : j + 1 < path.length), path[j]'(by omega) ∉ P

private lemma exists_bridge_across {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnectedG H) {P : List W} (hP : IsSimplePath H P)
    {h : ℕ} (hh0 : 0 < h) (hhp : h + 1 < P.length) :
    ∃ B : Bridge H P, B.a < h ∧ h < B.b := by
  classical
  have hne0 : P[0]'(by omega) ≠ P[h]'(by omega) := by
    intro heq
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨h, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hnel : P[P.length - 1]'(by omega) ≠ P[h]'(by omega) := by
    intro heq
    have hfin : (⟨P.length - 1, by omega⟩ : Fin P.length) = ⟨h, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  obtain ⟨L0, hL0p, hnh, hne0L, hhd0, htl0⟩ :=
    h2c.2 (P[h]'(by omega)) (P[0]'(by omega)) (P[P.length - 1]'(by omega)) hne0 hnel
  have hex_hi : ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb := by
    refine ⟨L0.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne0L) (by omega),
      P.length - 1, by omega, by omega, ?_⟩
    simpa [List.getLast_eq_getElem] using htl0
  let q_nat := Nat.find hex_hi
  obtain ⟨hq_lt, b, hb_gt, hb_lt, hq_eq⟩ := Nat.find_spec hex_hi
  have hq_min : ∀ k < q_nat, ∀ hk : k < L0.length, ∀ b' : ℕ, h < b' →
      ∀ hb' : b' < P.length, L0[k]'hk ≠ P[b']'hb' := by
    intro k hk hklt b' hb' hb'lt heq
    exact Nat.find_min hex_hi hk ⟨hklt, b', hb', hb'lt, heq⟩
  have hq_pos : 0 < q_nat := by
    by_contra h0
    have hq0 : q_nat = 0 := by omega
    have h0eq : L0[0]'(by omega) = P[0]'(by omega) := by simpa [List.head_eq_getElem_zero] using hhd0
    have hq0eq : L0[0]'(by omega) = L0[q_nat]'hq_lt := by congr 1; omega
    have heq : P[0]'(by omega) = P[b]'hb_lt := by rw [← h0eq, hq0eq, hq_eq]
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨b, hb_lt⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  let loSet : Finset ℕ := (Finset.range q_nat).filter (fun p =>
    ∃ hp : p < L0.length, ∃ a : ℕ, a < h ∧ ∃ ha : a < P.length, L0[p]'hp = P[a]'ha)
  have h0_mem : 0 ∈ loSet := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hq_pos, by omega, 0, hh0, by omega, ?_⟩
    simpa [List.head_eq_getElem_zero] using hhd0
  let p_nat := loSet.max' ⟨0, h0_mem⟩
  have hp_mem : p_nat ∈ loSet := Finset.max'_mem loSet ⟨0, h0_mem⟩
  have hp_lt_q : p_nat < q_nat := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  obtain ⟨hp_lt, a, ha_lt, ha_P, hp_eq⟩ := (Finset.mem_filter.mp hp_mem).2
  let Bpath := sliceFwd L0 p_nat q_nat
  have hBp : IsSimplePath H Bpath := sliceFwd_isSimplePath hL0p (by omega) hq_lt
  have hBlen : 2 ≤ Bpath.length := by rw [sliceFwd_length (by omega) hq_lt]; omega
  refine ⟨⟨a, b, by omega, hb_lt, Bpath, hBp, hBlen, ?_, ?_, ?_⟩, ha_lt, hb_gt⟩
  · rw [sliceFwd_getElem (by omega) hq_lt]; simpa using hp_eq
  · rw [sliceFwd_getElem (by omega) hq_lt]
    have hidx : p_nat + (Bpath.length - 1) = q_nat := by rw [sliceFwd_length (by omega) hq_lt]; omega
    simpa [hidx] using hq_eq
  · intro j hj1 hj2 hmemP
    rw [sliceFwd_getElem (by omega) hq_lt] at hmemP
    rw [sliceFwd_length (by omega) hq_lt] at hj2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmemP
    by_cases hlt : idx < h
    · have hmem : p_nat + j ∈ loSet := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, idx, hlt, hidx_lt, hidx_eq.symm⟩
      have hle := Finset.le_max' loSet (p_nat + j) hmem
      omega
    · by_cases heqh : idx = h
      · apply hnh
        have : P[h]'(by omega) = L0[p_nat + j]'(by omega) := by simpa [heqh] using hidx_eq
        rw [this]; exact List.getElem_mem _
      · exact hq_min (p_nat + j) (by omega) (by omega) idx (by omega) hidx_lt hidx_eq.symm

private lemma merge_intersecting_bridges {W : Type*} [DecidableEq W] {H : SimpleGraph W} {P : List W}
    (hPnd : P.Nodup) (B1 B2 : Bridge H P) (hab : B1.a < B2.b)
    {j1 j2 : ℕ} (hj1a : 0 < j1) (hj1b : j1 + 1 < B1.path.length)
    (hj2a : 0 < j2) (hj2b : j2 + 1 < B2.path.length)
    (hmeet : B1.path[j1]'(by omega) = B2.path[j2]'(by omega)) :
    ∃ B : Bridge H P, B.a = B1.a ∧ B.b = B2.b := by
  let L1 := sliceFwd B1.path 0 j1
  let L2 := sliceFwd B2.path j2 (B2.path.length - 1)
  have h1p := sliceFwd_isSimplePath B1.hpath (a := 0) (b := j1) (by omega) (by omega)
  have h2p := sliceFwd_isSimplePath B2.hpath (a := j2) (b := B2.path.length - 1) (by omega) (by omega)
  let raw := L1 ++ L2.tail
  have h1len : L1.length = j1 + 1 := sliceFwd_length (by omega) (by omega)
  have h2len : L2.length = B2.path.length - j2 := by
    rw [sliceFwd_length (by omega) (by omega)]; omega
  have hB1a_lt : B1.a < P.length := by have := B1.ha; have := B1.hb; omega
  have hraw_ne : raw ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [raw, List.length_append, h1len, List.length_nil] at this; omega
  have hraw_ch : raw.IsChain H.Adj := by
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1p.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have h1e : L1[i]'(by omega) = B1.path[j1]'(by omega) := by
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
        have h2e : L2[i + 1 - L1.length + 1]'(by have := @List.length_tail W L2; omega) =
            B2.path[j2 + 1]'(by omega) := by
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
        rw [h1e, h2e, hmeet]
        exact (isChain_iff_get B2.path).mp B2.hpath.2 j2 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2p.2 (i - L1.length + 1) (by
          have := @List.length_tail W L2; omega)
        have hidx : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [hidx] using hstep
  obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := simplify_chain raw hraw_ne hraw_ch
  have hhd_eq : L'.head hne' = P[B1.a]'hB1a_lt := by
    rw [hhd', List.head_eq_getElem_zero]
    rw [List.getElem_append_left (by omega : 0 < L1.length)]
    rw [sliceFwd_getElem (by omega) (by omega)]; simpa using B1.hstart
  have htl_eq : L'.getLast hne' = P[B2.b]'B2.hb := by
    rw [htl', List.getLast_eq_getElem]
    have htpos : 0 < L2.tail.length := by rw [List.length_tail]; omega
    rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    simp only [List.getElem_tail]
    rw [sliceFwd_getElem (by omega) (by omega)]
    have hidx : j2 + ((raw.length - 1 - L1.length) + 1) = B2.path.length - 1 := by
      rw [show raw.length = L1.length + L2.tail.length from List.length_append, List.length_tail]; omega
    simpa [hidx] using B2.hend
  have hL'len : 2 ≤ L'.length := by
    by_contra hlt
    have h1 : L'.length = 1 := by have := List.length_pos_iff.mpr hne'; omega
    have hEq : L'.head hne' = L'.getLast hne' := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    rw [hhd_eq, htl_eq] at hEq
    have hfin : (⟨B1.a, hB1a_lt⟩ : Fin P.length) = ⟨B2.b, B2.hb⟩ :=
      List.nodup_iff_injective_get.mp hPnd hEq
    have := congrArg Fin.val hfin; dsimp at this; omega
  refine ⟨⟨B1.a, B2.b, hab, B2.hb, L', hL'p, hL'len,
    by simpa [List.head_eq_getElem_zero] using hhd_eq,
    by simpa [List.getLast_eq_getElem] using htl_eq, ?_⟩, rfl, rfl⟩
  intro j hj1 hj2 hmemP
  have hmem_raw : L'[j]'(by omega) ∈ raw := hL'sub _ (List.getElem_mem _)
  have hne_start : L'[j]'(by omega) ≠ P[B1.a]'hB1a_lt := by
    rw [← hhd_eq, List.head_eq_getElem_zero]; intro heq
    have hfin : (⟨j, by omega⟩ : Fin L'.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hL'p.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hne_end : L'[j]'(by omega) ≠ P[B2.b]'B2.hb := by
    rw [← htl_eq, List.getLast_eq_getElem]; intro heq
    have hfin : (⟨j, by omega⟩ : Fin L'.length) = ⟨L'.length - 1, by omega⟩ :=
      List.nodup_iff_injective_get.mp hL'p.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  rcases List.mem_append.mp hmem_raw with hL1m | hL2m
  · obtain ⟨k, _, hkj, hklt, hkeq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hL1m
    by_cases hk0 : k = 0
    · apply hne_start; rw [← hkeq]; simpa [hk0] using B1.hstart
    · exact B1.hint k (by omega) (by omega) (hkeq ▸ hmemP)
  · have hL2m' : L'[j]'(by omega) ∈ L2 := List.mem_of_mem_tail hL2m
    obtain ⟨k, hkj, hke, hklt, hkeq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hL2m'
    by_cases hkend : k = B2.path.length - 1
    · apply hne_end; rw [← hkeq]; simpa [hkend] using B2.hend
    · exact B2.hint k (by omega) (by omega) (hkeq ▸ hmemP)

private def ValidBridgeChain {W : Type*} {H : SimpleGraph W} {P : List W} (r s : ℕ)
    (cs : List (Bridge H P)) : Prop :=
  ∃ _hne : 0 < cs.length,
    cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
    ∀ (t : ℕ) (ht : t + 1 < cs.length), cs[t + 1].a < cs[t].b

private lemma exists_valid_bridge_chain {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnectedG H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ValidBridgeChain r s cs := by
  have hstep : ∀ (k : ℕ), ∀ (cs : List (Bridge H P)) (hne : 0 < cs.length),
      cs[0].a < r →
      (∀ (t : ℕ) (ht : t + 1 < cs.length), cs[t + 1].a < cs[t].b) →
      s + 1 - cs[cs.length - 1].b ≤ k →
      r < cs[cs.length - 1].b →
      ∃ cs' : List (Bridge H P), ValidBridgeChain r s cs' := by
    intro k
    induction k with
    | zero =>
      intro cs hne h0 hov hle _
      exact ⟨cs, hne, h0, by omega, hov⟩
    | succ k ih =>
      intro cs hne h0 hov hle hrb
      by_cases hdone : s < cs[cs.length - 1].b
      · exact ⟨cs, hne, h0, hdone, hov⟩
      · have hcur_lt : cs[cs.length - 1].b + 1 < P.length := by omega
        obtain ⟨B, hBa, hBb⟩ :=
          exists_bridge_across h2c hP (h := cs[cs.length - 1].b) (by omega) hcur_lt
        apply ih (cs ++ [B]) (by simp)
        · rw [List.getElem_append_left hne]; exact h0
        · intro t ht
          have hlen_app : (cs ++ [B]).length = cs.length + 1 := by simp
          by_cases ht1 : t + 1 < cs.length
          · rw [List.getElem_append_left ht1, List.getElem_append_left (by omega)]
            exact hov t ht1
          · have hteq : t + 1 = cs.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            have h0' : t + 1 - cs.length = 0 := by omega
            have hlast : cs[t]'(by omega) = cs[cs.length - 1]'(by omega) := by congr 1; omega
            simpa [h0', hlast] using hBa
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]; omega
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]; omega
  obtain ⟨B0, hB0a, hB0b⟩ := exists_bridge_across h2c hP (h := r) hr0 (by omega)
  exact hstep (s + 1 - B0.b) [B0] (by simp) (by simpa using hB0a)
    (fun t ht => by simp at ht) (le_refl _) (by simpa using hB0b)

private lemma exists_minimal_bridge_chain {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnectedG H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ∃ hne : 0 < cs.length,
      cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
      (∀ (t : ℕ) (ht : t + 1 < cs.length),
        cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b) ∧
      (∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a) ∧
      (∀ (h2 : 1 < cs.length), r ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ s) ∧
      (∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
        ∀ (j1 : ℕ), 0 < j1 → ∀ (_hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
        ∀ (j2 : ℕ), 0 < j2 → ∀ (_hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
        (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega)) := by
  classical
  have hex : ∃ n : ℕ, ∃ cs : List (Bridge H P), cs.length = n ∧ ValidBridgeChain r s cs := by
    obtain ⟨cs, hcs⟩ := exists_valid_bridge_chain h2c hP hr0 hrs hsp
    exact ⟨cs.length, cs, rfl, hcs⟩
  let n_min := Nat.find hex
  obtain ⟨cs, hlen, hvalid⟩ := Nat.find_spec hex
  have hmin : ∀ cs' : List (Bridge H P), ValidBridgeChain r s cs' → cs.length ≤ cs'.length := by
    intro cs' hcs'
    by_contra hlt
    exact Nat.find_min hex (by omega : cs'.length < n_min) ⟨cs', rfl, hcs'⟩
  obtain ⟨hne, hstart, hend, hov⟩ := hvalid
  have hno_skip : ∀ (i j : ℕ) (hj : j < cs.length) (hij : i + 2 ≤ j),
      (cs[i]'(by omega)).b ≤ (cs[j]'hj).a := by
    intro i j hj hij
    by_contra hlt
    let cs' := cs.take (i + 1) ++ cs.drop j
    have hcs'_len : cs'.length < cs.length := by
      simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
    have hvalid' : ValidBridgeChain r s cs' := by
      have hcs'_pos : 0 < cs'.length := by
        simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
      refine ⟨hcs'_pos, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by simp only [List.length_take]; omega)]
        simp only [List.getElem_take]; exact hstart
      · rw [List.getElem_append_right (by simp only [cs', List.length_append, List.length_take, List.length_drop]; omega)]
        simp only [List.getElem_drop]
        convert hend using 2; congr 1
        simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
      · intro t ht
        have htl : (cs.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
        by_cases ht1 : t + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hov t (by omega)
        · by_cases ht2 : t + 1 = i + 1
          · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            simp only [List.getElem_take, List.getElem_drop]
            convert (show (cs[j]'hj).a < (cs[i]'(by omega)).b by omega) using 2 <;> (congr 1; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_drop]
            have hstep := hov (j + (t - (i + 1))) (by
              simp only [cs', List.length_append, List.length_take, List.length_drop] at ht; omega)
            convert hstep using 2 <;> (congr 1; omega)
    have := hmin cs' hvalid'; omega
  have h1_ge_r : ∀ (h2 : 1 < cs.length), r ≤ cs[1].a := by
    intro h2; by_contra hlt
    let cs' := cs.tail
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨by simp [cs']; omega, ?_, ?_, ?_⟩
      · simp only [cs', List.getElem_tail]
        exact show (cs[0 + 1]'(by omega)).a < r by simpa using (show cs[1].a < r by omega)
      · simp only [cs', List.getElem_tail, List.length_tail]
        convert hend using 2; congr 1; omega
      · intro t ht
        simp only [cs', List.getElem_tail, List.length_tail] at ht ⊢
        exact hov (t + 1) (by omega)
    have := hmin cs' hvalid'; simp [cs'] at this; omega
  have h2_le_s : ∀ (h2 : 1 < cs.length), cs[cs.length - 2].b ≤ s := by
    intro h2; by_contra hlt
    let cs' := cs.take (cs.length - 1)
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨by simp [cs']; omega, ?_, ?_, ?_⟩
      · simp only [cs', List.getElem_take]; exact hstart
      · simp only [cs', List.getElem_take, List.length_take]
        convert (show s < cs[cs.length - 2].b by omega) using 2; congr 1; omega
      · intro t ht
        simp only [cs', List.getElem_take, List.length_take] at ht ⊢
        exact hov t (by omega)
    have := hmin cs' hvalid'; simp [cs'] at this; omega
  have hmono : ∀ (t : ℕ) (ht : t + 1 < cs.length),
      cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b := by
    intro t ht
    refine ⟨?_, hov t ht, ?_⟩
    · by_cases ht0 : t = 0
      · subst ht0; have := h1_ge_r ht; simpa using (show cs[0].a < cs[1].a by omega)
      · have h1 := hov (t - 1) (by omega)
        have h2 := hno_skip (t - 1) (t + 1) ht (by omega)
        have heq : cs[t - 1 + 1]'(by omega) = cs[t]'(by omega) := by congr 1; omega
        rw [heq] at h1; omega
    · by_cases hlast : t + 2 = cs.length
      · have h1 := h2_le_s (by omega)
        have heq1 : cs[cs.length - 2]'(by omega) = cs[t]'(by omega) := by congr 1; omega
        have heq2 : cs[cs.length - 1]'(by omega) = cs[t + 1]'ht := by congr 1; omega
        rw [heq1] at h1; rw [heq2] at hend; omega
      · have h1 := hno_skip t (t + 2) (by omega) (by omega)
        have h2 := hov (t + 1) (by omega)
        have heq : cs[t + 1 + 1]'(by omega) = cs[t + 2]'(by omega) := by congr 1
        rw [heq] at h2; omega
  have hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (_hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (_hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
      (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega) := by
    intro t1 t2 ht1 ht2 ht12 j1 hj1a hj1b j2 hj2a hj2b hmeet
    have ha_lt_b : (cs[t1]'ht1).a < (cs[t2]'ht2).b := by
      have hbi : ∀ d : ℕ, ∀ hd : t1 + d < cs.length, (cs[t1]'ht1).a < (cs[t1 + d]'hd).b := by
        intro d
        induction d with
        | zero => intro _; exact (cs[t1]'ht1).ha
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := (hmono (t1 + d) hd).2.2
          have heq : cs[t1 + (d + 1)]'hd = cs[t1 + d + 1]'hd := by congr 1
          rw [heq]; omega
      have := hbi (t2 - t1) (by omega)
      have hidx : t1 + (t2 - t1) = t2 := by omega
      simpa [hidx] using this
    obtain ⟨B, hBa, hBb⟩ :=
      merge_intersecting_bridges hP.1 (cs[t1]'ht1) (cs[t2]'ht2) ha_lt_b hj1a hj1b hj2a hj2b hmeet
    let cs' := cs.take t1 ++ [B] ++ cs.drop (t2 + 1)
    have hcs'_len : cs'.length < cs.length := by
      simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
    have htl : (cs.take t1).length = t1 := by simp only [List.length_take]; omega
    have hcs'_pos : 0 < cs'.length := by
      simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨hcs'_pos, ?_, ?_, ?_⟩
      · by_cases ht10 : t1 = 0
        · have htk : cs.take t1 = [] := by simp [ht10]
          simp only [cs', htk, List.nil_append, List.singleton_append, List.getElem_cons_zero]
          rw [hBa]; simpa [ht10] using hstart
        · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htl]; omega),
              List.getElem_append_left (by omega : 0 < (cs.take t1).length)]
          simp only [List.getElem_take]; exact hstart
      · by_cases ht2e : t2 + 1 = cs.length
        · have hdr : cs.drop (t2 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [cs', hdr, List.append_nil]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, htl]; omega)]
          have h0 : (cs.take t1 ++ [B]).length - 1 - (cs.take t1).length = 0 := by
            simp only [List.length_append, List.length_singleton, htl]; omega
          simp only [h0, List.getElem_singleton, hBb]
          have hidx : t2 = cs.length - 1 := by omega
          simpa [hidx] using hend
        · rw [List.getElem_append_right (by simp only [cs', List.length_append, List.length_singleton, List.length_drop, htl]; omega)]
          simp only [List.getElem_drop]
          convert hend using 2; congr 1
          simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
      · intro t ht
        have h1len : (cs.take t1 ++ [B]).length = t1 + 1 := by
          simp only [List.length_append, List.length_singleton, htl]
        have ht_lt : t + 1 < cs'.length := ht
        have hcs'_eq : cs'.length = t1 + 1 + (cs.length - (t2 + 1)) := by
          simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
        by_cases h1 : t + 1 < t1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hov t (by omega)
        · by_cases h2 : t + 1 = t1
          · have hL : cs'[t + 1]'ht = B := by
              dsimp only [cs']
              rw [List.getElem_append_left (by omega : t + 1 < (cs.take t1 ++ [B]).length),
                  List.getElem_append_right (by omega : (cs.take t1).length ≤ t + 1)]
              have h0 : t + 1 - (cs.take t1).length = 0 := by omega
              simp only [h0, List.getElem_singleton]
            have hR : cs'[t]'(by omega) = cs[t]'(by omega) := by
              dsimp only [cs']
              rw [List.getElem_append_left (by omega : t < (cs.take t1 ++ [B]).length),
                  List.getElem_append_left (by omega : t < (cs.take t1).length)]
              simp only [List.getElem_take]
            rw [hL, hR, hBa]
            have hstep := hov t (by omega); convert hstep using 2; congr 1; omega
          · by_cases h3 : t = t1
            · have hL : cs'[t + 1]'ht = cs[t2 + 1]'(by omega) := by
                dsimp only [cs']
                rw [List.getElem_append_right (by omega : (cs.take t1 ++ [B]).length ≤ t + 1)]
                simp only [List.getElem_drop]; congr 1; omega
              have hR : cs'[t]'(by omega) = B := by
                dsimp only [cs']
                rw [List.getElem_append_left (by omega : t < (cs.take t1 ++ [B]).length),
                    List.getElem_append_right (by omega : (cs.take t1).length ≤ t)]
                have h0 : t - (cs.take t1).length = 0 := by omega
                simp only [h0, List.getElem_singleton]
              rw [hL, hR, hBb]
              exact hov t2 (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_drop]
              have hstep := hov (t2 + 1 + (t - (t1 + 1))) (by omega)
              convert hstep using 2 <;> (congr 1; omega)
    have := hmin cs' hvalid'; omega
  exact ⟨cs, hne, hstart, hend, hmono, fun t ht => hno_skip t (t + 2) ht (by omega),
         fun h2 => ⟨h1_ge_r h2, h2_le_s h2⟩, hdisj⟩

private lemma cycle_of_bridge_chain {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {P : List W} (hP : IsSimplePath H P)
    {r s r' s' : ℕ} (_hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length)
    (cs : List (Bridge H P)) (hne : 0 < cs.length)
    (hstart : cs[0].a < r) (_hend : s < cs[cs.length - 1].b)
    (hmono : ∀ (t : ℕ) (ht : t + 1 < cs.length),
      cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b)
    (hskip : ∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a)
    (h2bd : ∀ (h2 : 1 < cs.length), r ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ s)
    (hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (_hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (_hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
      (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega))
    (hr'a : cs[0].a < r') (hr'r : r' ≤ r) (hadj_r' : H.Adj (P[0]'(by omega)) (P[r']'(by omega)))
    (hs's : s ≤ s') (hs'b : s' < cs[cs.length - 1].b)
    (hadj_s' : H.Adj (P[s']'(by have := (cs[cs.length - 1]'(by omega)).hb; omega))
      (P[P.length - 1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧
      (∀ (i : ℕ) (hi : i < P.length),
        (i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r) ∨ (s ≤ i ∧ i ≤ s') ∨ cs[cs.length - 1].b ≤ i) →
        P[i]'hi ∈ C) := by
  let target (t : ℕ) : ℕ :=
    if ht : t + 1 < cs.length then (cs[t + 1]'ht).a else s'
  have htarget_lt : ∀ (t : ℕ) (ht : t < cs.length), target t < (cs[t]'ht).b := by
    intro t ht
    dsimp only [target]
    split_ifs with h1
    · exact (hmono t h1).2.1
    · have heq : t = cs.length - 1 := by omega
      have hB : cs[t]'ht = cs[cs.length - 1]'(by omega) := by congr 1
      rw [hB]; exact hs'b
  have htarget_ge_r' : r' ≤ target 0 := by
    dsimp only [target]
    split_ifs with h1
    · have h1' : r ≤ (cs[0 + 1]'h1).a := by simpa using (h2bd h1).1
      omega
    · omega
  have htarget_step : ∀ (t : ℕ) (ht : t + 1 < cs.length), (cs[t]'(by omega)).b ≤ target (t + 1) := by
    intro t ht
    dsimp only [target]
    split_ifs with h2
    · exact hskip t h2
    · have hlen2 : 1 < cs.length := by omega
      have hle := (h2bd hlen2).2
      have hB : cs[t]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1; omega
      rw [hB]; omega
  let InUsed (t : ℕ) (bound : ℕ) (x : W) : Prop :=
    (∃ i ≤ bound, ∃ hi : i < P.length, P[i]'hi = x) ∨
    (∃ u ≤ t, ∃ hu : u < cs.length, ∃ j : ℕ, 0 < j ∧ ∃ _hj : j + 1 < (cs[u]'hu).path.length,
      (cs[u]'hu).path[j]'(by omega) = x)
  have hP_not_inUsed : ∀ (t bound idx : ℕ) (hidx : idx < P.length), bound < idx →
      ¬ InUsed t bound (P[idx]'hidx) := by
    intro t bound idx hidx hgt hmem
    rcases hmem with ⟨i, hi_le, hi_lt, heq⟩ | ⟨u, _, hu, j, hj1, hj2, heq⟩
    · have hfin : (⟨i, hi_lt⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
        List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exact (cs[u]'hu).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
  have hB_not_inUsed : ∀ (t bound : ℕ) (ht1 : t + 1 < cs.length)
      (j : ℕ) (hj1 : 0 < j) (hj2 : j + 1 < (cs[t + 1]'ht1).path.length),
      ¬ InUsed t bound ((cs[t + 1]'ht1).path[j]'(by omega)) := by
    intro t bound ht1 j hj1 hj2 hmem
    rcases hmem with ⟨i, _, hi_lt, heq⟩ | ⟨u, hu_le, hu, j0, hj0a, hj0b, heq⟩
    · exact (cs[t + 1]'ht1).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
    · exact hdisj u (t + 1) hu ht1 (by omega) j0 hj0a hj0b j hj1 hj2 heq
  have hind : ∀ (t : ℕ) (ht : t < cs.length),
      ∃ U L : List W,
        IsSimplePath H U ∧ IsSimplePath H L ∧
        ∃ hUlen : 2 ≤ U.length, ∃ hLlen : 2 ≤ L.length,
        U[0]'(by omega) = P[0]'(by omega) ∧ L[0]'(by omega) = P[0]'(by omega) ∧
        U[U.length - 1]'(by omega) = P[(cs[t]'ht).b]'(cs[t]'ht).hb ∧
        L[L.length - 1]'(by omega) = P[target t]'(by have := htarget_lt t ht; have := (cs[t]'ht).hb; omega) ∧
        (∀ x ∈ U, ∀ (j : ℕ), 0 < j → ∀ (_hj : j < L.length), L[j]'(by omega) ≠ x) ∧
        (∀ x ∈ U, InUsed t (cs[t]'ht).b x) ∧
        (∀ x ∈ L, InUsed t (cs[t]'ht).b x) ∧
        (∀ (i : ℕ) (hi : i < P.length), (i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r)) → P[i]'hi ∈ U ∨ P[i]'hi ∈ L) ∧
        (t = cs.length - 1 → ∀ (i : ℕ) (hi : i < P.length), s ≤ i → i ≤ s' → P[i]'hi ∈ U ∨ P[i]'hi ∈ L) := by
    intro t
    induction t with
    | zero =>
      intro ht0
      let B0 := cs[0]'ht0
      have hB0_a : B0.a = cs[0].a := rfl
      have hB0_b : B0.b = cs[0].b := rfl
      have hB0_plen : B0.path.length = (cs[0]'ht0).path.length := rfl
      have hB0a_lt : B0.a < P.length := by have := B0.ha; have := B0.hb; omega
      let U1 := sliceFwd P 0 B0.a
      let U := U1 ++ B0.path.tail
      have hU1p := sliceFwd_isSimplePath hP (a := 0) (b := B0.a) (by omega) hB0a_lt
      have hU1len : U1.length = B0.a + 1 := sliceFwd_length (by omega) hB0a_lt
      have hU1ne : U1 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
      have hB0ne : B0.path ≠ [] := by intro h; have := B0.hlen; rw [h] at this; simp at this
      have hU_join : U1.getLast hU1ne = B0.path.head hB0ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, sliceFwd_getElem (by omega) hB0a_lt]
        have hidx : 0 + (U1.length - 1) = B0.a := by omega
        simpa [hidx] using B0.hstart.symm
      have hU_disj : ∀ x ∈ U1, x ∈ B0.path.tail → False := by
        intro x hx1 hx2
        obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hx1
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hx2
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        by_cases hjend : j + 1 = B0.path.length - 1
        · have hEq : P[B0.b]'B0.hb = P[i]'hiP := by
            rw [← B0.hend, ← hjeq]; congr 1; omega
          have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨i, hiP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; have := B0.ha; omega
        · exact B0.hint (j + 1) (by omega) (by omega)
            (hjeq.symm ▸ (List.getElem_mem hiP : P[i]'hiP ∈ P))
      have hUp : IsSimplePath H U := isSimplePath_append_tail hU1p B0.hpath hU1ne hB0ne hU_join hU_disj
      have hUlen : 2 ≤ U.length := by
        have := @List.length_tail W B0.path; have := B0.hlen
        simp only [U, List.length_append]; omega
      have ht0_lt : target 0 < P.length := by have := htarget_lt 0 ht0; have := B0.hb; omega
      let Ltail := sliceFwd P r' (target 0)
      let L := (P[0]'(by omega)) :: Ltail
      have hLtailp := sliceFwd_isSimplePath hP htarget_ge_r' ht0_lt
      have hLtaillen : Ltail.length = target 0 - r' + 1 := sliceFwd_length htarget_ge_r' ht0_lt
      have h0notL : P[0]'(by omega) ∉ Ltail := by
        intro hmem
        obtain ⟨i, hir', _, hiP, heq⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hmem
        have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨0, by omega⟩ :=
          List.nodup_iff_injective_get.mp hP.1 heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hLp : IsSimplePath H L := by
        refine ⟨List.nodup_cons.mpr ⟨h0notL, hLtailp.1⟩, ?_⟩
        rw [isChain_iff_get]
        intro i hi
        cases i with
        | zero =>
          simp only [L, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [sliceFwd_getElem htarget_ge_r' ht0_lt]; simpa using hadj_r'
        | succ j =>
          simp only [L, List.getElem_cons_succ]
          exact (isChain_iff_get Ltail).mp hLtailp.2 j (by simp only [L, List.length_cons] at hi; omega)
      have hLlen : 2 ≤ L.length := by simp only [L, List.length_cons]; omega
      refine ⟨U, L, hUp, hLp, hUlen, hLlen, ?_, by simp [L], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [U, List.getElem_append_left (by omega : 0 < U1.length)]
        rw [sliceFwd_getElem (by omega) hB0a_lt]
      · have htl_pos : 0 < B0.path.tail.length := by
          have := @List.length_tail W B0.path; have := B0.hlen; omega
        simp only [U]
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (U1 ++ B0.path.tail).length - 1 - U1.length + 1 = B0.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B0.hlen; omega
        have h1 : B0.path[(U1 ++ B0.path.tail).length - 1 - U1.length + 1]'(by omega) =
            B0.path[B0.path.length - 1]'(by omega) := by congr 1
        rw [h1, B0.hend]
      · simp only [L, List.length_cons, Nat.add_sub_cancel]
        have hget : ((P[0]'(by omega)) :: Ltail)[Ltail.length]'(by simp) = Ltail[Ltail.length - 1]'(by omega) := by
          rw [← List.getElem_cons_succ (a := P[0]'(by omega)) (as := Ltail)
            (i := Ltail.length - 1) (h := by simp; omega)]
          congr 1; omega
        rw [hget, sliceFwd_getElem htarget_ge_r' ht0_lt]; congr 1; omega
      · intro x hxU j hj1 hj2 heq
        have hxLtail : x ∈ Ltail := by
          rw [← heq]
          cases j with
          | zero => omega
          | succ m => simp only [L, List.getElem_cons_succ]; exact List.getElem_mem _
        obtain ⟨iL, hiLr', hiLt, hiLP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hxLtail
        rcases List.mem_append.mp hxU with hxU1 | hxB
        · obtain ⟨iU, _, hiUa, hiUP, hEq⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hxU1
          have hfin : (⟨iU, hiUP⟩ : Fin P.length) = ⟨iL, hiLP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B0.path.length - 1
          · have hEq : P[B0.b]'B0.hb = P[iL]'hiLP := by rw [← B0.hend, ← hkeq]; congr 1; omega
            have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨iL, hiLP⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; have := htarget_lt 0 ht0; omega
          · exact B0.hint (k + 1) (by omega) (by omega)
              (hkeq.symm ▸ (List.getElem_mem hiLP : P[iL]'hiLP ∈ P))
      · intro x hxU
        rcases List.mem_append.mp hxU with hxU1 | hxB
        · obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hxU1
          left; exact ⟨i, by have := B0.ha; omega, hiP, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B0.path.length - 1
          · left; refine ⟨B0.b, le_refl _, B0.hb, ?_⟩
            rw [← B0.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨0, le_refl _, ht0, k + 1, by omega, by omega, hkeq⟩
      · intro x hxL
        rcases List.mem_cons.mp hxL with rfl | hxLt
        · left; exact ⟨0, by omega, by omega, rfl⟩
        · obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hxLt
          left; exact ⟨i, by have := htarget_lt 0 ht0; omega, hiP, rfl⟩
      · intro i hi hcond
        rcases hcond with hle | ⟨hr'i, hir⟩
        · left; apply List.mem_append_left
          exact (mem_sliceFwd_iff (by omega) hB0a_lt).mpr ⟨i, by omega, hle, hi, rfl⟩
        · right; apply List.mem_cons_of_mem
          exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, hr'i, by
            dsimp only [target]; split_ifs with h1
            · have h1' : r ≤ (cs[0 + 1]'h1).a := by simpa using (h2bd h1).1
              omega
            · omega, hi, rfl⟩
      · intro hlen1 i hi hsi his'
        right; apply List.mem_cons_of_mem
        have ht0_eq : target 0 = s' := by dsimp only [target]; rw [dif_neg (by omega)]
        exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, by omega, by omega, hi, rfl⟩
    | succ t ih =>
      intro ht1
      obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend,
        hULdisj, hUused, hLused, hcov1, _⟩ := ih (by omega)
      let Bt := cs[t]'(by omega)
      let B1 := cs[t + 1]'ht1
      have hBt_b : Bt.b = (cs[t]'(by omega)).b := rfl
      have hB1_a : B1.a = (cs[t + 1]'ht1).a := rfl
      have hB1_b : B1.b = (cs[t + 1]'ht1).b := rfl
      have hB1_plen : B1.path.length = (cs[t + 1]'ht1).path.length := rfl
      have hBt_lt_B1 : Bt.b < B1.b := (hmono t ht1).2.2
      have htarget_t_eq : target t = B1.a := by dsimp only [target]; rw [dif_pos ht1]
      have hBt_le_targ1 : Bt.b ≤ target (t + 1) := htarget_step t ht1
      have htarg1_lt_B1 : target (t + 1) < B1.b := htarget_lt (t + 1) ht1
      have htarg1_lt_P : target (t + 1) < P.length := by have := B1.hb; omega
      let U' := L ++ B1.path.tail
      let seg := sliceFwd P Bt.b (target (t + 1))
      let L' := U ++ seg.tail
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
      have hUne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen
      have hB1ne : B1.path ≠ [] := by intro h; have := B1.hlen; rw [h] at this; simp at this
      have hsegp := sliceFwd_isSimplePath hP hBt_le_targ1 htarg1_lt_P
      have hseglen : seg.length = target (t + 1) - Bt.b + 1 := sliceFwd_length hBt_le_targ1 htarg1_lt_P
      have hsegne : seg ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
      have hU'_join : L.getLast hLne = B1.path.head hB1ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hLend, B1.hstart]; congr 1
      have hU'_disj : ∀ x ∈ L, x ∈ B1.path.tail → False := by
        intro x hxL hxB
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxB
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        by_cases hjend : j + 1 = B1.path.length - 1
        · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hjeq, ← B1.hend]; congr 1
          exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hLused x hxL)
        · exact hB_not_inUsed t Bt.b ht1 (j + 1) (by omega) (by omega) (hjeq ▸ hLused x hxL)
      have hU'p : IsSimplePath H U' := isSimplePath_append_tail hLp B1.hpath hLne hB1ne hU'_join hU'_disj
      have hL'_join : U.getLast hUne = seg.head hsegne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hUend,
            sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
        simp [hBt_b]
      have hL'_disj : ∀ x ∈ U, x ∈ seg.tail → False := by
        intro x hxU hxS
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxS
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hjeq
        exact hP_not_inUsed t Bt.b (Bt.b + (j + 1)) (by omega) (by omega) (hjeq ▸ hUused x hxU)
      have hL'p : IsSimplePath H L' := isSimplePath_append_tail hUp hsegp hUne hsegne hL'_join hL'_disj
      have hU'len : 2 ≤ U'.length := by simp only [U', List.length_append]; omega
      have hL'len : 2 ≤ L'.length := by simp only [L', List.length_append]; omega
      refine ⟨U', L', hU'p, hL'p, hU'len, hL'len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [U', List.getElem_append_left (by omega : 0 < L.length)]; exact hL0
      · simp only [L', List.getElem_append_left (by omega : 0 < U.length)]; exact hU0
      · have htpos : 0 < B1.path.tail.length := by
          have := @List.length_tail W B1.path; have := B1.hlen; omega
        simp only [U']
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (L ++ B1.path.tail).length - 1 - L.length + 1 = B1.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B1.hlen; omega
        have h1 : B1.path[(L ++ B1.path.tail).length - 1 - L.length + 1]'(by omega) =
            B1.path[B1.path.length - 1]'(by omega) := by congr 1
        rw [h1, B1.hend]
      · by_cases hseg1 : seg.tail.length = 0
        · have hseg_nil : seg.tail = [] := List.eq_nil_of_length_eq_zero hseg1
          have heq_tb : Bt.b = target (t + 1) := by have := @List.length_tail W seg; omega
          simp only [L', hseg_nil, List.append_nil]; rw [hUend]; congr 1
        · have htpos : 0 < seg.tail.length := Nat.pos_of_ne_zero hseg1
          have htpos' : 0 < target (t + 1) - Bt.b := by rw [List.length_tail, hseglen] at htpos; omega
          simp only [L']
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp only [List.getElem_tail]
          rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
          congr 1; rw [List.length_append, List.length_tail, hseglen]; omega
      · intro x hxU' j hj1 hj2 hjeq
        by_cases hjU : j < U.length
        · have hxU : L'[j]'(by omega) = U[j]'hjU := List.getElem_append_left hjU
          rw [hxU] at hjeq
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxL
            by_cases hk0 : k = 0
            · have hx0 : x = P[0]'(by omega) := by rw [← hkeq, ← hL0]; congr 1
              have hU0' : U[j]'hjU = U[0]'(by omega) := by rw [hjeq, hx0, hU0]
              have hfin : (⟨j, hjU⟩ : Fin U.length) = ⟨0, by omega⟩ :=
                List.nodup_iff_injective_get.mp hUp.1 hU0'
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact hULdisj x (hjeq ▸ List.getElem_mem _) k (by omega) hk hkeq
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            have hxU_mem : x ∈ U := hjeq ▸ List.getElem_mem _
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hkeq, ← B1.hend]; congr 1
              exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hUused x hxU_mem)
            · exact hB_not_inUsed t Bt.b ht1 (k + 1) (by omega) (by omega) (hkeq ▸ hUused x hxU_mem)
        · have hxseg : L'[j]'(by omega) =
              seg.tail[j - U.length]'(by simp only [L', List.length_append] at hj2; omega) :=
            List.getElem_append_right (by omega)
          rw [hxseg, List.getElem_tail, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hjeq
          have hidx_gt : Bt.b < Bt.b + (j - U.length + 1) := by omega
          have hidx_le : Bt.b + (j - U.length + 1) ≤ target (t + 1) := by
            simp only [L', List.length_append, List.length_tail] at hj2; omega
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · exact hP_not_inUsed t Bt.b (Bt.b + (j - U.length + 1)) (by omega) hidx_gt
              (hjeq ▸ hLused x hxL)
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hEq : P[B1.b]'B1.hb = P[Bt.b + (j - U.length + 1)]'(by omega) := by
                rw [← B1.hend, hjeq, ← hkeq]; congr 1; omega
              have hfin : (⟨B1.b, B1.hb⟩ : Fin P.length) = ⟨Bt.b + (j - U.length + 1), by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact B1.hint (k + 1) (by omega) (by omega)
                (hkeq.symm ▸ hjeq.symm ▸ (List.getElem_mem (by omega) :
                  P[Bt.b + (j - U.length + 1)]'(by omega) ∈ P))
      · intro x hxU'
        rcases List.mem_append.mp hxU' with hxL | hxB1
        · rcases hLused x hxL with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B1.path.length - 1
          · left; refine ⟨B1.b, le_refl _, B1.hb, ?_⟩; rw [← B1.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨t + 1, le_refl _, ht1, k + 1, by omega, by omega, hkeq⟩
      · intro x hxL'
        rcases List.mem_append.mp hxL' with hxU | hxS
        · rcases hUused x hxU with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · have hxS' : x ∈ seg := List.mem_of_mem_tail hxS
          obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp hxS'
          left; exact ⟨i, by omega, hiP, rfl⟩
      · intro i hi hcond
        rcases hcov1 i hi hcond with hU | hL
        · right; exact List.mem_append_left _ hU
        · left; exact List.mem_append_left _ hL
      · intro hlast i hi hsi his'
        right
        have htarg_eq : target (t + 1) = s' := by dsimp only [target]; rw [dif_neg (by omega)]
        have hBt_le_s : Bt.b ≤ s := by
          have hle := (h2bd (by omega)).2
          have hB : cs[t]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1; omega
          simpa [Bt, hB] using hle
        by_cases heqb : i = Bt.b
        · apply List.mem_append_left
          have hEq : P[i]'hi = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1
          rw [hEq]; exact List.getElem_mem _
        · apply List.mem_append_right
          have hj_lt : i - Bt.b - 1 < seg.tail.length := by rw [List.length_tail]; omega
          have hget : seg.tail[i - Bt.b - 1]'hj_lt = P[i]'hi := by
            rw [List.getElem_tail, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]; congr 1; omega
          rw [← hget]; exact List.getElem_mem _
  obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend,
    hULdisj, hUused, hLused, hcov1, hcov2⟩ := hind (cs.length - 1) (by omega)
  let Bk := cs[cs.length - 1]'(by omega)
  have hBk_b : Bk.b = (cs[cs.length - 1]'(by omega)).b := rfl
  have hBk_hb : Bk.b < P.length := Bk.hb
  have htarg_last : target (cs.length - 1) = s' := by dsimp only [target]; rw [dif_neg (by omega)]
  have hLend' : L[L.length - 1]'(by omega) = P[s']'(by omega) := by simpa [htarg_last] using hLend
  let tailP := sliceFwd P Bk.b (P.length - 1)
  have htailPp := sliceFwd_isSimplePath hP (a := Bk.b) (b := P.length - 1) (by omega) (by omega)
  have htailPlen : tailP.length = P.length - 1 - Bk.b + 1 := sliceFwd_length (by omega) (by omega)
  have htailP_tlen : tailP.tail.length = P.length - 1 - Bk.b := by rw [List.length_tail, htailPlen]; omega
  have htailPne : tailP ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
  have hUne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen
  have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
  let Ufin := U ++ tailP.tail
  let Lfin := L ++ [P[P.length - 1]'(by omega)]
  have hUfin_p : IsSimplePath H Ufin := by
    apply isSimplePath_append_tail hUp htailPp hUne htailPne
    · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hUend,
          sliceFwd_getElem (by omega) (by omega)]; simp [hBk_b]
    · intro x hxU hxT
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxT
      have hj_le : j < P.length - 1 - Bk.b := by change j < tailP.tail.length at hj; omega
      simp only [List.getElem_tail] at hjeq
      rw [sliceFwd_getElem (by omega) (by omega)] at hjeq
      exact hP_not_inUsed (cs.length - 1) Bk.b (Bk.b + (j + 1)) (by omega) (by omega)
        (hjeq ▸ hUused x hxU)
  have hLfin_p : IsSimplePath H Lfin := by
    have hlast_not_L : P[P.length - 1]'(by omega) ∉ L := by
      intro hmem
      by_cases hBk_end : Bk.b = P.length - 1
      · have hEq : P[P.length - 1]'(by omega) = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1; omega
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        by_cases hk0 : k = 0
        · have h0eq : P[0]'(by omega) = P[P.length - 1]'(by omega) := by rw [← hL0, ← hkeq]; congr 1; omega
          have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ :=
            List.nodup_iff_injective_get.mp hP.1 h0eq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · exact hULdisj (P[P.length - 1]'(by omega))
            (hEq.symm ▸ (List.getElem_mem (by omega) : U[U.length - 1]'(by omega) ∈ U)) k (by omega) hk hkeq
      · exact hP_not_inUsed (cs.length - 1) Bk.b (P.length - 1) (by omega) (by have := Bk.hb; omega)
          (hLused _ hmem)
    refine ⟨List.nodup_append.mpr ⟨hLp.1, List.nodup_singleton _, fun x hx y hy hxy => hlast_not_L (by
      rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L).mp hLp.2 i hlt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : i + 1 - L.length = 0 := by omega
      have hli : L[i]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      simp only [h0, List.getElem_singleton, hli, hLend']; exact hadj_s'
  have hUfin_end : Ufin[Ufin.length - 1]'(by simp only [Ufin, List.length_append]; omega) =
      P[P.length - 1]'(by omega) := by
    by_cases htp0 : tailP.tail.length = 0
    · have htnil : tailP.tail = [] := List.eq_nil_of_length_eq_zero htp0
      have hBkeq : Bk.b = P.length - 1 := by have := @List.length_tail W tailP; have := Bk.hb; omega
      simp only [Ufin, htnil, List.append_nil]; rw [hUend]; congr 1
    · have htpos : 0 < tailP.tail.length := Nat.pos_of_ne_zero htp0
      simp only [Ufin]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      simp only [List.getElem_tail]
      rw [sliceFwd_getElem (by have := Bk.hb; omega) (by omega)]
      congr 1; rw [List.length_append, List.length_tail, htailPlen]; have := Bk.hb; omega
  have hLfin_end : Lfin[Lfin.length - 1]'(by simp only [Lfin, List.length_append, List.length_singleton]; omega) =
      P[P.length - 1]'(by omega) := by
    simp only [Lfin, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (le_refl _)]; simp
  have hC := isSimpleCycle_of_two_paths hUfin_p hLfin_p
    (by simp only [Ufin, List.length_append]; omega)
    (by simp only [Lfin, List.length_append, List.length_singleton]; omega)
    (by simp only [Ufin, Lfin, List.length_append, List.length_singleton]; omega)
    (by simp only [Ufin, Lfin, List.getElem_append_left (by omega : 0 < U.length),
          List.getElem_append_left (by omega : 0 < L.length)]; rw [hU0, hL0])
    (by rw [hUfin_end, hLfin_end])
    (by
      intro x hxUfin j hj1 hj2 hjeq
      have hjL : j < L.length := by simp only [Lfin, List.length_append, List.length_singleton] at hj2; omega
      rw [show Lfin[j]'(by omega) = L[j]'hjL from List.getElem_append_left hjL] at hjeq
      rcases List.mem_append.mp hxUfin with hxU | hxT
      · exact hULdisj x hxU j hj1 hjL hjeq
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxT
        simp only [List.getElem_tail, List.length_tail] at hk hkeq
        rw [sliceFwd_getElem (by have := Bk.hb; omega) (by omega)] at hkeq
        exact hP_not_inUsed (cs.length - 1) Bk.b (Bk.b + (k + 1)) (by omega) (by omega)
          (hkeq ▸ hjeq ▸ hLused (L[j]'hjL) (List.getElem_mem _)))
  refine ⟨Ufin ++ (Lfin.reverse.tail.take (Lfin.length - 2)), hC, ?_⟩
  have hmem_of_U_or_L : ∀ x : W, (x ∈ U ∨ x ∈ L) →
      x ∈ Ufin ++ (Lfin.reverse.tail.take (Lfin.length - 2)) := by
    intro x hx
    rcases hx with hxU | hxL
    · exact List.mem_append_left _ (List.mem_append_left _ hxU)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxL
      by_cases hj0 : j = 0
      · apply List.mem_append_left; apply List.mem_append_left
        have hEq : L[j]'hj = U[0]'(by omega) := by rw [hU0, ← hL0]; congr 1
        rw [hEq]; exact List.getElem_mem _
      · apply List.mem_append_right
        have hk_lt : L.length - 1 - j < (Lfin.reverse.tail.take (Lfin.length - 2)).length := by
          simp only [Lfin, List.length_take, List.length_tail, List.length_reverse,
            List.length_append, List.length_singleton]; omega
        have hget : (Lfin.reverse.tail.take (Lfin.length - 2))[L.length - 1 - j]'hk_lt = L[j]'hj := by
          simp only [List.getElem_take, List.getElem_tail, List.getElem_reverse]
          have hidx : Lfin.length - 1 - (L.length - 1 - j + 1) = j := by
            simp only [Lfin, List.length_append, List.length_singleton]; omega
          rw [show Lfin[Lfin.length - 1 - (L.length - 1 - j + 1)]'(by omega) = Lfin[j]'(by
            simp only [Lfin, List.length_append, List.length_singleton]; omega) from by congr 1]
          exact List.getElem_append_left hj
        rw [← hget]; exact List.getElem_mem _
  intro i hi hcond
  rcases hcond with h1 | h2 | h3 | h4
  · exact hmem_of_U_or_L _ (hcov1 i hi (Or.inl h1))
  · exact hmem_of_U_or_L _ (hcov1 i hi (Or.inr h2))
  · exact hmem_of_U_or_L _ (hcov2 rfl i hi h3.1 h3.2)
  · apply List.mem_append_left
    by_cases heq : i = Bk.b
    · apply List.mem_append_left
      have hEq : P[i]'hi = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1
      rw [hEq]; exact List.getElem_mem _
    · apply List.mem_append_right
      have hBk_lt : Bk.b < i := by omega
      have hj_lt : i - Bk.b - 1 < tailP.tail.length := by rw [List.length_tail, htailPlen]; omega
      have hget : tailP.tail[i - Bk.b - 1]'hj_lt = P[i]'hi := by
        rw [List.getElem_tail, sliceFwd_getElem (by have := Bk.hb; omega) (by omega)]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hj_lt

private theorem path_lemma_k {k : ℕ} {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h2c : IsTwoConnectedG H) {P : List W} (hP : IsSimplePath H P)
    (hl : 3 ≤ P.length) (hk : 3 ≤ k)
    (hd : k ≤ degIn H P.toFinset (P[0]'(by omega)) +
      degIn H P.toFinset (P[P.length - 1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧ min k P.length ≤ C.length := by
  classical
  have hp_pos : 0 < P.length := by omega
  let N0idx : Finset ℕ := (Finset.range P.length).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[0]'hp_pos) (P[i]'hi))
  let Nlidx : Finset ℕ := (Finset.range P.length).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hN0_card : N0idx.card = degIn H P.toFinset (P[0]'hp_pos) := by
    unfold degIn
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj⟩, rfl⟩
  have hNl_card : Nlidx.card = degIn H P.toFinset (P[P.length - 1]'(by omega)) := by
    unfold degIn
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj.symm⟩
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj.symm⟩, rfl⟩
  have hN0pos : 0 < N0idx.card := Finset.card_pos.mpr ⟨1,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
      (isChain_iff_get P).mp hP.2 0 (by omega)⟩⟩
  have hNlpos : 0 < Nlidx.card := by
    refine Finset.card_pos.mpr ⟨P.length - 2, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
    have h := (isChain_iff_get P).mp hP.2 (P.length - 2) (by omega)
    simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using h
  have h0_not_N0 : 0 ∉ N0idx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  have hl_not_Nl : P.length - 1 ∉ Nlidx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  have hbuild_cross_cycle : ∀ (j i : ℕ) (_hji : j < i) (hi : i < P.length),
      i - j + 2 ≤ P.length →
      H.Adj (P[j]'(by omega)) (P[P.length - 1]'(by omega)) →
      H.Adj (P[0]'hp_pos) (P[i]'hi) →
      ∃ C : List W, IsSimpleCycle H C ∧ C.length = P.length - (i - j) + 1 := by
    intro j i hji hi hge3 hadjJ hadjI
    let A := sliceFwd P 0 j
    let B := (sliceFwd P i (P.length - 1)).reverse
    have hAp := sliceFwd_isSimplePath hP (a := 0) (b := j) (by omega) (by omega)
    have hBp := isSimplePath_reverse (sliceFwd_isSimplePath hP (a := i) (b := P.length - 1) (by omega) (by omega))
    have hAlen : A.length = j + 1 := sliceFwd_length (by omega) (by omega)
    have hBlen : B.length = P.length - i := by rw [List.length_reverse, sliceFwd_length (by omega) (by omega)]; omega
    have hABdisj : ∀ x ∈ A, x ∉ B := by
      intro x hxA hxB
      obtain ⟨a, _, haj, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
      obtain ⟨b, hbi, _, hbP, heq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hxB)
      have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hCnd : (A ++ B).Nodup :=
      List.nodup_append.mpr ⟨hAp.1, hBp.1, fun x hxA y hyB hxy => hABdisj x hxA (hxy ▸ hyB)⟩
    have hClen : (A ++ B).length = P.length - (i - j) + 1 := by rw [List.length_append, hAlen, hBlen]; omega
    have h3 : 3 ≤ (A ++ B).length := by omega
    refine ⟨A ++ B, ⟨h3, hCnd, ?_⟩, hClen⟩
    rintro ⟨m, hm⟩
    have hm' : m < (A ++ B).length := hm
    have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
    change H.Adj ((A ++ B)[m]'hm') ((A ++ B)[(m + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)))
    by_cases hlast : m + 1 = (A ++ B).length
    · have hmod : (m + 1) % (A ++ B).length = 0 := by rw [hlast, Nat.mod_self]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have h0 : A[(m + 1) % (A ++ B).length]'(by omega) = P[0]'hp_pos := by
        rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
      have hB_last : B[m - A.length]'(by omega) = P[i]'hi := by
        simp only [B, List.getElem_reverse]
        rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
        rw [sliceFwd_length (by omega) (by omega)]; omega
      rw [h0, hB_last]; exact hadjI.symm
    · have hlt : m + 1 < (A ++ B).length := by omega
      have hmod : (m + 1) % (A ++ B).length = m + 1 := Nat.mod_eq_of_lt hlt
      by_cases hk1 : m + 1 < A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have h1' : A[(m + 1) % (A ++ B).length]'(by omega) = A[m + 1]'hk1 := by congr 1
        rw [h1']; exact (isChain_iff_get A).mp hAp.2 m hk1
      · by_cases hk2 : m + 1 = A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hA_last : A[m]'(by omega) = P[j]'(by omega) := by
            rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
          have hB_first : B[(m + 1) % (A ++ B).length - A.length]'(by omega) = P[P.length - 1]'(by omega) := by
            have hzero : (m + 1) % (A ++ B).length - A.length = 0 := by omega
            have hB0 : B[(m + 1) % (A ++ B).length - A.length]'(by omega) = B[0]'(by omega) := by congr 1
            rw [hB0]; simp only [B, List.getElem_reverse]
            rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
            rw [sliceFwd_length (by omega) (by omega)]; omega
          rw [hA_last, hB_first]; exact hadjJ
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have h1' : B[(m + 1) % (A ++ B).length - A.length]'(by omega) = B[(m - A.length) + 1]'(by omega) := by
            congr 1; omega
          rw [h1']; exact (isChain_iff_get B).mp hBp.2 (m - A.length) (by omega)
  let Iset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i + 1 < P.length, H.Adj (P[0]'hp_pos) (P[i + 1]'hi))
  let Jset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hI_card : Iset.card = N0idx.card := by
    refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; omega
    · intro m hm
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hm
      have hk0 : m ≠ 0 := fun h => h0_not_N0 (h ▸ hm)
      refine ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have hEq : P[m - 1 + 1]'(by omega) = P[m]'hlt := by congr 1; omega
      rw [hEq]; exact hadj
  have hJ_card : Jset.card = Nlidx.card := by
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; exact h
    · intro m hm
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hm
      have hkl : m ≠ P.length - 1 := fun h => hl_not_Nl (h ▸ hm)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt, hadj⟩, rfl⟩
  by_cases hHam : (Iset ∩ Jset).Nonempty
  · obtain ⟨i, hiIJ⟩ := hHam
    obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).1
    obtain ⟨_, hi0, hadjJ⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).2
    obtain ⟨C, hC, hClen⟩ := hbuild_cross_cycle i (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
    exact ⟨C, hC, by omega⟩
  · have hIJ_disj : Disjoint Iset Jset :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hHam)
    by_cases hcross : ∃ j ∈ Jset, ∃ i ∈ Iset, j < i
    · have hex_d : ∃ d : ℕ, ∃ j ∈ Jset, ∃ i ∈ Iset, j < i ∧ i - j = d := by
        obtain ⟨j, hj, i, hi, hji⟩ := hcross; exact ⟨i - j, j, hj, i, hi, hji, rfl⟩
      let d := Nat.find hex_d
      obtain ⟨j, hjJ, i, hiI, hji, hd_eq⟩ := Nat.find_spec hex_d
      have hgap : ∀ t : ℕ, j < t → t < i → t ∉ Iset ∪ Jset := by
        intro t hjt hti htmem
        rcases Finset.mem_union.mp htmem with htI | htJ
        · exact Nat.find_min hex_d (by omega : t - j < d) ⟨j, hjJ, t, htI, hjt, rfl⟩
        · exact Nat.find_min hex_d (by omega : i - t < d) ⟨t, htJ, i, hiI, hti, rfl⟩
      have hcard_union : (Iset ∪ Jset).card = Iset.card + Jset.card :=
        Finset.card_union_of_disjoint hIJ_disj
      have hsub_range : (Iset ∪ Jset) ∪ Finset.Ioo j i ⊆ Finset.range (P.length - 1) := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · rcases Finset.mem_union.mp h1 with hI | hJ
          · exact (Finset.mem_filter.mp hI).1
          · exact (Finset.mem_filter.mp hJ).1
        · have hi_lt := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
          have ht_lt := (Finset.mem_Ioo.mp h2).2
          exact Finset.mem_range.mpr (by omega)
      have hdisj_gap : Disjoint (Iset ∪ Jset) (Finset.Ioo j i) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        exact hgap t (Finset.mem_Ioo.mp ht2).1 (Finset.mem_Ioo.mp ht2).2 ht1
      have hle_p : (Iset ∪ Jset).card + (Finset.Ioo j i).card ≤ P.length - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj_gap]
        have := Finset.card_le_card hsub_range; rwa [Finset.card_range] at this
      have hIoo_card : (Finset.Ioo j i).card = i - j - 1 := by simp [Nat.card_Ioo]
      obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp hiI
      obtain ⟨_, hj0, hadjJ⟩ := Finset.mem_filter.mp hjJ
      obtain ⟨C, hC, hClen⟩ := hbuild_cross_cycle j (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
      exact ⟨C, hC, by omega⟩
    · push Not at hcross
      have hN0_ne : N0idx.Nonempty := Finset.card_pos.mp (by omega)
      have hNl_ne : Nlidx.Nonempty := Finset.card_pos.mp (by omega)
      let r := N0idx.max' hN0_ne
      let s := Nlidx.min' hNl_ne
      have hr_mem : r ∈ N0idx := Finset.max'_mem N0idx hN0_ne
      have hs_mem : s ∈ Nlidx := Finset.min'_mem Nlidx hNl_ne
      have hr_pos : 0 < r := by
        by_contra h0; exact h0_not_N0 (by simpa [show r = 0 by omega] using hr_mem)
      have hs_lt : s + 1 < P.length := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
        have hne : s ≠ P.length - 1 := fun h => hl_not_Nl (h ▸ hs_mem)
        omega
      have hrs : r ≤ s := by
        have hr1_mem : r - 1 ∈ Iset := by
          obtain ⟨_, hrlt, hadj⟩ := Finset.mem_filter.mp hr_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
          have hEq : P[r - 1 + 1]'(by omega) = P[r]'hrlt := by congr 1; omega
          rw [hEq]; exact hadj
        have hs_J : s ∈ Jset := by
          obtain ⟨_, hslt, hadj⟩ := Finset.mem_filter.mp hs_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hslt, hadj⟩
        have hle := hcross s hs_J (r - 1) hr1_mem
        have hne : r - 1 ≠ s := fun h => Finset.disjoint_left.mp hIJ_disj hr1_mem (h ▸ hs_J)
        omega
      obtain ⟨cs, hcs_ne, hcs_start, hcs_end, hcs_mono, hcs_skip, hcs_2bd, hcs_disj⟩ :=
        exists_minimal_bridge_chain h2c hP hr_pos hrs hs_lt
      let R'set := N0idx.filter (fun i => cs[0].a < i)
      let S'set := Nlidx.filter (fun i => i < cs[cs.length - 1].b)
      have hR'_ne : R'set.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hcs_start⟩⟩
      have hS'_ne : S'set.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hcs_end⟩⟩
      let r' := R'set.min' hR'_ne
      let s' := S'set.max' hS'_ne
      have hr'_mem : r' ∈ R'set := Finset.min'_mem R'set hR'_ne
      have hs'_mem : s' ∈ S'set := Finset.max'_mem S'set hS'_ne
      have hr'a : cs[0].a < r' := (Finset.mem_filter.mp hr'_mem).2
      have hr'r : r' ≤ r := Finset.le_max' N0idx r' (Finset.mem_filter.mp hr'_mem).1
      have hs's : s ≤ s' := Finset.min'_le Nlidx s' (Finset.mem_filter.mp hs'_mem).1
      have hs'b : s' < cs[cs.length - 1].b := (Finset.mem_filter.mp hs'_mem).2
      obtain ⟨_, hr'_lt, hadj_r'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr'_mem).1
      obtain ⟨_, hs'_lt, hadj_s'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs'_mem).1
      obtain ⟨C, hC, hCcov⟩ := cycle_of_bridge_chain hP hr_pos hrs hs_lt cs hcs_ne hcs_start hcs_end
        hcs_mono hcs_skip hcs_2bd hcs_disj hr'a hr'r hadj_r' hs's hs'b hadj_s'
      let S0 := insert 0 N0idx
      let Sl := insert (P.length - 1) Nlidx
      have hS0_card : S0.card = N0idx.card + 1 := Finset.card_insert_of_notMem h0_not_N0
      have hSl_card : Sl.card = Nlidx.card + 1 := Finset.card_insert_of_notMem hl_not_Nl
      have hinter_le1 : (S0 ∩ Sl).card ≤ 1 := by
        have hsub : S0 ∩ Sl ⊆ {r} := by
          intro x hx
          have hx0 := (Finset.mem_inter.mp hx).1
          have hxl := (Finset.mem_inter.mp hx).2
          have hxr : x ≤ r := by
            rcases Finset.mem_insert.mp hx0 with rfl | hxN0
            · omega
            · exact Finset.le_max' N0idx x hxN0
          have hsx : s ≤ x := by
            rcases Finset.mem_insert.mp hxl with rfl | hxNl
            · omega
            · exact Finset.min'_le Nlidx x hxNl
          exact Finset.mem_singleton.mpr (by omega)
        calc (S0 ∩ Sl).card ≤ ({r} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton r
      have hunion_ge_k : k ≤ (S0 ∪ Sl).card := by
        have := Finset.card_union_add_card_inter S0 Sl; omega
      have hS_lt : ∀ i ∈ S0 ∪ Sl, i < P.length := by
        intro i hi
        rcases Finset.mem_union.mp hi with h0 | hl
        · rcases Finset.mem_insert.mp h0 with rfl | hN0
          · exact hp_pos
          · exact Finset.mem_range.mp (Finset.mem_filter.mp hN0).1
        · rcases Finset.mem_insert.mp hl with rfl | hNl
          · omega
          · exact Finset.mem_range.mp (Finset.mem_filter.mp hNl).1
      have hS_in_C : ∀ i (hi : i ∈ S0 ∪ Sl), P[i]'(hS_lt i hi) ∈ C := by
        intro i hi
        apply hCcov i (hS_lt i hi)
        rcases Finset.mem_union.mp hi with h0 | hl
        · rcases Finset.mem_insert.mp h0 with rfl | hN0
          · left; omega
          · by_cases hle : i ≤ cs[0].a
            · left; exact hle
            · right; left
              exact ⟨Finset.min'_le R'set i (Finset.mem_filter.mpr ⟨hN0, by omega⟩),
                     Finset.le_max' N0idx i hN0⟩
        · rcases Finset.mem_insert.mp hl with rfl | hNl
          · right; right; right; have := (cs[cs.length - 1]'(by omega)).hb; omega
          · by_cases hge : cs[cs.length - 1].b ≤ i
            · right; right; right; exact hge
            · right; right; left
              exact ⟨Finset.min'_le Nlidx i hNl,
                     Finset.le_max' S'set i (Finset.mem_filter.mpr ⟨hNl, by omega⟩)⟩
      have hClen_ge_k : k ≤ C.length := by
        have hcardC : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
        rw [← hcardC]
        calc k ≤ (S0 ∪ Sl).card := hunion_ge_k
          _ ≤ C.toFinset.card := by
            refine Finset.card_le_card_of_injOn
              (fun i => if hi : i < P.length then P[i]'hi else P[0]'hp_pos) ?_ ?_
            · intro i hi
              simp only [hS_lt i hi, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
              exact hS_in_C i hi
            · intro a ha b hb hab
              simp only [hS_lt a ha, hS_lt b hb, ↓reduceDIte] at hab
              have hfin : (⟨a, hS_lt a ha⟩ : Fin P.length) = ⟨b, hS_lt b hb⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hab
              exact congrArg Fin.val hfin
      exact ⟨C, hC, by omega⟩

/-! ### Kopylov saturation & 4-core argument for `c ≤ 6` (`k = 3`, threshold `7`) -/

private def Short7 {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ n, 7 ≤ n → ∀ f : Fin n → W,
    Function.Injective f → (∀ i, H.Adj (f i) (f (stepFin i))) → False

private def Path7 {W : Type*} (H : SimpleGraph W) (P : List W) (x y : W) : Prop :=
  IsSimplePath H P ∧ ∃ _h : 7 ≤ P.length, P[0]'(by omega) = x ∧ P[P.length - 1]'(by omega) = y

private lemma Path7.rev {W : Type*} {H : SimpleGraph W} {P : List W} {x y : W}
    (p : Path7 H P x y) : Path7 H P.reverse y x := by
  obtain ⟨hp, hl, hx, hy⟩ := p
  refine ⟨isSimplePath_reverse hp, by rw [List.length_reverse]; omega, ?_, ?_⟩
  · simpa [List.getElem_reverse] using hy
  · rw [List.getElem_reverse]
    convert hx using 2
    simp [List.length_reverse]

private lemma Path7.prepend {W : Type*} {H : SimpleGraph W} {P : List W} {x y z : W}
    (p : Path7 H P x y) (h : H.Adj z x) (hz : z ∉ P) : Path7 H (z :: P) z y := by
  obtain ⟨⟨nd, ch⟩, hl, hx, hy⟩ := p
  refine ⟨⟨List.nodup_cons.mpr ⟨hz, nd⟩, ?_⟩, by simp; omega, rfl, ?_⟩
  · cases P with
    | nil => simp at hl
    | cons a t =>
      change a = x at hx
      exact List.isChain_cons_cons.mpr ⟨hx.symm ▸ h, ch⟩
  · simp only [List.length_cons, Nat.add_sub_cancel]
    have h1 : (z :: P)[P.length] = (z :: P)[P.length - 1 + 1]'(by simp; omega) := by congr 1; omega
    rw [h1, List.getElem_cons_succ]; exact hy

private lemma stepFin_shift {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : stepFin i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  rw [show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)]

private lemma path_of_extension7 {W : Type*} {H : SimpleGraph W} {x y : W}
    (hs : Short7 H) (h : ¬ Short7 (H ⊔ singleEdge x y)) : ∃ P, Path7 H P x y := by
  unfold Short7 at h
  push Not at h
  obtain ⟨n, hn, f, fi, fa, _⟩ := h
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)
  have bad : ∃ i, ¬ H.Adj (f i) (f (stepFin i)) := by
    by_contra! ha
    exact hs _ hn f fi ha
  obtain ⟨i, hi⟩ := bad
  let g : Fin n → W := fun j => f (stepFin i + j)
  have gi : Function.Injective g := fun _ _ he => add_left_cancel (fi he)
  let z : Fin n := ⟨n - 1, by omega⟩
  have end_eq : stepFin i + z = i := by
    rw [stepFin_shift (by omega), add_assoc, show (1 : Fin n) + z = 0 by
      apply Fin.ext
      change ((1 : Fin n).val + (n - 1)) % n = 0
      rw [h1val, show 1 + (n - 1) = n by omega, Nat.mod_self], add_zero]
  have ae : (singleEdge x y).Adj (g z) (g 0) := by
    dsimp [g]
    rw [end_eq, add_zero]
    exact (fa i).resolve_left hi
  have pa : Path7 H (List.ofFn g) (g 0) (g z) := by
    refine ⟨⟨List.nodup_ofFn.mpr gi, ?_⟩, by simp; omega, ?_, ?_⟩
    · rw [isChain_iff_get]
      intro j hj
      rw [List.length_ofFn] at hj
      let u : Fin n := ⟨j, by omega⟩
      let v : Fin n := ⟨j + 1, hj⟩
      have e : stepFin (stepFin i + u) = stepFin i + v := by
        rw [stepFin_shift (by omega), add_assoc, ← stepFin_shift (by omega)]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj))
      have a := fa (stepFin i + u)
      rw [e] at a
      simp only [List.getElem_ofFn]
      change H.Adj (g u) (g v)
      apply Or.resolve_right a
      change ¬ (singleEdge x y).Adj (g u) (g v)
      have p : g u ≠ g z := gi.ne (by simp [u, z]; omega)
      have q : g u ≠ g 0 ∨ g v ≠ g z := by
        by_cases h0 : j = 0
        · exact .inr (gi.ne (by simp [v, z]; omega))
        · exact .inl (gi.ne (by intro eq; have := congrArg Fin.val eq; simp [u, h0] at this))
      intro hbad
      have rev : g u = g z ∨ (g u = g 0 ∧ g v = g z) := by
        rcases ae.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          rcases hbad.2 with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> simp only [e1, e2, e3, e4] <;> tauto
      obtain ⟨r, s⟩ := rev.resolve_left p
      exact q.elim (fun h => h r) (fun h => h s)
    · simp only [List.getElem_ofFn]; exact congrArg g (Fin.ext rfl)
    · simp only [List.getElem_ofFn, List.length_ofFn]; exact congrArg g (Fin.ext rfl)
  rcases ae.2 with ⟨e, b⟩ | ⟨e, b⟩
  · exact ⟨_, e ▸ b ▸ pa.rev⟩
  · exact ⟨_, e ▸ b ▸ pa⟩

private def Saturated7 {W : Type*} (H : SimpleGraph W) : Prop :=
  Short7 H ∧ ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ P, Path7 H P x y

private lemma saturate7 {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hs : Short7 H) : ∃ K : SimpleGraph W, H ≤ K ∧ Saturated7 K := by
  classical
  obtain ⟨K, hk, sk, mx⟩ := (Set.toFinite {K : SimpleGraph W | Short7 K}).exists_le_maximal
    (show H ∈ {K : SimpleGraph W | Short7 K} from hs)
  refine ⟨K, hk, sk, fun x y ne na => path_of_extension7 sk ?_⟩
  intro sh
  have h : K ⊔ singleEdge x y ≤ K := mx sh le_sup_left
  exact na (h (.inr ⟨ne, Or.inl ⟨rfl, rfl⟩⟩))

private lemma two_mono {W : Type*} {H K : SimpleGraph W} (h : H ≤ K)
    (hc : IsTwoConnectedG H) : IsTwoConnectedG K := by
  have up (P : List W) (hp : IsSimplePath H P) : IsSimplePath K P :=
    ⟨hp.1, (isChain_iff_get _).mpr fun i hi => h ((isChain_iff_get P).mp hp.2 i hi)⟩
  constructor
  · intro x y
    obtain ⟨P, p, e⟩ := hc.1 x y
    exact ⟨P, up _ p, e⟩
  · intro z x y xz yz
    obtain ⟨P, p, e⟩ := hc.2 z x y xz yz
    exact ⟨P, up _ p, e⟩

private def Core {W : Type*} [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A : Finset W) (d : ℕ) : Prop :=
  ∀ x ∈ A, d ≤ degIn H A x

private lemma joined7 {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (sat : Saturated7 H) (hc : IsTwoConnectedG H)
    {A B : Finset W} {a b : ℕ} (ha : Core H A a) (hb : Core H B b) (h : 7 ≤ a + b)
    (u : W) (hu : u ∈ A) (v : W) (hv : v ∈ B) (hne : u ≠ v) : H.Adj u v := by
  classical
  by_contra na
  obtain ⟨P, p⟩ := sat.2 _ _ hne na
  let lens := (range (Fintype.card W + 1)).filter fun n =>
    ∃ L : List W, L.length = n ∧ ∃ x ∈ A, ∃ y ∈ B, Path7 H L x y
  have mem (L : List W) (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (q : Path7 H L x y) :
      L.length ∈ lens := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, L, rfl, x, hx, y, hy, q⟩
    have le := card_le_univ L.toFinset
    rw [List.toFinset_card_of_nodup q.1.1] at le
    omega
  obtain ⟨n, hn, mx⟩ := lens.exists_max_image id ⟨_, mem _ _ hu _ hv p⟩
  obtain ⟨L, rfl, x, hx, y, hy, q⟩ := (mem_filter.mp hn).2
  have h1 : a ≤ degIn H L.toFinset x := by
    apply (ha x hx).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz, adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, adj⟩
    by_contra out
    have lt := mx _ (mem _ z hz y hy (q.prepend adj.symm out))
    simp at lt
  have h2 : b ≤ degIn H L.toFinset y := by
    apply (hb y hy).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz, adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, adj⟩
    by_contra out
    have lt := mx _ (mem _ x hx z hz ((q.rev.prepend adj.symm (by simpa)).rev))
    simp at lt
  obtain ⟨lp, hl, rfl, rfl⟩ := q
  obtain ⟨C, hC, cl⟩ := path_lemma_k (k := 7) hc lp (by omega) (by omega) (h.trans (Nat.add_le_add h1 h2))
  exact sat.1 _ (by omega) C.get (List.nodup_iff_injective_get.mp hC.2.1) hC.2.2

private lemma min_two {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hn : 3 ≤ Fintype.card W) (hc : IsTwoConnectedG H) :
    Core H univ 2 := by
  intro x _
  have avoid (y : W) (ne : x ≠ y) : ∃ z, z ≠ y ∧ H.Adj x z := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (univ \ ({x, y} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ne]; omega)
    simp at hu
    obtain ⟨L, lp, ly, ln, lx, lu⟩ := hc.2 y x u ne hu.2
    cases L with
    | nil => contradiction
    | cons w L =>
      cases L with
      | nil => simp at lx lu; exact (hu.1 (lu.symm.trans lx)).elim
      | cons z L =>
        change w = x at lx
        subst w
        exact ⟨z, fun e => ly (by simp [e]), (List.isChain_cons_cons.mp lp.2).1⟩
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  obtain ⟨u, _, au⟩ := avoid w (mem_erase.mp hw).1.symm
  obtain ⟨v, ne, av⟩ := avoid u au.ne
  have sub : ({v, u} : Finset W) ⊆ univ.filter (H.Adj x) := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  exact (card_pair ne).symm.le.trans (card_le_card sub)

private lemma no_core_3 {W : Type*} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (no : ∀ C, Core H C 4 → C.card = 0) (A : Finset W) (ha : 3 ≤ A.card) :
    edgeCount H A ≤ 3 * A.card - 6 := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [← hn]
    by_cases he : A.card = 3
    · have h := edgeCount_le_choose2 H A
      rw [he] at h ⊢; omega
    have non : ¬ Core H A 4 := fun h => by have := no A h; omega
    unfold Core at non
    push Not at non
    obtain ⟨x, hx, d⟩ := non
    have eq := card_erase_of_mem hx
    have prev := ih (A.erase x).card (by omega) _ (by omega) rfl
    rw [edgeCount_erase H hx]
    omega

private lemma misses_4 {W : Type*} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C : Finset W} (hc : Core H C 4) (mx : ∀ A, Core H A 4 → A.card ≤ C.card)
    (lo : 5 ≤ C.card) (y : W) (hy : y ∉ C) : ∃ x ∈ C, ¬ H.Adj x y := by
  by_contra! ha
  have old : C ⊆ insert y C := subset_insert y C
  have more : Core H (insert y C) 4 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · apply (show 4 ≤ C.card by omega).trans
      exact card_le_card fun w hw => mem_filter.mpr ⟨old hw, (ha w hw).symm⟩
    exact (hc z hz).trans (degIn_mono H old _)
  have h := mx _ more
  rw [card_insert_of_notMem hy] at h
  omega

private lemma clique_size_7 {W : Type*} [DecidableEq W] {H : SimpleGraph W} {C : Finset W}
    (sat : Saturated7 H) (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) : C.card ≤ 6 := by
  by_contra! big
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (show 7 ≤ C.card by omega)
  let f : Fin 7 → W := fun i => ((equivFinOfCardEq size).symm i).val
  have fi : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq size).symm.injective
  have fm (i : Fin 7) : f i ∈ C := sub (Subtype.prop _)
  exact sat.1 7 le_rfl f fi (fun i => cl _ (fm _) _ (fm _)
    (fi.ne ((by decide : ∀ i : Fin 7, i ≠ stepFin i) i)))

private lemma peel_to_core {W : Type*} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C : Finset W} {r : ℕ} (hc : Core H C (r + 1))
    (limit : ∀ B, Core H B (r + 1) → B ⊆ C) (A : Finset W) (sub : C ⊆ A) :
    edgeCount H A ≤ edgeCount H C + r * (A.card - C.card) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases eq : A ⊆ C
    · rw [Subset.antisymm eq sub]; omega
    have h : ¬ Core H A (r + 1) := fun h => eq (limit A h)
    unfold Core at h
    push Not at h
    obtain ⟨x, hx, d⟩ := h
    have xo : x ∉ C := fun m => d.not_ge ((hc x m).trans (degIn_mono H sub x))
    have sub' : C ⊆ A.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => xo (e ▸ hy), sub hy⟩
    have ca := card_erase_of_mem hx
    have pos := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
    have prev := ih (A.erase x).card (by omega) _ sub' rfl
    have sz := card_le_card sub'
    rw [edgeCount_erase H hx, show n - C.card = ((A.erase x).card - C.card) + 1 by omega,
      Nat.mul_add, Nat.mul_one]
    omega

private theorem saturated_bound_c6 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hn : 7 ≤ Fintype.card W) (hc : IsTwoConnectedG H) (sat : Saturated7 H) :
    edgeCount H univ ≤ max (2 * Fintype.card W) (3 * Fintype.card W - 6) := by
  classical
  let sets := (univ : Finset (Finset W)).filter fun A => Core H A 4
  have em : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _, by simp [Core]⟩
  obtain ⟨C, mem, maxC⟩ := sets.exists_max_image card ⟨_, em⟩
  have core := (mem_filter.mp mem).2
  have mx (A : Finset W) (h : Core H A 4) : A.card ≤ C.card :=
    maxC A (mem_filter.mpr ⟨mem_univ _, h⟩)
  by_cases zero : C.card = 0
  · have no (A : Finset W) (h : Core H A 4) : A.card = 0 := by have := mx _ h; omega
    have hnc := no_core_3 no univ (by rw [card_univ]; omega)
    rw [card_univ] at hnc
    exact hnc.trans (le_max_right _ _)
  have lo : 5 ≤ C.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    have h := (core x hx).trans (degIn_le_card_sub_one H hx)
    omega
  have cl := joined7 sat hc core core (by omega)
  have hi : C.card ≤ 6 := clique_size_7 sat cl
  have high : Core H C (C.card - 1) := by
    intro x hx
    rw [← card_erase_of_mem hx]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_of_mem_erase hy,
      cl x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
  have limit : ∀ B, Core H B (8 - C.card) → B ⊆ C := by
    intro B hb y hy
    by_contra yo
    obtain ⟨x, hx, na⟩ := misses_4 core mx lo y yo
    exact na (joined7 sat hc high hb (by omega) x hx y hy (fun e => yo (e ▸ hx)))
  have hcard5 : C.card = 5 := by
    by_contra hne5
    have h6 : C.card = 6 := by omega
    rw [show 8 - C.card = 2 by omega] at limit
    have hle := card_le_card (limit univ (min_two (by omega) hc))
    rw [card_univ] at hle
    omega
  have h3core : Core H C 3 := fun x hx => (show 3 ≤ 4 by omega).trans (core x hx)
  rw [show 8 - C.card = 3 by omega] at limit
  have hedge := peel_to_core (r := 2) h3core limit univ (subset_univ _)
  have hcb := edgeCount_le_choose2 H C
  rw [card_univ, hcard5] at hedge
  rw [hcard5] at hcb
  exact le_max_of_le_left (by omega)

private theorem circumference_bound_c6 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hn : 7 ≤ Fintype.card W) (hc : IsTwoConnectedG H) (hs : Short7 H) :
    edgeCount H univ ≤ max (2 * Fintype.card W) (3 * Fintype.card W - 6) := by
  classical
  obtain ⟨K, hkK, sat⟩ := saturate7 hs
  have mono : orderedEdgesIn H univ ≤ orderedEdgesIn K univ :=
    card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hkK (mem_filter.mp hp).2⟩
  have h1 := two_mul_edgeCount H univ
  have h2 := two_mul_edgeCount K univ
  have hsat := saturated_bound_c6 hn (two_mono hkK hc) sat
  omega

private lemma edgeCount_induce_univ {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCount (G.induce (S : Set V)) Finset.univ = edgeCount G S := by
  have h1 := two_mul_edgeCount (G.induce (S : Set V)) Finset.univ
  have h2 := two_mul_edgeCount G S
  have hord : orderedEdgesIn (G.induce (S : Set V)) Finset.univ = orderedEdgesIn G S := by
    unfold orderedEdgesIn
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, (Finset.mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2)
    · intro ⟨u, v⟩ hp
      obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, rfl⟩
  omega

end KopylovC6

theorem kopylov_c6 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h7 : 7 ≤ S.card)
    (h2c : IsTwoConnectedOn G S)
    (hno : ∀ L : ℕ, 7 ≤ L → ¬ (cycleGraph L ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ max (2 * S.card) (3 * S.card - 6) := by
  let H : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hs : Short7 H := by
    intro L hL f fi fa
    exact hno L hL (cycleGraph_copy_of_fin (by omega) f fi fa)
  have hcardS : Fintype.card (S : Set V) = S.card := by simp
  have h := circumference_bound_c6 (H := H) (by omega)
    (isTwoConnectedG_of_on h2c) hs
  rw [edgeCount_induce_univ, hcardS] at h
  exact h


/-! ## Section 3: Shortest Long Cycle (`L ≥ 9`), Chords, and External Vertices -/

section C7C8FreeM14
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

private lemma has_cycle_on_of_fin {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 3 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i))) :
    cycleGraph L ⊑ G.induce (S : Set V) :=
  cycleGraph_copy_of_fin hL (fun i => ⟨v i, hmem i⟩)
    (fun _ _ h => hinj (congrArg Subtype.val h)) hadj

private lemma has_c7_on {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v0 v1 v2 v3 v4 v5 v6 : V)
    (hm0 : v0 ∈ S) (hm1 : v1 ∈ S) (hm2 : v2 ∈ S) (hm3 : v3 ∈ S)
    (hm4 : v4 ∈ S) (hm5 : v5 ∈ S) (hm6 : v6 ∈ S)
    (hnd : [v0, v1, v2, v3, v4, v5, v6].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e60 : G.Adj v6 v0) :
    cycleGraph 7 ⊑ G.induce (S : Set V) :=
  has_c7_of_nodup ⟨v0, hm0⟩ ⟨v1, hm1⟩ ⟨v2, hm2⟩ ⟨v3, hm3⟩ ⟨v4, hm4⟩ ⟨v5, hm5⟩ ⟨v6, hm6⟩
    (List.Nodup.of_map Subtype.val (by simpa using hnd))
    e01 e12 e23 e34 e45 e56 e60

private lemma has_c8_on {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hm0 : v0 ∈ S) (hm1 : v1 ∈ S) (hm2 : v2 ∈ S) (hm3 : v3 ∈ S)
    (hm4 : v4 ∈ S) (hm5 : v5 ∈ S) (hm6 : v6 ∈ S) (hm7 : v7 ∈ S)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0) :
    cycleGraph 8 ⊑ G.induce (S : Set V) := by
  refine has_cycle_of_list (G := G.induce (S : Set V)) (L := 8) (by omega)
    [⟨v0, hm0⟩, ⟨v1, hm1⟩, ⟨v2, hm2⟩, ⟨v3, hm3⟩, ⟨v4, hm4⟩, ⟨v5, hm5⟩, ⟨v6, hm6⟩, ⟨v7, hm7⟩]
    rfl (List.Nodup.of_map Subtype.val (by simpa using hnd)) fun i => ?_
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34
          | exact e45 | exact e56 | exact e67 | exact e70)

private lemma cycle_extract {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G.induce (S : Set V)) :
    ∃ v : Fin L → V, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
      ∀ i : Fin L, G.Adj (v i) (v (stepFin i)) := by
  have : NeZero L := ⟨by omega⟩
  rcases hc with ⟨φ⟩
  refine ⟨fun i => (φ i).1, Subtype.val_injective.comp φ.injective, fun i => (φ i).2, fun i => ?_⟩
  have hadj : (cycleGraph L).Adj i (stepFin i) := by
    rw [cycleGraph_adj']
    right
    rw [Fin.val_sub]
    dsimp only [stepFin]
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : L - i.val + (i.val + 1) = L + 1 := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hEq : i.val + 1 = L := by omega
      rw [hEq, Nat.mod_self]
      have h1 : L - i.val + 0 = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  exact φ.toHom.map_rel hadj

/-! ### Cyclic arithmetic on `Fin L` -/

private def cycShift {L : ℕ} (hL : 0 < L) (a : Fin L) (k : ℕ) : Fin L :=
  ⟨(a.val + k) % L, Nat.mod_lt _ hL⟩

private def cycDiff {L : ℕ} (a b : Fin L) : ℕ :=
  (b.val + L - a.val) % L

private def cycDist {L : ℕ} (a b : Fin L) : ℕ :=
  min (cycDiff a b) (cycDiff b a)

private lemma cycShift_zero {L : ℕ} (hL : 0 < L) (a : Fin L) : cycShift hL a 0 = a := by
  apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt a.isLt]

private lemma cycShift_add {L : ℕ} (hL : 0 < L) (a : Fin L) (k m : ℕ) :
    cycShift hL (cycShift hL a k) m = cycShift hL a (k + m) := by
  apply Fin.ext
  change ((a.val + k) % L + m) % L = (a.val + (k + m)) % L
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma cycShift_step {L : ℕ} (hL : 0 < L) (a : Fin L) (k : ℕ) :
    stepFin (cycShift hL a k) = cycShift hL a (k + 1) := by
  apply Fin.ext
  change ((a.val + k) % L + 1) % L = (a.val + (k + 1)) % L
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma cycDiff_eq_of_le {L : ℕ} {a b : Fin L} (hab : a.val ≤ b.val) :
    cycDiff a b = b.val - a.val := by
  have ha := a.isLt; have hb := b.isLt
  unfold cycDiff
  have h1 : b.val + L - a.val = L + (b.val - a.val) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycDiff_eq_of_lt {L : ℕ} {a b : Fin L} (hba : b.val < a.val) :
    cycDiff a b = b.val + L - a.val := by
  have ha := a.isLt; have hb := b.isLt
  unfold cycDiff
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycDiff_lt {L : ℕ} (hL : 0 < L) (a b : Fin L) : cycDiff a b < L :=
  Nat.mod_lt _ hL

private lemma cycDiff_pos_of_ne {L : ℕ} {a b : Fin L} (hne : a ≠ b) : 1 ≤ cycDiff a b := by
  have hne' : a.val ≠ b.val := Fin.val_ne_of_ne hne
  by_cases hle : a.val ≤ b.val
  · rw [cycDiff_eq_of_le hle]; omega
  · rw [cycDiff_eq_of_lt (by omega)]; have := a.isLt; omega

private lemma cycDiff_add_symm {L : ℕ} {a b : Fin L} (hne : a ≠ b) :
    cycDiff a b + cycDiff b a = L := by
  have hne' : a.val ≠ b.val := Fin.val_ne_of_ne hne
  have ha := a.isLt; have hb := b.isLt
  by_cases hlt : a.val < b.val
  · rw [cycDiff_eq_of_le (by omega), cycDiff_eq_of_lt hlt]; omega
  · rw [cycDiff_eq_of_lt (by omega), cycDiff_eq_of_le (by omega)]; omega

private lemma cycShift_cycDiff {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    cycShift hL a (cycDiff a b) = b := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt
  change (a.val + cycDiff a b) % L = b.val
  by_cases hle : a.val ≤ b.val
  · rw [cycDiff_eq_of_le hle, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [cycDiff_eq_of_lt (by omega), show a.val + (b.val + L - a.val) = L + b.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma cycShift_inj_of_lt {L : ℕ} (hL : 0 < L) (a : Fin L) {k1 k2 : ℕ}
    (hk1 : k1 < L) (hk2 : k2 < L) (heq : cycShift hL a k1 = cycShift hL a k2) : k1 = k2 := by
  have hv : (a.val + k1) % L = (a.val + k2) % L := congrArg Fin.val heq
  have ha := a.isLt
  by_cases h1 : a.val + k1 < L <;> by_cases h2 : a.val + k2 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycDist_symm {L : ℕ} (a b : Fin L) : cycDist a b = cycDist b a :=
  min_comm _ _

private lemma cycDist_le_half {L : ℕ} (a b : Fin L) : 2 * cycDist a b ≤ L := by
  by_cases h : a = b
  · subst h; simp [cycDist, cycDiff]
  · have hsum := cycDiff_add_symm h
    unfold cycDist; omega

private lemma cycDiff_cycShift_right {L : ℕ} (hL : 0 < L) (a : Fin L) {k : ℕ} (hk : k < L) :
    cycDiff a (cycShift hL a k) = k := by
  have h1 := cycShift_cycDiff hL a (cycShift hL a k)
  exact cycShift_inj_of_lt hL a (cycDiff_lt hL a _) hk h1

private lemma cycDist_cycShift_eq {L : ℕ} (hL : 9 ≤ L) (base : Fin L) (k1 k2 : Fin 5) :
    cycDist (cycShift (by omega) base k1.val) (cycShift (by omega) base k2.val) =
      if k1.val ≤ k2.val then k2.val - k1.val else k1.val - k2.val := by
  have hL0 : 0 < L := by omega
  have h1 := k1.isLt; have h2 := k2.isLt
  by_cases hle : k1.val ≤ k2.val
  · rw [if_pos hle]
    have hd : cycDiff (cycShift hL0 base k1.val) (cycShift hL0 base k2.val) = k2.val - k1.val := by
      have hsh : cycShift hL0 (cycShift hL0 base k1.val) (k2.val - k1.val) =
          cycShift hL0 base k2.val := by
        rw [cycShift_add]; congr 1; omega
      rw [← hsh, cycDiff_cycShift_right hL0 _ (by omega)]
    by_cases heq : k1.val = k2.val
    · have hf : k1 = k2 := Fin.ext heq
      subst hf; simp [cycDist, cycDiff]
    · have hne : cycShift hL0 base k1.val ≠ cycShift hL0 base k2.val := fun e =>
        heq (cycShift_inj_of_lt hL0 base (by omega) (by omega) e)
      have hsum := cycDiff_add_symm hne
      unfold cycDist; omega
  · rw [if_neg hle, cycDist_symm]
    have hd : cycDiff (cycShift hL0 base k2.val) (cycShift hL0 base k1.val) = k1.val - k2.val := by
      have hsh : cycShift hL0 (cycShift hL0 base k2.val) (k1.val - k2.val) =
          cycShift hL0 base k1.val := by
        rw [cycShift_add]; congr 1; omega
      rw [← hsh, cycDiff_cycShift_right hL0 _ (by omega)]
    have hne : cycShift hL0 base k2.val ≠ cycShift hL0 base k1.val := fun e =>
      (by omega : k2.val ≠ k1.val) (cycShift_inj_of_lt hL0 base (by omega) (by omega) e)
    have hsum := cycDiff_add_symm hne
    unfold cycDist; omega

/-! ### General chord & external-vertex cycle-exclusion lemmas (`9 ≤ L`) -/

private lemma chord_fwd_cycle {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 9 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    {a b : Fin L} (hab : G.Adj (v a) (v b))
    (hd2 : 2 ≤ cycDiff a b) (h7 : 7 ≤ L - cycDiff a b + 1) :
    cycleGraph (L - cycDiff a b + 1) ⊑ G.induce (S : Set V) := by
  have hL0 : 0 < L := by omega
  set d := cycDiff a b
  have hne : a ≠ b := fun h => G.loopless.irrefl (v a) (h ▸ hab)
  have hd_lt : d < L := cycDiff_lt hL0 a b
  have hsym : cycDiff b a = L - d := by have := cycDiff_add_symm hne; omega
  let f : Fin (L - d + 1) → V := fun k => v (cycShift hL0 b k.val)
  refine has_cycle_on_of_fin (by omega) f ?_ (fun k => hmem _) fun k => ?_
  · intro k1 k2 heq
    exact Fin.ext (cycShift_inj_of_lt hL0 b (by omega) (by omega) (hinj heq))
  · dsimp only [f, stepFin]
    by_cases hlt : k.val + 1 < L - d + 1
    · rw [Nat.mod_eq_of_lt hlt]
      simpa only [cycShift_step] using hadj (cycShift hL0 b k.val)
    · have hk : k.val = L - d := by omega
      have hmod : (k.val + 1) % (L - d + 1) = 0 := by
        rw [show k.val + 1 = L - d + 1 by omega, Nat.mod_self]
      rw [hmod, cycShift_zero, hk, ← hsym, cycShift_cycDiff]
      exact hab

private lemma chord_cycDist_forbidden {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 9 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < L → ¬ (cycleGraph M ⊑ G.induce (S : Set V)))
    {a b : Fin L} (hab : G.Adj (v a) (v b)) :
    ¬ (2 ≤ cycDist a b ∧ 7 ≤ L - cycDist a b + 1) := by
  rintro ⟨hd2, h7⟩
  have hL0 : 0 < L := by omega
  unfold cycDist at hd2 h7
  by_cases hle : cycDiff a b ≤ cycDiff b a
  · rw [min_eq_left hle] at hd2 h7
    exact hno (L - cycDiff a b + 1) h7 (by omega)
      (chord_fwd_cycle hL v hinj hmem hadj hab hd2 h7)
  · rw [min_eq_right (by omega)] at hd2 h7
    exact hno (L - cycDiff b a + 1) h7 (by omega)
      (chord_fwd_cycle hL v hinj hmem hadj hab.symm hd2 h7)

private lemma ext_fwd_cycle {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 9 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    {x : V} (hxS : x ∈ S) (hxne : ∀ i, x ≠ v i)
    {a b : Fin L} (hxa : G.Adj x (v a)) (hxb : G.Adj x (v b))
    (hd3 : 3 ≤ cycDiff a b) (h7 : 7 ≤ L - cycDiff a b + 2) :
    cycleGraph (L - cycDiff a b + 2) ⊑ G.induce (S : Set V) := by
  have hL0 : 0 < L := by omega
  set d := cycDiff a b
  have hne : a ≠ b := by
    rintro rfl; simp [d, cycDiff] at hd3
  have hd_lt : d < L := cycDiff_lt hL0 a b
  have hsym : cycDiff b a = L - d := by have := cycDiff_add_symm hne; omega
  let f : Fin (L - d + 2) → V := fun k =>
    if k.val = 0 then x else v (cycShift hL0 b (k.val - 1))
  refine has_cycle_on_of_fin (by omega) f ?_ ?_ fun k => ?_
  · intro k1 k2 heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd heq (hxne _)
    · exact absurd heq.symm (hxne _)
    · have := cycShift_inj_of_lt hL0 b (by omega) (by omega) (hinj heq)
      exact Fin.ext (by omega)
  · intro k; dsimp only [f]; split_ifs
    · exact hxS
    · exact hmem _
  · dsimp only [f, stepFin]
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0]
      have hmod : (k.val + 1) % (L - d + 2) = 1 := by
        rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by rw [hmod]; omega), hmod, show 1 - 1 = 0 by omega, cycShift_zero]
      exact hxb
    · rw [if_neg hk0]
      by_cases hlast : k.val + 1 = L - d + 2
      · have hmod : (k.val + 1) % (L - d + 2) = 0 := by rw [hlast, Nat.mod_self]
        rw [if_pos hmod]
        have hk1 : k.val - 1 = L - d := by omega
        rw [hk1, ← hsym, cycShift_cycDiff]
        exact hxa.symm
      · have hlt : k.val + 1 < L - d + 2 := by omega
        have hmod : (k.val + 1) % (L - d + 2) = k.val + 1 := Nat.mod_eq_of_lt hlt
        rw [if_neg (by rw [hmod]; omega), hmod]
        have h1 : k.val + 1 - 1 = (k.val - 1) + 1 := by omega
        rw [h1, ← cycShift_step]
        exact hadj (cycShift hL0 b (k.val - 1))

private lemma ext_cycDist_le_two {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (hL : 9 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < L → ¬ (cycleGraph M ⊑ G.induce (S : Set V)))
    {x : V} (hxS : x ∈ S) (hxne : ∀ i, x ≠ v i)
    {a b : Fin L} (hxa : G.Adj x (v a)) (hxb : G.Adj x (v b)) :
    cycDist a b ≤ 2 := by
  by_contra hgt
  have hd3 : 3 ≤ cycDist a b := by omega
  have hhalf := cycDist_le_half a b
  have h7 : 7 ≤ L - cycDist a b + 2 := by omega
  have hltL : L - cycDist a b + 2 < L := by omega
  unfold cycDist at hd3 h7 hltL
  by_cases hle : cycDiff a b ≤ cycDiff b a
  · rw [min_eq_left hle] at hd3 h7 hltL
    exact hno (L - cycDiff a b + 2) h7 hltL
      (ext_fwd_cycle hL v hinj hmem hadj hxS hxne hxa hxb hd3 h7)
  · rw [min_eq_right (by omega)] at hd3 h7 hltL
    exact hno (L - cycDiff b a + 2) h7 hltL
      (ext_fwd_cycle hL v hinj hmem hadj hxS hxne hxb hxa hd3 h7)

private lemma finset_cycDist_le_two {L : ℕ} (hL : 9 ≤ L) (A : Finset (Fin L))
    (hd : ∀ a ∈ A, ∀ b ∈ A, cycDist a b ≤ 2) :
    A.card ≤ 3 ∧
    (A.card = 3 → ∃ i : Fin L,
      A = {i, cycShift (by omega) i 1, cycShift (by omega) i 2}) := by
  have hL0 : 0 < L := by omega
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    let base := cycShift hL0 a (L - 2)
    let f : Fin 5 → Fin L := fun k => cycShift hL0 base k.val
    have hfinj : Function.Injective f := by
      intro k1 k2 heq
      exact Fin.ext (cycShift_inj_of_lt hL0 base (by omega) (by omega) heq)
    let B : Finset (Fin 5) := Finset.univ.filter (fun k => f k ∈ A)
    have hAeq : A = B.image f := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B]
      constructor
      · intro hb
        have hdb := hd a ha b hb
        unfold cycDist at hdb
        rcases min_le_iff.mp hdb with h1 | h2
        · refine ⟨⟨2 + cycDiff a b, by omega⟩, ?_, ?_⟩
          · dsimp only [f, base]
            rw [cycShift_add, show L - 2 + (2 + cycDiff a b) = L + cycDiff a b by omega]
            have hmod : cycShift hL0 a (L + cycDiff a b) = cycShift hL0 a (cycDiff a b) := by
              apply Fin.ext
              change (a.val + (L + cycDiff a b)) % L = (a.val + cycDiff a b) % L
              rw [← Nat.add_assoc, Nat.add_comm a.val L, Nat.add_assoc, Nat.add_mod_left]
            rw [hmod, cycShift_cycDiff]; exact hb
          · dsimp only [f, base]
            rw [cycShift_add, show L - 2 + (2 + cycDiff a b) = L + cycDiff a b by omega]
            have hmod : cycShift hL0 a (L + cycDiff a b) = cycShift hL0 a (cycDiff a b) := by
              apply Fin.ext
              change (a.val + (L + cycDiff a b)) % L = (a.val + cycDiff a b) % L
              rw [← Nat.add_assoc, Nat.add_comm a.val L, Nat.add_assoc, Nat.add_mod_left]
            rw [hmod, cycShift_cycDiff]
        · set d := cycDiff b a
          have hba : cycShift hL0 b d = a := cycShift_cycDiff hL0 b a
          have hfb : f ⟨2 - d, by omega⟩ = b := by
            dsimp only [f, base]
            rw [cycShift_add, ← hba, cycShift_add]
            apply Fin.ext
            change (b.val + (d + (L - 2 + (2 - d)))) % L = b.val
            rw [show d + (L - 2 + (2 - d)) = L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
          exact ⟨⟨2 - d, by omega⟩, by rw [hfb]; exact hb, hfb⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    have hcard : A.card = B.card := by rw [hAeq, Finset.card_image_of_injective _ hfinj]
    have hBcond : ∀ k1 ∈ B, ∀ k2 ∈ B, k1.val ≤ k2.val + 2 ∧ k2.val ≤ k1.val + 2 := by
      intro k1 hk1 k2 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      have hdist := hd (f k1) h1 (f k2) h2
      rw [cycDist_cycShift_eq hL base k1 k2] at hdist
      split_ifs at hdist <;> omega
    have h2mem : (2 : Fin 5) ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f, base]
      have h2v : (2 : Fin 5).val = 2 := rfl
      rw [cycShift_add, h2v, show L - 2 + 2 = L by omega]
      have hmod : cycShift hL0 a L = a := by
        apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt a.isLt]
      rw [hmod]; exact ha
    let m : Fin 5 := B.min' ⟨2, h2mem⟩
    have hm_mem : m ∈ B := Finset.min'_mem B ⟨2, h2mem⟩
    have hm_le2 : m.val ≤ 2 := Finset.min'_le B 2 h2mem
    have hBsub : B ⊆ {m, ⟨m.val + 1, by omega⟩, ⟨m.val + 2, by omega⟩} := by
      intro k hk
      have hmk : m.val ≤ k.val := Finset.min'_le B k hk
      have hkm : k.val ≤ m.val + 2 := (hBcond k hk m hm_mem).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcases : k.val = m.val ∨ k.val = m.val + 1 ∨ k.val = m.val + 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    have h3card : ({m, ⟨m.val + 1, by omega⟩, ⟨m.val + 2, by omega⟩} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hBle : B.card ≤ 3 := (Finset.card_le_card hBsub).trans h3card.le
    refine ⟨by omega, fun h3 => ?_⟩
    have hBeq : B = {m, ⟨m.val + 1, by omega⟩, ⟨m.val + 2, by omega⟩} :=
      Finset.eq_of_subset_of_card_le hBsub (by omega)
    refine ⟨f m, ?_⟩
    rw [hAeq, hBeq]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, f, cycShift_add]
    constructor
    · rintro ⟨k, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨m, Or.inl rfl, rfl⟩
      · exact ⟨⟨m.val + 1, by omega⟩, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨⟨m.val + 2, by omega⟩, Or.inr (Or.inr rfl), rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    exact ⟨by simp, fun h => by simp at h⟩

private lemma degIn_image_fin {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ}
    (v : Fin L → V) (hinj : Function.Injective v) (x : V) :
    degIn G (Finset.univ.image v) x = (Finset.univ.filter (fun i : Fin L => G.Adj x (v i))).card := by
  unfold degIn
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]

private lemma ext_degIn_C_le_3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {L : ℕ}
    (hL : 9 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < L → ¬ (cycleGraph M ⊑ G.induce (S : Set V)))
    {x : V} (hxW : x ∈ S \ Finset.univ.image v) :
    degIn G (Finset.univ.image v) x ≤ 3 ∧
    (degIn G (Finset.univ.image v) x = 3 → ∃ i : Fin L,
      Finset.univ.filter (fun j : Fin L => G.Adj x (v j)) =
        {i, cycShift (by omega) i 1, cycShift (by omega) i 2}) := by
  obtain ⟨hxS, hxnotC⟩ := Finset.mem_sdiff.mp hxW
  have hxne : ∀ i : Fin L, x ≠ v i := fun i heq =>
    hxnotC (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
  rw [degIn_image_fin G v hinj x]
  refine finset_cycDist_le_two hL _ fun a ha b hb => ?_
  exact ext_cycDist_le_two hL v hinj hmem hadj hno hxS hxne
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

private lemma degIn_union_disjoint {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hd : Disjoint A B) (x : V) :
    degIn G (A ∪ B) x = degIn G A x + degIn G B x := by
  unfold degIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

/-! ## Section 4: Case `L ≥ 11` and Case `L = 10` -/

private lemma case_L_ge_11 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hcard : S.card ≤ 25)
    (hih : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card)
    (hδ : ∀ u ∈ S, M14 S.card - M14 (S.card - 1) + 1 ≤ degIn G S u)
    {L : ℕ} (hL11 : 11 ≤ L) (v : Fin L → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin L, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < L → ¬ (cycleGraph M ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ M14 S.card := by
  have hL0 : 0 < L := by omega
  let C : Finset V := Finset.univ.image v
  let W : Finset V := S \ C
  have hCsub : C ⊆ S := Finset.image_subset_iff.mpr fun i _ => hmem i
  have hCcard : C.card = L := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hLleS : L ≤ S.card := hCcard ▸ Finset.card_le_card hCsub
  have hWcard : W.card = S.card - L := by
    have h := Finset.card_sdiff_add_card_eq_card hCsub
    change W.card + C.card = S.card at h; omega
  have hWlt : W.card < S.card := by omega
  have hdegC : ∀ a : Fin L, degIn G C (v a) = 2 := by
    intro a
    rw [degIn_image_fin G v hinj (v a)]
    have hset : Finset.univ.filter (fun b : Fin L => G.Adj (v a) (v b)) =
        {stepFin a, cycShift hL0 a (L - 1)} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hab
        have hne : a ≠ b := fun h => G.loopless.irrefl _ (h ▸ hab)
        have hforb := chord_cycDist_forbidden (by omega) v hinj hmem hadj hno hab
        have hhalf := cycDist_le_half a b
        have hpos : 1 ≤ cycDist a b := by
          unfold cycDist
          exact le_min (cycDiff_pos_of_ne hne) (cycDiff_pos_of_ne hne.symm)
        have hdist1 : cycDist a b = 1 := by omega
        unfold cycDist at hdist1
        rcases min_eq_iff.mp hdist1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · left
          have := cycShift_cycDiff hL0 a b
          rw [h1] at this; rw [← this]; apply Fin.ext; simp [cycShift, stepFin]
        · right
          have hsum := cycDiff_add_symm hne
          have hd : cycDiff a b = L - 1 := by omega
          rw [← hd, cycShift_cycDiff]
      · rintro (rfl | rfl)
        · exact hadj a
        · have hst : stepFin (cycShift hL0 a (L - 1)) = a := by
            rw [cycShift_step, show L - 1 + 1 = L by omega]
            apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt a.isLt]
          have h := hadj (cycShift hL0 a (L - 1))
          rw [hst] at h; exact h.symm
    rw [hset, Finset.card_pair]
    intro heq
    have hv := congrArg Fin.val heq
    simp only [stepFin, cycShift] at hv
    have := cycShift_inj_of_lt hL0 a (k1 := 1) (k2 := L - 1) (by omega) (by omega) (Fin.ext hv)
    omega
  have hedgeC : edgeCount G C = L := by
    have h2 := two_mul_edgeCount G C
    rw [orderedEdgesIn_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)] at h2
    have hsum : ∑ a : Fin L, degIn G C (v a) = 2 * L := by
      simp [hdegC, mul_comm]
    omega
  have hcross_ub : crossEdges G W C ≤ 3 * W.card := by
    rw [crossEdges_eq_sum_deg]
    calc ∑ x ∈ W, degIn G C x
        ≤ ∑ _x ∈ W, 3 := Finset.sum_le_sum fun x hx => (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hx).1
      _ = 3 * W.card := by simp [mul_comm]
  have hsplit := edgeCount_sdiff_split G hCsub
  change edgeCount G S = edgeCount G C + edgeCount G W + crossEdges G W C at hsplit
  have hW_ih := hih W Finset.sdiff_subset hWlt
  rw [hWcard] at hW_ih
  by_cases ht14 : S.card ≤ 14
  · have harith : ∀ t : Fin 15, ∀ l : Fin 15, 11 ≤ l.val → l.val ≤ t.val →
        l.val + 3 * (t.val - l.val) + M14 (t.val - l.val) ≤ M14 t.val := by decide
    have h1 := harith ⟨S.card, by omega⟩ ⟨L, by omega⟩ hL11 hLleS
    dsimp at h1
    omega
  · -- `15 ≤ S.card ≤ 25`: `δ ≥ 6`, so `4 * L ≤ crossEdges G C W ≤ 3 * (S.card - L)`, impossible!
    have hδ6 : 6 ≤ M14 S.card - M14 (S.card - 1) + 1 := by
      set t := S.card
      have ht15 : 15 ≤ t := by omega
      interval_cases t <;> decide
    have hcross_lb : 4 * L ≤ crossEdges G C W := by
      rw [crossEdges_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hterm : ∀ a : Fin L, 4 ≤ degIn G W (v a) := by
        intro a
        have h1 := hδ (v a) (hmem a)
        have hdisj : Disjoint C W := disjoint_sdiff
        have hun : C ∪ W = S := Finset.union_sdiff_of_subset hCsub
        have hdegS : degIn G S (v a) = degIn G C (v a) + degIn G W (v a) := by
          rw [← hun, degIn_union_disjoint G hdisj]
        have h2 := hdegC a
        omega
      calc 4 * L = ∑ _a : Fin L, 4 := by simp [mul_comm]
        _ ≤ ∑ a : Fin L, degIn G W (v a) := Finset.sum_le_sum fun a _ => hterm a
    rw [crossEdges_comm] at hcross_lb
    omega

/-! ### Case `L = 10` -/

private lemma fin10_step_eq (i : Fin 10) : stepFin i = i + 1 := by
  fin_cases i <;> decide

private lemma fin10_add9_add1 (k : Fin 10) : (k + 9 : Fin 10) + 1 = k := by revert k; decide
private lemma fin10_cycShift_1 (h : 0 < 10) (i : Fin 10) : cycShift h i 1 = i + 1 := by
  apply Fin.ext; dsimp only [cycShift]; fin_cases i <;> decide
private lemma fin10_cycShift_2 (h : 0 < 10) (i : Fin 10) : cycShift h i 2 = i + 2 := by
  apply Fin.ext; dsimp only [cycShift]; fin_cases i <;> decide

private lemma fin10_diag_sum (p : Fin 10 → Prop) [DecidablePred p]
    (hsym : ∀ a : Fin 10, p a ↔ p (a + 5)) :
    ∑ a : Fin 10, (if p a then 1 else 0) =
      2 * ∑ j : Fin 5, (if p ⟨j.val, by omega⟩ then 1 else 0) := by
  rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by
        ext x; fin_cases x <;> simp,
      show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by
        ext x; fin_cases x <;> simp]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have h0 := hsym 0; have h1 := hsym 1; have h2 := hsym 2; have h3 := hsym 3; have h4 := hsym 4
  change p 0 ↔ p 5 at h0; change p 1 ↔ p 6 at h1; change p 2 ↔ p 7 at h2
  change p 3 ↔ p 8 at h3; change p 4 ↔ p 9 at h4
  simp only [← h0, ← h1, ← h2, ← h3, ← h4]
  change _ = 2 * ((if p 0 then 1 else 0) + ((if p 1 then 1 else 0) +
    ((if p 2 then 1 else 0) + ((if p 3 then 1 else 0) + (if p 4 then 1 else 0)))))
  omega

private lemma c10_two_diams_no_dist2 {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 10 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 10, G.Adj (v i) (v (i + 1)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    {r : Fin 10} (hr : G.Adj (v r) (v (r + 5)))
    {d : Fin 10} (hd : d = 2 ∨ d = 3) :
    ¬ G.Adj (v (r + d)) (v (r + d + 5)) := by
  intro h2
  let v' : Fin 10 → V := fun k => v (r + k)
  have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective r)
  have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
  have e : ∀ k : Fin 10, G.Adj (v' k) (v' (k + 1)) := fun k => by
    dsimp only [v']; rw [← add_assoc]; exact hadj (r + k)
  have ep : ∀ k : Fin 10, G.Adj (v' k) (v' (k + 9)) := fun k => by
    have h := e (k + 9); rw [fin10_add9_add1 k] at h; exact h.symm
  have hc0 : G.Adj (v' 0) (v' 5) := by simpa [v'] using hr
  apply h8
  rcases hd with rfl | rfl
  · have hc2 : G.Adj (v' 2) (v' 7) := by
      dsimp only [v']; simpa [add_assoc] using h2
    refine has_c8_on (v' 0) (v' 5) (v' 4) (v' 3) (v' 2) (v' 7) (v' 8) (v' 9)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      hc0 (ep 5) (ep 4) (ep 3) hc2 (e 7) (e 8) (e 9)
  · have hc3 : G.Adj (v' 3) (v' 8) := by
      dsimp only [v']; simpa [add_assoc] using h2
    refine has_c8_on (v' 0) (v' 5) (v' 6) (v' 7) (v' 8) (v' 3) (v' 2) (v' 1)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      hc0 (e 5) (e 6) (e 7) hc3.symm (ep 3) (ep 2) (ep 1)

private lemma c10_chord_kills_m3 {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 10 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 10, G.Adj (v i) (v (i + 1)))
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    (h05 : G.Adj (v 0) (v 5))
    {x : V} (hxS : x ∈ S) (hxne : ∀ i, x ≠ v i)
    (i : Fin 10) (ha0 : G.Adj x (v i)) (ha1 : G.Adj x (v (i + 1))) (ha2 : G.Adj x (v (i + 2))) :
    False := by
  have ep : ∀ k : Fin 10, G.Adj (v k) (v (k + 9)) := fun k => by
    have h := hadj (k + 9); rw [fin10_add9_add1 k] at h; exact h.symm
  fin_cases i
  · exact h7 (has_c7_on x (v 1) (v 0) (v 5) (v 4) (v 3) (v 2)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 1) h05 (ep 5) (ep 4) (ep 3) ha2.symm)
  · exact h7 (has_c7_on x (v 2) (v 1) (v 0) (v 5) (v 4) (v 3)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 2) (ep 1) h05 (ep 5) (ep 4) ha2.symm)
  · exact h7 (has_c7_on x (v 3) (v 2) (v 1) (v 0) (v 5) (v 4)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 3) (ep 2) (ep 1) h05 (ep 5) ha2.symm)
  · exact h7 (has_c7_on x (v 4) (v 5) (v 0) (v 1) (v 2) (v 3)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (hadj 4) h05.symm (hadj 0) (hadj 1) (hadj 2) ha0.symm)
  · exact h8 (has_c8_on x (v 4) (v 5) (v 0) (v 9) (v 8) (v 7) (v 6)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha0 (hadj 4) h05.symm (ep 0) (ep 9) (ep 8) (ep 7) ha2.symm)
  · exact h7 (has_c7_on x (v 6) (v 5) (v 0) (v 9) (v 8) (v 7)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 6) h05.symm (ep 0) (ep 9) (ep 8) ha2.symm)
  · exact h7 (has_c7_on x (v 7) (v 6) (v 5) (v 0) (v 9) (v 8)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 7) (ep 6) h05.symm (ep 0) (ep 9) ha2.symm)
  · exact h7 (has_c7_on x (v 8) (v 7) (v 6) (v 5) (v 0) (v 9)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (ep 8) (ep 7) (ep 6) h05.symm (ep 0) ha2.symm)
  · exact h7 (has_c7_on x (v 9) (v 0) (v 5) (v 6) (v 7) (v 8)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha1 (hadj 9) h05 (hadj 5) (hadj 6) (hadj 7) ha0.symm)
  · exact h8 (has_c8_on x (v 9) (v 0) (v 5) (v 4) (v 3) (v 2) (v 1)
      hxS (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)
      (by simp [List.nodup_cons, hinj.eq_iff, hxne])
      ha0 (hadj 9) h05 (ep 5) (ep 4) (ep 3) (ep 2) ha2.symm)

private lemma case_L_eq_10 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hcard : S.card ≤ 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    (hih : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card)
    (hδ : ∀ u ∈ S, M14 S.card - M14 (S.card - 1) + 1 ≤ degIn G S u)
    (v : Fin 10 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 10, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < 10 → ¬ (cycleGraph M ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ M14 S.card := by
  have hadj1 : ∀ i : Fin 10, G.Adj (v i) (v (i + 1)) := fun i => by
    rw [← fin10_step_eq i]; exact hadj i
  let C : Finset V := Finset.univ.image v
  let W : Finset V := S \ C
  have hCsub : C ⊆ S := Finset.image_subset_iff.mpr fun i _ => hmem i
  have hCcard : C.card = 10 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h10leS : 10 ≤ S.card := hCcard ▸ Finset.card_le_card hCsub
  have hWcard : W.card = S.card - 10 := by
    have h := Finset.card_sdiff_add_card_eq_card hCsub
    change W.card + C.card = S.card at h; omega
  have hW_ih := hih W Finset.sdiff_subset (by omega)
  rw [hWcard] at hW_ih
  have hsplit := edgeCount_sdiff_split G hCsub
  change edgeCount G S = edgeCount G C + edgeCount G W + crossEdges G W C at hsplit
  -- Every chord on `C_10` is diametric (`b = a + 5`)
  have hchord10 : ∀ a b : Fin 10, G.Adj (v a) (v b) →
      b = a + 1 ∨ b = a + 9 ∨ b = a + 5 := by
    intro a b hab
    have hne : a ≠ b := fun h => G.loopless.irrefl _ (h ▸ hab)
    have hforb := chord_cycDist_forbidden (by omega) v hinj hmem hadj hno hab
    have hdec : ∀ x y : Fin 10, x ≠ y →
        ¬ (2 ≤ cycDist x y ∧ 7 ≤ 10 - cycDist x y + 1) →
        y = x + 1 ∨ y = x + 9 ∨ y = x + 5 := by decide
    exact hdec a b hne hforb
  have hdegC : ∀ a : Fin 10,
      degIn G C (v a) = 2 + (if G.Adj (v a) (v (a + 5)) then 1 else 0) := by
    intro a
    rw [degIn_image_fin G v hinj (v a)]
    have h19 : (a + 1 : Fin 10) ≠ a + 9 := (by decide : ∀ k : Fin 10, k + 1 ≠ k + 9) a
    have h51 : (a + 5 : Fin 10) ≠ a + 1 := (by decide : ∀ k : Fin 10, k + 5 ≠ k + 1) a
    have h59 : (a + 5 : Fin 10) ≠ a + 9 := (by decide : ∀ k : Fin 10, k + 5 ≠ k + 9) a
    have ep : G.Adj (v a) (v (a + 9)) := by
      have h := hadj1 (a + 9); rw [fin10_add9_add1 a] at h; exact h.symm
    by_cases h5 : G.Adj (v a) (v (a + 5))
    · rw [if_pos h5]
      have hset : Finset.univ.filter (fun b : Fin 10 => G.Adj (v a) (v b)) = {a + 5, a + 1, a + 9} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hab
          rcases hchord10 a b hab with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact h5
          · exact hadj1 a
          · exact ep
      rw [hset, Finset.card_insert_of_notMem (by simp [h51, h59]), Finset.card_pair h19]
    · rw [if_neg h5]
      have hset : Finset.univ.filter (fun b : Fin 10 => G.Adj (v a) (v b)) = {a + 1, a + 9} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hab; rcases hchord10 a b hab with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hab h5
        · rintro (rfl | rfl)
          · exact hadj1 a
          · exact ep
      rw [hset, Finset.card_pair h19]
  let Ch10 : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 =>
    G.Adj (v ⟨j.val, by omega⟩) (v ⟨j.val + 5, by omega⟩)
  have hedgeC : edgeCount G C = 10 + Ch10.card := by
    have h2 := two_mul_edgeCount G C
    rw [orderedEdgesIn_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)] at h2
    have hsum : ∑ a : Fin 10, degIn G C (v a) = 20 + 2 * Ch10.card := by
      have hrewrite : ∑ a : Fin 10, degIn G C (v a) =
          ∑ a : Fin 10, (2 + if G.Adj (v a) (v (a + 5)) then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => hdegC a
      rw [hrewrite, Finset.sum_add_distrib]
      have h20 : ∑ _a : Fin 10, (2 : ℕ) = 20 := by simp
      rw [h20]
      have hch : ∑ a : Fin 10, (if G.Adj (v a) (v (a + 5)) then 1 else 0) = 2 * Ch10.card := by
        have hsym : ∀ a : Fin 10, G.Adj (v a) (v (a + 5)) ↔ G.Adj (v (a + 5)) (v (a + 5 + 5)) := fun a => by
          rw [(by decide : ∀ k : Fin 10, k + 5 + 5 = k) a]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        rw [fin10_diag_sum (fun a => G.Adj (v a) (v (a + 5))) hsym]
        have hCh10_card : Ch10.card =
            ∑ j : Fin 5, (if G.Adj (v ⟨j.val, by omega⟩) (v ⟨j.val + 5, by omega⟩) then 1 else 0) :=
          Finset.card_filter _ _
        rw [hCh10_card]
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
        have h5 : (⟨j.val, by omega⟩ : Fin 10) + 5 = ⟨j.val + 5, by omega⟩ :=
          Fin.ext (by change (j.val + 5) % 10 = j.val + 5; omega)
        rw [h5]
      omega
    omega
  by_cases hCh0 : Ch10 = ∅
  · -- Subcase: 0 chords on `C_10`
    have hedgeC10 : edgeCount G C = 10 := by rw [hedgeC, hCh0]; simp
    have hdegC2 : ∀ a : Fin 10, degIn G C (v a) = 2 := by
      intro a
      rw [hdegC a]
      have hna : ¬ G.Adj (v a) (v (a + 5)) := by
        intro ha5
        have hlt5 : a.val < 5 ∨ 5 ≤ a.val := lt_or_ge a.val 5
        rcases hlt5 with hlt | hge
        · have hmemCh : (⟨a.val, hlt⟩ : Fin 5) ∈ Ch10 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 : (⟨a.val, by omega⟩ : Fin 10) = a := Fin.ext rfl
            have h2 : (⟨a.val + 5, by omega⟩ : Fin 10) = a + 5 :=
              Fin.ext (by change a.val + 5 = (a.val + 5) % 10; omega)
            rw [h1, h2]; exact ha5
          rw [hCh0] at hmemCh; exact Finset.notMem_empty _ hmemCh
        · have hmemCh : (⟨a.val - 5, by omega⟩ : Fin 5) ∈ Ch10 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 : (⟨a.val - 5, by omega⟩ : Fin 10) = a + 5 :=
              Fin.ext (by change a.val - 5 = (a.val + 5) % 10; omega)
            have h2 : (⟨a.val - 5 + 5, by omega⟩ : Fin 10) = a :=
              Fin.ext (by change a.val - 5 + 5 = a.val; omega)
            rw [h1, h2]; exact ha5.symm
          rw [hCh0] at hmemCh; exact Finset.notMem_empty _ hmemCh
      rw [if_neg hna]
    have hcross_ub : crossEdges G W C ≤ 3 * W.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ x ∈ W, degIn G C x
          ≤ ∑ _x ∈ W, 3 := Finset.sum_le_sum fun x hx =>
              (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hx).1
        _ = 3 * W.card := by simp [mul_comm]
    by_cases ht23 : S.card ≤ 23
    · set t := S.card
      have har : 10 + 3 * (t - 10) + M14 (t - 10) ≤ M14 t := by
        interval_cases t <;> decide
      omega
    · -- `S.card ∈ {24, 25}`: `δ = 7`, so `50 ≤ crossEdges G C W ≤ 3 * (S.card - 10) ≤ 45`, contradiction!
      have hδ7 : 7 ≤ M14 S.card - M14 (S.card - 1) + 1 := by
        set t := S.card
        have ht24 : 24 ≤ t := by omega
        interval_cases t <;> decide
      have hcross_lb : 50 ≤ crossEdges G C W := by
        rw [crossEdges_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
        have hterm : ∀ a : Fin 10, 5 ≤ degIn G W (v a) := by
          intro a
          have h1 := hδ (v a) (hmem a)
          have hdegS : degIn G S (v a) = degIn G C (v a) + degIn G W (v a) := by
            rw [← Finset.union_sdiff_of_subset hCsub, degIn_union_disjoint G disjoint_sdiff]
          have h2 := hdegC2 a; omega
        calc 50 = ∑ _a : Fin 10, 5 := by simp
          _ ≤ ∑ a : Fin 10, degIn G W (v a) := Finset.sum_le_sum fun a _ => hterm a
      rw [crossEdges_comm] at hcross_lb
      omega
  · -- Subcase: `≥ 1` diametric chord on `C_10` -> `Ch10.card ≤ 2` and `∀ x ∈ W, degIn G C x ≤ 2`!
    obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hCh0
    have hCh_nodist2 : ∀ a ∈ Ch10, ∀ b ∈ Ch10, ¬ (b - a = 2 ∨ b - a = 3) := by
      intro a ha b hb hbad
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      let ra : Fin 10 := ⟨a.val, by omega⟩
      have hra : G.Adj (v ra) (v (ra + 5)) := by
        have h5 : ra + 5 = ⟨a.val + 5, by omega⟩ :=
          Fin.ext (by change (a.val + 5) % 10 = a.val + 5; omega)
        rw [h5]; exact ha'
      have hpos := fin5_dist2_to_fin10 a b hbad
      rcases hpos with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact c10_two_diams_no_dist2 v hinj hmem hadj1 h8 hra (Or.inl rfl) (by dsimp only [ra]; rw [h2, h1]; exact hb')
      · exact c10_two_diams_no_dist2 v hinj hmem hadj1 h8 hra (Or.inl rfl) (by dsimp only [ra]; rw [h2, h1]; exact hb'.symm)
      · exact c10_two_diams_no_dist2 v hinj hmem hadj1 h8 hra (Or.inr rfl) (by dsimp only [ra]; rw [h2, h1]; exact hb')
      · exact c10_two_diams_no_dist2 v hinj hmem hadj1 h8 hra (Or.inr rfl) (by dsimp only [ra]; rw [h2, h1]; exact hb'.symm)
    have hCh_le2 : Ch10.card ≤ 2 := by
      have hn2 : j0 + 2 ∉ Ch10 := fun h =>
        hCh_nodist2 j0 hj0 (j0 + 2) h (Or.inl ((by decide : ∀ k : Fin 5, k + 2 - k = 2) j0))
      have hn3 : j0 + 3 ∉ Ch10 := fun h =>
        hCh_nodist2 j0 hj0 (j0 + 3) h (Or.inr ((by decide : ∀ k : Fin 5, k + 3 - k = 3) j0))
      have hsub3 : Ch10 ⊆ {j0, j0 + 1, j0 + 4} := by
        intro x hx
        have hmem5 : x = j0 ∨ x = j0 + 1 ∨ x = j0 + 2 ∨ x = j0 + 3 ∨ x = j0 + 4 :=
          (by decide : ∀ a b : Fin 5, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4) j0 x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hx hn2
        · exact absurd hx hn3
        · exact Or.inr (Or.inr rfl)
      by_cases h1 : j0 + 1 ∈ Ch10
      · have hn4 : j0 + 4 ∉ Ch10 := fun h =>
          hCh_nodist2 (j0 + 1) h1 (j0 + 4) h (Or.inr ((by decide : ∀ k : Fin 5, k + 4 - (k + 1) = 3) j0))
        have hsub2 : Ch10 ⊆ {j0, j0 + 1} := by
          intro x hx
          have := hsub3 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx hn4
        exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le j0 {j0 + 1}).trans (by rw [Finset.card_singleton]))
      · have hsub2 : Ch10 ⊆ {j0, j0 + 4} := by
          intro x hx
          have := hsub3 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr rfl
        exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le j0 {j0 + 4}).trans (by rw [Finset.card_singleton]))
    -- Rotate `v` so `v' 0 ~ v' 5`, then every `x ∈ W` has `degIn G C x ≤ 2`!
    let r0 : Fin 10 := ⟨j0.val, by omega⟩
    let v' : Fin 10 → V := fun k => v (r0 + k)
    have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective r0)
    have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
    have hv'_adj : ∀ k : Fin 10, G.Adj (v' k) (v' (k + 1)) := fun k => by
      dsimp only [v']; rw [← add_assoc]; exact hadj1 (r0 + k)
    have hv'_adj_step : ∀ k : Fin 10, G.Adj (v' k) (v' (stepFin k)) := fun k => by
      rw [fin10_step_eq k]; exact hv'_adj k
    have hv'_img : Finset.univ.image v' = C := by
      ext y
      simp only [C, Finset.mem_image, Finset.mem_univ, true_and, v']
      exact ⟨fun ⟨k, hk⟩ => ⟨r0 + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - r0, by simpa [add_sub_cancel] using hk⟩⟩
    have hv'05 : G.Adj (v' 0) (v' 5) := by
      dsimp only [v', r0]
      have h1 : (⟨j0.val, by omega⟩ : Fin 10) + 0 = ⟨j0.val, by omega⟩ :=
        Fin.ext (by change (j0.val + 0) % 10 = j0.val; omega)
      have h2 : (⟨j0.val, by omega⟩ : Fin 10) + 5 = ⟨j0.val + 5, by omega⟩ :=
        Fin.ext (by change (j0.val + 5) % 10 = j0.val + 5; omega)
      rw [h1, h2]; exact (Finset.mem_filter.mp hj0).2
    have hdegW2 : ∀ x ∈ W, degIn G C x ≤ 2 := by
      intro x hxW
      have hxW' : x ∈ S \ Finset.univ.image v' := by rwa [hv'_img]
      obtain ⟨hle3, h3eq⟩ := ext_degIn_C_le_3 (by omega) v' hv'_inj hv'_mem hv'_adj_step hno hxW'
      rw [hv'_img] at hle3 h3eq
      by_contra hgt2
      have heq3 : degIn G C x = 3 := by omega
      obtain ⟨i, hi⟩ := h3eq heq3
      have hmem_f : ∀ k : Fin 10, k ∈ ({i, cycShift (by omega) i 1, cycShift (by omega) i 2} : Finset (Fin 10)) →
          G.Adj x (v' k) := fun k hk => by
        rw [← hi] at hk; exact (Finset.mem_filter.mp hk).2
      have hsh1 := fin10_cycShift_1 (by omega) i
      have hsh2 := fin10_cycShift_2 (by omega) i
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxW').1
      have hxne : ∀ k : Fin 10, x ≠ v' k := fun k h =>
        (Finset.mem_sdiff.mp hxW').2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
      exact c10_chord_kills_m3 v' hv'_inj hv'_mem hv'_adj h7 h8 hv'05 hxS hxne i
        (hmem_f i (by simp))
        (hmem_f (i + 1) (by rw [← hsh1]; simp))
        (hmem_f (i + 2) (by rw [← hsh2]; simp))
    have hcross_ub : crossEdges G W C ≤ 2 * W.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ x ∈ W, degIn G C x
          ≤ ∑ _x ∈ W, 2 := Finset.sum_le_sum hdegW2
        _ = 2 * W.card := by simp [mul_comm]
    set t := S.card
    have har : 12 + 2 * (t - 10) + M14 (t - 10) ≤ M14 t := by
      interval_cases t <;> decide
    omega

/-! ## Section 5: Case `L = 9` (Chords `ch ≥ 1` and Chordless `ch = 0`) -/

private lemma fin9_step_eq (i : Fin 9) : stepFin i = i + 1 := by
  fin_cases i <;> decide

private lemma fin9_add8_add1 (k : Fin 9) : (k + 8 : Fin 9) + 1 = k := by revert k; decide
private lemma fin9_add5_add4 (k : Fin 9) : (k + 5 : Fin 9) + 4 = k := by revert k; decide
private lemma fin9_add4_add5 (k : Fin 9) : (k + 4 : Fin 9) + 5 = k := by revert k; decide
private lemma fin9_add7_add2 (k : Fin 9) : (k + 7 : Fin 9) + 2 = k := by revert k; decide
private lemma fin9_add1_add7 (k : Fin 9) : (k + 1 : Fin 9) + 7 = k + 8 := by revert k; decide
private lemma fin9_add1_add8 (k : Fin 9) : (k + 1 : Fin 9) + 8 = k := by revert k; decide
private lemma fin9_add2_add7 (k : Fin 9) : (k + 2 : Fin 9) + 7 = k := by revert k; decide
private lemma fin9_add3_dist6 (k : Fin 9) : cycDist (k + 3) (k + 6) = 3 := by revert k; decide
private lemma fin9_cycShift_1 (h : 0 < 9) (i : Fin 9) : cycShift h i 1 = i + 1 := by
  apply Fin.ext; dsimp only [cycShift]; fin_cases i <;> decide
private lemma fin9_cycShift_2 (h : 0 < 9) (i : Fin 9) : cycShift h i 2 = i + 2 := by
  apply Fin.ext; dsimp only [cycShift]; fin_cases i <;> decide

private lemma fin9_coset_sum (f : Fin 9 → ℕ) (u : Fin 9) :
    (f (u + 7) + f (u + 8) + f u) +
    (f (u + 3 + 7) + f (u + 3 + 8) + f (u + 3)) +
    (f (u + 6 + 7) + f (u + 6 + 8) + f (u + 6)) = ∑ i : Fin 9, f i := by
  rw [show (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} by
        ext x; fin_cases x <;> simp]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  fin_cases u
  · change (f 7 + f 8 + f 0) + (f 1 + f 2 + f 3) + (f 4 + f 5 + f 6) = _; ring
  · change (f 8 + f 0 + f 1) + (f 2 + f 3 + f 4) + (f 5 + f 6 + f 7) = _; ring
  · change (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) = _; ring
  · change (f 1 + f 2 + f 3) + (f 4 + f 5 + f 6) + (f 7 + f 8 + f 0) = _; ring
  · change (f 2 + f 3 + f 4) + (f 5 + f 6 + f 7) + (f 8 + f 0 + f 1) = _; ring
  · change (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) + (f 0 + f 1 + f 2) = _; ring
  · change (f 4 + f 5 + f 6) + (f 7 + f 8 + f 0) + (f 1 + f 2 + f 3) = _; ring
  · change (f 5 + f 6 + f 7) + (f 8 + f 0 + f 1) + (f 2 + f 3 + f 4) = _; ring
  · change (f 6 + f 7 + f 8) + (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) = _; ring

private lemma c9_step4_pair_forbidden {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    {r : Fin 9} (hr : G.Adj (v r) (v (r + 4)))
    {d : Fin 9} (hd : d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 7) :
    ¬ G.Adj (v (r + d)) (v (r + d + 4)) := by
  intro h2
  let v' : Fin 9 → V := fun k => v (r + k)
  have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective r)
  have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
  have e : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 1)) := fun k => by
    dsimp only [v']; rw [← add_assoc]; exact hadj (r + k)
  have ep : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 8)) := fun k => by
    have h := e (k + 8); rw [fin9_add8_add1 k] at h; exact h.symm
  have hc0 : G.Adj (v' 0) (v' 4) := by simpa [v'] using hr
  rcases hd with rfl | rfl | rfl | rfl
  · have hch : G.Adj (v' 2) (v' 6) := by dsimp only [v']; simpa [add_assoc] using h2
    exact h7 (has_c7_on (v' 0) (v' 4) (v' 3) (v' 2) (v' 6) (v' 7) (v' 8)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      hc0 (ep 4) (ep 3) hch (e 6) (e 7) (e 8))
  · have hch : G.Adj (v' 3) (v' 7) := by dsimp only [v']; simpa [add_assoc] using h2
    exact h8 (has_c8_on (v' 0) (v' 1) (v' 2) (v' 3) (v' 7) (v' 6) (v' 5) (v' 4)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      (e 0) (e 1) (e 2) hch (ep 7) (ep 6) (ep 5) hc0.symm)
  · have hch : G.Adj (v' 6) (v' 1) := by dsimp only [v']; simpa [add_assoc] using h2
    exact h8 (has_c8_on (v' 0) (v' 8) (v' 7) (v' 6) (v' 1) (v' 2) (v' 3) (v' 4)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      (ep 0) (ep 8) (ep 7) hch (e 1) (e 2) (e 3) hc0.symm)
  · have hch : G.Adj (v' 7) (v' 2) := by dsimp only [v']; simpa [add_assoc] using h2
    exact h7 (has_c7_on (v' 0) (v' 4) (v' 5) (v' 6) (v' 7) (v' 2) (v' 1)
      (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff])
      hc0 (e 4) (e 5) (e 6) hch (ep 2) (ep 1))

private lemma c9_chord_kills_m3 {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    {r : Fin 9} (hr : G.Adj (v r) (v (r + 4)))
    {x : V} (hxS : x ∈ S) (hxne : ∀ i, x ≠ v i)
    {i : Fin 9} (ha0 : G.Adj x (v i)) (ha1 : G.Adj x (v (i + 1))) (ha2 : G.Adj x (v (i + 2))) :
    i = r ∨ i = r + 1 ∨ i = r + 2 := by
  let v' : Fin 9 → V := fun k => v (r + k)
  have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective r)
  have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
  have hv'_ne : ∀ k, x ≠ v' k := fun k => hxne _
  have e : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 1)) := fun k => by
    dsimp only [v']; rw [← add_assoc]; exact hadj (r + k)
  have ep : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 8)) := fun k => by
    have h := e (k + 8); rw [fin9_add8_add1 k] at h; exact h.symm
  have hc0 : G.Adj (v' 0) (v' 4) := by simpa [v'] using hr
  generalize hd : i - r = d
  have hid : r + d = i := by rw [← hd]; exact add_sub_cancel r i
  have hb0 : G.Adj x (v' d) := by dsimp only [v']; rw [hid]; exact ha0
  have hb1 : G.Adj x (v' (d + 1)) := by dsimp only [v']; rw [← add_assoc, hid]; exact ha1
  have hb2 : G.Adj x (v' (d + 2)) := by dsimp only [v']; rw [← add_assoc, hid]; exact ha2
  clear hd
  fin_cases d
  · left; exact hid.symm.trans (add_zero r)
  · right; left; exact hid.symm
  · right; right; exact hid.symm
  · exfalso; exact h7 (has_c7_on x (v' 5) (v' 6) (v' 7) (v' 8) (v' 0) (v' 4)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb2 (e 5) (e 6) (e 7) (e 8) hc0 hb1.symm)
  · exfalso; exact h7 (has_c7_on x (v' 4) (v' 0) (v' 8) (v' 7) (v' 6) (v' 5)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb0 hc0.symm (ep 0) (ep 8) (ep 7) (ep 6) hb1.symm)
  · exfalso; exact h7 (has_c7_on x (v' 5) (v' 4) (v' 0) (v' 8) (v' 7) (v' 6)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb0 (ep 5) hc0.symm (ep 0) (ep 8) (ep 7) hb1.symm)
  · exfalso; exact h7 (has_c7_on x (v' 6) (v' 5) (v' 4) (v' 0) (v' 8) (v' 7)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb0 (ep 6) (ep 5) hc0.symm (ep 0) (ep 8) hb1.symm)
  · exfalso; exact h7 (has_c7_on x (v' 7) (v' 6) (v' 5) (v' 4) (v' 0) (v' 8)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb0 (ep 7) (ep 6) (ep 5) hc0.symm (ep 0) hb1.symm)
  · exfalso; exact h7 (has_c7_on x (v' 8) (v' 7) (v' 6) (v' 5) (v' 4) (v' 0)
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _)
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_ne])
      hb0 (ep 8) (ep 7) (ep 6) (ep 5) hc0.symm hb1.symm)

private lemma c9_adj_W3_W3_shift {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    {x z : V} (hxS : x ∈ S) (hzS : z ∈ S)
    (hxne : ∀ k, x ≠ v k) (hzne : ∀ k, z ≠ v k) (hxz : G.Adj x z)
    {i j : Fin 9}
    (hx0 : G.Adj x (v i)) (hx1 : G.Adj x (v (i + 1))) (hx2 : G.Adj x (v (i + 2)))
    (hz0 : G.Adj z (v j)) (_hz1 : G.Adj z (v (j + 1))) (hz2 : G.Adj z (v (j + 2))) :
    j = i + 8 ∨ j = i ∨ j = i + 1 := by
  let v' : Fin 9 → V := fun k => v (i + k)
  have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective i)
  have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
  have hv'_xne : ∀ k, x ≠ v' k := fun k => hxne _
  have hv'_vzne : ∀ k, v' k ≠ z := fun k h => hzne _ h.symm
  have hne_xz : x ≠ z := hxz.ne
  have e : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 1)) := fun k => by
    dsimp only [v']; rw [← add_assoc]; exact hadj (i + k)
  have ep : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 8)) := fun k => by
    have h := e (k + 8); rw [fin9_add8_add1 k] at h; exact h.symm
  have ax0 : G.Adj x (v' 0) := by simpa [v'] using hx0
  have ax1 : G.Adj x (v' 1) := by simpa [v'] using hx1
  have ax2 : G.Adj x (v' 2) := by simpa [v'] using hx2
  generalize hd : j - i = d
  have hjd : i + d = j := by rw [← hd]; exact add_sub_cancel i j
  have az0 : G.Adj z (v' d) := by dsimp only [v']; rw [hjd]; exact hz0
  have az2 : G.Adj z (v' (d + 2)) := by dsimp only [v']; rw [← add_assoc, hjd]; exact hz2
  clear hd
  fin_cases d
  · right; left; exact hjd.symm.trans (add_zero i)
  · right; right; exact hjd.symm
  · exfalso; exact h8 (has_c8_on x (v' 0) (v' 8) (v' 7) (v' 6) (v' 5) (v' 4) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax0 (ep 0) (ep 8) (ep 7) (ep 6) (ep 5) az2.symm hxz.symm)
  · exfalso; exact h8 (has_c8_on x (v' 1) (v' 0) (v' 8) (v' 7) (v' 6) (v' 5) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax1 (ep 1) (ep 0) (ep 8) (ep 7) (ep 6) az2.symm hxz.symm)
  · exfalso; exact h8 (has_c8_on x (v' 2) (v' 1) (v' 0) (v' 8) (v' 7) (v' 6) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax2 (ep 2) (ep 1) (ep 0) (ep 8) (ep 7) az2.symm hxz.symm)
  · exfalso; exact h8 (has_c8_on x (v' 0) (v' 1) (v' 2) (v' 3) (v' 4) (v' 5) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax0 (e 0) (e 1) (e 2) (e 3) (e 4) az0.symm hxz.symm)
  · exfalso; exact h8 (has_c8_on x (v' 1) (v' 2) (v' 3) (v' 4) (v' 5) (v' 6) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax1 (e 1) (e 2) (e 3) (e 4) (e 5) az0.symm hxz.symm)
  · exfalso; exact h8 (has_c8_on x (v' 2) (v' 3) (v' 4) (v' 5) (v' 6) (v' 7) z
      hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_xne, hv'_vzne, hne_xz])
      ax2 (e 2) (e 3) (e 4) (e 5) (e 6) az0.symm hxz.symm)
  · left; exact hjd.symm

private lemma c9_single_mask_of_W3_nbrs {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    {y x z : V} (hyS : y ∈ S) (hxS : x ∈ S) (hzS : z ∈ S)
    (hyne : ∀ k, y ≠ v k) (hxne : ∀ k, x ≠ v k) (hzne : ∀ k, z ≠ v k)
    (hyx : G.Adj y x) (hyz : G.Adj y z) (hxz_ne : x ≠ z)
    {i j : Fin 9}
    (hx0 : G.Adj x (v i)) (_hx1 : G.Adj x (v (i + 1))) (hx2 : G.Adj x (v (i + 2)))
    (hz0 : G.Adj z (v j)) (_hz1 : G.Adj z (v (j + 1))) (hz2 : G.Adj z (v (j + 2))) :
    i = j := by
  let v' : Fin 9 → V := fun k => v (i + k)
  have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective i)
  have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
  have hv'_yne : ∀ k, y ≠ v' k := fun k => hyne _
  have hv'_xne : ∀ k, x ≠ v' k := fun k => hxne _
  have hv'_vzne : ∀ k, v' k ≠ z := fun k h => hzne _ h.symm
  have hne_yx : y ≠ x := hyx.ne
  have hne_yz : y ≠ z := hyz.ne
  have e : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 1)) := fun k => by
    dsimp only [v']; rw [← add_assoc]; exact hadj (i + k)
  have ep : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 8)) := fun k => by
    have h := e (k + 8); rw [fin9_add8_add1 k] at h; exact h.symm
  have ax0 : G.Adj x (v' 0) := by simpa [v'] using hx0
  have ax2 : G.Adj x (v' 2) := by simpa [v'] using hx2
  generalize hd : j - i = d
  have hjd : i + d = j := by rw [← hd]; exact add_sub_cancel i j
  have az0 : G.Adj z (v' d) := by dsimp only [v']; rw [hjd]; exact hz0
  have az2 : G.Adj z (v' (d + 2)) := by dsimp only [v']; rw [← add_assoc, hjd]; exact hz2
  clear hd
  fin_cases d
  · exact (add_zero i).symm.trans hjd
  · exfalso; exact h7 (has_c7_on y x (v' 0) (v' 1) (v' 2) (v' 3) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax0 (e 0) (e 1) (e 2) az2.symm hyz.symm)
  · exfalso; exact h8 (has_c8_on y x (v' 0) (v' 1) (v' 2) (v' 3) (v' 4) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax0 (e 0) (e 1) (e 2) (e 3) az2.symm hyz.symm)
  · exfalso; exact h7 (has_c7_on y x (v' 2) (v' 3) (v' 4) (v' 5) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax2 (e 2) (e 3) (e 4) az2.symm hyz.symm)
  · exfalso; exact h7 (has_c7_on y x (v' 0) (v' 8) (v' 7) (v' 6) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax0 (ep 0) (ep 8) (ep 7) az2.symm hyz.symm)
  · exfalso; exact h7 (has_c7_on y x (v' 2) (v' 3) (v' 4) (v' 5) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax2 (e 2) (e 3) (e 4) az0.symm hyz.symm)
  · exfalso; exact h7 (has_c7_on y x (v' 0) (v' 8) (v' 7) (v' 6) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax0 (ep 0) (ep 8) (ep 7) az0.symm hyz.symm)
  · exfalso; exact h8 (has_c8_on y x (v' 2) (v' 1) (v' 0) (v' 8) (v' 7) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax2 (ep 2) (ep 1) (ep 0) (ep 8) az0.symm hyz.symm)
  · exfalso; exact h7 (has_c7_on y x (v' 2) (v' 1) (v' 0) (v' 8) z
      hyS hxS (hv'_mem _) (hv'_mem _) (hv'_mem _) (hv'_mem _) hzS
      (by simp [List.nodup_cons, hv'_inj.eq_iff, hv'_yne, hv'_xne, hv'_vzne, hne_yx, hne_yz, hxz_ne])
      hyx ax2 (ep 2) (ep 1) (ep 0) az0.symm hyz.symm)

private lemma c9_deg_and_edgeCount {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < 9 → ¬ (cycleGraph M ⊑ G.induce (S : Set V))) :
    let C := Finset.univ.image v
    let Ch := Finset.univ.filter (fun j : Fin 9 => G.Adj (v j) (v (j + 4)))
    (∀ a : Fin 9, degIn G C (v a) =
      2 + (if a ∈ Ch then 1 else 0) + (if a + 5 ∈ Ch then 1 else 0)) ∧
    edgeCount G C = 9 + Ch.card := by
  intro C Ch
  have hadj1 : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)) := fun i => by
    rw [← fin9_step_eq i]; exact hadj i
  have hchord9 : ∀ a b : Fin 9, G.Adj (v a) (v b) →
      b = a + 1 ∨ b = a + 8 ∨ b = a + 4 ∨ b = a + 5 := by
    intro a b hab
    have hne : a ≠ b := fun h => G.loopless.irrefl _ (h ▸ hab)
    have hforb := chord_cycDist_forbidden (by omega) v hinj hmem hadj hno hab
    have hdec : ∀ x y : Fin 9, x ≠ y →
        ¬ (2 ≤ cycDist x y ∧ 7 ≤ 9 - cycDist x y + 1) →
        y = x + 1 ∨ y = x + 8 ∨ y = x + 4 ∨ y = x + 5 := by decide
    exact hdec a b hne hforb
  have hdeg : ∀ a : Fin 9, degIn G C (v a) =
      2 + (if a ∈ Ch then 1 else 0) + (if a + 5 ∈ Ch then 1 else 0) := by
    intro a
    rw [degIn_image_fin G v hinj (v a)]
    have ep : G.Adj (v a) (v (a + 8)) := by
      have h := hadj1 (a + 8); rw [fin9_add8_add1 a] at h; exact h.symm
    have h54 : (a + 5 : Fin 9) + 4 = a := fin9_add5_add4 a
    have hmem_a : a ∈ Ch ↔ G.Adj (v a) (v (a + 4)) := by simp [Ch]
    have hmem_a5 : a + 5 ∈ Ch ↔ G.Adj (v a) (v (a + 5)) := by
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and, h54]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have hsub : Finset.univ.filter (fun b : Fin 9 => G.Adj (v a) (v b)) =
        ({a + 1, a + 8, a + 4, a + 5} : Finset (Fin 9)).filter (fun b => G.Adj (v a) (v b)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => ⟨hchord9 a b h, h⟩, fun ⟨_, h⟩ => h⟩
    rw [hsub]
    have h18 : (a + 1 : Fin 9) ≠ a + 8 := (by decide : ∀ k : Fin 9, k + 1 ≠ k + 8) a
    have h14 : (a + 1 : Fin 9) ≠ a + 4 := (by decide : ∀ k : Fin 9, k + 1 ≠ k + 4) a
    have h15 : (a + 1 : Fin 9) ≠ a + 5 := (by decide : ∀ k : Fin 9, k + 1 ≠ k + 5) a
    have h84 : (a + 8 : Fin 9) ≠ a + 4 := (by decide : ∀ k : Fin 9, k + 8 ≠ k + 4) a
    have h85 : (a + 8 : Fin 9) ≠ a + 5 := (by decide : ∀ k : Fin 9, k + 8 ≠ k + 5) a
    have h45 : (a + 4 : Fin 9) ≠ a + 5 := (by decide : ∀ k : Fin 9, k + 4 ≠ k + 5) a
    rw [Finset.filter_insert, if_pos (hadj1 a),
      Finset.filter_insert, if_pos ep,
      Finset.filter_insert, Finset.filter_singleton]
    simp only [hmem_a, hmem_a5]
    by_cases ha4 : G.Adj (v a) (v (a + 4)) <;> by_cases ha5 : G.Adj (v a) (v (a + 5))
    · simp [ha4, ha5, h18, h14, h15, h84, h85, h45]
    · simp [ha4, ha5, h18, h14, h84]
    · simp [ha4, ha5, h18, h15, h85]
    · simp [ha4, ha5, h18]
  refine ⟨hdeg, ?_⟩
  have h2 := two_mul_edgeCount G C
  rw [orderedEdgesIn_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)] at h2
  have hsum : ∑ a : Fin 9, degIn G C (v a) = 18 + 2 * Ch.card := by
    have hrew : ∑ a : Fin 9, degIn G C (v a) =
        ∑ a : Fin 9, (2 + (if a ∈ Ch then 1 else 0) + (if a + 5 ∈ Ch then 1 else 0)) :=
      Finset.sum_congr rfl fun a _ => hdeg a
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h18 : ∑ _a : Fin 9, (2 : ℕ) = 18 := by simp
    have hs1 : ∑ a : Fin 9, (if a ∈ Ch then 1 else 0) = Ch.card := by simp
    have hs2 : ∑ a : Fin 9, (if a + 5 ∈ Ch then 1 else 0) = Ch.card := by
      have hbij : ∑ a : Fin 9, (if a + 5 ∈ Ch then 1 else 0) =
          ∑ b : Fin 9, (if b ∈ Ch then 1 else 0) :=
        Finset.sum_bij (fun a _ => a + 5) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun b _ => ⟨b + 4, Finset.mem_univ _, fin9_add4_add5 b⟩)
          (fun _ _ => rfl)
      rw [hbij]; simp
    omega
  omega

private lemma case_L_eq_9 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hcard : S.card ≤ 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V)))
    (hih : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card)
    (hδ : ∀ u ∈ S, M14 S.card - M14 (S.card - 1) + 1 ≤ degIn G S u)
    (v : Fin 9 → V) (hinj : Function.Injective v)
    (hmem : ∀ i, v i ∈ S) (hadj : ∀ i : Fin 9, G.Adj (v i) (v (stepFin i)))
    (hno : ∀ M, 7 ≤ M → M < 9 → ¬ (cycleGraph M ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ M14 S.card := by
  have hadj1 : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)) := fun i => by
    rw [← fin9_step_eq i]; exact hadj i
  let C : Finset V := Finset.univ.image v
  let W : Finset V := S \ C
  have hCsub : C ⊆ S := Finset.image_subset_iff.mpr fun i _ => hmem i
  have hCcard : C.card = 9 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h9leS : 9 ≤ S.card := hCcard ▸ Finset.card_le_card hCsub
  have hWcard : W.card = S.card - 9 := by
    have h := Finset.card_sdiff_add_card_eq_card hCsub
    change W.card + C.card = S.card at h; omega
  have hW_ih := hih W Finset.sdiff_subset (by omega)
  rw [hWcard] at hW_ih
  have hsplit := edgeCount_sdiff_split G hCsub
  change edgeCount G S = edgeCount G C + edgeCount G W + crossEdges G W C at hsplit
  let Ch9 : Finset (Fin 9) := Finset.univ.filter fun j : Fin 9 => G.Adj (v j) (v (j + 4))
  obtain ⟨hdegC, hedgeC⟩ := c9_deg_and_edgeCount G v hinj hmem hadj hno
  change ∀ a : Fin 9, degIn G C (v a) = 2 + (if a ∈ Ch9 then 1 else 0) + (if a + 5 ∈ Ch9 then 1 else 0) at hdegC
  change edgeCount G C = 9 + Ch9.card at hedgeC
  by_cases hCh0 : Ch9 = ∅
  · -- Subcase `ch = 0`: chordless `C_9`
    have hedgeC9 : edgeCount G C = 9 := by rw [hedgeC, hCh0]; simp
    have hdegC2 : ∀ a : Fin 9, degIn G C (v a) = 2 := fun a => by
      have h := hdegC a; rw [hCh0] at h; simpa using h
    have hdegW3 : ∀ x ∈ W, degIn G C x ≤ 3 := fun x hx =>
      (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hx).1
    have hcross_ub : crossEdges G W C ≤ 3 * W.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ x ∈ W, degIn G C x ≤ ∑ _x ∈ W, 3 := Finset.sum_le_sum hdegW3
        _ = 3 * W.card := by simp [mul_comm]
    have hcross_lb : 9 * (M14 S.card - M14 (S.card - 1) - 1) ≤ crossEdges G C W := by
      rw [crossEdges_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hterm : ∀ a : Fin 9, M14 S.card - M14 (S.card - 1) - 1 ≤ degIn G W (v a) := by
        intro a
        have h1 := hδ (v a) (hmem a)
        have hdegS : degIn G S (v a) = degIn G C (v a) + degIn G W (v a) := by
          rw [← Finset.union_sdiff_of_subset hCsub, degIn_union_disjoint G disjoint_sdiff]
        have h2 := hdegC2 a; omega
      calc 9 * (M14 S.card - M14 (S.card - 1) - 1)
            = ∑ _a : Fin 9, (M14 S.card - M14 (S.card - 1) - 1) := by simp
        _ ≤ ∑ a : Fin 9, degIn G W (v a) := Finset.sum_le_sum fun a _ => hterm a
    by_cases ht23 : S.card ≤ 23
    · set t := S.card
      rw [crossEdges_comm] at hcross_lb
      have hdec : ∀ n : Fin 24, 9 ≤ n.val →
          (9 + 3 * (n.val - 9) + M14 (n.val - 9) ≤ M14 n.val ∨
           3 * (n.val - 9) < 9 * (M14 n.val - M14 (n.val - 1) - 1)) := by decide
      rcases hdec ⟨t, by omega⟩ h9leS with hok | hdead
      · dsimp at hok; omega
      · dsimp at hdead; omega
    · -- `S.card ∈ {24, 25}`: unified `W_3 ⊔ W_low` and `M_ub = min 6 (5 + exc)` proof!
      have ht2425 : S.card = 24 ∨ S.card = 25 := by omega
      have hδ7 : 7 ≤ M14 S.card - M14 (S.card - 1) + 1 := by
        rcases ht2425 with h | h <;> rw [h] <;> decide
      let W3 : Finset V := W.filter (fun x => degIn G C x = 3)
      let Wlow : Finset V := W \ W3
      have hW3sub : W3 ⊆ W := Finset.filter_subset _ _
      have hWdisj : Disjoint W3 Wlow := disjoint_sdiff
      have hWun : W3 ∪ Wlow = W := Finset.union_sdiff_of_subset hW3sub
      have hWcards : W3.card + Wlow.card = W.card := by
        rw [← Finset.card_union_of_disjoint hWdisj, hWun]
      -- Each `x ∈ W3` belongs to a unique `Cl i` (`i : Fin 9`)
      let Cl : Fin 9 → Finset V := fun i =>
        W3.filter (fun x => G.Adj x (v i) ∧ G.Adj x (v (i + 1)) ∧ G.Adj x (v (i + 2)))
      have hCl_iff : ∀ x ∈ W3, ∀ i : Fin 9,
          x ∈ Cl i ↔ Finset.univ.filter (fun j : Fin 9 => G.Adj x (v j)) = {i, i + 1, i + 2} := by
        intro x hxW3 i
        have hdeg3 : degIn G C x = 3 := (Finset.mem_filter.mp hxW3).2
        rw [degIn_image_fin G v hinj x] at hdeg3
        have h3card : ({i, i + 1, i + 2} : Finset (Fin 9)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact (by decide : ∀ k : Fin 9, k + 1 ≠ k + 2) i
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(by decide : ∀ k : Fin 9, k ≠ k + 1) i, (by decide : ∀ k : Fin 9, k ≠ k + 2) i⟩
        constructor
        · intro hxCl
          obtain ⟨_, ha0, ha1, ha2⟩ := Finset.mem_filter.mp hxCl
          have hsub : ({i, i + 1, i + 2} : Finset (Fin 9)) ⊆
              Finset.univ.filter (fun j : Fin 9 => G.Adj x (v j)) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hj with rfl | rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        · intro heq
          have hm0 : i ∈ Finset.univ.filter (fun j : Fin 9 => G.Adj x (v j)) := by rw [heq]; simp
          have hm1 : i + 1 ∈ Finset.univ.filter (fun j : Fin 9 => G.Adj x (v j)) := by rw [heq]; simp
          have hm2 : i + 2 ∈ Finset.univ.filter (fun j : Fin 9 => G.Adj x (v j)) := by rw [heq]; simp
          exact Finset.mem_filter.mpr ⟨hxW3,
            (Finset.mem_filter.mp hm0).2, (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩
      have hCl_disj : ∀ i j : Fin 9, i ≠ j → Disjoint (Cl i) (Cl j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        have hxW3 : x ∈ W3 := (Finset.mem_filter.mp hxi).1
        have heq1 := (hCl_iff x hxW3 i).mp hxi
        have heq2 := (hCl_iff x hxW3 j).mp hxj
        have hset : ({i, i + 1, i + 2} : Finset (Fin 9)) = {j, j + 1, j + 2} := heq1.symm.trans heq2
        have hiff : ∀ x : Fin 9, (x = i ∨ x = i + 1 ∨ x = i + 2) ↔ (x = j ∨ x = j + 1 ∨ x = j + 2) := by
          intro x
          have hmem := congrArg (x ∈ ·) hset
          simpa only [Finset.mem_insert, Finset.mem_singleton] using iff_of_eq hmem
        have hdec : ∀ a b : Fin 9,
            (∀ x : Fin 9, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ (x = b ∨ x = b + 1 ∨ x = b + 2)) →
            a = b := by decide
        exact hij (hdec i j hiff)
      have hCl_cover : Finset.univ.biUnion Cl = W3 := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩; exact (Finset.mem_filter.mp hi).1
        · intro hxW3
          obtain ⟨hxW, hdeg3⟩ := Finset.mem_filter.mp hxW3
          obtain ⟨i, hi⟩ := (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hxW).2 hdeg3
          rw [fin9_cycShift_1 (by omega) i, fin9_cycShift_2 (by omega) i] at hi
          exact ⟨i, (hCl_iff x hxW3 i).mpr hi⟩
      have hW3_sum : W3.card = ∑ i : Fin 9, (Cl i).card := by
        rw [← hCl_cover, Finset.card_biUnion (fun i _ j _ hij => hCl_disj i j hij)]
      -- Define `s u = degIn G W3 (v u)` and relate to `Cl`
      let s : Fin 9 → ℕ := fun u => degIn G W3 (v u)
      have hs_eq : ∀ u : Fin 9, s u = (Cl (u + 7)).card + (Cl (u + 8)).card + (Cl u).card := by
        intro u
        have hfilt : W3.filter (G.Adj (v u)) = Cl (u + 7) ∪ Cl (u + 8) ∪ Cl u := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hxW3, hux⟩
            obtain ⟨i, hi⟩ := Finset.mem_biUnion.mp (hCl_cover.symm ▸ hxW3)
            have hi' := (hCl_iff x hxW3 i).mp hi.2
            have hu_mem : u ∈ ({i, i + 1, i + 2} : Finset (Fin 9)) := by
              rw [← hi']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
            rcases hu_mem with rfl | rfl | rfl
            · right; exact hi.2
            · left; right; rw [fin9_add1_add8 i]; exact hi.2
            · left; left; rw [fin9_add2_add7 i]; exact hi.2
          · rintro ((h | h) | h)
            · obtain ⟨hxW3, _, _, ha2⟩ := Finset.mem_filter.mp h
              rw [fin9_add7_add2 u] at ha2; exact ⟨hxW3, ha2.symm⟩
            · obtain ⟨hxW3, _, ha1, _⟩ := Finset.mem_filter.mp h
              rw [fin9_add8_add1 u] at ha1; exact ⟨hxW3, ha1.symm⟩
            · obtain ⟨hxW3, ha0, _, _⟩ := Finset.mem_filter.mp h
              exact ⟨hxW3, ha0.symm⟩
        unfold s degIn
        rw [hfilt, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
        · exact hCl_disj (u + 7) (u + 8) ((by decide : ∀ k : Fin 9, k + 7 ≠ k + 8) u)
        · exact Finset.disjoint_union_left.mpr
            ⟨hCl_disj (u + 7) u ((by decide : ∀ k : Fin 9, k + 7 ≠ k) u),
             hCl_disj (u + 8) u ((by decide : ∀ k : Fin 9, k + 8 ≠ k) u)⟩
      have hcoset : ∀ u : Fin 9, s u + s (u + 3) + s (u + 6) = W3.card := by
        intro u
        rw [hs_eq u, hs_eq (u + 3), hs_eq (u + 6), hW3_sum]
        exact fin9_coset_sum (fun i => (Cl i).card) u
      -- Degree accounting on `C`
      let dW : Fin 9 → ℕ := fun u => degIn G W (v u)
      have hdW_split : ∀ u : Fin 9, dW u = s u + degIn G Wlow (v u) := fun u => by
        dsimp only [dW, s]; rw [← hWun, degIn_union_disjoint G hWdisj]
      have hdW_ge5 : ∀ u : Fin 9, 5 ≤ dW u := by
        intro u
        have h1 := hδ (v u) (hmem u)
        have hdegS : degIn G S (v u) = degIn G C (v u) + dW u := by
          dsimp only [dW]
          rw [← Finset.union_sdiff_of_subset hCsub, degIn_union_disjoint G disjoint_sdiff]
        have h2 := hdegC2 u; omega
      have heCW_eq : crossEdges G C W = ∑ u : Fin 9, dW u := by
        rw [crossEdges_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have heCW_ge45 : 45 ≤ crossEdges G C W := by
        rw [heCW_eq]
        calc 45 = ∑ _u : Fin 9, 5 := by simp
          _ ≤ ∑ u : Fin 9, dW u := Finset.sum_le_sum fun u _ => hdW_ge5 u
      have heCW_ub : crossEdges G C W ≤ 3 * W3.card + 2 * Wlow.card := by
        rw [crossEdges_comm, crossEdges_eq_sum_deg, ← hWun, Finset.sum_union hWdisj]
        have h1 : ∑ x ∈ W3, degIn G C x = 3 * W3.card := by
          calc ∑ x ∈ W3, degIn G C x = ∑ _x ∈ W3, 3 :=
                Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
            _ = 3 * W3.card := by simp [mul_comm]
        have h2 : ∑ x ∈ Wlow, degIn G C x ≤ 2 * Wlow.card := by
          calc ∑ x ∈ Wlow, degIn G C x ≤ ∑ _x ∈ Wlow, 2 := Finset.sum_le_sum fun x hx => by
                obtain ⟨hxW, hxnot3⟩ := Finset.mem_sdiff.mp hx
                have hle3 := hdegW3 x hxW
                have hne3 : degIn G C x ≠ 3 := fun heq => hxnot3 (Finset.mem_filter.mpr ⟨hxW, heq⟩)
                omega
            _ = 2 * Wlow.card := by simp [mul_comm]
        omega
      let exc := crossEdges G C W - 45
      have hexc_sum : ∑ u : Fin 9, (dW u - 5) = exc := by
        have hadd : ∑ u : Fin 9, (dW u - 5) + 45 = ∑ u : Fin 9, dW u := by
          have h45 : ∑ _u : Fin 9, (5 : ℕ) = 45 := by simp
          rw [← h45, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdW_ge5 u)
        omega
      have hs_exc_sum : ∑ u : Fin 9, (s u - 5) ≤ exc := by
        rw [← hexc_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have := hdW_split u; omega
      let M_ub := min 6 (5 + exc)
      have hs_le_M : ∀ u : Fin 9, s u ≤ M_ub := by
        intro u
        have hle1 : s u ≤ 5 + exc := by
          have h1 : dW u - 5 ≤ ∑ v0 : Fin 9, (dW v0 - 5) :=
            Finset.single_le_sum (f := fun v0 => dW v0 - 5) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          have h2 := hdW_split u; omega
        have hle6 : s u ≤ 6 := by
          by_cases hexc1 : exc ≤ 1
          · omega
          · -- `exc ≥ 2`: forces `W.card = 16` (`t = 25`) and `Wlow.card ∈ {0, 1}`!
            have hw16 : W.card = 16 := by omega
            have hwlow1 : Wlow.card ≤ 1 := by omega
            by_cases hw0 : Wlow.card = 0
            · have hWlow_empty : Wlow = ∅ := Finset.card_eq_zero.mp hw0
              have hs5 : ∀ a : Fin 9, 5 ≤ s a := fun a => by
                have := hdW_split a
                have h0 : degIn G Wlow (v a) = 0 := by rw [hWlow_empty]; simp [degIn]
                have := hdW_ge5 a; omega
              have hc := hcoset u
              have h3 := hs5 (u + 3); have h6 := hs5 (u + 6)
              omega
            · have hw1 : Wlow.card = 1 := by omega
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hw1
              have hyW : y ∈ W := by
                have : y ∈ Wlow := hy_eq ▸ Finset.mem_singleton_self y
                exact (Finset.mem_sdiff.mp this).1
              obtain ⟨hyS, hynotC⟩ := Finset.mem_sdiff.mp hyW
              have hyne : ∀ k : Fin 9, y ≠ v k := fun k h =>
                hynotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
              -- `y` cannot be adjacent to both `v (u + 3)` and `v (u + 6)` since `cycDist (u+3) (u+6) = 3`!
              have hnot_both : ¬ (G.Adj y (v (u + 3)) ∧ G.Adj y (v (u + 6))) := by
                rintro ⟨ha3, ha6⟩
                have hd2 := ext_cycDist_le_two (by omega) v hinj hmem hadj hno hyS hyne ha3 ha6
                have hd3 : cycDist (u + 3) (u + 6) = 3 := fin9_add3_dist6 u
                omega
              have hlow_sum : degIn G Wlow (v (u + 3)) + degIn G Wlow (v (u + 6)) ≤ 1 := by
                rw [hy_eq]
                unfold degIn
                by_cases h3 : G.Adj (v (u + 3)) y
                · have h6 : ¬ G.Adj (v (u + 6)) y := fun h => hnot_both ⟨h3.symm, h.symm⟩
                  simp [Finset.filter_singleton, h3, h6]
                · by_cases h6 : G.Adj (v (u + 6)) y <;> simp [Finset.filter_singleton, h3, h6]
              have hc := hcoset u
              have h3 := hdW_split (u + 3); have g3 := hdW_ge5 (u + 3)
              have h6 := hdW_split (u + 6); have g6 := hdW_ge5 (u + 6)
              omega
        exact le_min hle6 hle1
      -- Bound `2 * edgeCount G W3 ≤ 4 * W3.card + M_ub * exc`
      have hedgeW3 : 2 * edgeCount G W3 ≤ 4 * W3.card + M_ub * exc := by
        have hsum_bi : ∑ x ∈ W3, degIn G W3 x = ∑ i : Fin 9, ∑ x ∈ Cl i, degIn G W3 x :=
          (congrArg (fun T => ∑ x ∈ T, degIn G W3 x) hCl_cover.symm).trans
            (Finset.sum_biUnion (fun i _ j _ hij => hCl_disj i j hij))
        rw [two_mul_edgeCount, orderedEdgesIn_eq_sum_deg, hsum_bi]
        have hstep1 : ∀ i : Fin 9, ∑ x ∈ Cl i, degIn G W3 x ≤ (Cl i).card * (s (i + 1) - 1) := by
          intro i
          calc ∑ x ∈ Cl i, degIn G W3 x
              ≤ ∑ _x ∈ Cl i, (s (i + 1) - 1) := Finset.sum_le_sum fun x hx => by
                have hxW3 : x ∈ W3 := (Finset.mem_filter.mp hx).1
                have hxW : x ∈ W := (Finset.mem_filter.mp hxW3).1
                obtain ⟨hxS, hxnotC⟩ := Finset.mem_sdiff.mp hxW
                have hxne : ∀ k : Fin 9, x ≠ v k := fun k h =>
                  hxnotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                obtain ⟨_, hx0, hx1, hx2⟩ := Finset.mem_filter.mp hx
                have hsub : W3.filter (G.Adj x) ⊆ (Cl (i + 8) ∪ Cl i ∪ Cl (i + 1)).erase x := by
                  intro z hz
                  obtain ⟨hzW3, hxz⟩ := Finset.mem_filter.mp hz
                  refine Finset.mem_erase.mpr ⟨hxz.ne', ?_⟩
                  obtain ⟨j, hj⟩ := Finset.mem_biUnion.mp (hCl_cover.symm ▸ hzW3)
                  obtain ⟨_, hz0, hz1, hz2⟩ := Finset.mem_filter.mp hj.2
                  have hzW : z ∈ W := (Finset.mem_filter.mp hzW3).1
                  obtain ⟨hzS, hznotC⟩ := Finset.mem_sdiff.mp hzW
                  have hzne : ∀ k : Fin 9, z ≠ v k := fun k h =>
                    hznotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                  rcases c9_adj_W3_W3_shift v hinj hmem hadj1 h8 hxS hzS hxne hzne hxz
                    hx0 hx1 hx2 hz0 hz1 hz2 with rfl | rfl | rfl
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj.2)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hj.2)
                  · exact Finset.mem_union_right _ hj.2
                have hx_in : x ∈ Cl (i + 8) ∪ Cl i ∪ Cl (i + 1) :=
                  Finset.mem_union_left _ (Finset.mem_union_right _ hx)
                have hcard_u : (Cl (i + 8) ∪ Cl i ∪ Cl (i + 1)).card = s (i + 1) := by
                  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hs_eq (i + 1)]
                  · rw [fin9_add1_add7 i, fin9_add1_add8 i]
                  · exact hCl_disj (i + 8) i ((by decide : ∀ k : Fin 9, k + 8 ≠ k) i)
                  · exact Finset.disjoint_union_left.mpr
                      ⟨hCl_disj (i + 8) (i + 1) ((by decide : ∀ k : Fin 9, k + 8 ≠ k + 1) i),
                       hCl_disj i (i + 1) ((by decide : ∀ k : Fin 9, k ≠ k + 1) i)⟩
                calc degIn G W3 x ≤ ((Cl (i + 8) ∪ Cl i ∪ Cl (i + 1)).erase x).card :=
                      Finset.card_le_card hsub
                  _ = s (i + 1) - 1 := by rw [Finset.card_erase_of_mem hx_in, hcard_u]
            _ = (Cl i).card * (s (i + 1) - 1) := by simp
        have hstep2 : ∀ i : Fin 9,
            (Cl i).card * (s (i + 1) - 1) ≤ 4 * (Cl i).card + M_ub * (s (i + 1) - 5) := by
          intro i
          have hci_le : (Cl i).card ≤ s (i + 1) := by
            rw [hs_eq (i + 1), fin9_add1_add8 i]; omega
          have hsM := hs_le_M (i + 1)
          by_cases h5 : s (i + 1) ≤ 5
          · have h1 : s (i + 1) - 1 ≤ 4 := by omega
            calc (Cl i).card * (s (i + 1) - 1) ≤ (Cl i).card * 4 := Nat.mul_le_mul_left _ h1
              _ ≤ 4 * (Cl i).card + M_ub * (s (i + 1) - 5) := by omega
          · have h1 : s (i + 1) - 1 = 4 + (s (i + 1) - 5) := by omega
            rw [h1, Nat.mul_add]
            have h2 : (Cl i).card * (s (i + 1) - 5) ≤ M_ub * (s (i + 1) - 5) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
        calc ∑ i : Fin 9, ∑ x ∈ Cl i, degIn G W3 x
            ≤ ∑ i : Fin 9, (Cl i).card * (s (i + 1) - 1) :=
              Finset.sum_le_sum fun i _ => hstep1 i
          _ ≤ ∑ i : Fin 9, (4 * (Cl i).card + M_ub * (s (i + 1) - 5)) :=
              Finset.sum_le_sum fun i _ => hstep2 i
          _ = 4 * ∑ i : Fin 9, (Cl i).card + M_ub * ∑ i : Fin 9, (s (i + 1) - 5) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 4 * W3.card + M_ub * ∑ u : Fin 9, (s u - 5) := by
              rw [← hW3_sum]
              apply congrArg (fun x => 4 * W3.card + M_ub * x)
              exact Finset.sum_bij (fun i _ => i + 1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => add_right_cancel h)
                (fun u _ => ⟨u + 8, Finset.mem_univ _, fin9_add8_add1 u⟩)
                (fun _ _ => rfl)
          _ ≤ 4 * W3.card + M_ub * exc :=
              Nat.add_le_add_left (Nat.mul_le_mul_left M_ub hs_exc_sum) _
      -- Bound `crossEdges G Wlow W3 ≤ Wlow.card * M_ub` via `c9_single_mask_of_W3_nbrs`
      have hcross_low : crossEdges G Wlow W3 ≤ Wlow.card * M_ub := by
        rw [crossEdges_eq_sum_deg]
        calc ∑ y ∈ Wlow, degIn G W3 y
            ≤ ∑ _y ∈ Wlow, M_ub := Finset.sum_le_sum fun y hy => by
              by_cases hne : (W3.filter (G.Adj y)).Nonempty
              · obtain ⟨x, hx⟩ := hne
                obtain ⟨hxW3, hyx⟩ := Finset.mem_filter.mp hx
                obtain ⟨i, hi⟩ := Finset.mem_biUnion.mp (hCl_cover.symm ▸ hxW3)
                obtain ⟨_, hx0, hx1, hx2⟩ := Finset.mem_filter.mp hi.2
                have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
                have hxW : x ∈ W := (Finset.mem_filter.mp hxW3).1
                obtain ⟨hyS, hynotC⟩ := Finset.mem_sdiff.mp hyW
                obtain ⟨hxS, hxnotC⟩ := Finset.mem_sdiff.mp hxW
                have hyne : ∀ k : Fin 9, y ≠ v k := fun k h =>
                  hynotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                have hxne : ∀ k : Fin 9, x ≠ v k := fun k h =>
                  hxnotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                have hsub : W3.filter (G.Adj y) ⊆ Cl i := by
                  intro z hz
                  obtain ⟨hzW3, hyz⟩ := Finset.mem_filter.mp hz
                  by_cases hxz : x = z
                  · exact hxz ▸ hi.2
                  · obtain ⟨j, hj⟩ := Finset.mem_biUnion.mp (hCl_cover.symm ▸ hzW3)
                    obtain ⟨_, hz0, hz1, hz2⟩ := Finset.mem_filter.mp hj.2
                    have hzW : z ∈ W := (Finset.mem_filter.mp hzW3).1
                    obtain ⟨hzS, hznotC⟩ := Finset.mem_sdiff.mp hzW
                    have hzne : ∀ k : Fin 9, z ≠ v k := fun k h =>
                      hznotC (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
                    have hij := c9_single_mask_of_W3_nbrs v hinj hmem hadj1 h7 h8
                      hyS hxS hzS hyne hxne hzne hyx hyz hxz hx0 hx1 hx2 hz0 hz1 hz2
                    exact hij ▸ hj.2
                have hci_le : (Cl i).card ≤ s i := by
                  rw [hs_eq i]; omega
                calc degIn G W3 y ≤ (Cl i).card := Finset.card_le_card hsub
                  _ ≤ s i := hci_le
                  _ ≤ M_ub := hs_le_M i
              · have h0 : W3.filter (G.Adj y) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
                have hd0 : degIn G W3 y = 0 := by unfold degIn; rw [h0]; rfl
                rw [hd0]
                exact Nat.zero_le _
          _ = Wlow.card * M_ub := by simp
      have hedgeWlow := edgeCount_le_choose2 G Wlow
      have hWsplit : edgeCount G W = edgeCount G W3 + edgeCount G Wlow + crossEdges G Wlow W3 := by
        rw [← hWun, edgeCount_union_disjoint G hWdisj, crossEdges_comm G W3 Wlow]
      rw [crossEdges_comm G W C] at hsplit
      rcases ht2425 with ht24 | ht25
      · -- `S.card = 24`: `W.card = 15`, `Wlow.card = 0`, `exc = 0`, `M_ub = 5` -> `≤ 84 ≤ 93`
        rw [ht24] at hWcard ⊢
        have hw0 : Wlow.card = 0 := by omega
        have hexc0 : exc = 0 := by omega
        have hM5 : M_ub = 5 := by dsimp [M_ub]; omega
        rw [hexc0, hM5] at hedgeW3
        rw [hw0, hM5] at hcross_low
        rw [hw0] at hedgeWlow
        have : M14 24 = 93 := rfl
        omega
      · -- `S.card = 25`: `W.card = 16`, `Wlow.card ∈ {0, 1, 2, 3}` -> `≤ 99`!
        rw [ht25] at hWcard ⊢
        have : M14 25 = 99 := rfl
        have hwlow3 : Wlow.card ≤ 3 := by omega
        have hexc3 : exc ≤ 3 - Wlow.card := by omega
        have hM_eq : M_ub = min 6 (5 + exc) := rfl
        set wl := Wlow.card
        interval_cases wl
        · have hM6 : M_ub ≤ 6 := min_le_left _ _
          have : M_ub * exc ≤ 6 * exc := Nat.mul_le_mul_right _ hM6
          omega
        · have hM_cases : (exc = 0 ∧ M_ub = 5) ∨ (exc = 1 ∧ M_ub = 6) ∨ (exc = 2 ∧ M_ub = 6) := by
            omega
          rcases hM_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [h1, h2] at hedgeW3; rw [h2] at hcross_low; omega)
        · have hM_cases : (exc = 0 ∧ M_ub = 5) ∨ (exc = 1 ∧ M_ub = 6) := by omega
          rcases hM_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [h1, h2] at hedgeW3; rw [h2] at hcross_low; omega)
        · have h1 : exc = 0 := by omega
          have h2 : M_ub = 5 := by omega
          rw [h1, h2] at hedgeW3
          rw [h2] at hcross_low
          omega
  · -- Subcase `ch ≥ 1`: rotate `v` so `0 ∈ Ch'`, then split on `4 ∈ Ch' ∨ 5 ∈ Ch'` vs `{0}, {0,1}, {0,8}`!
    obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hCh0
    let v' : Fin 9 → V := fun k => v (r0 + k)
    have hv'_inj : Function.Injective v' := hinj.comp (add_right_injective r0)
    have hv'_mem : ∀ k, v' k ∈ S := fun k => hmem _
    have hv'_adj1 : ∀ k : Fin 9, G.Adj (v' k) (v' (k + 1)) := fun k => by
      dsimp only [v']; rw [← add_assoc]; exact hadj1 (r0 + k)
    have hv'_adj_step : ∀ k : Fin 9, G.Adj (v' k) (v' (stepFin k)) := fun k => by
      rw [fin9_step_eq k]; exact hv'_adj1 k
    have hv'_img : Finset.univ.image v' = C := by
      ext y
      simp only [C, Finset.mem_image, Finset.mem_univ, true_and, v']
      exact ⟨fun ⟨k, hk⟩ => ⟨r0 + k, hk⟩, fun ⟨k, hk⟩ => ⟨k - r0, by simpa [add_sub_cancel] using hk⟩⟩
    let Ch' : Finset (Fin 9) := Finset.univ.filter fun j : Fin 9 => G.Adj (v' j) (v' (j + 4))
    obtain ⟨hdegC', hedgeC'⟩ := c9_deg_and_edgeCount G v' hv'_inj hv'_mem hv'_adj_step hno
    rw [hv'_img] at hdegC' hedgeC'
    change ∀ a : Fin 9, degIn G C (v' a) =
      2 + (if a ∈ Ch' then 1 else 0) + (if a + 5 ∈ Ch' then 1 else 0) at hdegC'
    change edgeCount G C = 9 + Ch'.card at hedgeC'
    have h0Ch : (0 : Fin 9) ∈ Ch' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [v']; simpa using (Finset.mem_filter.mp hr0).2
    have hforb' : ∀ r ∈ Ch', ∀ d : Fin 9, (d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 7) → r + d ∉ Ch' := by
      intro r hr d hd hbad
      exact c9_step4_pair_forbidden v' hv'_inj hv'_mem hv'_adj1 h7 h8
        (Finset.mem_filter.mp hr).2 hd (Finset.mem_filter.mp hbad).2
    have hCh'_sub5 : Ch' ⊆ {0, 1, 4, 5, 8} := by
      intro j hj
      fin_cases j
      · simp
      · simp
      · exact absurd hj (by simpa using hforb' 0 h0Ch 2 (Or.inl rfl))
      · exact absurd hj (by simpa using hforb' 0 h0Ch 3 (Or.inr (Or.inl rfl)))
      · simp
      · simp
      · exact absurd hj (by simpa using hforb' 0 h0Ch 6 (Or.inr (Or.inr (Or.inl rfl))))
      · exact absurd hj (by simpa using hforb' 0 h0Ch 7 (Or.inr (Or.inr (Or.inr rfl))))
      · simp
    have hnot18 : ¬ ((1 : Fin 9) ∈ Ch' ∧ (8 : Fin 9) ∈ Ch') := by
      rintro ⟨h1, h8'⟩
      exact hforb' 1 h1 7 (Or.inr (Or.inr (Or.inr rfl))) (by simpa using h8')
    have hnot14 : ¬ ((1 : Fin 9) ∈ Ch' ∧ (4 : Fin 9) ∈ Ch') := by
      rintro ⟨h1, h4⟩
      exact hforb' 1 h1 3 (Or.inr (Or.inl rfl)) (by simpa using h4)
    have hnot58 : ¬ ((5 : Fin 9) ∈ Ch' ∧ (8 : Fin 9) ∈ Ch') := by
      rintro ⟨h5, h8'⟩
      exact hforb' 5 h5 3 (Or.inr (Or.inl rfl)) (by simpa using h8')
    have hCh'_le3 : Ch'.card ≤ 3 := by
      by_cases h1 : (1 : Fin 9) ∈ Ch'
      · have hsub : Ch' ⊆ {0, 1, 5} := by
          intro j hj
          have := hCh'_sub5 hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd ⟨h1, hj⟩ hnot14
          · exact Or.inr (Or.inr rfl)
          · exact absurd ⟨h1, hj⟩ hnot18
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases h8' : (8 : Fin 9) ∈ Ch'
        · have hsub : Ch' ⊆ {0, 4, 8} := by
            intro j hj
            have := hCh'_sub5 hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hj h1
            · exact Or.inr (Or.inl rfl)
            · exact absurd ⟨hj, h8'⟩ hnot58
            · exact Or.inr (Or.inr rfl)
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : Ch' ⊆ {0, 4, 5} := by
            intro j hj
            have := hCh'_sub5 hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hj h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hj h8'
          exact (Finset.card_le_card hsub).trans (by simp)
    -- Helper: for any `x ∈ W` with `degIn G C x = 3`, its triple start `i` satisfies `∀ r ∈ Ch', i ∈ {r, r+1, r+2}`
    have hm3_loc : ∀ x ∈ W, degIn G C x = 3 → ∃ i : Fin 9,
        (Finset.univ.filter (fun j : Fin 9 => G.Adj x (v' j)) = {i, i + 1, i + 2}) ∧
        ∀ r ∈ Ch', i = r ∨ i = r + 1 ∨ i = r + 2 := by
      intro x hxW hdeg3
      have hxW' : x ∈ S \ Finset.univ.image v' := by rwa [hv'_img]
      obtain ⟨_, h3eq⟩ := ext_degIn_C_le_3 (by omega) v' hv'_inj hv'_mem hv'_adj_step hno hxW'
      rw [hv'_img] at h3eq
      obtain ⟨i, hi⟩ := h3eq hdeg3
      rw [fin9_cycShift_1 (by omega) i, fin9_cycShift_2 (by omega) i] at hi
      refine ⟨i, hi, fun r hr => ?_⟩
      have hmem_f : ∀ k : Fin 9, k ∈ ({i, i + 1, i + 2} : Finset (Fin 9)) → G.Adj x (v' k) := fun k hk => by
        rw [← hi] at hk; exact (Finset.mem_filter.mp hk).2
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxW').1
      have hxne : ∀ k : Fin 9, x ≠ v' k := fun k h =>
        (Finset.mem_sdiff.mp hxW').2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
      exact c9_chord_kills_m3 v' hv'_inj hv'_mem hv'_adj1 h7 (Finset.mem_filter.mp hr).2
        hxS hxne (hmem_f i (by simp)) (hmem_f (i + 1) (by simp)) (hmem_f (i + 2) (by simp))
    by_cases h45 : (4 : Fin 9) ∈ Ch' ∨ (5 : Fin 9) ∈ Ch'
    · -- No `x ∈ W` can have `degIn G C x = 3`!
      have hdegW2 : ∀ x ∈ W, degIn G C x ≤ 2 := by
        intro x hxW
        have hle3 := (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hxW).1
        change degIn G C x ≤ 3 at hle3
        by_contra hgt2
        obtain ⟨i, _, hi⟩ := hm3_loc x hxW (by omega)
        have h0 := hi 0 h0Ch
        rcases h45 with h4 | h5
        · have h4' := hi 4 h4
          have hdec : ∀ k : Fin 9, (k = 0 ∨ k = 0 + 1 ∨ k = 0 + 2) →
              (k = 4 ∨ k = 4 + 1 ∨ k = 4 + 2) → False := by decide
          exact hdec i h0 h4'
        · have h5' := hi 5 h5
          have hdec : ∀ k : Fin 9, (k = 0 ∨ k = 0 + 1 ∨ k = 0 + 2) →
              (k = 5 ∨ k = 5 + 1 ∨ k = 5 + 2) → False := by decide
          exact hdec i h0 h5'
      have hcross_ub : crossEdges G W C ≤ 2 * W.card := by
        rw [crossEdges_eq_sum_deg]
        calc ∑ x ∈ W, degIn G C x ≤ ∑ _x ∈ W, 2 := Finset.sum_le_sum hdegW2
          _ = 2 * W.card := by simp [mul_comm]
      set t := S.card
      have har : 12 + 2 * (t - 9) + M14 (t - 9) ≤ M14 t := by
        interval_cases t <;> decide
      omega
    · -- `4 ∉ Ch' ∧ 5 ∉ Ch'`, so `Ch' ∈ {{0}, {0, 1}, {0, 8}}`!
      push Not at h45
      -- Helper for untouched set `U : Finset (Fin 9)`
      have huntouched : ∀ (U : Finset (Fin 9)),
          (∀ x ∈ W, degIn G C x = 3 → ∀ u ∈ U, ¬ G.Adj x (v' u)) →
          U.card * (M14 S.card - M14 (S.card - 1) + 1) ≤
            (∑ u ∈ U, degIn G C (v' u)) + 2 * (W.filter (fun x => degIn G C x ≤ 2)).card ∧
          crossEdges G W C ≤ 3 * W.card - (W.filter (fun x => degIn G C x ≤ 2)).card := by
        intro U hU
        let Wlow := W.filter (fun x => degIn G C x ≤ 2)
        let W3 := W \ Wlow
        have hWdisj : Disjoint Wlow W3 := disjoint_sdiff
        have hWun : Wlow ∪ W3 = W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
        have hW3_eq3 : ∀ x ∈ W3, degIn G C x = 3 := by
          intro x hx
          obtain ⟨hxW, hxnot⟩ := Finset.mem_sdiff.mp hx
          have hle3 := (ext_degIn_C_le_3 (by omega) v hinj hmem hadj hno hxW).1
          change degIn G C x ≤ 3 at hle3
          have hgt2 : ¬ degIn G C x ≤ 2 := fun h => hxnot (Finset.mem_filter.mpr ⟨hxW, h⟩)
          omega
        let UV := U.image v'
        have hUVsub : UV ⊆ C := by
          rw [← hv'_img]; exact Finset.image_subset_image (Finset.subset_univ U)
        have hcross_U_W : crossEdges G UV W = crossEdges G UV Wlow := by
          rw [← hWun, crossEdges_union_right G hWdisj]
          have h0 : crossEdges G UV W3 = 0 := crossEdges_eq_zero G fun a ha x hx => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            exact fun had => hU x (Finset.mem_sdiff.mp hx).1 (hW3_eq3 x hx) u hu had.symm
          omega
        have hcross_U_ub : crossEdges G UV Wlow ≤ 2 * Wlow.card := by
          rw [crossEdges_comm, crossEdges_eq_sum_deg]
          calc ∑ x ∈ Wlow, degIn G UV x
              ≤ ∑ x ∈ Wlow, degIn G C x := Finset.sum_le_sum fun x _ => degIn_mono G hUVsub x
            _ ≤ ∑ _x ∈ Wlow, 2 := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
            _ = 2 * Wlow.card := by simp [mul_comm]
        have hcross_U_lb : U.card * (M14 S.card - M14 (S.card - 1) + 1) ≤
            (∑ u ∈ U, degIn G C (v' u)) + crossEdges G UV W := by
          rw [crossEdges_eq_sum_deg, Finset.sum_image (fun _ _ _ _ h => hv'_inj h),
            ← Finset.sum_add_distrib]
          calc U.card * (M14 S.card - M14 (S.card - 1) + 1)
                = ∑ _u ∈ U, (M14 S.card - M14 (S.card - 1) + 1) := by simp
            _ ≤ ∑ u ∈ U, degIn G S (v' u) := Finset.sum_le_sum fun u _ => hδ (v' u) (hv'_mem u)
            _ = ∑ u ∈ U, (degIn G C (v' u) + degIn G W (v' u)) :=
                Finset.sum_congr rfl fun u _ => by
                  rw [← Finset.union_sdiff_of_subset hCsub, degIn_union_disjoint G disjoint_sdiff]
        have hcross_W_ub : crossEdges G W C ≤ 3 * W.card - Wlow.card := by
          have hsumW : ∑ x ∈ W, degIn G C x = ∑ x ∈ Wlow, degIn G C x + ∑ x ∈ W3, degIn G C x :=
            (congrArg (fun T => ∑ x ∈ T, degIn G C x) hWun.symm).trans (Finset.sum_union hWdisj)
          rw [crossEdges_eq_sum_deg, hsumW]
          have h1 : ∑ x ∈ Wlow, degIn G C x ≤ 2 * Wlow.card := by
            calc ∑ x ∈ Wlow, degIn G C x ≤ ∑ _x ∈ Wlow, 2 :=
                  Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
              _ = 2 * Wlow.card := by simp [mul_comm]
          have h2 : ∑ x ∈ W3, degIn G C x = 3 * W3.card := by
            calc ∑ x ∈ W3, degIn G C x = ∑ _x ∈ W3, 3 := Finset.sum_congr rfl hW3_eq3
              _ = 3 * W3.card := by simp [mul_comm]
          have hcards : Wlow.card + W3.card = W.card := by
            rw [← Finset.card_union_of_disjoint hWdisj, hWun]
          omega
        exact ⟨by change U.card * (M14 S.card - M14 (S.card - 1) + 1) ≤
            (∑ u ∈ U, degIn G C (v' u)) + 2 * Wlow.card; omega, hcross_W_ub⟩
      have hWlow_le : (W.filter (fun x => degIn G C x ≤ 2)).card ≤ W.card :=
        Finset.card_filter_le _ _
      by_cases h1 : (1 : Fin 9) ∈ Ch'
      · have hCh'_eq : Ch' = {0, 1} := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hj
            have := hCh'_sub5 hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hj h45.1
            · exact absurd hj h45.2
            · exact absurd ⟨h1, hj⟩ hnot18
          · rintro (rfl | rfl); exact h0Ch; exact h1
        have hedge11 : edgeCount G C = 11 := by rw [hedgeC', hCh'_eq]; simp
        let U : Finset (Fin 9) := {0, 5, 6, 7, 8}
        have hU : ∀ x ∈ W, degIn G C x = 3 → ∀ u ∈ U, ¬ G.Adj x (v' u) := by
          intro x hxW hdeg3 u hu hxu
          obtain ⟨i, hi_set, hi_ch⟩ := hm3_loc x hxW hdeg3
          have hi0 := hi_ch 0 h0Ch
          have hi1 := hi_ch 1 h1
          have hu_in : u ∈ ({i, i + 1, i + 2} : Finset (Fin 9)) := by
            rw [← hi_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
          have hi12 : i = 1 ∨ i = 2 := by
            have hdec : ∀ k : Fin 9, (k = 0 ∨ k = 0 + 1 ∨ k = 0 + 2) →
                (k = 1 ∨ k = 1 + 1 ∨ k = 1 + 2) → k = 1 ∨ k = 2 := by decide
            exact hdec i hi0 hi1
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hu_in
          rcases hi12 with rfl | rfl <;>
            (rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp at hu_in)
        obtain ⟨hb1, hb2⟩ := huntouched U hU
        have hUcard : U.card = 5 := by simp [U]
        have hUsum : ∑ u ∈ U, degIn G C (v' u) = 12 := by
          have hrew : ∑ u ∈ U, degIn G C (v' u) =
              ∑ u ∈ U, (2 + (if u ∈ Ch' then 1 else 0) + (if u + 5 ∈ Ch' then 1 else 0)) :=
            Finset.sum_congr rfl fun u _ => hdegC' u
          rw [hrew, hCh'_eq]; simp [U]
        rw [hUcard, hUsum] at hb1
        have har := c9_ch2_arith S.card (W.filter (fun x => degIn G C x ≤ 2)).card
          h9leS hcard (by omega) hb1
        omega
      · by_cases h8' : (8 : Fin 9) ∈ Ch'
        · have hCh'_eq : Ch' = {0, 8} := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hj
              have := hCh'_sub5 hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hj h1
              · exact absurd hj h45.1
              · exact absurd hj h45.2
              · exact Or.inr rfl
            · rintro (rfl | rfl); exact h0Ch; exact h8'
          have hedge11 : edgeCount G C = 11 := by rw [hedgeC', hCh'_eq]; simp
          let U : Finset (Fin 9) := {4, 5, 6, 7, 8}
          have hU : ∀ x ∈ W, degIn G C x = 3 → ∀ u ∈ U, ¬ G.Adj x (v' u) := by
            intro x hxW hdeg3 u hu hxu
            obtain ⟨i, hi_set, hi_ch⟩ := hm3_loc x hxW hdeg3
            have hi0 := hi_ch 0 h0Ch
            have hi8 := hi_ch 8 h8'
            have hu_in : u ∈ ({i, i + 1, i + 2} : Finset (Fin 9)) := by
              rw [← hi_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
            have hi01 : i = 0 ∨ i = 1 := by
              have hdec : ∀ k : Fin 9, (k = 0 ∨ k = 0 + 1 ∨ k = 0 + 2) →
                  (k = 8 ∨ k = 8 + 1 ∨ k = 8 + 2) → k = 0 ∨ k = 1 := by decide
              exact hdec i hi0 hi8
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hu_in
            rcases hi01 with rfl | rfl <;>
              (rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp at hu_in)
          obtain ⟨hb1, hb2⟩ := huntouched U hU
          have hUcard : U.card = 5 := by simp [U]
          have hUsum : ∑ u ∈ U, degIn G C (v' u) = 12 := by
            have hrew : ∑ u ∈ U, degIn G C (v' u) =
                ∑ u ∈ U, (2 + (if u ∈ Ch' then 1 else 0) + (if u + 5 ∈ Ch' then 1 else 0)) :=
              Finset.sum_congr rfl fun u _ => hdegC' u
            rw [hrew, hCh'_eq]; simp [U]
          rw [hUcard, hUsum] at hb1
          have har := c9_ch2_arith S.card (W.filter (fun x => degIn G C x ≤ 2)).card
            h9leS hcard (by omega) hb1
          omega
        · have hCh'_eq : Ch' = {0} := by
            ext j
            simp only [Finset.mem_singleton]
            constructor
            · intro hj
              have := hCh'_sub5 hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl | rfl
              · rfl
              · exact absurd hj h1
              · exact absurd hj h45.1
              · exact absurd hj h45.2
              · exact absurd hj h8'
            · rintro rfl; exact h0Ch
          have hedge10 : edgeCount G C = 10 := by rw [hedgeC', hCh'_eq]; simp
          let U : Finset (Fin 9) := {5, 6, 7, 8}
          have hU : ∀ x ∈ W, degIn G C x = 3 → ∀ u ∈ U, ¬ G.Adj x (v' u) := by
            intro x hxW hdeg3 u hu hxu
            obtain ⟨i, hi_set, hi_ch⟩ := hm3_loc x hxW hdeg3
            have hi0 := hi_ch 0 h0Ch
            have hu_in : u ∈ ({i, i + 1, i + 2} : Finset (Fin 9)) := by
              rw [← hi_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hu_in
            rcases hi0 with rfl | rfl | rfl <;>
              (rcases hu with rfl | rfl | rfl | rfl <;> simp at hu_in)
          obtain ⟨hb1, hb2⟩ := huntouched U hU
          have hUcard : U.card = 4 := by simp [U]
          have hUsum : ∑ u ∈ U, degIn G C (v' u) = 8 := by
            have hrew : ∑ u ∈ U, degIn G C (v' u) =
                ∑ u ∈ U, (2 + (if u ∈ Ch' then 1 else 0) + (if u + 5 ∈ Ch' then 1 else 0)) :=
              Finset.sum_congr rfl fun u _ => hdegC' u
            rw [hrew, hCh'_eq]; simp [U]
          rw [hUcard, hUsum] at hb1
          have har := c9_ch1_arith S.card (W.filter (fun x => degIn G C x ≤ 2)).card
            h9leS hcard (by omega) hb1
          omega

end C7C8FreeM14

/-! ## Section 6: Main `{C_7, C_8}`-Free Edge Bound up to `25` Vertices -/

theorem c7_c8_free_le_M14 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hcard : S.card ≤ 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (h8 : ¬ (cycleGraph 8 ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ M14 S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← hn]
    by_cases h6 : S.card ≤ 6
    · have h1 := edgeCount_le_choose2 G S
      have h2 := M14_base S.card h6
      omega
    have h7S : 7 ≤ S.card := by omega
    have hsub_ih : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card := by
      intro T hTS hTlt
      refine ih T.card (by omega) T (by omega) ?_ ?_ rfl
      · rintro ⟨φ⟩
        refine h7 ⟨⟨⟨fun i => ⟨(φ i).1, hTS (φ i).2⟩, fun h => φ.toHom.map_rel h⟩, ?_⟩⟩
        intro a b heq
        exact φ.injective (Subtype.ext (congrArg (fun x : (S : Set V) => x.1) heq))
      · rintro ⟨φ⟩
        refine h8 ⟨⟨⟨fun i => ⟨(φ i).1, hTS (φ i).2⟩, fun h => φ.toHom.map_rel h⟩, ?_⟩⟩
        intro a b heq
        exact φ.injective (Subtype.ext (congrArg (fun x : (S : Set V) => x.1) heq))
    -- 1. Low-degree vertex deletion
    by_cases hlow : ∃ u ∈ S, degIn G S u ≤ M14 S.card - M14 (S.card - 1)
    · obtain ⟨u, huS, hdu⟩ := hlow
      have he := edgeCount_erase G huS
      have hce := Finset.card_erase_of_mem huS
      have hprev := hsub_ih (S.erase u) (Finset.erase_subset u S) (by omega)
      rw [hce] at hprev
      have hmono : M14 (S.card - 1) ≤ M14 S.card := by
        set t := S.card; interval_cases t <;> decide
      omega
    have hδ : ∀ u ∈ S, M14 S.card - M14 (S.card - 1) + 1 ≤ degIn G S u := by
      intro u hu
      by_contra hlt
      exact hlow ⟨u, hu, by omega⟩
    -- 2. Disconnected or cut-vertex separation
    by_cases h2c : IsTwoConnectedOn G S
    · -- 3. Check if any cycle of length `≥ 7` exists
      by_cases hno7 : ∀ L : ℕ, 7 ≤ L → ¬ (cycleGraph L ⊑ G.induce (S : Set V))
      · exact (kopylov_c6 G S h7S h2c hno7).trans (M14_kopylov S.card h7S hcard)
      · push Not at hno7
        have hex9 : ∃ L : ℕ, 9 ≤ L ∧ cycleGraph L ⊑ G.induce (S : Set V) := by
          obtain ⟨L, hL7, hL⟩ := hno7
          have hL9 : 9 ≤ L := by
            by_contra hlt9
            have : L = 7 ∨ L = 8 := by omega
            rcases this with rfl | rfl
            · exact h7 hL
            · exact h8 hL
          exact ⟨L, hL9, hL⟩
        obtain ⟨L, hL9, hLcyc, hno_short⟩ : ∃ L : ℕ, 9 ≤ L ∧ cycleGraph L ⊑ G.induce (S : Set V) ∧
            (∀ M, 7 ≤ M → M < L → ¬ (cycleGraph M ⊑ G.induce (S : Set V))) :=
          ⟨Nat.find hex9, (Nat.find_spec hex9).1, (Nat.find_spec hex9).2, fun M hM7 hML hMc => by
            by_cases hM9 : 9 ≤ M
            · exact Nat.find_min hex9 hML ⟨hM9, hMc⟩
            · have : M = 7 ∨ M = 8 := by omega
              rcases this with rfl | rfl
              · exact h7 hMc
              · exact h8 hMc⟩
        obtain ⟨v, hinj, hmem, hadj⟩ := cycle_extract (by omega) hLcyc
        by_cases hL11 : 11 ≤ L
        · exact case_L_ge_11 G S hcard hsub_ih hδ hL11 v hinj hmem hadj hno_short
        · have hL910 : L = 9 ∨ L = 10 := by omega
          rcases hL910 with rfl | rfl
          · exact case_L_eq_9 G S hcard h7 h8 hsub_ih hδ v hinj hmem hadj hno_short
          · exact case_L_eq_10 G S hcard h7 h8 hsub_ih hδ v hinj hmem hadj hno_short
    · obtain ⟨A, hAS, B, hBS, hA2, hB2, hAlt, hBlt, hAB, hed⟩ := separate_on (by omega) h2c
      have hcut := M14_cut A.card B.card hA2 hB2 (by omega)
      rw [hAB] at hcut
      have hA := hsub_ih A hAS hAlt
      have hB := hsub_ih B hBS hBlt
      omega


end R3OddSmall
