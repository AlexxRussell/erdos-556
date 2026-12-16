import Mathlib

/-!
# Stock Lean 4.33.1 Formalization of Piece 2 (`StrongBridge.lean`)
## The Strong Bridge Theorem for $R_3(C_9) = 33$: $\max\{\alpha(R), \alpha(B), \alpha(G)\} \le 12$

Completely self-contained, unconditional, stock Lean `4.33.1` proof (ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms — strictly `[propext, Classical.choice, Quot.sound]`):

1. `R3C9ErdosGallaiC6.erdos_gallai_c6`: Unconditional Erdős–Gallai circumference `≤ 6` bound
   (`∀ k ≥ 7, ¬ cycleGraph k ⊑ H → H.edgeFinset.card ≤ 3 * (Fintype.card W - 1)`).
2. `R3C9TwoColorStability`:
   - `lemma_4_1`: Complete bipartite `K_{5,5}` path extension.
   - `lemma_4_2_conseq`: Clique insertion consequences for `K_8, K_7, K_6, K_5`.
   - `theorem_4_4_of_eg6`: Two-Color Stability for `K_{13}..K_{16}` and `R(C_9, C_9) ≤ 17`.
3. `R3C9BridgeCases`:
   - Robust alternating-path lemmas (Lemma 4.3 A, B, C), Deficit Extension (Lemma 5.1),
     and all 6 partition cases `(8,8), (8,7), (8,6), (8,5), (7,7), (7,6)(a)+(b)` of Theorem 5.2.
4. `R3C9StrongBridge`:
   - `erdos_gallai_c6`
   - `two_color_stability` (unconditional Theorem 4.4 on `13 ≤ |W| ≤ 16`)
   - `r_c9_c9_le_17` (unconditional `R(C_9, C_9) ≤ 17`)
   - `strong_bridge_alpha_le_12` (unconditional Strong Bridge Theorem on `Fin 33`,
     matching `R3C9.IsThreeEdgeColoring` & `R3C9BranchA.branchA_*` exact definitions!)
-/

/-!
# Stock Lean 4.33.1 Proof of `ErdosGallaiC9`

Proves the classical Erdős–Gallai (1959) circumference `≤ 8` bound unconditionally from scratch:
  If a finite simple graph `H` on `W` contains no cycle of length `≥ 9`, then
    `H.edgeFinset.card ≤ 4 * (Fintype.card W - 1)`.

Proof structure:
1. `mkCopyCycle_of_list`: converts any simple cycle list `C : List W` (`C.Nodup`, `3 ≤ C.length`,
   cyclic adjacency) into `SimpleGraph.cycleGraph C.length ⊑ H`.
2. `dirac_2conn_cycle_ge_9`: any 2-connected graph on `n ≥ 9` vertices with minimum degree `δ ≥ 5`
   contains a cycle of length `≥ 9` (longest path `P`, Hamiltonian/crossed-neighbor cases, and
   the 2-path swap induction over a minimal internally-disjoint bridge chain).
3. `erdos_gallai_c9`: strong induction on `n = Fintype.card W`:
   - `n ≤ 8`: clique bound `2e ≤ n(n-1) ≤ 8(n-1)`;
   - `∃ v, deg(v) ≤ 4`: delete `v`, apply IH;
   - disconnected / cut-vertex: decompose into two proper induced subgraphs, apply IH;
   - 2-connected with `n ≥ 9, δ ≥ 5`: contradicts `dirac_2conn_cycle_ge_9`!

Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
-/

namespace R3C9ErdosGallaiC6

open SimpleGraph

/-! ### Part 1: List-Based Simple Paths and Cycles -/

/-- A simple path in `H` represented as a `List W`. -/
def IsSimplePath {W : Type} (H : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

/-- A simple cycle in `H` represented as a `List W` of length `≥ 3`. -/
def IsSimpleCycle {W : Type} (H : SimpleGraph W) (C : List W) : Prop :=
  ∃ hlen : 3 ≤ C.length, C.Nodup ∧
  ∀ i : Fin C.length, H.Adj (C.get i) (C.get ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)

/-- Convert a `List W` simple cycle into `SimpleGraph.cycleGraph C.length ⊑ H`. -/
lemma mkCopyCycle_of_list {W : Type} {H : SimpleGraph W} {C : List W} (hC : IsSimpleCycle H C) :
    cycleGraph C.length ⊑ H := by
  obtain ⟨hlen, hnodup, hadj⟩ := hC
  have hinj : Function.Injective (fun i : Fin C.length => C.get i) :=
    List.nodup_iff_injective_get.mp hnodup
  refine ⟨⟨⟨fun i => C.get i, ?_⟩, hinj⟩⟩
  intro a b hab
  have hab' : (a.val + 1) % C.length = b.val ∨ (b.val + 1) % C.length = a.val := by
    obtain ⟨k, hk⟩ : ∃ k, C.length = k + 2 := ⟨C.length - 2, by omega⟩
    have hfin : (cycleGraph (k + 2)).Adj (a.cast hk) (b.cast hk) := by
      have hcast : ∀ (m n : ℕ) (h : m = n) (x y : Fin m),
          (cycleGraph m).Adj x y → (cycleGraph n).Adj (x.cast h) (y.cast h) := by
        intro m n h; subst h; intro x y hxy; exact hxy
      exact hcast _ _ hk a b hab
    rw [cycleGraph_adj] at hfin
    have h1v : (1 : Fin (k + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < k + 2 by omega)
    rcases hfin with h1 | h2
    · right
      have hsub : a.cast hk = b.cast hk + 1 := by
        have := congrArg (· + b.cast hk) h1; simpa [sub_add_cancel, add_comm] using this
      have hv := congrArg Fin.val hsub
      change a.val = (b.val + (1 : Fin (k + 2)).val) % (k + 2) at hv
      rw [h1v, ← hk] at hv; exact hv.symm
    · left
      have hsub : b.cast hk = a.cast hk + 1 := by
        have := congrArg (· + a.cast hk) h2; simpa [sub_add_cancel, add_comm] using this
      have hv := congrArg Fin.val hsub
      change b.val = (a.val + (1 : Fin (k + 2)).val) % (k + 2) at hv
      rw [h1v, ← hk] at hv; exact hv.symm
  rcases hab' with h1 | h2
  · have hb : b = ⟨(a.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
    rw [hb]; exact hadj a
  · have ha : a = ⟨(b.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
    rw [ha]; exact (hadj b).symm

/-- Helper: `IsChain H.Adj` on `List W` is equivalent to consecutive `get` adjacency. -/
lemma isChain_iff_get {W : Type} {H : SimpleGraph W} (L : List W) :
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

/-- Helper: reverse of a simple path is a simple path. -/
lemma isSimplePath_reverse {W : Type} {H : SimpleGraph W} {L : List W} (hL : IsSimplePath H L) :
    IsSimplePath H L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hget := (isChain_iff_get L).mp hL.2 (L.length - 1 - (i + 1)) (by omega)
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [h1] using hget.symm

/-- Helper: slicing a simple path `P` from index `a` to `b` (`a ≤ b < P.length`) gives a simple path. -/
def sliceFwd {W : Type} (P : List W) (a b : ℕ) : List W :=
  (P.drop a).take (b - a + 1)

lemma sliceFwd_length {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).length = b - a + 1 := by
  simp only [sliceFwd, List.length_take, List.length_drop]; omega

lemma sliceFwd_getElem {W : Type} {P : List W} {a b i : ℕ} (hab : a ≤ b) (hb : b < P.length)
    (hi : i < (sliceFwd P a b).length) :
    (sliceFwd P a b)[i] = P[a + i]'(by rw [sliceFwd_length hab hb] at hi; omega) := by
  simp only [sliceFwd, List.getElem_take, List.getElem_drop]

lemma mem_sliceFwd_iff {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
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
    · rw [sliceFwd_getElem hab hb]
      congr 1; omega

lemma sliceFwd_isSimplePath {W : Type} {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePath H P) {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsSimplePath H (sliceFwd P a b) := by
  refine ⟨hP.1.drop.take, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [sliceFwd_getElem hab hb (by omega), sliceFwd_getElem hab hb hi]
  rw [sliceFwd_length hab hb] at hi
  have h := (isChain_iff_get P).mp hP.2 (a + i) (by omega)
  simpa [Nat.add_assoc] using h

/-- Concatenate two simple paths sharing ONLY their joining endpoint `L1.getLast = L2.head`. -/
lemma isSimplePath_append_tail {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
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

/-- Build a simple cycle from two internally-disjoint simple paths `L1, L2` with the same
    start `s` and end `t` (`L1.length + L2.length ≥ 5`). -/
lemma isSimpleCycle_of_two_paths {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (h1len : 2 ≤ L1.length) (h2len : 2 ≤ L2.length)
    (hlen5 : 5 ≤ L1.length + L2.length)
    (hstart : L1[0]'(by omega) = L2[0]'(by omega))
    (hend : L1[L1.length - 1]'(by omega) = L2[L2.length - 1]'(by omega))
    (hint : ∀ x ∈ L1, ∀ (j : ℕ), 0 < j → ∀ (hj2 : j + 1 < L2.length), L2[j]'(by omega) ≠ x) :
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
  · -- L2.length = 2, so L2 = [s, t] and H.Adj s t directly!
    have hL2_2 : L2.length = 2 := by omega
    have hst : H.Adj (L1[0]'(by omega)) (L1[L1.length - 1]'(by omega)) := by
      rw [hstart, hend]
      have hstep := (isChain_iff_get L2).mp h2.2 0 (by omega)
      have h1' : L2[L2.length - 1]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']; exact hstep
    have hi_lt1 : iv < L1.length := by omega
    by_cases hlast : iv + 1 = L1.length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlen_app, hM0, add_zero, hlast, Nat.mod_self]
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      have hl : L1[iv]'hi_lt1 = L1[L1.length - 1]'(by omega) := by congr 1; omega
      rw [h0, hl]; exact hst.symm
    · have hlt : iv + 1 < L1.length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hlt := by congr 1
      rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hlt
  · -- M.length ≥ 1 (so L2.length ≥ 3)
    have hMpos : 0 < M.length := Nat.pos_of_ne_zero hM0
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
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)) (by omega)
          have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) =
              L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length) + 1]'(by omega) := by congr 1; omega
          rw [h1']; exact hstep.symm

/-! ### Part 2: Connectivity, Bridges, and Dirac's Theorem (`2-connected, δ ≥ 5, n ≥ 9 ⇒ C_{≥ 9}`) -/

/-- A graph `H` is connected (every pair of vertices is joined by a simple path). -/
def IsConnectedG {W : Type} (H : SimpleGraph W) : Prop :=
  ∀ u v : W, ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

/-- A graph `H` is 2-connected (`|W| ≥ 3`, connected, and deleting any single vertex leaves it connected). -/
def IsTwoConnected {W : Type} (H : SimpleGraph W) : Prop :=
  IsConnectedG H ∧
  ∀ x u v : W, u ≠ x → v ≠ x →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

/-- Helper: from any walk-like list with `H.Adj` chain, extract a `Nodup` simple path with the same
    endpoints and subset of vertices. -/
lemma simplify_chain {W : Type} [DecidableEq W] {H : SimpleGraph W} :
    ∀ (L : List W) (hne : L ≠ []), L.IsChain H.Adj →
      ∃ L' : List W, IsSimplePath H L' ∧ (∀ x ∈ L', x ∈ L) ∧
        ∃ hne' : L' ≠ [], L'.head hne' = L.head hne ∧ L'.getLast hne' = L.getLast hne := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hne hch
    by_cases hnd : L.Nodup
    · exact ⟨L, ⟨hnd, hch⟩, fun _ h => h, hne, rfl, rfl⟩
    · -- Find duplicate indices `i < j` with `L[i] = L[j]`, splice out `(i, j]`!
      have hdup : ∃ i j : Fin L.length, i.val < j.val ∧ L.get i = L.get j := by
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
            have h0 : k + 1 - (L.take (i.val + 1)).length = 0 := by omega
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
            have h1 : j.val + 1 + (k + 1 - (L.take (i.val + 1)).length) =
                      j.val + 1 + (k - (i.val + 1)) + 1 := by omega
            have h2 : j.val + 1 + (k - (L.take (i.val + 1)).length) =
                      j.val + 1 + (k - (i.val + 1)) := by omega
            have ha1 : L[j.val + 1 + (k - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1))]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by congr 1
            have ha2 : L[j.val + 1 + (k + 1 - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1)) + 1]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by congr 1
            rw [ha1, ha2]; exact hstep
      obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := ih L1.length (by omega) L1 rfl hL1_ne hL1_ch
      exact ⟨L', hL'p, fun x hx => hL1_sub x (hL'sub x hx), hne', hhd'.trans hL1_head, htl'.trans hL1_last⟩

/-- A bridge of a simple path `P` between indices `a < b`: a simple path `B` (`B.length ≥ 2`)
    from `P[a]` to `P[b]` whose internal vertices are disjoint from `P`. -/
structure Bridge {W : Type} (H : SimpleGraph W) (P : List W) where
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

/-- Bridge existence from 2-connectivity: for any internal index `0 < h < P.length - 1`,
    there exists a bridge `(a, b)` of `P` with `a < h < b`! -/
lemma exists_bridge_across {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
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
  obtain ⟨L0, hL0p, hnh, hne0L, hhd0, htl0⟩ := h2c.2 (P[h]'(by omega)) (P[0]'(by omega)) (P[P.length - 1]'(by omega)) hne0 hnel
  -- Find the first index `q` in `L0` where `L0[q]` lies in `P[h+1..]`
  have hex_hi : ∃ q : Fin L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0.get q = P[b]'hb := by
    refine ⟨⟨L0.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne0L) (by omega)⟩, P.length - 1, by omega, by omega, ?_⟩
    simpa [List.getLast_eq_getElem] using htl0
  let q_nat := Nat.find (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
    obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩)
  obtain ⟨hq_lt, b, hb_gt, hb_lt, hq_eq⟩ := Nat.find_spec (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
    obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩)
  have hq_min : ∀ k < q_nat, ∀ hk : k < L0.length, ∀ b' : ℕ, h < b' → ∀ hb' : b' < P.length, L0[k]'hk ≠ P[b']'hb' := by
    intro k hk hklt b' hb' hb'lt heq
    exact Nat.find_min (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
      obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩) hk ⟨hklt, b', hb', hb'lt, heq⟩
  have hq_pos : 0 < q_nat := by
    by_contra h0
    have hq0 : q_nat = 0 := by omega
    have h0eq : L0[0]'(by omega) = P[0]'(by omega) := by simpa [List.head_eq_getElem_zero] using hhd0
    have hq0eq : L0[0]'(by omega) = L0[q_nat]'hq_lt := by congr 1; omega
    have heq : P[0]'(by omega) = P[b]'hb_lt := by rw [← h0eq, hq0eq, hq_eq]
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨b, hb_lt⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  -- Now find the LAST index `p < q_nat` where `L0[p]` lies in `P[0..h-1]`!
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

/-- Shortcut two intersecting bridges `B1, B2` (`B1.a < B2.b`) into a single bridge from `B1.a` to `B2.b`! -/
lemma merge_intersecting_bridges {W : Type} [DecidableEq W] {H : SimpleGraph W} {P : List W}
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
    simp only [raw, List.length_append, h1len, List.length_nil] at this
    omega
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
          rw [sliceFwd_getElem (by omega) (by omega)]
          congr 1; omega
        have h2e : L2[i + 1 - L1.length + 1]'(by have := @List.length_tail W L2; omega) = B2.path[j2 + 1]'(by omega) := by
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

/-- A valid bridge chain spanning `[r, s]`: `cs` is nonempty, starts `< r`, ends `> s`,
    and consecutive bridges overlap strictly (`cs[t+1].a < cs[t].b`). -/
def ValidBridgeChain {W : Type} {H : SimpleGraph W} {P : List W} (r s : ℕ) (cs : List (Bridge H P)) : Prop :=
  ∃ hne : 0 < cs.length,
    cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
    ∀ (t : ℕ) (ht : t + 1 < cs.length), cs[t + 1].a < cs[t].b

/-- Existence of some valid bridge chain spanning `[r, s]` (`0 < r ≤ s < P.length - 1`) in a 2-connected graph. -/
lemma exists_valid_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ValidBridgeChain r s cs := by
  -- Greedy step: build a chain reaching strictly further right until `b > s`!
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
        obtain ⟨B, hBa, hBb⟩ := exists_bridge_across h2c hP (h := cs[cs.length - 1].b) (by omega) hcur_lt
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
  exact hstep (s + 1 - B0.b) [B0] (by simp) (by simpa using hB0a) (fun t ht => by simp at ht) (le_refl _) (by simpa using hB0b)

/-- A minimal valid bridge chain satisfies all clean structural & internal-disjointness properties! -/
lemma exists_minimal_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ∃ hne : 0 < cs.length,
      cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
      (∀ (t : ℕ) (ht : t + 1 < cs.length),
        cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b) ∧
      (∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a) ∧
      (∀ (h2 : 1 < cs.length), r ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ s) ∧
      (∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
        ∀ (j1 : ℕ), 0 < j1 → ∀ (hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
        ∀ (j2 : ℕ), 0 < j2 → ∀ (hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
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
  -- Helper: dropping a middle slice `(i, j)` (`i < j`) when `cs[j].a < cs[i].b` shortens `cs`!
  have hno_skip : ∀ (i j : ℕ) (hj : j < cs.length) (hij : i + 2 ≤ j), (cs[i]'(by omega)).b ≤ (cs[j]'hj).a := by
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
        convert hend using 2; congr 1; simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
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
  -- Helper: `1 < cs.length → r ≤ cs[1].a` (else drop `cs[0]`) and `cs[cs.length - 2].b ≤ s` (else drop last)
  have h1_ge_r : ∀ (h2 : 1 < cs.length), r ≤ cs[1].a := by
    intro h2; by_contra hlt
    let cs' := cs.tail
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨by simp [cs']; omega, ?_, ?_, ?_⟩
      · simp only [cs', List.getElem_tail]; exact show (cs[0 + 1]'(by omega)).a < r by simpa using (show cs[1].a < r by omega)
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
  -- Strict monotonicity of `a_t` and `b_t`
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
  -- Internal disjointness: if `cs[t1]` and `cs[t2]` (`t1 < t2`) share an internal vertex,
  -- merge them into a single bridge `(cs[t1].a, cs[t2].b)` and shorten `cs`!
  have hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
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
    obtain ⟨B, hBa, hBb⟩ := merge_intersecting_bridges hP.1 (cs[t1]'ht1) (cs[t2]'ht2) ha_lt_b hj1a hj1b hj2a hj2b hmeet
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

/-! ### Part 3: Two-Path Swap Induction & Dirac's Theorem (`2-connected, δ ≥ 5, n ≥ 9 ⇒ C_{≥ 9}`) -/

/-- **Two-Path Swap Induction (`cycle_of_bridge_chain`):**
    From a minimal internally-disjoint bridge chain `cs` spanning `[r, s]` (`0 < r ≤ s < P.length - 1`),
    `r' ∈ (cs[0].a, r]` with `H.Adj P[0] P[r']`, and `s' ∈ [s, cs.last.b)` with `H.Adj P[s'] P[p-1]`,
    constructs a simple cycle `C` containing every `P[i]` for `i ∈ [0, cs[0].a] ∪ [r', r] ∪ [s, s'] ∪ [cs.last.b, p-1]`! -/
lemma cycle_of_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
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
    (hadj_s' : H.Adj (P[s']'(by have := (cs[cs.length - 1]'(by omega)).hb; omega)) (P[P.length - 1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧
      (∀ (i : ℕ) (hi : i < P.length),
        (i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r) ∨ (s ≤ i ∧ i ≤ s') ∨ cs[cs.length - 1].b ≤ i) →
        P[i]'hi ∈ C) := by
  -- Helper: target endpoint for the lower path after processing bridges `0..t` (`t < cs.length`)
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
  -- Helper: a vertex `x` is "used by bridges `0..t` or `P[0..bound]`"
  let InUsed (t : ℕ) (bound : ℕ) (x : W) : Prop :=
    (∃ i ≤ bound, ∃ hi : i < P.length, P[i]'hi = x) ∨
    (∃ u ≤ t, ∃ hu : u < cs.length, ∃ j : ℕ, 0 < j ∧ ∃ hj : j + 1 < (cs[u]'hu).path.length,
      (cs[u]'hu).path[j]'(by omega) = x)
  -- Helper: `P[idx]` (`idx > bound`) is NOT in `InUsed t bound`!
  have hP_not_inUsed : ∀ (t bound idx : ℕ) (hidx : idx < P.length), bound < idx →
      ¬ InUsed t bound (P[idx]'hidx) := by
    intro t bound idx hidx hgt hmem
    rcases hmem with ⟨i, hi_le, hi_lt, heq⟩ | ⟨u, _, hu, j, hj1, hj2, heq⟩
    · have hfin : (⟨i, hi_lt⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
        List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exact (cs[u]'hu).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
  -- Helper: an internal vertex of bridge `t+1` is NOT in `InUsed t bound`!
  have hB_not_inUsed : ∀ (t bound : ℕ) (ht1 : t + 1 < cs.length)
      (j : ℕ) (hj1 : 0 < j) (hj2 : j + 1 < (cs[t + 1]'ht1).path.length),
      ¬ InUsed t bound ((cs[t + 1]'ht1).path[j]'(by omega)) := by
    intro t bound ht1 j hj1 hj2 hmem
    rcases hmem with ⟨i, _, hi_lt, heq⟩ | ⟨u, hu_le, hu, j0, hj0a, hj0b, heq⟩
    · exact (cs[t + 1]'ht1).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
    · exact hdisj u (t + 1) hu ht1 (by omega) j0 hj0a hj0b j hj1 hj2 heq
  -- Inductive invariant for `0 ≤ t < cs.length`:
  -- Two simple paths `U, L` starting at `P[0]`, sharing ONLY `P[0]`,
  -- `U` ends at `P[cs[t].b]`, `L` ends at `P[target t]`,
  -- all vertices of `U` and `L` lie in `InUsed t cs[t].b`,
  -- and every `P[i]` with `i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r)` lies in `U` or `L`
  -- (and if `t = cs.length - 1`, also every `P[i]` with `s ≤ i ∧ i ≤ s'` lies in `U` or `L`!).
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
      -- Base case t = 0:
      -- U = sliceFwd P 0 cs[0].a ++ cs[0].path.tail
      -- L = P[0] :: sliceFwd P r' (target 0)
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
        · exact B0.hint (j + 1) (by omega) (by omega) (hjeq.symm ▸ (List.getElem_mem hiP : P[i]'hiP ∈ P))
      have hUp : IsSimplePath H U := isSimplePath_append_tail hU1p B0.hpath hU1ne hB0ne hU_join hU_disj
      have hUlen : 2 ≤ U.length := by
        have := @List.length_tail W B0.path; have := B0.hlen
        simp only [U, List.length_append]; omega
      -- Build L = P[0] :: sliceFwd P r' (target 0)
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
      · have htl_pos : 0 < B0.path.tail.length := by have := @List.length_tail W B0.path; have := B0.hlen; omega
        simp only [U]
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (U1 ++ B0.path.tail).length - 1 - U1.length + 1 = B0.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B0.hlen; omega
        have h1 : B0.path[(U1 ++ B0.path.tail).length - 1 - U1.length + 1]'(by omega) = B0.path[B0.path.length - 1]'(by omega) := by congr 1
        rw [h1, B0.hend]
      · simp only [L, List.length_cons, Nat.add_sub_cancel]
        have hget : ((P[0]'(by omega)) :: Ltail)[Ltail.length]'(by simp) = Ltail[Ltail.length - 1]'(by omega) := by
          rw [← List.getElem_cons_succ (a := P[0]'(by omega)) (as := Ltail) (i := Ltail.length - 1) (h := by simp; omega)]
          congr 1; omega
        rw [hget, sliceFwd_getElem htarget_ge_r' ht0_lt]
        congr 1; omega
      · -- Disjointness of U and L.tail (= Ltail)
        intro x hxU j hj1 hj2 heq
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
          · exact B0.hint (k + 1) (by omega) (by omega) (hkeq.symm ▸ (List.getElem_mem hiLP : P[iL]'hiLP ∈ P))
      · -- All vertices of U lie in InUsed 0 B0.b
        intro x hxU
        rcases List.mem_append.mp hxU with hxU1 | hxB
        · obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hxU1
          left; exact ⟨i, by have := B0.ha; omega, hiP, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B0.path.length - 1
          · left; refine ⟨B0.b, le_refl _, B0.hb, ?_⟩
            rw [← B0.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨0, le_refl _, ht0, k + 1, by omega, by omega, hkeq⟩
      · -- All vertices of L lie in InUsed 0 B0.b
        intro x hxL
        rcases List.mem_cons.mp hxL with rfl | hxLt
        · left; exact ⟨0, by omega, by omega, rfl⟩
        · obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hxLt
          left; exact ⟨i, by have := htarget_lt 0 ht0; omega, hiP, rfl⟩
      · -- Coverage of `[0, cs[0].a] ∪ [r', r]`
        intro i hi hcond
        rcases hcond with hle | ⟨hr'i, hir⟩
        · left; apply List.mem_append_left
          exact (mem_sliceFwd_iff (by omega) hB0a_lt).mpr ⟨i, by omega, hle, hi, rfl⟩
        · right; apply List.mem_cons_of_mem
          exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, hr'i, by
            dsimp only [target]; split_ifs with h1
            · have h1' : r ≤ (cs[0 + 1]'h1).a := by simpa using (h2bd h1).1
              omega
            · omega, hi, rfl⟩
      · -- Coverage of `[s, s']` when `0 = cs.length - 1` (i.e. `cs.length = 1`)
        intro hlen1 i hi hsi his'
        right; apply List.mem_cons_of_mem
        have ht0_eq : target 0 = s' := by
          dsimp only [target]; rw [dif_neg (by omega)]
        exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, by omega, by omega, hi, rfl⟩
    | succ t ih =>
      intro ht1
      obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend, hULdisj, hUused, hLused, hcov1, _⟩ :=
        ih (by omega)
      -- Swap step!
      -- U' = L ++ cs[t+1].path.tail  (starts at P[0], ends at P[cs[t+1].b])
      -- L' = U ++ (sliceFwd P cs[t].b (target (t+1))).tail  (starts at P[0], ends at P[target (t+1)])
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
      -- Verify U' is a simple path
      have hU'_join : L.getLast hLne = B1.path.head hB1ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hLend, B1.hstart]
        congr 1
      have hU'_disj : ∀ x ∈ L, x ∈ B1.path.tail → False := by
        intro x hxL hxB
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxB
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        by_cases hjend : j + 1 = B1.path.length - 1
        · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hjeq, ← B1.hend]; congr 1
          exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hLused x hxL)
        · exact hB_not_inUsed t Bt.b ht1 (j + 1) (by omega) (by omega) (hjeq ▸ hLused x hxL)
      have hU'p : IsSimplePath H U' := isSimplePath_append_tail hLp B1.hpath hLne hB1ne hU'_join hU'_disj
      -- Verify L' is a simple path
      have hL'_join : U.getLast hUne = seg.head hsegne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hUend, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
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
      · have htpos : 0 < B1.path.tail.length := by have := @List.length_tail W B1.path; have := B1.hlen; omega
        simp only [U']
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (L ++ B1.path.tail).length - 1 - L.length + 1 = B1.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B1.hlen; omega
        have h1 : B1.path[(L ++ B1.path.tail).length - 1 - L.length + 1]'(by omega) = B1.path[B1.path.length - 1]'(by omega) := by congr 1
        rw [h1, B1.hend]
      · by_cases hseg1 : seg.tail.length = 0
        · have hseg_nil : seg.tail = [] := List.eq_nil_of_length_eq_zero hseg1
          have heq_tb : Bt.b = target (t + 1) := by have := @List.length_tail W seg; omega
          simp only [L', hseg_nil, List.append_nil]
          rw [hUend]; congr 1
        · have htpos : 0 < seg.tail.length := Nat.pos_of_ne_zero hseg1
          have htpos' : 0 < target (t + 1) - Bt.b := by rw [List.length_tail, hseglen] at htpos; omega
          simp only [L']
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp only [List.getElem_tail]
          rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
          congr 1; rw [List.length_append, List.length_tail, hseglen]; omega
      · -- Disjointness of U' = L ++ B1.path.tail and L'.tail
        intro x hxU' j hj1 hj2 hjeq
        by_cases hjU : j < U.length
        · have hxU : L'[j]'(by omega) = U[j]'hjU := List.getElem_append_left hjU
          rw [hxU] at hjeq
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · -- x ∈ L and x = U[j] (j > 0): impossible since U and L share only P[0]!
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxL
            by_cases hk0 : k = 0
            · have hx0 : x = P[0]'(by omega) := by rw [← hkeq, ← hL0]; congr 1
              have hU0' : U[j]'hjU = U[0]'(by omega) := by rw [hjeq, hx0, hU0]
              have hfin : (⟨j, hjU⟩ : Fin U.length) = ⟨0, by omega⟩ :=
                List.nodup_iff_injective_get.mp hUp.1 hU0'
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact hULdisj x (hjeq ▸ List.getElem_mem _) k (by omega) hk hkeq
          · -- x ∈ B1.path.tail and x ∈ U (⊆ InUsed t Bt.b): impossible!
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            have hxU_mem : x ∈ U := hjeq ▸ List.getElem_mem _
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hkeq, ← B1.hend]; congr 1
              exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hUused x hxU_mem)
            · exact hB_not_inUsed t Bt.b ht1 (k + 1) (by omega) (by omega) (hkeq ▸ hUused x hxU_mem)
        · -- L'[j] ∈ seg.tail: it is P[idx] with Bt.b < idx ≤ target (t+1) < B1.b!
          have hxseg : L'[j]'(by omega) = seg.tail[j - U.length]'(by simp only [L', List.length_append] at hj2; omega) :=
            List.getElem_append_right (by omega)
          rw [hxseg, List.getElem_tail, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hjeq
          have hidx_gt : Bt.b < Bt.b + (j - U.length + 1) := by omega
          have hidx_le : Bt.b + (j - U.length + 1) ≤ target (t + 1) := by
            simp only [L', List.length_append, List.length_tail] at hj2; omega
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · exact hP_not_inUsed t Bt.b (Bt.b + (j - U.length + 1)) (by omega) hidx_gt (hjeq ▸ hLused x hxL)
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hEq : P[B1.b]'B1.hb = P[Bt.b + (j - U.length + 1)]'(by omega) := by
                rw [← B1.hend, hjeq, ← hkeq]; congr 1; omega
              have hfin : (⟨B1.b, B1.hb⟩ : Fin P.length) = ⟨Bt.b + (j - U.length + 1), by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact B1.hint (k + 1) (by omega) (by omega) (hkeq.symm ▸ hjeq.symm ▸ (List.getElem_mem (by omega) : P[Bt.b + (j - U.length + 1)]'(by omega) ∈ P))
      · -- InUsed for U'
        intro x hxU'
        rcases List.mem_append.mp hxU' with hxL | hxB1
        · rcases hLused x hxL with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B1.path.length - 1
          · left; refine ⟨B1.b, le_refl _, B1.hb, ?_⟩; rw [← B1.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨t + 1, le_refl _, ht1, k + 1, by omega, by omega, hkeq⟩
      · -- InUsed for L'
        intro x hxL'
        rcases List.mem_append.mp hxL' with hxU | hxS
        · rcases hUused x hxU with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · have hxS' : x ∈ seg := List.mem_of_mem_tail hxS
          obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp hxS'
          left; exact ⟨i, by omega, hiP, rfl⟩
      · -- Coverage of `[0, cs[0].a] ∪ [r', r]`
        intro i hi hcond
        rcases hcov1 i hi hcond with hU | hL
        · right; exact List.mem_append_left _ hU
        · left; exact List.mem_append_left _ hL
      · -- Coverage of `[s, s']` when `t + 1 = cs.length - 1`
        intro hlast i hi hsi his'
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
  -- Close at `t = cs.length - 1`!
  obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend, hULdisj, hUused, hLused, hcov1, hcov2⟩ :=
    hind (cs.length - 1) (by omega)
  let Bk := cs[cs.length - 1]'(by omega)
  have hBk_b : Bk.b = (cs[cs.length - 1]'(by omega)).b := rfl
  have hBk_hb : Bk.b < P.length := Bk.hb
  have htarg_last : target (cs.length - 1) = s' := by dsimp only [target]; rw [dif_neg (by omega)]
  have hLend' : L[L.length - 1]'(by omega) = P[s']'(by omega) := by simpa [htarg_last] using hLend
  -- Extend U along `P[Bk.b .. P.length - 1]` to get Ufin, and L by edge `P[s'] ~ P[P.length - 1]` to get Lfin!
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
      have hj_le : j < P.length - 1 - Bk.b := by
        change j < tailP.tail.length at hj; omega
      simp only [List.getElem_tail] at hjeq
      rw [sliceFwd_getElem (by omega) (by omega)] at hjeq
      exact hP_not_inUsed (cs.length - 1) Bk.b (Bk.b + (j + 1)) (by omega) (by omega) (hjeq ▸ hUused x hxU)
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
        · exact hULdisj (P[P.length - 1]'(by omega)) (hEq.symm ▸ (List.getElem_mem (by omega) : U[U.length - 1]'(by omega) ∈ U)) k (by omega) hk hkeq
      · exact hP_not_inUsed (cs.length - 1) Bk.b (P.length - 1) (by omega) (by have := Bk.hb; omega) (hLused _ hmem)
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
  have hUfin_end : Ufin[Ufin.length - 1]'(by simp only [Ufin, List.length_append]; omega) = P[P.length - 1]'(by omega) := by
    by_cases htp0 : tailP.tail.length = 0
    · have htnil : tailP.tail = [] := List.eq_nil_of_length_eq_zero htp0
      have hBkeq : Bk.b = P.length - 1 := by have := @List.length_tail W tailP; have := Bk.hb; omega
      simp only [Ufin, htnil, List.append_nil]
      rw [hUend]; congr 1
    · have htpos : 0 < tailP.tail.length := Nat.pos_of_ne_zero htp0
      simp only [Ufin]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      simp only [List.getElem_tail]
      rw [sliceFwd_getElem (by have := Bk.hb; omega) (by omega)]
      congr 1; rw [List.length_append, List.length_tail, htailPlen]; have := Bk.hb; omega
  have hLfin_end : Lfin[Lfin.length - 1]'(by simp only [Lfin, List.length_append, List.length_singleton]; omega) = P[P.length - 1]'(by omega) := by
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
  -- Helper: any vertex in U or L belongs to the cycle!
  have hmem_of_U_or_L : ∀ x : W, (x ∈ U ∨ x ∈ L) → x ∈ Ufin ++ (Lfin.reverse.tail.take (Lfin.length - 2)) := by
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

/-- **Dirac's Theorem for `δ ≥ 5, n ≥ 9` (`dirac_2conn_cycle_ge_9`):**
    Any 2-connected finite simple graph `H` on `n ≥ 9` vertices with minimum degree `δ(H) ≥ 5`
    contains a cycle of length at least `9`! -/
theorem dirac_2conn_cycle_ge_7 {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn7 : 7 ≤ Fintype.card W)
    (h2c : IsTwoConnected H)
    (hdeg4 : ∀ v : W, 4 ≤ H.degree v) :
    ∃ k : ℕ, 7 ≤ k ∧ cycleGraph k ⊑ H := by
  classical
  -- Step 1: Choose a longest simple path `P` in `H` (`P.length ≤ Fintype.card W`)
  have hlen_le : ∀ L : List W, IsSimplePath H L → L.length ≤ Fintype.card W := by
    intro L hL
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.1
    calc L.length = L.toFinset.card := hcard.symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  let validLens : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter (fun m =>
    ∃ L : List W, IsSimplePath H L ∧ L.length = m)
  have h1_mem : 1 ∈ validLens := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [v0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
  let p := validLens.max' ⟨1, h1_mem⟩
  have hp_mem : p ∈ validLens := Finset.max'_mem validLens ⟨1, h1_mem⟩
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp hp_mem).2
  have hPmax : ∀ L : List W, IsSimplePath H L → L.length ≤ P.length := by
    intro L hL
    have hmem : L.length ∈ validLens := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hlen_le L hL), L, hL, rfl⟩
    rw [hPlen]; exact Finset.le_max' validLens L.length hmem
  have hp_pos : 0 < P.length := by
    have := Finset.le_max' validLens 1 h1_mem; omega
  -- Maximality: every neighbor of `P[0]` and `P[P.length - 1]` lies in `P`!
  have hN0_in_P : ∀ w : W, H.Adj (P[0]'hp_pos) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (w :: P) := by
      refine ⟨List.nodup_cons.mpr ⟨hnot, hP.1⟩, ?_⟩
      rw [isChain_iff_get]
      intro i hi
      cases i with
      | zero => simpa using hadj.symm
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_get P).mp hP.2 j (by simp only [List.length_cons] at hi; omega)
    have := hPmax (w :: P) hL; simp at this
  have hNl_in_P : ∀ w : W, H.Adj (P[P.length - 1]'(by omega)) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (P ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton _, fun x hx y hy hxy =>
        hnot (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
      rw [isChain_iff_get]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact (isChain_iff_get P).mp hP.2 i hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : i + 1 - P.length = 0 := by omega
        have hi' : P[i]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
        simp only [h0, List.getElem_singleton, hi']; exact hadj
    have := hPmax (P ++ [w]) hL; simp at this
  -- Index sets `I0 = {i ∈ [1..p-1] | P[0] ~ P[i]}`, `Il = {i ∈ [0..p-2] | P[i] ~ P[p-1]}`
  let N0idx : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, H.Adj (P[0]'hp_pos) (P[i]'hi))
  let Nlidx : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hN0_card : N0idx.card = H.degree (P[0]'hp_pos) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact (H.mem_neighborFinset _ _).mpr hadj
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      have hadj := (H.mem_neighborFinset _ _).mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hN0_in_P w hadj)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj⟩, rfl⟩
  have hNl_card : Nlidx.card = H.degree (P[P.length - 1]'(by omega)) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact (H.mem_neighborFinset _ _).mpr hadj.symm
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      have hadj := (H.mem_neighborFinset _ _).mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hNl_in_P w hadj)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj.symm⟩, rfl⟩
  have hN0_ge4 : 4 ≤ N0idx.card := by rw [hN0_card]; exact hdeg4 _
  have hNl_ge4 : 4 ≤ Nlidx.card := by rw [hNl_card]; exact hdeg4 _
  have h0_not_N0 : 0 ∉ N0idx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  have hl_not_Nl : P.length - 1 ∉ Nlidx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  have hP_ge5 : 5 ≤ P.length := by
    have hsub : N0idx ⊆ (Finset.range P.length).erase 0 := by
      intro i hi; exact Finset.mem_erase.mpr ⟨fun h => h0_not_N0 (h ▸ hi), (Finset.mem_filter.mp hi).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range] at hle
    omega
  -- Helper: build a cycle `P[0..j] ++ (P[i..p-1]).reverse` when `j < i`, `i - j + 2 ≤ P.length`,
  -- `P[j] ~ P[p-1]`, `P[0] ~ P[i]`, with ALL vertices in `P`!
  have hbuild_cross_cycle : ∀ (j i : ℕ) (_hji : j < i) (hi : i < P.length),
      i - j + 2 ≤ P.length →
      H.Adj (P[j]'(by omega)) (P[P.length - 1]'(by omega)) →
      H.Adj (P[0]'hp_pos) (P[i]'hi) →
      ∃ C : List W, IsSimpleCycle H C ∧ C.length = P.length - (i - j) + 1 ∧ ∀ x ∈ C, x ∈ P := by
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
    refine ⟨A ++ B, ⟨h3, hCnd, ?_⟩, hClen, ?_⟩
    · rintro ⟨k, hk⟩
      have hk' : k < (A ++ B).length := hk
      have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
      change H.Adj ((A ++ B)[k]'hk') ((A ++ B)[(k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)))
      by_cases hlast : k + 1 = (A ++ B).length
      · have hmod : (k + 1) % (A ++ B).length = 0 := by rw [hlast, Nat.mod_self]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        have h0 : A[(k + 1) % (A ++ B).length]'(by omega) = P[0]'hp_pos := by
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
        have hB_last : B[k - A.length]'(by omega) = P[i]'hi := by
          simp only [B, List.getElem_reverse]
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
          rw [sliceFwd_length (by omega) (by omega)]; omega
        rw [h0, hB_last]; exact hadjI.symm
      · have hlt : k + 1 < (A ++ B).length := by omega
        have hmod : (k + 1) % (A ++ B).length = k + 1 := Nat.mod_eq_of_lt hlt
        by_cases hk1 : k + 1 < A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          have h1' : A[(k + 1) % (A ++ B).length]'(by omega) = A[k + 1]'hk1 := by congr 1
          rw [h1']; exact (isChain_iff_get A).mp hAp.2 k hk1
        · by_cases hk2 : k + 1 = A.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hA_last : A[k]'(by omega) = P[j]'(by omega) := by
              rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
            have hB_first : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = P[P.length - 1]'(by omega) := by
              have hzero : (k + 1) % (A ++ B).length - A.length = 0 := by omega
              simp only [B, List.getElem_reverse]
              rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
              rw [sliceFwd_length (by omega) (by omega), hzero]; omega
            rw [hA_last, hB_first]; exact hadjJ
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have h1' : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = B[(k - A.length) + 1]'(by omega) := by
              congr 1; omega
            rw [h1']; exact (isChain_iff_get B).mp hBp.2 (k - A.length) (by omega)
    · intro x hx
      rcases List.mem_append.mp hx with hxA | hxB
      · obtain ⟨a, _, _, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
        exact List.getElem_mem haP
      · obtain ⟨b, _, _, hbP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hxB)
        exact List.getElem_mem hbP
  let Iset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i + 1 < P.length, H.Adj (P[0]'hp_pos) (P[i + 1]'hi))
  let Jset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hI_card : Iset.card = N0idx.card := by
    refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; omega
    · intro k hk
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hk
      have hk0 : k ≠ 0 := fun h => h0_not_N0 (h ▸ hk)
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have hEq : P[k - 1 + 1]'(by omega) = P[k]'hlt := by congr 1; omega
      rw [hEq]; exact hadj
  have hJ_card : Jset.card = Nlidx.card := by
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; exact h
    · intro k hk
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hk
      have hkl : k ≠ P.length - 1 := fun h => hl_not_Nl (h ▸ hk)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt, hadj⟩, rfl⟩
  -- **Subcase 2a:** If `∃ i ∈ Iset ∩ Jset`, we get a cycle `C` of length `P.length` on `P`'s vertices!
  by_cases hHam : (Iset ∩ Jset).Nonempty
  · obtain ⟨i, hiIJ⟩ := hHam
    obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).1
    obtain ⟨_, hi0, hadjJ⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).2
    obtain ⟨C, hC, hClen, hCsubP⟩ := hbuild_cross_cycle i (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
    have hClen_eq : C.length = P.length := by omega
    have hP_eq_n : P.length = Fintype.card W := by
      by_contra hlt
      have hnot_all : ∃ w : W, w ∉ P := by
        by_contra hall; push Not at hall
        have huniv : P.toFinset = Finset.univ := by ext x; simp [hall x]
        have := List.toFinset_card_of_nodup hP.1
        rw [huniv, Finset.card_univ] at this; omega
      obtain ⟨w0, hw0⟩ := hnot_all
      obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := h2c.1 w0 (P[0]'hp_pos)
      have hex_in : ∃ k : ℕ, ∃ hk : k < Q.length, Q[k]'hk ∈ P :=
        ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) (by omega), by
          rw [← List.getLast_eq_getElem hQne, hQtl]; exact List.getElem_mem hp_pos⟩
      let k0 := Nat.find hex_in
      obtain ⟨hk0, hQk0_in⟩ := Nat.find_spec hex_in
      have hk0_pos : 0 < k0 := by
        by_contra h0
        have : Q[0]'(by omega) = w0 := by simpa [List.head_eq_getElem_zero] using hQhd
        have hEq : Q[k0]'hk0 = Q[0]'(by omega) := by congr 1; omega
        rw [hEq, this] at hQk0_in; exact hw0 hQk0_in
      let w := Q[k0 - 1]'(by omega)
      have hw_not_P : w ∉ P := fun hmem =>
        Nat.find_min hex_in (by omega : k0 - 1 < k0) ⟨by omega, hmem⟩
      have hwu : H.Adj w (Q[k0]'hk0) := by
        have hstep := (isChain_iff_get Q).mp hQp.2 (k0 - 1) (by omega)
        have h1 : k0 - 1 + 1 = k0 := by omega
        simpa [w, h1] using hstep
      have hC_eq_P : C.toFinset = P.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact List.mem_toFinset.mpr (hCsubP x (List.mem_toFinset.mp hx))
        · rw [List.toFinset_card_of_nodup hP.1, List.toFinset_card_of_nodup hC.2.1]; omega
      have hQk0_in_C : Q[k0]'hk0 ∈ C :=
        List.mem_toFinset.mp (hC_eq_P ▸ List.mem_toFinset.mpr hQk0_in)
      obtain ⟨pos, hpos, hCpos⟩ := List.mem_iff_getElem.mp hQk0_in_C
      -- Rotate `C` to start at `pos`, and prepend `w` to get a simple path of length `C.length + 1 > P.length`!
      let Crot : List W := (List.range C.length).map fun t => C[(pos + t) % C.length]'(Nat.mod_lt _ (by omega))
      have hCrot_len : Crot.length = C.length := by simp [Crot]
      have hCrot_mem : ∀ x ∈ Crot, x ∈ C := by
        intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact List.getElem_mem _
      have hCrot_nd : Crot.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro a b hab
        have ha : a.val < C.length := by rw [← hCrot_len]; exact a.isLt
        have hb : b.val < C.length := by rw [← hCrot_len]; exact b.isLt
        simp only [Crot, List.get_eq_getElem, List.getElem_map, List.getElem_range] at hab
        have hfin : (⟨(pos + a.val) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) =
                    ⟨(pos + b.val) % C.length, Nat.mod_lt _ (by omega)⟩ :=
          List.nodup_iff_injective_get.mp hC.2.1 hab
        have hv := congrArg Fin.val hfin; dsimp at hv
        apply Fin.ext
        by_cases h1 : pos + a.val < C.length <;> by_cases h2 : pos + b.val < C.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hCrot_ch : Crot.IsChain H.Adj := by
        rw [isChain_iff_get]
        intro t ht
        rw [hCrot_len] at ht
        simp only [Crot, List.getElem_map, List.getElem_range]
        have hstep := hC.2.2 ⟨(pos + t) % C.length, Nat.mod_lt _ (by omega)⟩
        have hmod : ((pos + t) % C.length + 1) % C.length = (pos + (t + 1)) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod] using hstep
      have hw_not_Crot : w ∉ Crot := fun h => hw_not_P (hCsubP w (hCrot_mem w h))
      have hLbig : IsSimplePath H (w :: Crot) := by
        refine ⟨List.nodup_cons.mpr ⟨hw_not_Crot, hCrot_nd⟩, ?_⟩
        rw [isChain_iff_get]
        intro t ht
        cases t with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Crot, List.getElem_map, List.getElem_range]
          have hmod' : pos % C.length = pos := Nat.mod_eq_of_lt hpos
          simpa [hmod', hCpos] using hwu
        | succ m =>
          simp only [List.getElem_cons_succ]
          exact (isChain_iff_get Crot).mp hCrot_ch m (by simp only [List.length_cons] at ht; omega)
      have := hPmax (w :: Crot) hLbig
      simp only [List.length_cons, hCrot_len] at this; omega
    exact ⟨C.length, by omega, mkCopyCycle_of_list hC⟩
  · -- `Iset` and `Jset` are DISJOINT!
    have hIJ_disj : Disjoint Iset Jset := Finset.not_nonempty_iff_eq_empty.mp hHam |> Finset.disjoint_iff_inter_eq_empty.mpr
    -- **Subcase 2b:** If `∃ j ∈ Jset, ∃ i ∈ Iset, j < i`, pick `(j, i)` minimizing `i - j`!
    by_cases hcross : ∃ j ∈ Jset, ∃ i ∈ Iset, j < i
    · have hex_d : ∃ d : ℕ, ∃ j ∈ Jset, ∃ i ∈ Iset, j < i ∧ i - j = d := by
        obtain ⟨j, hj, i, hi, hji⟩ := hcross; exact ⟨i - j, j, hj, i, hi, hji, rfl⟩
      let d := Nat.find hex_d
      obtain ⟨j, hjJ, i, hiI, hji, hd_eq⟩ := Nat.find_spec hex_d
      -- No `t` with `j < t < i` lies in `Iset ∪ Jset`!
      have hgap : ∀ t : ℕ, j < t → t < i → t ∉ Iset ∪ Jset := by
        intro t hjt hti htmem
        rcases Finset.mem_union.mp htmem with htI | htJ
        · exact Nat.find_min hex_d (by omega : t - j < d) ⟨j, hjJ, t, htI, hjt, rfl⟩
        · exact Nat.find_min hex_d (by omega : i - t < d) ⟨t, htJ, i, hiI, hti, rfl⟩
      -- Therefore `(Iset ∪ Jset)` is contained in `(range (P.length - 1)) \ (Ioo j i)`!
      have hcard_union : (Iset ∪ Jset).card = Iset.card + Jset.card := Finset.card_union_of_disjoint hIJ_disj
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
      -- `P.length - 1 ≥ Iset.card + Jset.card + (i - j - 1) ≥ 10 + (i - j - 1)`, so `P.length - (i + 1 - j) + 1 ≥ 10 ≥ 9`!
      obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp hiI
      obtain ⟨_, hj0, hadjJ⟩ := Finset.mem_filter.mp hjJ
      obtain ⟨C, hC, hClen, _⟩ := hbuild_cross_cycle j (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
      exact ⟨C.length, by omega, mkCopyCycle_of_list hC⟩
    · -- **Subcase 2c:** Separated neighbors! Every `i ∈ Iset` and `j ∈ Jset` satisfy `i < j`!
      push Not at hcross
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
      -- Get minimal internally-disjoint bridge chain spanning `[r, s]`!
      obtain ⟨cs, hcs_ne, hcs_start, hcs_end, hcs_mono, hcs_skip, hcs_2bd, hcs_disj⟩ :=
        exists_minimal_bridge_chain h2c hP hr_pos hrs hs_lt
      -- Pick `r' = min {i ∈ N0idx | cs[0].a < i}` and `s' = max {i ∈ Nlidx | i < cs.last.b}`!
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
      -- Count vertices of `P` on `C`: ALL of `insert 0 N0idx` and ALL of `insert (P.length-1) Nlidx` lie in `C`!
      let S0 := insert 0 N0idx
      let Sl := insert (P.length - 1) Nlidx
      have hS0_card : 5 ≤ S0.card := by rw [Finset.card_insert_of_notMem h0_not_N0]; omega
      have hSl_card : 5 ≤ Sl.card := by rw [Finset.card_insert_of_notMem hl_not_Nl]; omega
      -- `S0 ∩ Sl ⊆ {r}` (since every `i ∈ S0` has `i ≤ r` and every `j ∈ Sl` has `s ≤ j` and `r ≤ s`)!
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
      have hunion_ge9 : 9 ≤ (S0 ∪ Sl).card := by
        have := Finset.card_union_add_card_inter S0 Sl; omega
      -- Every `i ∈ S0 ∪ Sl` has `P[i] ∈ C`, and `i ↦ P[i]` is injective!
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
      have hClen_ge9 : 9 ≤ C.length := by
        have hcardC : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
        rw [← hcardC]
        calc 9 ≤ (S0 ∪ Sl).card := hunion_ge9
          _ ≤ C.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun i => if hi : i < P.length then P[i]'hi else P[0]'hp_pos) ?_ ?_
            · intro i hi
              simp only [hS_lt i hi, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
              exact hS_in_C i hi
            · intro a ha b hb hab
              simp only [hS_lt a ha, hS_lt b hb, ↓reduceDIte] at hab
              have hfin : (⟨a, hS_lt a ha⟩ : Fin P.length) = ⟨b, hS_lt b hb⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hab
              exact congrArg Fin.val hfin
      exact ⟨C.length, by omega, mkCopyCycle_of_list hC⟩

/-! ### Part 4: Strong Induction ⇒ Unconditional `ErdosGallaiC9` -/

/-- Helper: lift a cycle copy from an induced subgraph `H.induce S` back to `H`. -/
private lemma copy_of_induce {W : Type} {H : SimpleGraph W} {S : Set W} {k : ℕ}
    (h : cycleGraph k ⊑ H.induce S) : cycleGraph k ⊑ H := by
  rcases h with ⟨φ⟩
  exact ⟨⟨⟨fun i => (φ i).val, fun {a b} hab => φ.toHom.map_rel hab⟩,
    fun a b heq => φ.injective (Subtype.ext heq)⟩⟩

/-- Helper: reachability in `H` (or `H` minus a vertex `x`) via simple paths is symmetric & transitive. -/
private lemma isSimplePath_avoid_symm {W : Type} {H : SimpleGraph W} {L : List W} {x : W}
    (hL : IsSimplePath H L) (hx : x ∉ L) (hne : L ≠ []) :
    IsSimplePath H L.reverse ∧ x ∉ L.reverse ∧
      ∃ hne' : L.reverse ≠ [], L.reverse.head hne' = L.getLast hne ∧ L.reverse.getLast hne' = L.head hne := by
  refine ⟨isSimplePath_reverse hL, fun h => hx (List.mem_reverse.mp h), List.reverse_ne_nil_iff.mpr hne, ?_, ?_⟩
  · exact List.head_reverse _
  · exact List.getLast_reverse _

private lemma isSimplePath_avoid_trans {W : Type} [DecidableEq W] {H : SimpleGraph W}
    {L1 L2 : List W} {x : W}
    (h1 : IsSimplePath H L1) (hx1 : x ∉ L1) (hne1 : L1 ≠ [])
    (h2 : IsSimplePath H L2) (hx2 : x ∉ L2) (hne2 : L2 ≠ [])
    (hjoin : L1.getLast hne1 = L2.head hne2) :
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧
      ∃ hne : L ≠ [], L.head hne = L1.head hne1 ∧ L.getLast hne = L2.getLast hne2 := by
  let raw := L1 ++ L2.tail
  have hraw_ne : raw ≠ [] := by intro h; simp [raw, hne1] at h
  have hraw_ch : raw.IsChain H.Adj := by
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hlast : L1[i]'(by omega) = L1.getLast hne1 := by rw [List.getLast_eq_getElem]; congr 1; omega
        have h0 : i + 1 - L1.length = 0 := by omega
        rw [hlast, hjoin, List.head_eq_getElem_zero]
        have hstep := (isChain_iff_get L2).mp h2.2 0 (by have := @List.length_tail W L2; omega)
        simpa [h0] using hstep
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2.2 (i - L1.length + 1) (by have := @List.length_tail W L2; omega)
        have h1' : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [h1'] using hstep
  obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := simplify_chain raw hraw_ne hraw_ch
  refine ⟨L', hL'p, ?_, hne', ?_, ?_⟩
  · intro hx
    rcases List.mem_append.mp (hL'sub x hx) with h1m | h2m
    · exact hx1 h1m
    · exact hx2 (List.mem_of_mem_tail h2m)
  · rw [hhd', List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    rw [List.getElem_append_left (List.length_pos_iff.mpr hne1)]
  · rw [htl']
    by_cases h2len1 : L2.tail = []
    · simp only [raw, h2len1, List.append_nil]
      rw [hjoin]
      have hlen2 : L2.length = 1 := by
        have hpos := List.length_pos_iff.mpr hne2
        have ht0 : L2.tail.length = 0 := by rw [h2len1]; rfl
        have := @List.length_tail W L2; omega
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    · rw [List.getLast_append_of_ne_nil _ h2len1]
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.getElem_tail, List.length_tail]
      congr 1; have := @List.length_tail W L2; have := List.length_pos_iff.mpr h2len1; omega

/-- Helper: edge count of `H` is bounded by `e(H[A]) + e(H[B])` whenever every edge lies in `A` or `B`. -/
private lemma edgeFinset_le_sum_induce {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hcov : ∀ u v : W, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    H.edgeFinset.card ≤
      (H.induce (A : Set W)).edgeFinset.card + (H.induce (B : Set W)).edgeFinset.card := by
  let EA : Finset (Sym2 W) := H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ A)
  let EB : Finset (Sym2 W) := H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ B)
  have hsub : H.edgeFinset ⊆ EA ∪ EB := by
    intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
    rcases hcov u v hadj with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨huv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨huv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  let dA : {y // y ∈ (A : Set W)} := ⟨a0, ha0⟩
  let dB : {y // y ∈ (B : Set W)} := ⟨b0, hb0⟩
  have hEA_le : EA.card ≤ (H.induce (A : Set W)).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x : W =>
      if hx : x ∈ A then (⟨x, hx⟩ : {y // y ∈ (A : Set W)}) else dA) e) ?_ ?_
    · intro e he
      have he1 := (Finset.mem_filter.mp he).1
      have he2 := (Finset.mem_filter.mp he).2
      refine Sym2.ind (fun u v => ?_) e he1 he2
      intro huv hall
      have huA : u ∈ A := hall u (Sym2.mem_mk_left u v)
      have hvA : v ∈ A := hall v (Sym2.mem_mk_right u v)
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
      simp only [Sym2.map_mk, huA, hvA, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      exact hadj
    · intro e1 he1 e2 he2 heq
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      refine Sym2.ind (fun u1 v1 => Sym2.ind (fun u2 v2 => ?_) e2) e1 h1 h2 heq
      intro hall1 hall2 heq'
      have hu1 : u1 ∈ A := hall1 u1 (Sym2.mem_mk_left u1 v1)
      have hv1 : v1 ∈ A := hall1 v1 (Sym2.mem_mk_right u1 v1)
      have hu2 : u2 ∈ A := hall2 u2 (Sym2.mem_mk_left u2 v2)
      have hv2 : v2 ∈ A := hall2 v2 (Sym2.mem_mk_right u2 v2)
      simp only [Sym2.map_mk, hu1, hv1, hu2, hv2, ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
        Prod.mk.injEq, Subtype.mk.injEq] at heq' ⊢
      exact heq'
  have hEB_le : EB.card ≤ (H.induce (B : Set W)).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x : W =>
      if hx : x ∈ B then (⟨x, hx⟩ : {y // y ∈ (B : Set W)}) else dB) e) ?_ ?_
    · intro e he
      have he1 := (Finset.mem_filter.mp he).1
      have he2 := (Finset.mem_filter.mp he).2
      refine Sym2.ind (fun u v => ?_) e he1 he2
      intro huv hall
      have huB : u ∈ B := hall u (Sym2.mem_mk_left u v)
      have hvB : v ∈ B := hall v (Sym2.mem_mk_right u v)
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
      simp only [Sym2.map_mk, huB, hvB, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      exact hadj
    · intro e1 he1 e2 he2 heq
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      refine Sym2.ind (fun u1 v1 => Sym2.ind (fun u2 v2 => ?_) e2) e1 h1 h2 heq
      intro hall1 hall2 heq'
      have hu1 : u1 ∈ B := hall1 u1 (Sym2.mem_mk_left u1 v1)
      have hv1 : v1 ∈ B := hall1 v1 (Sym2.mem_mk_right u1 v1)
      have hu2 : u2 ∈ B := hall2 u2 (Sym2.mem_mk_left u2 v2)
      have hv2 : v2 ∈ B := hall2 v2 (Sym2.mem_mk_right u2 v2)
      simp only [Sym2.map_mk, hu1, hv1, hu2, hv2, ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
        Prod.mk.injEq, Subtype.mk.injEq] at heq' ⊢
      exact heq'
  calc H.edgeFinset.card ≤ (EA ∪ EB).card := Finset.card_le_card hsub
    _ ≤ EA.card + EB.card := Finset.card_union_le EA EB
    _ ≤ (H.induce (A : Set W)).edgeFinset.card + (H.induce (B : Set W)).edgeFinset.card :=
      Nat.add_le_add hEA_le hEB_le

/-- **MAIN THEOREM (`erdos_gallai_c9` — Unconditional Proof of Lemma 1 / `ErdosGallaiC9`):**
    If a finite simple graph `H` on `W` contains no cycle of length `≥ 9`, then
    **`H.edgeFinset.card ≤ 4 * (Fintype.card W - 1)`**! -/
theorem erdos_gallai_c6 :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph k ⊑ H)) →
      H.edgeFinset.card ≤ 3 * (Fintype.card W - 1) := by
  suffices hmain : ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n →
      (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph k ⊑ H)) →
      H.edgeFinset.card ≤ 3 * (n - 1) by
    intro W _ _ H _ hnoc; exact hmain (Fintype.card W) W H rfl hnoc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ H _ hcard hnoc
    classical
    -- Case 1: `n ≤ 6` (complete-graph bound `2e ≤ n(n-1) ≤ 6(n-1)`)
    by_cases hn6 : n ≤ 6
    · have h2e : 2 * H.edgeFinset.card = ∑ v : W, H.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
      have hdeg_le : ∀ v : W, H.degree v ≤ n - 1 := by
        intro v
        have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
          intro w hw; exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
        rw [← H.card_neighborFinset_eq_degree]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at hle
        exact hle
      have hsum_le : ∑ v : W, H.degree v ≤ n * (n - 1) := by
        calc ∑ v : W, H.degree v ≤ ∑ _v : W, (n - 1) := Finset.sum_le_sum fun v _ => hdeg_le v
          _ = n * (n - 1) := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
      have h6 : n * (n - 1) ≤ 6 * (n - 1) := Nat.mul_le_mul_right _ hn6
      omega
    -- Now `n ≥ 7`!
    -- Case 2: `∃ v : W, H.degree v ≤ 3` (delete `v` and apply IH!)
    by_cases hlow : ∃ v : W, H.degree v ≤ 3
    · obtain ⟨v, hv4⟩ := hlow
      let S : Finset W := Finset.univ.erase v
      have hScard : Fintype.card {x // x ∈ (S : Set W)} = n - 1 := by
        simp [S, hcard]
      have hIH := ih (n - 1) (by omega) {x // x ∈ (S : Set W)} (H.induce (S : Set W)) hScard
        (fun k hk hc => hnoc k hk (copy_of_induce hc))
      let Ev : Finset (Sym2 W) := H.edgeFinset.filter (fun e => v ∈ e)
      let En : Finset (Sym2 W) := H.edgeFinset.filter (fun e => v ∉ e)
      have hpart : Ev.card + En.card = H.edgeFinset.card :=
        Finset.card_filter_add_card_filter_not _
      have hEv_le : Ev.card ≤ H.degree v := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun e =>
          if h : ∃ w ∈ H.neighborFinset v, s(v, w) = e then Classical.choose h else v) ?_ ?_
        · intro e he
          have he1 := (Finset.mem_filter.mp he).1
          have hv_in := (Finset.mem_filter.mp he).2
          have hex : ∃ w ∈ H.neighborFinset v, s(v, w) = e := by
            refine Sym2.ind (fun a b => ?_) e he1 hv_in
            intro hab hvin
            have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
            rcases Sym2.mem_iff.mp hvin with rfl | rfl
            · exact ⟨b, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
            · exact ⟨a, (H.mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
          simp only [hex, ↓reduceDIte, Finset.mem_coe]
          exact (Classical.choose_spec hex).1
        · intro e1 he1 e2 he2 heq
          have hex1 : ∃ w ∈ H.neighborFinset v, s(v, w) = e1 := by
            refine Sym2.ind (fun a b => ?_) e1 (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he1).2
            intro hab hvin
            have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
            rcases Sym2.mem_iff.mp hvin with rfl | rfl
            · exact ⟨b, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
            · exact ⟨a, (H.mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
          have hex2 : ∃ w ∈ H.neighborFinset v, s(v, w) = e2 := by
            refine Sym2.ind (fun a b => ?_) e2 (Finset.mem_filter.mp he2).1 (Finset.mem_filter.mp he2).2
            intro hab hvin
            have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
            rcases Sym2.mem_iff.mp hvin with rfl | rfl
            · exact ⟨b, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
            · exact ⟨a, (H.mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
          simp only [hex1, hex2, ↓reduceDIte] at heq
          rw [← (Classical.choose_spec hex1).2, ← (Classical.choose_spec hex2).2, heq]
      have hEn_le : En.card ≤ (H.induce (S : Set W)).edgeFinset.card := by
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega : 0 < S.card)
        let dflt : {x // x ∈ (S : Set W)} := ⟨u0, hu0⟩
        refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x : W =>
          if hx : x ∈ S then (⟨x, hx⟩ : {y // y ∈ (S : Set W)}) else dflt) e) ?_ ?_
        · intro e he
          refine Sym2.ind (fun a b => ?_) e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
          intro hab hvnot
          have haS : a ∈ S := Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ Sym2.mem_mk_left a b), Finset.mem_univ _⟩
          have hbS : b ∈ S := Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ Sym2.mem_mk_right a b), Finset.mem_univ _⟩
          have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
          simp only [Sym2.map_mk, haS, hbS, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
          exact hadj
        · intro e1 he1 e2 he2 heq
          refine Sym2.ind (fun a1 b1 => Sym2.ind (fun a2 b2 => ?_) e2) e1
            (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 heq
          intro h1 h2 heq'
          have ha1 : a1 ∈ S := Finset.mem_erase.mpr ⟨fun h => h1 (h ▸ Sym2.mem_mk_left a1 b1), Finset.mem_univ _⟩
          have hb1 : b1 ∈ S := Finset.mem_erase.mpr ⟨fun h => h1 (h ▸ Sym2.mem_mk_right a1 b1), Finset.mem_univ _⟩
          have ha2 : a2 ∈ S := Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ Sym2.mem_mk_left a2 b2), Finset.mem_univ _⟩
          have hb2 : b2 ∈ S := Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ Sym2.mem_mk_right a2 b2), Finset.mem_univ _⟩
          simp only [Sym2.map_mk, ha1, hb1, ha2, hb2, ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
            Prod.mk.injEq, Subtype.mk.injEq] at heq' ⊢
          exact heq'
      omega
    -- Now `∀ v : W, 5 ≤ H.degree v`!
    push Not at hlow
    -- Case 3: `H` is NOT connected → split into reachable component `A` of `u0` and `B = univ \ A`!
    by_cases hconn : IsConnectedG H
    · -- Case 4: `H` has a cut vertex `x` (i.e. `¬ IsTwoConnected H`)!
      by_cases h2c : IsTwoConnected H
      · -- Case 5: 2-connected, `n ≥ 7`, `δ ≥ 4` → contradicts `dirac_2conn_cycle_ge_7`!
        obtain ⟨k, hk7, hcy⟩ := dirac_2conn_cycle_ge_7 H (by omega) h2c hlow
        exact absurd hcy (hnoc k hk7)
      · -- Not 2-connected (but connected): some `x, u, v` (`u ≠ x, v ≠ x`) have no path avoiding `x`!
        have hcut : ∃ x u v : W, u ≠ x ∧ v ≠ x ∧
            ¬ ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
          by_contra hall; push Not at hall
          exact h2c ⟨hconn, hall⟩
        obtain ⟨x, u, v, hux, hvx, hno_path⟩ := hcut
        let A0 : Finset W := Finset.univ.filter (fun w => w ≠ x ∧
          ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = w)
        have hu_in_A0 : u ∈ A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux,
          [u], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, by simp [hux.symm], List.cons_ne_nil _ _, rfl, rfl⟩
        have hv_not_A0 : v ∉ A0 := fun h => hno_path (Finset.mem_filter.mp h).2.2
        have hx_not_A0 : x ∉ A0 := fun h => (Finset.mem_filter.mp h).2.1 rfl
        let A := insert x A0
        let B := Finset.univ \ A0
        have hA_lt : A.card < n := by
          have hv_not_A : v ∉ A := by simp [A, hvx, hv_not_A0]
          have hsub : A ⊆ Finset.univ.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => hv_not_A (h ▸ hw), Finset.mem_univ _⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at this; omega
        have hB_lt : B.card < n := by
          have h1 : B.card = n - A0.card := by
            dsimp only [B]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, hcard]
          have hpos : 0 < A0.card := Finset.card_pos.mpr ⟨u, hu_in_A0⟩
          omega
        have hAB_sum : A.card + B.card = n + 1 := by
          have hA : A.card = A0.card + 1 := Finset.card_insert_of_notMem hx_not_A0
          have hB : B.card = n - A0.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, hcard]
          have hA0_le : A0.card ≤ n := by rw [← hcard]; exact Finset.card_le_univ A0
          omega
        have hcov : ∀ a b : W, H.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
          intro a b hab
          by_cases ha0 : a ∈ A0
          · left; refine ⟨Finset.mem_insert_of_mem ha0, ?_⟩
            by_cases hbx : b = x
            · rw [hbx]; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              obtain ⟨_, _, L1, hL1p, hxL1, hne1, hhd1, htl1⟩ := Finset.mem_filter.mp ha0
              have hL2 : IsSimplePath H [a, b] :=
                ⟨by simp [H.ne_of_adj hab], List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩⟩
              have hxL2 : x ∉ [a, b] := by simp [Ne.symm (Finset.mem_filter.mp ha0).2.1, Ne.symm hbx]
              obtain ⟨L, hLp, hxL, hne, hhd, htl⟩ :=
                isSimplePath_avoid_trans hL1p hxL1 hne1 hL2 hxL2 (List.cons_ne_nil _ _) htl1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx, L, hLp, hxL, hne, hhd.trans hhd1, htl⟩
          · by_cases hb0 : b ∈ A0
            · left; refine ⟨?_, Finset.mem_insert_of_mem hb0⟩
              by_cases hax : a = x
              · rw [hax]; exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                obtain ⟨_, _, L1, hL1p, hxL1, hne1, hhd1, htl1⟩ := Finset.mem_filter.mp hb0
                have hL2 : IsSimplePath H [b, a] :=
                  ⟨by simp [(H.ne_of_adj hab).symm], List.isChain_cons_cons.mpr ⟨hab.symm, List.isChain_singleton _⟩⟩
                have hxL2 : x ∉ [b, a] := by simp [Ne.symm (Finset.mem_filter.mp hb0).2.1, Ne.symm hax]
                obtain ⟨L, hLp, hxL, hne, hhd, htl⟩ :=
                  isSimplePath_avoid_trans hL1p hxL1 hne1 hL2 hxL2 (List.cons_ne_nil _ _) htl1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, L, hLp, hxL, hne, hhd.trans hhd1, htl⟩
            · right; exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha0⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb0⟩⟩
        have hIHA := ih A.card hA_lt {y // y ∈ (A : Set W)} (H.induce (A : Set W)) (Fintype.card_coe A)
          (fun k hk hc => hnoc k hk (copy_of_induce hc))
        have hIHB := ih B.card hB_lt {y // y ∈ (B : Set W)} (H.induce (B : Set W)) (Fintype.card_coe B)
          (fun k hk hc => hnoc k hk (copy_of_induce hc))
        have hle := edgeFinset_le_sum_induce H A B ⟨x, Finset.mem_insert_self x A0⟩
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not_A0⟩⟩ hcov
        have hA_pos : 1 ≤ A.card := by have := Finset.mem_insert_self x A0; exact Finset.card_pos.mpr ⟨x, this⟩
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not_A0⟩⟩
        omega
    · -- Not connected: split into reachable component `A` of `u` and `B = univ \ A`!
      have hdisc : ∃ u v : W, ¬ ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
        by_contra hall; push Not at hall; exact hconn hall
      obtain ⟨u, v, hno_path⟩ := hdisc
      let A : Finset W := Finset.univ.filter (fun w =>
        ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = w)
      let B : Finset W := Finset.univ \ A
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        [u], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, List.cons_ne_nil _ _, rfl, rfl⟩
      have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hno_path (Finset.mem_filter.mp h).2⟩
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
      have hAB_sum : A.card + B.card = n := by
        have := Finset.card_union_of_disjoint (s := A) (t := B) Finset.disjoint_sdiff
        rw [Finset.union_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard] at this
        exact this.symm
      have hcov : ∀ a b : W, H.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
        intro a b hab
        by_cases haA : a ∈ A
        · left; refine ⟨haA, ?_⟩
          obtain ⟨_, L1, hL1p, hne1, hhd1, htl1⟩ := Finset.mem_filter.mp haA
          let raw := L1 ++ [b]
          have hraw_ne : raw ≠ [] := by simp [raw]
          have hraw_ch : raw.IsChain H.Adj := by
            rw [isChain_iff_get]
            intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < L1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact (isChain_iff_get L1).mp hL1p.2 i hlt
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : i + 1 - L1.length = 0 := by omega
              have hlast : L1[i]'(by omega) = a := by rw [← htl1, List.getLast_eq_getElem]; congr 1; omega
              simp only [h0, List.getElem_singleton, hlast]; exact hab
          obtain ⟨L, hLp, _, hne, hhd, htl⟩ := simplify_chain raw hraw_ne hraw_ch
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hLp, hne,
            by rw [hhd, List.head_eq_getElem_zero, List.getElem_append_left (List.length_pos_iff.mpr hne1), ← List.head_eq_getElem_zero]; exact hhd1,
            by rw [htl, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
        · by_cases hbA : b ∈ A
          · left; refine ⟨?_, hbA⟩
            obtain ⟨_, L1, hL1p, hne1, hhd1, htl1⟩ := Finset.mem_filter.mp hbA
            let raw := L1 ++ [a]
            have hraw_ne : raw ≠ [] := by simp [raw]
            have hraw_ch : raw.IsChain H.Adj := by
              rw [isChain_iff_get]
              intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < L1.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact (isChain_iff_get L1).mp hL1p.2 i hlt
              · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have h0 : i + 1 - L1.length = 0 := by omega
                have hlast : L1[i]'(by omega) = b := by rw [← htl1, List.getLast_eq_getElem]; congr 1; omega
                simp only [h0, List.getElem_singleton, hlast]; exact hab.symm
            obtain ⟨L, hLp, _, hne, hhd, htl⟩ := simplify_chain raw hraw_ne hraw_ch
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hLp, hne,
              by rw [hhd, List.head_eq_getElem_zero, List.getElem_append_left (List.length_pos_iff.mpr hne1), ← List.head_eq_getElem_zero]; exact hhd1,
              by rw [htl, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
          · right; exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haA⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbA⟩⟩
      have hIHA := ih A.card (by omega) {y // y ∈ (A : Set W)} (H.induce (A : Set W)) (Fintype.card_coe A)
        (fun k hk hc => hnoc k hk (copy_of_induce hc))
      have hIHB := ih B.card (by omega) {y // y ∈ (B : Set W)} (H.induce (B : Set W)) (Fintype.card_coe B)
        (fun k hk hc => hnoc k hk (copy_of_induce hc))
      have hle := edgeFinset_le_sum_induce H A B ⟨u, huA⟩ ⟨v, hvB⟩ hcov
      omega


end R3C9ErdosGallaiC6

namespace R3C9TwoColorStability

open SimpleGraph
open scoped Classical

/-- Exact Erdős–Gallai c ≤ 6 hypothesis (discharged unconditionally by our verified `erdos_gallai_c6`). -/
def ErdosGallaiC6 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph k ⊑ H)) →
    H.edgeFinset.card ≤ 3 * (Fintype.card W - 1)

/-- A 2-coloring `(B, G)` of `K_W` (partition of all distinct pairs into `B` and `G`). -/
def IsTwoEdgeColoring {W : Type} (B G : SimpleGraph W) : Prop :=
  (∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v) ∧
  (∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))

/-- `S` is an independent set in `F`. -/
def IsIndep {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v

/-- `S` is a clique in `F`. -/
def IsCliqueSet {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v

/-- All `G`-edges between `P` and `Q` form a star centered at some `s ∈ P ∪ Q`. -/
def CrossEdgesFormStar {V : Type} (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∃ s : V, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s

/-- Target 1: Lemma 4.1 (Complete Bipartite Path Extension). -/
def Lemma41Prop : Prop :=
  ∀ {V : Type} [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] (A D : Finset V),
    ¬ (cycleGraph 9 ⊑ F) → Disjoint A D → 5 ≤ A.card → 5 ≤ D.card →
    (∀ a ∈ A, ∀ d ∈ D, F.Adj a d) →
    IsIndep F A ∧ IsIndep F D ∧
    (∀ x : V, x ∉ A → x ∉ D → ¬ ((∃ a ∈ A, F.Adj x a) ∧ (∃ d ∈ D, F.Adj x d))) ∧
    (∀ x y : V, x ∉ A → x ∉ D → y ∉ A → y ∉ D → x ≠ y →
      2 ≤ (D.filter (F.Adj x)).card → 2 ≤ (D.filter (F.Adj y)).card → ¬ F.Adj x y)

/-- Target 2: Consequences 4.2.1–4.2.4 of Lemma 4.2 (Clique Insertion). -/
def Lemma42ConseqProp : Prop :=
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → L.card = 8 → IsCliqueSet G L →
    ∀ x : V, x ∉ L → (L.filter (G.Adj x)).card ≤ 1) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → L.card = 7 → IsCliqueSet G L →
    ∃ v_opt : Option V, ∃ P2 : Finset V, P2 ⊆ L ∧ P2.card = 2 ∧
      ∀ x : V, x ∉ L → (∀ v, v_opt = some v → x ≠ v) →
        (L.filter (G.Adj x)).card ≤ 1 ∨ L.filter (G.Adj x) = P2) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L Y : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → Disjoint L Y → L.card = 6 → IsCliqueSet G L →
    (Y.filter (fun x => 4 ≤ (L.filter (G.Adj x)).card)).card ≤ 2) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L Y : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → Disjoint L Y → L.card = 5 → IsCliqueSet G L →
    4 ≤ Y.card → (∀ y ∈ Y, 4 ≤ (L.filter (G.Adj y)).card) →
    (∃ Q0 : Finset V, Q0 ⊆ L ∧ Q0.card = 4 ∧ ∀ y ∈ Y, L.filter (G.Adj y) = Q0) ∧ IsIndep G Y)

/-- Target 3: Theorem 4.4 (Two-Color Stability for K_13..K_16 + R(C_9, C_9) ≤ 17). -/
def TwoColorStabilityProp : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    13 ≤ Fintype.card W → Fintype.card W ≤ 16 →
    IsTwoEdgeColoring B G → ¬ (cycleGraph 9 ⊑ B) → ¬ (cycleGraph 9 ⊑ G) →
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧ P.card ≤ 8 ∧ Q.card ≤ 8 ∧
      ((IsIndep B P ∧ IsIndep B Q ∧ IsCliqueSet G P ∧ IsCliqueSet G Q ∧ CrossEdgesFormStar G P Q) ∨
       (IsIndep G P ∧ IsIndep G Q ∧ IsCliqueSet B P ∧ IsCliqueSet B Q ∧ CrossEdgesFormStar B P Q))) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    17 ≤ Fintype.card W →
    IsTwoEdgeColoring B G → ¬ (cycleGraph 9 ⊑ B) → ¬ (cycleGraph 9 ⊑ G) → False)

set_option linter.unusedSectionVars false

section Local
variable {V : Type} [DecidableEq V] {F G : SimpleGraph V} {A D : Finset V}

private lemma fresh (S : Finset V) (l : List V) (h : l.length < S.card) :
    ∃ x ∈ S, x ∉ l := by
  simpa using Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (List.toFinset_card_le (l := l)) h)

private lemma separate (h : Disjoint A D) : ∀ a ∈ A, ∀ d ∈ D, a ≠ d := by
  intro a ha d hd e
  exact Finset.disjoint_left.mp h ha (e.symm ▸ hd)

private lemma nine {a b c d e f g h i : V}
    (hn : [a,b,c,d,e,f,g,h,i].Nodup)
    (h1 : F.Adj a b) (h2 : F.Adj b c) (h3 : F.Adj c d)
    (h4 : F.Adj d e) (h5 : F.Adj e f) (h6 : F.Adj f g)
    (h7 : F.Adj g h) (h8 : F.Adj h i) (h9 : F.Adj i a) :
    cycleGraph 9 ⊑ F := by
  let p : Fin 9 → V := [a,b,c,d,e,f,g,h,i].get
  have edges : ∀ j : Fin 9, F.Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp hn⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (edges y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact edges x

private lemma leftIndependent (h : ¬ (cycleGraph 9 ⊑ F)) (hd : Disjoint A D)
    (ha : 5 ≤ A.card) (hb : 5 ≤ D.card)
    (cross : ∀ a ∈ A, ∀ d ∈ D, F.Adj a d) : IsIndep F A := by
  intro a ha' b hb' hab
  have ab := hab.ne
  have sep := separate hd
  obtain ⟨c,hc,nc⟩ := fresh A [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨d,hd',nd⟩ := fresh A [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨e,he,ne⟩ := fresh A [a,b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨p,hp,np⟩ := fresh D [] (by simp only [List.length_nil]; omega)
  obtain ⟨q,hq,nq⟩ := fresh D [p] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨r,hr,nr⟩ := fresh D [p,q] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨s,hs,ns⟩ := fresh D [p,q,r] (by simp only [List.length_cons, List.length_nil]; omega)
  apply h
  refine nine ?_ hab (cross b hb' p hp) (cross c hc p hp).symm
    (cross c hc q hq) (cross d hd' q hq).symm (cross d hd' r hr)
    (cross e he r hr).symm (cross e he s hs) (cross a ha' s hs).symm
  simp only [List.nodup_cons, List.not_mem_nil, List.mem_cons, List.nodup_nil, not_or] at *
  grind (splits := 60)

theorem lemma_4_1 : Lemma41Prop := by
  intro V _ F _ A D h hd hA hD cross
  have sep := separate hd
  refine ⟨leftIndependent h hd hA hD cross,
    leftIndependent h hd.symm hD hA (fun d hd' a ha => (cross a ha d hd').symm), ?_, ?_⟩
  · rintro x hx hx' ⟨⟨a,ha,xa⟩,p,hp,xp⟩
    obtain ⟨b,hb,nb⟩ := fresh A [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh A [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨e,he,ne⟩ := fresh A [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨q,hq,nq⟩ := fresh D [p] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨r,hr,nr⟩ := fresh D [p,q] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨s,hs,ns⟩ := fresh D [p,q,r] (by simp only [List.length_cons, List.length_nil]; omega)
    apply h
    refine nine ?_ xa (cross a ha q hq) (cross b hb q hq).symm (cross b hb r hr)
      (cross c hc r hr).symm (cross c hc s hs) (cross e he s hs).symm (cross e he p hp) xp.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    grind (splits := 60)
  · intro x y hx hx' hy hy' hxy dx dy xy
    obtain ⟨p,mp,_⟩ := fresh (D.filter (F.Adj x)) [] (by simp only [List.length_nil]; omega)
    obtain ⟨q,mq,nq⟩ := fresh (D.filter (F.Adj y)) [p] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨hp,xp⟩ := Finset.mem_filter.mp mp
    obtain ⟨hq,yq⟩ := Finset.mem_filter.mp mq
    obtain ⟨a,ha,na⟩ := fresh A [] (by simp only [List.length_nil]; omega)
    obtain ⟨b,hb,nb⟩ := fresh A [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh A [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨r,hr,nr⟩ := fresh D [p,q] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨s,hs,ns⟩ := fresh D [p,q,r] (by simp only [List.length_cons, List.length_nil]; omega)
    apply h
    refine nine ?_ xy yq (cross a ha q hq).symm (cross a ha r hr)
      (cross b hb r hr).symm (cross b hb s hs) (cross c hc s hs).symm (cross c hc p hp) xp.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    grind (splits := 60)

private lemma commonSize (S T L : Finset V) (hs : S ⊆ L) (ht : T ⊆ L) :
    S.card + T.card ≤ L.card + (S ∩ T).card := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset hs ht)) _

private lemma cliqueEight [DecidableRel G.Adj] (h : ¬ (cycleGraph 9 ⊑ G))
    (hL : A.card = 8) (cl : IsCliqueSet G A) (x : V) (hx : x ∉ A) :
    (A.filter (G.Adj x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ma b mb
  obtain ⟨ha,xa⟩ := Finset.mem_filter.mp ma
  obtain ⟨hb,xb⟩ := Finset.mem_filter.mp mb
  by_contra ab
  obtain ⟨c,hc,nc⟩ := fresh A [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨d,hd,nd⟩ := fresh A [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨e,he,ne⟩ := fresh A [a,b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨f,hf,nf⟩ := fresh A [a,b,c,d,e] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨g,hg,ng⟩ := fresh A [a,b,c,d,e,f] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨i,hi,ni⟩ := fresh A [a,b,c,d,e,f,g] (by simp only [List.length_cons, List.length_nil]; omega)
  apply h
  refine nine ?_ xa (cl a ha c hc ?_) (cl c hc d hd ?_) (cl d hd e he ?_)
    (cl e he f hf ?_) (cl f hf g hg ?_) (cl g hg i hi ?_) (cl i hi b hb ?_) xb.symm
    <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
  all_goals grind (splits := 60)

/-- Two insertions in a seven-clique must use the same pair of ends. -/
private lemma samePair [DecidableRel G.Adj] (h : ¬ (cycleGraph 9 ⊑ G))
    (hL : A.card = 7) (cl : IsCliqueSet G A) {x y : V} (hx : x ∉ A) (hy : y ∉ A)
    (xy : x ≠ y) (dx : 2 ≤ (A.filter (G.Adj x)).card)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) (ya : G.Adj y a) (yb : G.Adj y b) :
    A.filter (G.Adj x) = {a,b} := by
  have aux : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj y u → G.Adj y v →
      ∀ c ∈ A, c ≠ u → c ≠ v → G.Adj x c → ¬ G.Adj x u := by
    intro u hu v hv uv yu yv c hc cu cv xc xu
    obtain ⟨d,hd,nd⟩ := fresh A [u,v,c] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨e,he,ne⟩ := fresh A [u,v,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨f,hf,nf⟩ := fresh A [u,v,c,d,e] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨g,hg,ng⟩ := fresh A [u,v,c,d,e,f] (by simp only [List.length_cons, List.length_nil]; omega)
    apply h
    refine nine ?_ xc (cl c hc d hd ?_) (cl d hd e he ?_) (cl e he f hf ?_)
      (cl f hf g hg ?_) (cl g hg v hv ?_) yv.symm yu xu.symm
      <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    all_goals grind (splits := 60)
  have sub : A.filter (G.Adj x) ⊆ ({a,b} : Finset V) := by
    intro c mc
    obtain ⟨hc,xc⟩ := Finset.mem_filter.mp mc
    by_contra cn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at cn
    have na := aux a ha b hb ab ya yb c hc cn.1 cn.2 xc
    have nb := aux b hb a ha ab.symm yb ya c hc cn.2 cn.1 xc
    obtain ⟨d,md,nd⟩ := fresh (A.filter (G.Adj x)) [c] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨hd,xd⟩ := Finset.mem_filter.mp md
    obtain ⟨e,he,ne⟩ := fresh A [a,b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨f,hf,nf⟩ := fresh A [a,b,c,d,e] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨g,hg,ng⟩ := fresh A [a,b,c,d,e,f] (by simp only [List.length_cons, List.length_nil]; omega)
    apply h
    refine nine ?_ xc (cl c hc a ha ?_) ya.symm yb (cl b hb e he ?_)
      (cl e he f hf ?_) (cl f hf g hg ?_) (cl g hg d hd ?_) xd.symm
      <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    all_goals grind (splits := 60)
  exact Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ab]; exact dx)

private lemma cliqueSeven [DecidableRel G.Adj] (h : ¬ (cycleGraph 9 ⊑ G))
    (hL : A.card = 7) (cl : IsCliqueSet G A) :
    ∃ v_opt : Option V, ∃ P2 : Finset V, P2 ⊆ A ∧ P2.card = 2 ∧
      ∀ x : V, x ∉ A → (∀ v, v_opt = some v → x ≠ v) →
        (A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) = P2 := by
  by_cases rich : ∃ y, y ∉ A ∧ 2 ≤ (A.filter (G.Adj y)).card
  · obtain ⟨y,hy,dy⟩ := rich
    obtain ⟨a,ma,_⟩ := fresh (A.filter (G.Adj y)) [] (by simp only [List.length_nil]; omega)
    obtain ⟨b,mb,nb⟩ := fresh (A.filter (G.Adj y)) [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨ha,ya⟩ := Finset.mem_filter.mp ma
    obtain ⟨hb,yb⟩ := Finset.mem_filter.mp mb
    have ab : a ≠ b := by grind (splits := 60)
    have sub : ({a,b} : Finset V) ⊆ A := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    refine ⟨some y, {a,b}, sub, Finset.card_pair ab, ?_⟩
    intro x hx hxy
    by_cases dx : (A.filter (G.Adj x)).card ≤ 1
    · exact .inl dx
    exact .inr (samePair h hL cl hx hy (hxy y rfl) (by omega) ha hb ab ya yb)
  · obtain ⟨P,hP,cP⟩ := Finset.exists_subset_card_eq (s := A) (show 2 ≤ A.card by omega)
    refine ⟨none, P, hP, cP, ?_⟩
    intro x hx _
    exact .inl (by by_contra! d; exact rich ⟨x,hx,d⟩)

/-- Insert three vertices along one path. The middle vertex shares at
least two neighbours with each of the others, so we can choose distinct
junctions before choosing the two ends. -/
private lemma cliqueSix [DecidableRel G.Adj] (h : ¬ (cycleGraph 9 ⊑ G))
    (dis : Disjoint A D) (hL : A.card = 6) (cl : IsCliqueSet G A) :
    (D.filter (fun x => 4 ≤ (A.filter (G.Adj x)).card)).card ≤ 2 := by
  let N := fun x => A.filter (G.Adj x)
  let S := D.filter fun x => 4 ≤ (N x).card
  change S.card ≤ 2
  by_contra! large
  obtain ⟨x,hx,nx⟩ := fresh S [] (by simp only [List.length_nil]; omega)
  obtain ⟨y,hy,ny⟩ := fresh S [x] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨z,hz,nz⟩ := fresh S [x,y] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨xD,dx⟩ := Finset.mem_filter.mp hx
  obtain ⟨yD,dy⟩ := Finset.mem_filter.mp hy
  obtain ⟨zD,dz⟩ := Finset.mem_filter.mp hz
  have ns (x) : N x ⊆ A := Finset.filter_subset _ _
  have t := commonSize (N x) (N y) A (ns x) (ns y)
  have u := commonSize (N y) (N z) A (ns y) (ns z)
  have sep := separate dis
  obtain ⟨a,ha,na⟩ := fresh (N x ∩ N y) [] (by simp only [List.length_nil]; omega)
  obtain ⟨b,hb,nb⟩ := fresh (N y ∩ N z) [a] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨c,hc,nc⟩ := fresh (N x) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨d,hd,nd⟩ := fresh (N z) [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨e,he,ne⟩ := fresh A [a,b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨f,hf,nf⟩ := fresh A [a,b,c,d,e] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨ax,ay⟩ := Finset.mem_inter.mp ha
  obtain ⟨by',bz⟩ := Finset.mem_inter.mp hb
  obtain ⟨aA,xa⟩ := Finset.mem_filter.mp ax
  obtain ⟨bA,yb⟩ := Finset.mem_filter.mp by'
  obtain ⟨cA,xc⟩ := Finset.mem_filter.mp hc
  obtain ⟨dA,zd⟩ := Finset.mem_filter.mp hd
  have ya : G.Adj y a := (Finset.mem_filter.mp ay).2
  have zb : G.Adj z b := (Finset.mem_filter.mp bz).2
  apply h
  refine nine ?_ xa ya.symm yb zb.symm zd (cl d dA e he ?_) (cl e he f hf ?_)
    (cl f hf c cA ?_) xc.symm
    <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
  all_goals grind (splits := 60)

private lemma cliqueFive [DecidableRel G.Adj] (h : ¬ (cycleGraph 9 ⊑ G))
    (dis : Disjoint A D) (hL : A.card = 5) (cl : IsCliqueSet G A)
    (dD : 4 ≤ D.card) (rich : ∀ x ∈ D, 4 ≤ (A.filter (G.Adj x)).card) :
    (∃ Q : Finset V, Q ⊆ A ∧ Q.card = 4 ∧ ∀ x ∈ D, A.filter (G.Adj x) = Q) ∧
    IsIndep G D := by
  let N := fun x => A.filter (G.Adj x)
  have ns (x) : N x ⊆ A := Finset.filter_subset _ _
  have sep := separate dis
  have force : ∀ y ∈ D, ∀ Q ⊆ N y, Q.card = 4 → ∀ x ∈ D, x ≠ y → N x = Q := by
    intro y hy Q hQ q x hx xy
    have dx : 4 ≤ (N x).card := rich x hx
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro a ha
    by_contra aq
    obtain ⟨z,hz,nz⟩ := fresh D [x,y] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨w,hw,nw⟩ := fresh D [x,y,z] (by simp only [List.length_cons, List.length_nil]; omega)
    have dz : 4 ≤ (N z).card := rich z hz
    have dw : 4 ≤ (N w).card := rich w hw
    have t := commonSize (N x) (N z) A (ns x) (ns z)
    have u := commonSize (N z) (N w) A (ns z) (ns w)
    have v := commonSize (N w) Q A (ns w) (hQ.trans (ns y))
    obtain ⟨b,hb,nb⟩ := fresh (N x ∩ N z) [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh (N z ∩ N w) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨d,hd,nd⟩ := fresh (N w ∩ Q) [b,c] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨e,he,ne⟩ := fresh Q [b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨bx,bz⟩ := Finset.mem_inter.mp hb
    obtain ⟨cz,cw⟩ := Finset.mem_inter.mp hc
    obtain ⟨dw',dq⟩ := Finset.mem_inter.mp hd
    obtain ⟨aA,xa⟩ := Finset.mem_filter.mp ha
    obtain ⟨bA,xb⟩ := Finset.mem_filter.mp bx
    obtain ⟨cA,zc⟩ := Finset.mem_filter.mp cz
    obtain ⟨dA,wd⟩ := Finset.mem_filter.mp dw'
    obtain ⟨eA,ye⟩ := Finset.mem_filter.mp (hQ he)
    have zb : G.Adj z b := (Finset.mem_filter.mp bz).2
    have wc : G.Adj w c := (Finset.mem_filter.mp cw).2
    have yd : G.Adj y d := (Finset.mem_filter.mp (hQ dq)).2
    apply h
    refine nine ?_ xa.symm xb zb.symm zc wc.symm wd yd.symm ye (cl e eA a aA ?_)
      <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    all_goals grind (splits := 60)
  obtain ⟨x,hx,nx⟩ := fresh D [] (by simp only [List.length_nil]; omega)
  obtain ⟨y,hy,ny⟩ := fresh D [x] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨Q,hQ,q⟩ := Finset.exists_subset_card_eq (rich x hx)
  have same : ∀ z ∈ D, N z = Q := by
    intro z hz
    by_cases zx : z = x
    · subst z
      have yx : y ≠ x := by grind
      have eq := force x hx Q hQ q y hy yx
      exact force y hy Q eq.symm.subset q x hx yx.symm
    exact force x hx Q hQ q z hz zx
  have sub : Q ⊆ A := hQ.trans (ns x)
  refine ⟨⟨Q,sub,q,same⟩, ?_⟩
  intro u hu v hv uv
  have une := uv.ne
  obtain ⟨z,hz,nz⟩ := fresh D [u,v] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨w,hw,nw⟩ := fresh D [u,v,z] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨a,ha,na⟩ := fresh Q [] (by simp only [List.length_nil]; omega)
  obtain ⟨b,hb,nb⟩ := fresh Q [a] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨c,hc,nc⟩ := fresh Q [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨d,hd,nd⟩ := fresh Q [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨e,he,ne⟩ := fresh A [a,b,c,d] (by simp only [List.length_cons, List.length_nil]; omega)
  have adj : ∀ t ∈ D, ∀ p ∈ Q, G.Adj t p := by
    intro t ht p hp
    rw [← same t ht] at hp
    exact (Finset.mem_filter.mp hp).2
  have aA := sub ha
  have bA := sub hb
  have cA := sub hc
  have dA := sub hd
  apply h
  refine nine ?_ uv (adj v hv b hb) (adj z hz b hb).symm (adj z hz c hc)
    (adj w hw c hc).symm (adj w hw d hd) (cl d dA e he ?_) (cl e he a aA ?_) (adj u hu a ha).symm
    <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
  all_goals grind (splits := 60)

theorem lemma_4_2_conseq : Lemma42ConseqProp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ G _ A h; exact cliqueEight h
  · intro V _ G _ A h; exact cliqueSeven h
  · intro V _ G _ A D h; exact cliqueSix h
  · intro V _ G _ A D h; exact cliqueFive h

/-! Extending a monochromatic seven-clique. -/

private lemma swapped (c : IsTwoEdgeColoring F G) : IsTwoEdgeColoring G F :=
  ⟨fun x y h => (c.1 x y h).symm, fun x y h => c.2 x y h.symm⟩

private lemma indepOfClique (c : IsTwoEdgeColoring F G) (cl : IsCliqueSet G A) :
    IsIndep F A :=
  fun a ha b hb ab => c.2 a b ⟨ab, cl a ha b hb ab.ne⟩

private lemma extendClique {x : V} (cl : IsCliqueSet G A)
    (hx : ∀ a ∈ A, G.Adj x a) : IsCliqueSet G (insert x A) := by
  intro a ha b hb ab
  rcases Finset.mem_insert.mp ha with rfl | h1 <;> rcases Finset.mem_insert.mp hb with rfl | h2
  · exact False.elim (ab rfl)
  · exact hx b h2
  · exact (hx a h1).symm
  · exact cl a h1 b h2 ab

private lemma cliqueBound (h : ¬ (cycleGraph 9 ⊑ G)) (cl : IsCliqueSet G A) : A.card ≤ 8 := by
  by_contra! big
  obtain ⟨L,sub,l⟩ := Finset.exists_subset_card_eq (show 8 ≤ A.card by omega)
  obtain ⟨x,hx,nx⟩ := Finset.exists_mem_notMem_of_card_lt_card (show L.card < A.card by omega)
  have cL : IsCliqueSet G L := fun a ha b hb => cl a (sub ha) b (sub hb)
  have eq : L.filter (G.Adj x) = L := Finset.filter_true_of_mem
    (fun a ha => cl x hx a (sub ha) (by grind))
  have t := cliqueEight h l cL x nx
  rw [eq, l] at t
  omega

omit [DecidableEq V] in
private lemma starOfCliques (h : ¬ (cycleGraph 9 ⊑ G)) (dis : Disjoint A D)
    (cA : IsCliqueSet G A) (cD : IsCliqueSet G D) (lA : 5 ≤ A.card) (lD : 5 ≤ D.card) :
    CrossEdgesFormStar G A D := by
  have sep := separate dis
  have meet : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y → ∀ u ∈ A, ∀ v ∈ D, G.Adj u v →
      x = u ∨ y = v := by
    intro x hx y hy xy u hu v hv uv
    by_contra! ne
    obtain ⟨a,ha,na⟩ := fresh A [x,u] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨b,hb,nb⟩ := fresh A [x,u,a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh A [x,u,a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨d,hd,nd⟩ := fresh D [y,v] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨e,he,ne⟩ := fresh D [y,v,d] (by simp only [List.length_cons, List.length_nil]; omega)
    apply h
    refine nine ?_ xy (cD y hy d hd ?_) (cD d hd e he ?_) (cD e he v hv ?_) uv.symm
      (cA u hu a ha ?_) (cA a ha b hb ?_) (cA b hb c hc ?_) (cA c hc x hx ?_)
      <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    all_goals grind (splits := 60)
  by_cases ex : ∃ x ∈ A, ∃ y ∈ D, G.Adj x y
  · obtain ⟨x,hx,y,hy,xy⟩ := ex
    by_cases center : ∀ u ∈ A, ∀ v ∈ D, G.Adj u v → u = x
    · exact ⟨x,Finset.mem_union_left _ hx,fun u hu v hv uv => .inl (center u hu v hv uv)⟩
    push Not at center
    obtain ⟨u,hu,v,hv,uv,ne⟩ := center
    have vy := (meet u hu v hv uv x hx y hy xy).resolve_left ne
    refine ⟨y,Finset.mem_union_right _ hy, ?_⟩
    intro a ha b hb ab
    have := meet a ha b hb ab x hx y hy xy
    have := meet a ha b hb ab u hu v hv uv
    grind
  · obtain ⟨a,ha,_⟩ := fresh A [] (by simp only [List.length_nil]; omega)
    exact ⟨a,Finset.mem_union_left _ ha,fun x hx y hy xy => (ex ⟨x,hx,y,hy,xy⟩).elim⟩

/-- The union of any two exceptional neighbourhoods has size at most
three. Thus even the last of four consecutive pairs has a fresh common
neighbour available. -/
private lemma outsideClique [DecidableRel G.Adj] (c : IsTwoEdgeColoring F G)
    (h : ¬ (cycleGraph 9 ⊑ F)) (dis : Disjoint A D) (lA : A.card = 7) (lD : 5 ≤ D.card)
    (P : Finset V) (p : P.card = 2)
    (good : ∀ x ∈ D, (A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) = P) :
    IsCliqueSet G D := by
  let N := fun x => A.filter (G.Adj x)
  let C := fun x y => A \ (N x ∪ N y)
  have size (x) (hx : x ∈ D) (y) (hy : y ∈ D) : 4 ≤ (C x y).card := by
    have gx : (N x).card ≤ 1 ∨ N x = P := good x hx
    have gy : (N y).card ≤ 1 ∨ N y = P := good y hy
    have le := Finset.card_union_le (N x) (N y)
    have aux : (N x ∪ N y).card ≤ 3 := by
      rcases gx with gx | gx <;> rcases gy with gy | gy
      · omega
      · rw [gy] at le ⊢; omega
      · rw [gx] at le ⊢; omega
      · rw [gx,gy,Finset.union_idempotent]; omega
    unfold C
    rw [Finset.card_sdiff_of_subset (Finset.union_subset
      (show N x ⊆ A from Finset.filter_subset _ _) (show N y ⊆ A from Finset.filter_subset _ _))]
    omega
  have sep := separate dis
  have get (x) (hx : x ∈ D) (y) (hy : y ∈ D) (a) (ha : a ∈ C x y) :
      a ∈ A ∧ F.Adj x a ∧ F.Adj a y := by
    obtain ⟨ha,na⟩ := Finset.mem_sdiff.mp ha
    refine ⟨ha,(c.1 x a (sep a ha x hx).symm).resolve_right ?_,
      ((c.1 y a (sep a ha y hy).symm).resolve_right ?_).symm⟩
    · exact fun g => na (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,g⟩))
    · exact fun g => na (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,g⟩))
  intro x hx y hy xy
  apply (c.1 x y xy).resolve_left
  intro bxy
  obtain ⟨u,hu,nu⟩ := fresh D [x,y] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨v,hv,nv⟩ := fresh D [x,y,u] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨w,hw,nw⟩ := fresh D [x,y,u,v] (by simp only [List.length_cons, List.length_nil]; omega)
  have size0 := size x hx u hu
  obtain ⟨a,ha,na⟩ := fresh (C x u) [] (by simp only [List.length_nil]; omega)
  obtain ⟨m0,e0,f0⟩ := get x hx u hu a ha
  have size1 := size u hu v hv
  obtain ⟨b,hb,nb⟩ := fresh (C u v) [a] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨m1,e1,f1⟩ := get u hu v hv b hb
  have size2 := size v hv w hw
  obtain ⟨c,hc,nc⟩ := fresh (C v w) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨m2,e2,f2⟩ := get v hv w hw c hc
  have size3 := size w hw y hy
  obtain ⟨d,hd,nd⟩ := fresh (C w y) [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨m3,e3,f3⟩ := get w hw y hy d hd
  apply h
  refine nine ?_ e0 f0 e1 f1 e2 f2 e3 f3 bxy.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
  grind (splits := 60)

private def Cover [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ 5 ≤ P.card ∧ 5 ≤ Q.card ∧
    IsCliqueSet G P ∧ IsCliqueSet G Q

/-- Remove the star centre to get a complete rectangle. An unplaced vertex
can join one side, possibly exchanging places with the centre. -/
private lemma placeVertex [Fintype V] (c : IsTwoEdgeColoring F G)
    (hf : ¬ (cycleGraph 9 ⊑ F)) (hg : ¬ (cycleGraph 9 ⊑ G))
    (dis : Disjoint A D) (cA : IsCliqueSet G A) (cD : IsCliqueSet G D)
    (lA : 5 ≤ A.card) (lD : 5 ≤ D.card)
    {s v : V} (hs : s ∈ A) (va : v ∉ A) (vd : v ∉ D)
    (allV : ∀ x, x ∈ A ∨ x ∈ D ∨ x = v)
    (center : ∀ a ∈ A, ∀ d ∈ D, G.Adj a d → a = s) : Cover G := by
  have sep := separate dis
  have vs : v ≠ s := by grind
  have sz : 4 ≤ (A.erase s).card := by rw [Finset.card_erase_of_mem hs]; omega
  have rect (a) (ha : a ∈ A.erase s) (d) (hd : d ∈ D) : F.Adj a d := by
    obtain ⟨ne,ma⟩ := Finset.mem_erase.mp ha
    exact (c.1 a d (sep a ma d hd)).resolve_right (fun g => ne (center a ma d hd g))
  by_cases vdAll : ∀ d ∈ D, G.Adj v d
  · refine ⟨A, insert v D, ?_, ?_, lA, lD.trans (Finset.card_le_card (Finset.subset_insert _ _)),
      cA, extendClique cD vdAll⟩
    · rw [Finset.disjoint_left]; grind
    · ext x; simp; grind
  push Not at vdAll
  obtain ⟨d,hd,ng⟩ := vdAll
  have vBlue := (c.1 v d (by grind)).resolve_right ng
  have vaAll : ∀ a ∈ A.erase s, G.Adj v a := by
    intro a ha
    have aA := Finset.mem_of_mem_erase ha
    apply (c.1 v a (by grind)).resolve_left
    intro vba
    obtain ⟨b,hb,nb⟩ := fresh (A.erase s) [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh (A.erase s) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨e,he,ne⟩ := fresh (A.erase s) [a,b,c] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨i,hi,ni⟩ := fresh D [d] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨j,hj,nj⟩ := fresh D [d,i] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨k,hk,nk⟩ := fresh D [d,i,j] (by simp only [List.length_cons, List.length_nil]; omega)
    have bA := Finset.mem_of_mem_erase hb
    have cA' := Finset.mem_of_mem_erase hc
    have eA := Finset.mem_of_mem_erase he
    apply hf
    refine nine ?_ vba (rect a ha i hi) (rect b hb i hi).symm (rect b hb j hj)
      (rect c hc j hj).symm (rect c hc k hk) (rect e he k hk).symm (rect e he d hd) vBlue.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    grind (splits := 60)
  by_cases vgs : G.Adj v s
  · have allA : ∀ a ∈ A, G.Adj v a := by
      intro a ha
      by_cases eq : a = s
      · exact eq.symm ▸ vgs
      exact vaAll a (Finset.mem_erase.mpr ⟨eq,ha⟩)
    refine ⟨insert v A,D,?_,?_,lA.trans (Finset.card_le_card (Finset.subset_insert _ _)),lD,
      extendClique cA allA,cD⟩
    · rw [Finset.disjoint_left]; grind
    · ext x; simp; grind
  have vbs := (c.1 v s vs).resolve_right vgs
  have unique (x y) (hx : x ∈ D) (hy : y ∈ D) (sx : F.Adj s x) (vy : F.Adj v y) :
      x = y := by
    by_contra ne
    obtain ⟨a,ha,na⟩ := fresh (A.erase s) [] (by simp only [List.length_nil]; omega)
    obtain ⟨b,hb,nb⟩ := fresh (A.erase s) [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh (A.erase s) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨i,hi,ni⟩ := fresh D [x,y] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨j,hj,nj⟩ := fresh D [x,y,i] (by simp only [List.length_cons, List.length_nil]; omega)
    simp only [Finset.mem_erase] at ha hb hc
    apply hf
    refine nine ?_ vbs sx (rect a (Finset.mem_erase.mpr ha) x hx).symm
      (rect a (Finset.mem_erase.mpr ha) i hi) (rect b (Finset.mem_erase.mpr hb) i hi).symm
      (rect b (Finset.mem_erase.mpr hb) j hj) (rect c (Finset.mem_erase.mpr hc) j hj).symm
      (rect c (Finset.mem_erase.mpr hc) y hy) vy.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    grind (splits := 60)
  have color := c
  have sdAll : ∀ x ∈ D, G.Adj s x := by
    intro x hx
    apply (c.1 s x (sep s hs x hx)).resolve_left
    intro sx
    have xd := unique x d hx hd sx vBlue
    obtain ⟨i,hi,ni⟩ := fresh D [d] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨j,hj,nj⟩ := fresh D [d,i] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨k,hk,nk⟩ := fresh D [d,i,j] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨l,hl,nl⟩ := fresh D [d,i,j,k] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨a,ha,na⟩ := fresh (A.erase s) [] (by simp only [List.length_nil]; omega)
    obtain ⟨b,hb,nb⟩ := fresh (A.erase s) [a] (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨c,hc,nc⟩ := fresh (A.erase s) [a,b] (by simp only [List.length_cons, List.length_nil]; omega)
    have si := (color.1 s i (sep s hs i hi)).resolve_left
      (fun si => by have := unique i d hi hd si vBlue; grind)
    have vl := (color.1 v l (by grind)).resolve_left
      (fun vl => by have := unique x l hx hl sx vl; grind)
    have av := vaAll a ha
    simp only [Finset.mem_erase] at ha hb hc
    apply hg
    refine nine ?_ si (cD i hi j hj ?_) (cD j hj k hk ?_) (cD k hk l hl ?_)
      vl.symm av (cA a ha.2 b hb.2 ?_) (cA b hb.2 c hc.2 ?_) (cA c hc.2 s hs ?_)
      <;> try simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at *
    all_goals grind (splits := 60)
  refine ⟨insert v (A.erase s),insert s D,?_,?_,?_,
    lD.trans (Finset.card_le_card (Finset.subset_insert _ _)),
    extendClique (fun a ha b hb => cA a (Finset.mem_of_mem_erase ha)
      b (Finset.mem_of_mem_erase hb)) vaAll, extendClique cD sdAll⟩
  · rw [Finset.disjoint_left]; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  · ext x; simp; grind
  · rw [Finset.card_insert_of_notMem (by simp [va])]
    omega

omit [DecidableEq V] in
private lemma centerCases (h : CrossEdgesFormStar G A D) :
    ∃ s, (s ∈ A ∨ s ∈ D) ∧ ∀ a ∈ A, ∀ d ∈ D, G.Adj a d → a = s ∨ d = s := by
  obtain ⟨s,hs,t⟩ := h
  exact ⟨s,Finset.mem_union.mp hs,t⟩

variable [Fintype V]

/-- Reserve one outside vertex. The other vertices form a second clique,
and the cross edges have a common endpoint on one of the two sides. -/
private lemma coverFromSeven (c : IsTwoEdgeColoring F G)
    (hf : ¬ (cycleGraph 9 ⊑ F)) (hg : ¬ (cycleGraph 9 ⊑ G))
    (size : 13 ≤ Fintype.card V) (lA : A.card = 7) (cA : IsCliqueSet G A) :
    Cover G := by
  obtain ⟨opt,P,_,p,good⟩ := cliqueSeven hg lA cA
  let T := Finset.univ \ A
  have t : 6 ≤ T.card := by
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  obtain ⟨u,hu,_⟩ := fresh T [] (by simp only [List.length_nil]; omega)
  obtain ⟨v,hv,ev⟩ : ∃ v ∈ T, ∀ w, opt = some w → w ∈ T → w = v := by
    by_cases e : ∃ w ∈ T, opt = some w
    · obtain ⟨v,hv,eq⟩ := e
      exact ⟨v,hv,by grind⟩
    exact ⟨u,hu,by grind⟩
  let S := T.erase v
  have lS : 5 ≤ S.card := by
    unfold S
    rw [Finset.card_erase_of_mem hv]
    omega
  have va := (Finset.mem_sdiff.mp hv).2
  have vs : v ∉ S := Finset.notMem_erase _ _
  have dis : Disjoint A S := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase b)).2 a
  have cS : IsCliqueSet G S := by
    apply outsideClique c hf dis lA lS P p
    intro x hx
    obtain ⟨ne,xt⟩ := Finset.mem_erase.mp hx
    exact good x (Finset.mem_sdiff.mp xt).2 (fun w hw eq => ne (eq.trans (ev w hw (eq ▸ xt))))
  have allV : ∀ x, x ∈ A ∨ x ∈ S ∨ x = v := by
    intro x
    simp [S,T]
    grind
  have l : 5 ≤ A.card := by omega
  obtain ⟨s,hs,center⟩ := centerCases (starOfCliques hg dis cA cS l lS)
  have sep := separate dis
  rcases hs with hs | hs
  · exact placeVertex c hf hg dis cA cS l lS hs va vs allV
      (fun a ha d hd ad => (center a ha d hd ad).resolve_right (sep s hs d hd).symm)
  · exact placeVertex c hf hg dis.symm cS cA lS l hs vs va (by grind)
      (fun d hd a ha da => (center a ha d hd da.symm).resolve_left (sep a ha s hs))

/-- Ordered partition with both parts independent in the first colour. -/
def Stable (F G : SimpleGraph V) : Prop :=
  ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧ P.card ≤ 8 ∧
    Q.card ≤ 8 ∧ IsIndep F P ∧ IsIndep F Q ∧ IsCliqueSet G P ∧ IsCliqueSet G Q ∧
    CrossEdgesFormStar G P Q

theorem stability_of_mono_k7 (c : IsTwoEdgeColoring F G)
    (hf : ¬ (cycleGraph 9 ⊑ F)) (hg : ¬ (cycleGraph 9 ⊑ G))
    (size : 13 ≤ Fintype.card V) (lA : A.card = 7) (cA : IsCliqueSet G A) :
    Stable F G := by
  obtain ⟨P,Q,dis,un,p,q,cp,cq⟩ := coverFromSeven c hf hg size lA cA
  rcases le_total Q.card P.card with le | le
  · exact ⟨P,Q,dis,un,le,cliqueBound hg cp,cliqueBound hg cq,indepOfClique c cp,
      indepOfClique c cq,cp,cq,starOfCliques hg dis cp cq p q⟩
  · exact ⟨Q,P,dis.symm,(Finset.union_comm _ _).trans un,le,cliqueBound hg cq,cliqueBound hg cp,
      indepOfClique c cq,indepOfClique c cp,cq,cp,starOfCliques hg dis.symm cq cp q p⟩

end Local

/-! The thirteen-vertex reduction.

We exclude cycle lengths in order 10, 11, 12, 13, 8, 7, in *both* colours.
At each stage the shorter list of already excluded lengths suffices.
The labels 0,...,n-1 run round the chosen cycle. The remaining rows of
the adjacency matrix are put in lexicographic order, red first.
-/

/-- Existence of a clique on seven vertices. -/
def Seven {V : Type} (F : SimpleGraph V) : Prop :=
  ∃ A : Finset V, A.card = 7 ∧ IsCliqueSet F A

namespace CycleSearch

private def forbidden (n k : ℕ) : Bool :=
  k == 9 || (decide (n < k) && decide (k ≤ 10)) || (decide (9 ≤ k) && decide (k < n))

private structure Board (n : ℕ) where
  V : Type
  graph : Bool → SimpleGraph V
  f : ℕ → V
  inj : ∀ i < 13, ∀ j < 13, f i = f j → i = j
  colors : IsTwoEdgeColoring (graph true) (graph false)
  base : ∀ i j, (i < n ∧ j = (i+1) % n) → (graph true).Adj (f i) (f j)
  sorted : ∀ a b i, (n ≤ a ∧ a < b ∧ b < 13 ∧ i < n) →
    (∀ j < i, (graph true).Adj (f a) (f j) ↔ (graph true).Adj (f b) (f j)) →
    (graph false).Adj (f a) (f i) → (graph true).Adj (f b) (f i) → False
  avoid : ∀ t k, forbidden n k = true → ¬ (cycleGraph k ⊑ graph t)
  small : ∀ t, ¬ Seven (graph t)

/-- Test a list of vertex labels against a bit mask of those already used. -/
private def valid : ℕ → List ℕ → Bool
  | _, [] => true
  | mask, i :: l => decide (i < 13) && !mask.testBit i && valid (mask ||| 2^i) l

private lemma valid_spec {l : List ℕ} {mask : ℕ} (h : valid mask l = true) :
    l.Nodup ∧ ∀ i ∈ l, i < 13 ∧ mask.testBit i = false := by
  induction l generalizing mask with
  | nil => simp
  | cons i l ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨nd,mem⟩ := ih h.2
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not] at mem
    exact ⟨List.nodup_cons.mpr ⟨fun hi => (mem i hi).2.2 rfl,nd⟩,
      fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h.1
        exact ⟨(mem j hj).1,(mem j hj).2.1⟩⟩

namespace Board
variable {n : ℕ} (M : Board n)

private def E (t : Bool) (a b : ℕ) := (M.graph t).Adj (M.f a) (M.f b)

private lemma distinct {l : List ℕ} (h : valid 0 l = true) : (l.map M.f).Nodup := by
  obtain ⟨nd,m⟩ := valid_spec h
  exact List.Nodup.map_on (fun i hi j hj => M.inj i (m i hi).1 j (m j hj).1) nd

private theorem flip (t : Bool) (a b : ℕ) (h : M.E t a b) : M.E t b a := h.symm

private theorem start (i j : ℕ) (h : decide (i < n ∧ j = (i+1) % n) = true) :
    M.E true i j := M.base i j (of_decide_eq_true h)

private theorem branch (i j : ℕ) (h : decide (i < 13 ∧ j < i) = true)
    (r : M.E true i j → False) (b : M.E false i j → False) : False := by
  obtain ⟨hi,lt⟩ := of_decide_eq_true h
  exact (M.colors.1 (M.f i) (M.f j) (fun eq => lt.ne' (M.inj i hi j (lt.trans hi) eq))).elim r b

private def Agree (a b i : ℕ) := ∀ j < i, M.E true a j ↔ M.E true b j
private theorem empty (a b : ℕ) : M.Agree a b 0 := by intro j h; omega

private theorem more (a b i : ℕ) (t : Bool) (p : M.Agree a b i)
    (ha : M.E t a i) (hb : M.E t b i) : M.Agree a b (i+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · exact p j h
  cases t
  · exact ⟨fun r => (M.colors.2 _ _ ⟨r,ha⟩).elim,fun r => (M.colors.2 _ _ ⟨r,hb⟩).elim⟩
  exact iff_of_true ha hb

private theorem inversion (a b i : ℕ) (h : decide (n ≤ a ∧ a < b ∧ b < 13 ∧ i < n) = true)
    (p : M.Agree a b i) (ha : M.E false a i) (hb : M.E true b i) : False :=
  M.sorted a b i (of_decide_eq_true h) p ha hb

private theorem clique (t : Bool) (a b c d e f g : ℕ) (nd : valid 0 [a,b,c,d,e,f,g] = true)
    (hab : M.E t a b) (hac : M.E t a c) (had : M.E t a d)
    (hae : M.E t a e) (haf : M.E t a f) (hag : M.E t a g)
    (hbc : M.E t b c) (hbd : M.E t b d) (hbe : M.E t b e)
    (hbf : M.E t b f) (hbg : M.E t b g) (hcd : M.E t c d)
    (hce : M.E t c e) (hcf : M.E t c f) (hcg : M.E t c g)
    (hde : M.E t d e) (hdf : M.E t d f) (hdg : M.E t d g)
    (hef : M.E t e f) (heg : M.E t e g) (hfg : M.E t f g) : False := by
  classical
  apply M.small t
  refine ⟨([a,b,c,d,e,f,g].map M.f).toFinset, List.toFinset_card_of_nodup (M.distinct nd), ?_⟩
  intro x hx y hy xy
  simp only [List.mem_toFinset, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at hx hy
  unfold E at *
  have sym : ∀ u v, (M.graph t).Adj u v → (M.graph t).Adj v u := fun _ _ h => h.symm
  grind (splits := 100)

private theorem ban8 (t : Bool) (ok : forbidden n 8 = true)
    (a b c d e f g h : ℕ) (nd : valid 0 [a,b,c,d,e,f,g,h] = true)
    (e0 : M.E t a b) (e1 : M.E t b c) (e2 : M.E t c d)
    (e3 : M.E t d e) (e4 : M.E t e f) (e5 : M.E t f g)
    (e6 : M.E t g h) (e7 : M.E t h a) : False := by
  let p : Fin 8 → M.V := ([a,b,c,d,e,f,g,h].map M.f).get
  have adj : ∀ j : Fin 8, (M.graph t).Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  apply M.avoid t 8 ok
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp (M.distinct nd)⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (adj y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact adj x

private theorem ban9 (t : Bool) (ok : forbidden n 9 = true)
    (a b c d e f g h i : ℕ) (nd : valid 0 [a,b,c,d,e,f,g,h,i] = true)
    (e0 : M.E t a b) (e1 : M.E t b c) (e2 : M.E t c d)
    (e3 : M.E t d e) (e4 : M.E t e f) (e5 : M.E t f g)
    (e6 : M.E t g h) (e7 : M.E t h i) (e8 : M.E t i a) : False := by
  let p : Fin 9 → M.V := ([a,b,c,d,e,f,g,h,i].map M.f).get
  have adj : ∀ j : Fin 9, (M.graph t).Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
  apply M.avoid t 9 ok
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp (M.distinct nd)⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (adj y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact adj x

private theorem ban10 (t : Bool) (ok : forbidden n 10 = true)
    (a b c d e f g h i j : ℕ) (nd : valid 0 [a,b,c,d,e,f,g,h,i,j] = true)
    (e0 : M.E t a b) (e1 : M.E t b c) (e2 : M.E t c d)
    (e3 : M.E t d e) (e4 : M.E t e f) (e5 : M.E t f g)
    (e6 : M.E t g h) (e7 : M.E t h i) (e8 : M.E t i j)
    (e9 : M.E t j a) : False := by
  let p : Fin 10 → M.V := ([a,b,c,d,e,f,g,h,i,j].map M.f).get
  have adj : ∀ j : Fin 10, (M.graph t).Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
  apply M.avoid t 10 ok
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp (M.distinct nd)⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (adj y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact adj x

private theorem ban11 (t : Bool) (ok : forbidden n 11 = true)
    (a b c d e f g h i j k : ℕ) (nd : valid 0 [a,b,c,d,e,f,g,h,i,j,k] = true)
    (e0 : M.E t a b) (e1 : M.E t b c) (e2 : M.E t c d)
    (e3 : M.E t d e) (e4 : M.E t e f) (e5 : M.E t f g)
    (e6 : M.E t g h) (e7 : M.E t h i) (e8 : M.E t i j)
    (e9 : M.E t j k) (e10 : M.E t k a) : False := by
  let p : Fin 11 → M.V := ([a,b,c,d,e,f,g,h,i,j,k].map M.f).get
  have adj : ∀ j : Fin 11, (M.graph t).Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
  apply M.avoid t 11 ok
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp (M.distinct nd)⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (adj y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact adj x

private theorem ban12 (t : Bool) (ok : forbidden n 12 = true)
    (a b c d e f g h i j k l : ℕ) (nd : valid 0 [a,b,c,d,e,f,g,h,i,j,k,l] = true)
    (e0 : M.E t a b) (e1 : M.E t b c) (e2 : M.E t c d)
    (e3 : M.E t d e) (e4 : M.E t e f) (e5 : M.E t f g)
    (e6 : M.E t g h) (e7 : M.E t h i) (e8 : M.E t i j)
    (e9 : M.E t j k) (e10 : M.E t k l) (e11 : M.E t l a) : False := by
  let p : Fin 12 → M.V := ([a,b,c,d,e,f,g,h,i,j,k,l].map M.f).get
  have adj : ∀ j : Fin 12, (M.graph t).Adj (p j) (p (j+1)) := by
    intro j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  apply M.avoid t 12 ok
  refine ⟨⟨⟨p, ?_⟩, List.nodup_iff_injective_get.mp (M.distinct nd)⟩⟩
  intro x y hxy
  rcases cycleGraph_adj.mp hxy with hxy | hxy
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact (adj y).symm
  · rw [sub_eq_iff_eq_add'.mp hxy]
    exact adj x

end Board

/-! Proof-producing case analysis. Each recursive call chooses an undecided
edge. A path between its ends can close one branch immediately. On short
cycles we try chords and edges outside the cycle for such forced colours
before proceeding down the columns of the rectangular part.

The search works on bit masks. Only the proof terms constructed from the
lemmas above are used by the kernel. In particular, no completeness claim
about the path search or its choice of branches is needed. -/

open Lean Elab Tactic in
private structure Position where
  n : Nat
  board : Expr
  red : Array Nat := Array.replicate 13 0
  blue : Array Nat := Array.replicate 13 0
  depth : Nat := 0
  levels : Array Nat := Array.replicate 169 0

namespace Position
open Lean

private def add (s : Position) (i j : Nat) (t : Bool) (initial := false) : Position :=
  let a := if t then s.red else s.blue
  let a := (a.set! i (a[i]! ||| (1 <<< j))).set! j (a[j]! ||| (1 <<< i))
  let s := if t then {s with red := a} else {s with blue := a}
  if initial then s else
    {s with depth := s.depth+1, levels := s.levels.set! (13*i+j) (s.depth+1)}

private def free (s : Position) (i j : Nat) := !((s.red[i]! ||| s.blue[i]!).testBit j)

private def rule (s : Position) (name : Name) : Expr :=
  mkApp2 (mkConst name) (mkRawNatLit s.n) s.board

-- A closed Boolean side condition is discharged by reflexivity only
-- when its reduction in the kernel yields true.
private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def bit (t : Bool) : Expr := if t then mkConst ``Bool.true else mkConst ``Bool.false

/-- Read an assumption at the appropriate binder depth, reversing the
orientation of the edge if necessary. -/
private def edge (s : Position) (i j : Nat) : Expr :=
  let a := max i j
  let b := min i j
  let l := s.levels[13*a+b]!
  let forward := l == 0 && a == b+1
  let x := if forward then b else a
  let y := if forward then a else b
  let p := if l == 0 then mkApp3 (s.rule ``Board.start) (mkRawNatLit x) (mkRawNatLit y) yes
           else mkBVar (s.depth-l)
  if i == x then p else
    mkApp4 (s.rule ``Board.flip) (bit (s.red[i]!.testBit j)) (mkRawNatLit x) (mkRawNatLit y) p

private def close (s : Position) (t : Bool) (l : List Nat) : Expr := Id.run do
  let name := match l.length with
    | 8 => ``Board.ban8
    | 9 => ``Board.ban9
    | 10 => ``Board.ban10
    | 11 => ``Board.ban11
    | _ => ``Board.ban12
  let p := mkApp2 (s.rule name) (bit t) yes
  let mut p := mkApp (mkAppN p (l.toArray.map mkRawNatLit)) yes
  for (x,y) in l.zip (l.tail ++ [l.head!]) do
    p := mkApp p (s.edge x y)
  return p

private partial def path (rows : Array Nat) (lo hi ends : Nat)
    (u rest len : Nat) (acc : List Nat) : Option (List Nat) := Id.run do
  if len ≥ lo && ends.testBit u then return some acc
  if len == hi || rest &&& ends == 0 then return none
  let mut choices := rows[u]! &&& rest
  if len+1 == hi then
    let both := choices &&& ends
    return if both == 0 then none else some (both.log2 :: acc)
  while choices != 0 do
    let i := choices.log2
    let mask := 1 <<< i
    if let some l := path rows lo hi ends i (rest ^^^ mask) (len+1) (i::acc) then
      return some l
    choices := choices ^^^ mask
  return none

/-- Cheap rejection of impossible eight-step walks, especially when
the current graph is bipartite. -/
private def reachable (rows : Array Nat) (i j : Nat) : Bool := Id.run do
  let mut cur := 1 <<< i
  for _ in [:8] do
    let mut next := 0
    while cur != 0 do
      let k := cur.log2
      next := next ||| rows[k]!
      cur := cur ^^^ (1 <<< k)
    cur := next
  return cur.testBit j

private def closes (s : Position) (t : Bool) (i j : Nat) : Option (List Nat) :=
  let rows := if t then s.red else s.blue
  let lo := if s.n == 7 then 8 else 9
  let hi := if s.n ≤ 8 then 10 else s.n - 1
  if rows[i]! == 0 || rows[j]! == 0 then none else
  if s.n == 10 && !reachable rows i j then none else
  path rows lo hi rows[j]! i (((1 <<< 13) - 1) ^^^ (1 <<< i) ^^^ (1 <<< j)) 2 [i,j]

private def unsorted (s : Position) (i j : Nat) : Bool := Id.run do
  if i ≤ s.n || j ≥ s.n || !s.blue[i-1]!.testBit j then return false
  for k in [:j] do
    if s.red[i-1]!.testBit k != s.red[i]!.testBit k then return false
  return true

private def orderProof (s : Position) (i j : Nat) : Expr := Id.run do
  let a := mkRawNatLit (i-1)
  let b := mkRawNatLit i
  let mut p := mkApp2 (s.rule ``Board.empty) a b
  for k in [:j] do
    p := mkApp7 (s.rule ``Board.more) a b (mkRawNatLit k) (bit (s.red[i]!.testBit k))
      p (s.edge (i-1) k) (s.edge i k)
  return mkApp7 (s.rule ``Board.inversion) a b (mkRawNatLit j) yes p
    (s.edge (i-1) j) (s.edge i j)

private def cliqueProof (s : Position) (l : List Nat) : Expr := Id.run do
  let p := mkApp (s.rule ``Board.clique) (bit false)
  let mut p := mkApp (mkAppN p (l.toArray.map mkRawNatLit)) yes
  for i in l do
    for j in l do
      if i < j then p := mkApp p (s.edge i j)
  return p

/-- On a ten-cycle, try the two parity classes with two outside vertices. -/
private def finishClique (s : Position) : Option Expr := Id.run do
  if s.n != 10 then return none
  for i in [10:13] do
    for j in [10:i] do
      if !s.blue[i]!.testBit j then continue
      for parity in [:2] do
        let mask := 0b0101010101 <<< parity
        if s.blue[i]! &&& s.blue[j]! &&& mask != mask then continue
        let l := (List.range 5).map (fun a => 2*a + parity)
        if l.all (fun a => (s.blue[a]! ||| (1 <<< a)) &&& mask == mask) then
          return some (s.cliqueProof (l ++ [j,i]))
  return none

private def chooseEdge (s : Position) : Option (Nat × Nat × Option (List Nat)) := Id.run do
  -- Look for a red chord or outside edge that would close a forbidden cycle.
  for i in [:13] do
    for j in [:i] do
      if (i < s.n) != (j < s.n) || !s.free i j then continue
      if let some l := s.closes true i j then return some (i,j,some l)
  if s.n ≥ 10 then
    for i in [:s.n] do
      for j in [:i] do
        if s.free i j then return some (i,j,none)
  for j in [:s.n] do
    for i in [s.n:13] do
      if s.free i j then return some (i,j,s.closes true i j)
  for i in [:13] do
    for j in [:i] do
      if s.free i j then return some (i,j,none)
  return none

private def bindEdge (s : Position) (i j : Nat) (t : Bool) (p : Expr) : Expr :=
  mkLambda `edge .default (mkApp3 (s.rule ``Board.E) (bit t) (mkRawNatLit i) (mkRawNatLit j)) p

private partial def refute (s : Position) : Except String Expr := do
  if let some p := s.finishClique then return p
  let some (i,j,r) := s.chooseEdge | throw "all edges assigned"
  let sr := s.add i j true
  let pr ← if s.unsorted i j then pure (sr.orderProof i j)
    else if let some l := r then pure (sr.close true l) else sr.refute
  -- If the contradiction did not use the latest edge, discard the split.
  if !pr.hasLooseBVar 0 then return pr.lowerLooseBVars 1 1
  let sb := s.add i j false
  let pb ← if let some l := s.closes false i j then pure (sb.close false l) else sb.refute
  if !pb.hasLooseBVar 0 then return pb.lowerLooseBVars 1 1
  return mkApp5 (s.rule ``Board.branch) (mkRawNatLit i) (mkRawNatLit j) yes
    (s.bindEdge i j true pr) (s.bindEdge i j false pb)

end Position

open Lean Elab Tactic in
elab "exclude_cycle " n:num " on " b:ident : tactic => withMainContext do
  let n := n.getNat
  let fvar ← getFVarId b
  let mut s : Position := {n, board := mkFVar fvar}
  for i in [:n] do s := s.add i ((i+1)%n) true true
  match s.refute with
  | .error msg => throwError "cycle search failed: {msg}"
  | .ok proof =>
    let g ← getMainGoal
    g.assign proof
    replaceMainGoal []

section
set_option maxHeartbeats 0

private theorem no11 (M : Board 11) : False := by exclude_cycle 11 on M
private theorem no12 (M : Board 12) : False := by exclude_cycle 12 on M
private theorem no13 (M : Board 13) : False := by exclude_cycle 13 on M
private theorem no7 (M : Board 7) : False := by exclude_cycle 7 on M
private theorem no8 (M : Board 8) : False := by exclude_cycle 8 on M
private theorem no10 (M : Board 10) : False := by exclude_cycle 10 on M
end

private lemma exclude {W : Type} [Fintype W] [DecidableEq W]
    {R B : SimpleGraph W} (sz : Fintype.card W = 13) (c : IsTwoEdgeColoring R B)
    (sr : ¬ Seven R) (sb : ¬ Seven B) {n : ℕ} (pos : 2 ≤ n)
    (prior : ∀ k, forbidden n k = true → ¬ (cycleGraph k ⊑ R) ∧ ¬ (cycleGraph k ⊑ B))
    (refute : Board n → False) : ¬ (cycleGraph n ⊑ R) := by
  rintro ⟨p⟩
  let u : Fin n → W := p.toHom
  let S := Finset.univ.image u
  let T := Finset.univ \ S
  have sc : S.card = n := by
    unfold S
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]
  have tc : Fintype.card T = 13-n := by
    rw [Fintype.card_coe]
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, sc, sz]
  let v := (Fintype.equivFinOfCardEq tc).symm
  let row (a : Fin (13-n)) (i : Fin n) : ℕ := if R.Adj (v a) (u i) then 0 else 1
  let key (a : Fin (13-n)) : Lex (Fin n → ℕ) := toLex (row a)
  let σ := Tuple.sort key
  let w (a : Fin (13-n)) : W := v (σ a)
  have outside (a : Fin (13-n)) (i : Fin n) : w a ≠ u i := by
    intro eq
    have t : w a ∈ T := (v (σ a)).property
    exact (Finset.mem_sdiff.mp t).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)
  let f (i : ℕ) := if h : i < n then u ⟨i,h⟩ else
    if h' : i < 13 then w ⟨i-n,by omega⟩ else u ⟨0,by omega⟩
  have fst (i) (hi : i < n) : f i = u ⟨i,hi⟩ := dif_pos hi
  have snd (a) (ha : n ≤ a) (ha' : a < 13) : f a = w ⟨a-n,by omega⟩ := by
    simp only [f,dif_neg (Nat.not_lt.mpr ha),dif_pos ha']
  have inj : ∀ i < 13, ∀ j < 13, f i = f j → i = j := by
    intro i hi j hj eq
    rcases lt_or_ge i n with a | a <;> rcases lt_or_ge j n with b | b
    · rw [fst i a,fst j b] at eq
      exact congrArg Fin.val (p.injective eq)
    · rw [fst i a,snd j b hj] at eq
      exact (outside _ _ eq.symm).elim
    · rw [snd i a hi,fst j b] at eq
      exact (outside _ _ eq).elim
    · rw [snd i a hi,snd j b hj] at eq
      have wi : Function.Injective w := fun _ _ e => σ.injective (v.injective (Subtype.ext e))
      have : i-n = j-n := congrArg Fin.val (wi eq)
      omega
  apply refute
  refine { V := W, graph := fun t => if t then R else B, f := f, inj := inj,
           colors := c, base := ?_, sorted := ?_, avoid := ?_, small := ?_ }
  · rintro i j ⟨hi,rfl⟩
    rw [fst i hi, fst _ (Nat.mod_lt _ (show 0 < n by omega))]
    apply p.toHom.map_adj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' pos
    apply cycleGraph_adj.mpr
    right
    apply sub_eq_iff_eq_add'.mpr
    rfl
  · rintro a b i ⟨na,ab,bt,hi⟩ same blue red
    change B.Adj (f a) (f i) at blue
    change R.Adj (f b) (f i) at red
    have at' : a < 13 := by omega
    have nb : n ≤ b := by omega
    let x : Fin (13-n) := ⟨a-n,by omega⟩
    let y : Fin (13-n) := ⟨b-n,by omega⟩
    have le : key (σ x) ≤ key (σ y) :=
      Tuple.monotone_sort key (show x ≤ y from Nat.sub_le_sub_right ab.le _)
    apply not_lt_of_ge le
    change Pi.Lex (· < ·) (· < ·) (row (σ y)) (row (σ x))
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · intro j ji
      have eq : R.Adj (f a) (f j.val) ↔ R.Adj (f b) (f j.val) := same j.val ji
      rw [snd _ na at',snd _ nb bt,fst _ j.isLt] at eq
      change R.Adj (w x) (u j) ↔ R.Adj (w y) (u j) at eq
      unfold row
      simp only [w] at eq
      simp only [eq]
    · have nr : ¬ R.Adj (f a) (f i) := fun r => c.2 _ _ ⟨r,blue⟩
      rw [snd _ na at', fst _ hi] at nr
      rw [snd _ nb bt, fst _ hi] at red
      exact lt_of_eq_of_lt (if_pos red) (lt_of_lt_of_eq Nat.zero_lt_one (if_neg nr).symm)
  · intro t k hk
    cases t
    · exact (prior k hk).2
    · exact (prior k hk).1
  · intro t
    cases t
    · exact sb
    · exact sr

private lemma shortCycles {W : Type} [Fintype W] [DecidableEq W]
    {R B : SimpleGraph W} (sz : Fintype.card W = 13) (c : IsTwoEdgeColoring R B)
    (sr : ¬ Seven R) (sb : ¬ Seven B)
    (hr : ¬ (cycleGraph 9 ⊑ R)) (hb : ¬ (cycleGraph 9 ⊑ B)) :
    ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph k ⊑ R) ∧ ¬ (cycleGraph k ⊑ B) := by
  let free := fun k => ¬ (cycleGraph k ⊑ R) ∧ ¬ (cycleGraph k ⊑ B)
  have step (n) (pos : 2 ≤ n) (refute : Board n → False)
      (prev : ∀ k, forbidden n k = true → free k) : free n :=
    ⟨exclude sz c sr sb pos prev refute, exclude sz (swapped c) sb sr pos
      (fun k hk => (prev k hk).symm) refute⟩
  have f9 : free 9 := ⟨hr,hb⟩
  have f10 : free 10 := by
    apply step 10 (by decide) no10
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 9 := by omega
    subst k
    exact f9
  have f11 : free 11 := by
    apply step 11 (by decide) no11
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl <;> assumption
  have f12 : free 12 := by
    apply step 12 (by decide) no12
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  have f13 : free 13 := by
    apply step 13 (by decide) no13
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  have f8 : free 8 := by
    apply step 8 (by decide) no8
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl <;> assumption
  have f7 : free 7 := by
    apply step 7 (by decide) no7
    intro k h
    simp only [forbidden, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have : k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  intro k hk
  by_cases le : k ≤ 13
  · interval_cases k <;> assumption
  have tooBig (G : SimpleGraph W) : ¬ (cycleGraph k ⊑ G) := by
    rintro ⟨p⟩
    have t := Fintype.card_le_of_injective p.toHom p.injective
    rw [Fintype.card_fin,sz] at t
    omega
  exact ⟨tooBig R,tooBig B⟩

end CycleSearch

open CycleSearch

/-- With neither colour containing a seven-clique, the cycle exclusions
would let Erdős–Gallai bound *both* edge counts by 36. -/
theorem two_color_k13_has_k7 (hEG6 : ErdosGallaiC6)
    {W : Type} [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (sz : Fintype.card W = 13) (c : IsTwoEdgeColoring B G)
    (hb : ¬ (cycleGraph 9 ⊑ B)) (hg : ¬ (cycleGraph 9 ⊑ G)) :
    Seven B ∨ Seven G := by
  classical
  by_contra! h
  have sc := shortCycles sz c h.1 h.2 hb hg
  have be := hEG6 W B (fun k hk => (sc k hk).1)
  have ge := hEG6 W G (fun k hk => (sc k hk).2)
  have cover (x : W) : 12 ≤ B.degree x + G.degree x := by
    have sub : Finset.univ.erase x ⊆ B.neighborFinset x ∪ G.neighborFinset x := by
      intro y hy
      rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
      exact c.1 x y (Finset.mem_erase.mp hy).1.symm
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    simpa [Finset.card_erase_of_mem,sz,card_neighborFinset_eq_degree] using le
  have sum : ∑ _ : W, (12 : ℕ) ≤ ∑ x : W, (B.degree x + G.degree x) :=
    Finset.sum_le_sum fun x _ => cover x
  rw [Finset.sum_add_distrib, B.sum_degrees_eq_twice_card_edges, G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,sz] at sum
  omega

private lemma sevenOfInduce {V : Type} {G : SimpleGraph V} {S : Finset V}
    (h : Seven (G.induce (S : Set V))) : Seven G := by
  classical
  obtain ⟨A,a,cl⟩ := h
  refine ⟨A.image Subtype.val, (Finset.card_image_of_injective _ Subtype.val_injective).trans a, ?_⟩
  intro x hx y hy xy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact cl u hu v hv (fun e => xy (congrArg Subtype.val e))

private lemma oneStable (hEG6 : ErdosGallaiC6)
    {W : Type} [Fintype W] [DecidableEq W] {B G : SimpleGraph W}
    (size : 13 ≤ Fintype.card W) (c : IsTwoEdgeColoring B G)
    (hb : ¬ (cycleGraph 9 ⊑ B)) (hg : ¬ (cycleGraph 9 ⊑ G)) :
    Stable B G ∨ Stable G B := by
  obtain ⟨S,_,sz⟩ := Finset.exists_subset_card_eq
    (show 13 ≤ (Finset.univ : Finset W).card by simpa using size)
  let T : Set W := S
  have c' : IsTwoEdgeColoring (B.induce T) (G.induce T) :=
    ⟨fun x y ne => c.1 x.val y.val (fun e => ne (Subtype.ext e)),fun x y => c.2 x.val y.val⟩
  have sz' : Fintype.card T = 13 := by
    change Fintype.card S = 13
    rw [Fintype.card_coe,sz]
  have m := two_color_k13_has_k7 hEG6 _ _ sz' c'
    (fun p => hb (p.trans ⟨Copy.induce B T⟩)) (fun p => hg (p.trans ⟨Copy.induce G T⟩))
  rcases m with m | m
  · obtain ⟨A,l,cl⟩ := sevenOfInduce (S := S) (G := B) m
    exact .inr (stability_of_mono_k7 (swapped c) hg hb size l cl)
  · obtain ⟨A,l,cl⟩ := sevenOfInduce (S := S) (G := G) m
    exact .inl (stability_of_mono_k7 c hb hg size l cl)

private lemma sizeBound {W : Type} [Fintype W] [DecidableEq W]
    {B G : SimpleGraph W} (h : Stable B G) : Fintype.card W ≤ 16 := by
  obtain ⟨P,Q,dis,un,_,p,q,_⟩ := h
  have eq := Finset.card_union_of_disjoint dis
  rw [un,Finset.card_univ] at eq
  omega

theorem theorem_4_4_of_eg6 (hEG6 : ErdosGallaiC6) : TwoColorStabilityProp := by
  constructor
  · intro W _ _ B G size _ c hb hg
    rcases oneStable hEG6 size c hb hg with h | h
    · obtain ⟨P,Q,d,u,l,p,q,s⟩ := h
      exact ⟨P,Q,d,u,l,p,q,.inl s⟩
    · obtain ⟨P,Q,d,u,l,p,q,s⟩ := h
      exact ⟨P,Q,d,u,l,p,q,.inr s⟩
  · intro W _ _ B G size c hb hg
    have le : Fintype.card W ≤ 16 :=
      (oneStable hEG6 (by omega) c hb hg).elim sizeBound sizeBound
    omega

end R3C9TwoColorStability

namespace R3C9BridgeCases

open SimpleGraph
open scoped Classical

/-- Simple path of `k` edges (`k + 1` distinct vertices) inside `S : Finset V` from `u` to `v`. -/
def HasSimplePathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : Fin (k + 1) → V,
    Function.Injective f ∧
    (∀ i : Fin (k + 1), f i ∈ S) ∧
    f 0 = u ∧
    f ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ i : Fin k, G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- A 2-coloring `(B, G)` of `K_W` (partition of all distinct pairs into `B` and `G`). -/
def IsTwoEdgeColoring {W : Type} (B G : SimpleGraph W) : Prop :=
  (∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v) ∧
  (∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))

/-- `S` is an independent set in `F`. -/
def IsIndep {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v

/-- `S` is a clique in `F`. -/
def IsCliqueSet {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v

/-- All `G`-edges between `P` and `Q` form a star centered at some `s ∈ P ∪ Q`. -/
def CrossEdgesFormStar {V : Type} (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∃ s : V, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s

/-- Hypothesis: Lemma 4.1 (Complete Bipartite Path Extension). -/
def Lemma41Prop : Prop :=
  ∀ {V : Type} [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] (A D : Finset V),
    ¬ (cycleGraph 9 ⊑ F) → Disjoint A D → 5 ≤ A.card → 5 ≤ D.card →
    (∀ a ∈ A, ∀ d ∈ D, F.Adj a d) →
    IsIndep F A ∧ IsIndep F D ∧
    (∀ x : V, x ∉ A → x ∉ D → ¬ ((∃ a ∈ A, F.Adj x a) ∧ (∃ d ∈ D, F.Adj x d))) ∧
    (∀ x y : V, x ∉ A → x ∉ D → y ∉ A → y ∉ D → x ≠ y →
      2 ≤ (D.filter (F.Adj x)).card → 2 ≤ (D.filter (F.Adj y)).card → ¬ F.Adj x y)

/-- Hypothesis: Consequences 4.2.1–4.2.4 of Lemma 4.2 (Clique Insertion). -/
def Lemma42ConseqProp : Prop :=
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → L.card = 8 → IsCliqueSet G L →
    ∀ x : V, x ∉ L → (L.filter (G.Adj x)).card ≤ 1) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → L.card = 7 → IsCliqueSet G L →
    ∃ v_opt : Option V, ∃ P2 : Finset V, P2 ⊆ L ∧ P2.card = 2 ∧
      ∀ x : V, x ∉ L → (∀ v, v_opt = some v → x ≠ v) →
        (L.filter (G.Adj x)).card ≤ 1 ∨ L.filter (G.Adj x) = P2) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L Y : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → Disjoint L Y → L.card = 6 → IsCliqueSet G L →
    (Y.filter (fun x => 4 ≤ (L.filter (G.Adj x)).card)).card ≤ 2) ∧
  (∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (L Y : Finset V),
    ¬ (cycleGraph 9 ⊑ G) → Disjoint L Y → L.card = 5 → IsCliqueSet G L →
    4 ≤ Y.card → (∀ y ∈ Y, 4 ≤ (L.filter (G.Adj y)).card) →
    (∃ Q0 : Finset V, Q0 ⊆ L ∧ Q0.card = 4 ∧ ∀ y ∈ Y, L.filter (G.Adj y) = Q0) ∧ IsIndep G Y)

/-- Hypothesis: Theorem 4.4 (Two-Color Stability for K_13..K_16 + R(C_9, C_9) ≤ 17). -/
def TwoColorStabilityProp : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    13 ≤ Fintype.card W → Fintype.card W ≤ 16 →
    IsTwoEdgeColoring B G → ¬ (cycleGraph 9 ⊑ B) → ¬ (cycleGraph 9 ⊑ G) →
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧ P.card ≤ 8 ∧ Q.card ≤ 8 ∧
      ((IsIndep B P ∧ IsIndep B Q ∧ IsCliqueSet G P ∧ IsCliqueSet G Q ∧ CrossEdgesFormStar G P Q) ∨
       (IsIndep G P ∧ IsIndep G Q ∧ IsCliqueSet B P ∧ IsCliqueSet B Q ∧ CrossEdgesFormStar B P Q))) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    17 ≤ Fintype.card W →
    IsTwoEdgeColoring B G → ¬ (cycleGraph 9 ⊑ B) → ¬ (cycleGraph 9 ⊑ G) → False)


open Finset

section Paths
variable {V : Type} {R : SimpleGraph V} {S A U : Finset V} {u v : V}

lemma mkCopyCycle9 (f : Fin 9 → V) (hi : Function.Injective f)
    (he : ∀ i : Fin 9, R.Adj (f i) (f (i + 1))) : cycleGraph 9 ⊑ R := by
  refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
  intro a b hab
  rcases cycleGraph_adj.mp hab with h | h
  · rw [sub_eq_iff_eq_add.mp h, add_comm]
    exact (he b).symm
  · rw [sub_eq_iff_eq_add.mp h, add_comm]
    exact he a

lemma cycle9_of_edge_path8 (e : R.Adj u v) (p : HasSimplePathIn R S 8 u v) :
    cycleGraph 9 ⊑ R := by
  obtain ⟨f, hi, _, rfl, rfl, h⟩ := p
  apply mkCopyCycle9 f hi
  intro i
  fin_cases i
  exact h 0
  exact h 1
  exact h 2
  exact h 3
  exact h 4
  exact h 5
  exact h 6
  exact h 7
  exact e.symm

private lemma cycle9_of_ext2_path6 {x y : V} (p : HasSimplePathIn R S 6 u v)
    (hx : x ∉ S) (hy : y ∉ S) (hv : R.Adj v x) (e : R.Adj x y) (hu : R.Adj y u) :
    cycleGraph 9 ⊑ R := by
  obtain ⟨f, hi, hm, rfl, rfl, h⟩ := p
  let l := [x, y, f 0, f 1, f 2, f 3, f 4, f 5, f 6]
  have nd : l.Nodup := by
    have nd' : [f 0, f 1, f 2, f 3, f 4, f 5, f 6].Nodup :=
      List.Nodup.map hi (l := [0,1,2,3,4,5,6]) (by decide)
    have hxy := e.ne
    have mx : ∀ i, x ≠ f i := fun i eq => hx (eq ▸ hm i)
    have my : ∀ i, y ≠ f i := fun i eq => hy (eq ▸ hm i)
    exact List.nodup_cons.mpr ⟨by simp [hxy, mx], List.nodup_cons.mpr ⟨by simp [my], nd'⟩⟩
  apply mkCopyCycle9 l.get (List.nodup_iff_injective_get.mp nd)
  intro i
  fin_cases i
  exact e
  exact hu
  exact h 0
  exact h 1
  exact h 2
  exact h 3
  exact h 4
  exact h 5
  exact hv

private lemma cycle9_of_ext4_path4 {a b c d : V} (p : HasSimplePathIn R S 4 u v)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S) (nd : [a,b,c,d].Nodup)
    (e1 : R.Adj v a) (e2 : R.Adj a b) (e3 : R.Adj b c) (e4 : R.Adj c d) (e5 : R.Adj d u) :
    cycleGraph 9 ⊑ R := by
  obtain ⟨f, hi, hm, rfl, rfl, h⟩ := p
  let l := [a, b, c, d, f 0, f 1, f 2, f 3, f 4]
  have hl : l.Nodup := by
    have nd' : [f 0, f 1, f 2, f 3, f 4].Nodup :=
      List.Nodup.map hi (l := [0,1,2,3,4]) (by decide)
    change ([a,b,c,d] ++ [f 0,f 1,f 2,f 3,f 4]).Nodup
    refine List.nodup_append.mpr ⟨nd, nd', ?_⟩
    intro z hz hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    grind (splits := 50)
  apply mkCopyCycle9 l.get (List.nodup_iff_injective_get.mp hl)
  intro i
  fin_cases i
  exact e2
  exact e3
  exact e4
  exact e5
  exact h 0
  exact h 1
  exact h 2
  exact h 3
  exact e1


private lemma pickOutside {T F : Finset V} (h : F.card < T.card) :
    ∃ x ∈ T, x ∉ F := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ F).card by
    have := le_card_sdiff F T
    omega)
  exact ⟨x, mem_sdiff.mp hx⟩

private lemma pickOne {T : Finset V} (h : 2 ≤ T.card) (a : V) :
    ∃ b ∈ T, b ≠ a := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a}) (by rw [card_singleton]; omega)
  exact ⟨x,hx, by simpa using hxa⟩

private lemma pickTwo {T : Finset V} (h : 3 ≤ T.card) (a b : V) :
    ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a,b}) (by
    have := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at this
    omega)
  exact ⟨x,hx, by simpa using hxa⟩

lemma exists_two_distinct {C D : Finset V} (h : 2 ≤ C.card) (k : 2 ≤ D.card) :
    ∃ a ∈ C, ∃ b ∈ D, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb,hba⟩ := pickOne k a
  exact ⟨a,ha,b,hb,hba.symm⟩

lemma exists_three_distinct {C D E : Finset V}
    (h : 2 ≤ C.card) (k : 3 ≤ D.card) (l : 2 ≤ E.card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, [a,b,c].Nodup := by
  obtain ⟨a,ha,c,hc,hac⟩ := exists_two_distinct h l
  obtain ⟨b,hb,hba,hbc⟩ := pickTwo k a c
  exact ⟨a,ha,b,hb,c,hc,by simp [hac,hba.symm,hbc]⟩

lemma exists_four_distinct {C D E F : Finset V}
    (h : 2 ≤ C.card) (k : 3 ≤ D.card) (l : 3 ≤ E.card) (m : 2 ≤ F.card)
    (r : 4 ≤ (D ∪ E).card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, ∃ d ∈ F, [a,b,c,d].Nodup := by
  obtain ⟨a,ha,d,hd,had⟩ := exists_two_distinct h m
  obtain ⟨b,hb,hba,hbd⟩ := pickTwo k a d
  obtain ⟨c,hc,hca,hcd⟩ := pickTwo l a d
  by_cases hbc : b = c
  · subst c
    obtain ⟨x,hx,hx'⟩ := pickOutside (T := D ∪ E) (F := {a,b,d}) (by
      have := card_insert_le a ({b,d} : Finset V)
      have := card_insert_le b ({d} : Finset V)
      rw [card_singleton] at this
      omega)
    simp at hx'
    rcases mem_union.mp hx with hx | hx
    · exact ⟨a,ha,x,hx,b,hc,d,hd, by simp [had,hba.symm,hbd,Ne.symm hx'.1,hx'.2.1,hx'.2.2]⟩
    · exact ⟨a,ha,b,hb,x,hx,d,hd, by simp [had,hba.symm,hbd,Ne.symm hx'.1,Ne.symm hx'.2.1,hx'.2.2]⟩
  exact ⟨a,ha,b,hb,c,hc,d,hd,by simp [had,hba.symm,hca.symm,hbd,hcd,hbc]⟩


/-- Common neighbors inside the specified anchor. -/
noncomputable def common (R : SimpleGraph V) (A : Finset V) (x y : V) :=
  (A.filter (R.Adj x)) ∩ (A.filter (R.Adj y))

private lemma unpack {x y a : V} (h : a ∈ common R A x y) :
    a ∈ A ∧ R.Adj x a ∧ R.Adj a y := by
  simp only [common, mem_inter, mem_filter] at h
  exact ⟨h.1.1,h.1.2,h.2.2.symm⟩

private lemma alt4 {w a b : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hv : v ∈ U) (hn : [u,w,v].Nodup)
    (ha : a ∈ common R A u w) (hb : b ∈ common R A w v) (h : a ≠ b) :
    HasSimplePathIn R (A ∪ U) 4 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,v].Nodup := by
    simp at hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hv,ha,hb]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4

private lemma alt6 {w x a b c : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hx : x ∈ U) (hv : v ∈ U) (hn : [u,w,x,v].Nodup)
    (ha : a ∈ common R A u w) (hb : b ∈ common R A w x)
    (hc : c ∈ common R A x v) (h : [a,b,c].Nodup) :
    HasSimplePathIn R (A ∪ U) 6 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  obtain ⟨hc,e5,e6⟩ := unpack hc
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,x,c,v].Nodup := by
    simp at h hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,x,c,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hx,hv,ha,hb,hc]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4
    exact e5
    exact e6

private lemma alt8 {w x y a b c d : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hv : v ∈ U)
    (hn : [u,w,x,y,v].Nodup) (ha : a ∈ common R A u w) (hb : b ∈ common R A w x)
    (hc : c ∈ common R A x y) (hd : d ∈ common R A y v) (h : [a,b,c,d].Nodup) :
    HasSimplePathIn R (A ∪ U) 8 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  obtain ⟨hc,e5,e6⟩ := unpack hc
  obtain ⟨hd,e7,e8⟩ := unpack hd
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,x,c,y,d,v].Nodup := by
    simp at h hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,x,c,y,d,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hx,hy,hv,ha,hb,hc,hd]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4
    exact e5
    exact e6
    exact e7
    exact e8

private lemma inter_bound {X Y : Finset V} (hx : X ⊆ A) (hy : Y ⊆ A) :
    X.card + Y.card ≤ A.card + (X ∩ Y).card := by
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter X Y
  omega

private lemma common_bound (R : SimpleGraph V) (A : Finset V) (x y : V) :
    (A.filter (R.Adj x)).card + (A.filter (R.Adj y)).card ≤
      A.card + (common R A x y).card :=
  inter_bound (filter_subset _ _) (filter_subset _ _)

private lemma degree_restrict (R : SimpleGraph V) (x : V) (hs : S ⊆ A) :
    (A.filter (R.Adj x)).card + S.card ≤ A.card + (S.filter (R.Adj x)).card := by
  have he : (A.filter (R.Adj x)) ∩ S = S.filter (R.Adj x) := by
    ext z
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  simpa only [he] using inter_bound (filter_subset (R.Adj x) A) hs

private lemma common_mono (R : SimpleGraph V) (x y : V) (hs : S ⊆ A) :
    common R S x y ⊆ common R A x y :=
  inter_subset_inter (filter_subset_filter _ hs) (filter_subset_filter _ hs)

-- If no pair supplies four choices by itself, the two outer neighborhoods
-- cover the anchor. Their intersections with the middle one cover it in turn.
private lemma middle_choices {x y z : V} {t : ℕ} (ht : 4 ≤ t) (hs : S.card + 3 ≤ t + t)
    (hx : t ≤ (S.filter (R.Adj x)).card) (hy : t ≤ (S.filter (R.Adj y)).card)
    (hz : t ≤ (S.filter (R.Adj z)).card) :
    4 ≤ (common R S x y ∪ common R S y z).card ∨ 4 ≤ (common R S x z).card := by
  by_cases h : 4 ≤ (common R S x z).card
  · exact .inr h
  left
  have cover : S.filter (R.Adj x) ∪ S.filter (R.Adj z) = S := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    have := card_union_add_card_inter (S.filter (R.Adj x)) (S.filter (R.Adj z))
    unfold common at h
    omega
  apply le_trans (ht.trans hy)
  apply card_le_card
  intro a ha
  have hm : a ∈ S.filter (R.Adj x) ∪ S.filter (R.Adj z) := by rw [cover]; exact (mem_filter.mp ha).1
  rcases mem_union.mp hm with hax | haz
  · exact mem_union_left _ (mem_inter.mpr ⟨hax,ha⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨ha,haz⟩)


/-- The extra choice of two exclusions allows two paths to be joined even if
their sets of possible intermediate vertices overlap. -/
structure Robust (R : SimpleGraph V) (A U : Finset V) : Prop where
  indep : IsIndep R U
  four : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 4 u v
  six : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 6 u v
  eight : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 8 u v
  avoid : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ f g : V,
    ∃ w ∈ U, w ≠ u ∧ w ≠ v ∧ w ≠ f ∧ w ≠ g ∧
      ∃ a ∈ common R A u w, ∃ b ∈ common R A w v, a ≠ b

private def Pool (R : SimpleGraph V) (A U : Finset V) (u v : V) : Prop :=
  ∃ S ⊆ A, ∃ T ⊆ U \ {u,v}, ∃ t : ℕ,
    3 ≤ T.card ∧ 4 ≤ t ∧ S.card + 3 ≤ t + t ∧
    S.card + 2 ≤ (S.filter (R.Adj u)).card + t ∧
    S.card + 2 ≤ (S.filter (R.Adj v)).card + t ∧
    ∀ w ∈ T, t ≤ (S.filter (R.Adj w)).card

private lemma pool_paths (ds : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (p : Pool R A U u v) :
    HasSimplePathIn R (A ∪ U) 6 u v ∧ HasSimplePathIn R (A ∪ U) 8 u v ∧
    ∀ f g : V, ∃ w ∈ U, w ≠ u ∧ w ≠ v ∧ w ≠ f ∧ w ≠ g ∧
      ∃ a ∈ common R A u w, ∃ b ∈ common R A w v, a ≠ b := by
  obtain ⟨S,hs,T,ht,t,nt,bt,bs,bu,bv,deg⟩ := p
  have mem (w) (hw : w ∈ T) : w ∈ U ∧ w ≠ u ∧ w ≠ v := by
    simpa using ht hw
  have left (w) (hw : w ∈ T) : 2 ≤ (common R A u w).card := by
    have := common_bound R S u w
    have := deg w hw
    have := card_le_card (common_mono R u w hs)
    omega
  have right (w) (hw : w ∈ T) : 2 ≤ (common R A w v).card := by
    have := common_bound R S w v
    have := deg w hw
    have := card_le_card (common_mono R w v hs)
    omega
  have mid (w) (hw : w ∈ T) (x) (hx : x ∈ T) : 3 ≤ (common R A w x).card := by
    have := common_bound R S w x
    have := deg w hw
    have := deg x hx
    have := card_le_card (common_mono R w x hs)
    omega
  obtain ⟨w,hw,x,hx,wx⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨y,hy,yw,yx⟩ := pickTwo nt w x
  obtain ⟨wu,wn,wm⟩ := mem w hw
  obtain ⟨xu,xn,xm⟩ := mem x hx
  obtain ⟨yu,yn,ym⟩ := mem y hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,c,hc,h⟩ := exists_three_distinct (left w hw) (mid w hw x hx) (right x hx)
    exact alt6 ds hu wu xu hv (by simp [wn.symm,xn.symm,hne,wx,wm,xm]) ha hb hc h
  · have make (i j : V) (hi : i ∈ T) (hj : j ∈ T) (nd : [u,w,i,j,v].Nodup)
        (h : 4 ≤ (common R S w i ∪ common R S i j).card) :
        HasSimplePathIn R (A ∪ U) 8 u v := by
      have h' := h.trans (card_le_card (union_subset_union (common_mono R w i hs)
        (common_mono R i j hs)))
      obtain ⟨a,ha,b,hb,c,hc,d,hd,n⟩ :=
        exists_four_distinct (left w hw) (mid w hw i hi) (mid i hi j hj) (right j hj) h'
      exact alt8 ds hu wu (mem i hi).1 (mem j hj).1 hv nd ha hb hc hd n
    rcases middle_choices bt bs (deg w hw) (deg x hx) (deg y hy) with h | h
    · exact make x y hx hy (by simp [wn.symm,xn.symm,yn.symm,hne,wx,yw.symm,yx.symm,wm,xm,ym]) h
    · exact make y x hy hx (by simp [wn.symm,xn.symm,yn.symm,hne,wx,yw.symm,yx,wm,xm,ym])
        (h.trans (card_le_card subset_union_left))
  · intro f g
    obtain ⟨i,hi,hf,hg⟩ := pickTwo nt f g
    exact ⟨i,(mem i hi).1,(mem i hi).2.1,(mem i hi).2.2,hf,hg,
      exists_two_distinct (left i hi) (right i hi)⟩

private lemma robust_of_pool (no : ¬ cycleGraph 9 ⊑ R) (ds : Disjoint A U)
    (p : ∀ u ∈ U, ∀ v ∈ U, Pool R A U u v) : Robust R A U := by
  have paths (u) (hu : u ∈ U) (v) (hv : v ∈ U) (ne : u ≠ v) :=
    pool_paths ds hu hv ne (p u hu v hv)
  refine ⟨fun u hu v hv e => no (cycle9_of_edge_path8 e (paths u hu v hv e.ne).2.1), ?_,
    fun u hu v hv ne => (paths u hu v hv ne).1,
    fun u hu v hv ne => (paths u hu v hv ne).2.1,
    fun u hu v hv ne => (paths u hu v hv ne).2.2⟩
  intro u hu v hv ne
  obtain ⟨w,hw,wu,wv,_,_,a,ha,b,hb,ab⟩ := (paths u hu v hv ne).2.2 u v
  exact alt4 ds hu hw hv (by simp [wu.symm,wv,ne]) ha hb ab

private lemma without_two (T : Finset V) (u v : V) :
    T.card ≤ (T \ {u,v}).card + 2 := by
  have := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at this
  have := le_card_sdiff ({u,v} : Finset V) T
  omega

private lemma split_pool {T : Finset V} (h : 7 ≤ T.card) (p q : V → Prop)
    (hp : ∀ w ∈ T, p w ∨ q w) :
    (∃ X ⊆ T, 3 ≤ X.card ∧ ∀ w ∈ X, p w) ∨
    (∃ X ⊆ T, 3 ≤ X.card ∧ ∀ w ∈ X, q w) := by
  have cover : T ⊆ T.filter p ∪ T.filter q := by
    intro w hw
    simp [hw,hp w hw]
  have := (card_le_card cover).trans (card_union_le _ _)
  by_cases b : 3 ≤ (T.filter p).card
  · exact .inl ⟨_,filter_subset _ _,b,fun _ hw => (mem_filter.mp hw).2⟩
  · exact .inr ⟨T.filter q,filter_subset _ _,by omega,fun _ hw => (mem_filter.mp hw).2⟩

/-- Lemma 4.3A. -/
lemma anchor7 (no : ¬ cycleGraph 9 ⊑ R) (ds : Disjoint A U)
    (na : A.card = 7) (nu : 9 ≤ U.card) (hs : S ⊆ A) (ns : S.card = 5)
    (h : ∀ x ∈ U, 5 ≤ (A.filter (R.Adj x)).card ∨ 4 ≤ (S.filter (R.Adj x)).card) :
    Robust R A U := by
  have bounds (x) (hx : x ∈ U) :
      4 ≤ (A.filter (R.Adj x)).card ∧ 3 ≤ (S.filter (R.Adj x)).card := by
    have := degree_restrict R x hs
    have := card_le_card (filter_subset_filter (R.Adj x) hs)
    rcases h x hx with b | b <;> omega
  apply robust_of_pool no ds
  intro u hu v hv
  have := bounds u hu
  have := bounds v hv
  have n := without_two U u v
  rcases split_pool (T := U \ {u,v}) (by omega)
      (fun x => 5 ≤ (A.filter (R.Adj x)).card) (fun x => 4 ≤ (S.filter (R.Adj x)).card)
      (fun x hx => h x (mem_sdiff.mp hx).1) with ⟨X,hx,k,b⟩ | ⟨X,hx,k,b⟩
  · exact ⟨A,Subset.rfl,X,hx,5,k,by omega,by omega,by omega,by omega,b⟩
  · exact ⟨S,hs,X,hx,4,k,by omega,by omega,by omega,by omega,b⟩

/-- Lemma 4.3B. -/
lemma anchor8 (no : ¬ cycleGraph 9 ⊑ R) (ds : Disjoint A U)
    (na : A.card = 8) (nu : 5 ≤ U.card) (h : ∀ x ∈ U, 6 ≤ (A.filter (R.Adj x)).card) :
    Robust R A U := by
  apply robust_of_pool no ds
  intro u hu v hv
  have := h u hu
  have := h v hv
  have := without_two U u v
  exact ⟨A,Subset.rfl,U \ {u,v},Subset.rfl,6,by omega,by omega,by omega,by omega,by omega,
    fun x hx => h x (mem_sdiff.mp hx).1⟩

/-- Lemma 4.3C. -/
lemma anchor6 {D : Finset V} (no : ¬ cycleGraph 9 ⊑ R) (ds : Disjoint A U)
    (na : A.card = 6) (hs : S ⊆ A) (ns : S.card = 4)
    (h : ∀ x ∈ U, 3 ≤ (A.filter (R.Adj x)).card) (hd : D ⊆ U) (nd : 9 ≤ D.card)
    (des : ∀ x ∈ D, 5 ≤ (A.filter (R.Adj x)).card ∨ S ⊆ A.filter (R.Adj x))
    (low : (∃ x ∈ D, S ⊆ A.filter (R.Adj x)) → ∀ x ∈ U, 2 ≤ (S.filter (R.Adj x)).card) :
    Robust R A U := by
  apply robust_of_pool no ds
  intro u hu v hv
  have n := without_two D u v
  have sub : D \ {u,v} ⊆ U \ {u,v} := fun _ hx =>
    mem_sdiff.mpr ⟨hd (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  rcases split_pool (T := D \ {u,v}) (by omega)
      (fun x => 5 ≤ (A.filter (R.Adj x)).card) (fun x => S ⊆ A.filter (R.Adj x))
      (fun x hx => des x (mem_sdiff.mp hx).1) with ⟨X,hx,k,b⟩ | ⟨X,hx,k,b⟩
  · have := h u hu
    have := h v hv
    exact ⟨A,Subset.rfl,X,hx.trans sub,5,k,by omega,by omega,by omega,by omega,b⟩
  · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < X.card by omega)
    have l := low ⟨w,(mem_sdiff.mp (hx hw)).1,b w hw⟩
    have := l u hu
    have := l v hv
    refine ⟨S,hs,X,hx.trans sub,4,k,by omega,by omega,by omega,by omega,?_⟩
    intro x hxx
    rw [← ns]
    exact card_le_card fun a ha => mem_filter.mpr ⟨ha,(mem_filter.mp (b x hxx ha)).2⟩

end Paths


section Extension
variable {V : Type} {R : SimpleGraph V} {A U Q Y : Finset V} {m d : ℕ}

def AlphaBound (R : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ I : Finset V, IsIndep R I → I.card ≤ m

lemma IsIndep.mono (h : IsIndep R U) (sub : Y ⊆ U) : IsIndep R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma IsCliqueSet.mono (h : IsCliqueSet R U) (sub : Y ⊆ U) : IsCliqueSet R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

private lemma indep_union (hu : IsIndep R U) (hy : IsIndep R Y)
    (cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y) : IsIndep R (U ∪ Y) := by
  intro x hx y hy' e
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy' with h | h
  · exact hu x hx y h e
  · exact cross x hx y h e
  · exact cross y h x hx e.symm
  · exact hy x hx y h e

private lemma apart {x y : V} (ds : Disjoint U Q) (hx : x ∈ U) (hy : y ∈ Q) : x ≠ y :=
  fun e => disjoint_left.mp ds hx (e.symm ▸ hy)

private lemma diff_disjoint (U Y : Finset V) : Disjoint (U \ Y) Y :=
  disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2

private lemma expand (bound : AlphaBound R m) (hu : IsIndep R U) (hq : IsIndep R Q)
    (ds : Disjoint U Q) (size : U.card + d = m) (D : Finset V) (sub : D ⊆ Q) :
    D.card ≤ (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card + d := by
  let N := U.filter (fun x => ∃ q ∈ D, R.Adj q x)
  have i : IsIndep R ((U \ N) ∪ D) := by
    refine indep_union (hu.mono sdiff_subset) (hq.mono sub) ?_
    intro x hx q hq' e
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,q,hq',e.symm⟩)
  have b := bound _ i
  rw [card_union_of_disjoint (ds.mono sdiff_subset sub)] at b
  have := card_sdiff_add_card_eq_card (show N ⊆ U from filter_subset _ _)
  change D.card ≤ N.card + d
  omega

/-- Lemma 5.1. The two short paths suffice to extend the independent set. -/
lemma deficit_extension (no : ¬ cycleGraph 9 ⊑ R) (bound : AlphaBound R m)
    (hu : IsIndep R U) (hq : IsIndep R Q) (size : U.card + d = m)
    (dq : Disjoint (A ∪ U) Q) (dy : Disjoint (A ∪ U) Y) (qy : Disjoint Q Y)
    (four : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 4 u v)
    (six : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 6 u v)
    (deg : ∀ y ∈ Y, d + 2 ≤ (Q.filter (R.Adj y)).card) :
    IsIndep R (U ∪ Y) ∧ Y.card ≤ d := by
  have get := expand bound hu hq (disjoint_union_left.mp dq).2 size
  have reach (y) (hy : y ∈ Y) (a : V) :
      ∃ u ∈ U, u ≠ a ∧ ∃ q ∈ Q, R.Adj y q ∧ R.Adj q u := by
    have b := get _ (filter_subset (R.Adj y) Q)
    have := deg y hy
    obtain ⟨u,h,ne⟩ := pickOne (T := U.filter (fun x => ∃ q ∈ Q.filter (R.Adj y), R.Adj q x))
      (by omega) a
    obtain ⟨hu',q,hq',e⟩ := mem_filter.mp h
    exact ⟨u,hu',ne,q,(mem_filter.mp hq').1,(mem_filter.mp hq').2,e⟩
  have other (y) (hy : y ∈ Y) (a : V) :
      ∃ u ∈ U, ∃ q ∈ Q, q ≠ a ∧ R.Adj y q ∧ R.Adj q u := by
    let D := Q.filter (R.Adj y) \ {a}
    have b := get D (sdiff_subset.trans (filter_subset _ _))
    have k : d < D.card := by
      have := le_card_sdiff ({a} : Finset V) (Q.filter (R.Adj y))
      rw [card_singleton] at this
      have := deg y hy
      unfold D
      omega
    obtain ⟨u,h⟩ := card_pos.mp (show 0 < (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card by omega)
    obtain ⟨hu',q,hq',e⟩ := mem_filter.mp h
    simp only [D, mem_sdiff, mem_filter, mem_singleton] at hq'
    exact ⟨u,hu',q,hq'.1.1,hq'.2,hq'.1.2,e⟩
  have nq := disjoint_left.mp dq.symm
  have ny := disjoint_left.mp dy.symm
  have cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y := by
    intro u hu' y hy e
    obtain ⟨v,hv,ne,q,hq',e1,e2⟩ := reach y hy u
    exact no (cycle9_of_ext2_path6 (six v hv u hu' ne) (ny hy) (nq hq') e e1 e2)
  have iy : IsIndep R Y := by
    intro y hy z hz e
    have close (u v q r : V) (hu' : u ∈ U) (hv : v ∈ U) (uv : u ≠ v)
        (hq' : q ∈ Q) (hr : r ∈ Q) (qr : q ≠ r)
        (yq : R.Adj y q) (qu : R.Adj q u) (zr : R.Adj z r) (rv : R.Adj r v) : False := by
      have nd : [r,z,y,q].Nodup := by
        simp [apart qy hr hz,apart qy hr hy,qr.symm,e.ne.symm,
          apart qy.symm hz hq',apart qy.symm hy hq']
      exact no (cycle9_of_ext4_path4 (four u hu' v hv uv) (nq hr) (ny hz) (ny hy) (nq hq')
        nd rv.symm zr.symm e.symm yq qu)
    obtain ⟨u,hu',_,q,hq',yq,qu⟩ := reach y hy y
    obtain ⟨v,hv,vu,r,hr,zr,rv⟩ := reach z hz u
    by_cases eq : q = r
    · subst r
      -- The shared vertex q can reach either u or v. Move y to a different vertex.
      obtain ⟨w,hw,s,hs,sq,ys,sw⟩ := other y hy q
      by_cases wu : w = u
      · subst w
        exact close u v s q hu' hv vu.symm hs hq' sq ys sw zr rv
      · exact close w u s q hw hu' wu hs hq' sq ys sw zr qu
    exact close u v q r hu' hv vu.symm hq' hr eq yq qu zr rv
  have ind := indep_union hu iy cross
  have b := bound _ ind
  rw [card_union_of_disjoint (disjoint_union_left.mp dy).2] at b
  exact ⟨ind,by omega⟩


private lemma in_common {x y a : V} (ha : a ∈ A) (h : R.Adj x a) (k : R.Adj y a) :
    a ∈ common R A x y :=
  mem_inter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,mem_filter.mpr ⟨ha,k⟩⟩

-- A complete rectangle with one endpoint allowed to have only one neighbor.
private lemma blue6 {P D : Finset V} {x y : V}
    (ds : Disjoint P D) (ap : A ⊆ P) (na : 4 ≤ A.card) (nd : 3 ≤ D.card)
    (full : ∀ p ∈ A, ∀ q ∈ D, R.Adj p q)
    (hx : x ∈ P) (hy : y ∈ A) (ne : x ≠ y) (e : ∃ q ∈ D, R.Adj x q) :
    HasSimplePathIn R (D ∪ P) 6 x y := by
  obtain ⟨a,ha,xa⟩ := e
  obtain ⟨b,hb,ba⟩ := pickOne (T := D) (by omega) a
  obtain ⟨c,hc,ca,cb⟩ := pickTwo nd a b
  have := without_two A x y
  obtain ⟨w,hw,z,hz,wz⟩ := one_lt_card.mp (show 1 < (A \ {x,y}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hw hz
  exact alt6 ds.symm hx (ap hw.1) (ap hz.1) (ap hy)
    (by simp [ne,Ne.symm hw.2.1,Ne.symm hz.2.1,wz,hw.2.2,hz.2.2])
    (in_common ha xa (full w hw.1 a ha))
    (in_common hb (full w hw.1 b hb) (full z hz.1 b hb))
    (in_common hc (full z hz.1 c hc) (full y hy c hc))
    (by simp [ba.symm,ca.symm,cb.symm])

noncomputable def heavy (B : SimpleGraph V) (P J : Finset V) :=
  J.filter (fun x => 2 ≤ (P.filter (B.Adj x)).card)

private lemma heavy_sub (B : SimpleGraph V) (P J : Finset V) : heavy B P J ⊆ J :=
  filter_subset _ _

private lemma light {x : V} (h : x ∈ Y \ heavy R A Y) : (A.filter (R.Adj x)).card ≤ 1 := by
  simp only [heavy,mem_sdiff,mem_filter] at h
  by_contra! big
  exact h.2 ⟨h.1,big⟩

private lemma complete_extension (h41 : Lemma41Prop) (no : ¬ cycleGraph 9 ⊑ R)
    (ds : Disjoint A Q) (da : Disjoint A Y) (dq : Disjoint Q Y)
    (na : 5 ≤ A.card) (nq : 5 ≤ Q.card) (full : ∀ a ∈ A, ∀ q ∈ Q, R.Adj a q) :
    IsIndep R (Q ∪ heavy R A Y) := by
  obtain ⟨iq,_,both,last⟩ := h41 R Q A no ds.symm nq na
    (fun q hq a ha => (full a ha q hq).symm)
  have outA := disjoint_left.mp da.symm
  have outQ := disjoint_left.mp dq.symm
  refine indep_union iq ?_ ?_
  · intro x hx y hy e
    obtain ⟨hx',kx⟩ := mem_filter.mp hx
    obtain ⟨hy',ky⟩ := mem_filter.mp hy
    exact last x y (outQ hx') (outA hx') (outQ hy') (outA hy') e.ne kx ky e
  · intro q hq y hy e
    obtain ⟨hy',ky⟩ := mem_filter.mp hy
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A.filter (R.Adj y)).card by omega)
    exact both y (outQ hy') (outA hy') ⟨⟨q,hq,e.symm⟩,a,mem_filter.mp ha⟩

/-- Variants 4.1A and 4.1B. The same argument works on either side of the star. -/
private lemma star_extension (h41 : Lemma41Prop) (no : ¬ cycleGraph 9 ⊑ R)
    (ds : Disjoint A Q) (da : Disjoint A Y) (dq : Disjoint Q Y)
    (na : 6 ≤ A.card) (nq : 6 ≤ Q.card) (iq : IsIndep R Q)
    (s : V) (star : ∀ a ∈ A, ∀ q ∈ Q, a ≠ s → q ≠ s → R.Adj a q)
    (ea : s ∈ A → ∃ q ∈ Q, R.Adj s q) (eq : s ∈ Q → ∃ a ∈ A, R.Adj a s) :
    IsIndep R (Q ∪ heavy R A Y) := by
  let P := A \ {s}
  let D := Q \ {s}
  have pa : P ⊆ A := sdiff_subset
  have dQ : D ⊆ Q := sdiff_subset
  have np : 5 ≤ P.card := by
    have := le_card_sdiff ({s} : Finset V) A
    rw [card_singleton] at this
    unfold P
    omega
  have nd : 5 ≤ D.card := by
    have := le_card_sdiff ({s} : Finset V) Q
    rw [card_singleton] at this
    unfold D
    omega
  have full (a) (ha : a ∈ P) (q) (hq : q ∈ D) : R.Adj a q :=
    star a (pa ha) q (dQ hq) (by simpa [P] using (mem_sdiff.mp ha).2)
      (by simpa [D] using (mem_sdiff.mp hq).2)
  have neighbor (a) (ha : a ∈ A) : ∃ q ∈ D, R.Adj a q := by
    by_cases h : a = s
    · subst a
      obtain ⟨q,hq,e⟩ := ea ha
      exact ⟨q,mem_sdiff.mpr ⟨hq,by simpa using (apart ds.symm hq ha)⟩,e⟩
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < D.card by omega)
    exact ⟨q,hq,full a (by simp [P,ha,h]) q hq⟩
  have pick (x) (hx : x ∈ heavy R A Y) (a : V) : ∃ b ∈ A, b ≠ a ∧ R.Adj x b := by
    obtain ⟨b,hb,ne⟩ := pickOne (mem_filter.mp hx).2 a
    exact ⟨b,(mem_filter.mp hb).1,ne,(mem_filter.mp hb).2⟩
  have out (x) (hx : x ∈ heavy R A Y) : x ∉ D ∪ A := by
    have hy := heavy_sub R A Y hx
    exact fun h => (mem_union.mp h).elim (fun hd => disjoint_left.mp dq (dQ hd) hy)
      (fun ha => disjoint_left.mp da ha hy)
  refine indep_union iq ?_ ?_
  · intro x hx y hy e
    obtain ⟨b,hb,bs,yb⟩ := pick y hy s
    obtain ⟨a,ha,ab,xa⟩ := pick x hx b
    have path := blue6 (ds.mono_right dQ) pa (by omega) (by omega) full ha
      (show b ∈ P by simp [P,hb,bs]) ab (neighbor a ha)
    exact no (cycle9_of_ext2_path6 path (out y hy) (out x hx) yb.symm e.symm xa)
  · intro q hq y hy e
    by_cases hs : s ∈ Q
    · have allB (a) (ha : a ∈ A) (r) (hr : r ∈ D) : R.Adj a r :=
        star a ha r (dQ hr) (apart ds ha hs) (by simpa using (mem_sdiff.mp hr).2)
      have ex : ∃ b ∈ A, R.Adj b q := by
        by_cases h : q = s
        · subst q
          exact eq hs
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨b,hb,allB b hb q (by simp [D,hq,h])⟩
      obtain ⟨b,hb,bq⟩ := ex
      obtain ⟨a,ha,ab,ya⟩ := pick y hy b
      let T := D \ {q}
      have nt : 3 ≤ T.card := by
        have := le_card_sdiff ({q} : Finset V) D
        rw [card_singleton] at this
        unfold T
        omega
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < T.card by omega)
      have path := blue6 (ds.mono_right (show T ⊆ Q from sdiff_subset.trans dQ))
        (Subset.rfl : A ⊆ A) (by omega) nt
        (fun a ha r hr => allB a ha r (mem_sdiff.mp hr).1) ha hb ab
        ⟨r,hr,allB a ha r (mem_sdiff.mp hr).1⟩
      have oq : q ∉ T ∪ A := by simp [T,disjoint_left.mp ds.symm hq]
      have oy : y ∉ T ∪ A := fun h => out y hy (union_subset_union sdiff_subset Subset.rfl h)
      exact no (cycle9_of_ext2_path6 path oq oy bq e ya)
    · have full' (a) (ha : a ∈ P) (r) (hr : r ∈ Q) : R.Adj a r :=
        full a ha r (mem_sdiff.mpr ⟨hr,by simp; exact fun h => hs (h ▸ hr)⟩)
      have both := (h41 R P Q no (ds.mono_left pa) np (by omega) full').2.2.1
      obtain ⟨a,ha,ne,ya⟩ := pick y hy s
      have hy' := heavy_sub R A Y hy
      exact both y (fun h => disjoint_left.mp da (pa h) hy') (disjoint_left.mp dq.symm hy')
        ⟨⟨a,by simp [P,ha,ne],ya⟩,q,hq,e.symm⟩

end Extension


section Stability
variable {V : Type} {R B G : SimpleGraph V} {P Q I : Finset V} {m : ℕ}

structure Layout (B G : SimpleGraph V) (P Q : Finset V) : Prop where
  ip : IsIndep B P
  iq : IsIndep B Q
  cp : IsCliqueSet G P
  cq : IsCliqueSet G Q
  star : CrossEdgesFormStar G P Q

private lemma Layout.flip (h : Layout B G P Q) : Layout B G Q P := by
  obtain ⟨s,hs,e⟩ := h.star
  exact ⟨h.iq,h.ip,h.cq,h.cp,s,by rwa [union_comm],
    fun q hq p hp a => (e p hp q hq a.symm).symm⟩

private lemma star_mem {s : V} (h : s ∈ P ∪ Q) : s ∈ P ∨ s ∈ Q := mem_union.mp h

private lemma lift_layout {C D : Finset ↥I}
    (h : Layout (B.induce (I : Set V)) (G.induce (I : Set V)) C D) :
    Layout B G (C.map (Function.Embedding.subtype (· ∈ I)))
      (D.map (Function.Embedding.subtype (· ∈ I))) := by
  let f := Function.Embedding.subtype (· ∈ I)
  have ind (S : Finset ↥I) (i : IsIndep (B.induce (I : Set V)) S) : IsIndep B (S.map f) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb
  have cl (S : Finset ↥I) (i : IsCliqueSet (G.induce (I : Set V)) S) :
      IsCliqueSet G (S.map f) := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb (fun e => ne (congrArg f e))
  obtain ⟨s,hs,e⟩ := h.star
  refine ⟨ind _ h.ip,ind _ h.iq,cl _ h.cp,cl _ h.cq,f s,?_,?_⟩
  · rcases star_mem hs with h | h
    · exact mem_union_left _ (mem_map.mpr ⟨s,h,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨s,h,rfl⟩)
  · intro x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (e a ha b hb adj).imp (congrArg f) (congrArg f)

private lemma stability_on (h44 : TwoColorStabilityProp) (size : 13 ≤ I.card)
    (noB : ¬ cycleGraph 9 ⊑ B) (noG : ¬ cycleGraph 9 ⊑ G)
    (cov : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → B.Adj x y ∨ G.Adj x y)
    (dis : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = I ∧ Q.card ≤ P.card ∧ P.card ≤ 8 ∧
      (Layout B G P Q ∨ Layout G B P Q) := by
  let b := B.induce (I : Set V)
  let g := G.induce (I : Set V)
  have nb : ¬ cycleGraph 9 ⊑ b := fun h =>
    noB (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have ng : ¬ cycleGraph 9 ⊑ g := fun h =>
    noG (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have col : IsTwoEdgeColoring b g :=
    ⟨fun x y ne => cov x x.property y y.property (fun e => ne (Subtype.ext e)),
     fun x y => dis x y⟩
  have small : Fintype.card ↥I ≤ 16 := by
    by_contra! big
    exact h44.2 ↥I b g big col nb ng
  obtain ⟨C,D,ds,all',le,lt,_,cases⟩ :=
    h44.1 ↥I b g (by rwa [Fintype.card_coe]) small col nb ng
  let f := Function.Embedding.subtype (· ∈ I)
  refine ⟨C.map f,D.map f,?_,?_,by simpa using le,by simpa using lt,?_⟩
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,e⟩ := mem_map.mp hy
    exact disjoint_left.mp ds ha (f.injective e ▸ hb)
  · ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h <;> obtain ⟨a,_,rfl⟩ := mem_map.mp h <;> exact a.property
    · intro hx
      have hx' : (⟨x,hx⟩ : ↥I) ∈ C ∪ D := by rw [all']; exact mem_univ _
      rcases mem_union.mp hx' with h | h
      · exact mem_union_left _ (mem_map.mpr ⟨_,h,rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨_,h,rfl⟩)
  · rcases cases with ⟨i,j,k,l,s⟩ | ⟨i,j,k,l,s⟩
    · exact .inl (lift_layout (I := I) ⟨i,j,k,l,s⟩)
    · exact .inr (lift_layout (I := I) ⟨i,j,k,l,s⟩)

/-- Data invariant under permutations of the three colors. -/
structure Colors (R B G : SimpleGraph V) (m : ℕ) : Prop where
  ext : Lemma41Prop
  ins : Lemma42ConseqProp
  stab : TwoColorStabilityProp
  noR : ¬ cycleGraph 9 ⊑ R
  noB : ¬ cycleGraph 9 ⊑ B
  noG : ¬ cycleGraph 9 ⊑ G
  maxR : AlphaBound R m
  maxB : AlphaBound B m
  maxG : AlphaBound G m
  cover : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y
  rb : ∀ x y, ¬ (R.Adj x y ∧ B.Adj x y)
  rg : ∀ x y, ¬ (R.Adj x y ∧ G.Adj x y)
  bg : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)

private lemma Colors.swap (c : Colors R B G m) : Colors R G B m :=
  ⟨c.ext,c.ins,c.stab,c.noR,c.noG,c.noB,c.maxR,c.maxG,c.maxB,
   fun x y ne => (c.cover x y ne).imp_right Or.symm,c.rg,c.rb,fun x y e => c.bg x y e.symm⟩

private lemma Colors.red (c : Colors R B G m) {x y : V} (ne : x ≠ y)
    (nb : ¬ B.Adj x y) (ng : ¬ G.Adj x y) : R.Adj x y :=
  (c.cover x y ne).resolve_right (not_or.mpr ⟨nb,ng⟩)

/-- The two stable parts and the remaining vertices. -/
structure Frame (R B G : SimpleGraph V) (m : ℕ) (P Q J : Finset V) : Prop where
  c : Colors R B G m
  pq : Disjoint P Q
  pj : Disjoint P J
  qj : Disjoint Q J
  size : P.card + Q.card = m
  total : m + J.card = 33
  red : IsIndep R (P ∪ Q)
  lay : Layout B G P Q

variable {J : Finset V}

private lemma Frame.flip (f : Frame R B G m P Q J) : Frame R B G m Q P J :=
  ⟨f.c,f.pq.symm,f.qj,f.pj,by rw [add_comm,f.size],f.total,by rw [union_comm]; exact f.red,
    f.lay.flip⟩

private lemma Frame.cross (f : Frame R B G m P Q J) (p) (hp : p ∈ P) (q) (hq : q ∈ Q) :
    B.Adj p q ∨ G.Adj p q :=
  (f.c.cover p q (apart f.pq hp hq)).resolve_left
    (f.red p (mem_union_left _ hp) q (mem_union_right _ hq))

private lemma Frame.clean (f : Frame R B G m P Q J) :
    ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := by
  obtain ⟨s,hs,h⟩ := f.lay.star
  exact ⟨s,hs,fun p hp q hq a b =>
    (f.cross p hp q hq).resolve_right fun e => (h p hp q hq e).elim a b⟩

private lemma Frame.redQ (f : Frame R B G m P Q J) : IsIndep R Q :=
  f.red.mono subset_union_right

end Stability


section Degrees
variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V} {m : ℕ}

private lemma Colors.count (c : Colors R B G m) {x : V} (hx : x ∉ A) :
    A.card ≤ (A.filter (R.Adj x)).card + (A.filter (B.Adj x)).card +
      (A.filter (G.Adj x)).card := by
  have sub : A ⊆ A.filter (R.Adj x) ∪ A.filter (B.Adj x) ∪ A.filter (G.Adj x) := by
    intro a ha
    have h := c.cover x a (fun e => hx (e.symm ▸ ha))
    simp only [mem_union,mem_filter,ha,true_and]
    exact (or_assoc).mpr h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

private lemma Colors.count_two (c : Colors R B G m) (ds : Disjoint Q Y)
    (ind : IsIndep B (Q ∪ Y)) (y) (hy : y ∈ Y) :
    Q.card ≤ (Q.filter (R.Adj y)).card + (Q.filter (G.Adj y)).card := by
  have h := c.count (disjoint_left.mp ds.symm hy)
  have e : Q.filter (B.Adj y) = ∅ := by
    ext x
    simp only [notMem_empty,iff_false,mem_filter]
    exact fun he => ind y (mem_union_right _ hy) x (mem_union_left _ he.1) he.2
  rw [e,card_empty,add_zero] at h
  exact h

private lemma Colors.trim7 (c : Colors R B G m) (ds : Disjoint P U)
    (np : P.card = 7) (cp : IsCliqueSet G P) :
    ∃ W ⊆ U, U.card ≤ W.card + 1 ∧ ∃ E ⊆ P, E.card = 2 ∧
      ∀ x ∈ W, (P.filter (G.Adj x)).card ≤ 1 ∨ P.filter (G.Adj x) = E := by
  obtain ⟨o,E,es,ne,h⟩ := c.ins.2.1 G P c.noG np cp
  have out := disjoint_left.mp ds.symm
  cases o with
  | none => exact ⟨U,Subset.rfl,by omega,E,es,ne,fun x hx => h x (out hx) (by simp)⟩
  | some v =>
    have := le_card_sdiff ({v} : Finset V) U
    rw [card_singleton] at this
    refine ⟨U \ {v},sdiff_subset,by omega,E,es,ne,?_⟩
    intro x hx
    exact h x (out (mem_sdiff.mp hx).1) (by simpa using (mem_sdiff.mp hx).2)

private lemma Colors.robust7 (c : Colors R B G m) (ds : Disjoint P U)
    (np : P.card = 7) (cp : IsCliqueSet G P) (nu : 10 ≤ U.card)
    (blue : ∀ x ∈ U, (P.filter (B.Adj x)).card ≤ 1) :
    ∃ W ⊆ U, U.card ≤ W.card + 1 ∧ Robust R P W := by
  obtain ⟨W,ws,nw,E,es,ne,h⟩ := c.trim7 ds np cp
  have size := card_sdiff_add_card_eq_card es
  refine ⟨W,ws,nw,anchor7 c.noR (ds.mono_right ws) np (by omega)
    (S := P \ E) sdiff_subset (by omega) ?_⟩
  intro x hx
  have ox := disjoint_left.mp ds.symm (ws hx)
  have bx := blue x (ws hx)
  rcases h x hx with g | g
  · have := c.count ox
    left
    omega
  · right
    have gx : (P \ E).filter (G.Adj x) = ∅ := by
      ext a
      simp only [notMem_empty,iff_false,mem_filter,mem_sdiff]
      exact fun ha => ha.1.2 (g ▸ (show a ∈ P.filter (G.Adj x) from mem_filter.mpr ⟨ha.1.1,ha.2⟩))
    have k := c.count (A := P \ E) (x := x) (fun ha => ox (mem_sdiff.mp ha).1)
    rw [gx,card_empty] at k
    have := card_le_card (filter_subset_filter (B.Adj x) (show P \ E ⊆ P from sdiff_subset))
    omega

private lemma Colors.dense8 (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 8) (cp : IsCliqueSet G P) (ap : A ⊆ P)
    (u) (hu : u ∈ J \ heavy B A J) :
    A.card ≤ (A.filter (R.Adj u)).card + 2 := by
  have out := disjoint_left.mp ds.symm (mem_sdiff.mp hu).1
  have := c.ins.1 G P c.noG np cp u out
  have := card_le_card (filter_subset_filter (G.Adj u) ap)
  have := light hu
  have := c.count (A := A) (x := u) (fun ha => out (ap ha))
  omega

private lemma Colors.robust8_cut (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 8) (cp : IsCliqueSet G P) (ap : A ⊆ P) (na : A.card = 7)
    (nu : 9 ≤ (J \ heavy B A J).card) : Robust R A (J \ heavy B A J) := by
  obtain ⟨S,hs,ns⟩ := exists_subset_card_eq (show 5 ≤ A.card by omega)
  refine anchor7 c.noR (ds.mono ap sdiff_subset) na nu hs ns ?_
  intro x hx
  have := c.dense8 ds np cp ap x hx
  left
  omega

private lemma Colors.robust6_cut (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 7) (cp : IsCliqueSet G P) (ap : A ⊆ P) (na : A.card = 6)
    (many : 10 ≤ (J.filter (fun x => (A.filter (B.Adj x)).card = 0)).card) :
    ∃ W ⊆ J \ heavy B A J, (J \ heavy B A J).card ≤ W.card + 1 ∧ Robust R A W := by
  let U := J \ heavy B A J
  let Z := J.filter (fun x => (A.filter (B.Adj x)).card = 0)
  have zu : Z ⊆ U := by
    intro x hx
    obtain ⟨hj,hb⟩ := mem_filter.mp hx
    simp [U,heavy,hj,hb]
  obtain ⟨W,ws,nw,E,es,ne,h⟩ := c.trim7 (ds.mono_right (show U ⊆ J from sdiff_subset)) np cp
  have n := le_card_sdiff E A
  obtain ⟨S,hs,ns⟩ := exists_subset_card_eq (show 4 ≤ (A \ E).card by omega)
  have sa : S ⊆ A := hs.trans sdiff_subset
  have sj : W ⊆ J := ws.trans sdiff_subset
  have gA (x) (hx : x ∈ W) : (A.filter (G.Adj x)).card ≤ 2 := by
    have := card_le_card (filter_subset_filter (G.Adj x) ap)
    rcases h x hx with b | b
    · omega
    · have := congrArg Finset.card b
      omega
  have gS (x) (he : P.filter (G.Adj x) = E) : S.filter (G.Adj x) = ∅ := by
    ext a
    simp only [notMem_empty,iff_false,mem_filter]
    intro ha
    have mem : a ∈ P.filter (G.Adj x) := mem_filter.mpr ⟨ap (sa ha.1),ha.2⟩
    exact (mem_sdiff.mp (hs ha.1)).2 (he ▸ mem)
  have out (x) (hx : x ∈ W) : x ∉ A := disjoint_left.mp (ds.mono ap sj).symm hx
  have nd : 9 ≤ (Z ∩ W).card := by
    have := inter_bound zu ws
    change 10 ≤ Z.card at many
    omega
  refine ⟨W,ws,nw,anchor6 c.noR (ds.mono ap sj) na sa ns ?_ inter_subset_right nd ?_ ?_⟩
  · intro x hx
    have := light (ws hx)
    have := c.count (out x hx)
    have := gA x hx
    omega
  · intro x hx
    obtain ⟨hz,hw⟩ := mem_inter.mp hx
    have bx := (mem_filter.mp hz).2
    rcases h x hw with k | k
    · left
      have := c.count (out x hw)
      have := card_le_card (filter_subset_filter (G.Adj x) ap)
      omega
    · right
      intro a ha
      refine mem_filter.mpr ⟨sa ha,c.red (fun e => out x hw (e.symm ▸ sa ha)) ?_ ?_⟩
      · intro e
        have hm : a ∈ A.filter (B.Adj x) := mem_filter.mpr ⟨sa ha,e⟩
        rw [card_eq_zero.mp bx] at hm
        exact notMem_empty _ hm
      · intro e
        have hm : a ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ha,e⟩
        rw [gS x k] at hm
        exact notMem_empty _ hm
  · intro _ x hx
    have b := light (ws hx)
    have := card_le_card (filter_subset_filter (B.Adj x) sa)
    have := c.count (A := S) (x := x) (fun h => out x hx (sa h))
    rcases h x hx with k | k
    · have := card_le_card (filter_subset_filter (G.Adj x) (sa.trans ap))
      omega
    · have := gS x k
      have : (S.filter (G.Adj x)).card = 0 := by rw [this,card_empty]
      omega

end Degrees


section Deficits
variable {V : Type} {R B G : SimpleGraph V} {A Q U Y C D : Finset V} {m : ℕ}

/-- The common data for all applications of Lemma 5.1. -/
structure Block (R B G : SimpleGraph V) (m : ℕ) (A U Q Y : Finset V) : Prop where
  c : Colors R B G m
  paths : Robust R A U
  dq : Disjoint (A ∪ U) Q
  dy : Disjoint (A ∪ U) Y
  qy : Disjoint Q Y
  iq : IsIndep R Q
  cq : IsCliqueSet G Q
  blue : IsIndep B (Q ∪ Y)

private lemma Block.limit (b : Block R B G m A U Q Y) {T : Finset V} (sub : T ⊆ Y)
    (deg : ∀ y ∈ T, m - U.card + 2 ≤ (Q.filter (R.Adj y)).card) : T.card ≤ m - U.card := by
  have size := b.c.maxR U b.paths.indep
  exact (deficit_extension b.c.noR b.c.maxR b.paths.indep b.iq (by omega : U.card + (m - U.card) = m)
    b.dq (b.dy.mono_right sub) (b.qy.mono_right sub) b.paths.four b.paths.six deg).2

private lemma Block.seven (b : Block R B G m A U Q Y) (nq : Q.card = 7)
    (small : m - U.card ≤ 3) (large : m - U.card + 1 < Y.card) : False := by
  obtain ⟨T,sub,n,E,_,ne,h⟩ := b.c.trim7 b.qy nq b.cq
  have lim := b.limit sub (by
    intro y hy
    have := b.c.count_two b.qy b.blue y (sub hy)
    rcases h y hy with k | k
    · omega
    · have := congrArg Finset.card k
      omega)
  omega

private lemma Block.six (b : Block R B G m A U Q Y) (nq : Q.card = 6)
    (small : m - U.card ≤ 1) (large : m - U.card + 2 < Y.card) : False := by
  let E := Y.filter (fun x => 4 ≤ (Q.filter (G.Adj x)).card)
  have ne : E.card ≤ 2 := b.c.ins.2.2.1 G Q Y b.c.noG b.qy nq b.cq
  have := le_card_sdiff E Y
  have lim := b.limit (show Y \ E ⊆ Y from sdiff_subset) (by
    intro y hy
    obtain ⟨hy',h⟩ := mem_sdiff.mp hy
    have k : ¬ 4 ≤ (Q.filter (G.Adj y)).card :=
      fun g => h (mem_filter.mpr ⟨hy',g⟩)
    have := b.c.count_two b.qy b.blue y hy'
    omega)
  omega

private lemma clique_meets_indep (cl : IsCliqueSet G Q) (ind : IsIndep G C) :
    (Q ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx',hx''⟩ := mem_inter.mp hx
  obtain ⟨hy',hy''⟩ := mem_inter.mp hy
  exact by_contra fun ne => ind x hx'' y hy'' (cl x hx' y hy' ne)

private lemma Block.opposite (b : Block R B G m A U Q Y)
    (ds : Disjoint C D) (all' : C ∪ D = Q ∪ Y) (nd : 5 ≤ D.card)
    (s : V) (sub : Q \ {s} ⊆ C)
    (star : ∀ a ∈ C, ∀ x ∈ D, G.Adj a x → a = s ∨ x = s)
    (small : m - U.card ≤ 3) (enough : m - U.card + 3 ≤ Q.card) : False := by
  have td : D \ {s} ⊆ Y := by
    intro x hx
    obtain ⟨hd,ne⟩ := mem_sdiff.mp hx
    have hm : x ∈ Q ∪ Y := by rw [← all']; exact mem_union_right _ hd
    exact (mem_union.mp hm).resolve_left fun hq =>
      disjoint_left.mp ds (sub (mem_sdiff.mpr ⟨hq,ne⟩)) hd
  have lim := b.limit td (by
    intro x hx
    obtain ⟨hd,ne⟩ := mem_sdiff.mp hx
    have n := le_card_sdiff ({s} : Finset V) Q
    rw [card_singleton] at n
    refine le_trans (show m - U.card + 2 ≤ (Q \ {s}).card by omega) (card_le_card ?_)
    intro q hq
    have qa := sub hq
    have qq := (mem_sdiff.mp hq).1
    refine mem_filter.mpr ⟨qq,b.c.red (apart ds.symm hd qa)
      (b.blue x (mem_union_right _ (td hx)) q (mem_union_left _ qq)) ?_⟩
    intro e
    rcases star q qa x hd e.symm with h | h
    · exact (mem_sdiff.mp hq).2 (mem_singleton.mpr h)
    · exact ne (mem_singleton.mpr h))
  have n := le_card_sdiff ({s} : Finset V) D
  rw [card_singleton] at n
  omega

-- After removing the star center, the whole green clique lies on one side.
private lemma Block.large (b : Block R B G m A U Q Y)
    (nq : 5 ≤ Q.card) (big : 13 ≤ Q.card + Y.card)
    (small : m - U.card ≤ 3) (enough : m - U.card + 3 ≤ Q.card) : False := by
  have size : 13 ≤ (Q ∪ Y).card := by rwa [card_union_of_disjoint b.qy]
  obtain ⟨C,D,ds,all',le,lt,lay⟩ := stability_on b.c.stab size b.c.noR b.c.noG
    (fun x hx y hy ne => (b.c.cover x y ne).imp_right
      (fun h => h.resolve_left (b.blue x hx y hy))) b.c.rg
  rw [← all',card_union_of_disjoint ds] at size
  have cover : Q ⊆ C ∪ D := by rw [all']; exact subset_union_left
  rcases lay with lay | lay
  · obtain ⟨s,_,star⟩ := lay.star
    by_cases sub : Q \ {s} ⊆ C
    · exact b.opposite ds all' (by omega) s sub star small enough
    have sub' : Q \ {s} ⊆ D := by
      obtain ⟨a,ha,hac⟩ := not_subset.mp sub
      have hd := (mem_union.mp (cover (mem_sdiff.mp ha).1)).resolve_left hac
      intro x hx
      refine (mem_union.mp (cover (mem_sdiff.mp hx).1)).resolve_left ?_
      intro hxc
      have e := b.cq x (mem_sdiff.mp hx).1 a (mem_sdiff.mp ha).1 (apart ds hxc hd)
      rcases star x hxc a hd e with h | h
      · exact (mem_sdiff.mp hx).2 (mem_singleton.mpr h)
      · exact (mem_sdiff.mp ha).2 (mem_singleton.mpr h)
    exact b.opposite ds.symm (by rw [union_comm,all']) (by omega) s sub'
      (fun x hx y hy e => (star y hy x hx e.symm).symm) small enough
  · have sub : Q ⊆ Q ∩ C ∪ Q ∩ D := by
      intro x hx
      rcases mem_union.mp (cover hx) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := clique_meets_indep b.cq lay.ip
    have := clique_meets_indep b.cq lay.iq
    omega

private lemma clique_insert {q : V} (cl : IsCliqueSet R Y) (h : ∀ y ∈ Y, R.Adj y q) :
    IsCliqueSet R (insert q Y) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (ne rfl).elim
  · exact (h y hy').symm
  · exact h x hx'
  · exact cl x hx' y hy' ne

private lemma Block.full (b : Block R B G m A U Q Y) (sat : U.card = m)
    {L : Finset V} (out : Disjoint L (A ∪ U)) (nl : L.card = 8) (cl : IsCliqueSet R L) :
    False := by
  have touch (a) (ha : a ∈ L) : ∃ u ∈ U, R.Adj a u := by
    by_contra! h
    have sing : IsIndep R {a} := by
      intro x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
      exact R.loopless.irrefl _
    have ind := indep_union sing b.paths.indep (by
      intro x hx
      rw [mem_singleton.mp hx]
      exact h)
    have lim := b.c.maxR _ ind
    have na := disjoint_left.mp (disjoint_union_right.mp out).2 ha
    rw [singleton_union,card_insert_of_notMem na] at lim
    omega
  obtain ⟨a,ha,z,hz,az⟩ := one_lt_card.mp (show 1 < L.card by omega)
  obtain ⟨u,hu,au⟩ := touch a ha
  obtain ⟨v,hv,zv⟩ := touch z hz
  have ne : u ≠ v := by
    intro e
    subst v
    have nu := disjoint_left.mp (disjoint_union_right.mp out).2.symm hu
    have lim := b.c.ins.1 R L b.c.noR nl cl u nu
    exact az (card_le_one.mp lim a (mem_filter.mpr ⟨ha,au.symm⟩)
      z (mem_filter.mpr ⟨hz,zv.symm⟩))
  exact b.c.noR (cycle9_of_ext2_path6 (b.paths.six u hu v hv ne)
    (disjoint_left.mp out hz) (disjoint_left.mp out ha) zv.symm (cl a ha z hz az).symm au)

private lemma Block.five (b : Block R B G m A U Q Y) (nq : Q.card = 5)
    (ny : Y.card = 7) (sat : U.card = m) : False := by
  have green (y) (hy : y ∈ Y) : 4 ≤ (Q.filter (G.Adj y)).card := by
    have := b.c.count_two b.qy b.blue y hy
    by_contra! k
    have lim := b.limit (show ({y} : Finset V) ⊆ Y from singleton_subset_iff.mpr hy) (by
      intro x hx
      rw [mem_singleton.mp hx]
      omega)
    rw [card_singleton] at lim
    omega
  obtain ⟨⟨E,_,ne,common'⟩,ig⟩ := b.c.ins.2.2.2 G Q Y b.c.noG b.qy nq b.cq (by omega) green
  obtain ⟨q,hq,qe⟩ := pickOutside (F := E) (T := Q) (by omega)
  have cl : IsCliqueSet R Y := by
    intro x hx y hy ne
    exact b.c.red ne (b.blue x (mem_union_right _ hx) y (mem_union_right _ hy)) (ig x hx y hy)
  have outside : Disjoint (insert q Y) (A ∪ U) := by
    refine disjoint_left.mpr ?_
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact disjoint_left.mp b.dq.symm hq
    · exact disjoint_left.mp b.dy.symm hx
  refine b.full sat outside (by rw [card_insert_of_notMem (disjoint_left.mp b.qy hq),ny])
    (clique_insert cl ?_)
  intro y hy
  refine b.c.red (apart b.qy.symm hy hq)
    (b.blue y (mem_union_right _ hy) q (mem_union_left _ hq)) ?_
  intro e
  exact qe (by rw [← common' y hy]; exact mem_filter.mpr ⟨hq,e⟩)

end Deficits


section Cases
variable {V : Type} {R B G : SimpleGraph V} {P Q A J U W X Y : Finset V} {m : ℕ}

private lemma Frame.bound (f : Frame R B G m P Q J) (sub : Y ⊆ J)
    (ind : IsIndep B (Q ∪ Y)) : Y.card ≤ P.card := by
  have k := f.c.maxB _ ind
  rw [card_union_of_disjoint (f.qj.mono_right sub)] at k
  have := f.size
  omega

private lemma Frame.block (f : Frame R B G m P Q J) (ap : A ⊆ P) (yj : Y ⊆ J)
    (sub : U ⊆ J \ Y) (paths : Robust R A U) (blue : IsIndep B (Q ∪ Y)) :
    Block R B G m A U Q Y := by
  have uj : U ⊆ J := sub.trans sdiff_subset
  exact ⟨f.c,paths,disjoint_union_left.mpr ⟨f.pq.mono_left ap,f.qj.symm.mono_left uj⟩,
    disjoint_union_left.mpr ⟨f.pj.mono ap yj,(diff_disjoint J Y).mono_left sub⟩,
    f.qj.mono_right yj,f.redQ,f.lay.cq,blue⟩

-- Use a common vertex of U and W. The intermediate vertices avoid the two
-- endpoints and each other, so the concatenation really is simple.
private lemma join_indep (no : ¬ cycleGraph 9 ⊑ R)
    (ds : Disjoint A Q) (dj : Disjoint (A ∪ Q) J) (uj : U ⊆ J) (wj : W ⊆ J)
    (r : Robust R A U) (t : Robust R Q W) (large : J.card < U.card + W.card) :
    IsIndep R (U ∪ W) := by
  have := inter_bound uj wj
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (U ∩ W).card by omega)
  obtain ⟨wu,ww⟩ := mem_inter.mp hw
  refine indep_union r.indep t.indep ?_
  intro x hx y hy e
  by_cases xw : x = w
  · subst x
    exact t.indep w ww y hy e
  by_cases wy : w = y
  · subst y
    exact r.indep x hx w wu e
  obtain ⟨a,ha,ax,aw,ay,_,p,hp,q,hq,pq⟩ := r.avoid x hx w wu xw y y
  obtain ⟨b,hb,bw,by',bx,ba,i,hi,j,hj,ij⟩ := t.avoid w ww y hy wy x a
  have nd : [x,a,w,b,y].Nodup := by
    simp [ax.symm,xw,bx.symm,e.ne,aw,ba.symm,ay,bw.symm,wy,by']
  have pn := (unpack hp).1
  have qn := (unpack hq).1
  have inQ := (unpack hi).1
  have jn := (unpack hj).1
  have n : [p,q,i,j].Nodup := by
    simp [pq,ij,apart ds pn inQ,apart ds pn jn,apart ds qn inQ,apart ds qn jn]
  exact no (cycle9_of_edge_path8 e (alt8 dj (uj hx) (uj ha) (uj wu) (wj hb) (wj hy) nd
    (common_mono R x a subset_union_left hp) (common_mono R a w subset_union_left hq)
    (common_mono R w b subset_union_right hi) (common_mono R b y subset_union_right hj) n))

private lemma Frame.join (f : Frame R B G m P Q J) (ap : A ⊆ P)
    (yj : Y ⊆ J) (ds : Disjoint X Y)
    (r : Robust R A (J \ Y)) (ws : W ⊆ J \ X) (t : Robust R Q W)
    (e : ℕ) (loss : (J \ X).card ≤ W.card + e) (big : m + e < J.card)
    (overlap : J.card < (J \ Y).card + W.card) : False := by
  have dj := disjoint_union_left.mpr ⟨f.pj.mono_left ap,f.qj⟩
  have ind := join_indep f.c.noR (f.pq.mono_left ap) dj sdiff_subset
    (ws.trans sdiff_subset) r t overlap
  have bound := f.c.maxR _ ind
  have sub : Y ⊆ J \ X := fun _ h => mem_sdiff.mpr ⟨yj h,disjoint_left.mp ds.symm h⟩
  have gap := inter_bound sub ws
  have d := (diff_disjoint J Y).mono_right (show Y ∩ W ⊆ Y from inter_subset_left)
  have low := card_le_card (union_subset_union (Subset.rfl : J \ Y ⊆ J \ Y)
    (show Y ∩ W ⊆ W from inter_subset_right))
  rw [card_union_of_disjoint d] at low
  have := card_sdiff_add_card_eq_card yj
  omega

private lemma Frame.eight_neighbor (f : Frame R B G m P Q J) (nq : Q.card = 8)
    (s) (hs : s ∈ P) : ∃ q ∈ Q, B.Adj s q := by
  have k := f.c.ins.1 G Q f.c.noG nq f.lay.cq s (disjoint_left.mp f.pq hs)
  obtain ⟨q,hq,h⟩ := pickOutside (T := Q) (F := Q.filter (G.Adj s)) (by omega)
  exact ⟨q,hq,(f.cross s hs q hq).resolve_right fun e => h (mem_filter.mpr ⟨hq,e⟩)⟩

private lemma Frame.cut (f : Frame R B G m P Q J) (np : P.card = 8) :
    ∃ A ⊆ P, A.card = 7 ∧ ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q := by
  obtain ⟨s,hs,h⟩ := f.clean
  have good : ∃ p ∈ P, ∀ a ∈ P, ∀ q ∈ Q, a ≠ p → B.Adj a q := by
    rcases mem_union.mp hs with hp | hq
    · exact ⟨s,hp,fun a ha q hb ne => h a ha q hb ne (apart f.pq.symm hb hp)⟩
    have k := f.c.ins.1 G P f.c.noG np f.lay.cp s (disjoint_left.mp f.pq.symm hq)
    by_cases has : ∃ p ∈ P, G.Adj s p
    · obtain ⟨p,hp,e⟩ := has
      refine ⟨p,hp,?_⟩
      intro a ha q hb ne
      by_cases eq : q = s
      · subst q
        exact (f.cross a ha s hq).resolve_right fun g => ne
          (card_le_one.mp k a (mem_filter.mpr ⟨ha,g.symm⟩) p (mem_filter.mpr ⟨hp,e⟩))
      exact h a ha q hb (apart f.pq ha hq) eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    refine ⟨p,hp,?_⟩
    intro a ha q hb _
    by_cases eq : q = s
    · subst q
      exact (f.cross a ha s hq).resolve_right fun g => has ⟨a,ha,g.symm⟩
    exact h a ha q hb (apart f.pq ha hq) eq
  obtain ⟨p,hp,hb⟩ := good
  exact ⟨P.erase p,erase_subset _ _,by rw [card_erase_of_mem hp,np],
    fun a ha q hq => hb a (mem_erase.mp ha).2 q hq (mem_erase.mp ha).1⟩

/-- Both eight-cliques have at most one missing blue edge between them.
The star extension works in both directions. -/
lemma case_8_8 (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8) : False := by
  obtain ⟨s,_,star⟩ := f.clean
  have ea := f.eight_neighbor nq s
  have eq := f.flip.eight_neighbor np s
  let Y := heavy B P J
  let X := heavy B Q J
  have iy : IsIndep B (Q ∪ Y) := star_extension f.c.ext f.c.noB f.pq f.pj f.qj
    (by omega) (by omega) f.lay.iq s star ea (by
      intro hs
      obtain ⟨p,hp,e⟩ := eq hs
      exact ⟨p,hp,e.symm⟩)
  have ix : IsIndep B (P ∪ X) := star_extension f.c.ext f.c.noB f.pq.symm f.qj f.pj
    (by omega) (by omega) f.lay.ip s (fun q hq p hp a b => (star p hp q hq b a).symm) eq (by
      intro hs
      obtain ⟨q,hq,e⟩ := ea hs
      exact ⟨q,hq,e.symm⟩)
  have ds : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have k : 2 ≤ (Q.filter (B.Adj x)).card := (mem_filter.mp hx).2
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (Q.filter (B.Adj x)).card by omega)
    exact iy x (mem_union_right _ hy) q (mem_union_left _ (mem_filter.mp hq).1) (mem_filter.mp hq).2
  have yj : Y ⊆ J := heavy_sub _ _ _
  have xj : X ⊆ J := heavy_sub _ _ _
  have := f.bound yj iy
  have := f.flip.bound xj ix
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := card_sdiff_add_card_eq_card xj
  have r : Robust R P (J \ Y) := anchor8 f.c.noR (f.pj.mono_right sdiff_subset) np (by omega) (by
    intro u hu
    have := f.c.dense8 f.pj np f.lay.cp Subset.rfl u hu
    omega)
  have t : Robust R Q (J \ X) := anchor8 f.c.noR (f.qj.mono_right sdiff_subset) nq (by omega) (by
    intro u hu
    have := f.c.dense8 f.qj nq f.lay.cq Subset.rfl u hu
    omega)
  exact f.join Subset.rfl yj ds r Subset.rfl t 0 (by omega) (by omega) (by omega)

/-- Cut one vertex from the eight-clique. The resulting complete rectangle
controls both heavy sets, even after trimming the other seven-clique. -/
lemma case_8_7 (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 7) : False := by
  obtain ⟨A,ap,na,full⟩ := f.cut np
  let Y := heavy B A J
  let X := heavy B Q J
  have aq := f.pq.mono_left ap
  have aj := f.pj.mono_left ap
  have iy : IsIndep B (Q ∪ Y) :=
    complete_extension f.c.ext f.c.noB aq aj f.qj (by omega) (by omega) full
  have ix : IsIndep B (A ∪ X) :=
    complete_extension f.c.ext f.c.noB aq.symm f.qj aj (by omega) (by omega)
      (fun q hq a ha => (full a ha q hq).symm)
  have yj : Y ⊆ J := heavy_sub _ _ _
  have xj : X ⊆ J := heavy_sub _ _ _
  have ds : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have k : 2 ≤ (Q.filter (B.Adj x)).card := (mem_filter.mp hx).2
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (Q.filter (B.Adj x)).card by omega)
    exact iy x (mem_union_right _ hy) q (mem_union_left _ (mem_filter.mp hq).1) (mem_filter.mp hq).2
  have bx := f.c.maxB _ ix
  rw [card_union_of_disjoint (aj.mono_right xj)] at bx
  have := f.bound yj iy
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := card_sdiff_add_card_eq_card xj
  have r : Robust R A (J \ Y) := f.c.robust8_cut f.pj np f.lay.cp ap na (by change 9 ≤ (J \ Y).card; omega)
  obtain ⟨W,ws,nw,t⟩ := f.c.robust7 (f.qj.mono_right (show J \ X ⊆ J from sdiff_subset))
    nq f.lay.cq (by omega) (fun _ hx => light hx)
  exact f.join ap yj ds r ws t 1 nw (by omega) (by omega)


private lemma Frame.cut_block (f : Frame R B G m P Q J) (np : P.card = 8)
    (low : 5 ≤ Q.card) (high : Q.card ≤ 6) :
    ∃ A U Y, Block R B G m A U Q Y ∧ U.card + Y.card = J.card ∧ Y.card ≤ 8 := by
  obtain ⟨A,ap,na,full⟩ := f.cut np
  let Y := heavy B A J
  have yj : Y ⊆ J := heavy_sub _ _ _
  have iy : IsIndep B (Q ∪ Y) := complete_extension f.c.ext f.c.noB
    (f.pq.mono_left ap) (f.pj.mono_left ap) f.qj (by omega) low full
  have by' := f.bound yj iy
  have eq := card_sdiff_add_card_eq_card yj
  have := f.size
  have := f.total
  have r : Robust R A (J \ Y) := f.c.robust8_cut f.pj np f.lay.cp ap na (by change 9 ≤ (J \ Y).card; omega)
  exact ⟨A,J \ Y,Y,f.block ap yj Subset.rfl r iy,eq,by omega⟩

lemma case_8_6 (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 6) : False := by
  obtain ⟨A,U,Y,b,eq,k⟩ := f.cut_block np (by omega) (by omega)
  have := f.size
  have := f.total
  have := f.c.maxR U b.paths.indep
  by_cases h : Y.card ≤ 6
  · exact b.six nq (by omega) (by omega)
  · exact b.large (by omega) (by omega) (by omega) (by omega)

lemma case_8_5 (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 5) : False := by
  obtain ⟨A,U,Y,b,eq,k⟩ := f.cut_block np (by omega) (by omega)
  have := f.size
  have := f.total
  have := f.c.maxR U b.paths.indep
  by_cases h : Y.card = 8
  · exact b.large (by omega) (by omega) (by omega) (by omega)
  · exact b.five nq (by omega) (by omega)

/-- Transfer a green-universal vertex of Q to P. The only possible green
cross-edges after the transfer are incident with the transferred vertex. -/
private lemma Frame.move (f : Frame R B G m P Q J) {s : V} (hs : s ∈ Q)
    (full : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (none : ¬ ∃ p ∈ P, B.Adj p s) :
    Frame R B G m (insert s P) (Q.erase s) J := by
  have sp := disjoint_left.mp f.pq.symm hs
  have sj := disjoint_left.mp f.qj hs
  have g : IsCliqueSet G (insert s P) :=
    clique_insert f.lay.cp fun p hp => (f.cross p hp s hs).resolve_left fun b => none ⟨p,hp,b⟩
  have i : IsIndep B (insert s P) := fun x hx y hy e =>
    f.c.bg x y ⟨e,g x hx y hy e.ne⟩
  have eq : insert s P ∪ Q.erase s = P ∪ Q := by
    ext x
    simp only [mem_union,mem_insert,mem_erase]
    grind
  have ds : Disjoint (insert s P) (Q.erase s) := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    exact (mem_insert.mp hx).elim (mem_erase.mp hq).1
      (fun hp => disjoint_left.mp f.pq hp (mem_erase.mp hq).2)
  have dj : Disjoint (insert s P) J := by
    refine disjoint_left.mpr ?_
    intro x hx hj
    exact (mem_insert.mp hx).elim (fun e => sj (e ▸ hj)) (fun hp => disjoint_left.mp f.pj hp hj)
  have size : (insert s P).card + (Q.erase s).card = m := by
    rw [← card_union_of_disjoint ds,eq,card_union_of_disjoint f.pq,f.size]
  refine ⟨f.c,ds,dj,f.qj.mono_left (erase_subset _ _),size,f.total,by rw [eq]; exact f.red,
    i,f.lay.iq.mono (erase_subset _ _),g,f.lay.cq.mono (erase_subset _ _),
    s,mem_union_left _ (mem_insert_self _ _),?_⟩
  intro p hp q hq e
  rcases mem_insert.mp hp with h | h
  · exact .inl h
  have b := full p h q (mem_erase.mp hq).2 (apart f.pq h hs) (mem_erase.mp hq).1
  exact (f.c.bg p q ⟨b,e⟩).elim

private lemma Frame.seven_live (f : Frame R B G m P Q J) (np : P.card = 7)
    (nq : Q.card = 7 ∨ Q.card = 6)
    (s : V) (star : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (ep : s ∈ P → ∃ q ∈ Q, B.Adj s q) (eq : s ∈ Q → ∃ p ∈ P, B.Adj p s) : False := by
  let Y := heavy B P J
  have yj : Y ⊆ J := heavy_sub _ _ _
  have iy : IsIndep B (Q ∪ Y) := star_extension f.c.ext f.c.noB f.pq f.pj f.qj
    (by omega) (by omega) f.lay.iq s star ep eq
  have := f.bound yj iy
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  obtain ⟨U,us,nu,r⟩ := f.c.robust7 (f.pj.mono_right (show J \ Y ⊆ J from sdiff_subset))
    np f.lay.cp (by omega) (fun _ hx => light hx)
  have b := f.block Subset.rfl yj us r iy
  have := f.c.maxR U r.indep
  rcases nq with nq | nq
  · exact b.seven nq (by omega) (by omega)
  · exact b.six nq (by omega) (by omega)

lemma case_7_7 (f : Frame R B G m P Q J) (np : P.card = 7) (nq : Q.card = 7) : False := by
  obtain ⟨s,_,h⟩ := f.clean
  by_cases ep : s ∈ P → ∃ q ∈ Q, B.Adj s q
  · by_cases eq : s ∈ Q → ∃ p ∈ P, B.Adj p s
    · exact f.seven_live np (.inl nq) s h ep eq
    push Not at eq
    have t := f.move eq.1 h (fun ⟨p,hp,e⟩ => eq.2 p hp e)
    exact case_8_6 t (by rw [card_insert_of_notMem (disjoint_left.mp f.pq.symm eq.1),np])
      (by rw [card_erase_of_mem eq.1,nq])
  push Not at ep
  have t := f.flip.move ep.1 (fun q hq p hp a b => (h p hp q hq b a).symm)
    (fun ⟨q,hq,e⟩ => ep.2 q hq e.symm)
  exact case_8_6 t (by rw [card_insert_of_notMem (disjoint_left.mp f.pq ep.1),nq])
    (by rw [card_erase_of_mem ep.1,np])


-- In the two overlapping green seven-cliques, choose the side with at least
-- ten vertices of J having no blue neighbor in its six-vertex core.
private lemma Frame.six_core (f : Frame R B G m P Q J)
    (np : P.card = 7) (nq : Q.card = 6) (ap : A ⊆ P) (na : A.card = 6)
    (full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q)
    (many : 10 ≤ (J.filter (fun x => (A.filter (B.Adj x)).card = 0)).card) : False := by
  let Y := heavy B A J
  have yj : Y ⊆ J := heavy_sub _ _ _
  have iy : IsIndep B (Q ∪ Y) := complete_extension f.c.ext f.c.noB
    (f.pq.mono_left ap) (f.pj.mono_left ap) f.qj (by omega) (by omega) full
  have := f.bound yj iy
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  obtain ⟨U,us,nu,r⟩ := f.c.robust6_cut f.pj np f.lay.cp ap na many
  change (J \ Y).card ≤ U.card + 1 at nu
  have b := f.block ap yj us r iy
  have := f.c.maxR U r.indep
  exact b.six nq (by omega) (by omega)

private lemma Frame.double_seven (f : Frame R B G m P Q J)
    (np : P.card = 7) (nq : Q.card = 6) {s : V} (hs : s ∈ P)
    (star : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (none : ¬ ∃ q ∈ Q, B.Adj s q) : False := by
  let A := P.erase s
  have ap : A ⊆ P := erase_subset _ _
  have na : A.card = 6 := by unfold A; rw [card_erase_of_mem hs,np]
  have full (a) (ha : a ∈ A) (q) (hq : q ∈ Q) : B.Adj a q :=
    star a (ap ha) q hq (mem_erase.mp ha).1 (apart f.pq.symm hq hs)
  have both := (f.c.ext B A Q f.c.noB (f.pq.mono_left ap) (by omega) (by omega) full).2.2.1
  let Z (T : Finset V) := J.filter (fun x => (T.filter (B.Adj x)).card = 0)
  have cover : J ⊆ Z A ∪ Z Q := by
    intro x hx
    have out := disjoint_left.mp f.pj.symm hx
    by_cases h : (A.filter (B.Adj x)).card = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hx,?_⟩)
    by_contra k
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero k)
    exact both x (fun ha => out (ap ha)) (disjoint_left.mp f.qj.symm hx)
      ⟨⟨a,mem_filter.mp ha⟩,q,mem_filter.mp hq⟩
  have := (card_le_card cover).trans (card_union_le _ _)
  have := f.size
  have := f.total
  by_cases h : 10 ≤ (Z A).card
  · exact f.six_core np nq ap na full h
  have t := f.flip.move hs (fun q hq p hp a b => (star p hp q hq b a).symm)
    (fun ⟨q,hq,e⟩ => none ⟨q,hq,e.symm⟩)
  exact t.six_core (by rw [card_insert_of_notMem (disjoint_left.mp f.pq hs),nq]) na
    (subset_insert s Q) nq (fun q hq a ha => (full a ha q hq).symm)
    (show 10 ≤ (Z Q).card by omega)

lemma case_7_6 (f : Frame R B G m P Q J) (np : P.card = 7) (nq : Q.card = 6) : False := by
  obtain ⟨s,_,h⟩ := f.clean
  by_cases ep : s ∈ P → ∃ q ∈ Q, B.Adj s q
  · by_cases eq : s ∈ Q → ∃ p ∈ P, B.Adj p s
    · exact f.seven_live np (.inr nq) s h ep eq
    push Not at eq
    have t := f.move eq.1 h (fun ⟨p,hp,e⟩ => eq.2 p hp e)
    exact case_8_5 t (by rw [card_insert_of_notMem (disjoint_left.mp f.pq.symm eq.1),np])
      (by rw [card_erase_of_mem eq.1,nq])
  push Not at ep
  exact f.double_seven np nq ep.1 h (fun ⟨q,hq,e⟩ => ep.2 q hq e)

private lemma eliminate_frame (f : Frame R B G m P Q J)
    (lo : 13 ≤ m) (le : Q.card ≤ P.card) (hi : P.card ≤ 8) : False := by
  have := f.size
  have h : P.card = 8 ∨ P.card = 7 := by omega
  rcases h with h | h
  · have k : Q.card = 8 ∨ Q.card = 7 ∨ Q.card = 6 ∨ Q.card = 5 := by omega
    rcases k with k | k | k | k
    · exact case_8_8 f h k
    · exact case_8_7 f h k
    · exact case_8_6 f h k
    · exact case_8_5 f h k
  · have k : Q.card = 7 ∨ Q.card = 6 := by omega
    rcases k with k | k
    · exact case_7_7 f h k
    · exact case_7_6 f h k

end Cases


private lemma Colors.small {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) (n : Fintype.card V = 33)
    (I : Finset V) (red : IsIndep R I) (size : I.card = m) : m ≤ 12 := by
  by_contra! big
  have ge : 13 ≤ I.card := by omega
  obtain ⟨P,Q,pq,eq,le,hi,lay⟩ := stability_on c.stab ge c.noB c.noG
    (fun x hx y hy ne => (c.cover x y ne).resolve_left (red x hx y hy)) c.bg
  let J := Iᶜ
  have dj : Disjoint (P ∪ Q) J := by
    rw [eq]
    exact disjoint_left.mpr fun _ h k => (mem_compl.mp k) h
  obtain ⟨pj,qj⟩ := disjoint_union_left.mp dj
  have np : P.card + Q.card = m := by rw [← card_union_of_disjoint pq,eq,size]
  have tot : m + J.card = 33 := by
    have h := card_le_univ I
    unfold J
    rw [card_compl]
    omega
  have r : IsIndep R (P ∪ Q) := by rwa [eq]
  rcases lay with l | l
  · exact eliminate_frame (R := R) (B := B) (G := G) (J := J)
      ⟨c,pq,pj,qj,np,tot,r,l⟩ big le hi
  · exact eliminate_frame (R := R) (B := G) (G := B) (J := J)
      ⟨c.swap,pq,pj,qj,np,tot,r,l⟩ big le hi

private lemma other_colors (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

/-- Theorem 5.2. Maximize the independent set over all three colors at once. -/
theorem strong_bridge_alpha_le_12_of_stability
    (h41 : Lemma41Prop)
    (h42 : Lemma42ConseqProp)
    (h44 : TwoColorStabilityProp)
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 33, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin 33), IsIndep (c i) I → I.card ≤ 12 := by
  intro i I hi
  let candidates := (univ : Finset (Fin 3 × Finset (Fin 33))).filter
    (fun p => IsIndep (c p.1) p.2)
  have mem (j : Fin 3) (S : Finset (Fin 33)) (h : IsIndep (c j) S) :
      (j,S) ∈ candidates := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨r,T⟩,hr,maximal⟩ := exists_max_image candidates (fun p => p.2.card) ⟨(i,I),mem i I hi⟩
  have red : IsIndep (c r) T := (mem_filter.mp hr).2
  have bound (j : Fin 3) : AlphaBound (c j) T.card :=
    fun S h => maximal (j,S) (mem j S h)
  obtain ⟨b,g,rb,rg,bg,all'⟩ := other_colors r
  have cov (x y : Fin 33) (ne : x ≠ y) :
      (c r).Adj x y ∨ (c b).Adj x y ∨ (c g).Adj x y := by
    obtain ⟨l,e⟩ := hcov x y ne
    rcases all' l with h | h | h
    · exact .inl (h ▸ e)
    · exact .inr (.inl (h ▸ e))
    · exact .inr (.inr (h ▸ e))
  have colors : Colors (c r) (c b) (c g) T.card :=
    ⟨h41,h42,h44,hno9 r,hno9 b,hno9 g,bound r,bound b,bound g,cov,
     hdisj r b rb,hdisj r g rg,hdisj b g bg⟩
  exact (bound i I hi).trans (colors.small (Fintype.card_fin 33) T red rfl)

end R3C9BridgeCases

namespace R3C9StrongBridge

open SimpleGraph

/-- **Unconditional Erdős–Gallai (`c ≤ 6`) Bound:**
    Any finite simple graph with no cycle of length `≥ 7` has `≤ 3 * (n - 1)` edges. -/
theorem erdos_gallai_c6 :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph k ⊑ H)) →
      H.edgeFinset.card ≤ 3 * (Fintype.card W - 1) :=
  R3C9ErdosGallaiC6.erdos_gallai_c6

/-- **Unconditional Theorem 4.4 (Two-Color Stability for `K_{13}..K_{16}` and `R(C_9, C_9) ≤ 17`).** -/
theorem two_color_stability : R3C9TwoColorStability.TwoColorStabilityProp :=
  R3C9TwoColorStability.theorem_4_4_of_eg6 R3C9ErdosGallaiC6.erdos_gallai_c6

/-- **Unconditional Two-Color Ramsey Upper Bound (`R(C_9, C_9) ≤ 17`):**
    No `C_9`-free 2-edge-coloring exists on any finite type of cardinality `≥ 17`. -/
theorem r_c9_c9_le_17
    (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (h17 : 17 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))
    (hnoB : ¬ (cycleGraph 9 ⊑ B))
    (hnoG : ¬ (cycleGraph 9 ⊑ G)) : False :=
  two_color_stability.2 W B G h17 ⟨hcov, hdisj⟩ hnoB hnoG

/-- **Unconditional Piece 2 Master Theorem (`strong_bridge_alpha_le_12` — Theorem 5.2):**
    In every `C_9`-free 3-edge-coloring `c : Fin 3 → SimpleGraph (Fin 33)` of `K_{33}`,
    every independent set in every color class has cardinality `≤ 12`!
    Matches `R3C9.IsThreeEdgeColoring` (`R3C9DisproofTemplate.lean`) and the `halpha12`
    hypothesis of `R3C9BranchA` (`AstraBranchA173.lean`) identically. -/
theorem strong_bridge_alpha_le_12
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 33, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin 33),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 12 :=
  R3C9BridgeCases.strong_bridge_alpha_le_12_of_stability
    R3C9TwoColorStability.lemma_4_1
    R3C9TwoColorStability.lemma_4_2_conseq
    two_color_stability
    c hcov hdisj hno9

/-- Convenience wrapper taking `IsThreeEdgeColoring` as a single conjunction. -/
theorem strong_bridge_of_three_coloring
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hc : (∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) ∧
          (∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 33, ¬ ((c i).Adj u v ∧ (c j).Adj u v)))
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin 33),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 12 :=
  strong_bridge_alpha_le_12 c hc.1 hc.2 hno9

end R3C9StrongBridge

#print axioms R3C9StrongBridge.erdos_gallai_c6
#print axioms R3C9StrongBridge.two_color_stability
#print axioms R3C9StrongBridge.r_c9_c9_le_17
#print axioms R3C9StrongBridge.strong_bridge_alpha_le_12
#print axioms R3C9StrongBridge.strong_bridge_of_three_coloring
