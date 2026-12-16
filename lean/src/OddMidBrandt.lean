import OddMidBase
import OddMidKopylov
import OddMidDense

/-!
# Bondy Weakly-Pancyclic Theorem (`e > n^2 / 4`), Füredi–Gunderson `f_k(t)`, and Unconditional Dense Branch A

Proves from first principles in stock Lean 4.33.1 (ZERO `sorry`, ZERO HFS):
1. `OddMid.bondy_weakly_pancyclic`: Every graph `G[S]` with `S.card ^ 2 / 4 < edges G S`
   and a cycle of length `ℓ ≥ m ≥ 3` contains a cycle of length `m`.
2. `OddMid.furedi_gunderson`: For every `k ≥ 2`, every `C_{2k+1}`-free induced subgraph
   `G[S]` satisfies `edges G S ≤ fg k S.card`.
3. `OddMid.dense_branchA_bound`: Unconditional Dense Branch A for ALL `6 ≤ k ≤ 17`
   (eliminating the `hfg` hypothesis from `OddMidDense.dense_branchA_of_fg`).
-/

open SimpleGraph Finset

namespace OddMid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

/-! ## 1. Cyclic Helpers on `Cyc G S f` -/

private lemma cyc_mem_verts {V : Type} [DecidableEq V]
    {n : ℕ} {f : Fin n → V} (i : Fin n) : f i ∈ verts f :=
  mem_image_of_mem f (mem_univ i)

private lemma cyc_verts_sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : verts f ⊆ S := by
  intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact c.mem i

private lemma cyc_verts_card {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : (verts f).card = n := by
  rw [verts, card_image_of_injective _ c.inj, card_univ, Fintype.card_fin]

private lemma cyc_le_card {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : n ≤ S.card := by
  rw [← cyc_verts_card c]; exact card_le_card (cyc_verts_sub c)

private lemma cyc_sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n → V} (hsub : verts f ⊆ T) (c : Cyc G S f) : Cyc G T f :=
  ⟨c.inj, fun i => hsub (cyc_mem_verts i), c.adj⟩

private lemma cyc_mono {V : Type} {G : SimpleGraph V} {S T : Finset V} {n : ℕ}
    (hsub : S ⊆ T) (h : HasC G S n) : HasC G T n := by
  obtain ⟨f, c⟩ := h; exact ⟨f, c.inj, fun i => hsub (c.mem i), c.adj⟩

private lemma cyc_adj_shift {V : Type} {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} (hn : 2 ≤ n) {f : Fin n → V} (c : Cyc G S f) (i : Fin n) (a : ℕ) :
    G.Adj (f ⟨(i.val + a) % n, Nat.mod_lt _ (by omega)⟩)
          (f ⟨(i.val + (a + 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hst : step ⟨(i.val + a) % n, Nat.mod_lt _ (by omega)⟩ =
      ⟨(i.val + (a + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    change ((i.val + a) % n + 1) % n = (i.val + (a + 1)) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [← hst]; exact c.adj _

/-- Skipping one vertex `f (i + 1)` using a distance-2 chord `(f i, f (i + 2))` yields `C_{n-1}`. -/
private lemma cyc_skip_one_of_chord2 {V : Type} {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} (hn : 4 ≤ n) {f : Fin n → V} (c : Cyc G S f) (i : Fin n)
    (hchord : G.Adj (f i) (f ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩)) :
    HasC G S (n - 1) := by
  let g : Fin (n - 1) → V := fun t =>
    if t.val = 0 then f i
    else f ⟨(i.val + t.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    have hmod_inj : ∀ x y : ℕ, x < n → y < n → (i.val + x) % n = (i.val + y) % n → x = y := by
      intro x y hx hy h
      have h1 : (i.val + x) % n = if i.val + x < n then i.val + x else i.val + x - n := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + y) % n = if i.val + y < n then i.val + y else i.val + y - n := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at h; split_ifs at h <;> omega
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      have hval := congrArg Fin.val (c.inj hab)
      have h0 : i.val = (i.val + 0) % n := by rw [add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [h0] at hval
      have := hmod_inj 0 (b.val + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using hval)
      omega
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      have hval := congrArg Fin.val (c.inj hab)
      have h0 : i.val = (i.val + 0) % n := by rw [add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [h0] at hval
      have := hmod_inj (a.val + 1) 0 (by omega) (by omega) (by simpa [Nat.add_assoc] using hval)
      omega
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      have hval := congrArg Fin.val (c.inj hab)
      have := hmod_inj (a.val + 1) (b.val + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using hval)
      exact Fin.ext (by omega)
  · intro t; dsimp [g]; split_ifs <;> exact c.mem _
  · intro t
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % (n - 1) = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [g, ht0, hst, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]
      simpa [Nat.add_assoc] using hchord
    · by_cases htL : t.val = n - 2
      · have hst : (step t).val = 0 := by
          change (t.val + 1) % (n - 1) = 0; rw [htL, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
        simp only [g, ht0, hst, ↓reduceIte]
        have heq : (⟨(i.val + (n - 2) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
        have hstep : G.Adj (f ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩)
            (f ⟨(i.val + (n - 1 + 1)) % n, Nat.mod_lt _ (by omega)⟩) := cyc_adj_shift (by omega) c i (n - 1)
        have hi0 : (⟨(i.val + (n - 1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
          apply Fin.ext; dsimp
          rw [show i.val + (n - 1 + 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [htL, heq]; rwa [hi0] at hstep
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % (n - 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
        simp only [g, ht0, hst, ↓reduceIte, show ¬ (t.val + 1 = 0) by omega]
        simpa [Nat.add_assoc] using cyc_adj_shift (by omega) c i (t.val + 1)

/-- Bondy's crossing-chord `C_{n-1}`: if `(f i, f (i + d))` and `(f (i + 1), f (i + d + 2))`
are edges (`3 ≤ d ≤ n - 3`), skipping `f (i + d + 1)` yields `C_{n-1}`. -/
private lemma cyc_skip_one_of_shift {V : Type} {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} (hn : 5 ≤ n) {f : Fin n → V} (c : Cyc G S f) (i : Fin n) {d : ℕ}
    (hd1 : 3 ≤ d) (hd2 : d ≤ n - 3)
    (h1 : G.Adj (f i) (f ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (f ⟨(i.val + (d + 2)) % n, Nat.mod_lt _ (by omega)⟩)) :
    HasC G S (n - 1) := by
  let idx : Fin (n - 1) → ℕ := fun t =>
    if t.val = 0 then 0
    else if t.val ≤ d then d + 1 - t.val
    else t.val + 1
  have hidx_lt : ∀ t : Fin (n - 1), idx t < n := by
    intro t; dsimp [idx]; split_ifs <;> omega
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    dsimp [idx] at hab
    split_ifs at hab <;> exact Fin.ext (by omega)
  let g : Fin (n - 1) → V := fun t => f ⟨(i.val + idx t) % n, Nat.mod_lt _ (by omega)⟩
  have hmod_inj : ∀ x y : ℕ, x < n → y < n → (i.val + x) % n = (i.val + y) % n → x = y := by
    intro x y hx hy h
    have h1' : (i.val + x) % n = if i.val + x < n then i.val + x else i.val + x - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (i.val + y) % n = if i.val + y < n then i.val + y else i.val + y - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at h; split_ifs at h <;> omega
  refine ⟨g, ?_, fun t => c.mem _, ?_⟩
  · intro a b hab
    exact hidx_inj (hmod_inj _ _ (hidx_lt a) (hidx_lt b) (congrArg Fin.val (c.inj hab)))
  · intro t
    have hi0 : (⟨(i.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
      apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt i.isLt
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % (n - 1) = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have hi1 : idx t = 0 := by simp [idx, ht0]
      have hi2 : idx (step t) = d := by simp [idx, hst, show 1 ≤ d by omega]
      simp only [g, hi1, hi2, hi0]; exact h1
    · by_cases htd : t.val < d
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % (n - 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
        have hi1 : idx t = d + 1 - t.val := by simp [idx, ht0, show t.val ≤ d by omega]
        have hi2 : idx (step t) = d - t.val := by
          simp [idx, hst, show t.val + 1 ≤ d by omega]
        simp only [g, hi1, hi2]
        have heq : (⟨(i.val + (d + 1 - t.val)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(i.val + ((d - t.val) + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
        rw [heq]; exact (cyc_adj_shift (by omega) c i (d - t.val)).symm
      · by_cases hteq : t.val = d
        · have hst : (step t).val = d + 1 := by
            change (t.val + 1) % (n - 1) = d + 1; rw [hteq]; exact Nat.mod_eq_of_lt (by omega)
          have hi1 : idx t = 1 := by simp [idx, hteq, show d ≠ 0 by omega]
          have hi2 : idx (step t) = d + 2 := by
            simp [idx, hst, show ¬ d + 1 ≤ d by omega]
          simp only [g, hi1, hi2]; exact h2
        · by_cases htL : t.val = n - 2
          · have hst : (step t).val = 0 := by
              change (t.val + 1) % (n - 1) = 0; rw [htL, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
            have hi1 : idx t = n - 1 := by
              simp [idx, htL, show n - 2 ≠ 0 by omega, show ¬ n - 2 ≤ d by omega]; omega
            have hi2 : idx (step t) = 0 := by simp [idx, hst]
            simp only [g, hi1, hi2, hi0]
            have hstep := cyc_adj_shift (by omega) c i (n - 1)
            have hi' : (⟨(i.val + (n - 1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
              apply Fin.ext; dsimp
              rw [show i.val + (n - 1 + 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rwa [hi'] at hstep
          · have hst : (step t).val = t.val + 1 := by
              change (t.val + 1) % (n - 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
            have hi1 : idx t = t.val + 1 := by simp [idx, ht0, show ¬ t.val ≤ d by omega]
            have hi2 : idx (step t) = t.val + 2 := by
              simp [idx, hst, show ¬ t.val + 1 ≤ d by omega]
            simp only [g, hi1, hi2]
            exact cyc_adj_shift (by omega) c i (t.val + 1)

/-- **Bondy (1971) `C_n → C_{n-1}` Lemma:** Every Hamiltonian graph on `n ≥ 4` vertices
with `n^2 / 4 < e` contains `C_{n-1}`. -/
theorem bondy_cn_minus_one {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hn : 4 ≤ S.card) (he : S.card ^ 2 / 4 < edges G S)
    (hham : HasC G S S.card) : HasC G S (S.card - 1) := by
  set n := S.card
  obtain ⟨f, c⟩ := hham
  have hS : verts f = S := eq_of_subset_of_card_le (cyc_verts_sub c) (by rw [cyc_verts_card c])
  by_contra hno
  by_cases hn4 : n = 4
  · -- For `n = 4`, `4^2/4 = 4 < edges G S` ⇒ `edges G S ≥ 5` ⇒ a diagonal chord exists!
    have hdiag : G.Adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) ∨
        G.Adj (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) := by
      by_contra hnone; push Not at hnone
      have hdeg_le : ∀ i : Fin n, deg G S (f i) ≤ 2 := by
        intro i
        rw [← hS, verts, deg_image G f c.inj]
        have hsub : (univ.filter fun j : Fin n => G.Adj (f i) (f j)) ⊆
            {⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩,
             ⟨(i.val + 3) % n, Nat.mod_lt _ (by omega)⟩} := by
          intro j hj
          have hadj := (mem_filter.mp hj).2
          have hne : j.val ≠ i.val := fun h => hadj.ne (congrArg f (Fin.ext h.symm))
          have hm : ∀ r : ℕ, (i.val + r) % n = (i.val + r) % 4 := fun r => congrArg ((i.val + r) % ·) hn4
          have hnd : j.val ≠ (i.val + 2) % n := by
            intro h2
            rw [hm 2] at h2
            have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases hi with h | h | h | h
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext h
              have hj' : j = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi', hj'] at hadj; exact hnone.1 hadj
            · have hi' : i = ⟨1, by omega⟩ := Fin.ext h
              have hj' : j = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi', hj'] at hadj; exact hnone.2 hadj
            · have hi' : i = ⟨2, by omega⟩ := Fin.ext h
              have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi', hj'] at hadj; exact hnone.1 hadj.symm
            · have hi' : i = ⟨3, by omega⟩ := Fin.ext h
              have hj' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi', hj'] at hadj; exact hnone.2 hadj.symm
          simp only [mem_insert, mem_singleton, Fin.ext_iff]
          have h1' := hm 1; have h2' := hm 2; have h3' := hm 3
          omega
        exact (card_le_card hsub).trans (card_le_two)
      have hsum : orderedEdgesIn G S ≤ 2 * n := by
        change crossEdges G S S ≤ 2 * n
        rw [crossEdges_eq_sum_deg, ← hS, verts, sum_image (fun _ _ _ _ h => c.inj h)]
        calc ∑ i : Fin n, deg G (verts f) (f i)
            ≤ ∑ _i : Fin n, 2 := sum_le_sum fun i _ => by rw [hS]; exact hdeg_le i
          _ = 2 * n := by simp [Nat.mul_comm]
      have h2 := double G S
      have hhe : 4 < edges G S := by rw [hn4] at he; exact he
      omega
    rcases hdiag with h02 | h13
    · exact hno (cyc_skip_one_of_chord2 (by omega) c ⟨0, by omega⟩ (by simpa [hn4] using h02))
    · exact hno (cyc_skip_one_of_chord2 (by omega) c ⟨1, by omega⟩ (by simpa [hn4] using h13))
  · -- For `n ≥ 5`, `N(f i) + 2` and `N(f (i + 1))` are disjoint, so `deg(f i) + deg(f (i + 1)) ≤ n`!
    have hn5 : 5 ≤ n := by omega
    have hpair : ∀ i : Fin n, deg G S (f i) + deg G S (f (step i)) ≤ n := by
      intro i
      rw [← hS, verts, deg_image G f c.inj, deg_image G f c.inj]
      let A := univ.filter fun j : Fin n => G.Adj (f i) (f j)
      let B := univ.filter fun j : Fin n => G.Adj (f (step i)) (f j)
      let sh : Fin n → Fin n := fun j => ⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      have hsh_inj : Function.Injective sh := by
        intro a b hab
        have h := congrArg Fin.val hab; dsimp [sh] at h
        have ha : (a.val + 2) % n = if a.val + 2 < n then a.val + 2 else a.val + 2 - n := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hb : (b.val + 2) % n = if b.val + 2 < n then b.val + 2 else b.val + 2 - n := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
      have hdisj : Disjoint (A.image sh) B := by
        rw [Finset.disjoint_left]; intro z hzA hzB
        obtain ⟨j, hjA, rfl⟩ := mem_image.mp hzA
        have h1 : G.Adj (f i) (f j) := (mem_filter.mp hjA).2
        have h2 : G.Adj (f (step i)) (f (sh j)) := (mem_filter.mp hzB).2
        let d := (j.val + n - i.val) % n
        have hdlt : d < n := Nat.mod_lt _ (by omega)
        have hj_eq : j = ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [d]
          rw [Nat.add_mod_mod, show i.val + (j.val + n - i.val) = j.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hsh_eq : sh j = ⟨(i.val + (d + 2)) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [sh]
          rw [hj_eq]; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hstep_eq : step i = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl
        have hd0 : d ≠ 0 := by
          intro h0
          have hval := congrArg Fin.val hj_eq; dsimp at hval
          rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at hval
          exact h1.ne (congrArg f (Fin.ext hval.symm))
        have hd1 : d ≠ 1 := by
          intro h1'
          have hch : G.Adj (f (step i)) (f ⟨((step i).val + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
            have heq : sh j = ⟨((step i).val + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
              rw [hsh_eq, h1']; apply Fin.ext; dsimp [step]
              rw [Nat.mod_add_mod, Nat.add_assoc]
            rwa [← heq]
          exact hno (cyc_skip_one_of_chord2 (by omega) c (step i) hch)
        have hd2 : d ≠ 2 := by
          intro h2'; rw [h2'] at hj_eq
          exact hno (cyc_skip_one_of_chord2 (by omega) c i (hj_eq ▸ h1))
        have hdn1 : d ≠ n - 1 := by
          intro hn1
          have heq : sh j = step i := by
            rw [hsh_eq, hn1]; apply Fin.ext; dsimp [step]
            rw [show i.val + (n - 1 + 2) = i.val + 1 + n by omega, Nat.add_mod_right]
          exact h2.ne (congrArg f heq.symm)
        have hdn2 : d ≠ n - 2 := by
          intro hn2
          have hch : G.Adj (f j) (f ⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
            have heq : (⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
              rw [hj_eq, hn2]; apply Fin.ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show i.val + (n - 2) + 2 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rw [heq]; exact h1.symm
          exact hno (cyc_skip_one_of_chord2 (by omega) c j hch)
        exact hno (cyc_skip_one_of_shift hn5 c i (by omega) (by omega) (hj_eq ▸ h1)
          (by rw [← hstep_eq, ← hsh_eq]; exact h2))
      have hcard := card_le_univ (A.image sh ∪ B)
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hsh_inj, Fintype.card_fin] at hcard
      exact hcard
    have hstep_bij : Function.Bijective (step : Fin n → Fin n) := by
      refine ⟨fun a b hab => ?_, fun b => ⟨⟨(b.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
      · have h := congrArg Fin.val hab; dsimp [step] at h
        have ha : (a.val + 1) % n = if a.val + 1 < n then a.val + 1 else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          have : a.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        have hb : (b.val + 1) % n = if b.val + 1 < n then b.val + 1 else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          have : b.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
      · apply Fin.ext; dsimp [step]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show b.val + n - 1 + 1 = b.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hsum_deg : ∑ i : Fin n, deg G S (f i) = 2 * edges G S := by
      have h1 : orderedEdgesIn G S = ∑ i : Fin n, deg G S (f i) := by
        change crossEdges G S S = _
        rw [crossEdges_eq_sum_deg, ← hS, verts, sum_image (fun _ _ _ _ h => c.inj h)]
      have h2 := double G S
      omega
    have hsum_step : ∑ i : Fin n, deg G S (f (step i)) = 2 * edges G S := by
      rw [← hsum_deg]
      exact Fintype.sum_bijective step hstep_bij _ _ (fun _ => rfl)
    have htot : ∑ i : Fin n, (deg G S (f i) + deg G S (f (step i))) ≤ n * n := by
      calc ∑ i : Fin n, (deg G S (f i) + deg G S (f (step i)))
          ≤ ∑ _i : Fin n, n := sum_le_sum fun i _ => hpair i
        _ = n * n := by simp
    rw [sum_add_distrib, hsum_deg, hsum_step] at htot
    have hsq : n ^ 2 = n * n := sq n
    omega

/-- **5-Line Pigeonhole on `C_{n-1}`:** If `v ∈ S \ verts f` has `deg G (verts f) v ≥ n / 2 + 1`
on a cycle `f : Fin (n - 1) → V`, then `G[S]` has EVERY cycle length `3 ≤ m ≤ n - 1`. -/
private lemma cycles_of_high_deg_outside {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {f : Fin n → V} (c : Cyc G S f) {v : V} (hv : v ∈ S \ verts f)
    (hdeg : n / 2 + 1 ≤ deg G (verts f) v) {m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    HasC G S m := by
  let d := m - 2
  have hd1 : 1 ≤ d := by omega
  have hdn : d < n := by omega
  let N := univ.filter fun i : Fin n => G.Adj v (f i)
  have hNcard : N.card = deg G (verts f) v := by rw [verts, deg_image G f c.inj]
  let sh : Fin n → Fin n := fun i => ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩
  have hsh_inj : Function.Injective sh := by
    intro a b hab
    have h := congrArg Fin.val hab; dsimp [sh] at h
    have ha : (a.val + d) % n = if a.val + d < n then a.val + d else a.val + d - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb : (b.val + d) % n = if b.val + d < n then b.val + d else b.val + d - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
  have hnotdisj : ¬ Disjoint N (N.image sh) := by
    intro hd
    have h := card_le_univ (N ∪ N.image sh)
    rw [card_union_of_disjoint hd, card_image_of_injective _ hsh_inj, Fintype.card_fin] at h
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨j, hjN, hjIm⟩ := hnotdisj
  obtain ⟨i, hiN, rfl⟩ := mem_image.mp hjIm
  have hvi : G.Adj v (f i) := (mem_filter.mp hiN).2
  have hvj : G.Adj v (f (sh i)) := (mem_filter.mp hjN).2
  have hvS : v ∈ S := (mem_sdiff.mp hv).1
  have hvNot : ∀ t : Fin n, v ≠ f t := fun t h => (mem_sdiff.mp hv).2 (h ▸ cyc_mem_verts t)
  let g : Fin m → V := fun t =>
    if t.val = 0 then v
    else f ⟨(i.val + (t.val - 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hmod_inj : ∀ x y : ℕ, x < n → y < n → (i.val + x) % n = (i.val + y) % n → x = y := by
    intro x y hx hy h
    have h1' : (i.val + x) % n = if i.val + x < n then i.val + x else i.val + x - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (i.val + y) % n = if i.val + y < n then i.val + y else i.val + y - n := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at h; split_ifs at h <;> omega
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab).elim
    · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab.symm).elim
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      have := hmod_inj (a.val - 1) (b.val - 1) (by omega) (by omega) (congrArg Fin.val (c.inj hab))
      exact Fin.ext (by omega)
  · intro t; dsimp [g]; split_ifs; exact hvS; exact c.mem _
  · intro t
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % m = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [g, ht0, hst, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega, Nat.sub_self, add_zero]
      have : (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [this]
    · by_cases htL : t.val = m - 1
      · have hst : (step t).val = 0 := by
          change (t.val + 1) % m = 0; rw [htL, show m - 1 + 1 = m by omega, Nat.mod_self]
        simp only [g, ht0, hst, ↓reduceIte]
        have : (⟨(i.val + (t.val - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = sh i := by
          apply Fin.ext; dsimp [sh, d]; rw [htL]; rfl
        rw [this]; exact hvj.symm
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % m = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
        simp only [g, ht0, hst, ↓reduceIte, show ¬ t.val + 1 = 0 by omega]
        have heq : (⟨(i.val + (t.val + 1 - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(i.val + ((t.val - 1) + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
        rw [heq]; exact cyc_adj_shift (by omega) c i (t.val - 1)

/-! ## 2. Case 2b: Longest Cycle `c < n` Cannot Have All Exterior Degrees `≥ n / 2 + 1` -/

/-- Replacing the arc from `f i` to `f (i + d)` along `C` by a path `u - ... - w` of `h` vertices
inside `S \ verts f` produces a cycle of length `c - d + h + 1`. -/
private lemma cyc_replace_arc_by_cyc_path {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c h : ℕ} (hc : 4 ≤ c) (hh : 3 ≤ h)
    {f : Fin c → V} (cf : Cyc G S f)
    {g : Fin h → V} (cg : Cyc G (S \ verts f) g)
    (i : Fin c) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < c)
    (hu : G.Adj (f i) (g ⟨0, by omega⟩))
    (hw : G.Adj (g ⟨h - 1, by omega⟩) (f ⟨(i.val + d) % c, Nat.mod_lt _ (by omega)⟩)) :
    HasC G S (c - d + h + 1) := by
  let L := c - d + h + 1
  -- Walk: `0..h-1` is `g 0, ..., g (h-1)`, then `h..L-1` is `f (i+d), f (i+d+1), ..., f (i+c) = f i`!
  let p : Fin L → V := fun t =>
    if ht : t.val < h then g ⟨t.val, ht⟩
    else f ⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (by omega)⟩
  have hdisj_fg : ∀ (a : Fin h) (b : Fin c), g a ≠ f b := fun a b heq =>
    (mem_sdiff.mp (cg.mem a)).2 (heq ▸ cyc_mem_verts b)
  have hmod_inj : ∀ x y : ℕ, x < c → y < c → (i.val + x) % c = (i.val + y) % c → x = y := by
    intro x y hx hy h'
    have h1' : (i.val + x) % c = if i.val + x < c then i.val + x else i.val + x - c := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (i.val + y) % c = if i.val + y < c then i.val + y else i.val + y - c := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at h'; split_ifs at h' <;> omega
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < h <;> by_cases hb : b.val < h
    · simp only [p, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (cg.inj hab); dsimp at this; exact Fin.ext this
    · simp only [p, ha, hb, ↓reduceDIte] at hab; exact (hdisj_fg _ _ hab).elim
    · simp only [p, ha, hb, ↓reduceDIte] at hab; exact (hdisj_fg _ _ hab.symm).elim
    · simp only [p, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val (cf.inj hab); dsimp at hval
      have ha' : (i.val + d + (a.val - h)) % c = (i.val + ((d + (a.val - h)) % c)) % c := by
        rw [Nat.add_mod_mod, Nat.add_assoc]
      have hb' : (i.val + d + (b.val - h)) % c = (i.val + ((d + (b.val - h)) % c)) % c := by
        rw [Nat.add_mod_mod, Nat.add_assoc]
      rw [ha', hb'] at hval
      have heq := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hval
      have hA : (d + (a.val - h)) % c = if d + (a.val - h) < c then d + (a.val - h) else 0 := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        have : d + (a.val - h) = c := by omega
        rw [this, Nat.mod_self]
      have hB : (d + (b.val - h)) % c = if d + (b.val - h) < c then d + (b.val - h) else 0 := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        have : d + (b.val - h) = c := by omega
        rw [this, Nat.mod_self]
      rw [hA, hB] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
  · intro t; dsimp [p]; split_ifs; exact (mem_sdiff.mp (cg.mem _)).1; exact cf.mem _
  · intro t
    by_cases ht1 : t.val + 1 < h
    · have hst : (step t).val = t.val + 1 := by
        change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
      simp only [p, show t.val < h by omega, hst, ht1, ↓reduceDIte]
      have heq : (⟨t.val + 1, ht1⟩ : Fin h) = step ⟨t.val, by omega⟩ := by
        apply Fin.ext; dsimp [step]; exact (Nat.mod_eq_of_lt ht1).symm
      rw [heq]; exact cg.adj _
    · by_cases ht2 : t.val = h - 1
      · have hst : (step t).val = h := by
          change (t.val + 1) % L = h; rw [ht2, show h - 1 + 1 = h by omega]; exact Nat.mod_eq_of_lt (by omega)
        simp only [p, show t.val < h by omega, hst, lt_irrefl, ↓reduceDIte, Nat.sub_self, add_zero]
        have heq : (⟨t.val, by omega⟩ : Fin h) = ⟨h - 1, by omega⟩ := Fin.ext ht2
        rw [heq]; exact hw
      · by_cases htL : t.val = L - 1
        · have hst : (step t).val = 0 := by
            change (t.val + 1) % L = 0; rw [htL, show L - 1 + 1 = L by omega, Nat.mod_self]
          simp only [p, show ¬ t.val < h by omega, hst, show 0 < h by omega, ↓reduceDIte]
          have heq : (⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i := by
            apply Fin.ext; dsimp
            rw [show i.val + d + (t.val - h) = i.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; exact hu
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [p, show ¬ t.val < h by omega, hst, show ¬ t.val + 1 < h by omega, ↓reduceDIte]
          have h1 : (⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨(i.val + (d + (t.val - h))) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
          have h2 : (⟨(i.val + d + (t.val + 1 - h)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨(i.val + (d + (t.val - h) + 1)) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
          rw [h1, h2]; exact cyc_adj_shift (by omega) cf i (d + (t.val - h))

/-- Dirac Hamiltonian cycle for `H` with `2 * deg G H v ≥ H.card + 1` and `H.card ≥ 3`. -/
private lemma hamiltonian_of_half_plus {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}
    (hh : 3 ≤ H.card) (hdeg : ∀ v ∈ H, H.card + 1 ≤ 2 * deg G H v) :
    HasC G H H.card := by
  by_cases hh3 : H.card = 3
  · -- `H.card = 3` and every vertex has degree ≥ 2 ⇒ `H = K_3`!
    have hcl : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
      intro u hu v hv hne
      have hd : deg G H u ≥ 2 := by have := hdeg u hu; omega
      have hsub : H.filter (G.Adj u) ⊆ H.erase u := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
      have heq : H.filter (G.Adj u) = H.erase u := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem hu]; unfold deg at hd; omega)
      have hv_er : v ∈ H.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
      rw [← heq] at hv_er
      exact (mem_filter.mp hv_er).2
    let e : Fin 3 ≃ {x // x ∈ H} := (Fintype.equivFinOfCardEq (by simpa using hh3)).symm
    refine ⟨fun i => (e ⟨i.val, by omega⟩).val, ?_, fun i => (e _).2, ?_⟩
    · intro a b hab; have := congrArg Fin.val (e.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext this
    · intro i; apply hcl _ (e _).2 _ (e _).2
      intro h; have h1 := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at h1
      change i.val = (i.val + 1) % H.card at h1
      have hmod : (i.val + 1) % H.card = if i.val + 1 < H.card then i.val + 1 else 0 := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [show i.val + 1 = H.card by omega, Nat.mod_self]
      rw [hmod] at h1; split_ifs at h1 <;> omega
  · -- `H.card ≥ 4`: `H` is 2-connected, `dirac_bound` gives a cycle of length `≥ 2*(H.card/2)`.
    have hh4 : 4 ≤ H.card := by omega
    have htwo : TwoOn G H := by
      by_contra hnc
      -- Use `reach_cut` directly to get `T` with `u ∈ T \ {z}`, `v ∉ T ∪ {z}` and NO edge from `T \ {z}` to `H \ (T ∪ {z})`!
      let K : SimpleGraph H := G.comap Subtype.val
      obtain ⟨R, z, u, v, huR, huz, hvR, hvz, hsep⟩ := reach_cut K (by rw [Fintype.card_coe]; omega) hnc
      let T1 : Finset H := R.erase z
      let T2 : Finset H := (Finset.univ \ R).erase z
      have hu1 : u ∈ T1 := mem_erase.mpr ⟨huz, huR⟩
      have hv2 : v ∈ T2 := mem_erase.mpr ⟨hvz, mem_sdiff.mpr ⟨mem_univ _, hvR⟩⟩
      have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_of_mem_erase h2)).2 (mem_of_mem_erase h1)
      have hcard_le : T1.card + T2.card ≤ H.card - 1 := by
        have hsub : T1 ∪ T2 ⊆ Finset.univ.erase z := by
          intro x hx; rcases mem_union.mp hx with h | h <;>
            exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_coe] at hle
        exact hle
      have hno : ∀ a ∈ T1, ∀ b ∈ T2, ¬ K.Adj a b := by
        intro a ha b hb hab
        have h1 := hsep a (mem_of_mem_erase ha) b hab
        rcases h1 with hR | rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase hb)).2 hR
        · exact (mem_erase.mp hb).1 rfl
      have hdegK : ∀ w : H, H.card + 1 ≤ 2 * deg K Finset.univ w := by
        intro w
        have h1 := hdeg w.val w.2
        have heq : deg K Finset.univ w = deg G H w.val := by
          unfold deg
          refine card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; exact mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩
          · intro x _ y _ h; exact Subtype.ext h
          · intro y hy; exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
        omega
      have hu_le : deg K Finset.univ u ≤ T1.card := by
        have hsub : Finset.univ.filter (K.Adj u) ⊆ (insert z T1).erase u := by
          intro x hx; have hadj := (mem_filter.mp hx).2
          refine mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
          rcases hsep u huR x hadj with hR | rfl
          · by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _; exact mem_insert_of_mem (mem_erase.mpr ⟨hxz, hR⟩)
          · exact mem_insert_self _ _
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_insert_of_mem hu1), card_insert_of_notMem (by simp [T1])] at hle
        simpa [deg] using hle
      have hv_le : deg K Finset.univ v ≤ T2.card := by
        have hsub : Finset.univ.filter (K.Adj v) ⊆ (insert z T2).erase v := by
          intro x hx; have hadj := (mem_filter.mp hx).2
          refine mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
          by_cases hxz : x = z
          · exact hxz ▸ mem_insert_self _ _
          · apply mem_insert_of_mem; refine mem_erase.mpr ⟨hxz, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
            intro hxR; exact hno x (mem_erase.mpr ⟨hxz, hxR⟩) v hv2 hadj.symm
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_insert_of_mem hv2), card_insert_of_notMem (by simp [T2])] at hle
        simpa [deg] using hle
      have := hdegK u; have := hdegK v; omega
    -- Apply `OddMid.dirac_bound` with `δ = H.card / 2 ≥ 2`!
    let K : SimpleGraph H := G.comap Subtype.val
    have hKdeg : ∀ w : H, H.card / 2 ≤ deg K Finset.univ w := by
      intro w
      have h1 := hdeg w.val w.2
      have heq : deg K Finset.univ w = deg G H w.val := by
        unfold deg
        refine card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx; exact mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩
        · intro x _ y _ h; exact Subtype.ext h
        · intro y hy; exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
      omega
    obtain ⟨L, ⟨hLlen, hLnd, hLadj⟩, hLdir⟩ := dirac_bound K (δ := H.card / 2) (by omega)
      (by rw [Fintype.card_coe]; omega) htwo hKdeg
    -- Convert `L : List H` into `Cyc G H L.length`!
    let f : Fin L.length → V := fun i => (L[i.val]'i.isLt).val
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hsub := Subtype.ext hab
      exact List.nodup_iff_injective_get.mp hLnd hsub
    have cf : Cyc G H f := ⟨hf_inj, fun i => (L[i.val]'i.isLt).2, fun i => hLadj i⟩
    have hLle : L.length ≤ H.card := cyc_le_card cf
    by_cases hfull : L.length = H.card
    · exact hfull ▸ ⟨f, cf⟩
    · -- `L.length = H.card - 1` (`H.card` odd!): insert the unique remaining vertex `v ∈ H \ verts f`!
      have hLm1 : L.length = H.card - 1 := by omega
      have hcard_sdiff : (H \ verts f).card = 1 := by
        have := card_sdiff_add_card_eq_card (cyc_verts_sub cf)
        rw [cyc_verts_card cf] at this; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (H \ verts f).card)
      have hvH : v ∈ H := (mem_sdiff.mp hv).1
      have hv_deg : L.length / 2 + 1 ≤ deg G (verts f) v := by
        have hd1 := hdeg v hvH
        have hsub : H.filter (G.Adj v) ⊆ (verts f).filter (G.Adj v) := by
          intro x hx; refine mem_filter.mpr ⟨?_, (mem_filter.mp hx).2⟩
          by_contra hxnf
          have hx_sd : x ∈ H \ verts f := mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxnf⟩
          have hxv : x = v := by
            have hsing := card_eq_one.mp hcard_sdiff
            obtain ⟨w, hw⟩ := hsing
            have h1 := mem_singleton.mp (hw ▸ hx_sd)
            have h2 := mem_singleton.mp (hw ▸ hv)
            exact h1.trans h2.symm
          exact (mem_filter.mp hx).2.ne hxv.symm
        have hle := card_le_card hsub
        change deg G H v ≤ deg G (verts f) v at hle
        omega
      -- `v` touches two adjacent vertices `f i, f (step i)` on `f`, inserting `v` to form `C_{H.card}`!
      let N := univ.filter fun i : Fin L.length => G.Adj v (f i)
      have hNcard : N.card = deg G (verts f) v := by rw [verts, deg_image G f cf.inj]
      have hstep_inj : Function.Injective (step : Fin L.length → Fin L.length) := by
        intro a b hab
        have h := congrArg Fin.val hab; dsimp [step] at h
        have ha : (a.val + 1) % L.length = if a.val + 1 < L.length then a.val + 1 else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [show a.val + 1 = L.length by omega, Nat.mod_self]
        have hb : (b.val + 1) % L.length = if b.val + 1 < L.length then b.val + 1 else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [show b.val + 1 = L.length by omega, Nat.mod_self]
        rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
      have hnotdisj : ¬ Disjoint N (N.image step) := by
        intro hd
        have h := card_le_univ (N ∪ N.image step)
        rw [card_union_of_disjoint hd, card_image_of_injective _ hstep_inj, Fintype.card_fin] at h
        omega
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨j, hjN, hjIm⟩ := hnotdisj
      obtain ⟨i, hiN, rfl⟩ := mem_image.mp hjIm
      have hvi : G.Adj v (f i) := (mem_filter.mp hiN).2
      have hvs : G.Adj v (f (step i)) := (mem_filter.mp hjN).2
      have hvNot : ∀ t : Fin L.length, v ≠ f t := fun t h => (mem_sdiff.mp hv).2 (h ▸ cyc_mem_verts t)
      let g : Fin H.card → V := fun t =>
        if t.val = 0 then v
        else f ⟨(i.val + t.val) % L.length, Nat.mod_lt _ (by omega)⟩
      have hmod_inj : ∀ x y : ℕ, x < L.length → y < L.length →
          (i.val + x) % L.length = (i.val + y) % L.length → x = y := by
        intro x y hx hy h'
        have h1' : (i.val + x) % L.length = if i.val + x < L.length then i.val + x else i.val + x - L.length := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2' : (i.val + y) % L.length = if i.val + y < L.length then i.val + y else i.val + y - L.length := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at h'; split_ifs at h' <;> omega
      refine ⟨g, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab).elim
        · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab.symm).elim
        · simp only [g, ha0, hb0, ↓reduceIte] at hab
          have hval := congrArg Fin.val (cf.inj hab); dsimp at hval
          have hA : (i.val + a.val) % L.length = (i.val + a.val % L.length) % L.length := by
            rw [Nat.add_mod_mod]
          have hB : (i.val + b.val) % L.length = (i.val + b.val % L.length) % L.length := by
            rw [Nat.add_mod_mod]
          rw [hA, hB] at hval
          have heq := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hval
          have ha' : a.val % L.length = if a.val < L.length then a.val else 0 := by
            split_ifs with hl; exact Nat.mod_eq_of_lt hl
            rw [show a.val = L.length by omega, Nat.mod_self]
          have hb' : b.val % L.length = if b.val < L.length then b.val else 0 := by
            split_ifs with hl; exact Nat.mod_eq_of_lt hl
            rw [show b.val = L.length by omega, Nat.mod_self]
          rw [ha', hb'] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
      · intro t; dsimp [g]; split_ifs; exact hvH; exact cf.mem _
      · intro t
        by_cases ht0 : t.val = 0
        · have hst : (step t).val = 1 := by
            change (t.val + 1) % H.card = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
          simp only [g, ht0, hst, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]; exact hvs
        · by_cases htL : t.val = H.card - 1
          · have hst : (step t).val = 0 := by
              change (t.val + 1) % H.card = 0; rw [htL, show H.card - 1 + 1 = H.card by omega, Nat.mod_self]
            simp only [g, ht0, hst, ↓reduceIte]
            have : (⟨(i.val + t.val) % L.length, Nat.mod_lt _ (by omega)⟩ : Fin L.length) = i := by
              apply Fin.ext; dsimp; rw [htL, ← hLm1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rw [this]; exact hvi.symm
          · have hst : (step t).val = t.val + 1 := by
              change (t.val + 1) % H.card = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
            simp only [g, ht0, hst, ↓reduceIte, show ¬ t.val + 1 = 0 by omega]
            exact cyc_adj_shift (by omega) cf i t.val

/-- **Case 2b Impossible:** If `f : Fin c → V` is a LONGEST cycle of `G[S]` with `4 ≤ c < S.card`,
then NOT every vertex outside `verts f` can have degree `≥ S.card / 2 + 1` in `S`. -/
private lemma exists_low_deg_outside_longest {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {c : ℕ}
    (hc4 : 4 ≤ c) (hclt : c < S.card)
    {f : Fin c → V} (cf : Cyc G S f) (hmax : ∀ c', c < c' → ¬ HasC G S c') :
    ∃ v ∈ S \ verts f, deg G S v ≤ S.card / 2 := by
  by_contra hhigh; push Not at hhigh
  set H := S \ verts f
  have hHc : H.card + c = S.card := by
    have := card_sdiff_add_card_eq_card (cyc_verts_sub cf); rw [cyc_verts_card cf] at this; exact this
  -- Every `v ∈ H` has `2 * deg G (verts f) v ≤ c` (cannot touch two adjacent vertices of `f`!).
  have hdegC : ∀ v ∈ H, 2 * deg G (verts f) v ≤ c := by
    intro v hv
    by_contra hgt
    have := cycles_of_high_deg_outside cf hv (by omega) (by omega : 3 ≤ c) le_rfl
    -- Actually `v` touches `f i` and `f (step i)` ⇒ `C_{c+1}`!
    let N := univ.filter fun i : Fin c => G.Adj v (f i)
    have hNcard : N.card = deg G (verts f) v := by rw [verts, deg_image G f cf.inj]
    have hstep_inj : Function.Injective (step : Fin c → Fin c) := by
      intro a b hab
      have h := congrArg Fin.val hab; dsimp [step] at h
      have ha : (a.val + 1) % c = if a.val + 1 < c then a.val + 1 else 0 := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [show a.val + 1 = c by omega, Nat.mod_self]
      have hb : (b.val + 1) % c = if b.val + 1 < c then b.val + 1 else 0 := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [show b.val + 1 = c by omega, Nat.mod_self]
      rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
    have hnotdisj : ¬ Disjoint N (N.image step) := by
      intro hd
      have h := card_le_univ (N ∪ N.image step)
      rw [card_union_of_disjoint hd, card_image_of_injective _ hstep_inj, Fintype.card_fin] at h
      omega
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨j, hjN, hjIm⟩ := hnotdisj
    obtain ⟨i, hiN, rfl⟩ := mem_image.mp hjIm
    have hvi : G.Adj v (f i) := (mem_filter.mp hiN).2
    have hvs : G.Adj v (f (step i)) := (mem_filter.mp hjN).2
    have hvNot : ∀ t : Fin c, v ≠ f t := fun t h => (mem_sdiff.mp hv).2 (h ▸ cyc_mem_verts t)
    -- Insert `v` between `f i` and `f (step i)` to get `HasC G S (c + 1)`, contradicting `hmax`!
    let g : Fin (c + 1) → V := fun t =>
      if t.val = 0 then v else f ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
    have hmod_inj : ∀ x y : ℕ, x < c → y < c → (i.val + x) % c = (i.val + y) % c → x = y := by
      intro x y hx hy h'
      have h1' : (i.val + x) % c = if i.val + x < c then i.val + x else i.val + x - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + y) % c = if i.val + y < c then i.val + y else i.val + y - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h'; split_ifs at h' <;> omega
    refine hmax (c + 1) (by omega) ⟨g, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab).elim
      · simp only [g, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab.symm).elim
      · simp only [g, ha0, hb0, ↓reduceIte] at hab
        have hval := congrArg Fin.val (cf.inj hab); dsimp at hval
        have hA : (i.val + a.val) % c = (i.val + a.val % c) % c := by rw [Nat.add_mod_mod]
        have hB : (i.val + b.val) % c = (i.val + b.val % c) % c := by rw [Nat.add_mod_mod]
        rw [hA, hB] at hval
        have heq := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hval
        have ha' : a.val % c = if a.val < c then a.val else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl; rw [show a.val = c by omega, Nat.mod_self]
        have hb' : b.val % c = if b.val < c then b.val else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl; rw [show b.val = c by omega, Nat.mod_self]
        rw [ha', hb'] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
    · intro t; dsimp [g]; split_ifs; exact (mem_sdiff.mp hv).1; exact cf.mem _
    · intro t
      by_cases ht0 : t.val = 0
      · have hst : (step t).val = 1 := by change (t.val + 1) % (c + 1) = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [g, ht0, hst, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]; exact hvs
      · by_cases htL : t.val = c
        · have hst : (step t).val = 0 := by change (t.val + 1) % (c + 1) = 0; rw [htL, Nat.mod_self]
          simp only [g, ht0, hst, ↓reduceIte]
          have : (⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i := by
            apply Fin.ext; dsimp; rw [htL, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [this]; exact hvi.symm
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % (c + 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [g, ht0, hst, ↓reduceIte, show ¬ t.val + 1 = 0 by omega]
          exact cyc_adj_shift (by omega) cf i t.val
  -- Every `v ∈ H` has `2 * deg G H v ≥ H.card + 1`!
  have hdegH : ∀ v ∈ H, H.card + 1 ≤ 2 * deg G H v := by
    intro v hv
    have hs := hhigh v hv
    have hc := hdegC v hv
    have hsplit : deg G S v = deg G (verts f) v + deg G H v := by
      have hu : verts f ∪ H = S := union_sdiff_of_subset (cyc_verts_sub cf)
      rw [← hu, deg_union G disjoint_sdiff v]
    omega
  -- Hence `H.card ≥ 3` (since `deg G H v ≤ H.card - 1`)!
  have hH3 : 3 ≤ H.card := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < H.card)
    have h1 := hdegH v hv
    have hle : deg G H v ≤ H.card - 1 := by
      rw [← card_erase_of_mem hv]
      exact card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
    omega
  -- By Dirac + 1-vertex insertion, `H` has a Hamiltonian cycle `g : Fin H.card → V`!
  obtain ⟨g, cg⟩ := hamiltonian_of_half_plus hH3 hdegH
  -- Since `C` is longest, `H.card ≤ c`.
  have hHlec : H.card ≤ c := by
    by_contra hgt; exact hmax H.card (by omega) (cyc_mono sdiff_subset ⟨g, cg⟩)
  -- Take `u = g 0` and `w = g (H.card - 1)`. Every `x ∈ H` has `deg G (verts f) x ≥ S.card / 2 + 1 - (H.card - 1) ≥ 2`!
  let u := g ⟨0, by omega⟩
  let w := g ⟨H.card - 1, by omega⟩
  have hdegC_lo : ∀ x ∈ H, S.card / 2 + 2 - H.card ≤ deg G (verts f) x := by
    intro x hx
    have hs := hhigh x hx
    have hsplit : deg G S x = deg G (verts f) x + deg G H x := by
      have hu : verts f ∪ H = S := union_sdiff_of_subset (cyc_verts_sub cf)
      rw [← hu, deg_union G disjoint_sdiff x]
    have hle : deg G H x ≤ H.card - 1 := by
      rw [← card_erase_of_mem hx]
      exact card_le_card fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    omega
  let A := univ.filter fun i : Fin c => G.Adj u (f i)
  let B := univ.filter fun i : Fin c => G.Adj w (f i)
  have hAcard : A.card = deg G (verts f) u := by rw [verts, deg_image G f cf.inj]
  have hBcard : B.card = deg G (verts f) w := by rw [verts, deg_image G f cf.inj]
  have hA_lo : S.card / 2 + 2 - H.card ≤ A.card := by rw [hAcard]; exact hdegC_lo u (cg.mem _)
  have hB_lo : S.card / 2 + 2 - H.card ≤ B.card := by rw [hBcard]; exact hdegC_lo w (cg.mem _)
  -- Any `i ∈ A` and `j ∈ B` with `i ≠ j` have cyclic distance `d ≥ H.card + 1` BOTH ways!
  have hdist : ∀ i ∈ A, ∀ j ∈ B, i ≠ j →
      H.card + 1 ≤ (j.val + c - i.val) % c ∧ H.card + 1 ≤ (i.val + c - j.val) % c := by
    intro i hi j hj hne
    have hui : G.Adj (f i) u := ((mem_filter.mp hi).2).symm
    have hwj : G.Adj w (f j) := (mem_filter.mp hj).2
    let d1 := (j.val + c - i.val) % c
    let d2 := (i.val + c - j.val) % c
    have hd1_pos : 1 ≤ d1 := by
      by_contra h0; push Not at h0
      have h0' : (j.val + c - i.val) % c = 0 := by omega
      have : j.val = i.val := by
        by_cases hlt : j.val < i.val
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [show j.val + c - i.val = (j.val - i.val) + c by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hne (Fin.ext this.symm)
    have hd1_lt : d1 < c := Nat.mod_lt _ (by omega)
    have hj_eq : j = ⟨(i.val + d1) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [d1]
      rw [Nat.add_mod_mod, show i.val + (j.val + c - i.val) = j.val + c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have h1 : H.card + 1 ≤ d1 := by
      by_contra hlt
      exact hmax (c - d1 + H.card + 1) (by omega)
        (cyc_replace_arc_by_cyc_path hc4 hH3 cf cg i hd1_pos hd1_lt hui (hj_eq ▸ hwj))
    -- Reverse `g` for the opposite arc `d2`!
    let grev : Fin H.card → V := fun t => g ⟨H.card - 1 - t.val, by omega⟩
    have cgrev : Cyc G (S \ verts f) grev := by
      refine ⟨fun a b hab => ?_, fun t => cg.mem _, fun t => ?_⟩
      · have := congrArg Fin.val (cg.inj hab); dsimp at this; exact Fin.ext (by omega)
      · by_cases htL : t.val = H.card - 1
        · have hst : (step t).val = 0 := by
            change (t.val + 1) % H.card = 0; rw [htL, show H.card - 1 + 1 = H.card by omega, Nat.mod_self]
          simp only [grev, htL, hst, Nat.sub_self, Nat.sub_zero]
          have hst' : step (⟨H.card - 1, by omega⟩ : Fin H.card) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp [step]; rw [show H.card - 1 + 1 = H.card by omega, Nat.mod_self]
          exact (hst' ▸ cg.adj ⟨H.card - 1, by omega⟩).symm
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % H.card = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [grev, hst]
          have hst' : step (⟨H.card - 1 - (t.val + 1), by omega⟩ : Fin H.card) =
              ⟨H.card - 1 - t.val, by omega⟩ := by
            apply Fin.ext; dsimp [step]
            rw [show H.card - 1 - (t.val + 1) + 1 = H.card - 1 - t.val by omega, Nat.mod_eq_of_lt (by omega)]
          exact (hst' ▸ cg.adj ⟨H.card - 1 - (t.val + 1), by omega⟩).symm
    have hd2_pos : 1 ≤ d2 := by
      by_contra h0; push Not at h0
      have h0' : (i.val + c - j.val) % c = 0 := by omega
      have : i.val = j.val := by
        by_cases hlt : i.val < j.val
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [show i.val + c - j.val = (i.val - j.val) + c by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hne (Fin.ext this)
    have hd2_lt : d2 < c := Nat.mod_lt _ (by omega)
    have hi_eq : i = ⟨(j.val + d2) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [d2]
      rw [Nat.add_mod_mod, show j.val + (i.val + c - j.val) = i.val + c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have h2 : H.card + 1 ≤ d2 := by
      by_contra hlt
      exact hmax (c - d2 + H.card + 1) (by omega)
        (cyc_replace_arc_by_cyc_path hc4 hH3 cf cgrev j hd2_pos hd2_lt
          (by simpa [grev, w] using hwj.symm)
          (by
            have hlast : grev ⟨H.card - 1, by omega⟩ = u := by simp [grev, u]
            rw [hlast, ← hi_eq]; exact hui.symm))
    exact ⟨h1, h2⟩
  -- Pick `i ∈ A` and `j ∈ B \ {i}` (exists since `|A|, |B| ≥ 2`!): `d1 + d2 = c`, so `2*(H.card + 1) ≤ c`!
  have hH_half : 2 * H.card + 2 ≤ c := by
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨j, hj⟩ := card_pos.mp (by
      have : (B.erase i).card ≥ B.card - 1 := by
        by_cases hm : i ∈ B; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < (B.erase i).card)
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    obtain ⟨h1, h2⟩ := hdist i hi j (mem_of_mem_erase hj) hne
    have hsum_d : (j.val + c - i.val) % c + (i.val + c - j.val) % c = c := by
      by_cases hlt : i.val < j.val
      · rw [show j.val + c - i.val = (j.val - i.val) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun e => hne (Fin.ext e)
          omega
        rw [Nat.mod_eq_of_lt (by omega),
            show i.val + c - j.val = (i.val - j.val) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
    omega
  -- Now the 5-line pairwise-disjoint shift argument: `A`, `A + 1`, `B + 2`, `B + 3` are pairwise disjoint in `Fin c`!
  let sh (r : ℕ) (i : Fin c) : Fin c := ⟨(i.val + r) % c, Nat.mod_lt _ (by omega)⟩
  have hsh_inj : ∀ r, r < c → Function.Injective (sh r) := by
    intro r hr a b hab
    have h := congrArg Fin.val hab; dsimp [sh] at h
    have ha : (a.val + r) % c = if a.val + r < c then a.val + r else a.val + r - c := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb : (b.val + r) % c = if b.val + r < c then b.val + r else b.val + r - c := by
      split_ifs with hl; exact Nat.mod_eq_of_lt hl
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha, hb] at h; split_ifs at h <;> exact Fin.ext (by omega)
  have hno_adj : ∀ (v : V) (hv : v ∈ H) (i : Fin c), ¬ (G.Adj v (f i) ∧ G.Adj v (f (step i))) := by
    intro v hv i ⟨hvi, hvs⟩
    have hvNot : ∀ t : Fin c, v ≠ f t := fun t h => (mem_sdiff.mp hv).2 (h ▸ cyc_mem_verts t)
    let q : Fin (c + 1) → V := fun t =>
      if t.val = 0 then v else f ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
    have hmod_inj : ∀ x y : ℕ, x < c → y < c → (i.val + x) % c = (i.val + y) % c → x = y := by
      intro x y hx hy h'
      have h1' : (i.val + x) % c = if i.val + x < c then i.val + x else i.val + x - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + y) % c = if i.val + y < c then i.val + y else i.val + y - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h'; split_ifs at h' <;> omega
    refine hmax (c + 1) (by omega) ⟨q, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [q, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab).elim
      · simp only [q, ha0, hb0, ↓reduceIte] at hab; exact (hvNot _ hab.symm).elim
      · simp only [q, ha0, hb0, ↓reduceIte] at hab
        have hval := congrArg Fin.val (cf.inj hab); dsimp at hval
        have hA : (i.val + a.val) % c = (i.val + a.val % c) % c := by rw [Nat.add_mod_mod]
        have hB : (i.val + b.val) % c = (i.val + b.val % c) % c := by rw [Nat.add_mod_mod]
        rw [hA, hB] at hval
        have heq := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hval
        have ha' : a.val % c = if a.val < c then a.val else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl; rw [show a.val = c by omega, Nat.mod_self]
        have hb' : b.val % c = if b.val < c then b.val else 0 := by
          split_ifs with hl; exact Nat.mod_eq_of_lt hl; rw [show b.val = c by omega, Nat.mod_self]
        rw [ha', hb'] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
    · intro t; dsimp [q]; split_ifs; exact (mem_sdiff.mp hv).1; exact cf.mem _
    · intro t
      by_cases ht0 : t.val = 0
      · have hst : (step t).val = 1 := by change (t.val + 1) % (c + 1) = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [q, ht0, hst, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]; exact hvs
      · by_cases htL : t.val = c
        · have hst : (step t).val = 0 := by change (t.val + 1) % (c + 1) = 0; rw [htL, Nat.mod_self]
          simp only [q, ht0, hst, ↓reduceIte]
          have : (⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i := by
            apply Fin.ext; dsimp; rw [htL, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [this]; exact hvi.symm
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % (c + 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [q, ht0, hst, ↓reduceIte, show ¬ t.val + 1 = 0 by omega]
          exact cyc_adj_shift (by omega) cf i t.val
  have hno_shift_AB : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ a ∈ A, ∀ b ∈ B, a ≠ sh r b := by
    intro r hr1 hr3 a ha b hb heq
    have hne : a ≠ b := by
      intro h; rw [h] at heq
      have hv := congrArg Fin.val heq; dsimp [sh] at hv
      have : (b.val + r) % c = if b.val + r < c then b.val + r else b.val + r - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv; split_ifs at hv <;> omega
    have h2 := (hdist a ha b hb hne).2
    have hval : (a.val + c - b.val) % c = r := by
      rw [heq]; dsimp [sh]
      by_cases hl : b.val + r < c
      · rw [Nat.mod_eq_of_lt hl, show b.val + r + c - b.val = r + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmr : (b.val + r) % c = b.val + r - c := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmr, show b.val + r - c + c - b.val = r by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  have hd01 : Disjoint A (A.image (sh 1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz2
    exact hno_adj u (cg.mem _) a ⟨(mem_filter.mp ha).2, (mem_filter.mp hz1).2⟩
  have hd23 : Disjoint (B.image (sh 2)) (B.image (sh 3)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨b1, hb1, rfl⟩ := mem_image.mp hz1
    obtain ⟨b2, hb2, heq⟩ := mem_image.mp hz2
    have hstep_b : b1 = step b2 := by
      have hv := congrArg Fin.val heq; dsimp [sh] at hv
      have h1 : (b1.val + 2) % c = (b2.val + 1 + 2) % c := by simpa [Nat.add_assoc] using hv.symm
      have h2 : ((b2.val + 1) % c + 2) % c = (b2.val + 1 + 2) % c := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hsh_inj 2 (by omega) (Fin.ext (by dsimp [sh, step]; exact h1.trans h2.symm))
    exact hno_adj w (cg.mem _) b2 ⟨(mem_filter.mp hb2).2, hstep_b ▸ (mem_filter.mp hb1).2⟩
  have hd_AB : Disjoint (A ∪ A.image (sh 1)) (B.image (sh 2) ∪ B.image (sh 3)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases mem_union.mp hz1 with hA | hA1 <;> rcases mem_union.mp hz2 with hB2 | hB3
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hB2; exact hno_shift_AB 2 (by omega) (by omega) _ hA b hb rfl
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hB3; exact hno_shift_AB 3 (by omega) (by omega) _ hA b hb rfl
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA1; obtain ⟨b, hb, heq⟩ := mem_image.mp hB2
      have hab : a = sh 1 b := hsh_inj 1 (by omega) (by
        apply Fin.ext; dsimp [sh]
        have hv := congrArg Fin.val heq; dsimp [sh] at hv
        rw [Nat.mod_add_mod, show b.val + 1 + 1 = b.val + 2 by omega]; exact hv.symm)
      exact hno_shift_AB 1 (by omega) (by omega) a ha b hb hab
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA1; obtain ⟨b, hb, heq⟩ := mem_image.mp hB3
      have hab : a = sh 2 b := hsh_inj 1 (by omega) (by
        apply Fin.ext; dsimp [sh]
        have hv := congrArg Fin.val heq; dsimp [sh] at hv
        rw [Nat.mod_add_mod, show b.val + 2 + 1 = b.val + 3 by omega]; exact hv.symm)
      exact hno_shift_AB 2 (by omega) (by omega) a ha b hb hab
  have htot := card_le_univ ((A ∪ A.image (sh 1)) ∪ (B.image (sh 2) ∪ B.image (sh 3)))
  rw [card_union_of_disjoint hd_AB, card_union_of_disjoint hd01, card_union_of_disjoint hd23,
      card_image_of_injective _ (hsh_inj 1 (by omega)),
      card_image_of_injective _ (hsh_inj 2 (by omega)),
      card_image_of_injective _ (hsh_inj 3 (by omega)), Fintype.card_fin] at htot
  omega

/-! ## 3. Bondy Weakly-Pancyclic Theorem (`e > n^2 / 4`) -/

/-- **Bondy (1971) Weakly-Pancyclic Theorem:** If `G[S]` has `S.card ^ 2 / 4 < edges G S`
and contains a cycle of length `ℓ ≥ m ≥ 3`, then `G[S]` contains a cycle of length `m`. -/
theorem bondy_weakly_pancyclic {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (he : S.card ^ 2 / 4 < edges G S) {m ℓ : ℕ} (hm : 3 ≤ m) (hmℓ : m ≤ ℓ)
    (hℓ : HasC G S ℓ) : HasC G S m := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S ℓ with
  | _ n ih =>
    subst hn
    by_cases hmeq : m = ℓ
    · exact hmeq ▸ hℓ
    -- Now `3 ≤ m < ℓ ≤ S.card`, so `S.card ≥ 4`!
    have hℓ_le : ℓ ≤ S.card := by obtain ⟨f, c⟩ := hℓ; exact cyc_le_card c
    have hn4 : 4 ≤ S.card := by omega
    -- Helper: deleting a vertex `v ∈ S` with `deg G S v ≤ S.card / 2` preserves `card^2 / 4 < edges`!
    have hpeel : ∀ v ∈ S, deg G S v ≤ S.card / 2 →
        (S.erase v).card ^ 2 / 4 < edges G (S.erase v) := by
      intro v hv hd
      have hcard := card_erase_of_mem hv
      have hedge := erase_edges G hv
      have hsq1 : S.card ^ 2 = S.card * S.card := sq S.card
      have hsq2 : (S.card - 1) ^ 2 = (S.card - 1) * (S.card - 1) := sq (S.card - 1)
      have hid : (S.card - 1) * (S.card - 1) / 4 + S.card / 2 = S.card * S.card / 4 := by
        have hpar : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
        rcases hpar with h0 | h1
        · obtain ⟨r, hr⟩ : ∃ r, S.card = 2 * r := ⟨S.card / 2, by omega⟩
          rw [hr]
          have h1' : (2 * r) * (2 * r) / 4 = r * r := by
            rw [show 2 * r * (2 * r) = 4 * (r * r) by ring, Nat.mul_div_right _ (by omega)]
          have h2' : (2 * r - 1) * (2 * r - 1) / 4 = r * r - r := by
            have hr1 : 1 ≤ r := by omega
            have hmul : (2 * r - 1) * (2 * r - 1) = 4 * (r * r - r) + 1 := by
              zify [hr1, show 1 ≤ 2 * r by omega, show r ≤ r * r by nlinarith]; ring
            rw [hmul]; omega
          have h3' : 2 * r / 2 = r := by omega
          rw [h1', h2', h3', Nat.sub_add_cancel (show r ≤ r * r by nlinarith)]
        · obtain ⟨r, hr⟩ : ∃ r, S.card = 2 * r + 1 := ⟨S.card / 2, by omega⟩
          rw [hr]
          have h1' : (2 * r + 1) * (2 * r + 1) / 4 = r * r + r := by
            have hmul : (2 * r + 1) * (2 * r + 1) = 4 * (r * r + r) + 1 := by ring
            rw [hmul]; omega
          have h2' : (2 * r + 1 - 1) * (2 * r + 1 - 1) / 4 = r * r := by
            rw [show 2 * r + 1 - 1 = 2 * r by omega, show 2 * r * (2 * r) = 4 * (r * r) by ring,
                Nat.mul_div_right _ (by omega)]
          have h3' : (2 * r + 1) / 2 = r := by omega
          rw [h1', h2', h3']
      rw [hcard, hsq2]; rw [hsq1] at he; omega
    -- Choose a LONGEST cycle `C` in `G[S]` (of length `c ≥ ℓ ≥ 4`)!
    have hex_c : ∃ c, HasC G S c ∧ ∀ c', c < c' → ¬ HasC G S c' := by
      let cs := (Finset.range (S.card + 1)).filter fun c => HasC G S c
      have hne : cs.Nonempty := ⟨ℓ, mem_filter.mpr ⟨mem_range.mpr (by omega), hℓ⟩⟩
      obtain ⟨c, hc_mem, hc_max⟩ := exists_max_image cs id hne
      refine ⟨c, (mem_filter.mp hc_mem).2, fun c' hc' hHas => ?_⟩
      have hc'_le : c' ≤ S.card := by obtain ⟨f, cf⟩ := hHas; exact cyc_le_card cf
      have := hc_max c' (mem_filter.mpr ⟨mem_range.mpr (by omega), hHas⟩)
      dsimp at this; omega
    obtain ⟨c, ⟨f, cf⟩, hmax⟩ := hex_c
    have hc_ge : ℓ ≤ c := by by_contra hlt; exact hmax ℓ (by omega) hℓ
    have hc_le : c ≤ S.card := cyc_le_card cf
    by_cases hham : c = S.card
    · -- Case 1: Hamiltonian! `bondy_cn_minus_one` gives `C_{n-1}`!
      obtain ⟨f', cf'⟩ := bondy_cn_minus_one hn4 he (hham ▸ ⟨f, cf⟩)
      have hcard_sd : (S \ verts f').card = 1 := by
        have := card_sdiff_add_card_eq_card (cyc_verts_sub cf'); rw [cyc_verts_card cf'] at this; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (S \ verts f').card)
      have hvS : v ∈ S := (mem_sdiff.mp hv).1
      have hsub_er : verts f' ⊆ S.erase v := by
        intro x hx; exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hx), cyc_verts_sub cf' hx⟩
      by_cases hlow : deg G S v ≤ S.card / 2
      · exact cyc_mono (erase_subset v S)
          (ih (S.erase v).card (by rw [card_erase_of_mem hvS]; omega)
            (hpeel v hvS hlow) (by omega : m ≤ S.card - 1) ⟨f', cyc_sub hsub_er cf'⟩ rfl)
      · have hvf : deg G (verts f') v = deg G S v := by
          have heq : verts f' = S.erase v := eq_of_subset_of_card_le hsub_er
            (by rw [cyc_verts_card cf', card_erase_of_mem hvS])
          rw [heq]; unfold deg; congr 1; ext x; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
        exact cycles_of_high_deg_outside cf' hv (by omega) hm (by omega)
    · -- Case 2: `c < S.card`! `exists_low_deg_outside_longest` gives `v ∉ verts f` with `deg ≤ n / 2`!
      obtain ⟨v, hv, hlow⟩ := exists_low_deg_outside_longest (by omega) (by omega) cf hmax
      have hvS : v ∈ S := (mem_sdiff.mp hv).1
      have hsub_er : verts f ⊆ S.erase v := by
        intro x hx; exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hx), cyc_verts_sub cf hx⟩
      exact cyc_mono (erase_subset v S)
        (ih (S.erase v).card (by rw [card_erase_of_mem hvS]; omega)
          (hpeel v hvS hlow) (by omega : m ≤ c) ⟨f, cyc_sub hsub_er cf⟩ rfl)

/-! ## 4. Füredi–Gunderson `f_k(t)` and Unconditional Dense Branch A (`6 ≤ k ≤ 17`) -/

/-- **Füredi–Gunderson (2015) Odd-Cycle Extremal Bound (for ALL `k ≥ 2` and ALL `S`):**
Every `C_{2k+1}`-free graph `G[S]` satisfies `edges G S ≤ fg k S.card`. -/
theorem furedi_gunderson {V : Type} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    (hno : ¬ HasC G S (2 * k + 1)) : edges G S ≤ fg k S.card := by
  refine block_induction (G := G) (fun A => ¬ HasC G A (2 * k + 1)) (fg k) (2 * k) S.card
    (by omega)
    (fun hA hBA hc => hA (cyc_mono hBA hc))
    (fun t ht => by
      unfold fg; rw [if_pos ht]
      have hev : Even (t * (t - 1)) := by
        rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
      obtain ⟨r, hr⟩ := hev; omega)
    (fun a b ha hb _ => fg_superadd_cut k hk ha hb)
    ?_ hno le_rfl
  intro A hAlo _ hAno hAtwo _
  by_contra hgt; push Not at hgt
  have hbo : A.card ^ 2 / 4 < edges G A := by
    have h1 := fg_ge_bip k A.card hk hAlo
    rw [sq]; omega
  have hshort : ∀ c, 2 * k + 1 ≤ c → ¬ HasC G A c := fun c hc hHas =>
    hAno (bondy_weakly_pancyclic hbo (by omega) hc hHas)
  have hkop := kopylov (k := k) hk hAlo hAtwo hshort
  have hk2 := fg_ge_kopylov_two k A.card hk hAlo
  have hkk := fg_ge_kopylov_k k A.card hk hAlo
  have : edges G A ≤ fg k A.card := hkop.trans (max_le hk2 hkk)
  omega

/-- **Unconditional Uniform Dense Branch A (`6 ≤ k ≤ 17`):**
Zero hypotheses beyond `¬ (cycleGraph (2k+1) ⊑ G)`, `AlphaBound G univ (3k)`, and a `DenseSeed`! -/
theorem dense_branchA_bound {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    {G : SimpleGraph (Fin (8 * k + 1))} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (halpha : AlphaBound G Finset.univ (3 * k))
    (hseed : ∃ A B : Finset (Fin (8 * k + 1)), DenseSeed k G A B) :
    6 * G.edgeFinset.card < (8 * k + 1) * (8 * k) :=
  dense_branchA_of_fg hk6 hk17 hno halpha hseed (fun S hS => furedi_gunderson (by omega) S hS)

#print axioms bondy_cn_minus_one
#print axioms bondy_weakly_pancyclic
#print axioms furedi_gunderson
#print axioms dense_branchA_bound

end OddMid
