module

public import Erdos556Lib.OddTailCoupling

@[expose] public section

/-!
# OddTailSymbolic — Unconditional Symbolic Proof for ALL `k ≥ 80`

Proves Part IV §4.9 (sharpened via the two-regime shortest-path split with `H = 24`,
slope `133/100`, breakpoint `97/50 < 2`) completely symbolically for EVERY `k ≥ 80`:
- `U5000 k n = if n = 0 then 0 else 5000 * k * (n - 1) + 33 * k * (50 * n - 97 * k)`
- `Msym k n = U5000 k n / 5000`
- `seedFree_bound_ge_80`: `∀ k ≥ 80, ∀ S, S.card ≤ 8*k + 1 → Good G S k → edges G S ≤ Msym k S.card`
- `odd_tail_ge_80`: `∀ k ≥ 80, ∀ c, IsEdgeColouring ⊤ 3 c → (∀ i, ¬ cycleGraph (2*k+1) ⊑ c i) → (∀ i, AlphaLe (c i) univ (3*k)) → False`
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

/-- Scaled piecewise-linear bound `5000 * U(n)` with slope `133/100` and breakpoint `97/50 * k`. -/
def U5000 (k n : ℕ) : ℕ :=
  if n = 0 then 0 else 5000 * k * (n - 1) + 33 * k * (50 * n - 97 * k)

/-- Integer floor `⌊U(n)⌋` used as the inductive edge cap `M(n)` for `k ≥ 80`. -/
def Msym (k n : ℕ) : ℕ := U5000 k n / 5000

lemma mul_Msym_le (k n : ℕ) : 5000 * Msym k n ≤ U5000 k n := by
  unfold Msym; omega

lemma le_Msym_of_mul_le {k n e : ℕ} (h : 5000 * e ≤ U5000 k n) : e ≤ Msym k n := by
  unfold Msym; omega

/-- Helper: `15 * diagSum L w ≤ z^2` whenever `26 ≤ g`, `w = (g + 2) / 2 + 1`, and `L + g + 2 ≤ z`. -/
lemma diagSum_quad_bound {L g z : ℕ} (hg : 26 ≤ g) (hLz : L + g + 2 ≤ z) :
    15 * diagSum L ((g + 2) / 2 + 1) ≤ z * z := by
  set w := (g + 2) / 2 + 1
  have hw15 : 15 ≤ w := by omega
  have h2w : 2 * w ≤ g + 4 := by omega
  rw [← sum_Qcap_two_eq_diagSum L (by omega : 2 ≤ w)]
  have h1 : 15 * ∑ i ∈ range L, Qcap (i + 1) w 2 ≤ w * ∑ i ∈ range L, Qcap (i + 1) w 2 :=
    Nat.mul_le_mul_right _ hw15
  have h2 : w * ∑ i ∈ range L, Qcap (i + 1) w 2 ≤ ∑ i ∈ range L, (2 * (i + 1) + 2 * w) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := Qcap_mul_le (i + 1) w 2
    linarith
  have hsum_lin_gen : ∀ M : ℕ, ∑ i ∈ range M, (2 * (i + 1) + 2 * w) = M * (M + 1) + 2 * w * M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      ring
  have hsum_lin := hsum_lin_gen L
  have h3 : L * (L + 1) + 2 * w * L ≤ z * z := by
    have : L * (L + 1) + 2 * w * L = L * (L + 1 + 2 * w) := by ring
    rw [this]
    have hA : L ≤ z := by omega
    have hB : L + 1 + 2 * w ≤ z + 3 := by omega
    by_cases hL0 : L = 0
    · subst hL0; simp
    · have hLle : L + 28 ≤ z := by omega
      nlinarith
  exact h1.trans (h2.trans (hsum_lin ▸ h3))

/-- Helper: `29 * Qcap z L β ≤ 3 * z + 87` whenever `29 ≤ L` and `β ≤ 3`. -/
lemma Qcap_ext_bound {z L β : ℕ} (hL : 29 ≤ L) (hβ : β ≤ 3) :
    29 * Qcap z L β ≤ 3 * z + 87 := by
  unfold Qcap
  have hL0 : L ≠ 0 := by omega
  simp only [hL0, ↓reduceIte]
  have hdiv : L * (z / L) ≤ z := Nat.mul_div_le z L
  have h1 : 29 * (β * (z / L)) ≤ L * (3 * (z / L)) := by
    have h29 : 29 * β ≤ 3 * L := by nlinarith
    have := Nat.mul_le_mul_right (z / L) h29
    linarith
  have h2 : min β (z % L) ≤ 3 := (Nat.min_le_left _ _).trans hβ
  nlinarith

/-- Core algebraic absorption for the 3-connected shortest-path branch at `k ≥ 80`. -/
lemma symbolic_path_absorb {k n s z : ℕ} (hk : 80 ≤ k)
    (hn_lo : 4 * k ≤ n) (hn_hi : n ≤ 8 * k + 1)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ 35) (hsz : s + z ≤ n) (hz_lo : 2 * k - 4 ≤ z)
    {E W Qext : ℕ}
    (hE : 15 * E ≤ 15 * z + z * z)
    (hW : W ≤ 35 * z)
    (hQext : 29 * Qext ≤ 3 * z + 87) :
    5000 * (E + W + (n - s - z) * Qext) ≤ U5000 k n - U5000 k (n - z) := by
  -- First aggregate `435 * (E + W + (n - z) * Qext) ≤ 435 * 36 * z + 29 * z^2 + 15 * (n - z) * (3 * z + 87)`:
  have h435 : 435 * (E + W + (n - s - z) * Qext) ≤
      435 * (36 * z) + 29 * (z * z) + 15 * (n - z) * (3 * z + 87) := by
    have hnsz : n - s - z ≤ n - z := by omega
    have h1 : 435 * E ≤ 435 * z + 29 * (z * z) := by nlinarith
    have h2 : 435 * W ≤ 435 * (35 * z) := by nlinarith
    have h3 : 435 * ((n - s - z) * Qext) ≤ 15 * (n - z) * (3 * z + 87) := by
      have : 435 * ((n - s - z) * Qext) = 15 * (n - s - z) * (29 * Qext) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 hnsz) hQext
    nlinarith
  have hn_ne : n ≠ 0 := by omega
  have hnz_ne : n - z ≠ 0 := by omega
  -- Enough to show `5000 * (435 * 36 * z + 29 * z^2 + 15 * (n - z) * (3 * z + 87)) ≤ 435 * (U5000 k n - U5000 k (n - z))`!
  suffices hsuff : 5000 * (435 * (36 * z) + 29 * (z * z) + 15 * (n - z) * (3 * z + 87)) ≤
      435 * (U5000 k n - U5000 k (n - z)) by
    have : 435 * (5000 * (E + W + (n - s - z) * Qext)) ≤ 435 * (U5000 k n - U5000 k (n - z)) := by
      have hcomm : 435 * (5000 * (E + W + (n - s - z) * Qext)) =
          5000 * (435 * (E + W + (n - s - z) * Qext)) := by ring
      rw [hcomm]
      exact (Nat.mul_le_mul_left 5000 h435).trans hsuff
    omega
  by_cases hA : 97 * k ≤ 50 * (n - z)
  · -- **Subcase A (`n - z ≥ 97k/50`):** full slope `6650 * k * z`!
    have hUdiff : U5000 k n - U5000 k (n - z) = 6650 * k * z := by
      unfold U5000
      simp only [hn_ne, hnz_ne, ↓reduceIte]
      have h50n : 97 * k ≤ 50 * n := by omega
      have h1 : (50 * n - 97 * k) = (50 * (n - z) - 97 * k) + 50 * z := by omega
      have h2 : n - 1 = (n - z - 1) + z := by omega
      rw [h1, h2]
      have : 5000 * k * (n - z - 1 + z) + 33 * k * (50 * (n - z) - 97 * k + 50 * z) =
          (5000 * k * (n - z - 1) + 33 * k * (50 * (n - z) - 97 * k)) + 6650 * k * z := by ring
      omega
    rw [hUdiff]
    -- Monotone in `n ≤ 8k + 1`, then concave quadratic in `z ≥ 2k - 4`:
    have hmon : 5000 * (435 * (36 * z) + 29 * (z * z) + 15 * (n - z) * (3 * z + 87)) ≤
        5000 * (435 * (36 * z) + 29 * (z * z) + 15 * (8 * k + 1 - z) * (3 * z + 87)) := by
      have : n - z ≤ 8 * k + 1 - z := by omega
      gcongr
    refine hmon.trans ?_
    have hz_leN : z ≤ 8 * k + 1 := by omega
    zify [hz_leN, show 4 ≤ 2 * k by omega]
    set d : ℤ := (z : ℤ) - (2 * (k : ℤ) - 4)
    have hd0 : 0 ≤ d := by dsimp [d]; omega
    have hk80 : (80 : ℤ) ≤ k := by exact_mod_cast hk
    -- Exact identity: `LHS - RHS = c0(k) + d * c1(k) - 80000 * d^2 ≤ 0`!
    have hid :
        5000 * (435 * (36 * (z : ℤ)) + 29 * ((z : ℤ) * (z : ℤ)) +
            15 * (8 * (k : ℤ) + 1 - (z : ℤ)) * (3 * (z : ℤ) + 87)) -
          435 * (6650 * (k : ℤ) * (z : ℤ)) =
        (-2505500 * (k : ℤ) ^ 2 + 201851000 * (k : ℤ) - 282755000) +
          d * (-1412750 * (k : ℤ) + 72640000) - 80000 * d ^ 2 := by
      dsimp only [d]; ring
    nlinarith [sq_nonneg d, mul_nonneg hd0 (show (0 : ℤ) ≤ 1412750 * k - 72640000 by linarith),
      sq_nonneg ((k : ℤ) - 80)]
  · -- **Subcase B (`50 * (n - z) < 97 * k`):** `n - z` is tiny (`≤ 97k/50`)!
    push Not at hA
    have hUdiff : U5000 k n - U5000 k (n - z) = 5000 * k * z + 33 * k * (50 * n - 97 * k) := by
      unfold U5000
      simp only [hn_ne, hnz_ne, ↓reduceIte]
      have h0 : 50 * (n - z) - 97 * k = 0 := by omega
      rw [h0, Nat.mul_zero, add_zero]
      have h2 : n - 1 = (n - z - 1) + z := by omega
      rw [h2]
      have : 5000 * k * (n - z - 1 + z) + 33 * k * (50 * n - 97 * k) =
          5000 * k * (n - z - 1) + (5000 * k * z + 33 * k * (50 * n - 97 * k)) := by ring
      omega
    rw [hUdiff]
    have hnz50 : 50 * (n - z) ≤ 97 * k := by omega
    have h50lhs : 5000 * (435 * (36 * z) + 29 * (z * z) + 15 * (n - z) * (3 * z + 87)) ≤
        5000 * (435 * (36 * z) + 29 * (z * z)) + 1500 * (97 * k) * (3 * z + 87) := by
      have : 5000 * (15 * (n - z) * (3 * z + 87)) = 1500 * (50 * (n - z)) * (3 * z + 87) := by ring
      nlinarith
    refine h50lhs.trans ?_
    have hk80 : (80 : ℤ) ≤ k := by exact_mod_cast hk
    have h50n_ge : 97 * k ≤ 50 * n := by omega
    by_cases hz4k : z ≤ 4 * k
    · -- `2k - 4 ≤ z ≤ 4k` and `n ≥ 4k`:
      have hgain : 435 * (5000 * k * z + 33 * k * (200 * k - 97 * k)) ≤
          435 * (5000 * k * z + 33 * k * (50 * n - 97 * k)) := by
        have : 200 * k - 97 * k ≤ 50 * n - 97 * k := by omega
        gcongr
      refine le_trans ?_ hgain
      zify [show 97 * k ≤ 200 * k by omega, show 4 ≤ 2 * k by omega]
      -- Convex quadratic in `z ∈ [2k - 4, 4k]`, proved directly via `(z - (2k - 4)) * (4k - z) ≥ 0`:
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ z - (2 * k - 4) by omega) (show (0 : ℤ) ≤ 4 * k - z by omega)]
    · -- `4k < z ≤ 8k + 1` and `n ≥ z`:
      have hgain : 435 * (5000 * k * z + 33 * k * (50 * z - 97 * k)) ≤
          435 * (5000 * k * z + 33 * k * (50 * n - 97 * k)) := by
        have : 50 * z - 97 * k ≤ 50 * n - 97 * k := by omega
        gcongr
      refine le_trans ?_ hgain
      zify [show 97 * k ≤ 50 * z by omega]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ z - 4 * k by omega) (show (0 : ℤ) ≤ 8 * k + 1 - z by omega)]

/-- Core algebraic absorption for the non-3-connected separator branch at `k ≥ 80`. -/
lemma symbolic_sep_absorb {k n u a : ℕ} (hk : 80 ≤ k)
    (hn_lo : 4 * k ≤ n) (hn_hi : n ≤ 8 * k + 1)
    (hu_le : u ≤ 37) (ha1 : 1 ≤ a) (ha_ub : a ≤ (n - u) / 2) :
    5000 * min (fg k (a + u)) (a * (a - 1) / 2 + a * u) ≤ U5000 k n - U5000 k (n - a) := by
  have hna_ge : 2 * k ≤ n - a := by omega
  have hUdiff : U5000 k n - U5000 k (n - a) = 6650 * k * a := by
    unfold U5000
    have hn_ne : n ≠ 0 := by omega
    have hna_ne : n - a ≠ 0 := by omega
    simp only [hn_ne, hna_ne, ↓reduceIte]
    have h1 : 50 * n - 97 * k = (50 * (n - a) - 97 * k) + 50 * a := by omega
    have h2 : n - 1 = (n - a - 1) + a := by omega
    rw [h1, h2]
    have : 5000 * k * (n - a - 1 + a) + 33 * k * (50 * (n - a) - 97 * k + 50 * a) =
        (5000 * k * (n - a - 1) + 33 * k * (50 * (n - a) - 97 * k)) + 6650 * k * a := by ring
    omega
  rw [hUdiff]
  by_cases h1 : 33 * a ≤ 100 * u
  · -- Range 1: `a ≤ 112`, charge edges touching `A` directly!
    apply (Nat.mul_le_mul_left 5000 (Nat.min_le_right _ _)).trans
    have ha_le : a ≤ 112 := by omega
    have hdiv : 2 * (a * (a - 1) / 2) ≤ a * (a - 1) := Nat.mul_div_le _ 2
    have ha_sq : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
    nlinarith
  · push Not at h1
    apply (Nat.mul_le_mul_left 5000 (Nat.min_le_left _ _)).trans
    by_cases h2 : a + u < 4 * k
    · -- Range 2: `a + u < 4k`, `fg k (a + u) ≤ k * (a + u)`!
      have hfg := fg_le_linear (by omega : 2 ≤ k) (by omega : 1 ≤ a + u) h2
      have hsub : 5000 * (a + u - 1) ≤ 6650 * a := by omega
      have hmul := Nat.mul_le_mul_left k hsub
      nlinarith
    · -- Range 3: `4k ≤ b = a + u ≤ 4k + 19`, `fg k b = b * b / 4`!
      push Not at h2
      set b := a + u
      have hb_ub : b ≤ 4 * k + 19 := by omega
      have hfg : fg k b = b * b / 4 := by
        unfold fg; split_ifs <;> omega
      rw [hfg]
      have hdiv : 4 * (b * b / 4) ≤ b * b := Nat.mul_div_le _ 4
      -- `1250 * b^2 ≤ 6650 * k * (b - u)`: convex in `b ∈ [4k, 4k + 19]`!
      have hquad : 1250 * (b * b) ≤ 6650 * k * a := by
        have hb_eq : (b : ℤ) = a + u := by exact_mod_cast rfl
        zify
        have hk80 : (80 : ℤ) ≤ k := by exact_mod_cast hk
        have hu37 : (u : ℤ) ≤ 37 := by exact_mod_cast hu_le
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ b - 4 * k by omega) (show (0 : ℤ) ≤ 4 * k + 19 - b by omega)]
      nlinarith

/-- **Main Seed-Free Induction for ALL `k ≥ 80`:**
Every `Good G S k` graph of order `|S| ≤ 8k + 1` satisfies `edges G S ≤ Msym k |S|`. -/
theorem seedFree_bound_ge_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 80 ≤ k) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → n ≤ 8 * k + 1 → Good G S k →
      edges G S ≤ Msym k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hn_ub hGood
    -- Base `n < 4k`: Füredi–Gunderson!
    by_cases hlt4k : n < 4 * k
    · apply le_Msym_of_mul_le
      by_cases hn0 : n = 0
      · have hSe : S = ∅ := card_eq_zero.mp (by omega)
        subst hSe; simp [edges, orderedEdgesIn, U5000]
      · have hfg := furedi_gunderson_odd (by omega : 2 ≤ k) hGood.1
        rw [hScard] at hfg
        have hlin := fg_le_linear (by omega : 2 ≤ k) (by omega : 1 ≤ n) hlt4k
        unfold U5000; simp only [hn0, ↓reduceIte]; nlinarith
    push Not at hlt4k
    have hM_sub : ∀ T : Finset V, T ⊂ S → Good G T k → edges G T ≤ Msym k T.card := by
      intro T hTS hGT
      have hTlt : T.card < n := by rw [← hScard]; exact card_lt_card hTS
      exact ih T.card hTlt T rfl (by omega) hGT
    -- Disconnected case:
    by_cases hconn : ConnOn G S
    · -- Connected! Check minimum degree `d = (133 * k) / 100 + 1`:
      let d := (133 * k) / 100 + 1
      have hd_lo : 133 * k + 1 ≤ 100 * d := by dsimp [d]; omega
      have hd_hi : 100 * (d - 1) ≤ 133 * k := by dsimp [d]; omega
      by_cases hmindeg : ∀ v ∈ S, d ≤ deg G S v
      · -- Helper: conclude `edges G S ≤ Msym k n` from ANY `AdjGadget G S k t 0 24 h y` with `t ≤ 5`!
        have hfinish_gadget : ∀ {t h y : ℕ} (ht5 : t ≤ 5) (g : AdjGadget G S k t 0 24 h y),
            edges G S ≤ Msym k n := by
          intro t h y ht5 g
          have hh_lo := g.h_ge_H
          have hh_hi := g.h_le_H1
          have hs_pos : 1 ≤ g.sVal := by unfold AdjGadget.sVal; split_ifs <;> omega
          have hs_le35 : g.sVal ≤ 35 := by unfold AdjGadget.sVal; split_ifs <;> omega
          have hu_le37 : 2 * t + 0 + 24 + 3 ≤ 37 := by omega
          have hR_lo : 2 * k - 31 ≤ g.RVal := by
            unfold AdjGadget.RVal; have hy := g.hy_val; split_ifs at hy ⊢ <;> omega
          have hR_hi : g.RVal ≤ 2 * k - 26 := by
            unfold AdjGadget.RVal; have hy := g.hy_val; split_ifs at hy ⊢ <;> omega
          by_cases h3 : ThreeOn G g.X
          · obtain ⟨p, hp_range, hpsz, hbd⟩ := gadget_threeOn_bound g hGood hmindeg h3
              (by omega) (by omega) (by omega) hM_sub
            rw [hScard] at hpsz hbd
            apply le_Msym_of_mul_le
            have hz_lo : 2 * k - 4 ≤ p + 1 := by
              have hy := g.hy_val; split_ifs at hp_range hy <;> omega
            have hgap26 : 26 ≤ p - g.RVal := by
              have hy := g.hy_val; unfold AdjGadget.RVal at *; split_ifs at hp_range hy ⊢ <;> omega
            have hE : 15 * (p + diagSum (g.RVal - 1) ((p - g.RVal + 2) / 2 + 1)) ≤
                15 * (p + 1) + (p + 1) * (p + 1) := by
              have hq := diagSum_quad_bound hgap26 (L := g.RVal - 1) (z := p + 1) (by omega)
              omega
            have hW : resBound k t 0 24 h p ≤ 35 * (p + 1) := by
              have h1 := resBound_le_sz (k := k) (t := t) (j := 0) (H := 24) (h := h) (p := p) g.hh_val (by
                by_cases ht0 : t = 0
                · exact .inl ht0
                · right; simp only [ht0, ↓reduceIte] at hp_range; exact hp_range)
              have h2 : (if t = 0 then 24 + 1 else 2 * t + 0 + h) ≤ 35 := by split_ifs <;> omega
              exact h1.trans (Nat.mul_le_mul_right _ h2)
            have hQext : 29 * Qcap (p + 1) (p - g.RVal + 3) (if t = 1 then 3 else 2) ≤
                3 * (p + 1) + 87 :=
              Qcap_ext_bound (by omega) (by split_ifs <;> omega)
            have habs := symbolic_path_absorb hk hlt4k hn_ub hs_pos hs_le35 (by omega) hz_lo hE hW hQext
            have hM1 := mul_Msym_le k (n - (p + 1))
            have hU_mono : U5000 k (n - (p + 1)) ≤ U5000 k n := by
              unfold U5000
              have hn0 : n ≠ 0 := by omega
              have hnz0 : n - (p + 1) ≠ 0 := by omega
              simp only [hn0, hnz0, ↓reduceIte]
              have hsub1 : n - (p + 1) - 1 ≤ n - 1 := by omega
              have hsub2 : 50 * (n - (p + 1)) - 97 * k ≤ 50 * n - 97 * k := by omega
              exact Nat.add_le_add (Nat.mul_le_mul_left _ hsub1) (Nat.mul_le_mul_left _ hsub2)
            omega
          · obtain ⟨a, ha_lb, ha_ub, hbd⟩ := gadget_not_threeOn_fg_bound (by omega) g hGood hmindeg h3
              (by omega) (by omega) hM_sub
            rw [hScard] at ha_ub hbd
            apply le_Msym_of_mul_le
            have habs := symbolic_sep_absorb hk hlt4k hn_ub hu_le37 (le_trans (le_max_left 1 _) ha_lb) ha_ub
            have hM1 := mul_Msym_le k (n - a)
            have hU_mono : U5000 k (n - a) ≤ U5000 k n := by
              unfold U5000
              have hn0 : n ≠ 0 := by omega
              have hna0 : n - a ≠ 0 := by omega
              simp only [hn0, hna0, ↓reduceIte]
              have hsub1 : n - a - 1 ≤ n - 1 := by omega
              have hsub2 : 50 * (n - a) - 97 * k ≤ 50 * n - 97 * k := by omega
              exact Nat.add_le_add (Nat.mul_le_mul_left _ hsub1) (Nat.mul_le_mul_left _ hsub2)
            omega
        -- Dispatch bipartite vs shortest odd cycle!
        have hSne : S.Nonempty := card_pos.mp (by omega)
        by_cases hbip : Bip G S
        · -- Construction III (`t = 0, H = 24`):
          have htest3 : (24 + 1) * (S.card - 2) < (d - 1) * (2 * (d - 2)) := by
            have hn6k : S.card ≤ 6 * k := by
              obtain ⟨A, B, hd, rfl, hA, hB⟩ := hbip
              rw [card_union_of_disjoint hd]
              have := hGood.2.1 A subset_union_left hA
              have := hGood.2.1 B subset_union_right hB
              omega
            have hA : 100 * (d - 1) ≥ 133 * k - 99 := by omega
            have hB : 100 * (2 * (d - 2)) ≥ 266 * k - 398 := by omega
            have hmul := Nat.mul_le_mul hA hB
            have hR : S.card - 2 ≤ 6 * k := by omega
            zify [show 99 ≤ 133 * k by omega, show 398 ≤ 266 * k by omega] at hmul hR ⊢
            nlinarith
          obtain ⟨y, _, _, ⟨g⟩⟩ := build_gadget_III (k := k) (H := 24) (by omega) rfl hbip
            (by omega) hGood.2.2 hmindeg htest3
          exact hfinish_gadget (by omega) g
        · -- Non-bipartite: take shortest odd cycle `2 * t + 1` (`t ≥ 1`)!
          obtain ⟨t, ht1, ⟨f, cf⟩, hmin⟩ := exists_shortest_odd_cycle hconn hSne hbip
          by_cases ht1_eq : t = 1
          · subst ht1_eq
            have htest1 : (24 + 1) * (S.card - 3) < (d - 2) * (2 * (d - 3) - (24 - 1)) := by
              have hA : 100 * (d - 2) ≥ 133 * k - 199 := by omega
              have hB : 100 * (2 * (d - 3) - (24 - 1)) ≥ 266 * k - 2898 := by omega
              have hmul := Nat.mul_le_mul hA hB
              have hR : S.card - 3 ≤ 8 * k := by omega
              zify [show 199 ≤ 133 * k by omega, show 2898 ≤ 266 * k by omega] at hmul hR ⊢
              nlinarith
            obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_I_tri (k := k) (H := 24) (d := d) (dv := d)
              (by omega) hGood.1 hmindeg (cf.mem 0) (cf.mem 1) (cf.mem 2)
              (cf.adj 0) (cf.adj 2).symm (cf.adj 1) (hmindeg _ (cf.mem 0)) htest1
            exact hfinish_gadget (by omega) g
          · have ht2 : 2 ≤ t := by omega
            by_cases ht5 : t ≤ 5
            · have htest2 : (24 + 1) * (S.card - (2 * t + 1)) < (d - 2) * (2 * (d - 2)) := by
                have hA : 100 * (d - 2) ≥ 133 * k - 199 := by omega
                have hB : 100 * (2 * (d - 2)) ≥ 266 * k - 398 := by omega
                have hmul := Nat.mul_le_mul hA hB
                have hR : S.card - (2 * t + 1) ≤ 8 * k := by omega
                zify [show 199 ≤ 133 * k by omega, show 398 ≤ 266 * k by omega] at hmul hR ⊢
                nlinarith
              obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_I_ge2 ht2 (by omega) hGood.1 hmindeg cf hmin htest2
              exact hfinish_gadget ht5 g
            · -- `t ≥ 6` ruled out by `(1)`: `13 * d ≤ (2t + 1) * deg ≤ 2 * n ≤ 16k + 2`!
              exfalso
              obtain ⟨v, hvC, hv_bd⟩ := odd_girth_min_deg_le ht2 cf hmin
              have hdv := hmindeg v (cf.sub hvC)
              have h13 : 13 * d ≤ (2 * t + 1) * deg G S v :=
                Nat.mul_le_mul (by omega) hdv
              nlinarith
      · -- Minimum degree `< d`: delete a vertex of degree `≤ d - 1`!
        push Not at hmindeg
        obtain ⟨v, hvS, hvlt⟩ := hmindeg
        have her := erase_edges G hvS
        have hssub : S.erase v ⊂ S := erase_ssubset hvS
        have hM1 := hM_sub (S.erase v) hssub (hGood.mono (erase_subset v S))
        rw [card_erase_of_mem hvS, hScard] at hM1
        apply le_Msym_of_mul_le
        have hM_mul := mul_Msym_le k (n - 1)
        have hUstep : U5000 k n = U5000 k (n - 1) + 6650 * k := by
          unfold U5000
          have hn0 : n ≠ 0 := by omega
          have hn1 : n - 1 ≠ 0 := by omega
          simp only [hn0, hn1, ↓reduceIte]
          have h1 : 50 * n - 97 * k = (50 * (n - 1) - 97 * k) + 50 := by omega
          have h2 : n - 1 = (n - 1 - 1) + 1 := by omega
          have h3 : 5000 * k * (n - 1) = 5000 * k * (n - 1 - 1) + 5000 * k := by
            conv_lhs => rw [h2]
            ring
          rw [h1, h3]; ring
        omega
    · -- Disconnected case: split into `A ∪ B`!
      obtain ⟨A, B, hAS, hBS, hdisj, hAB, hA1, hAle, hEsplit⟩ :=
        disconnected_split (by omega) hconn
      have hcard_sum : A.card + B.card = n := by rw [← card_union_of_disjoint hdisj, hAB, hScard]
      have hB1 : 1 ≤ B.card := by omega
      have hAssub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, fun heq => by
        have := congrArg Finset.card heq; omega⟩
      have hBssub : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hBS, fun heq => by
        have := congrArg Finset.card heq; omega⟩
      have hMA := hM_sub A hAssub (hGood.mono hAS)
      have hMB := hM_sub B hBssub (hGood.mono hBS)
      apply le_Msym_of_mul_le
      have h1 := mul_Msym_le k A.card
      have h2 := mul_Msym_le k B.card
      have hUsuper : U5000 k A.card + U5000 k B.card ≤ U5000 k n := by
        unfold U5000
        have hA0 : A.card ≠ 0 := by omega
        have hB0 : B.card ≠ 0 := by omega
        have hn0 : n ≠ 0 := by omega
        simp only [hA0, hB0, hn0, ↓reduceIte]
        have hlin : (A.card - 1) + (B.card - 1) ≤ n - 1 := by omega
        have hpos : (50 * A.card - 97 * k) + (50 * B.card - 97 * k) ≤ 50 * n - 97 * k := by omega
        nlinarith
      omega

/-- **Full-Order Edge-Sum Inequality for ALL `k ≥ 80`:**
Every admissible triple `(s0, s1, s2)` satisfies `Fk s0 + Fk s1 + Fk s2 < 4k(8k + 1)`. -/
theorem coupling_sum_lt_ge_80 {k : ℕ} (hk : 80 ≤ k) :
    let M_N := Msym k (8 * k + 1)
    ∀ s0 s1 s2 : ℕ,
      (s0 = 0 ∨ (4 * k ≤ s0 ∧ s0 ≤ 6 * k - 2)) →
      (s1 = 0 ∨ (4 * k ≤ s1 ∧ s1 ≤ 6 * k - 2)) →
      (s2 = 0 ∨ (4 * k ≤ s2 ∧ s2 ≤ 6 * k - 2)) →
      s0 + s1 + s2 ≤ 2 * (8 * k + 1) + 8 →
      Fk k M_N s0 + Fk k M_N s1 + Fk k M_N s2 < 4 * k * (8 * k + 1) := by
  intro M_N
  -- Bound `M_N`: `5000 * M_N ≤ 49999 * k^2 + 1650 * k`:
  have hMN : 5000 * M_N ≤ 49999 * k * k + 1650 * k := by
    have h1 := mul_Msym_le k (8 * k + 1)
    unfold U5000 at h1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
    have h2 : 50 * (8 * k + 1) - 97 * k = 303 * k + 50 := by omega
    rw [h2] at h1
    linarith
  -- Helper: `Fk` on `[5k + 1, 6k - 2]` is bounded by `J(s) = s^2/4 + k*(8*k - s) + 8*k + 1 - s`,
  -- and at `s ≤ 6k - 2` gives `Fk ≤ 11*k^2 - 2*k + 4`, while at `3 * s ≤ 16*k + 10` gives `9 * Fk ≤ 88*k^2 + 74*k + 4`!
  have hFk_hi : ∀ s, 5 * k + 1 ≤ s → s ≤ 6 * k - 2 →
      4 * Fk k M_N s ≤ s * s + 4 * k * (8 * k - s) + 4 * (8 * k + 1 - s) := by
    intro s hs1 hs2
    unfold Fk
    have hs0 : s ≠ 0 := by omega
    simp only [hs0, ↓reduceIte]
    have h0 : 5 * k + 1 - s = 0 := by omega
    rw [h0, Nat.zero_mul, add_zero]
    have hr_lo : 1 ≤ 8 * k + 1 - s := by omega
    have hr_hi : 8 * k + 1 - s < 4 * k := by omega
    have hfg := fg_le_linear (by omega : 2 ≤ k) hr_lo hr_hi
    have hdiv : 4 * (s * s / 4) ≤ s * s := Nat.mul_div_le _ 4
    have : 8 * k + 1 - s - 1 = 8 * k - s := by omega
    rw [this] at hfg; linarith
  have hFk_hi_max : ∀ s, 5 * k + 1 ≤ s → s ≤ 6 * k - 2 →
      Fk k M_N s + 2 * k ≤ 11 * k * k + 4 := by
    intro s hs1 hs2
    have h1 := hFk_hi s hs1 hs2
    have hquad : s * s + 4 * k * (8 * k - s) + 4 * (8 * k + 1 - s) + 8 * k ≤ 4 * (11 * k * k + 4) := by
      zify [show s ≤ 8 * k by omega, show s ≤ 8 * k + 1 by omega]
      have hlo : (0 : ℤ) ≤ (s : ℤ) - (5 * k + 1) := by omega
      have hhi : (0 : ℤ) ≤ 6 * (k : ℤ) - 2 - s := by omega
      have hk80 : (80 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg hlo hhi]
    omega
  have hFk_hi_mid : ∀ s, 5 * k + 1 ≤ s → 3 * s ≤ 16 * k + 10 →
      9 * Fk k M_N s ≤ 88 * k * k + 74 * k + 4 := by
    intro s hs1 hs2
    have h1 := hFk_hi s hs1 (by omega)
    have hquad : 9 * (s * s + 4 * k * (8 * k - s) + 4 * (8 * k + 1 - s)) ≤ 4 * (88 * k * k + 74 * k + 4) := by
      zify [show s ≤ 8 * k by omega, show s ≤ 8 * k + 1 by omega]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ s - (5 * k + 1) by omega) (show (0 : ℤ) ≤ 16 * k + 10 - 3 * s by omega)]
    omega
  -- Helper: `Fk` on `[4k, 5k + 1]` satisfies `3 * Fk ≤ 28*k^2 + 18*k + 3`!
  have hFk_lo : ∀ s, 4 * k ≤ s → s ≤ 5 * k + 1 →
      3 * Fk k M_N s ≤ 28 * k * k + 18 * k + 3 := by
    intro s hs1 hs2
    unfold Fk
    have hs0 : s ≠ 0 := by omega
    simp only [hs0, ↓reduceIte]
    set x := s - 4 * k
    have hs_eq : s = 4 * k + x := by omega
    have hr_eq : 8 * k + 1 - s = 4 * k + 1 - x := by omega
    have hfg_le : fg k (8 * k + 1 - s) ≤ k * (8 * k + 1 - s) + k := by
      by_cases hx0 : x = 0
      · have hr41 : 8 * k + 1 - s = 4 * k + 1 := by omega
        rw [hr41]; unfold fg
        split_ifs <;> try omega
        have hdiv : 4 * ((4 * k + 1) * (4 * k + 1) / 4) ≤ (4 * k + 1) * (4 * k + 1) := Nat.mul_div_le _ 4
        nlinarith
      · by_cases hx1 : x = 1
        · have hr40 : 8 * k + 1 - s = 4 * k := by omega
          rw [hr40]; unfold fg
          split_ifs <;> try omega
          have hdiv : 4 * ((4 * k) * (4 * k) / 4) ≤ (4 * k) * (4 * k) := Nat.mul_div_le _ 4
          nlinarith
        · have hlt : 8 * k + 1 - s < 4 * k := by omega
          have hfg1 := fg_le_linear (by omega : 2 ≤ k) (by omega) hlt
          have hle1 : 8 * k + 1 - s - 1 ≤ 8 * k + 1 - s := Nat.sub_le _ _
          exact hfg1.trans ((Nat.mul_le_mul_left k hle1).trans (Nat.le_add_right _ _))
    have hdiv : 4 * (s * s / 4) ≤ s * s := Nat.mul_div_le _ 4
    -- `12 * Fk ≤ 3*s^2 + 12*r + 12*(k*r + k) + 12*(5k + 1 - s)*(s - 4k) ≤ 4*(28*k^2 + 18*k + 3)`!
    have hquad : 3 * (s * s) + 12 * (8 * k + 1 - s) + 12 * (k * (8 * k + 1 - s) + k) +
        12 * ((5 * k + 1 - s) * (s - 4 * k)) ≤ 4 * (28 * k * k + 18 * k + 3) := by
      zify [show s ≤ 8 * k + 1 by omega, show s ≤ 5 * k + 1 by omega, show 4 * k ≤ s by omega]
      nlinarith [sq_nonneg (3 * ((s : ℤ) - 4 * k) - 4 * k)]
    linarith
  -- Universal upper bound for any positive `s ∈ [4k, 6k - 2]`: `Fk + 2*k ≤ 11*k^2 + 4`!
  have hFk_any : ∀ s, 4 * k ≤ s → s ≤ 6 * k - 2 → Fk k M_N s + 2 * k ≤ 11 * k * k + 4 := by
    intro s hs1 hs2
    by_cases h5 : 5 * k + 1 ≤ s
    · exact hFk_hi_max s h5 hs2
    · have := hFk_lo s hs1 (by omega)
      nlinarith
  -- Bound for any `s ∈ [4k, 6k - 2]` with `3 * s ≤ 16 * k + 10`: `9 * Fk ≤ 88*k^2 + 74*k + 4` (or `3 * Fk ≤ 28*k^2 + 18*k + 3`)!
  have hFk_small : ∀ s, 4 * k ≤ s → s ≤ 6 * k - 2 → 3 * s ≤ 16 * k + 10 →
      9 * Fk k M_N s ≤ 88 * k * k + 74 * k + 4 := by
    intro s hs1 hs2 hs3
    by_cases h5 : 5 * k + 1 ≤ s
    · exact hFk_hi_mid s h5 hs3
    · have := hFk_lo s hs1 (by omega); nlinarith
  -- Now dispatch all 8 combinations of `s_i = 0` vs `s_i ∈ [4k, 6k - 2]`!
  intro s0 s1 s2 h0 h1 h2 hsum
  have h0_eq : Fk k M_N 0 = M_N := rfl
  rcases h0 with rfl | ⟨h0a, h0b⟩ <;> rcases h1 with rfl | ⟨h1a, h1b⟩ <;> rcases h2 with rfl | ⟨h2a, h2b⟩
  · -- 0 seeded: `3 * M_N < 32*k^2 + 4*k`
    rw [h0_eq]; nlinarith
  · -- 1 seeded: `2 * M_N + Jmax`
    rw [h0_eq]; have := hFk_any s2 h2a h2b; nlinarith
  · -- 1 seeded:
    rw [h0_eq]; have := hFk_any s1 h1a h1b; nlinarith
  · -- 2 seeded: `M_N + 2 * Jmax`
    rw [h0_eq]; have := hFk_any s1 h1a h1b; have := hFk_any s2 h2a h2b; nlinarith
  · -- 1 seeded:
    rw [h0_eq]; have := hFk_any s0 h0a h0b; nlinarith
  · -- 2 seeded:
    rw [h0_eq]; have := hFk_any s0 h0a h0b; have := hFk_any s2 h2a h2b; nlinarith
  · -- 2 seeded:
    rw [h0_eq]; have := hFk_any s0 h0a h0b; have := hFk_any s1 h1a h1b; nlinarith
  · -- 3 seeded: minimum of `{s0, s1, s2}` is `≤ (16*k + 10) / 3`!
    have hmin3 : 3 * s0 ≤ 16 * k + 10 ∨ 3 * s1 ≤ 16 * k + 10 ∨ 3 * s2 ≤ 16 * k + 10 := by omega
    rcases hmin3 with hm0 | hm1 | hm2
    · have := hFk_small s0 h0a h0b hm0
      have := hFk_any s1 h1a h1b
      have := hFk_any s2 h2a h2b
      nlinarith
    · have := hFk_any s0 h0a h0b
      have := hFk_small s1 h1a h1b hm1
      have := hFk_any s2 h2a h2b
      nlinarith
    · have := hFk_any s0 h0a h0b
      have := hFk_any s1 h1a h1b
      have := hFk_small s2 h2a h2b hm2
      nlinarith

/-- **Unconditional Upper Bound for ALL `k ≥ 80`** (conditional only on `α ≤ 3k` from `UniformBridge`!): -/
theorem odd_tail_ge_80 {k : ℕ} (hk : 80 ≤ k)
    {c : Fin 3 → SimpleGraph (Fin (8 * k + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * k + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * k)) :
    False := by
  refine coupling_contradiction (k := k) (M_N := Msym k (8 * k + 1)) (by omega) hc hnoC halpha ?_
    (coupling_sum_lt_ge_80 hk)
  intro i hsf
  exact seedFree_bound_ge_80 hk (8 * k + 1) univ (by simp) le_rfl ⟨hnoC i, halpha i, hsf⟩

end OddTail556
