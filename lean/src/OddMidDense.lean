import OddMidBase
import OddMidDensePaths

/-!
# Uniform Dense Branch A for Odd-Cycle Ramsey Numbers (`6 ≤ k ≤ 17`)

Proves the complete Dense Branch A bound uniformly for ALL `6 ≤ k ≤ 17` (in particular
covering both `k = 6..9` and `k = 10..13` with ZERO finite arithmetic tables and ZERO `decide`):
if a `C_{2k+1}`-free graph `G` on `8k + 1` vertices satisfies `α(G) ≤ 3k` and contains a
`DenseSeed k G A B`, then `6 * G.edgeFinset.card < (8 * k + 1) * (8 * k)`.

Also defines the Füredi–Gunderson extremal function `fg k t` and proves all pure-arithmetic
superadditivity/domination inequalities needed to derive `edges G S ≤ fg k S.card` from
`OddMidBrandt` + `OddMidKopylov` + `block_induction`.
-/

open SimpleGraph Finset

namespace OddMid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-! ## 1. Füredi–Gunderson Extremal Function `fg k t` and Pure Arithmetic Bounds -/

/-- Füredi–Gunderson (2015) extremal bound for `ex(t, C_{2k+1})`. -/
def fg (k t : ℕ) : ℕ :=
  if t ≤ 2 * k then t * (t - 1) / 2
  else if t < 4 * k then (2 * k) * (2 * k - 1) / 2 + (t - 2 * k + 1) * (t - 2 * k) / 2
  else t * t / 4

private lemma two_mul_choose_pair (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hev : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this]; ring⟩
  obtain ⟨r, hr⟩ := hev
  omega

lemma fg_ge_bip (k t : ℕ) (hk : 2 ≤ k) (ht : 2 * k + 1 ≤ t) : t * t / 4 ≤ fg k t := by
  unfold fg
  rw [if_neg (by omega)]
  split_ifs with h4
  · have h1 := two_mul_choose_pair (2 * k)
    have h2 := two_mul_choose_pair (t - 2 * k + 1)
    have hsub : t - 2 * k + 1 - 1 = t - 2 * k := by omega
    rw [hsub] at h2
    have h4div : 4 * (t * t / 4) ≤ t * t := Nat.mul_div_le _ _
    have hrem : (t - 2 * k) + 2 * k = t := by omega
    -- 4 * fg(k, t) = 2*(2k)(2k-1) + 2*(t-2k+1)*(t-2k)
    -- Difference from t^2 is (4k - t - 1)^2 - 1 + ... check mod 4 via zify!
    suffices h4ge : t * t ≤ 4 * ((2 * k) * (2 * k - 1) / 2 + (t - 2 * k + 1) * (t - 2 * k) / 2) + 3 by omega
    zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ t by omega] at h1 h2 ⊢
    nlinarith [sq_nonneg (4 * (k : ℤ) - (t : ℤ) - 1)]
  · exact le_rfl

lemma fg_ge_brandt (k t : ℕ) (hk : 2 ≤ k) (ht : 2 * k + 1 ≤ t) :
    (t - 1) * (t - 1) / 4 + 1 ≤ fg k t := by
  have hbip : t * t / 4 ≤ fg k t := fg_ge_bip k t hk ht
  suffices h : (t - 1) * (t - 1) / 4 + 1 ≤ t * t / 4 by omega
  have h1 : 4 * ((t - 1) * (t - 1) / 4) ≤ (t - 1) * (t - 1) := Nat.mul_div_le _ _
  have h2 : t * t ≤ 4 * (t * t / 4) + 3 := by omega
  have : (t - 1) * (t - 1) + 2 * t = t * t + 1 := by
    zify [show 1 ≤ t by omega]; ring
  omega

lemma fg_ge_kopylov_two (k t : ℕ) (hk : 2 ≤ k) (ht : 2 * k + 1 ≤ t) :
    (2 * k - 1) * (2 * k - 2) / 2 + 2 * (t - (2 * k - 1)) ≤ fg k t := by
  have hkop := two_mul_choose_pair (2 * k - 1)
  have hsub1 : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  rw [hsub1] at hkop
  unfold fg
  rw [if_neg (by omega)]
  split_ifs with h4
  · have h1 := two_mul_choose_pair (2 * k)
    have h2 := two_mul_choose_pair (t - 2 * k + 1)
    have hsub2 : t - 2 * k + 1 - 1 = t - 2 * k := by omega
    rw [hsub2] at h2
    zify [show 1 ≤ 2 * k by omega, show 2 ≤ 2 * k by omega, show 2 * k ≤ t by omega,
          show 2 * k - 1 ≤ t by omega] at hkop h1 h2 ⊢
    -- 2*(fg - kop2) = (2k - 1)*2 + (j+1)*(j-4) >= 4k - 2 - 6 = 4k - 8 >= 0 for k >= 2 (j=t-2k >= 1)
    have hj : ((t : ℤ) - 2 * (k : ℤ) - 1) * ((t : ℤ) - 2 * (k : ℤ) - 2) ≥ 0 := by
      have : (t : ℤ) - 2 * (k : ℤ) = 1 ∨ (t : ℤ) - 2 * (k : ℤ) ≥ 2 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith
  · have h4ge : t * t ≤ 4 * (t * t / 4) + 3 := by omega
    zify [show 1 ≤ 2 * k by omega, show 2 ≤ 2 * k by omega, show 2 * k - 1 ≤ t by omega] at hkop h4ge ⊢
    have hsq : ((t : ℤ) - 4 * (k : ℤ)) * ((t : ℤ) - 4 * (k : ℤ)) ≥ 0 := mul_self_nonneg _
    have hk2 : ((k : ℤ) - 2) * ((k : ℤ) - 2) ≥ 0 := mul_self_nonneg _
    nlinarith

lemma fg_ge_kopylov_k (k t : ℕ) (hk : 2 ≤ k) (ht : 2 * k + 1 ≤ t) :
    k * t - k * (k + 1) / 2 ≤ fg k t := by
  have hkpair := two_mul_choose_pair (k + 1)
  have hsubk : k + 1 - 1 = k := by omega
  rw [hsubk, Nat.mul_comm (k + 1) k] at hkpair
  unfold fg
  rw [if_neg (by omega)]
  split_ifs with h4
  · have h1 := two_mul_choose_pair (2 * k)
    have h2 := two_mul_choose_pair (t - 2 * k + 1)
    have hsub2 : t - 2 * k + 1 - 1 = t - 2 * k := by omega
    rw [hsub2] at h2
    -- 2*(fg - (k*t - k*(k+1)/2)) = (3k - t)*(3k - t - 1) >= 0 for ALL integers 3k - t!
    have hprod : (3 * (k : ℤ) - (t : ℤ)) * (3 * (k : ℤ) - (t : ℤ) - 1) ≥ 0 := by
      rcases le_or_gt (t : ℤ) (3 * (k : ℤ) - 1) with h | h
      · nlinarith
      · have : (t : ℤ) = 3 * (k : ℤ) ∨ 3 * (k : ℤ) + 1 ≤ (t : ℤ) := by omega
        rcases this with h' | h' <;> nlinarith
    have hkle : k * (k + 1) / 2 ≤ k * t := by
      have : k * (k + 1) ≤ 2 * (k * t) := by nlinarith
      omega
    zify [hkle, show 1 ≤ 2 * k by omega, show 2 * k ≤ t by omega] at hkpair h1 h2 ⊢
    nlinarith
  · have h4ge : t * t ≤ 4 * (t * t / 4) + 3 := by omega
    have hkle : k * (k + 1) / 2 ≤ k * t := by
      have : k * (k + 1) ≤ 2 * (k * t) := by nlinarith
      omega
    zify [hkle] at hkpair h4ge ⊢
    have hsq : ((t : ℤ) - 4 * (k : ℤ)) * ((t : ℤ) - 4 * (k : ℤ)) ≥ 0 := mul_self_nonneg _
    nlinarith

lemma fg_mono (k : ℕ) (hk : 2 ≤ k) {a b : ℕ} (hab : a ≤ b) : fg k a ≤ fg k b := by
  suffices hstep : ∀ n, fg k n ≤ fg k (n + 1) by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep _)
  intro n
  unfold fg
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Nat.div_le_div_right (by
      have : n * (n - 1) ≤ (n + 1) * n := by
        calc n * (n - 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
          _ = (n + 1) * n := Nat.mul_comm _ _
      exact this)
  · -- n = 2*k, n + 1 = 2*k + 1 < 4*k
    have hn : n = 2 * k := by omega
    subst hn
    have : (2 * k + 1 - 2 * k + 1) * (2 * k + 1 - 2 * k) / 2 = 1 := by
      have h1 : 2 * k + 1 - 2 * k = 1 := by omega
      rw [h1]
    omega
  · omega
  · omega
  · have h1 := two_mul_choose_pair (n - 2 * k + 1)
    have h2 := two_mul_choose_pair (n + 1 - 2 * k + 1)
    have s1 : n - 2 * k + 1 - 1 = n - 2 * k := by omega
    have s2 : n + 1 - 2 * k + 1 - 1 = n + 1 - 2 * k := by omega
    rw [s1] at h1; rw [s2] at h2
    zify [show 2 * k ≤ n by omega, show 2 * k ≤ n + 1 by omega] at h1 h2 ⊢
    nlinarith
  · -- n = 4*k - 1, n + 1 = 4*k
    have hn : n = 4 * k - 1 := by omega
    subst hn
    have h1 := two_mul_choose_pair (2 * k)
    have s1 : 4 * k - 1 - 2 * k + 1 = 2 * k := by omega
    have s2 : 4 * k - 1 - 2 * k = 2 * k - 1 := by omega
    rw [s1, s2]
    have h4 : (4 * k - 1 + 1) * (4 * k - 1 + 1) / 4 = 4 * k * k := by
      rw [show 4 * k - 1 + 1 = 4 * k by omega, show 4 * k * (4 * k) = 4 * (4 * k * k) by ring,
          Nat.mul_div_right _ (by omega)]
    rw [h4]
    zify [show 1 ≤ 2 * k by omega] at h1 ⊢
    nlinarith
  · omega
  · omega
  · exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

/-- Superadditivity at a cut vertex: `fg k i + fg k j ≤ fg k (i + j - 1)` for all `i, j ≥ 2`. -/
lemma fg_superadd_cut (k : ℕ) (hk : 2 ≤ k) {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    fg k i + fg k j ≤ fg k (i + j - 1) := by
  -- Helper: exact quadratic upper bound `4 * fg k t`:
  -- Case 1: t ≤ 2k: 4 * fg = 2*t*(t-1)
  -- Case 2: 2k < t < 4k: 4 * fg = 2*(2k)(2k-1) + 2*(t-2k+1)*(t-2k) ≤ t^2 + (2k-1)*(2k-2)...
  -- Even simpler: compare `fg k a` with a piecewise bound, WLOG i ≤ j!
  suffices hsym : ∀ a b : ℕ, 2 ≤ a → a ≤ b → fg k a + fg k b ≤ fg k (a + b - 1) by
    rcases le_total i j with h | h
    · exact hsym i j hi h
    · rw [Nat.add_comm (fg k i), Nat.add_comm i j]; exact hsym j i hj h
  intro a b ha hab
  -- Case split on the regimes of `a` and `b` relative to `2*k` and `4*k`.
  by_cases ha2 : a ≤ 2 * k
  · by_cases hb2 : b ≤ 2 * k
    · -- Both `a, b ≤ 2k`.
      have hfa := two_mul_choose_pair a
      have hfb := two_mul_choose_pair b
      unfold fg
      rw [if_pos ha2, if_pos hb2]
      split_ifs with hs2 hs4
      · have hfs := two_mul_choose_pair (a + b - 1)
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ a + b by omega,
              show 1 ≤ a + b - 1 by omega] at hfa hfb hfs ⊢
        nlinarith
      · have h1 := two_mul_choose_pair (2 * k)
        have h2 := two_mul_choose_pair (a + b - 1 - 2 * k + 1)
        have s2 : a + b - 1 - 2 * k + 1 - 1 = a + b - 1 - 2 * k := by omega
        rw [s2] at h2
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ a + b by omega,
              show 1 ≤ 2 * k by omega, show 2 * k ≤ a + b - 1 by omega] at hfa hfb h1 h2 ⊢
        -- 2*(fg(a+b-1) - fg(a) - fg(b)) = 2*(2k - a)*(2k - b) >= 0!
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) - (a : ℤ) by omega)
                              (show (0 : ℤ) ≤ 2 * (k : ℤ) - (b : ℤ) by omega)]
      · omega
    · -- `a ≤ 2k < b`.
      have hfa := two_mul_choose_pair a
      by_cases hb4 : b < 4 * k
      · -- `a ≤ 2k`, `2k < b < 4k`.
        have h1 := two_mul_choose_pair (2 * k)
        have hb' := two_mul_choose_pair (b - 2 * k + 1)
        have sb : b - 2 * k + 1 - 1 = b - 2 * k := by omega
        rw [sb] at hb'
        unfold fg
        rw [if_pos ha2, if_neg hb2, if_pos hb4, if_neg (by omega)]
        split_ifs with hs4
        · have hs' := two_mul_choose_pair (a + b - 1 - 2 * k + 1)
          have ss : a + b - 1 - 2 * k + 1 - 1 = a + b - 1 - 2 * k := by omega
          rw [ss] at hs'
          zify [show 1 ≤ a by omega, show 1 ≤ a + b by omega, show 1 ≤ 2 * k by omega,
                show 2 * k ≤ b by omega, show 2 * k ≤ a + b - 1 by omega] at hfa h1 hb' hs' ⊢
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 1 by omega)
                                (show (0 : ℤ) ≤ (b : ℤ) - 2 * (k : ℤ) by omega)]
        · have h4s : (a + b - 1) * (a + b - 1) ≤ 4 * ((a + b - 1) * (a + b - 1) / 4) + 3 := by omega
          zify [show 1 ≤ a by omega, show 1 ≤ 2 * k by omega, show 2 * k ≤ b by omega,
                show 1 ≤ a + b by omega] at hfa h1 hb' h4s ⊢
          -- Compare 4*(fg(a) + fg(b)) vs (a+b-1)^2 - 3:
          -- Difference = (a+b-1)^2 - 2a(a-1) - 2(2k)(2k-1) - 2(b-2k+1)(b-2k)
          -- = -(a - 2k)^2 - (b - 4k + 1)^2 + 2*(2k - a)*(4k - 1 - b) ... wait: let's expand!
          -- Better: fg(a) + fg(b) <= fg(a) + fg(b) where a + b - 1 >= 4k!
          -- Note: (a+b-1)^2 - 2a(a-1) - 4k(2k-1) - 2(b-2k+1)(b-2k)
          --   = (2k - a)*(a + 2b - 6k + 2) + (a - 2)*(4k - b) ... check sign directly!
          -- Wait: rewrite in u = 2k - a >= 0, v = 4k - 1 - b >= 0 (with u + v <= 2k - 2 since a+b-1 >= 4k):
          -- a = 2k - u, b = 4k - 1 - v, a + b - 1 = 6k - 2 - u - v.
          -- (6k-2-u-v)^2 - 2(2k-u)(2k-u-1) - 4k(2k-1) - 2(2k-v)(2k-1-v)
          -- = 36k^2 - 24k + 4 - 12k(u+v) + 4(u+v) + (u+v)^2
          --   - [8k^2 - 4k - 8ku + 2u + 2u^2] - [8k^2 - 4k] - [8k^2 - 4k - 8kv + 2v + 2v^2]
          -- = 12k^2 - 12k + 4 - 4k(u+v) + 2(u+v) - u^2 - v^2 + 2uv
          -- Since u + v <= 2k - 2:
          -- 12k^2 - 12k + 4 - 4k(u+v) + 2(u+v) - (u-v)^2 >= 12k^2 - 12k + 4 - 4k(2k-2) + 2(u+v) - (2k-2)^2
          -- WAIT! At u=0, v=2k-2 (a=2k, b=2k+1): (u-v)^2 = (2k-2)^2 = 4k^2-8k+4!
          -- Let's plug in u=0, v=2k-2:
          -- 12k^2 - 12k + 4 - 8k^2 + 8k + 4k - 4 - (4k^2 - 8k + 4) = 8k - 4 >= 12 > 3!
          -- Because (u - v)^2 <= (u + v)^2 <= (2k - 2)*(u + v)!
          have huv1 : 0 ≤ (2 * (k : ℤ) - (a : ℤ)) := by omega
          have huv2 : 0 ≤ (4 * (k : ℤ) - 1 - (b : ℤ)) := by omega
          have hsum_le : (2 * (k : ℤ) - (a : ℤ)) + (4 * (k : ℤ) - 1 - (b : ℤ)) ≤ 2 * (k : ℤ) - 2 := by omega
          have hdiff_sq : ((2 * (k : ℤ) - (a : ℤ)) - (4 * (k : ℤ) - 1 - (b : ℤ))) ^ 2 ≤
              ((2 * (k : ℤ) - (a : ℤ)) + (4 * (k : ℤ) - 1 - (b : ℤ))) ^ 2 := by nlinarith
          have hlin : ((2 * (k : ℤ) - (a : ℤ)) + (4 * (k : ℤ) - 1 - (b : ℤ))) ^ 2 ≤
              (2 * (k : ℤ) - 2) * ((2 * (k : ℤ) - (a : ℤ)) + (4 * (k : ℤ) - 1 - (b : ℤ))) := by nlinarith
          nlinarith
      · -- `a ≤ 2k`, `4k ≤ b`.
        have h4b : 4 * (b * b / 4) ≤ b * b := Nat.mul_div_le _ _
        have h4s : (a + b - 1) * (a + b - 1) ≤ 4 * ((a + b - 1) * (a + b - 1) / 4) + 3 := by omega
        unfold fg
        rw [if_pos ha2, if_neg hb2, if_neg hb4, if_neg (by omega), if_neg (by omega)]
        zify [show 1 ≤ a by omega, show 1 ≤ a + b by omega] at hfa h4b h4s ⊢
        -- (a+b-1)^2 - b^2 - 2a(a-1) = 2b(a-1) - a^2 + 1 = (a-1)*(2b - a - 1) >= 1*(8k - 2k - 1) = 6k - 1 >= 11 > 3!
        have h1 : ((a : ℤ) - 1) * (2 * (b : ℤ) - (a : ℤ) - 1) ≥ 2 * (b : ℤ) - (a : ℤ) - 1 := by
          nlinarith
        nlinarith
  · -- `2k < a ≤ b`. Notice `a + b - 1 ≥ 4k + 1 ≥ 4k` ALWAYS!
    have h4s : (a + b - 1) * (a + b - 1) ≤ 4 * ((a + b - 1) * (a + b - 1) / 4) + 3 := by omega
    -- Also for EVERY `t ≥ 2k + 1`, we have `4 * fg k t ≤ 4 * fg k t`... wait:
    -- Even better: for `2k < t < 4k`, `fg k t ≤ (2k)*(2k-1)/2 + (t-2k+1)*(t-2k)/2`, and
    -- for `t ≥ 4k`, `fg k t = t^2 / 4`!
    -- Wait: check if `4 * fg k t ≤ 2 * (2k)*(2k-1) + 2*(t-2k+1)*(t-2k)` vs `t^2`!
    -- Notice at `t = 2k + 1`, `fg(2k+1) = k(2k-1) + 1`, `4*fg(2k+1) = 8k^2 - 4k + 4`, whereas `(2k+1)^2 = 4k^2 + 4k + 1`!
    -- So we handle the 3 subcases of `(a < 4k, b < 4k)`:
    unfold fg
    rw [if_neg ha2, if_neg (by omega : ¬ b ≤ 2 * k),
        if_neg (by omega : ¬ a + b - 1 ≤ 2 * k), if_neg (by omega : ¬ a + b - 1 < 4 * k)]
    split_ifs with ha4 hb4 hb4'
    · -- `2k < a ≤ b < 4k`.
      -- Notice `fg(a) ≤ (2k)^2/2 + ...`; write `u = a - 2k ∈ [1, 2k-1]`, `v = b - 2k ∈ [1, 2k-1]`.
      -- `a + b - 1 = 4k - 1 + u + v`.
      -- `(4k - 1 + u + v)^2 - 4 * fg(a) - 4 * fg(b)`
      -- `= (4k - 1 + u + v)^2 - 4k(2k-1) - 2u(u+1) - 4k(2k-1) - 2v(v+1)`
      -- `= 16k^2 - 8k + 1 + 8k(u+v) - 2(u+v) + (u+v)^2 - 16k^2 + 8k - 2u^2 - 2u - 2v^2 - 2v`
      -- `= 1 + (8k - 4)*(u + v) - u^2 - v^2 + 2uv`
      -- `= 1 + (8k - 4)*(u + v) - (u - v)^2`.
      -- Since `|u - v| ≤ u + v ≤ 4k - 2`, `(u - v)^2 ≤ (2k - 2)*(u + v)` (actually `|u - v| ≤ 2k - 2`,
      -- so `(u - v)^2 ≤ (2k - 2) * (u + v)`!). Thus `≥ 1 + (6k - 2)*(u + v) ≥ 1 + 12k - 4 ≥ 21 > 3`!!
      have h1 := two_mul_choose_pair (2 * k)
      have ha' := two_mul_choose_pair (a - 2 * k + 1)
      have hb' := two_mul_choose_pair (b - 2 * k + 1)
      have sa : a - 2 * k + 1 - 1 = a - 2 * k := by omega
      have sb : b - 2 * k + 1 - 1 = b - 2 * k := by omega
      rw [sa] at ha'; rw [sb] at hb'
      zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ a by omega, show 2 * k ≤ b by omega,
            show 1 ≤ a + b by omega] at h1 ha' hb' h4s ⊢
      have hdiff : ((b : ℤ) - (a : ℤ)) ^ 2 ≤ (2 * (k : ℤ) - 2) * (((a : ℤ) - 2 * (k : ℤ)) + ((b : ℤ) - 2 * (k : ℤ))) := by
        have hle1 : (b : ℤ) - (a : ℤ) ≤ 2 * (k : ℤ) - 2 := by omega
        have hle2 : (b : ℤ) - (a : ℤ) ≤ ((a : ℤ) - 2 * (k : ℤ)) + ((b : ℤ) - 2 * (k : ℤ)) := by omega
        nlinarith
      nlinarith
    · -- `2k < a < 4k ≤ b`.
      -- Write `u = a - 2k ∈ [1, 2k-1]`.
      -- `(a + b - 1)^2 - b^2 - 4*fg(a) = (a - 1)*(2b + a - 1) - 4k(2k-1) - 2u(u+1)`.
      -- Since `b ≥ 4k`: `2b + a - 1 ≥ 10k + u - 1`, `a - 1 = 2k + u - 1`.
      -- Product `≥ (2k + u - 1)(10k + u - 1) - 8k^2 + 4k - 2u^2 - 2u`
      -- `= 12k^2 - 8k + 1 + 12ku - 4u - u^2 = 12k^2 - 8k + 1 + u*(12k - 4 - u) ≥ 12k^2 - 8k + 1 + 10k - 3 > 3`!
      have h1 := two_mul_choose_pair (2 * k)
      have ha' := two_mul_choose_pair (a - 2 * k + 1)
      have sa : a - 2 * k + 1 - 1 = a - 2 * k := by omega
      rw [sa] at ha'
      have h4b : 4 * (b * b / 4) ≤ b * b := Nat.mul_div_le _ _
      zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ a by omega, show 1 ≤ a + b by omega] at h1 ha' h4b h4s ⊢
      have hcross : ((a : ℤ) - 1) * (2 * (b : ℤ) + (a : ℤ) - 1) ≥
          ((a : ℤ) - 1) * (8 * (k : ℤ) + (a : ℤ) - 1) := by nlinarith
      have hu : ((a : ℤ) - 2 * (k : ℤ)) * (12 * (k : ℤ) - 4 - ((a : ℤ) - 2 * (k : ℤ))) ≥ 0 := by nlinarith
      nlinarith
    · omega
    · -- `4k ≤ a ≤ b`.
      -- `(a + b - 1)^2 - a^2 - b^2 = 2ab - 2a - 2b + 1 = 2(a - 1)(b - 1) - 1 ≥ 2*7*7 - 1 = 97 > 3`!
      have h4a : 4 * (a * a / 4) ≤ a * a := Nat.mul_div_le _ _
      have h4b : 4 * (b * b / 4) ≤ b * b := Nat.mul_div_le _ _
      zify [show 1 ≤ a + b by omega] at h4a h4b h4s ⊢
      nlinarith

lemma fg_superadd_disj (k : ℕ) (hk : 2 ≤ k) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    fg k i + fg k j ≤ fg k (i + j) := by
  by_cases hi1 : i = 1
  · subst hi1
    have h0 : fg k 1 = 0 := by unfold fg; rw [if_pos (by omega)]
    rw [h0, zero_add]; exact fg_mono k hk (by omega)
  · by_cases hj1 : j = 1
    · subst hj1
      have h0 : fg k 1 = 0 := by unfold fg; rw [if_pos (by omega)]
      rw [h0, add_zero]; exact fg_mono k hk (by omega)
    · exact (fg_superadd_cut k hk (by omega) (by omega)).trans (fg_mono k hk (by omega))

/-! ## 2. General-`k` Cycle Closure from Paths -/

/-- Close a `(2k - 1)`-edge path in `S` with an external vertex `w ∉ S` into `C_{2k+1}`. -/
lemma cycle_of_ext1_path {V : Type} {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph V} {S : Finset V}
    {w u v : V} (hw : w ∉ S) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hp : HasSimplePathIn G S (2 * k - 1) u v) :
    cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨f, hinj, hmem, h0, hlast, hadj⟩ := hp
  let g : Fin (2 * k + 1) → V := fun i =>
    if h : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
  apply copyCycle (by omega : 3 ≤ 2 * k + 1) g
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · have hst : (step i).val = 1 := by
        change (i.val + 1) % (2 * k + 1) = 1; rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hne1 : ¬ ((step i).val = 0) := by omega
      simp only [g, hi0, hne1, ↓reduceDIte]
      have : (⟨(step i).val - 1, by omega⟩ : Fin (2 * k - 1 + 1)) = 0 := Fin.ext (by dsimp; omega)
      rw [this, h0]; exact hwu
    · by_cases hiL : i.val = 2 * k
      · have hst : (step i).val = 0 := by
          change (i.val + 1) % (2 * k + 1) = 0; rw [hiL, Nat.mod_self]
        simp only [g, hi0, hst, ↓reduceDIte]
        have : (⟨i.val - 1, by omega⟩ : Fin (2 * k - 1 + 1)) = ⟨2 * k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, hlast]; exact hwv.symm
      · have hst : (step i).val = i.val + 1 := by
          change (i.val + 1) % (2 * k + 1) = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
        have hne1 : ¬ ((step i).val = 0) := by omega
        simp only [g, hi0, hne1, ↓reduceDIte]
        have h2 : (⟨(step i).val - 1, by omega⟩ : Fin (2 * k - 1 + 1)) =
            ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2]; exact hadj ⟨i.val - 1, by omega⟩

/-- Close a `(2k - 2)`-edge path in `S` with two adjacent external vertices `x, y ∉ S` into `C_{2k+1}`. -/
lemma cycle_of_ext2_path {V : Type} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph V}
    {S : Finset V} {x y u v : V} (hx : x ∉ S) (hy : y ∉ S) (hxy : G.Adj x y)
    (hxu : G.Adj x u) (hyv : G.Adj y v) (hp : HasSimplePathIn G S (2 * k - 2) u v) :
    cycleGraph (2 * k + 1) ⊑ G := by
  have hp' : HasSimplePathIn G (insert x S) (2 * k - 1) x v := by
    have h1 := hasSimplePathIn_cons hx hxu hp
    have heq : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rwa [heq] at h1
  exact cycle_of_ext1_path hk (by simp [hy, hxy.ne.symm]) hxy.symm hyv hp'

/-! ## 3. General-`k` Path-Preserving Expansion (Lemma 9) -/

theorem expand_core_separation {V : Type} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph V}
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 2 * k - 2)
    (hc : CorePaths k G P Q L) {w : V} (hwP : w ∉ P) (hwQ : w ∉ Q)
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) :
    ¬ (G.Adj w p ∧ G.Adj w q) := by
  rintro ⟨hwp, hwq⟩
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  exact hno (cycle_of_ext1_path hk (by simp [hwP, hwQ]) hwp hwq
    (hc.opp (2 * k - 1) (by omega) le_rfl hodd p hp q hq))

theorem expand_core_indep {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 2 * k - 2)
    (hc : CorePaths k G P Q L) :
    let X := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ deg G P v)
    let Y := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ deg G Q v)
    Disjoint (P ∪ Y) (Q ∪ X) ∧ Ind G (P ∪ Y) ∧ Ind G (Q ∪ X) := by
  intro X Y
  have hev : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  have hXind : Ind G X := by
    intro x₁ hx₁ x₂ hx₂ h12
    have hx₁m := (mem_filter.mp hx₁).2; have hx₂m := (mem_filter.mp hx₂).2
    obtain ⟨p₁, hp₁f⟩ := card_pos.mp (by unfold deg at hx₁m; omega : 0 < (P.filter (G.Adj x₁)).card)
    have hp₁ := (mem_filter.mp hp₁f).1; have hxp₁ := (mem_filter.mp hp₁f).2
    have h2ne : ((P.filter (G.Adj x₂)).erase p₁).Nonempty := by
      apply card_pos.mp
      by_cases hm : p₁ ∈ P.filter (G.Adj x₂)
      · rw [card_erase_of_mem hm]; unfold deg at hx₂m; omega
      · rw [erase_eq_of_notMem hm]; unfold deg at hx₂m; omega
    obtain ⟨p₂, hp₂e⟩ := h2ne
    have hp₂ne : p₂ ≠ p₁ := (mem_erase.mp hp₂e).1
    have hp₂f := mem_of_mem_erase hp₂e
    exact hno (cycle_of_ext2_path hk
      (by rw [mem_union]; push Not; exact ⟨hx₁m.1, hx₁m.2.1⟩)
      (by rw [mem_union]; push Not; exact ⟨hx₂m.1, hx₂m.2.1⟩)
      h12 hxp₁ (mem_filter.mp hp₂f).2
      (hc.sameP (2 * k - 2) hL le_rfl hev p₁ hp₁ p₂ (mem_filter.mp hp₂f).1 hp₂ne.symm))
  have hYind : Ind G Y := by
    intro y₁ hy₁ y₂ hy₂ h12
    have hy₁m := (mem_filter.mp hy₁).2; have hy₂m := (mem_filter.mp hy₂).2
    obtain ⟨q₁, hq₁f⟩ := card_pos.mp (by unfold deg at hy₁m; omega : 0 < (Q.filter (G.Adj y₁)).card)
    have hq₁ := (mem_filter.mp hq₁f).1; have hyq₁ := (mem_filter.mp hq₁f).2
    have h2ne : ((Q.filter (G.Adj y₂)).erase q₁).Nonempty := by
      apply card_pos.mp
      by_cases hm : q₁ ∈ Q.filter (G.Adj y₂)
      · rw [card_erase_of_mem hm]; unfold deg at hy₂m; omega
      · rw [erase_eq_of_notMem hm]; unfold deg at hy₂m; omega
    obtain ⟨q₂, hq₂e⟩ := h2ne
    have hq₂ne : q₂ ≠ q₁ := (mem_erase.mp hq₂e).1
    have hq₂f := mem_of_mem_erase hq₂e
    exact hno (cycle_of_ext2_path hk
      (by rw [mem_union]; push Not; exact ⟨hy₁m.1, hy₁m.2.1⟩)
      (by rw [mem_union]; push Not; exact ⟨hy₂m.1, hy₂m.2.1⟩)
      h12 hyq₁ (mem_filter.mp hq₂f).2
      (hc.sameQ (2 * k - 2) hL le_rfl hev q₁ hq₁ q₂ (mem_filter.mp hq₂f).1 hq₂ne.symm))
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases mem_union.mp hv1 with hvP | hvY
    · rcases mem_union.mp hv2 with hvQ | hvX
      · exact disjoint_left.mp hc.disj hvP hvQ
      · exact (mem_filter.mp hvX).2.1 hvP
    · rcases mem_union.mp hv2 with hvQ | hvX
      · exact (mem_filter.mp hvY).2.2.1 hvQ
      · have hYm := (mem_filter.mp hvY).2; have hXm := (mem_filter.mp hvX).2
        obtain ⟨p, hp⟩ := card_pos.mp (by unfold deg at hXm; omega : 0 < (P.filter (G.Adj v)).card)
        obtain ⟨q, hq⟩ := card_pos.mp (by unfold deg at hYm; omega : 0 < (Q.filter (G.Adj v)).card)
        exact expand_core_separation hk hno hL hc hYm.1 hYm.2.1
          (mem_filter.mp hp).1 (mem_filter.mp hq).1 ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  · intro u hu v hv huv
    rcases mem_union.mp hu with huP | huY <;> rcases mem_union.mp hv with hvP | hvY
    · exact hc.indP u huP v hvP huv
    · have hYm := (mem_filter.mp hvY).2
      obtain ⟨q, hq⟩ := card_pos.mp (by unfold deg at hYm; omega : 0 < (Q.filter (G.Adj v)).card)
      exact expand_core_separation hk hno hL hc hYm.1 hYm.2.1 huP (mem_filter.mp hq).1
        ⟨huv.symm, (mem_filter.mp hq).2⟩
    · have hYm := (mem_filter.mp huY).2
      obtain ⟨q, hq⟩ := card_pos.mp (by unfold deg at hYm; omega : 0 < (Q.filter (G.Adj u)).card)
      exact expand_core_separation hk hno hL hc hYm.1 hYm.2.1 hvP (mem_filter.mp hq).1
        ⟨huv, (mem_filter.mp hq).2⟩
    · exact hYind u huY v hvY huv
  · intro u hu v hv huv
    rcases mem_union.mp hu with huQ | huX <;> rcases mem_union.mp hv with hvQ | hvX
    · exact hc.indQ u huQ v hvQ huv
    · have hXm := (mem_filter.mp hvX).2
      obtain ⟨p, hp⟩ := card_pos.mp (by unfold deg at hXm; omega : 0 < (P.filter (G.Adj v)).card)
      exact expand_core_separation hk hno hL hc hXm.1 hXm.2.1 (mem_filter.mp hp).1 huQ
        ⟨(mem_filter.mp hp).2, huv.symm⟩
    · have hXm := (mem_filter.mp huX).2
      obtain ⟨p, hp⟩ := card_pos.mp (by unfold deg at hXm; omega : 0 < (P.filter (G.Adj u)).card)
      exact expand_core_separation hk hno hL hc hXm.1 hXm.2.1 (mem_filter.mp hp).1 hvQ
        ⟨(mem_filter.mp hp).2, huv⟩
    · exact hXind u huX v hvX huv

theorem expand_core_preserve_paths {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 2 * k - 4)
    (hc : CorePaths k G P Q L) :
    let X := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ deg G P v)
    let Y := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ deg G Q v)
    CorePaths k G (P ∪ Y) (Q ∪ X) (L + 2) := by
  intro X Y
  obtain ⟨hdisj', hindP', hindQ'⟩ := expand_core_indep hk hno (by omega) hc
  have hsubPQ : P ∪ Q ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
    intro v hv; rcases mem_union.mp hv with h | h <;> simp [h]
  have hpick_ne : ∀ (S : Finset V) (x w : V), 2 ≤ deg G S x →
      ∃ s ∈ S, s ≠ w ∧ G.Adj x s := by
    intro S x w h2
    have hne : ((S.filter (G.Adj x)).erase w).Nonempty := by
      apply card_pos.mp
      by_cases hm : w ∈ S.filter (G.Adj x)
      · rw [card_erase_of_mem hm]; unfold deg at h2; omega
      · rw [erase_eq_of_notMem hm]; unfold deg at h2; omega
    obtain ⟨s, hse⟩ := hne
    exact ⟨s, (mem_filter.mp (mem_of_mem_erase hse)).1,
      (mem_erase.mp hse).1, (mem_filter.mp (mem_of_mem_erase hse)).2⟩
  have hboth_ext : ∀ {x y a b : V} {len : ℕ}, 2 ≤ len →
      x ≠ y → x ∉ P ∪ Q → y ∉ P ∪ Q → G.Adj x a → G.Adj y b →
      HasSimplePathIn G (P ∪ Q) (len - 2) a b →
      x ∈ (P ∪ Y) ∪ (Q ∪ X) → y ∈ (P ∪ Y) ∪ (Q ∪ X) →
      HasSimplePathIn G ((P ∪ Y) ∪ (Q ∪ X)) len x y := by
    intro x y a b len hlen hxy hxPQ hyPQ hxa hyb hp hxU hyU
    have h1 := hasSimplePathIn_cons hxPQ hxa hp
    have h2 := hasSimplePathIn_cons (by simp [hxy.symm, hyPQ]) hyb (hasSimplePathIn_symm h1)
    have hsub : insert y (insert x (P ∪ Q)) ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz1
      · exact hyU
      · rcases mem_insert.mp hz1 with rfl | hz2; exact hxU; exact hsubPQ hz2
    have heq : len - 2 + 1 + 1 = len := by omega
    rw [heq] at h2
    exact hasSimplePathIn_symm (hasSimplePathIn_mono hsub h2)
  have hone_ext : ∀ {x a v : V} {len : ℕ}, 1 ≤ len →
      x ∉ P ∪ Q → G.Adj x a → HasSimplePathIn G (P ∪ Q) (len - 1) a v →
      x ∈ (P ∪ Y) ∪ (Q ∪ X) → HasSimplePathIn G ((P ∪ Y) ∪ (Q ∪ X)) len x v := by
    intro x a v len hlen hxPQ hxa hp hxU
    have h1 := hasSimplePathIn_cons hxPQ hxa hp
    have hsub : insert x (P ∪ Q) ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz1; exact hxU; exact hsubPQ hz1
    have heq : len - 1 + 1 = len := by omega
    rw [heq] at h1
    exact hasSimplePathIn_mono hsub h1
  refine ⟨hdisj', hindP', hindQ', ?_, ?_, ?_⟩
  · intro len h1 h2 hev u hu v hv huv
    have hodd1 : Odd (len - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (len - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases mem_union.mp hu with huP | huY <;> rcases mem_union.mp hv with hvP | hvY
    · exact hasSimplePathIn_mono hsubPQ (hc.sameP len (by omega) h2 hev u huP v hvP huv)
    · have hYm := (mem_filter.mp hvY).2
      obtain ⟨q, hqQ, _, hvq⟩ := hpick_ne Q v u hYm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) hvq
        (hasSimplePathIn_symm (hc.opp (len - 1) (by omega) (by omega) hodd1 u huP q hqQ)) (by simp [hvY]))
    · have hYm := (mem_filter.mp huY).2
      obtain ⟨q, hqQ, _, huq⟩ := hpick_ne Q u v hYm.2.2
      exact hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) huq
        (hasSimplePathIn_symm (hc.opp (len - 1) (by omega) (by omega) hodd1 v hvP q hqQ)) (by simp [huY])
    · have huYm := (mem_filter.mp huY).2; have hvYm := (mem_filter.mp hvY).2
      obtain ⟨q₁, hq₁Q, _, huq₁⟩ := hpick_ne Q u u huYm.2.2
      obtain ⟨q₂, hq₂Q, hq₂ne, hvq₂⟩ := hpick_ne Q v q₁ hvYm.2.2
      exact hboth_ext (by omega) huv (by simp [huYm.1, huYm.2.1]) (by simp [hvYm.1, hvYm.2.1])
        huq₁ hvq₂ (hc.sameQ (len - 2) (by omega) (by omega) heven2 q₁ hq₁Q q₂ hq₂Q hq₂ne.symm)
        (by simp [huY]) (by simp [hvY])
  · intro len h1 h2 hev u hu v hv huv
    have hodd1 : Odd (len - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (len - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases mem_union.mp hu with huQ | huX <;> rcases mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.sameQ len (by omega) h2 hev u huQ v hvQ huv)
    · have hXm := (mem_filter.mp hvX).2
      obtain ⟨p, hpP, _, hvp⟩ := hpick_ne P v u hXm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hvp
        (hc.opp (len - 1) (by omega) (by omega) hodd1 p hpP u huQ) (by simp [hvX]))
    · have hXm := (mem_filter.mp huX).2
      obtain ⟨p, hpP, _, hup⟩ := hpick_ne P u v hXm.2.2
      exact hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hup
        (hc.opp (len - 1) (by omega) (by omega) hodd1 p hpP v hvQ) (by simp [huX])
    · have huXm := (mem_filter.mp huX).2; have hvXm := (mem_filter.mp hvX).2
      obtain ⟨p₁, hp₁P, _, hup₁⟩ := hpick_ne P u u huXm.2.2
      obtain ⟨p₂, hp₂P, hp₂ne, hvp₂⟩ := hpick_ne P v p₁ hvXm.2.2
      exact hboth_ext (by omega) huv (by simp [huXm.1, huXm.2.1]) (by simp [hvXm.1, hvXm.2.1])
        hup₁ hvp₂ (hc.sameP (len - 2) (by omega) (by omega) heven2 p₁ hp₁P p₂ hp₂P hp₂ne.symm)
        (by simp [huX]) (by simp [hvX])
  · intro len h1 h2 hodd u hu v hv
    have heven1 : Even (len - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hodd2 : Odd (len - 2) := by rcases hodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have huv : u ≠ v := fun h => disjoint_left.mp hdisj' hu (h ▸ hv)
    rcases mem_union.mp hu with huP | huY <;> rcases mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.opp len (by omega) h2 hodd u huP v hvQ)
    · have hXm := (mem_filter.mp hvX).2
      obtain ⟨p, hpP, hpne, hvp⟩ := hpick_ne P v u hXm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hvp
        (hc.sameP (len - 1) (by omega) (by omega) heven1 p hpP u huP hpne) (by simp [hvX]))
    · have hYm := (mem_filter.mp huY).2
      obtain ⟨q, hqQ, hqne, huq⟩ := hpick_ne Q u v hYm.2.2
      exact hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) huq
        (hc.sameQ (len - 1) (by omega) (by omega) heven1 q hqQ v hvQ hqne) (by simp [huY])
    · have huYm := (mem_filter.mp huY).2; have hvXm := (mem_filter.mp hvX).2
      obtain ⟨q, hqQ, _, huq⟩ := hpick_ne Q u u huYm.2.2
      obtain ⟨p, hpP, _, hvp⟩ := hpick_ne P v v hvXm.2.2
      exact hboth_ext (by omega) huv (by simp [huYm.1, huYm.2.1]) (by simp [hvXm.1, hvXm.2.1])
        huq hvp (hasSimplePathIn_symm (hc.opp (len - 2) (by omega) (by omega) hodd2 p hpP q hqQ))
        (by simp [huY]) (by simp [hvX])

/-! ## 4. Remainder Lower Bound (`|Z| ≥ 2k + 3`) and Equation (1) -/

private lemma cycle_of_clique_card {V : Type} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} {Z : Finset V} (hZ : 2 * k + 1 ≤ Z.card)
    (hclique : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v) :
    cycleGraph (2 * k + 1) ⊑ G := by
  have heq : Fintype.card {x // x ∈ Z} = Z.card := Fintype.card_coe Z
  let e : Fin Z.card ≃ {x // x ∈ Z} := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin (2 * k + 1) → V := fun i => (e ⟨i.val, by omega⟩).val
  apply copyCycle (by omega : 3 ≤ 2 * k + 1) f
  · intro a b hab
    have := congrArg Fin.val (e.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext this
  · intro i
    apply hclique _ (e _).2 _ (e _).2
    intro h
    have h1 := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at h1
    change i.val = (i.val + 1) % (2 * k + 1) at h1
    by_cases hiL : i.val = 2 * k
    · rw [hiL, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem branchA_r_ge {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin (8 * k + 1))} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (halpha : AlphaBound G Finset.univ (3 * k))
    {P Q : Finset (Fin (8 * k + 1))} {L : ℕ} (hL : L ≤ 2 * k - 2)
    (hc : CorePaths k G P Q L) :
    2 * k + 3 ≤ (Finset.univ \ (P ∪ Q)).card := by
  let Z := Finset.univ \ (P ∪ Q)
  have hP : P.card ≤ 3 * k := halpha P (subset_univ _) hc.indP
  have hQ : Q.card ≤ 3 * k := halpha Q (subset_univ _) hc.indQ
  have hsum : P.card + Q.card + Z.card = 8 * k + 1 := by
    have h1 := card_union_of_disjoint (s := P ∪ Q) (t := Z) disjoint_sdiff
    rw [union_sdiff_of_subset (subset_univ _), card_union_of_disjoint hc.disj] at h1
    simpa using h1.symm
  have halphaZ : ∀ I ⊆ Z, Ind G I → I.card + (2 * k + 1) ≤ Z.card := by
    intro I hIZ hIind
    let IP := I.filter (fun z => ∀ p ∈ P, ¬ G.Adj z p)
    let IQ := I.filter (fun z => ¬ (∀ p ∈ P, ¬ G.Adj z p))
    have hIpart : I.card = IP.card + IQ.card := by
      rw [← card_filter_add_card_filter_not (fun z => ∀ p ∈ P, ¬ G.Adj z p)]
    have hIP_disj : Disjoint P IP := by
      rw [Finset.disjoint_left]; intro v hvP hvIP
      exact (mem_sdiff.mp (hIZ (mem_filter.mp hvIP).1)).2 (mem_union_left _ hvP)
    have hIP_ind : Ind G (P ∪ IP) := by
      intro u hu v hv huv
      rcases mem_union.mp hu with huP | huI <;> rcases mem_union.mp hv with hvP | hvI
      · exact hc.indP u huP v hvP huv
      · exact (mem_filter.mp hvI).2 u huP huv.symm
      · exact (mem_filter.mp huI).2 v hvP huv
      · exact hIind u (mem_filter.mp huI).1 v (mem_filter.mp hvI).1 huv
    have hP_IP : P.card + IP.card ≤ 3 * k := by
      rw [← card_union_of_disjoint hIP_disj]; exact halpha _ (subset_univ _) hIP_ind
    have hIQ_disj : Disjoint Q IQ := by
      rw [Finset.disjoint_left]; intro v hvQ hvIQ
      exact (mem_sdiff.mp (hIZ (mem_filter.mp hvIQ).1)).2 (mem_union_right _ hvQ)
    have hIQ_antiQ : ∀ z ∈ IQ, ∀ q ∈ Q, ¬ G.Adj z q := by
      intro z hz q hq hzq
      have hzZ := hIZ (mem_filter.mp hz).1
      have hnex := (mem_filter.mp hz).2
      push Not at hnex
      obtain ⟨p, hpP, hzp⟩ := hnex
      exact expand_core_separation hk hno hL hc
        (fun h => (mem_sdiff.mp hzZ).2 (mem_union_left _ h))
        (fun h => (mem_sdiff.mp hzZ).2 (mem_union_right _ h))
        hpP hq ⟨hzp, hzq⟩
    have hIQ_ind : Ind G (Q ∪ IQ) := by
      intro u hu v hv huv
      rcases mem_union.mp hu with huQ | huI <;> rcases mem_union.mp hv with hvQ | hvI
      · exact hc.indQ u huQ v hvQ huv
      · exact hIQ_antiQ v hvI u huQ huv.symm
      · exact hIQ_antiQ u huI v hvQ huv
      · exact hIind u (mem_filter.mp huI).1 v (mem_filter.mp hvI).1 huv
    have hQ_IQ : Q.card + IQ.card ≤ 3 * k := by
      rw [← card_union_of_disjoint hIQ_disj]; exact halpha _ (subset_univ _) hIQ_ind
    omega
  change 2 * k + 3 ≤ Z.card
  by_contra hlt
  have hcases : Z.card = 2 * k + 1 ∨ Z.card = 2 * k + 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < Z.card)
    have h1' := halphaZ {z} (singleton_subset_iff.mpr hz)
      (fun u hu v hv huv => by rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv; exact G.loopless.irrefl _ huv)
    simp at h1'; omega
  · apply hno
    apply cycle_of_clique_card hk (by omega : 2 * k + 1 ≤ Z.card)
    intro u hu v hv hne
    by_contra hnadj
    have h2' := halphaZ {u, v} (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact hu; rw [mem_singleton.mp hx']; exact hv)
      (fun a ha b hb hab => by
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _ hab
        · exact hnadj hab
        · exact hnadj hab.symm
        · exact G.loopless.irrefl _ hab)
    rw [card_pair hne] at h2'; omega

theorem branchA_algebraic_cancellation (k a d x y w F : ℕ)
    (ha : k ≤ a) (ha3 : a ≤ 3 * k) (hd : k ≤ d) (hd3 : d ≤ 3 * k)
    (hx : x ≤ 3 * k - d) (hy : y ≤ 3 * k - a) (ht : x + y ≤ w) :
    a * d + (a - k) * x + (d - k) * y + x * y + (w - (x + y)) +
      y * (3 * k - d - x) + x * (3 * k - a - y) + F + x * y ≤
    a * d + w + (2 * k - 1) * (x + y) + F := by
  have hz1 : ((3 * k - d - x : ℕ) : ℤ) = 3 * (k : ℤ) - (d : ℤ) - (x : ℤ) := by omega
  have hz2 : ((3 * k - a - y : ℕ) : ℤ) = 3 * (k : ℤ) - (a : ℤ) - (y : ℤ) := by omega
  by_cases hk0 : k = 0
  · subst hk0; simp at ha3 hd3 hx hy; subst_vars; simp
  · zify [ha, hd, ht, show 1 ≤ 2 * k by omega]
    rw [hz1, hz2]
    nlinarith

/-- General-`k` Dense Geometry (Equation (1) for EVERY `k ≥ 5`). -/
theorem dense_geometry {k : ℕ} (hk : 5 ≤ k) {G : SimpleGraph (Fin (8 * k + 1))} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (halpha : AlphaBound G Finset.univ (3 * k))
    {A B : Finset (Fin (8 * k + 1))} (hs : DenseSeed k G A B) :
    ∃ (a d x y : ℕ) (Z : Finset (Fin (8 * k + 1))),
      k + 1 ≤ a ∧ k + 1 ≤ d ∧ a + y ≤ 3 * k ∧ d + x ≤ 3 * k ∧
      2 * k + 3 ≤ Z.card ∧ a + d + x + y + Z.card = 8 * k + 1 ∧
      G.edgeFinset.card + x * y ≤
        a * d + (8 * k + 1 - a - d) + (2 * k - 1) * (x + y) + edges G Z := by
  have hc0 : CorePaths k G A B 2 := hs.corePaths (by omega)
  have hAcard : A.card = k + 1 := hs.2.1
  have hBcard : B.card = k + 1 := hs.2.2.1
  -- Stage 1 expansion `(A', B')` with `CorePaths k G A' B' 4`
  set Y0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ deg G B v) with hY0_def
  set X0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ deg G A v) with hX0_def
  set A' := A ∪ Y0 with hA'_def
  set B' := B ∪ X0 with hB'_def
  have hc1 : CorePaths k G A' B' 4 := expand_core_preserve_paths (by omega) hno (by omega) hc0
  have hA_sub : A ⊆ A' := subset_union_left
  have hB_sub : B ⊆ B' := subset_union_left
  have ha_lo : k + 1 ≤ A'.card := by have := card_le_card hA_sub; omega
  have hd_lo : k + 1 ≤ B'.card := by have := card_le_card hB_sub; omega
  have ha_hi : A'.card ≤ 3 * k := halpha A' (subset_univ _) hc1.indP
  have hd_hi : B'.card ≤ 3 * k := halpha B' (subset_univ _) hc1.indQ
  set W := Finset.univ \ (A' ∪ B') with hW_def
  have hW_notA : ∀ v ∈ W, v ∉ A := fun v hv hA =>
    (mem_sdiff.mp hv).2 (mem_union_left _ (hA_sub hA))
  have hW_notB : ∀ v ∈ W, v ∉ B := fun v hv hB =>
    (mem_sdiff.mp hv).2 (mem_union_right _ (hB_sub hB))
  have hW_degA : ∀ v ∈ W, deg G A v ≤ 1 := by
    intro v hv; by_contra hgt
    have hvX0 : v ∈ X0 := mem_filter.mpr ⟨mem_univ _, hW_notA v hv, hW_notB v hv, by omega⟩
    exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_union_right _ hvX0))
  have hW_degB : ∀ v ∈ W, deg G B v ≤ 1 := by
    intro v hv; by_contra hgt
    have hvY0 : v ∈ Y0 := mem_filter.mpr ⟨mem_univ _, hW_notA v hv, hW_notB v hv, by omega⟩
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_union_right _ hvY0))
  have hW_degA' : ∀ v ∈ W, deg G A' v ≤ A'.card - k := by
    intro v hv
    have hdisjAY : Disjoint A Y0 := disjoint_left.mpr fun u huA huY => (mem_filter.mp huY).2.1 huA
    have hcardA' : A'.card = A.card + Y0.card := card_union_of_disjoint hdisjAY
    have hfilt : deg G A' v = deg G A v + deg G Y0 v := deg_union G hdisjAY v
    have h1 := hW_degA v hv
    have h2 : deg G Y0 v ≤ Y0.card := deg_le G Y0 v
    omega
  have hW_degB' : ∀ v ∈ W, deg G B' v ≤ B'.card - k := by
    intro v hv
    have hdisjBX : Disjoint B X0 := disjoint_left.mpr fun u huB huX => (mem_filter.mp huX).2.2.1 huB
    have hcardB' : B'.card = B.card + X0.card := card_union_of_disjoint hdisjBX
    have hfilt : deg G B' v = deg G B v + deg G X0 v := deg_union G hdisjBX v
    have h1 := hW_degB v hv
    have h2 : deg G X0 v ≤ X0.card := deg_le G X0 v
    omega
  -- Stage 2 expansion `(A'', B'')` with `CorePaths k G A'' B'' 6`
  set Y := Finset.univ.filter (fun v => v ∉ A' ∧ v ∉ B' ∧ 2 ≤ deg G B' v) with hY_def
  set X := Finset.univ.filter (fun v => v ∉ A' ∧ v ∉ B' ∧ 2 ≤ deg G A' v) with hX_def
  set A'' := A' ∪ Y with hA''_def
  set B'' := B' ∪ X with hB''_def
  have hc2 : CorePaths k G A'' B'' 6 := expand_core_preserve_paths (by omega) hno (by omega) hc1
  have hX_sub_W : X ⊆ W := fun v hv => by
    have h := (mem_filter.mp hv).2; exact mem_sdiff.mpr ⟨mem_univ _, by simp [h.1, h.2.1]⟩
  have hY_sub_W : Y ⊆ W := fun v hv => by
    have h := (mem_filter.mp hv).2; exact mem_sdiff.mpr ⟨mem_univ _, by simp [h.1, h.2.1]⟩
  have hdisj_A'Y : Disjoint A' Y := disjoint_left.mpr fun u huA' huY => (mem_filter.mp huY).2.1 huA'
  have hdisj_B'X : Disjoint B' X := disjoint_left.mpr fun u huB' huX => (mem_filter.mp huX).2.2.1 huB'
  have hA''_card : A''.card = A'.card + Y.card := card_union_of_disjoint hdisj_A'Y
  have hB''_card : B''.card = B'.card + X.card := card_union_of_disjoint hdisj_B'X
  have hA''_hi : A''.card ≤ 3 * k := halpha A'' (subset_univ _) hc2.indP
  have hB''_hi : B''.card ≤ 3 * k := halpha B'' (subset_univ _) hc2.indQ
  have hr2 : 2 * k + 3 ≤ (Finset.univ \ (A'' ∪ B'')).card :=
    branchA_r_ge (by omega) hno halpha (by omega) hc2
  set Z := Finset.univ \ (A'' ∪ B'') with hZ_def
  have hW_card : A'.card + B'.card + W.card = 8 * k + 1 := by
    have h1 := card_union_of_disjoint (s := A' ∪ B') (t := W) disjoint_sdiff
    rw [union_sdiff_of_subset (subset_univ _), card_union_of_disjoint hc1.disj] at h1
    simpa using h1.symm
  have hZ_card : A''.card + B''.card + Z.card = 8 * k + 1 := by
    have h1 := card_union_of_disjoint (s := A'' ∪ B'') (t := Z) disjoint_sdiff
    rw [union_sdiff_of_subset (subset_univ _), card_union_of_disjoint hc2.disj] at h1
    simpa using h1.symm
  -- Edge count inside `A'' ∪ B''`
  have he_AB : crossEdges G A'' B'' ≤
      A'.card * B'.card + (A'.card - k) * X.card + (B'.card - k) * Y.card + X.card * Y.card := by
    rw [hA''_def, hB''_def, crossEdges_union_left G hdisj_A'Y, crossEdges_union_right G hdisj_B'X,
        crossEdges_union_right G hdisj_B'X]
    have h1 : crossEdges G A' B' ≤ A'.card * B'.card := crossEdges_le_card_mul_card G A' B'
    have h2 : crossEdges G A' X ≤ (A'.card - k) * X.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_deg]
      calc ∑ v ∈ X, deg G A' v
          ≤ ∑ _v ∈ X, (A'.card - k) := sum_le_sum fun v hv => hW_degA' v (hX_sub_W hv)
        _ = (A'.card - k) * X.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have h3 : crossEdges G Y B' ≤ (B'.card - k) * Y.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ v ∈ Y, deg G B' v
          ≤ ∑ _v ∈ Y, (B'.card - k) := sum_le_sum fun v hv => hW_degB' v (hY_sub_W hv)
        _ = (B'.card - k) * Y.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have h4 : crossEdges G Y X ≤ X.card * Y.card :=
      (crossEdges_le_card_mul_card G Y X).trans_eq (Nat.mul_comm _ _)
    omega
  -- Stage 3: edges from `Z` to `A'' ∪ B''`
  set HP := Z.filter (fun z => 2 ≤ deg G A'' z) with hHP_def
  set HQ := Z.filter (fun z => 2 ≤ deg G B'' z) with hHQ_def
  have hHP_eq : HP = Finset.univ.filter (fun v => v ∉ A'' ∧ v ∉ B'' ∧ 2 ≤ deg G A'' v) := by
    ext z; simp [HP, Z, and_assoc]
  have hHQ_eq : HQ = Finset.univ.filter (fun v => v ∉ A'' ∧ v ∉ B'' ∧ 2 ≤ deg G B'' v) := by
    ext z; simp [HQ, Z, and_assoc]
  have hc3 := expand_core_preserve_paths (by omega) hno (by omega : 6 ≤ 2 * k - 4) hc2
  have hHP_card : HP.card ≤ 3 * k - B'.card - X.card := by
    have hdisj : Disjoint B'' HP := disjoint_left.mpr fun v hvB hvH =>
      (mem_sdiff.mp (mem_filter.mp hvH).1).2 (mem_union_right _ hvB)
    have hle : (B'' ∪ HP).card ≤ 3 * k := by rw [hHP_eq]; exact halpha _ (subset_univ _) hc3.indQ
    rw [card_union_of_disjoint hdisj] at hle; omega
  have hHQ_card : HQ.card ≤ 3 * k - A'.card - Y.card := by
    have hdisj : Disjoint A'' HQ := disjoint_left.mpr fun v hvA hvH =>
      (mem_sdiff.mp (mem_filter.mp hvH).1).2 (mem_union_left _ hvA)
    have hle : (A'' ∪ HQ).card ≤ 3 * k := by rw [hHQ_eq]; exact halpha _ (subset_univ _) hc3.indP
    rw [card_union_of_disjoint hdisj] at hle; omega
  have hZ_notA' : ∀ z ∈ Z, z ∉ A' := fun z hz h =>
    (mem_sdiff.mp hz).2 (mem_union_left _ (mem_union_left _ h))
  have hZ_notB' : ∀ z ∈ Z, z ∉ B' := fun z hz h =>
    (mem_sdiff.mp hz).2 (mem_union_right _ (mem_union_left _ h))
  have hZ_deg : ∀ z ∈ Z,
      deg G (A'' ∪ B'') z ≤
        1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0) := by
    intro z hz
    have hzNA'' : z ∉ A'' := fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)
    have hzNB'' : z ∉ B'' := fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h)
    rw [deg_union G hc2.disj z]
    have hsep : deg G A'' z = 0 ∨ deg G B'' z = 0 := by
      by_contra hboth; push Not at hboth
      obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.1)
      obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.2)
      exact expand_core_separation (by omega) hno (by omega) hc2 hzNA'' hzNB''
        (mem_filter.mp hp).1 (mem_filter.mp hq).1 ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
    have hz_degA' : deg G A' z ≤ 1 := by
      by_contra hgt
      exact hzNB'' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hZ_notA' z hz, hZ_notB' z hz, by omega⟩))
    have hz_degB' : deg G B' z ≤ 1 := by
      by_contra hgt
      exact hzNA'' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hZ_notA' z hz, hZ_notB' z hz, by omega⟩))
    have hA''_le : deg G A'' z ≤ 1 + Y.card := by
      rw [hA''_def, deg_union G hdisj_A'Y]; have := deg_le G Y z; omega
    have hB''_le : deg G B'' z ≤ 1 + X.card := by
      rw [hB''_def, deg_union G hdisj_B'X]; have := deg_le G X z; omega
    rcases hsep with hA0 | hB0
    · rw [hA0, zero_add]
      by_cases hQ : z ∈ HQ
      · simp only [hQ, ↓reduceIte]; omega
      · have : deg G B'' z ≤ 1 := by by_contra hgt; exact hQ (mem_filter.mpr ⟨hz, by omega⟩)
        omega
    · rw [hB0, add_zero]
      by_cases hP : z ∈ HP
      · simp only [hP, ↓reduceIte]; omega
      · have : deg G A'' z ≤ 1 := by by_contra hgt; exact hP (mem_filter.mpr ⟨hz, by omega⟩)
        omega
  have he_Z_core : crossEdges G Z (A'' ∪ B'') ≤
      Z.card + Y.card * (3 * k - B'.card - X.card) + X.card * (3 * k - A'.card - Y.card) := by
    rw [crossEdges_eq_sum_deg]
    have hsum1 : ∑ z ∈ Z, deg G (A'' ∪ B'') z ≤
        ∑ z ∈ Z, (1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0)) :=
      sum_le_sum hZ_deg
    have hsum2 : ∑ z ∈ Z, (1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0)) =
        Z.card + Y.card * HP.card + X.card * HQ.card := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have hP : ∑ z ∈ Z, (if z ∈ HP then Y.card else 0) = Y.card * HP.card := by
        rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
        congr 2; ext z; simp only [mem_filter, and_iff_right_iff_imp]; intro hz; exact (mem_filter.mp hz).1
      have hQ : ∑ z ∈ Z, (if z ∈ HQ then X.card else 0) = X.card * HQ.card := by
        rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
        congr 2; ext z; simp only [mem_filter, and_iff_right_iff_imp]; intro hz; exact (mem_filter.mp hz).1
      rw [hP, hQ]
    have hm1 := Nat.mul_le_mul_left Y.card hHP_card
    have hm2 := Nat.mul_le_mul_left X.card hHQ_card
    omega
  have htot : orderedEdgesIn G Finset.univ =
      2 * crossEdges G A'' B'' + 2 * crossEdges G Z (A'' ∪ B'') + orderedEdgesIn G Z := by
    have hunion : (A'' ∪ B'') ∪ Z = Finset.univ := union_sdiff_of_subset (subset_univ _)
    have hdisjZ : Disjoint (A'' ∪ B'') Z := disjoint_sdiff
    rw [← hunion, orderedEdgesIn_union_disjoint G hdisjZ,
        orderedEdgesIn_union_disjoint G hc2.disj,
        orderedEdgesIn_indep_eq_zero G hc2.indP,
        orderedEdgesIn_indep_eq_zero G hc2.indQ,
        crossEdges_comm G (A'' ∪ B'') Z]
    omega
  refine ⟨A'.card, B'.card, X.card, Y.card, Z, ha_lo, hd_lo, by omega, by omega, hr2, by omega, ?_⟩
  have hcancel := branchA_algebraic_cancellation k A'.card B'.card X.card Y.card W.card (edges G Z)
    (by omega) ha_hi (by omega) hd_hi (by omega) (by omega) (by omega)
  have hWeq : W.card = 8 * k + 1 - A'.card - B'.card := by omega
  have hZeqW : W.card - (X.card + Y.card) = Z.card := by omega
  rw [hZeqW, hWeq] at hcancel
  have h2e := two_mul_edgeFinset_card G
  have h2z := double G Z
  omega

/-! ## 5. Analytic Convex-Endpoint Proof of Dense Branch A for ALL `6 ≤ k ≤ 17` -/

private lemma convex_quad_lt {c2 c1 c0 r lo hi M : ℤ}
    (hc2 : 0 ≤ c2) (hlo : lo ≤ r) (hhi : r ≤ hi) (hlt : lo < hi)
    (h1 : c2 * lo ^ 2 + c1 * lo + c0 < M)
    (h2 : c2 * hi ^ 2 + c1 * hi + c0 < M) :
    c2 * r ^ 2 + c1 * r + c0 < M := by
  have hdiff : (hi - lo) * (M - (c2 * r ^ 2 + c1 * r + c0)) =
      (hi - r) * (M - (c2 * lo ^ 2 + c1 * lo + c0)) +
      (r - lo) * (M - (c2 * hi ^ 2 + c1 * hi + c0)) +
      c2 * (hi - lo) * (r - lo) * (hi - r) := by ring
  have t1 : 0 ≤ (hi - r) * (M - (c2 * lo ^ 2 + c1 * lo + c0)) := mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ (r - lo) * (M - (c2 * hi ^ 2 + c1 * hi + c0)) := mul_nonneg (by omega) (by omega)
  have t3 : 0 ≤ c2 * (hi - lo) * (r - lo) * (hi - r) := by
    have p1 : 0 ≤ c2 * (hi - lo) := mul_nonneg hc2 (by omega)
    have p2 : 0 ≤ (r - lo) * (hi - r) := mul_nonneg (by omega) (by omega)
    exact mul_nonneg (mul_nonneg p1 (by omega)) (by omega)
  have hstrict : 0 < (hi - r) * (M - (c2 * lo ^ 2 + c1 * lo + c0)) +
                     (r - lo) * (M - (c2 * hi ^ 2 + c1 * hi + c0)) := by
    by_cases h : r = lo
    · subst h; rw [sub_self, zero_mul, add_zero]; exact mul_pos (by omega) (by omega)
    · have : 0 < (r - lo) * (M - (c2 * hi ^ 2 + c1 * hi + c0)) := mul_pos (by omega) (by omega)
      linarith
  have hpos : 0 < (hi - lo) * (M - (c2 * r ^ 2 + c1 * r + c0)) := by linarith
  by_contra hle
  have hnonpos : (hi - lo) * (M - (c2 * r ^ 2 + c1 * r + c0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  linarith

/-- Pure analytic proof that Equation (1) with unrestricted `F = fg k r`
strictly beats `C(8k+1, 2) / 3` for EVERY `6 ≤ k ≤ 17`! -/
theorem dense_branchA_arith (k a d x y r e : ℕ) (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (ha : k + 1 ≤ a) (hd : k + 1 ≤ d) (hp : a + y ≤ 3 * k) (hq : d + x ≤ 3 * k)
    (hr : 2 * k + 3 ≤ r) (hsum : a + d + x + y + r = 8 * k + 1)
    (he : e + x * y ≤ a * d + (8 * k + 1 - a - d) + (2 * k - 1) * (x + y) + fg k r) :
    6 * e < (8 * k + 1) * (8 * k) := by
  set p : ℕ := a + y
  set q : ℕ := d + x
  set s : ℕ := p + q
  suffices hgoal : 3 * (e : ℤ) < 32 * (k : ℤ) ^ 2 + 4 * (k : ℤ) by
    zify at hgoal ⊢; nlinarith
  have hid : (e : ℤ) ≤
      ((q : ℤ) - 2 * (k : ℤ)) * (a : ℤ) + ((p : ℤ) - 2 * (k : ℤ)) * (d : ℤ) -
      (p : ℤ) * (q : ℤ) + (2 * (k : ℤ) - 1) * ((p : ℤ) + (q : ℤ)) +
      (8 * (k : ℤ) + 1) + (fg k r : ℤ) := by
    have hle1 : a + d ≤ 8 * k + 1 := by omega
    zify [show 1 ≤ 2 * k by omega, show a ≤ 8 * k + 1 by omega,
          show d ≤ 8 * k + 1 - a by omega] at he
    have hpz : (p : ℤ) = (a : ℤ) + (y : ℤ) := by omega
    have hqz : (q : ℤ) = (d : ℤ) + (x : ℤ) := by omega
    have hrw : (a : ℤ) * (d : ℤ) + (8 * (k : ℤ) + 1 - (a : ℤ) - (d : ℤ)) +
        (2 * (k : ℤ) - 1) * ((x : ℤ) + (y : ℤ)) - (x : ℤ) * (y : ℤ) =
        ((q : ℤ) - 2 * (k : ℤ)) * (a : ℤ) + ((p : ℤ) - 2 * (k : ℤ)) * (d : ℤ) -
        (p : ℤ) * (q : ℤ) + (2 * (k : ℤ) - 1) * ((p : ℤ) + (q : ℤ)) + (8 * (k : ℤ) + 1) := by
      rw [hpz, hqz]; ring
    linarith
  have hfg_lt : r < 4 * k →
      2 * (fg k r : ℤ) = 2 * (k : ℤ) * (2 * (k : ℤ) - 1) +
        ((r : ℤ) - 2 * (k : ℤ) + 1) * ((r : ℤ) - 2 * (k : ℤ)) := by
    intro h4
    unfold fg; rw [if_neg (by omega), if_pos h4]
    have h1 := two_mul_choose_pair (2 * k)
    have h2 := two_mul_choose_pair (r - 2 * k + 1)
    have s2 : r - 2 * k + 1 - 1 = r - 2 * k := by omega
    rw [s2] at h2
    zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ r by omega] at h1 h2 ⊢
    linarith
  have hfg_ge : 4 * k ≤ r → 4 * (fg k r : ℤ) ≤ (r : ℤ) ^ 2 := by
    intro h4
    unfold fg; rw [if_neg (by omega), if_neg (by omega)]
    have := Nat.mul_div_le (r * r) 4
    zify at this ⊢; linarith
  have hk_range : ∀ c2 c1 c0 M : ℤ,
      0 ≤ c2 →
      c2 * 6 ^ 2 + c1 * 6 + c0 < M →
      c2 * 17 ^ 2 + c1 * 17 + c0 < M →
      c2 * (k : ℤ) ^ 2 + c1 * (k : ℤ) + c0 < M :=
    fun c2 c1 c0 M hc2 h1 h2 => convex_quad_lt hc2 (by omega) (by omega) (by omega) h1 h2
  have hmixed : ∀ (P Q A D : ℤ),
      2 * (k : ℤ) ≤ P → P ≤ 3 * (k : ℤ) → (k : ℤ) + 1 ≤ Q → Q ≤ 2 * (k : ℤ) →
      (k : ℤ) + 1 ≤ A → A ≤ P → (k : ℤ) + 1 ≤ D → D ≤ Q →
      P + Q + (r : ℤ) = 8 * (k : ℤ) + 1 →
      (e : ℤ) ≤ (Q - 2 * (k : ℤ)) * A + (P - 2 * (k : ℤ)) * D - P * Q +
        (2 * (k : ℤ) - 1) * (P + Q) + (8 * (k : ℤ) + 1) + (fg k r : ℤ) →
      3 * (e : ℤ) < 32 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
    intro P Q A D hP1 hP2 hQ1 hQ2 hA1 hA2 hD1 hD2 hPQR hE
    have hA_term : (Q - 2 * (k : ℤ)) * A ≤ (Q - 2 * (k : ℤ)) * ((k : ℤ) + 1) := by
      have : 0 ≤ (2 * (k : ℤ) - Q) * (A - ((k : ℤ) + 1)) := mul_nonneg (by omega) (by omega)
      linarith
    have hD_term : (P - 2 * (k : ℤ)) * D ≤ (P - 2 * (k : ℤ)) * Q := by
      have : 0 ≤ (P - 2 * (k : ℤ)) * (Q - D) := mul_nonneg (by omega) (by omega)
      linarith
    have hE1 : (e : ℤ) ≤ (2 * (k : ℤ) - 1) * P + (k : ℤ) * Q - 2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 1 +
        (fg k r : ℤ) := by linarith
    by_cases h4 : r < 4 * k
    · have hfg := hfg_lt h4
      have hP_use : ((k : ℤ) - 1) * P ≤ ((k : ℤ) - 1) * (3 * (k : ℤ)) :=
        mul_le_mul_of_nonneg_left hP2 (by omega)
      have hQ_sub : (k : ℤ) * (P + Q) = (k : ℤ) * (8 * (k : ℤ) + 1 - (r : ℤ)) := by rw [← hPQR]; ring
      have hE2 : 2 * (e : ℤ) ≤ 1 * (r : ℤ) ^ 2 + (1 - 6 * (k : ℤ)) * (r : ℤ) +
          (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2) := by
        have hlin : (2 * (k : ℤ) - 1) * P + (k : ℤ) * Q = (k : ℤ) * (P + Q) + ((k : ℤ) - 1) * P := by ring
        have hpoly : 2 * ((k : ℤ) * (8 * (k : ℤ) + 1 - (r : ℤ)) + ((k : ℤ) - 1) * (3 * (k : ℤ)) -
            2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 1) +
            (2 * (k : ℤ) * (2 * (k : ℤ) - 1) + ((r : ℤ) - 2 * (k : ℤ) + 1) * ((r : ℤ) - 2 * (k : ℤ))) =
            1 * (r : ℤ) ^ 2 + (1 - 6 * (k : ℤ)) * (r : ℤ) + (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2) := by ring
        linarith
      have hcv : 3 * (1 * (r : ℤ) ^ 2 + (1 - 6 * (k : ℤ)) * (r : ℤ) +
          (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2)) < 2 * (32 * (k : ℤ) ^ 2 + 4 * (k : ℤ)) := by
        have h3 := convex_quad_lt (c2 := 3) (c1 := 3 * (1 - 6 * (k : ℤ)))
          (c0 := 3 * (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2)) (r := (r : ℤ))
          (lo := 3 * (k : ℤ) + 1) (hi := 4 * (k : ℤ) - 1) (M := 64 * (k : ℤ) ^ 2 + 8 * (k : ℤ))
          (by omega) (by omega) (by omega) (by omega)
          (by
            have : 3 * (3 * (k : ℤ) + 1) ^ 2 + 3 * (1 - 6 * (k : ℤ)) * (3 * (k : ℤ) + 1) +
                3 * (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2) - (64 * (k : ℤ) ^ 2 + 8 * (k : ℤ)) =
                -(13 * (k : ℤ) ^ 2 - 13 * (k : ℤ) - 12) := by ring
            have hneg : 0 < 13 * (k : ℤ) ^ 2 - 13 * (k : ℤ) - 12 := by nlinarith
            linarith)
          (by
            have : 3 * (4 * (k : ℤ) - 1) ^ 2 + 3 * (1 - 6 * (k : ℤ)) * (4 * (k : ℤ) - 1) +
                3 * (26 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2) - (64 * (k : ℤ) ^ 2 + 8 * (k : ℤ)) =
                -(10 * (k : ℤ) ^ 2 - 10 * (k : ℤ) - 6) := by ring
            have hneg : 0 < 10 * (k : ℤ) ^ 2 - 10 * (k : ℤ) - 6 := by nlinarith
            linarith)
        linarith
      linarith
    · have hfg := hfg_ge (by omega)
      have hP_le : P ≤ (8 * (k : ℤ) + 1 - (r : ℤ)) - ((k : ℤ) + 1) := by omega
      have hP_use : ((k : ℤ) - 1) * P ≤ ((k : ℤ) - 1) * (7 * (k : ℤ) - (r : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hQ_sub : (k : ℤ) * (P + Q) = (k : ℤ) * (8 * (k : ℤ) + 1 - (r : ℤ)) := by rw [← hPQR]; ring
      have hE2 : 4 * (e : ℤ) ≤ 1 * (r : ℤ) ^ 2 + (4 - 8 * (k : ℤ)) * (r : ℤ) +
          (52 * (k : ℤ) ^ 2 + 4) := by
        have hlin : (2 * (k : ℤ) - 1) * P + (k : ℤ) * Q = (k : ℤ) * (P + Q) + ((k : ℤ) - 1) * P := by ring
        have hpoly : 4 * ((k : ℤ) * (8 * (k : ℤ) + 1 - (r : ℤ)) + ((k : ℤ) - 1) * (7 * (k : ℤ) - (r : ℤ)) -
            2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 1) + (r : ℤ) ^ 2 =
            1 * (r : ℤ) ^ 2 + (4 - 8 * (k : ℤ)) * (r : ℤ) + (52 * (k : ℤ) ^ 2 + 4) := by ring
        linarith
      have hcv := convex_quad_lt (c2 := 3) (c1 := 3 * (4 - 8 * (k : ℤ)))
        (c0 := 3 * (52 * (k : ℤ) ^ 2 + 4)) (r := (r : ℤ))
        (lo := 4 * (k : ℤ)) (hi := 5 * (k : ℤ)) (M := 128 * (k : ℤ) ^ 2 + 16 * (k : ℤ))
        (by omega) (by omega) (by omega) (by omega)
        (by
          have : 3 * (4 * (k : ℤ)) ^ 2 + 3 * (4 - 8 * (k : ℤ)) * (4 * (k : ℤ)) +
              3 * (52 * (k : ℤ) ^ 2 + 4) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              -(20 * (k : ℤ) ^ 2 - 32 * (k : ℤ) - 12) := by ring
          have hneg : 0 < 20 * (k : ℤ) ^ 2 - 32 * (k : ℤ) - 12 := by nlinarith
          linarith)
        (by
          have : 3 * (5 * (k : ℤ)) ^ 2 + 3 * (4 - 8 * (k : ℤ)) * (5 * (k : ℤ)) +
              3 * (52 * (k : ℤ) ^ 2 + 4) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              -(17 * (k : ℤ) ^ 2 - 44 * (k : ℤ) - 12) := by ring
          have hneg : 0 < 17 * (k : ℤ) ^ 2 - 44 * (k : ℤ) - 12 := by nlinarith
          linarith)
      linarith
  by_cases hp2 : 2 * k ≤ p <;> by_cases hq2 : 2 * k ≤ q
  · -- Case 1: `p ≥ 2k, q ≥ 2k`.
    have hA_term : ((q : ℤ) - 2 * (k : ℤ)) * (a : ℤ) ≤ ((q : ℤ) - 2 * (k : ℤ)) * (p : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hD_term : ((p : ℤ) - 2 * (k : ℤ)) * (d : ℤ) ≤ ((p : ℤ) - 2 * (k : ℤ)) * (q : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hamgm : 4 * (p : ℤ) * (q : ℤ) ≤ (8 * (k : ℤ) + 1 - (r : ℤ)) ^ 2 := by
      have hsq : 0 ≤ ((p : ℤ) - (q : ℤ)) ^ 2 := sq_nonneg _
      have hs : (p : ℤ) + (q : ℤ) = 8 * (k : ℤ) + 1 - (r : ℤ) := by omega
      have : ((p : ℤ) + (q : ℤ)) ^ 2 - 4 * (p : ℤ) * (q : ℤ) = ((p : ℤ) - (q : ℤ)) ^ 2 := by ring
      rw [hs] at this; linarith
    have hE1 : 4 * (e : ℤ) ≤ (8 * (k : ℤ) + 1 - (r : ℤ)) ^ 2 + 4 * (r : ℤ) + 4 * (fg k r : ℤ) := by
      have hs : (p : ℤ) + (q : ℤ) = 8 * (k : ℤ) + 1 - (r : ℤ) := by omega
      have hrw : ((q : ℤ) - 2 * (k : ℤ)) * (p : ℤ) + ((p : ℤ) - 2 * (k : ℤ)) * (q : ℤ) -
          (p : ℤ) * (q : ℤ) + (2 * (k : ℤ) - 1) * ((p : ℤ) + (q : ℤ)) + (8 * (k : ℤ) + 1) =
          (p : ℤ) * (q : ℤ) + (r : ℤ) := by
        have : (r : ℤ) = 8 * (k : ℤ) + 1 - ((p : ℤ) + (q : ℤ)) := by omega
        rw [this]; ring
      linarith
    by_cases h4 : r < 4 * k
    · -- Subcase 1a: `2k + 3 ≤ r ≤ 4k - 1` (tightest at `r = 2k + 3`, where `k ≤ 17` is sharp!)
      have hfg := hfg_lt h4
      have hE2 : 4 * (e : ℤ) ≤ 3 * (r : ℤ) ^ 2 + (4 - 24 * (k : ℤ)) * (r : ℤ) +
          (80 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1) := by
        have : (8 * (k : ℤ) + 1 - (r : ℤ)) ^ 2 + 4 * (r : ℤ) +
            2 * (2 * (k : ℤ) * (2 * (k : ℤ) - 1) + ((r : ℤ) - 2 * (k : ℤ) + 1) * ((r : ℤ) - 2 * (k : ℤ))) =
            3 * (r : ℤ) ^ 2 + (4 - 24 * (k : ℤ)) * (r : ℤ) + (80 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1) := by ring
        linarith
      have hcv := convex_quad_lt (c2 := 9) (c1 := 3 * (4 - 24 * (k : ℤ)))
        (c0 := 3 * (80 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1)) (r := (r : ℤ))
        (lo := 2 * (k : ℤ) + 3) (hi := 4 * (k : ℤ) - 1) (M := 128 * (k : ℤ) ^ 2 + 16 * (k : ℤ))
        (by omega) (by omega) (by omega) (by omega)
        (by
          have : 9 * (2 * (k : ℤ) + 3) ^ 2 + 3 * (4 - 24 * (k : ℤ)) * (2 * (k : ℤ) + 3) +
              3 * (80 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              4 * (k : ℤ) ^ 2 - 76 * (k : ℤ) + 120 := by ring
          have hklt := hk_range 4 (-76) 120 0 (by omega) (by omega) (by omega)
          linarith)
        (by
          have : 9 * (4 * (k : ℤ) - 1) ^ 2 + 3 * (4 - 24 * (k : ℤ)) * (4 * (k : ℤ) - 1) +
              3 * (80 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              -(32 * (k : ℤ) ^ 2 - 56 * (k : ℤ)) := by ring
          have hneg : 0 < 32 * (k : ℤ) ^ 2 - 56 * (k : ℤ) := by nlinarith
          linarith)
      linarith
    · -- Subcase 1b: `4k ≤ r ≤ 4k + 1`
      have hfg := hfg_ge (by omega)
      have hE2 : 4 * (e : ℤ) ≤ 2 * (r : ℤ) ^ 2 + (2 - 16 * (k : ℤ)) * (r : ℤ) +
          (64 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 1) := by
        have : (8 * (k : ℤ) + 1 - (r : ℤ)) ^ 2 + 4 * (r : ℤ) + (r : ℤ) ^ 2 =
            2 * (r : ℤ) ^ 2 + (2 - 16 * (k : ℤ)) * (r : ℤ) + (64 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 1) := by ring
        linarith
      have hcv := convex_quad_lt (c2 := 6) (c1 := 3 * (2 - 16 * (k : ℤ)))
        (c0 := 3 * (64 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 1)) (r := (r : ℤ))
        (lo := 4 * (k : ℤ)) (hi := 4 * (k : ℤ) + 1) (M := 128 * (k : ℤ) ^ 2 + 16 * (k : ℤ))
        (by omega) (by omega) (by omega) (by omega)
        (by
          have : 6 * (4 * (k : ℤ)) ^ 2 + 3 * (2 - 16 * (k : ℤ)) * (4 * (k : ℤ)) +
              3 * (64 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 1) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              -(32 * (k : ℤ) ^ 2 - 56 * (k : ℤ) - 3) := by ring
          have hneg : 0 < 32 * (k : ℤ) ^ 2 - 56 * (k : ℤ) - 3 := by nlinarith
          linarith)
        (by
          have : 6 * (4 * (k : ℤ) + 1) ^ 2 + 3 * (2 - 16 * (k : ℤ)) * (4 * (k : ℤ) + 1) +
              3 * (64 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 1) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
              -(32 * (k : ℤ) ^ 2 - 56 * (k : ℤ) - 15) := by ring
          have hneg : 0 < 32 * (k : ℤ) ^ 2 - 56 * (k : ℤ) - 15 := by nlinarith
          linarith)
      linarith
  · exact hmixed (p : ℤ) (q : ℤ) (a : ℤ) (d : ℤ) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hid
  · exact hmixed (q : ℤ) (p : ℤ) (d : ℤ) (a : ℤ) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by linarith)
  · -- Case 2: `p < 2k, q < 2k` (so `r ≥ 4k + 3 ≥ 4k`).
    have hfg := hfg_ge (by omega)
    have hA_term : ((q : ℤ) - 2 * (k : ℤ)) * (a : ℤ) ≤ ((q : ℤ) - 2 * (k : ℤ)) * ((k : ℤ) + 1) := by
      have : 0 ≤ (2 * (k : ℤ) - (q : ℤ)) * ((a : ℤ) - ((k : ℤ) + 1)) := mul_nonneg (by omega) (by omega)
      linarith
    have hD_term : ((p : ℤ) - 2 * (k : ℤ)) * (d : ℤ) ≤ ((p : ℤ) - 2 * (k : ℤ)) * ((k : ℤ) + 1) := by
      have : 0 ≤ (2 * (k : ℤ) - (p : ℤ)) * ((d : ℤ) - ((k : ℤ) + 1)) := mul_nonneg (by omega) (by omega)
      linarith
    have hpq : 0 ≤ ((p : ℤ) - ((k : ℤ) + 1)) * ((q : ℤ) - ((k : ℤ) + 1)) := mul_nonneg (by omega) (by omega)
    have hsr : (r : ℤ) = 8 * (k : ℤ) + 1 - (s : ℤ) := by omega
    have hspq : (s : ℤ) = (p : ℤ) + (q : ℤ) := by omega
    have hE2 : 4 * (e : ℤ) ≤ 1 * (s : ℤ) ^ 2 + (-8 * (k : ℤ) - 6) * (s : ℤ) +
        (52 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 9) := by
      have hpoly : 4 * (((q : ℤ) - 2 * (k : ℤ)) * ((k : ℤ) + 1) + ((p : ℤ) - 2 * (k : ℤ)) * ((k : ℤ) + 1) -
          ((p : ℤ) + (q : ℤ)) * ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 +
          (2 * (k : ℤ) - 1) * ((p : ℤ) + (q : ℤ)) + (8 * (k : ℤ) + 1)) +
          (8 * (k : ℤ) + 1 - ((p : ℤ) + (q : ℤ))) ^ 2 =
          1 * ((p : ℤ) + (q : ℤ)) ^ 2 + (-8 * (k : ℤ) - 6) * ((p : ℤ) + (q : ℤ)) +
          (52 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 9) := by ring
      rw [← hspq] at hpoly
      rw [hsr] at hfg
      linarith
    have hcv := convex_quad_lt (c2 := 3) (c1 := 3 * (-8 * (k : ℤ) - 6))
      (c0 := 3 * (52 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 9)) (r := (s : ℤ))
      (lo := 2 * (k : ℤ) + 2) (hi := 4 * (k : ℤ)) (M := 128 * (k : ℤ) ^ 2 + 16 * (k : ℤ))
      (by omega) (by omega) (by omega) (by omega)
      (by
        have : 3 * (2 * (k : ℤ) + 2) ^ 2 + 3 * (-8 * (k : ℤ) - 6) * (2 * (k : ℤ) + 2) +
            3 * (52 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 9) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
            -(8 * (k : ℤ) ^ 2 - 44 * (k : ℤ) - 3) := by ring
        have hneg : 0 < 8 * (k : ℤ) ^ 2 - 44 * (k : ℤ) - 3 := by nlinarith
        linarith)
      (by
        have : 3 * (4 * (k : ℤ)) ^ 2 + 3 * (-8 * (k : ℤ) - 6) * (4 * (k : ℤ)) +
            3 * (52 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 9) - (128 * (k : ℤ) ^ 2 + 16 * (k : ℤ)) =
            -(20 * (k : ℤ) ^ 2 - 32 * (k : ℤ) - 27) := by ring
        have hneg : 0 < 20 * (k : ℤ) ^ 2 - 32 * (k : ℤ) - 27 := by nlinarith
        linarith)
    linarith

/-- **Main Export (parameterized by Füredi–Gunderson):** Dense Branch A holds uniformly for
EVERY `6 ≤ k ≤ 17`! Once `OddMidBrandt` proves `furedi_gunderson`, `hfg` is eliminated in 1 line. -/
theorem dense_branchA_of_fg {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    {G : SimpleGraph (Fin (8 * k + 1))} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (halpha : AlphaBound G Finset.univ (3 * k))
    (hseed : ∃ A B : Finset (Fin (8 * k + 1)), DenseSeed k G A B)
    (hfg : ∀ S : Finset (Fin (8 * k + 1)), ¬ HasC G S (2 * k + 1) → edges G S ≤ fg k S.card) :
    6 * G.edgeFinset.card < (8 * k + 1) * (8 * k) := by
  obtain ⟨A, B, hs⟩ := hseed
  obtain ⟨a, d, x, y, Z, ha, hd, hp, hq, hr, hsum, he⟩ := dense_geometry (by omega) hno halpha hs
  have hZfg : edges G Z ≤ fg k Z.card :=
    hfg Z (noHasC_of_not_cycleGraph (by omega) hno Z)
  exact dense_branchA_arith k a d x y Z.card G.edgeFinset.card hk6 hk17
    ha hd hp hq hr hsum (he.trans (by omega))

#print axioms fg_superadd_cut
#print axioms dense_geometry
#print axioms dense_branchA_arith
#print axioms dense_branchA_of_fg

end OddMid
