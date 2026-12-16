module

public import Erdos556Lib.EvenShortStep
public import Erdos556Lib.EvenTailArithmetic

@[expose] public section

/-! The extremal bound for all k ≥ 25. The integer graph estimates are
compared with the rational ceiling only after taking each floor. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1600000

private lemma cast_choose_two_le (n : ℕ) :
    (n.choose 2 : ℚ) ≤ (n : ℚ)*(n-1)/2 := by
  by_cases h : n = 0
  · simp [h]
  have h₁ : 1 ≤ n := by omega
  rw [Nat.choose_two_right, le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
  have he : (↑(n*(n-1)/2) : ℚ) * 2 ≤ ↑(n*(n-1)) := by
    exact_mod_cast Nat.div_mul_le_self (n*(n-1)) 2
  rwa [Nat.cast_mul n (n-1), Nat.cast_sub h₁, Nat.cast_one] at he

/-- Compare the actual integer quotient from the cycle step with the
available slack. The degree condition is exactly the one forced by deletion. -/
theorem tail_floor {k n L D : ℕ} (hk : 25 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 8*k-3)
    (hL : 4 ≤ L) (hl : k ≤ 3*L) (hu : L ≤ 2*k-2)
    (hd : (k : ℚ)-1+d k n < D) :
    F k (↑(n-L)) + ↑(L.choose 2) + ↑(n-1) + ↑((n-L)*(L-2)/(D-L/2)) ≤ F k n := by
  have hkq : (25 : ℚ) ≤ k := by exact_mod_cast hk
  have hnq : 2*(k : ℚ) ≤ n := by exact_mod_cast hn
  have hnq' : (n : ℚ) ≤ 8*(k : ℚ)-3 := by
    have : (n : ℚ) + 3 ≤ 8*(k : ℚ) := by exact_mod_cast (show n+3 ≤ 8*k by omega)
    linarith
  have hlq : (k : ℚ)/3 ≤ L := by
    have : (k : ℚ) ≤ 3*(L : ℚ) := by exact_mod_cast hl
    linarith
  have huq : (L : ℚ) ≤ 2*(k : ℚ)-2 := by
    have : (L : ℚ)+2 ≤ 2*(k : ℚ) := by exact_mod_cast (show L+2 ≤ 2*k by omega)
    linarith
  have hq := Q_nonneg hkq hnq hnq' hlq huq
  unfold Q at hq
  have hd0 : 0 < d k n := by linarith [d_ge hkq n]
  have hh : (↑(L/2) : ℚ)+1 ≤ k := by exact_mod_cast (show L/2+1 ≤ k by omega)
  have hden : d k n ≤ ↑(D-L/2) := by
    have hsub : L/2 ≤ D := by
      have : (↑(L/2) : ℚ) ≤ D := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hsub]
    linarith
  let q := (n-L)*(L-2)/(D-L/2)
  have hf : d k n * q ≤ ((n : ℚ)-L)*((L : ℚ)-2) := by
    calc
      _ ≤ (↑(D-L/2) : ℚ) * q := mul_le_mul_of_nonneg_right hden (by positivity)
      _ ≤ (↑((n-L)*(L-2)) : ℚ) := by
        exact_mod_cast Nat.mul_div_le ((n-L)*(L-2)) (D-L/2)
      _ = _ := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : L ≤ n), Nat.cast_sub (by omega : 2 ≤ L)]
        norm_num
  have hfit : (q : ℚ) ≤ F k n - F k ((n : ℚ)-L) - (L : ℚ)*(L-1)/2 - n + 1 := by
    apply le_of_mul_le_mul_left _ hd0
    linarith only [hf,hq]
  rw [Nat.cast_sub (by omega : L ≤ n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  change F k ((n : ℚ)-L) + ↑(L.choose 2) + ((n : ℚ)-1) + (q : ℚ) ≤ F k n
  linarith only [hfit, cast_choose_two_le L]

/-- Induction on the vertex set, with the same k and the same forbidden
length for all induced subgraphs. -/
theorem induced_tail {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 25 ≤ k) (S : Finset V) (hn' : S.card ≤ 8*k-3)
    (hc : ¬ HasC G S (2*k)) : (edges G S : ℚ) ≤ F k S.card := by
  have hkq : (25 : ℚ) ≤ k := by exact_mod_cast hk
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have small (U : Finset V) (hU : U ⊂ S) : (edges G U : ℚ) ≤ F k U.card := by
      apply ih U hU ((card_le_card hU.1).trans hn')
      rintro ⟨f,c⟩
      exact hc ⟨f,c.mono hU.1⟩
    by_cases hn : 2*k ≤ S.card
    case neg =>
      have hq : (S.card : ℚ) ≤ 2*(k : ℚ)-1 := by
        have : (S.card : ℚ)+1 ≤ 2*(k : ℚ) := by
          exact_mod_cast (show S.card+1 ≤ 2*k by omega)
        linarith
      rw [F_small hq]
      have hle : edges G S ≤ S.card.choose 2 := by
        rw [Nat.choose_two_right]
        have := complete_bound G S
        omega
      exact le_trans (by exact_mod_cast hle) (cast_choose_two_le _)
    have hnq : 2*(k : ℚ) ≤ S.card := by exact_mod_cast hn
    have hnq' : (S.card : ℚ) ≤ 8*(k : ℚ)-3 := by
      have : (S.card : ℚ)+3 ≤ 8*(k : ℚ) := by
        exact_mod_cast (show S.card+3 ≤ 8*k by omega)
      linarith
    by_contra! hbad
    have hdense : (k-1)*S.card < edges G S := by
      have he := lt_of_le_of_lt (F_base hkq hnq) hbad
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (by omega : 1 ≤ k)] at he
      exact_mod_cast he
    have hi := F_increment hkq hnq
      (by exact_mod_cast (show S.card ≤ 3*k ∨ 3*k+1 ≤ S.card by omega))
      (by exact_mod_cast (show S.card ≤ 6*k ∨ 6*k+1 ≤ S.card by omega))
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (deg G S) (card_pos.mp (by omega))
    let D := deg G S a
    have hd : (k : ℚ)-1+d k S.card < D := by
      have hs := small (S.erase a) (erase_ssubset ha)
      rw [card_erase_of_mem ha, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hs
      rw [erase_edges G ha, Nat.cast_add] at hbad
      unfold D
      linarith only [hi,hs,hbad]
    have hD : k ≤ D := by
      have : (k : ℚ) ≤ D := by linarith [d_ge hkq S.card]
      exact_mod_cast this
    have hb : S.card+2*k-1 < 7*D := by
      have : (S.card : ℚ)+2*(k : ℚ) < 7*(D : ℚ)+1 := by
        linarith only [d_mark hkq hnq', hd]
      have hb' : S.card+2*k < 7*D+1 := by exact_mod_cast this
      omega
    obtain ⟨L,hL,_,hl,hu,U,hU,hcard,he⟩ :=
      short_step G S k D (by omega) hn hD hdense hmin hb hc
    have hstrict : U ⊂ S := ⟨hU, fun h => by
      have := card_le_card h
      omega⟩
    have hsmall := small U hstrict
    rw [hcard] at hsmall
    have heq : (edges G S : ℚ) ≤ ↑(edges G U) + ↑(L.choose 2) + ↑(S.card-1) +
        ↑((S.card-L)*(L-2)/(D-L/2)) := by exact_mod_cast he
    linarith only [hsmall, heq, tail_floor hk hn hn' hL hl hu hd, hbad]

theorem tail_bound (k : ℕ) (hk : 25 ≤ k) : Bound k := by
  intro G _ hfree
  have hc : ¬ HasC G univ (2*k) := fun h => hfree (h.tailCopy (by omega))
  have h := induced_tail G k hk univ (by simp) hc
  rw [on_all, card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 3 ≤ 8*k), Nat.cast_mul] at h
  norm_num at h
  have hkq : (25 : ℚ) ≤ k := by exact_mod_cast hk
  have hq : 6 * (G.edgeFinset.card : ℚ) < (8*(k : ℚ)-3)*(8*(k : ℚ)-4) := by
    linarith only [h, F_final hkq, hkq]
  have he : (6 : ℚ) * G.edgeFinset.card < ↑(8*k-3) * (↑(8*k-4) : ℚ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ 8*k), Nat.cast_sub (by omega : 4 ≤ 8*k)]
    norm_num
    exact hq
  exact_mod_cast he

end Even556
