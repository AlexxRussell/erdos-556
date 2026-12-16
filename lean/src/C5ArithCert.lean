import Mathlib

/-!
# Pure-Kernel Finite Arithmetic Certificate for `R_3(C_5) = 17` (`e(G) ≤ 45`)

Proves `c5_arith_master`: any tuple of `C_5`-free max-degree neighborhood decomposition
parameters satisfying our elementary structural inequalities satisfies `tot ≤ 45`.
Verified 100% inside Lean's kernel via `decide` (ZERO `native_decide`, ZERO `sorry`).
-/

namespace R3OddSmall

def exC5 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | n => n * n / 4

/-- Structural recursion bounded universal quantifier `∀ i ∈ [lo, lo + n), f i = true`. -/
def allUpTo (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allUpTo (lo + 1) n f

def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if lo ≤ hi then allUpTo lo (hi + 1 - lo) f else true

lemma allUpTo_spec (lo n : ℕ) (f : ℕ → Bool) (h : allUpTo lo n f = true) :
    ∀ x, lo ≤ x → x < lo + n → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ m ih =>
    unfold allUpTo at h
    simp only [Bool.and_eq_true] at h
    intro x h1 h2
    by_cases hxeq : x = lo
    · exact hxeq ▸ h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

theorem allRange_spec (lo hi : ℕ) (f : ℕ → Bool) (hall : allRange lo hi f = true) :
    ∀ x, lo ≤ x → x ≤ hi → f x = true := by
  intro x hlo hhi
  unfold allRange at hall
  rw [if_pos (by omega : lo ≤ hi)] at hall
  exact allUpTo_spec lo (hi + 1 - lo) f hall x hlo (by omega)

lemma allUpTo_of_forall (lo n : ℕ) (f : ℕ → Bool)
    (h : ∀ x, lo ≤ x → x < lo + n → f x = true) : allUpTo lo n f = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    unfold allUpTo
    rw [h lo (le_refl _) (by omega), ih (lo + 1) (fun x h1 h2 => h x (by omega) (by omega))]
    rfl

theorem allRange_of_forall (lo hi : ℕ) (f : ℕ → Bool)
    (h : ∀ x, lo ≤ x → x ≤ hi → f x = true) : allRange lo hi f = true := by
  unfold allRange
  split_ifs with hle
  · exact allUpTo_of_forall lo (hi + 1 - lo) f fun x h1 h2 => h x h1 (by omega)
  · rfl

lemma bcond_false {b e : Bool} (hb : b = false) (h : (if b = true then true else e) = true) :
    e = true := by
  rw [hb] at h; exact h

lemma pcond_false {P : Prop} [Decidable P] {e : Bool} (hP : ¬ P)
    (h : (if P then true else e) = true) : e = true := by
  rw [if_neg hP] at h; exact h

def xrestStruct (D m2 uM p q_mid q_lo u0 s2 s1 s0 eU0 r eS2S0 xp : ℕ) : ℕ :=
  let all_share : Bool := decide (2 ≤ s2) && decide (p * (s2 - 1) < xp - s1)
  if u0 = 4 && eU0 = 6 then
    let xmid_max := if 1 ≤ xp then min q_mid (min (p + q_mid) (D - 3) - xp) else q_mid
    xmid_max + q_lo + min uM m2
  else if u0 = 3 && eU0 = 3 then
    if s2 = 1 then
      min (q_mid + q_lo + min uM m2) ((D - 2) - xp) + 2 * (q_lo + min uM m2)
    else
      let xmid_max := if 1 ≤ xp then min (q_mid * 3) (max (min (p + q_mid) (D - 2)) 3 - xp) else q_mid * 3
      xmid_max + q_lo * 3 + min uM m2 * 3
  else if u0 = 2 && eU0 = 1 then
    let xmid_max := if 1 ≤ xp then min (q_mid * 2) (max (min (p + q_mid) (D - 1)) 2 - xp) else q_mid * 2
    xmid_max + q_lo * 2 + min uM m2 * 2
  else
    let xmid_max :=
      if 1 ≤ p && s1 = 3 && s0 = 0 && eU0 = 3 then q_mid * s2
      else q_mid * (u0 - (if 1 ≤ p then r else 0))
    let um_deg :=
      if all_share && 2 ≤ r && r < eS2S0 then u0 - 2
      else if all_share && 1 ≤ r then u0 - 1
      else u0
    xmid_max + q_lo * u0 + min (uM * um_deg) (m2 * u0)

def yStruct (u1 eU1 p u0 s2 s1 s0 eU0 r eS2S0 xp : ℕ) : ℕ :=
  let all_share : Bool := decide (2 ≤ s2) && decide (p * (s2 - 1) < xp - s1)
  let y_base :=
    if u1 = 3 && eU1 = 3 then u0
    else if u0 = 4 && eU0 = 6 then u1
    else if u0 = 3 && eU0 = 3 then
      if (u1 = 2 && eU1 = 1) || (u1 = 3 && 2 ≤ eU1) then 3
      else if (u1 = 3 && eU1 = 1) || (u1 = 4 && 2 ≤ eU1) then 6
      else u1 * 3
    else if u0 = 2 && eU0 = 1 then
      if u1 = 2 && eU1 = 1 then 2
      else if u1 = 4 && eU1 = 3 then 4
      else if u1 = 4 && eU1 = 2 then 5
      else u1 * 2
    else u1 * u0
  let y_s1 :=
    if all_share && 2 ≤ r && r < eS2S0 then min y_base (u1 * (u0 - 2))
    else if all_share && 1 ≤ r then
      if u1 = 2 && eU1 = 1 && u0 = 3 && s2 = 2 && s0 = 1 && eS2S0 = 2 then min y_base 2
      else min y_base (u1 * (u0 - 1))
    else y_base
  if all_share && u1 = 2 && eU1 = 1 then min y_s1 (max 2 s2 + 2 * (u0 - s2))
  else y_s1

/-- Exact upper bound on `tot` computed from the inner parameters `(D..eU1)`. -/
def checkInner (D i0 m2 t3 sV ks uI uM u1 p q_mid s2 s1 eS0 r eS2S0 eU0 xp eU1 : ℕ) : Bool :=
  let rem := 16 - D
  let eN := m2 + 3 * t3 + (sV - ks)
  let u2 := uI + uM
  let u0 := rem - u2 - u1
  let q_lo := uI - p - q_mid
  let q := q_mid + q_lo
  let s0 := u0 - s2 - s1
  let z_N_cap := D * D - D - 2 * eN - u1
  let zp_cap := p * i0
  let zrest_cap := q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM
  let eU2N_cap := min (min (zp_cap + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM) z_N_cap
  let all_share : Bool := decide (2 ≤ s2) && decide (p * (s2 - 1) < xp - s1)
  if all_share && decide (s0 = 2) && decide (eS0 = 1) && decide (max s2 2 < eS2S0) then true
  else if xp > p * D then true
  else
  let zp := min zp_cap (p * D - xp)
  if zp < 2 * p then true
  else
  let z_avail := min eU2N_cap (zp + zrest_cap)
  let cap_u0 := u0 * D - 2 * eU0
  if u0 * D < 2 * eU0 then true
  else if cap_u0 < xp then true
  else if exC5 (u2 + u0) < eU0 + xp then true
  else
  let xrest_struct := xrestStruct D m2 uM p q_mid q_lo u0 s2 s1 s0 eU0 r eS2S0 xp
  let xrest_max := min (min xrest_struct ((q + uM) * (D - 2))) (min (cap_u0 - xp) (exC5 (u2 + u0) - eU0 - xp))
  if u2 + 1 + u1 ≥ 9 && eU1 < 3 then true
  else if eU1 = 0 && u2 + 1 + u1 > 7 then true
  else if u1 ≥ 3 && eU1 ≤ 1 && u2 + 1 + (u1 - 1) > 7 then true
  else if u1 = 3 && eU1 ≤ 2 && u2 + 1 + 2 > 7 then true
  else if uI + u1 = 7 && t3 ≥ 1 && u1 = 2 && eU1 = 1 then true
  else if u1 * (D - 1) < 2 * eU1 then true
  else
  let cap_u1 := u1 * (D - 1) - 2 * eU1
  let y_struct := yStruct u1 eU1 p u0 s2 s1 s0 eU0 r eS2S0 xp
  if exC5 rem < eU1 + eU0 + xp then true
  else if u2 * D < xp + 2 * u2 then true
  else
  let A := min y_struct cap_u1
  let B := min (cap_u0 - xp) (exC5 rem - eU1 - eU0 - xp)
  let best_zxy := min (min (z_avail + xrest_max + A) (u2 * D - xp + A))
                      (min (z_avail + B) (u2 * D - xp + B))
  let tot := min (17 * D / 2) (D + eN + u1 + eU1 + eU0 + xp + best_zxy)
  decide (tot ≤ 45)

def checkTuple (D i0 m2 t3 sV ks uI uM u1 p q_mid : ℕ) : Bool :=
  let rem := 16 - D
  let aRest := m2 + t3 + (sV - ks)
  let aN := i0 + aRest
  let eN := m2 + 3 * t3 + (sV - ks)
  let u2 := uI + uM
  let u0 := rem - u2 - u1
  let q_lo := uI - p - q_mid
  if D * D < D + 2 * eN + u1 then true
  else
  let z_N_cap := D * D - D - 2 * eN - u1
  if z_N_cap < 2 * u2 then true
  else
  let zp_cap := p * i0
  let eU2N_cap := min (min (zp_cap + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM) z_N_cap
  if eU2N_cap < 2 * u2 then true
  else if min (17 * D / 2) (D + eN + eU2N_cap + u1 + exC5 rem) ≤ 45 then true
  else
  let eU1_hi := if u1 ≤ 1 then 0 else if u1 = 2 then 1 else if u1 = 4 then 3 else u1
  allRange 0 (min u0 (7 - aN)) fun s2 =>
    if 0 < s2 && p < 2 then true
    else
    allRange 0 (u0 - s2) fun s1 =>
      if 0 < s1 && p < 1 then true
      else
      let s0 := u0 - s2 - s1
      if aN + s2 + (s1 + 2) / 3 > 7 then true
      else
      let eS1_max := if s1 ≤ 1 then 0 else if s1 = 2 then 1 else if s1 = 4 then 3 else s1
      let p_base := max (p + 1) (p + aRest)
      if 1 ≤ s0 && p_base + 1 > 7 then true
      else if 5 ≤ s0 && p_base + 2 > 7 then true
      else if 1 ≤ u0 && aN + 1 > 7 then true
      else if 5 ≤ u0 && aN + 2 > 7 then true
      else if uI = 6 && (1 ≤ m2 || 1 ≤ t3) && 1 ≤ s0 && q_mid + q_lo ≤ 1 then true
      else if 5 ≤ p && 1 ≤ t3 && u1 = 1 && 1 ≤ s0 then true
      else
      allRange 0 (exC5 s0) fun eS0 =>
        if p + aRest + s0 ≥ 9 && eS0 < 3 then true
        else if p + 1 + s0 ≥ 9 && eS0 < 3 then true
        else if eS0 = 0 && p_base + s0 > 7 then true
        else if 2 ≤ s0 && eS0 < s0 * (s0 - 1) / 2 && p_base + 2 > 7 then true
        else if 3 ≤ s0 && eS0 ≤ 1 && p_base + (s0 - 1) > 7 then true
        else
        allRange 0 (if 0 < s2 then s0 else 0) fun r =>
          allRange r (s2 * r) fun eS2S0 =>
            let eU0_hi := min (exC5 u0) (eS1_max + eS0 + s1 * s0 + eS2S0)
            allRange (eS0 + eS2S0) eU0_hi fun eU0 =>
              if aN + u0 ≥ 9 && eU0 < 3 then true
              else if 2 ≤ u0 && eU0 < u0 * (u0 - 1) / 2 && aN + 2 > 7 then true
              else if eU0 = 0 && aN + u0 > 7 then true
              else if 3 ≤ u0 && eU0 ≤ 1 && aN + (u0 - 1) > 7 then true
              else if u0 = 4 && eU0 = 6 && (1 < s2 || (s2 = 1 && 0 < s1)) then true
              else if u0 = 3 && eU0 = 3 && (1 < s2 || (s2 = 1 && 0 < s1)) then true
              else if u0 = 2 && eU0 = 1 && (1 < s2 || (s2 = 1 && 0 < s1)) then true
              else if u0 * D < 2 * eU0 then true
              else
              let cap_u0 := u0 * D - 2 * eU0
              let xp_min := 2 * s2 + s1
              let xp_max_base := p * s2 + s1
              let xp_k :=
                if u0 = 4 && eU0 = 6 then min xp_max_base (min p (D - 3))
                else if u0 = 3 && eU0 = 3 then min xp_max_base (if p = 0 then 0 else max (min p (D - 2)) 3)
                else if u0 = 2 && eU0 = 1 then min xp_max_base (if p = 0 then 0 else max (min p (D - 1)) 2)
                else xp_max_base
              let xp_max := min (min xp_k (p * (D - 2))) cap_u0
              allRange xp_min xp_max fun xp =>
                allRange 0 eU1_hi fun eU1 =>
                  checkInner D i0 m2 t3 sV ks uI uM u1 p q_mid s2 s1 eS0 r eS2S0 eU0 xp eU1

def checkDI (D i0 : ℕ) : Bool :=
  let rem := 16 - D
  allRange 0 ((D - i0) / 2) fun m2 =>
    allRange 0 ((D - i0 - 2 * m2) / 3) fun t3 =>
      let sV := D - i0 - 2 * m2 - 3 * t3
      let ks_lo := if sV = 0 then 0 else 1
      let ks_hi := if sV = 0 then 0 else sV / 3
      allRange ks_lo ks_hi fun ks =>
        let aRest := m2 + t3 + (sV - ks)
        let aN := i0 + aRest
        if aN > 7 then true
        else
        allRange 0 (min (min 6 rem) (7 - aRest)) fun uI =>
          if 0 < uI && i0 < 2 then true
          else
          allRange 0 (min (6 - uI) (rem - uI)) fun uM =>
            if 0 < uM && m2 = 0 then true
            else if 2 * uM > 2 * m2 * (D - 2) then true
            else
            let u2 := uI + uM
            if u2 + t3 + (sV - ks) > 7 then true
            else
            allRange 0 (rem - u2) fun u1 =>
              if u2 + 1 + (u1 + 2) / 3 > 7 then true
              else
              let eU1_hi := if u1 ≤ 1 then 0 else if u1 = 2 then 1 else if u1 = 4 then 3 else u1
              if u2 + 1 + u1 ≥ 9 && eU1_hi < 3 then true
              else
              allRange 0 uI fun p =>
                let qmid_hi := if i0 % 2 = 0 && 4 ≤ i0 then uI - p else 0
                allRange 0 qmid_hi fun q_mid =>
                  let q_lo := uI - p - q_mid
                  if i0 ≤ 4 && 0 < q_lo then true
                  else if i0 = 2 && 0 < q_mid then true
                  else checkTuple D i0 m2 t3 sV ks uI uM u1 p q_mid

def checkD (D : ℕ) : Bool :=
  allRange 0 (min D 7) (checkDI D)

-- Pure-kernel verification split cleanly by D = 6 (by i0) and D = 7..16 (zero native_decide!)
theorem checkDI_6_0 : checkDI 6 0 = true := by decide
theorem checkDI_6_1 : checkDI 6 1 = true := by decide
theorem checkDI_6_2 : checkDI 6 2 = true := by decide
theorem checkDI_6_3 : checkDI 6 3 = true := by decide
set_option maxHeartbeats 1200000 in
theorem checkDI_6_4 : checkDI 6 4 = true := by decide
theorem checkDI_6_5 : checkDI 6 5 = true := by decide
theorem checkDI_6_6 : checkDI 6 6 = true := by decide

theorem checkD_6 : checkD 6 = true := by
  refine allRange_of_forall 0 (min 6 7) (checkDI 6) fun i0 _ hi => ?_
  have : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 ∨ i0 = 3 ∨ i0 = 4 ∨ i0 = 5 ∨ i0 = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDI_6_0
  · exact checkDI_6_1
  · exact checkDI_6_2
  · exact checkDI_6_3
  · exact checkDI_6_4
  · exact checkDI_6_5
  · exact checkDI_6_6

theorem checkD_7 : checkD 7 = true := by decide
theorem checkD_8 : checkD 8 = true := by decide
theorem checkD_9 : checkD 9 = true := by decide
theorem checkD_10 : checkD 10 = true := by decide
theorem checkD_11 : checkD 11 = true := by decide
theorem checkD_12 : checkD 12 = true := by decide
theorem checkD_13 : checkD 13 = true := by decide
theorem checkD_14 : checkD 14 = true := by decide
theorem checkD_15 : checkD 15 = true := by decide
theorem checkD_16 : checkD 16 = true := by decide

theorem checkD_all (D : ℕ) (h6 : 6 ≤ D) (h16 : D ≤ 16) : checkD D = true := by
  have : D = 6 ∨ D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 ∨ D = 11 ∨ D = 12 ∨ D = 13 ∨
      D = 14 ∨ D = 15 ∨ D = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkD_6
  · exact checkD_7
  · exact checkD_8
  · exact checkD_9
  · exact checkD_10
  · exact checkD_11
  · exact checkD_12
  · exact checkD_13
  · exact checkD_14
  · exact checkD_15
  · exact checkD_16

/-- Helper: pure `min` algebra to conclude `tot ≤ 45` without `omega` branching on nested `min`s. -/
lemma min_algebra_tot45
    (D eN u1 eU1 eU0 xp xrest z y u2_D zp_cap pD_xp zrest_cap eU2N_cap xSt qM_D2 cap_u0 ex_u2u0 ySt cap_u1 ex_rem : ℕ)
    (hz1 : z ≤ eU2N_cap) (hz2 : z ≤ min zp_cap pD_xp + zrest_cap)
    (hx1 : xrest ≤ xSt) (hx2 : xrest ≤ qM_D2) (hx3 : xrest ≤ cap_u0 - xp) (hx4 : xrest ≤ ex_u2u0 - eU0 - xp)
    (hzu : z + xrest ≤ u2_D - xp)
    (hy1 : y ≤ ySt) (hy2 : y ≤ cap_u1)
    (hxy1 : xrest + y ≤ cap_u0 - xp) (hxy2 : xrest + y ≤ ex_rem - eU1 - eU0 - xp)
    (htot_deg : 2 * (D + eN + z + u1 + eU1 + xp + xrest + y + eU0) ≤ 17 * D)
    (hbound : min (17 * D / 2)
      (D + eN + u1 + eU1 + eU0 + xp +
        min (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) +
              min (min xSt qM_D2) (min (cap_u0 - xp) (ex_u2u0 - eU0 - xp)) + min ySt cap_u1)
            (u2_D - xp + min ySt cap_u1))
          (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp))
            (u2_D - xp + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp)))) ≤ 45) :
    D + eN + z + u1 + eU1 + xp + xrest + y + eU0 ≤ 45 := by
  have hz_av : z ≤ min eU2N_cap (min zp_cap pD_xp + zrest_cap) := le_min hz1 hz2
  have hx_m : xrest ≤ min (min xSt qM_D2) (min (cap_u0 - xp) (ex_u2u0 - eU0 - xp)) :=
    le_min (le_min hx1 hx2) (le_min hx3 hx4)
  have hy_A : y ≤ min ySt cap_u1 := le_min hy1 hy2
  have hxy_B : xrest + y ≤ min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp) := le_min hxy1 hxy2
  have h1 : z + xrest + y ≤ min eU2N_cap (min zp_cap pD_xp + zrest_cap) +
      min (min xSt qM_D2) (min (cap_u0 - xp) (ex_u2u0 - eU0 - xp)) + min ySt cap_u1 := by omega
  have h2 : z + xrest + y ≤ u2_D - xp + min ySt cap_u1 := by omega
  have h3 : z + xrest + y ≤ min eU2N_cap (min zp_cap pD_xp + zrest_cap) +
      min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp) := by omega
  have h4 : z + xrest + y ≤ u2_D - xp + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp) := by omega
  have hbest : z + xrest + y ≤
      min (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) +
            min (min xSt qM_D2) (min (cap_u0 - xp) (ex_u2u0 - eU0 - xp)) + min ySt cap_u1)
          (u2_D - xp + min ySt cap_u1))
        (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp))
          (u2_D - xp + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp))) :=
    le_min (le_min h1 h2) (le_min h3 h4)
  have hhalf : D + eN + z + u1 + eU1 + xp + xrest + y + eU0 ≤ 17 * D / 2 := by omega
  have hfin : D + eN + z + u1 + eU1 + xp + xrest + y + eU0 ≤ min (17 * D / 2)
      (D + eN + u1 + eU1 + eU0 + xp +
        min (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) +
              min (min xSt qM_D2) (min (cap_u0 - xp) (ex_u2u0 - eU0 - xp)) + min ySt cap_u1)
            (u2_D - xp + min ySt cap_u1))
          (min (min eU2N_cap (min zp_cap pD_xp + zrest_cap) + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp))
            (u2_D - xp + min (cap_u0 - xp) (ex_rem - eU1 - eU0 - xp)))) :=
    le_min hhalf (by omega)
  exact hfin.trans hbound

/-- Helper: finalize `tot ≤ 45` once `checkInner ... = true`, `xrest ≤ xrestStruct ...`, `y ≤ yStruct ...`! -/
lemma finish_checkInner
    (D i0 m2 t3 sV ks uI uM u1 p q_mid q_lo s2 s1 s0 eS0 r eS2S0 eU0 xp xrest eU1 z y : ℕ)
    (huI_part : p + q_mid + q_lo = uI)
    (hU_sum : uI + uM + u1 + (s2 + s1 + s0) = 16 - D)
    (hz_lo : 2 * (uI + uM) ≤ z)
    (hz_N : D + 2 * (m2 + 3 * t3 + (sV - ks)) + z + u1 ≤ D * D)
    (hz_I0 : z ≤ min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
    (hz_p : z ≤ (p * D - xp) + (q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM))
    (hxp_pD : 2 * p + xp ≤ p * D)
    (hz_u2D : z + xp + xrest ≤ (uI + uM) * D)
    (hdeg_u0 : 2 * eU0 + xp + xrest + y ≤ (s2 + s1 + s0) * D)
    (hL2_share : 2 ≤ s2 → p * (s2 - 1) < xp - s1 → s0 = 2 → eS0 = 1 → eS2S0 ≤ max s2 2)
    (hxrest_deg : xrest ≤ (q_mid + q_lo + uM) * (D - 2))
    (hxrest_ex : eU0 + xp + xrest ≤ exC5 (uI + uM + (s2 + s1 + s0)))
    (hxrest_st : xrest ≤ xrestStruct D m2 uM p q_mid q_lo (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    (h9_eU1 : uI + uM + 1 + u1 ≥ 9 → 3 ≤ eU1)
    (heU1_0 : eU1 = 0 → uI + uM + 1 + u1 ≤ 7)
    (heU1_le1 : 3 ≤ u1 → eU1 ≤ 1 → uI + uM + 1 + (u1 - 1) ≤ 7)
    (heU1_3 : u1 = 3 → eU1 ≤ 2 → uI + uM + 1 + 2 ≤ 7)
    (h9_u1K3 : ¬ (uI + u1 = 7 ∧ 1 ≤ t3 ∧ u1 = 2 ∧ eU1 = 1))
    (hdeg_u1 : 2 * eU1 + y ≤ u1 * (D - 1))
    (hy_exU : eU1 + eU0 + xp + xrest + y ≤ exC5 (16 - D))
    (hy_st : y ≤ yStruct u1 eU1 p (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    (htot_deg : 2 * (D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0) ≤ 17 * D) :
    checkInner D i0 m2 t3 sV ks uI uM u1 p q_mid s2 s1 eS0 r eS2S0 eU0 xp eU1 = true →
    D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0 ≤ 45 := by
  intro hchk
  have hqlo_eq : uI - p - q_mid = q_lo := by clear * - huI_part; omega
  have hu0_eq : 16 - D - (uI + uM) - u1 = s2 + s1 + s0 := by clear * - hU_sum; omega
  have hs0_eq : 16 - D - (uI + uM) - u1 - s2 - s1 = s0 := by clear * - hU_sum; omega
  have hcL2 : ((decide (2 ≤ s2) && decide (p * (s2 - 1) < xp - s1)) &&
      decide (s0 = 2) && decide (eS0 = 1) && decide (max s2 2 < eS2S0)) = false := by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hL2_share h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2; clear * - this h; omega
  have hnp1 : ¬ (xp > p * D) := by clear * - hxp_pD; omega
  have hnp2 : ¬ (min (p * i0) (p * D - xp) < 2 * p) := by
    have hp_i0 : 2 * p ≤ p * i0 := by
      have h1 : 2 * (p + q_mid + q_lo + uM) ≤ z := by clear * - huI_part hz_lo; omega
      have h2 : z ≤ p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM := by
        have := Nat.min_le_left (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1))
        clear * - hz_I0 this; omega
      by_cases hp0 : p = 0
      · subst hp0; simp
      · by_cases hi2 : i0 ≥ 2
        · clear * - hi2; nlinarith
        · have hi1 : i0 ≤ 1 := by clear * - hi2; omega
          have hd1 : i0 / 2 = 0 := by clear * - hi1; omega
          have hd2 : (i0 - 1) / 2 = 0 := by clear * - hi1; omega
          have hpi : p * i0 ≤ p := by clear * - hi1; nlinarith
          rw [hd1, hd2] at h2; clear * - h1 h2 hpi hp0; omega
    clear * - hp_i0 hxp_pD; omega
  have hnp3 : ¬ ((s2 + s1 + s0) * D < 2 * eU0) := by clear * - hdeg_u0; omega
  have hnp4 : ¬ ((s2 + s1 + s0) * D - 2 * eU0 < xp) := by clear * - hdeg_u0; omega
  have hnp5 : ¬ (exC5 (uI + uM + (s2 + s1 + s0)) < eU0 + xp) := by clear * - hxrest_ex; omega
  have hcu1_1 : (decide (uI + uM + 1 + u1 ≥ 9) && decide (eU1 < 3)) = false := by
    by_cases h : uI + uM + 1 + u1 ≥ 9
    · have := h9_eU1 h; simp [h]; clear * - this; omega
    · simp [h]
  have hcu1_2 : (decide (eU1 = 0) && decide (uI + uM + 1 + u1 > 7)) = false := by
    by_cases h : eU1 = 0
    · have := heU1_0 h; simp [h]; clear * - this; omega
    · simp [h]
  have hcu1_3 : (decide (u1 ≥ 3) && decide (eU1 ≤ 1) && decide (uI + uM + 1 + (u1 - 1) > 7)) = false := by
    by_cases h1 : u1 ≥ 3
    · by_cases h2 : eU1 ≤ 1
      · have := heU1_le1 h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have hcu1_4 : (decide (u1 = 3) && decide (eU1 ≤ 2) && decide (uI + uM + 1 + 2 > 7)) = false := by
    by_cases h1 : u1 = 3
    · by_cases h2 : eU1 ≤ 2
      · have := heU1_3 h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have hcu1_5 : (decide (uI + u1 = 7) && decide (t3 ≥ 1) && decide (u1 = 2) && decide (eU1 = 1)) = false := by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h9_u1K3 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hnp6 : ¬ (u1 * (D - 1) < 2 * eU1) := by clear * - hdeg_u1; omega
  have hnp7 : ¬ (exC5 (16 - D) < eU1 + eU0 + xp) := by clear * - hy_exU; omega
  have hnp8 : ¬ ((uI + uM) * D < xp + 2 * (uI + uM)) := by clear * - hz_lo hz_u2D; omega
  have hz1 : z ≤ min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
      (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1) := le_min hz_I0 (by clear * - hz_N; omega)
  have hz2 : z ≤ min (p * i0) (p * D - xp) + (q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM) := by
    have hz_a : z ≤ p * i0 + (q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM) := by
      have := Nat.min_le_left (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1))
      clear * - hz_I0 this; omega
    rcases le_total (p * i0) (p * D - xp) with hle | hle
    · rw [min_eq_left hle]; exact hz_a
    · rw [min_eq_right hle]; exact hz_p
  have hx3 : xrest ≤ (s2 + s1 + s0) * D - 2 * eU0 - xp := by clear * - hdeg_u0; omega
  have hx4 : xrest ≤ exC5 (uI + uM + (s2 + s1 + s0)) - eU0 - xp := by clear * - hxrest_ex; omega
  have hzu : z + xrest ≤ (uI + uM) * D - xp := by clear * - hz_u2D; omega
  have hy2 : y ≤ u1 * (D - 1) - 2 * eU1 := by clear * - hdeg_u1; omega
  have hxy1 : xrest + y ≤ (s2 + s1 + s0) * D - 2 * eU0 - xp := by clear * - hdeg_u0; omega
  have hxy2 : xrest + y ≤ exC5 (16 - D) - eU1 - eU0 - xp := by clear * - hy_exU; omega
  unfold checkInner at hchk
  dsimp only at hchk
  rw [hqlo_eq, hs0_eq, hu0_eq] at hchk
  have hchk := pcond_false hnp8 (pcond_false hnp7 (pcond_false hnp6
    (bcond_false hcu1_5 (bcond_false hcu1_4 (bcond_false hcu1_3
    (bcond_false hcu1_2 (bcond_false hcu1_1
    (pcond_false hnp5 (pcond_false hnp4 (pcond_false hnp3
    (pcond_false hnp2 (pcond_false hnp1 (bcond_false hcL2 hchk)))))))))))))
  simp only [decide_eq_true_eq] at hchk
  exact min_algebra_tot45 D (m2 + 3 * t3 + (sV - ks)) u1 eU1 eU0 xp xrest z y
    ((uI + uM) * D) (p * i0) (p * D - xp)
    (q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM)
    (min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
      (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1))
    (xrestStruct D m2 uM p q_mid q_lo (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    ((q_mid + q_lo + uM) * (D - 2)) ((s2 + s1 + s0) * D - 2 * eU0)
    (exC5 (uI + uM + (s2 + s1 + s0)))
    (yStruct u1 eU1 p (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    (u1 * (D - 1) - 2 * eU1) (exC5 (16 - D))
    hz1 hz2 hxrest_st hxrest_deg hx3 hx4 hzu hy_st hy2 hxy1 hxy2 htot_deg hchk

/-- Unpacking lemma: if a concrete tuple satisfies all structural bounds, then `tot ≤ 45`. -/
theorem c5_arith_master
    (D i0 m2 t3 sV ks uI uM u1 p q_mid q_lo s2 s1 s0 eS0 r eS2S0 eU0 xp xrest eU1 z y : ℕ)
    (hD6 : 6 ≤ D) (hD16 : D ≤ 16)
    (hN_sum : i0 + 2 * m2 + 3 * t3 + sV = D)
    (hks : (sV = 0 ∧ ks = 0) ∨ (1 ≤ ks ∧ 3 * ks ≤ sV))
    (haN : i0 + (m2 + t3 + (sV - ks)) ≤ 7)
    (huI_i0 : 0 < uI → 2 ≤ i0)
    (huI_aRest : uI + (m2 + t3 + (sV - ks)) ≤ 7)
    (huM_m2 : 0 < uM → 1 ≤ m2)
    (huM_deg : 2 * uM ≤ 2 * m2 * (D - 2))
    (hu2_le6 : uI + uM ≤ 6)
    (hu2_ts : uI + uM + t3 + (sV - ks) ≤ 7)
    (hU_sum : uI + uM + u1 + (s2 + s1 + s0) = 16 - D)
    (hu1_alpha : uI + uM + 1 + (u1 + 2) / 3 ≤ 7)
    (heU1_hi : eU1 ≤ (if u1 ≤ 1 then 0 else if u1 = 2 then 1 else if u1 = 4 then 3 else u1))
    (huI_part : p + q_mid + q_lo = uI)
    (hqmid_even : 0 < q_mid → i0 % 2 = 0 ∧ 4 ≤ i0)
    (hqlo_i0 : 0 < q_lo → 5 ≤ i0)
    (hz_lo : 2 * (uI + uM) ≤ z)
    (hz_N : D + 2 * (m2 + 3 * t3 + (sV - ks)) + z + u1 ≤ D * D)
    (hz_I0 : z ≤ min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
    (hz_p : z ≤ (p * D - xp) + (q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2) + 2 * uM))
    (hxp_pD : 2 * p + xp ≤ p * D)
    (hz_u2D : z + xp + xrest ≤ (uI + uM) * D)
    (hs2_p : 0 < s2 → 2 ≤ p)
    (hs2_aN : i0 + (m2 + t3 + (sV - ks)) + s2 ≤ 7)
    (hs1_p : 0 < s1 → 1 ≤ p)
    (hs1_alpha : i0 + (m2 + t3 + (sV - ks)) + s2 + (s1 + 2) / 3 ≤ 7)
    (hs0_1 : 1 ≤ s0 → max (p + 1) (p + (m2 + t3 + (sV - ks))) + 1 ≤ 7)
    (hs0_5 : 5 ≤ s0 → max (p + 1) (p + (m2 + t3 + (sV - ks))) + 2 ≤ 7)
    (hu0_1 : 1 ≤ s2 + s1 + s0 → i0 + (m2 + t3 + (sV - ks)) + 1 ≤ 7)
    (hu0_5 : 5 ≤ s2 + s1 + s0 → i0 + (m2 + t3 + (sV - ks)) + 2 ≤ 7)
    (h9_uI6 : ¬ (uI = 6 ∧ (1 ≤ m2 ∨ 1 ≤ t3) ∧ 1 ≤ s0 ∧ q_mid + q_lo ≤ 1))
    (h9_p5t3 : ¬ (5 ≤ p ∧ 1 ≤ t3 ∧ u1 = 1 ∧ 1 ≤ s0))
    (heS0_ex : eS0 ≤ exC5 s0)
    (h9_eS0_1 : p + (m2 + t3 + (sV - ks)) + s0 ≥ 9 → 3 ≤ eS0)
    (h9_eS0_2 : p + 1 + s0 ≥ 9 → 3 ≤ eS0)
    (heS0_0 : eS0 = 0 → max (p + 1) (p + (m2 + t3 + (sV - ks))) + s0 ≤ 7)
    (heS0_noncl : 2 ≤ s0 → eS0 < s0 * (s0 - 1) / 2 → max (p + 1) (p + (m2 + t3 + (sV - ks))) + 2 ≤ 7)
    (heS0_le1 : 3 ≤ s0 → eS0 ≤ 1 → max (p + 1) (p + (m2 + t3 + (sV - ks))) + (s0 - 1) ≤ 7)
    (hr_le : r ≤ (if 0 < s2 then s0 else 0))
    (heS2S0_lo : r ≤ eS2S0)
    (heS2S0_hi : eS2S0 ≤ s2 * r)
    (heU0_lo : eS0 + eS2S0 ≤ eU0)
    (heU0_ex : eU0 ≤ exC5 (s2 + s1 + s0))
    (heU0_sum : eU0 ≤ (if s1 ≤ 1 then 0 else if s1 = 2 then 1 else if s1 = 4 then 3 else s1) + eS0 + s1 * s0 + eS2S0)
    (h9_eU0 : i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0) ≥ 9 → 3 ≤ eU0)
    (heU0_noncl : 2 ≤ s2 + s1 + s0 → eU0 < (s2 + s1 + s0) * (s2 + s1 + s0 - 1) / 2 → i0 + (m2 + t3 + (sV - ks)) + 2 ≤ 7)
    (heU0_0 : eU0 = 0 → i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0) ≤ 7)
    (heU0_le1 : 3 ≤ s2 + s1 + s0 → eU0 ≤ 1 → i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0 - 1) ≤ 7)
    (hK4_s : s2 + s1 + s0 = 4 → eU0 = 6 → s2 ≤ 1 ∧ (s2 = 1 → s1 = 0))
    (hK3_s : s2 + s1 + s0 = 3 → eU0 = 3 → s2 ≤ 1 ∧ (s2 = 1 → s1 = 0))
    (hK2_s : s2 + s1 + s0 = 2 → eU0 = 1 → s2 ≤ 1 ∧ (s2 = 1 → s1 = 0))
    (hdeg_u0 : 2 * eU0 + xp + xrest + y ≤ (s2 + s1 + s0) * D)
    (hxp_lo : 2 * s2 + s1 ≤ xp)
    (hxp_hi : xp ≤ p * s2 + s1)
    (hxp_K4 : s2 + s1 + s0 = 4 → eU0 = 6 → xp ≤ min p (D - 3))
    (hxp_K3 : s2 + s1 + s0 = 3 → eU0 = 3 → xp ≤ (if p = 0 then 0 else max (min p (D - 2)) 3))
    (hxp_K2 : s2 + s1 + s0 = 2 → eU0 = 1 → xp ≤ (if p = 0 then 0 else max (min p (D - 1)) 2))
    (hL2_share : 2 ≤ s2 → p * (s2 - 1) < xp - s1 → s0 = 2 → eS0 = 1 → eS2S0 ≤ max s2 2)
    (hxrest_deg : xrest ≤ (q_mid + q_lo + uM) * (D - 2))
    (hxrest_ex : eU0 + xp + xrest ≤ exC5 (uI + uM + (s2 + s1 + s0)))
    (hxrest_st : xrest ≤ xrestStruct D m2 uM p q_mid q_lo (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    (h9_eU1 : uI + uM + 1 + u1 ≥ 9 → 3 ≤ eU1)
    (heU1_0 : eU1 = 0 → uI + uM + 1 + u1 ≤ 7)
    (heU1_le1 : 3 ≤ u1 → eU1 ≤ 1 → uI + uM + 1 + (u1 - 1) ≤ 7)
    (heU1_3 : u1 = 3 → eU1 ≤ 2 → uI + uM + 1 + 2 ≤ 7)
    (h9_u1K3 : ¬ (uI + u1 = 7 ∧ 1 ≤ t3 ∧ u1 = 2 ∧ eU1 = 1))
    (hdeg_u1 : 2 * eU1 + y ≤ u1 * (D - 1))
    (hy_exU : eU1 + eU0 + xp + xrest + y ≤ exC5 (16 - D))
    (hy_st : y ≤ yStruct u1 eU1 p (s2 + s1 + s0) s2 s1 s0 eU0 r eS2S0 xp)
    (htot_deg : 2 * (D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0) ≤ 17 * D) :
    D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0 ≤ 45 := by
  -- Pre-compute all range bounds & condition witnesses with `clear * -` so `omega` runs in <0.001s each!
  have hi0_hi : i0 ≤ min D 7 := by clear * - hN_sum haN; omega
  have hm2_hi : m2 ≤ (D - i0) / 2 := by clear * - hN_sum; omega
  have ht3_hi : t3 ≤ (D - i0 - 2 * m2) / 3 := by clear * - hN_sum; omega
  have hsV_eq : D - i0 - 2 * m2 - 3 * t3 = sV := by clear * - hN_sum; omega
  have hks_lo : (if sV = 0 then 0 else 1) ≤ ks := by
    rcases hks with ⟨hs0, hk0⟩ | ⟨h1, h2⟩
    · rw [hs0, hk0]; simp
    · rw [if_neg (by clear * - h1 h2; omega)]; exact h1
  have hks_hi : ks ≤ (if sV = 0 then 0 else sV / 3) := by
    rcases hks with ⟨hs0, hk0⟩ | ⟨h1, h2⟩
    · rw [hs0, hk0]; simp
    · rw [if_neg (by clear * - h1 h2; omega)]; clear * - h1 h2; omega
  have hnaN : ¬ (i0 + (m2 + t3 + (sV - ks)) > 7) := by clear * - haN; omega
  have huI_hi : uI ≤ min (min 6 (16 - D)) (7 - (m2 + t3 + (sV - ks))) := by
    clear * - hu2_le6 hU_sum huI_aRest; omega
  have hcond1 : (decide (0 < uI) && decide (i0 < 2)) = false := by
    by_cases h : 0 < uI
    · have := huI_i0 h; simp [h, show ¬ i0 < 2 by clear * - this; omega]
    · simp [h]
  have huM_hi : uM ≤ min (6 - uI) (16 - D - uI) := by clear * - hu2_le6 hU_sum; omega
  have hcond2 : (decide (0 < uM) && decide (m2 = 0)) = false := by
    by_cases h : 0 < uM
    · have := huM_m2 h; simp [h, show m2 ≠ 0 by clear * - this; omega]
    · simp [h]
  have hnuM_deg : ¬ (2 * uM > 2 * m2 * (D - 2)) := by clear * - huM_deg; omega
  have hnu2_ts : ¬ (uI + uM + t3 + (sV - ks) > 7) := by clear * - hu2_ts; omega
  have hu1_hi : u1 ≤ 16 - D - (uI + uM) := by clear * - hU_sum; omega
  have hnu1_a : ¬ (uI + uM + 1 + (u1 + 2) / 3 > 7) := by clear * - hu1_alpha; omega
  have hcond3 : (decide (uI + uM + 1 + u1 ≥ 9) &&
      decide ((if u1 ≤ 1 then 0 else if u1 = 2 then 1 else if u1 = 4 then 3 else u1) < 3)) = false := by
    by_cases h : uI + uM + 1 + u1 ≥ 9
    · have := h9_eU1 h; simp [h]; clear * - this heU1_hi; omega
    · simp [h]
  have hp_hi : p ≤ uI := by clear * - huI_part; omega
  have hqmid_le : q_mid ≤ (if (decide (i0 % 2 = 0) && decide (4 ≤ i0)) = true then uI - p else 0) := by
    by_cases h : 0 < q_mid
    · obtain ⟨he, h4⟩ := hqmid_even h; simp [he, h4]; clear * - huI_part; omega
    · clear * - h; omega
  have hqlo_eq : uI - p - q_mid = q_lo := by clear * - huI_part; omega
  have hcond4 : (decide (i0 ≤ 4) && decide (0 < q_lo)) = false := by
    by_cases h : 0 < q_lo
    · have := hqlo_i0 h; simp [h, show ¬ i0 ≤ 4 by clear * - this; omega]
    · simp [h]
  have hcond5 : (decide (i0 = 2) && decide (0 < q_mid)) = false := by
    by_cases h : 0 < q_mid
    · have := (hqmid_even h).2; simp [h, show i0 ≠ 2 by clear * - this; omega]
    · simp [h]
  have hu0_eq : 16 - D - (uI + uM) - u1 = s2 + s1 + s0 := by clear * - hU_sum; omega
  have hs0_eq : 16 - D - (uI + uM) - u1 - s2 - s1 = s0 := by clear * - hU_sum; omega
  have hnDD : ¬ (D * D < D + 2 * (m2 + 3 * t3 + (sV - ks)) + u1) := by clear * - hz_N; omega
  have hnzN : ¬ (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1 < 2 * (uI + uM)) := by clear * - hz_N hz_lo; omega
  have hneU2N : ¬ (min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
      (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1) < 2 * (uI + uM)) := by
    have h1 : 2 * (uI + uM) ≤ min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM :=
      hz_lo.trans hz_I0
    have h2 : 2 * (uI + uM) ≤ D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1 := by clear * - hz_N hz_lo; omega
    have := le_min h1 h2; clear * - this; omega
  by_cases hquick : min (17 * D / 2) (D + (m2 + 3 * t3 + (sV - ks)) +
      min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
        (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1) + u1 + exC5 (16 - D)) ≤ 45
  · have h1 : z ≤ min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
        (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1) := le_min hz_I0 (by clear * - hz_N; omega)
    have h2 : D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0 ≤ 17 * D / 2 := by
      clear * - htot_deg; omega
    have h3 : D + (m2 + 3 * t3 + (sV - ks)) + z + u1 + eU1 + xp + xrest + y + eU0 ≤
        D + (m2 + 3 * t3 + (sV - ks)) +
        min (min (p * i0 + q_mid * (i0 / 2) + q_lo * ((i0 - 1) / 2)) (i0 * (D - 1)) + 2 * uM)
          (D * D - D - 2 * (m2 + 3 * t3 + (sV - ks)) - u1) + u1 + exC5 (16 - D) := by
      clear * - h1 hy_exU; omega
    exact (le_min h2 h3).trans hquick
  have hs2_hi : s2 ≤ min (16 - D - (uI + uM) - u1) (7 - (i0 + (m2 + t3 + (sV - ks)))) := by
    clear * - hU_sum hs2_aN; omega
  have hcs2 : (decide (0 < s2) && decide (p < 2)) = false := by
    by_cases h : 0 < s2
    · have := hs2_p h; simp [h, show ¬ p < 2 by clear * - this; omega]
    · simp [h]
  have hs1_hi : s1 ≤ 16 - D - (uI + uM) - u1 - s2 := by clear * - hU_sum; omega
  have hcs1 : (decide (0 < s1) && decide (p < 1)) = false := by
    by_cases h : 0 < s1
    · have := hs1_p h; simp [h, show ¬ p < 1 by clear * - this; omega]
    · simp [h]
  have hns1_a : ¬ (i0 + (m2 + t3 + (sV - ks)) + s2 + (s1 + 2) / 3 > 7) := by clear * - hs1_alpha; omega
  have hcs0_1 : (decide (1 ≤ s0) && decide (max (p + 1) (p + (m2 + t3 + (sV - ks))) + 1 > 7)) = false := by
    by_cases h : 1 ≤ s0
    · have := hs0_1 h; simp [h]; clear * - this; omega
    · simp [h]
  have hcs0_5 : (decide (5 ≤ s0) && decide (max (p + 1) (p + (m2 + t3 + (sV - ks))) + 2 > 7)) = false := by
    by_cases h : 5 ≤ s0
    · have := hs0_5 h; simp [h]; clear * - this; omega
    · simp [h]
  have hcu0_1 : (decide (1 ≤ 16 - D - (uI + uM) - u1) && decide (i0 + (m2 + t3 + (sV - ks)) + 1 > 7)) = false := by
    rw [hu0_eq]; by_cases h : 1 ≤ s2 + s1 + s0
    · have := hu0_1 h; simp [h]; clear * - this; omega
    · simp [h]
  have hcu0_5 : (decide (5 ≤ 16 - D - (uI + uM) - u1) && decide (i0 + (m2 + t3 + (sV - ks)) + 2 > 7)) = false := by
    rw [hu0_eq]; by_cases h : 5 ≤ s2 + s1 + s0
    · have := hu0_5 h; simp [h]; clear * - this; omega
    · simp [h]
  have hc9_1 : (decide (uI = 6) && (decide (1 ≤ m2) || decide (1 ≤ t3)) && decide (1 ≤ s0) && decide (q_mid + q_lo ≤ 1)) = false := by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h9_uI6 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hc9_2 : (decide (5 ≤ p) && decide (1 ≤ t3) && decide (u1 = 1) && decide (1 ≤ s0)) = false := by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h9_p5t3 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hceS0_1 : (decide (p + (m2 + t3 + (sV - ks)) + s0 ≥ 9) && decide (eS0 < 3)) = false := by
    by_cases h : p + (m2 + t3 + (sV - ks)) + s0 ≥ 9
    · have := h9_eS0_1 h; simp [h]; clear * - this; omega
    · simp [h]
  have hceS0_2 : (decide (p + 1 + s0 ≥ 9) && decide (eS0 < 3)) = false := by
    by_cases h : p + 1 + s0 ≥ 9
    · have := h9_eS0_2 h; simp [h]; clear * - this; omega
    · simp [h]
  have hceS0_3 : (decide (eS0 = 0) && decide (max (p + 1) (p + (m2 + t3 + (sV - ks))) + s0 > 7)) = false := by
    by_cases h : eS0 = 0
    · have := heS0_0 h; simp [h]; clear * - this; omega
    · simp [h]
  have hceS0_4 : (decide (2 ≤ s0) && decide (eS0 < s0 * (s0 - 1) / 2) &&
      decide (max (p + 1) (p + (m2 + t3 + (sV - ks))) + 2 > 7)) = false := by
    by_cases h1 : 2 ≤ s0
    · by_cases h2 : eS0 < s0 * (s0 - 1) / 2
      · have := heS0_noncl h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have hceS0_5 : (decide (3 ≤ s0) && decide (eS0 ≤ 1) &&
      decide (max (p + 1) (p + (m2 + t3 + (sV - ks))) + (s0 - 1) > 7)) = false := by
    by_cases h1 : 3 ≤ s0
    · by_cases h2 : eS0 ≤ 1
      · have := heS0_le1 h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have heU0_hi : eU0 ≤ min (exC5 (s2 + s1 + s0))
      ((if s1 ≤ 1 then 0 else if s1 = 2 then 1 else if s1 = 4 then 3 else s1) + eS0 + s1 * s0 + eS2S0) :=
    le_min heU0_ex heU0_sum
  have hceU0_1 : (decide (i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0) ≥ 9) && decide (eU0 < 3)) = false := by
    by_cases h : i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0) ≥ 9
    · have := h9_eU0 h; simp [h]; clear * - this; omega
    · simp [h]
  have hceU0_2 : (decide (2 ≤ s2 + s1 + s0) && decide (eU0 < (s2 + s1 + s0) * (s2 + s1 + s0 - 1) / 2) &&
      decide (i0 + (m2 + t3 + (sV - ks)) + 2 > 7)) = false := by
    by_cases h1 : 2 ≤ s2 + s1 + s0
    · by_cases h2 : eU0 < (s2 + s1 + s0) * (s2 + s1 + s0 - 1) / 2
      · have := heU0_noncl h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have hceU0_3 : (decide (eU0 = 0) && decide (i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0) > 7)) = false := by
    by_cases h : eU0 = 0
    · have := heU0_0 h; simp [h]; clear * - this; omega
    · simp [h]
  have hceU0_4 : (decide (3 ≤ s2 + s1 + s0) && decide (eU0 ≤ 1) &&
      decide (i0 + (m2 + t3 + (sV - ks)) + (s2 + s1 + s0 - 1) > 7)) = false := by
    by_cases h1 : 3 ≤ s2 + s1 + s0
    · by_cases h2 : eU0 ≤ 1
      · have := heU0_le1 h1 h2; simp [h1, h2]; clear * - this; omega
      · simp [h1, h2]
    · simp [h1]
  have hceU0_K4 : (decide (s2 + s1 + s0 = 4) && decide (eU0 = 6) &&
      (decide (1 < s2) || decide (s2 = 1) && decide (0 < s1))) = false := by
    by_cases h1 : s2 + s1 + s0 = 4
    · by_cases h2 : eU0 = 6
      · have ⟨ha, hb⟩ := hK4_s h1 h2; simp only [h1, h2, decide_true, Bool.true_and, Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]; refine ⟨by clear * - ha; omega, ?_⟩
        by_cases hs : s2 = 1
        · right; have := hb hs; clear * - this; omega
        · left; exact hs
      · simp [h1, h2]
    · simp [h1]
  have hceU0_K3 : (decide (s2 + s1 + s0 = 3) && decide (eU0 = 3) &&
      (decide (1 < s2) || decide (s2 = 1) && decide (0 < s1))) = false := by
    by_cases h1 : s2 + s1 + s0 = 3
    · by_cases h2 : eU0 = 3
      · have ⟨ha, hb⟩ := hK3_s h1 h2; simp only [h1, h2, decide_true, Bool.true_and, Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]; refine ⟨by clear * - ha; omega, ?_⟩
        by_cases hs : s2 = 1
        · right; have := hb hs; clear * - this; omega
        · left; exact hs
      · simp [h1, h2]
    · simp [h1]
  have hceU0_K2 : (decide (s2 + s1 + s0 = 2) && decide (eU0 = 1) &&
      (decide (1 < s2) || decide (s2 = 1) && decide (0 < s1))) = false := by
    by_cases h1 : s2 + s1 + s0 = 2
    · by_cases h2 : eU0 = 1
      · have ⟨ha, hb⟩ := hK2_s h1 h2; simp only [h1, h2, decide_true, Bool.true_and, Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]; refine ⟨by clear * - ha; omega, ?_⟩
        by_cases hs : s2 = 1
        · right; have := hb hs; clear * - this; omega
        · left; exact hs
      · simp [h1, h2]
    · simp [h1]
  have hnu0D : ¬ ((s2 + s1 + s0) * D < 2 * eU0) := by clear * - hdeg_u0; omega
  have hxp_le : xp ≤ min (min (if (decide (s2 + s1 + s0 = 4) && decide (eU0 = 6)) = true then min (p * s2 + s1) (min p (D - 3))
      else if (decide (s2 + s1 + s0 = 3) && decide (eU0 = 3)) = true then min (p * s2 + s1) (if p = 0 then 0 else max (min p (D - 2)) 3)
      else if (decide (s2 + s1 + s0 = 2) && decide (eU0 = 1)) = true then min (p * s2 + s1) (if p = 0 then 0 else max (min p (D - 1)) 2)
      else p * s2 + s1) (p * (D - 2))) ((s2 + s1 + s0) * D - 2 * eU0) := by
    have hxp_pD2 : xp ≤ p * (D - 2) := by
      have : p * (D - 2) = p * D - 2 * p := by rw [Nat.mul_sub]; ring_nf
      clear * - this hxp_pD; omega
    have hxp_k : xp ≤ (if (decide (s2 + s1 + s0 = 4) && decide (eU0 = 6)) = true then min (p * s2 + s1) (min p (D - 3))
        else if (decide (s2 + s1 + s0 = 3) && decide (eU0 = 3)) = true then min (p * s2 + s1) (if p = 0 then 0 else max (min p (D - 2)) 3)
        else if (decide (s2 + s1 + s0 = 2) && decide (eU0 = 1)) = true then min (p * s2 + s1) (if p = 0 then 0 else max (min p (D - 1)) 2)
        else p * s2 + s1) := by
      by_cases h4 : (decide (s2 + s1 + s0 = 4) && decide (eU0 = 6)) = true
      · rw [if_pos h4]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        exact le_min hxp_hi (hxp_K4 h4.1 h4.2)
      · rw [if_neg h4]
        by_cases h3 : (decide (s2 + s1 + s0 = 3) && decide (eU0 = 3)) = true
        · rw [if_pos h3]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          exact le_min hxp_hi (hxp_K3 h3.1 h3.2)
        · rw [if_neg h3]
          by_cases h2 : (decide (s2 + s1 + s0 = 2) && decide (eU0 = 1)) = true
          · rw [if_pos h2]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            exact le_min hxp_hi (hxp_K2 h2.1 h2.2)
          · rw [if_neg h2]; exact hxp_hi
    exact le_min (le_min hxp_k hxp_pD2) (by clear * - hdeg_u0; omega)
  -- Now unpack checkD -> checkInner with ZERO `omega` calls!
  have hD := checkD_all D hD6 hD16
  unfold checkD at hD
  have hi0 := allRange_spec _ _ _ hD i0 (Nat.zero_le _) hi0_hi
  unfold checkDI at hi0
  have hm2 := allRange_spec _ _ _ hi0 m2 (Nat.zero_le _) hm2_hi
  have ht3 := allRange_spec _ _ _ hm2 t3 (Nat.zero_le _) ht3_hi
  dsimp only at ht3
  rw [hsV_eq] at ht3
  have hks' := pcond_false hnaN (allRange_spec _ _ _ ht3 ks hks_lo hks_hi)
  have huI := bcond_false hcond1 (allRange_spec _ _ _ hks' uI (Nat.zero_le _) huI_hi)
  have huM := pcond_false hnu2_ts (pcond_false hnuM_deg (bcond_false hcond2
    (allRange_spec _ _ _ huI uM (Nat.zero_le _) huM_hi)))
  have hu1 := bcond_false hcond3 (pcond_false hnu1_a (allRange_spec _ _ _ huM u1 (Nat.zero_le _) hu1_hi))
  have hp := allRange_spec _ _ _ hu1 p (Nat.zero_le _) hp_hi
  have hqmid := allRange_spec _ _ _ hp q_mid (Nat.zero_le _) hqmid_le
  rw [hqlo_eq] at hqmid
  have hqmid := bcond_false hcond5 (bcond_false hcond4 hqmid)
  unfold checkTuple at hqmid
  dsimp only at hqmid
  rw [hqlo_eq] at hqmid
  have hqmid := pcond_false hquick (pcond_false hneU2N (pcond_false hnzN (pcond_false hnDD hqmid)))
  have hs2 := bcond_false hcs2 (allRange_spec _ _ _ hqmid s2 (Nat.zero_le _) hs2_hi)
  have hs1 := bcond_false hcs1 (allRange_spec _ _ _ hs2 s1 (Nat.zero_le _) hs1_hi)
  rw [hs0_eq] at hs1
  have hs1 := bcond_false hc9_2 (bcond_false hc9_1 (bcond_false hcu0_5
    (bcond_false hcu0_1 (bcond_false hcs0_5 (bcond_false hcs0_1 (pcond_false hns1_a hs1))))))
  have heS0 := bcond_false hceS0_5 (bcond_false hceS0_4 (bcond_false hceS0_3
    (bcond_false hceS0_2 (bcond_false hceS0_1 (allRange_spec _ _ _ hs1 eS0 (Nat.zero_le _) heS0_ex)))))
  have hr' := allRange_spec _ _ _ heS0 r (Nat.zero_le _) hr_le
  have heS2S0' := allRange_spec _ _ _ hr' eS2S0 heS2S0_lo heS2S0_hi
  rw [hu0_eq] at heS2S0'
  have heU0' := pcond_false hnu0D (bcond_false hceU0_K2 (bcond_false hceU0_K3
    (bcond_false hceU0_K4 (bcond_false hceU0_4 (bcond_false hceU0_3
    (bcond_false hceU0_2 (bcond_false hceU0_1 (allRange_spec _ _ _ heS2S0' eU0 heU0_lo heU0_hi))))))))
  have hxp' := allRange_spec _ _ _ heU0' xp hxp_lo hxp_le
  have heU1' := allRange_spec _ _ _ hxp' eU1 (Nat.zero_le _) heU1_hi
  exact finish_checkInner D i0 m2 t3 sV ks uI uM u1 p q_mid q_lo s2 s1 s0 eS0 r eS2S0 eU0 xp xrest eU1 z y
    huI_part hU_sum hz_lo hz_N hz_I0 hz_p hxp_pD hz_u2D hdeg_u0 hL2_share hxrest_deg hxrest_ex hxrest_st
    h9_eU1 heU1_0 heU1_le1 heU1_3 h9_u1K3 hdeg_u1 hy_exU hy_st htot_deg heU1'

end R3OddSmall
