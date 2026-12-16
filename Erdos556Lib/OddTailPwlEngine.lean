module

public import Erdos556Lib.OddTailCoupling

@[expose] public section

/-!
# Exact O(k) Pure-Kernel Piecewise-Linear Certificate Verification Engine (`k = 14..79`)

Verifies any piecewise-linear upper-bound schedule `PwlCert` using **pure Lean kernel reduction**
(`decide +kernel` with the standard axioms).

Kernel-speed architecture (all proved 100% sound in Lean):
1. Pure `Init` `Nat.ble`/`Nat.beq`/`nmin`/`nmax` arithmetic throughout the executable checker
   (zero Mathlib `LinearOrder`/`Min`/`Max`/`Decidable` typeclass overhead inside `decide +kernel`).
2. `allDown` / `allStepDown` (counting down on the structural `Nat` parameter, zero call-by-name
   `lo + 1 + 1 + ...` thunk accumulation) + `forceNat` strict forcing of `n_lo`, `const`, `rate`.
3. Exact O(1) closed-form `diagSumFast L w = diagSum L w`.
4. Exact fast `resBoundFast` (`O(1)` for `t = 0`, `t ≥ 2`, and `t = 1` with `useO1W1`; `h`-step sum
   matching `resBound` for `t = 1` exact).
5. `Mpwl c n / n` monotonicity in `O(segs.length)` multiplications -> full superadditivity.
6. Exact piecewise-convex endpoint theorem (`c₂ ∈ {0, 1}`): checking only endpoints and shifted
   knots proves `(8)` (paths) and `(9)` (separators) for every integer `n` in each linear segment.
7. Witnessed `O(k)` 3-number coupling verification (`F0`, `Fmax`, `Fmid`).
-/

namespace OddTail556

open Finset SimpleGraph
open scoped Classical

/-! ## 1. Pure-Init Kernel Primitives & Exact Equalities -/

def nmin (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

def nmax (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

def forceNat (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

lemma forceNat_eq (x : ℕ) (f : ℕ → Bool) : forceNat x f = f x := by
  cases x <;> rfl

lemma ble_eq_true_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by
  rw [Nat.ble_eq]

lemma beq_eq_true_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]

lemma nat_beq_self (a : ℕ) : Nat.beq a a = true :=
  (beq_eq_true_iff a a).mpr rfl

lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · dsimp only
    have hlt : b < a := by
      have : ¬ a ≤ b := fun hle => by rw [(ble_eq_true_iff a b).mpr hle] at h; cases h
      omega
    exact (Nat.min_eq_right (by omega)).symm
  · dsimp only
    exact (Nat.min_eq_left ((ble_eq_true_iff a b).mp h)).symm

lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b
  · dsimp only
    have hlt : b < a := by
      have : ¬ a ≤ b := fun hle => by rw [(ble_eq_true_iff a b).mpr hle] at h; cases h
      omega
    exact (Nat.max_eq_left (by omega)).symm
  · dsimp only
    exact (Nat.max_eq_right ((ble_eq_true_iff a b).mp h)).symm

def qcapFast (z L β : ℕ) : ℕ :=
  match Nat.beq L 0 with
  | true => z
  | false => β * (z / L) + nmin β (z % L)

lemma qcapFast_eq (z L β : ℕ) : qcapFast z L β = Qcap z L β := by
  unfold qcapFast Qcap
  cases h : Nat.beq L 0
  · have hne : L ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at h; cases h
    simp [hne, nmin_eq]
  · simp [Nat.beq_eq.mp h]

def fgFast (k n : ℕ) : ℕ :=
  match Nat.ble n (2 * k) with
  | true => n * (n - 1) / 2
  | false =>
    match Nat.ble (4 * k) n with
    | true => n * n / 4
    | false => k * (2 * k - 1) + (n - 2 * k + 1) * (n - 2 * k) / 2

lemma fgFast_eq (k n : ℕ) : fgFast k n = fg k n := by
  unfold fgFast fg
  cases h1 : Nat.ble n (2 * k)
  · have hn1 : ¬ n ≤ 2 * k := fun h => by rw [Nat.ble_eq.mpr h] at h1; cases h1
    simp only [hn1, ↓reduceIte]
    cases h2 : Nat.ble (4 * k) n
    · have hn2 : n < 4 * k := by
        have : ¬ 4 * k ≤ n := fun h => by rw [Nat.ble_eq.mpr h] at h2; cases h2
        omega
      simp [hn2]
    · have hn2 : ¬ n < 4 * k := by have := Nat.ble_eq.mp h2; omega
      simp [hn2]
  · simp [Nat.ble_eq.mp h1]

def FkFast (k M_N s : ℕ) : ℕ :=
  match Nat.beq s 0 with
  | true => M_N
  | false =>
    let r := 8 * k + 1 - s
    s * s / 4 + r + fgFast k r + (5 * k + 1 - s) * (s - 4 * k)

lemma FkFast_eq (k M_N s : ℕ) : FkFast k M_N s = Fk k M_N s := by
  unfold FkFast Fk
  cases h : Nat.beq s 0
  · have hne : s ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at h; cases h
    simp [hne, fgFast_eq]
  · simp [Nat.beq_eq.mp h]

/-- Exact O(1) closed form for `diagSum L w = ∑ i ∈ range L, Qcap (i + 1) w 2`. -/
def diagSumFast (L w : ℕ) : ℕ :=
  let Q := L / w
  let R := L % w
  Q * (w * Q + w - 1) + match Nat.beq R 0 with | true => 0 | false => R * (2 * Q + 2) - 1

lemma diagSumFast_eq_diagSum {L w : ℕ} (hw : 2 ≤ w) :
    diagSumFast L w = diagSum L w := by
  rw [← sum_Qcap_two_eq_diagSum L hw]
  induction L with
  | zero => unfold diagSumFast; simp
  | succ L ih =>
    rw [sum_range_succ, ← ih]
    unfold diagSumFast
    set Q := L / w
    set R := L % w
    have hdiv : w * Q + R = L := Nat.div_add_mod L w
    have hRlt : R < w := Nat.mod_lt L (by omega)
    have hw0 : w ≠ 0 := by omega
    by_cases hwrap : R + 1 < w
    · have hQ1 : (L + 1) / w = Q := by
        have h1 : L + 1 = R + 1 + w * Q := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hwrap, zero_add]
      have hR1 : (L + 1) % w = R + 1 := by
        have h1 : L + 1 = R + 1 + w * Q := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
      have hQcap : Qcap (L + 1) w 2 = 2 * Q + min 2 (R + 1) := by
        unfold Qcap; simp [hw0, hQ1, hR1]
      dsimp only
      rw [hQ1, hR1, hQcap]
      have hbeq1 : Nat.beq (R + 1) 0 = false := by
        cases h : Nat.beq (R + 1) 0
        · rfl
        · exfalso; have := Nat.beq_eq.mp h; omega
      rw [hbeq1]
      by_cases hR0 : R = 0
      · rw [hR0]; simp only [add_zero, zero_add]
        have hmin : min 2 1 = 1 := rfl
        rw [hmin]; omega
      · have hbeq0 : Nat.beq R 0 = false := by
          cases h : Nat.beq R 0
          · rfl
          · exfalso; exact hR0 (Nat.beq_eq.mp h)
        rw [hbeq0]; dsimp only
        have hmin : min 2 (R + 1) = 2 := Nat.min_eq_left (by omega)
        rw [hmin]
        have hge : 1 ≤ R * (2 * Q + 2) := by
          have : 1 ≤ R := by omega
          have : 1 ≤ 2 * Q + 2 := by omega
          nlinarith
        have hstep : (R + 1) * (2 * Q + 2) = R * (2 * Q + 2) + (2 * Q + 2) := by ring
        rw [hstep, Nat.sub_add_comm hge]
        omega
    · have hRw : R + 1 = w := by omega
      have hLw : L + 1 = w * (Q + 1) := by nlinarith
      have hQ1 : (L + 1) / w = Q + 1 := by rw [hLw, Nat.mul_div_right _ (by omega)]
      have hR1 : (L + 1) % w = 0 := by rw [hLw, Nat.mul_mod_right]
      have hQcap : Qcap (L + 1) w 2 = 2 * (Q + 1) := by
        unfold Qcap; simp [hw0, hQ1, hR1]
      dsimp only
      rw [hQ1, hR1, hQcap]
      have hbeq0 : Nat.beq R 0 = false := by
        cases h : Nat.beq R 0
        · rfl
        · exfalso; have := Nat.beq_eq.mp h; omega
      rw [hbeq0]
      simp only [add_zero]
      have hge1 : 1 ≤ w * Q + w := by nlinarith
      have hge2 : 1 ≤ w * (Q + 1) + w := by nlinarith
      have hge3 : 1 ≤ R * (2 * Q + 2) := by
        have : 1 ≤ R := by omega
        nlinarith
      zify [hge1, hge2, hge3]
      have hRwZ : (R : ℤ) + 1 = w := by exact_mod_cast hRw
      nlinarith

/-- Fast recursive `∑ f ∈ range h, Qcap z (D0 + h - f) D0`. -/
def qcapSum (z D0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => qcapSum z D0 h + qcapFast z (D0 + h + 1) D0

lemma qcapSum_eq (z D0 h : ℕ) :
    qcapSum z D0 h = ∑ f ∈ range h, Qcap z (D0 + h - f) D0 := by
  induction h with
  | zero => simp [qcapSum]
  | succ h ih =>
    rw [qcapSum, ih, qcapFast_eq, sum_range_succ']
    have hsub : ∀ f, D0 + (h + 1) - (f + 1) = D0 + h - f := fun f => by omega
    simp only [hsub, Nat.sub_zero, Nat.add_assoc]

/-- Fast reserved-edge upper bound matching `resBound`. -/
def resBoundFast (k t j H h p : ℕ) (useO1W1 : Bool) : ℕ :=
  let z := p + 1
  match Nat.beq t 0 with
  | true => z * (H / 2 + 1)
  | false =>
    match Nat.ble 2 t with
    | true => z * (h / 2 + 3)
    | false =>
      match useO1W1 with
      | true => (2 * t + j + h) * z
      | false =>
        let D0 := p + 3 + t + j - (2 * k + 1)
        (2 * t + j) * z + qcapSum z D0 h

lemma resBound_le_fast {k t j H h p : ℕ} (useO1W1 : Bool)
    (hh : if t = 0 then h = H ∧ H % 2 = 0 else h = H ∨ h = H + 1)
    (hp : t = 0 ∨ 2 * k + 1 - t - j ≤ p) :
    resBound k t j H h p ≤ resBoundFast k t j H h p useO1W1 := by
  unfold resBoundFast
  by_cases ht0 : t = 0
  · subst ht0; simp [resBound]
  · have hbeq0 : Nat.beq t 0 = false := by
      cases hb : Nat.beq t 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) ht0
    rw [hbeq0]
    by_cases ht2 : 2 ≤ t
    · rw [Nat.ble_eq.mpr ht2]
      unfold resBound
      have ht1 : t ≠ 1 := by omega
      simp only [ht0, ht1, ↓reduceIte]
      exact Nat.min_le_right _ _
    · have hble2 : Nat.ble 2 t = false := by
        cases hb : Nat.ble 2 t
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) ht2
      rw [hble2]
      have ht1 : t = 1 := by omega
      cases useO1W1
      · unfold resBound
        simp only [ht1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
        rw [qcapSum_eq]
      · have hsz := resBound_le_sz (k := k) (t := t) (j := j) (H := H) (h := h) (p := p) hh hp
        simpa [ht0] using hsz

/-! ## 2. Total Countdown Quantifiers (Zero Call-by-Name Chains) -/

def allDown (lo : ℕ) (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | count + 1 => P (lo + count) && allDown lo P count

lemma allDown_sound {lo count : ℕ} {P : ℕ → Bool}
    (h : allDown lo P count = true) :
    ∀ n, lo ≤ n → n < lo + count → P n = true := by
  induction count with
  | zero => intro n h1 h2; omega
  | succ c ih =>
    simp only [allDown, Bool.and_eq_true] at h
    intro n h1 h2
    by_cases heq : n = lo + c
    · exact heq ▸ h.1
    · exact ih h.2 n h1 (by omega)

def allRange (lo hi : ℕ) (P : ℕ → Bool) : Bool :=
  match Nat.ble (hi + 1) lo with
  | true => true
  | false => allDown lo P (hi - lo + 1)

lemma allRange_sound {lo hi : ℕ} {P : ℕ → Bool}
    (h : allRange lo hi P = true) :
    ∀ n, lo ≤ n → n ≤ hi → P n = true := by
  intro n h1 h2
  unfold allRange at h
  have hble : Nat.ble (hi + 1) lo = false := by
    cases hb : Nat.ble (hi + 1) lo
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hble] at h
  exact allDown_sound h n h1 (by omega)

def allStepDown (lo step : ℕ) (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | count + 1 => P (lo + step * count) && allStepDown lo step P count

lemma allStepDown_sound {lo step count : ℕ} {P : ℕ → Bool}
    (h : allStepDown lo step P count = true) :
    ∀ i < count, P (lo + step * i) = true := by
  induction count with
  | zero => intro i hi; omega
  | succ c ih =>
    simp only [allStepDown, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = c
    · exact heq ▸ h.1
    · exact ih h.2 i (by omega)

def allStep (lo hi step : ℕ) (P : ℕ → Bool) : Bool :=
  match Nat.ble (hi + 1) lo || Nat.beq step 0 with
  | true => true
  | false => allStepDown lo step P ((hi - lo) / step + 1)

lemma allStep_sound {lo hi step : ℕ} {P : ℕ → Bool} (hstep : 1 ≤ step)
    (h : allStep lo hi step P = true) :
    ∀ n, lo ≤ n → n ≤ hi → (n - lo) % step = 0 → P n = true := by
  intro n h1 h2 hmod
  unfold allStep at h
  have hble : Nat.ble (hi + 1) lo = false := by
    cases hb : Nat.ble (hi + 1) lo
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  have hbeq : Nat.beq step 0 = false := by
    cases hb : Nat.beq step 0
    · rfl
    · exfalso; have := Nat.beq_eq.mp hb; omega
  rw [hble, hbeq, Bool.false_or] at h
  let i := (n - lo) / step
  have hi_lt : i < (hi - lo) / step + 1 := by
    have : (n - lo) / step ≤ (hi - lo) / step := Nat.div_le_div_right (by omega)
    omega
  have hn_eq : lo + step * i = n := by
    have hdiv := Nat.div_add_mod (n - lo) step
    dsimp only [i]; omega
  rw [← hn_eq]
  exact allStepDown_sound h i hi_lt

/-! ## 3. Piecewise-Linear Schedule `PwlCert` & Superadditivity -/

/-- One linear segment `(lo, hi]` of a piecewise-linear bound `Mpwl`, with literal `segLo`. -/
structure PwlSeg where
  hi : ℕ
  segLo : ℕ
  slope : ℕ
  hBip : ℕ
  triMode : ℕ
  hTri1 : ℕ
  hTri2 : ℕ
  hT2 : ℕ
  hT3 : ℕ
  hT4 : ℕ
  hT5 : ℕ
  hT6 : ℕ
  useO1W1 : Bool
  deriving DecidableEq, Repr

/-- Complete PWL certificate for a single odd order parameter `k`. -/
structure PwlCert where
  k : ℕ
  B : ℕ
  Fmax : ℕ
  Fmid : ℕ
  knots : List ℕ
  segs : List PwlSeg
  deriving DecidableEq, Repr

/-- Evaluate the piecewise-linear function on `n ≥ lo` starting from `(lo, val)`. -/
def evalSegs (lo val : ℕ) : List PwlSeg → ℕ → ℕ
  | [], _ => val
  | s :: rest, n =>
    match Nat.ble n s.hi with
    | true => val + s.slope * (n - lo)
    | false => evalSegs s.hi (val + s.slope * (s.hi - lo)) rest n

/-- Complete piecewise-linear edge-count upper bound `Mpwl c n`. -/
def Mpwl (c : PwlCert) (n : ℕ) : ℕ :=
  match Nat.ble (4 * c.k) n with
  | true => evalSegs (4 * c.k) (4 * c.k * c.k + c.B) c.segs n
  | false => fgFast c.k n

lemma evalSegs_le {lo val : ℕ} {s : PwlSeg} {rest : List PwlSeg} {n : ℕ} (h : n ≤ s.hi) :
    evalSegs lo val (s :: rest) n = val + s.slope * (n - lo) := by
  simp [evalSegs, Nat.ble_eq.mpr h]

lemma evalSegs_gt {lo val : ℕ} {s : PwlSeg} {rest : List PwlSeg} {n : ℕ} (h : s.hi < n) :
    evalSegs lo val (s :: rest) n = evalSegs s.hi (val + s.slope * (s.hi - lo)) rest n := by
  have hb : Nat.ble n s.hi = false := by
    cases h0 : Nat.ble n s.hi
    · rfl
    · exfalso; have := Nat.ble_eq.mp h0; omega
  simp [evalSegs, hb]

lemma Mpwl_lt_4k (c : PwlCert) {n : ℕ} (h : n < 4 * c.k) : Mpwl c n = fg c.k n := by
  unfold Mpwl
  have hb : Nat.ble (4 * c.k) n = false := by
    cases h0 : Nat.ble (4 * c.k) n
    · rfl
    · exfalso; have := Nat.ble_eq.mp h0; omega
  rw [hb, fgFast_eq]

lemma Mpwl_ge_4k (c : PwlCert) {n : ℕ} (h : 4 * c.k ≤ n) :
    Mpwl c n = evalSegs (4 * c.k) (4 * c.k * c.k + c.B) c.segs n := by
  unfold Mpwl
  rw [Nat.ble_eq.mpr h]

/-- Structural validity of `segs` (strictly increasing breakpoints ending at `8*k + 1`,
`M(n)/n` nondecreasing on every segment, and `t ≥ 7` girth absorbed). -/
def segsValid (k lo val : ℕ) : List PwlSeg → Bool
  | [] => Nat.beq lo (8 * k + 1)
  | s :: rest =>
    Nat.ble (lo + 1) s.hi && Nat.ble s.hi (8 * k + 1) &&
    Nat.ble val (lo * s.slope) && Nat.ble ((2 * s.hi) / 15) s.slope &&
    segsValid k s.hi (val + s.slope * (s.hi - lo)) rest

lemma evalSegs_at_lo {k lo val : ℕ} {segs : List PwlSeg}
    (hv : segsValid k lo val segs = true) :
    evalSegs lo val segs lo = val := by
  cases segs with
  | nil => rfl
  | cons s rest =>
    simp only [segsValid, Bool.and_eq_true, ble_eq_true_iff] at hv
    rw [evalSegs_le (by omega : lo ≤ s.hi)]
    simp

lemma segsValid_mem_ge {k lo val : ℕ} {segs : List PwlSeg}
    (hv : segsValid k lo val segs = true) :
    ∀ y ∈ lo :: segs.map PwlSeg.hi, lo ≤ y := by
  induction segs generalizing lo val with
  | nil => intro y hy; simp at hy; omega
  | cons s rs ih =>
    simp only [segsValid, Bool.and_eq_true, ble_eq_true_iff] at hv
    intro y hy; simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | rfl | hmem
    · exact le_rfl
    · omega
    · exact le_trans (by omega : lo ≤ s.hi) (ih hv.2 y (List.mem_cons_of_mem _ hmem))

/-- Monotonicity of `evalSegs n / n` across valid segments. -/
lemma evalSegs_ratio_mono {k lo val : ℕ} {segs : List PwlSeg}
    (hv : segsValid k lo val segs = true) {a b : ℕ}
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * k + 1) :
    b * evalSegs lo val segs a ≤ a * evalSegs lo val segs b := by
  induction segs generalizing lo val a b with
  | nil =>
    simp only [segsValid, beq_eq_true_iff] at hv
    have : a = b := by omega
    subst this; exact le_rfl
  | cons s rest ih =>
    simp only [segsValid, Bool.and_eq_true, ble_eq_true_iff] at hv
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, hrest⟩ := hv
    have hseg : ∀ x y, lo ≤ x → x ≤ y → y ≤ s.hi →
        y * (val + s.slope * (x - lo)) ≤ x * (val + s.slope * (y - lo)) := by
      intro x y hx hxy hy
      zify [hx, le_trans hx hxy]
      have h3z : (val : ℤ) ≤ (lo : ℤ) * (s.slope : ℤ) := by exact_mod_cast h3
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (y : ℤ) - x by omega) (show (0 : ℤ) ≤ lo * s.slope - val by linarith)]
    by_cases hb_le : b ≤ s.hi
    · have ha_le : a ≤ s.hi := le_trans hab hb_le
      rw [evalSegs_le ha_le, evalSegs_le hb_le]
      exact hseg a b ha hab hb_le
    · by_cases ha_le : a ≤ s.hi
      · have hstep1 := hseg a s.hi ha ha_le le_rfl
        have hbase := evalSegs_at_lo hrest
        have hstep2 := ih hrest le_rfl (by omega : s.hi ≤ b) hb
        rw [hbase] at hstep2
        rw [evalSegs_le ha_le, evalSegs_gt (by omega : s.hi < b)]
        have hshi_pos : 0 < s.hi := by omega
        have hmul1 : b * (s.hi * (val + s.slope * (a - lo))) ≤ b * (a * (val + s.slope * (s.hi - lo))) :=
          Nat.mul_le_mul_left b hstep1
        have hmul2 : a * (b * (val + s.slope * (s.hi - lo))) ≤
            a * (s.hi * evalSegs s.hi (val + s.slope * (s.hi - lo)) rest b) :=
          Nat.mul_le_mul_left a hstep2
        have hcomb : s.hi * (b * (val + s.slope * (a - lo))) ≤
            s.hi * (a * evalSegs s.hi (val + s.slope * (s.hi - lo)) rest b) := by linarith
        exact Nat.le_of_mul_le_mul_left hcomb hshi_pos
      · rw [evalSegs_gt (by omega : s.hi < a), evalSegs_gt (by omega : s.hi < b)]
        exact ih hrest (by omega) hab hb

/-- `fg k x ≤ k * x` for all `x ≤ 4 * k`. -/
lemma fg_le_k_mul {k x : ℕ} (hk : 2 ≤ k) (hx : x ≤ 4 * k) : fg k x ≤ k * x := by
  by_cases h0 : x = 0
  · subst h0; simp [fg]
  · by_cases hlt : x < 4 * k
    · have h1 := fg_le_linear hk (by omega) hlt
      exact h1.trans (Nat.mul_le_mul_left k (Nat.sub_le x 1))
    · have h4 : x = 4 * k := by omega
      subst h4
      unfold fg
      have h1 : ¬ 4 * k ≤ 2 * k := by omega
      have h2 : ¬ 4 * k < 4 * k := by omega
      simp only [h1, h2, ↓reduceIte]
      have : (4 * k) * (4 * k) = 4 * (4 * k * k) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
      nlinarith

/-- Superadditivity of `Mpwl c` for all `4 * k ≤ n ≤ 8 * k + 1` (handles disconnected graphs!). -/
lemma Mpwl_superadd {c : PwlCert} (hk : 2 ≤ c.k)
    (hv : segsValid c.k (4 * c.k) (4 * c.k * c.k + c.B) c.segs = true)
    {i n : ℕ} (hi1 : 1 ≤ i) (hin : i < n) (hn4 : 4 * c.k ≤ n) (hnN : n ≤ 8 * c.k + 1) :
    Mpwl c i + Mpwl c (n - i) ≤ Mpwl c n := by
  have hkn_le : c.k * n ≤ Mpwl c n := by
    have hr := evalSegs_ratio_mono hv le_rfl hn4 hnN
    rw [evalSegs_at_lo hv, ← Mpwl_ge_4k c hn4] at hr
    have h4k_pos : 0 < 4 * c.k := by omega
    have h1 : (4 * c.k) * (c.k * n) ≤ (4 * c.k) * Mpwl c n := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 h4k_pos
  have hratio : ∀ x, 1 ≤ x → x ≤ n → n * Mpwl c x ≤ x * Mpwl c n := by
    intro x hx1 hxn
    by_cases hx4 : x < 4 * c.k
    · rw [Mpwl_lt_4k c hx4]
      have hfg := fg_le_k_mul hk (by omega : x ≤ 4 * c.k)
      calc n * fg c.k x ≤ n * (c.k * x) := Nat.mul_le_mul_left n hfg
        _ = x * (c.k * n) := by ring
        _ ≤ x * Mpwl c n := Nat.mul_le_mul_left x hkn_le
    · rw [Mpwl_ge_4k c (by omega), Mpwl_ge_4k c hn4]
      exact evalSegs_ratio_mono hv (by omega) hxn hnN
  have h1 := hratio i hi1 (by omega)
  have h2 := hratio (n - i) (by omega) (by omega)
  have hsum : n * (Mpwl c i + Mpwl c (n - i)) ≤ n * Mpwl c n := by
    have : i * Mpwl c n + (n - i) * Mpwl c n = n * Mpwl c n := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    linarith
  exact Nat.le_of_mul_le_mul_left hsum (by omega)

/-! ## 4. Exact Piecewise-Convex Endpoint Theorem -/

/-- Exact 1-line convexity lemma for integer quadratics `2 * f(n) = c2 * n^2 + c1 * n + c0` (`c2 ≥ 0`). -/
lemma convex_quad_interval {a b : ℕ} {f : ℕ → ℤ} {c2 c1 c0 : ℤ} (hc2 : 0 ≤ c2)
    (hf : ∀ n, a ≤ n → n ≤ b → 2 * f n = c2 * (n : ℤ) ^ 2 + c1 * (n : ℤ) + c0)
    (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ n, a ≤ n → n ≤ b → f n ≤ 0 := by
  intro n h1 h2
  by_cases hab : a = b
  · have : n = a := by omega
    subst this; exact ha
  · have hpos : (0 : ℤ) < (b : ℤ) - a := by omega
    have hfn := hf n h1 h2
    have hfa := hf a le_rfl (by omega)
    have hfb := hf b (by omega) le_rfl
    have hid : ((b : ℤ) - a) * (2 * f n) =
        ((b : ℤ) - n) * (2 * f a) + ((n : ℤ) - a) * (2 * f b) -
          c2 * ((b : ℤ) - a) * ((n : ℤ) - a) * ((b : ℤ) - n) := by
      rw [hfn, hfa, hfb]; ring
    have hterm : 0 ≤ c2 * ((b : ℤ) - a) * ((n : ℤ) - a) * ((b : ℤ) - n) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc2 (by omega)) (by omega)) (by omega)
    nlinarith

/-- Knots of `Mpwl c`: `2*k`, `4*k - 1`, `4*k`, and all segment right endpoints `s.hi`. -/
def certKnots (c : PwlCert) : List ℕ :=
  2 * c.k :: (4 * c.k - 1) :: 4 * c.k :: c.segs.map PwlSeg.hi

def checkEpLoop (c : PwlCert) (n_lo n_hi shift const offset rate : ℕ) : List ℕ → Bool
  | [] => true
  | pt :: rest =>
    let n := shift + pt
    match Nat.ble (n_lo + 1) n && Nat.ble (n + 1) n_hi with
    | true =>
      Nat.ble (Mpwl c (n - shift) + const + (n - offset) * rate) (Mpwl c n) &&
        checkEpLoop c n_lo n_hi shift const offset rate rest
    | false => checkEpLoop c n_lo n_hi shift const offset rate rest

lemma checkEpLoop_sound {c : PwlCert} {n_lo n_hi shift const offset rate : ℕ} {ks : List ℕ}
    (h : checkEpLoop c n_lo n_hi shift const offset rate ks = true) :
    ∀ pt ∈ ks, n_lo < shift + pt → shift + pt < n_hi →
      Mpwl c (shift + pt - shift) + const + (shift + pt - offset) * rate ≤ Mpwl c (shift + pt) := by
  induction ks with
  | nil => intro _ hm; cases hm
  | cons p ps ih =>
    intro pt hpt h1 h2
    unfold checkEpLoop at h
    dsimp only at h
    rcases List.mem_cons.mp hpt with rfl | hmem
    · have hcond : (Nat.ble (n_lo + 1) (shift + pt) && Nat.ble (shift + pt + 1) n_hi) = true := by
        simp only [Bool.and_eq_true, ble_eq_true_iff]; omega
      rw [hcond] at h
      simp only [Bool.and_eq_true, ble_eq_true_iff] at h
      exact h.1
    · cases hc : (Nat.ble (n_lo + 1) (shift + p) && Nat.ble (shift + p + 1) n_hi)
      · rw [hc] at h; exact ih h pt hmem h1 h2
      · rw [hc] at h; simp only [Bool.and_eq_true] at h; exact ih h.2 pt hmem h1 h2

/-- Check `Mpwl c (n - shift) + const + (n - offset) * rate ≤ Mpwl c n` at `n_lo`, `n_hi`,
and every shifted knot `shift + pt ∈ (n_lo, n_hi)`, forcing `n_lo`, `const`, `rate` ONCE! -/
def checkEndpoints (c : PwlCert) (knots : List ℕ)
    (n_lo n_hi shift const offset rate : ℕ) : Bool :=
  forceNat n_lo fun nlo =>
    match Nat.ble (n_hi + 1) nlo with
    | true => true
    | false =>
      forceNat const fun cv =>
        forceNat rate fun rv =>
          Nat.ble (Mpwl c (nlo - shift) + cv + (nlo - offset) * rv) (Mpwl c nlo) &&
          Nat.ble (Mpwl c (n_hi - shift) + cv + (n_hi - offset) * rv) (Mpwl c n_hi) &&
          checkEpLoop c nlo n_hi shift cv offset rv knots

/-- Exact even identity for `fg` on `[0, 2*k]`. -/
lemma two_mul_fg_le_2k {k x : ℕ} (hx : x ≤ 2 * k) :
    2 * fg k x = x * (x - 1) := by
  unfold fg
  simp only [hx, ↓reduceIte]
  have hev : Even (x * (x - 1)) := by
    rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩; have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]; ring
  obtain ⟨r, hr⟩ := hev
  omega

/-- Exact even identity for `fg` on `[2*k, 4*k - 1]`. -/
lemma two_mul_fg_2k_4k {k x : ℕ} (hx1 : 2 * k ≤ x) (hx2 : x < 4 * k) :
    2 * fg k x = 2 * k * (2 * k - 1) + (x - 2 * k + 1) * (x - 2 * k) := by
  by_cases h2k : x = 2 * k
  · subst h2k; rw [two_mul_fg_le_2k le_rfl]; simp
  · unfold fg
    have hnot : ¬ x ≤ 2 * k := by omega
    simp only [hnot, hx2, ↓reduceIte]
    have hev : Even ((x - 2 * k + 1) * (x - 2 * k)) := by
      set d := x - 2 * k
      rcases Nat.even_or_odd d with ⟨m, hd⟩ | ⟨m, hd⟩
      · exact ⟨(m + m + 1) * m, by rw [hd]; ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by rw [hd]; ring⟩
    obtain ⟨r, hr⟩ := hev
    have hmul : 2 * (k * (2 * k - 1)) = 2 * k * (2 * k - 1) := by ring
    omega

/-- Every `x ∈ [lo, 8*k + 1]` lies in some segment `[a, b]` of `segs` where `evalSegs` is linear
and both `a, b ∈ lo :: segs.map PwlSeg.hi`. -/
lemma evalSegs_piece_linear {k lo val : ℕ} {segs : List PwlSeg}
    (hv : segsValid k lo val segs = true) {x : ℕ} (hx1 : lo ≤ x) (hx2 : x ≤ 8 * k + 1) :
    ∃ a b v0 sl : ℕ,
      a ∈ lo :: segs.map PwlSeg.hi ∧ b ∈ lo :: segs.map PwlSeg.hi ∧
      a ≤ x ∧ x ≤ b ∧
      ∀ y, a ≤ y → y ≤ b → evalSegs lo val segs y = v0 + sl * (y - a) := by
  induction segs generalizing lo val with
  | nil =>
    simp only [segsValid, beq_eq_true_iff] at hv
    refine ⟨lo, lo, val, 0, List.mem_cons_self, List.mem_cons_self, hx1, by omega, fun y _ _ => ?_⟩
    simp [evalSegs]
  | cons s rest ih =>
    simp only [segsValid, Bool.and_eq_true, ble_eq_true_iff] at hv
    obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, hrest⟩ := hv
    by_cases hle : x ≤ s.hi
    · refine ⟨lo, s.hi, val, s.slope, List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self, hx1, hle, fun y _ hy2 => evalSegs_le hy2⟩
    · obtain ⟨a, b, v0, sl, ha, hb, hax, hxb, hlin⟩ := ih hrest (by omega)
      have ha' : a ∈ lo :: (s :: rest).map PwlSeg.hi := List.mem_cons_of_mem _ ha
      have hb' : b ∈ lo :: (s :: rest).map PwlSeg.hi := List.mem_cons_of_mem _ hb
      have hlo_le : s.hi ≤ a := segsValid_mem_ge hrest a ha
      refine ⟨a, b, v0, sl, ha', hb', hax, hxb, fun y hy1 hy2 => ?_⟩
      by_cases hys : y ≤ s.hi
      · have hy_eq : y = s.hi := by omega
        have ha_eq : a = s.hi := by omega
        subst hy_eq; subst ha_eq
        have h0 := hlin s.hi le_rfl (by omega)
        simp only [Nat.sub_self, Nat.mul_zero, add_zero] at h0
        have hbase := evalSegs_at_lo hrest
        rw [evalSegs_le le_rfl]
        simp only [Nat.sub_self, Nat.mul_zero, add_zero]
        omega
      · rw [evalSegs_gt (by omega : s.hi < y)]
        exact hlin y hy1 hy2

/-- **Universal Endpoint Soundness Theorem:**
On any interval `[n_lo, n_hi]` where `Mpwl c` is affine (`Mpwl c n = seg_val + m * (n - seg_lo)`),
`checkEndpoints = true` proves the inequality for **EVERY** integer `n ∈ [n_lo, n_hi]`! -/
lemma checkEndpoints_sound {c : PwlCert} (hk : 2 ≤ c.k)
    (hv : segsValid c.k (4 * c.k) (4 * c.k * c.k + c.B) c.segs = true)
    {seg_lo seg_val m n_lo n_hi shift const offset rate : ℕ}
    (hlin_M : ∀ n, n_lo ≤ n → n ≤ n_hi → Mpwl c n = seg_val + m * (n - seg_lo))
    (hseg_le : seg_lo ≤ n_lo)
    (hshift : shift ≤ n_lo) (hoffset : offset ≤ n_lo) (hhi_N : n_hi ≤ 8 * c.k + 1)
    (hchk : checkEndpoints c (certKnots c) n_lo n_hi shift const offset rate = true) :
    ∀ n, n_lo ≤ n → n ≤ n_hi →
      Mpwl c (n - shift) + const + (n - offset) * rate ≤ Mpwl c n := by
  intro n hn1 hn2
  unfold checkEndpoints at hchk
  rw [forceNat_eq] at hchk
  have hble : Nat.ble (n_hi + 1) n_lo = false := by
    cases hb : Nat.ble (n_hi + 1) n_lo
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hble, forceNat_eq, forceNat_eq] at hchk
  simp only [Bool.and_eq_true, ble_eq_true_iff] at hchk
  obtain ⟨⟨ht_lo, ht_hi⟩, ht_loop⟩ := hchk
  have ht_knots := checkEpLoop_sound ht_loop
  have hpt_ok : ∀ q, n_lo ≤ q → q ≤ n_hi →
      (q = n_lo ∨ q = n_hi ∨ ∃ pt ∈ certKnots c, q = shift + pt) →
      Mpwl c (q - shift) + const + (q - offset) * rate ≤ Mpwl c q := by
    intro q hq1 hq2 hcase
    rcases hcase with rfl | rfl | ⟨pt, hpt, rfl⟩
    · exact ht_lo
    · exact ht_hi
    · by_cases h1 : shift + pt = n_lo
      · rwa [h1]
      · by_cases h2 : shift + pt = n_hi
        · rwa [h2]
        · exact ht_knots pt hpt (by omega) (by omega)
  let f : ℕ → ℤ := fun q =>
    (Mpwl c (q - shift) : ℤ) + (const : ℤ) + ((q - offset : ℕ) : ℤ) * (rate : ℤ) - (Mpwl c q : ℤ)
  suffices hf_le : f n ≤ 0 by
    dsimp only [f] at hf_le; omega
  have hf_ok : ∀ q, n_lo ≤ q → q ≤ n_hi →
      (q = n_lo ∨ q = n_hi ∨ ∃ pt ∈ certKnots c, q = shift + pt) → f q ≤ 0 := by
    intro q hq1 hq2 hcase
    have := hpt_ok q hq1 hq2 hcase
    dsimp only [f]; omega
  set x := n - shift
  by_cases hx1 : x ≤ 2 * c.k
  · set a := n_lo
    set b := min n_hi (shift + 2 * c.k)
    have ha_le : a ≤ n := hn1
    have hn_le : n ≤ b := by dsimp [b]; omega
    have ha_ok : f a ≤ 0 := hf_ok a le_rfl (by omega) (.inl rfl)
    have hb_ok : f b ≤ 0 := hf_ok b (by omega) (Nat.min_le_left _ _) (by
      by_cases hle : n_hi ≤ shift + 2 * c.k
      · right; left; dsimp [b]; omega
      · right; right; exact ⟨2 * c.k, by simp [certKnots], by dsimp [b]; omega⟩)
    refine convex_quad_interval (a := a) (b := b) (f := f) (c2 := 1)
      (c1 := -2 * (shift : ℤ) - 1 + 2 * (rate : ℤ) - 2 * (m : ℤ))
      (c0 := (shift : ℤ) ^ 2 + (shift : ℤ) + 2 * (const : ℤ) - 2 * (offset : ℤ) * (rate : ℤ)
        - 2 * (seg_val : ℤ) + 2 * (m : ℤ) * (seg_lo : ℤ))
      (by norm_num) ?_ ha_ok hb_ok n ha_le hn_le
    intro q hq1 hq2
    have hq_lo : n_lo ≤ q := hq1
    have hq_hi : q ≤ n_hi := le_trans hq2 (Nat.min_le_left _ _)
    have hq_2k : q - shift ≤ 2 * c.k := by dsimp [b] at hq2; omega
    have hM1 : Mpwl c (q - shift) = fg c.k (q - shift) := Mpwl_lt_4k c (by omega)
    have h2fg : 2 * fg c.k (q - shift) = (q - shift) * (q - shift - 1) := two_mul_fg_le_2k hq_2k
    have hMq := hlin_M q hq_lo hq_hi
    dsimp only [f]; rw [hM1, hMq]
    have h2fgZ : 2 * (fg c.k (q - shift) : ℤ) = ((q : ℤ) - shift) * ((q : ℤ) - shift - 1) := by
      by_cases hqs0 : q = shift
      · subst hqs0; simp [fg]
      · zify [show shift ≤ q by omega, show 1 ≤ q - shift by omega] at h2fg
        exact h2fg
    have hq_off : ((q - offset : ℕ) : ℤ) = (q : ℤ) - offset := by omega
    have hq_seg : ((q - seg_lo : ℕ) : ℤ) = (q : ℤ) - seg_lo := by omega
    push_cast; rw [hq_off, hq_seg]; linarith
  · by_cases hx2 : x < 4 * c.k
    · set a := max n_lo (shift + 2 * c.k)
      set b := min n_hi (shift + (4 * c.k - 1))
      have ha_le : a ≤ n := by dsimp [a]; omega
      have hn_le : n ≤ b := by dsimp [b]; omega
      have ha_ok : f a ≤ 0 := hf_ok a (Nat.le_max_left _ _) (by omega) (by
        by_cases hle : shift + 2 * c.k ≤ n_lo
        · left; dsimp [a]; omega
        · right; right; exact ⟨2 * c.k, by simp [certKnots], by dsimp [a]; omega⟩)
      have hb_ok : f b ≤ 0 := hf_ok b (by omega) (Nat.min_le_left _ _) (by
        by_cases hle : n_hi ≤ shift + (4 * c.k - 1)
        · right; left; dsimp [b]; omega
        · right; right; exact ⟨4 * c.k - 1, by simp [certKnots], by dsimp [b]; omega⟩)
      refine convex_quad_interval (a := a) (b := b) (f := f) (c2 := 1)
        (c1 := -2 * ((shift : ℤ) + 2 * (c.k : ℤ)) + 1 + 2 * (rate : ℤ) - 2 * (m : ℤ))
        (c0 := 2 * (c.k : ℤ) * (2 * (c.k : ℤ) - 1) + ((shift : ℤ) + 2 * (c.k : ℤ)) ^ 2 -
          ((shift : ℤ) + 2 * (c.k : ℤ)) + 2 * (const : ℤ) - 2 * (offset : ℤ) * (rate : ℤ)
          - 2 * (seg_val : ℤ) + 2 * (m : ℤ) * (seg_lo : ℤ))
        (by norm_num) ?_ ha_ok hb_ok n ha_le hn_le
      intro q hq1 hq2
      have hq_lo : n_lo ≤ q := le_trans (Nat.le_max_left _ _) hq1
      have hq_hi : q ≤ n_hi := le_trans hq2 (Nat.min_le_left _ _)
      have hq_ge2k : 2 * c.k ≤ q - shift := by dsimp [a] at hq1; omega
      have hq_lt4k : q - shift < 4 * c.k := by dsimp [b] at hq2; omega
      have hM1 : Mpwl c (q - shift) = fg c.k (q - shift) := Mpwl_lt_4k c hq_lt4k
      have h2fg := two_mul_fg_2k_4k hq_ge2k hq_lt4k
      have hMq := hlin_M q hq_lo hq_hi
      dsimp only [f]; rw [hM1, hMq]
      have h2fgZ : 2 * (fg c.k (q - shift) : ℤ) =
          2 * (c.k : ℤ) * (2 * (c.k : ℤ) - 1) +
            ((q : ℤ) - shift - 2 * (c.k : ℤ) + 1) * ((q : ℤ) - shift - 2 * (c.k : ℤ)) := by
        zify [show shift ≤ q by omega, show 2 * c.k ≤ q - shift by omega, show 1 ≤ 2 * c.k by omega] at h2fg
        exact h2fg
      have hq_off : ((q - offset : ℕ) : ℤ) = (q : ℤ) - offset := by omega
      have hq_seg : ((q - seg_lo : ℕ) : ℤ) = (q : ℤ) - seg_lo := by omega
      push_cast; rw [hq_off, hq_seg]; linarith
    · obtain ⟨pa, pb, v0, sl, hpa_mem, hpb_mem, hpa_le, hpb_ge, hlin_x⟩ :=
        evalSegs_piece_linear hv (by omega : 4 * c.k ≤ x) (by omega : x ≤ 8 * c.k + 1)
      have hpa_knot : pa ∈ certKnots c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpa_mem)
      have hpb_knot : pb ∈ certKnots c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpb_mem)
      have hpa_4k : 4 * c.k ≤ pa := segsValid_mem_ge hv pa hpa_mem
      set a := max n_lo (shift + pa)
      set b := min n_hi (shift + pb)
      have ha_le : a ≤ n := by dsimp [a]; omega
      have hn_le : n ≤ b := by dsimp [b]; omega
      have ha_ok : f a ≤ 0 := hf_ok a (Nat.le_max_left _ _) (by omega) (by
        by_cases hle : shift + pa ≤ n_lo
        · left; dsimp [a]; omega
        · right; right; exact ⟨pa, hpa_knot, by dsimp [a]; omega⟩)
      have hb_ok : f b ≤ 0 := hf_ok b (by omega) (Nat.min_le_left _ _) (by
        by_cases hle : n_hi ≤ shift + pb
        · right; left; dsimp [b]; omega
        · right; right; exact ⟨pb, hpb_knot, by dsimp [b]; omega⟩)
      refine convex_quad_interval (a := a) (b := b) (f := f) (c2 := 0)
        (c1 := 2 * (sl : ℤ) + 2 * (rate : ℤ) - 2 * (m : ℤ))
        (c0 := 2 * (v0 : ℤ) - 2 * (sl : ℤ) * ((shift : ℤ) + (pa : ℤ)) + 2 * (const : ℤ) -
          2 * (offset : ℤ) * (rate : ℤ) - 2 * (seg_val : ℤ) + 2 * (m : ℤ) * (seg_lo : ℤ))
        le_rfl ?_ ha_ok hb_ok n ha_le hn_le
      intro q hq1 hq2
      have hq_lo : n_lo ≤ q := le_trans (Nat.le_max_left _ _) hq1
      have hq_hi : q ≤ n_hi := le_trans hq2 (Nat.min_le_left _ _)
      have hq_pa : pa ≤ q - shift := by dsimp [a] at hq1; omega
      have hq_pb : q - shift ≤ pb := by dsimp [b] at hq2; omega
      have hM1 : Mpwl c (q - shift) = v0 + sl * (q - shift - pa) := by
        rw [Mpwl_ge_4k c (by omega)]
        exact hlin_x (q - shift) hq_pa hq_pb
      have hMq := hlin_M q hq_lo hq_hi
      dsimp only [f]; rw [hM1, hMq]
      have hq_paZ : ((q - shift - pa : ℕ) : ℤ) = (q : ℤ) - shift - pa := by omega
      have hq_off : ((q - offset : ℕ) : ℤ) = (q : ℤ) - offset := by omega
      have hq_seg : ((q - seg_lo : ℕ) : ℤ) = (q : ℤ) - seg_lo := by omega
      push_cast; rw [hq_paZ, hq_off, hq_seg]; ring

/-! ## 5. Complete Segment & Certificate Checker (Pure-Init Fast) -/

def checkTemplate (c : PwlCert) (knots : List ℕ)
    (t j H h s R start step t_lo t_hi d : ℕ) (useO1W1 : Bool) : Bool :=
  Nat.ble 1 R && Nat.ble (s + 5) t_lo && Nat.ble (s + 3) d && Nat.ble (R + 2) (2 * (d - s)) &&
    (match Nat.ble (t_hi + 1) (s + start + 1) with
     | true => true
     | false =>
       allStep start (t_hi - s - 1) step (fun p =>
         let z := p + 1
         let g := p - R
         let w := (g + 2) / 2 + 1
         let E := p + diagSumFast (R - 1) w
         let W := resBoundFast c.k t j H h p useO1W1
         let ext := qcapFast z (g + 3) (match Nat.beq t 1 with | true => 3 | false => 2)
         checkEndpoints c knots (nmax t_lo (s + z)) t_hi z (E + W) (s + z) ext))

def checkTypeBasic (k t j H t_lo d : ℕ) : Bool :=
  let S := 2 * t + j + H + 1
  let u := S + 2
  Nat.ble 4 H && (!Nat.beq t 0 || Nat.beq (H % 2) 0) &&
    Nat.ble (H + t + j + 4) (2 * k + 1) && Nat.ble (u + 2) t_lo && Nat.ble (S + 1) d

def checkTypeThresh (c : PwlCert) (t j : ℕ) (high : Bool) (H t_lo t_hi d : ℕ) : Bool :=
  match Nat.beq t 0 with
  | true => Nat.ble ((H + 1) * (t_hi - 2) + 1) ((d - 1) * (2 * (d - 2)))
  | false =>
    match Nat.beq t 1 && Nat.beq j 0 && !high with
    | true =>
      Nat.ble 3 d && Nat.ble (H - 1) (2 * (d - 3)) &&
        Nat.ble ((H + 1) * (t_hi - 3) + 1) ((d - 2) * (2 * (d - 3) - (H - 1)))
    | false =>
      match Nat.beq t 1 && Nat.beq j 0 && high with
      | true =>
        Nat.ble 3 d && Nat.ble (H - 1) (2 * (d - 3)) &&
          allRange t_lo t_hi (fun n =>
            let dv := nmax d ((2 * (Mpwl c (n - 1) + d) + n - 1) / n)
            Nat.ble 2 dv && Nat.ble ((H + 1) * (n - 3) + 1) ((dv - 2) * (2 * (d - 3) - (H - 1))))
      | false =>
        match Nat.beq t 1 && Nat.beq j 1 with
        | true =>
          Nat.ble 4 d && Nat.ble ((H + 1) * (t_hi - 4) + 1) ((d - 1) * (2 * (d - 4)))
        | false =>
          Nat.ble 2 d && Nat.ble ((H + 1) * (t_hi - (2 * t + 1)) + 1) ((d - 2) * (2 * (d - 2)))

def checkTypeSep (c : PwlCert) (knots : List ℕ) (t j H t_lo t_hi d : ℕ) : Bool :=
  let S := 2 * t + j + H + 1
  let u := S + 2
  let J := S - 3 + H / 2
  allRange (nmax 1 (d + 1 - u)) ((t_hi - u) / 2) (fun a =>
    let extra := nmin (Mpwl c (a + u) - J) (a * (a - 1) / 2 + a * u)
    checkEndpoints c knots (nmax t_lo (2 * a + u)) t_hi a extra 0 0)

def checkTypePath (c : PwlCert) (knots : List ℕ) (t j H t_lo t_hi d : ℕ) (useO1W1 : Bool) : Bool :=
  match Nat.beq t 0 with
  | true =>
    allRange (2 * c.k - 6) (2 * c.k - 1) (fun y =>
      checkTemplate c knots 0 0 H H (H + 1) (y - 1 - H) (y + 1) 2 t_lo t_hi d useO1W1)
  | false =>
    checkTemplate c knots t j H H (2 * t + j + H) (2 * c.k - 1 - t - j - H) (2 * c.k + 1 - t - j) 1
      t_lo t_hi d useO1W1 &&
    checkTemplate c knots t j H (H + 1) (2 * t + j + H + 1) (2 * c.k - 1 - t - j - (H + 1))
      (2 * c.k + 1 - t - j) 1 t_lo t_hi d useO1W1

def checkTypeOnSeg (c : PwlCert) (knots : List ℕ)
    (seg_lo seg_hi m t j : ℕ) (high : Bool) (H : ℕ) (useO1W1 : Bool) : Bool :=
  let t_hi := nmin seg_hi (match Nat.beq t 0 with | true => 6 * c.k | false => 8 * c.k + 1)
  let t_lo := match Nat.ble 2 t with | true => nmax seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) | false => seg_lo
  forceNat t_lo fun tlo =>
    forceNat t_hi fun thi =>
      match Nat.ble (thi + 1) tlo with
      | true => true
      | false =>
        let d := m + 1
        checkTypeBasic c.k t j H tlo d &&
        checkTypeThresh c t j high H tlo thi d &&
        checkTypeSep c knots t j H tlo thi d &&
        checkTypePath c knots t j H tlo thi d useO1W1

lemma checkTypeOnSeg_split {c : PwlCert} {knots : List ℕ}
    {seg_lo seg_hi m t j H : ℕ} {high useO1W1 : Bool}
    (h : checkTypeOnSeg c knots seg_lo seg_hi m t j high H useO1W1 = true)
    (hle : (if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo) ≤
      min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1)) :
    let t_hi := min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1)
    let t_lo := if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo
    checkTypeBasic c.k t j H t_lo (m + 1) = true ∧
    checkTypeThresh c t j high H t_lo t_hi (m + 1) = true ∧
    checkTypeSep c knots t j H t_lo t_hi (m + 1) = true ∧
    checkTypePath c knots t j H t_lo t_hi (m + 1) useO1W1 = true := by
  unfold checkTypeOnSeg at h
  rw [forceNat_eq, forceNat_eq] at h
  have hthi_eq : nmin seg_hi (match Nat.beq t 0 with | true => 6 * c.k | false => 8 * c.k + 1) =
      min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1) := by
    rw [nmin_eq]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have hb : Nat.beq t 0 = false := by cases h0 : Nat.beq t 0; rfl; exact absurd (Nat.beq_eq.mp h0) ht0
      simp [ht0, hb]
  have htlo_eq : (match Nat.ble 2 t with | true => nmax seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) | false => seg_lo) =
      (if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo) := by
    by_cases ht2 : 2 ≤ t
    · simp [ht2, Nat.ble_eq.mpr ht2, nmax_eq]
    · have hb : Nat.ble 2 t = false := by cases h0 : Nat.ble 2 t; rfl; exact absurd (Nat.ble_eq.mp h0) ht2
      simp [ht2, hb]
  rw [hthi_eq, htlo_eq] at h
  have hble : Nat.ble (min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1) + 1)
      (if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo) = false := by
    cases hb : Nat.ble _ _
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hble] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Check all types on every segment of `c.segs`, using literal `s.segLo`! -/
def checkAllSegs (c : PwlCert) (knots : List ℕ) (lo : ℕ) : List PwlSeg → Bool
  | [] => true
  | s :: rest =>
    let fgOk := Nat.ble (lo + 1) s.segLo &&
      allRange (lo + 1) (s.segLo - 1) (fun n => Nat.ble (fgFast c.k n) (Mpwl c n))
    let segOk :=
      match Nat.ble (s.hi + 1) s.segLo with
      | true => true
      | false =>
        checkTypeOnSeg c knots s.segLo s.hi s.slope 0 0 false s.hBip s.useO1W1 &&
        (match Nat.beq s.triMode 1 with
         | true => checkTypeOnSeg c knots s.segLo s.hi s.slope 1 0 false s.hTri1 s.useO1W1
         | false =>
           match Nat.beq s.triMode 2 with
           | true =>
             checkTypeOnSeg c knots s.segLo s.hi s.slope 1 0 true s.hTri1 s.useO1W1 &&
             checkTypeOnSeg c knots s.segLo s.hi s.slope 1 1 false s.hTri2 s.useO1W1
           | false => false) &&
        checkTypeOnSeg c knots s.segLo s.hi s.slope 2 0 false s.hT2 s.useO1W1 &&
        checkTypeOnSeg c knots s.segLo s.hi s.slope 3 0 false s.hT3 s.useO1W1 &&
        checkTypeOnSeg c knots s.segLo s.hi s.slope 4 0 false s.hT4 s.useO1W1 &&
        checkTypeOnSeg c knots s.segLo s.hi s.slope 5 0 false s.hT5 s.useO1W1 &&
        checkTypeOnSeg c knots s.segLo s.hi s.slope 6 0 false s.hT6 s.useO1W1
    fgOk && segOk && checkAllSegs c knots s.hi rest

/-- Witnessed `O(k)` 3-number coupling check (`F0`, `Fmax`, `Fmid`), ZERO state threading! -/
def checkCoupling (k M_N Fmax Fmid : ℕ) : Bool :=
  let N := 8 * k + 1
  let lim := 4 * k * N
  Nat.ble (3 * M_N + 1) lim &&
  Nat.ble (2 * M_N + Fmax + 1) lim &&
  Nat.ble (M_N + 2 * Fmax + 1) lim &&
  Nat.ble (2 * Fmax + Fmid + 1) lim &&
  allRange (4 * k) (6 * k - 2) (fun s =>
    let v := FkFast k M_N s
    Nat.ble v Fmax &&
      match Nat.ble (3 * s) (2 * N + 8) with
      | true => Nat.ble v Fmid
      | false => true)

/-- Master executable pure-kernel certificate verifier for `PwlCert`. -/
def checkPwlCert (c : PwlCert) : Bool :=
  let k := c.k
  Nat.ble 4 k &&
    decide (c.knots = certKnots c) &&
    segsValid k (4 * k) (4 * k * k + c.B) c.segs &&
    checkAllSegs c c.knots (4 * k) c.segs &&
    checkCoupling k (Mpwl c (8 * k + 1)) c.Fmax c.Fmid

/-! ## 6. Soundness of `checkCoupling` and `finish_gadget_of_check` -/

lemma checkCoupling_sound {k M_N Fmax Fmid : ℕ} (_hk : 4 ≤ k)
    (h : checkCoupling k M_N Fmax Fmid = true) :
    ∀ s0 s1 s2 : ℕ,
      (s0 = 0 ∨ (4 * k ≤ s0 ∧ s0 ≤ 6 * k - 2)) →
      (s1 = 0 ∨ (4 * k ≤ s1 ∧ s1 ≤ 6 * k - 2)) →
      (s2 = 0 ∨ (4 * k ≤ s2 ∧ s2 ≤ 6 * k - 2)) →
      s0 + s1 + s2 ≤ 2 * (8 * k + 1) + 8 →
      Fk k M_N s0 + Fk k M_N s1 + Fk k M_N s2 < 4 * k * (8 * k + 1) := by
  unfold checkCoupling at h
  simp only [Bool.and_eq_true, ble_eq_true_iff] at h
  obtain ⟨⟨⟨⟨h30, h21⟩, h12⟩, h03⟩, hall⟩ := h
  have hF : ∀ s, 4 * k ≤ s → s ≤ 6 * k - 2 →
      Fk k M_N s ≤ Fmax ∧ (3 * s ≤ 2 * (8 * k + 1) + 8 → Fk k M_N s ≤ Fmid) := by
    intro s hs1 hs2
    have hs := allRange_sound hall s hs1 hs2
    simp only [Bool.and_eq_true, ble_eq_true_iff, FkFast_eq] at hs
    refine ⟨hs.1, fun h3 => ?_⟩
    have h2 := hs.2
    rw [Nat.ble_eq.mpr h3] at h2
    exact Nat.ble_eq.mp h2
  intro s0 s1 s2 h0 h1 h2 hsum
  have h0_eq : Fk k M_N 0 = M_N := rfl
  rcases h0 with rfl | ⟨h0a, h0b⟩ <;> rcases h1 with rfl | ⟨h1a, h1b⟩ <;> rcases h2 with rfl | ⟨h2a, h2b⟩
  · rw [h0_eq]; omega
  · rw [h0_eq]; have := (hF s2 h2a h2b).1; omega
  · rw [h0_eq]; have := (hF s1 h1a h1b).1; omega
  · rw [h0_eq]; have := (hF s1 h1a h1b).1; have := (hF s2 h2a h2b).1; omega
  · rw [h0_eq]; have := (hF s0 h0a h0b).1; omega
  · rw [h0_eq]; have := (hF s0 h0a h0b).1; have := (hF s2 h2a h2b).1; omega
  · rw [h0_eq]; have := (hF s0 h0a h0b).1; have := (hF s1 h1a h1b).1; omega
  · have hmin3 : 3 * s0 ≤ 2 * (8 * k + 1) + 8 ∨ 3 * s1 ≤ 2 * (8 * k + 1) + 8 ∨
        3 * s2 ≤ 2 * (8 * k + 1) + 8 := by omega
    rcases hmin3 with hm0 | hm1 | hm2
    · have := (hF s0 h0a h0b).2 hm0; have := (hF s1 h1a h1b).1; have := (hF s2 h2a h2b).1; omega
    · have := (hF s0 h0a h0b).1; have := (hF s1 h1a h1b).2 hm1; have := (hF s2 h2a h2b).1; omega
    · have := (hF s0 h0a h0b).1; have := (hF s1 h1a h1b).1; have := (hF s2 h2a h2b).2 hm2; omega

/-- Finish any gadget `g : AdjGadget G S c.k t j H h y` using `checkTypeOnSeg = true`! -/
lemma finish_gadget_of_check {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : PwlCert} (hk : 4 ≤ c.k)
    (hv : segsValid c.k (4 * c.k) (4 * c.k * c.k + c.B) c.segs = true)
    {seg_lo seg_hi s_lo s_val m t j H h y : ℕ} {high useO1W1 : Bool}
    (hs_lo4k : 4 * c.k ≤ s_lo) (hseg_lo : s_lo < seg_lo) (hseg_hi : seg_hi ≤ 8 * c.k + 1)
    (ht6 : t ≤ 6) (htj : t = 0 → j = 0)
    (hlin_M : ∀ q, s_lo ≤ q → q ≤ seg_hi → Mpwl c q = s_val + m * (q - s_lo))
    (ht_chk : checkTypeOnSeg c (certKnots c) seg_lo seg_hi m t j high H useO1W1 = true)
    {S : Finset V} (hSc1 : seg_lo ≤ S.card) (_hSc2 : S.card ≤ seg_hi)
    (ht_lo_le : (if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo) ≤ S.card)
    (ht_hi_ge : S.card ≤ min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1))
    (hGood : Good G S c.k)
    (hmindeg : ∀ v ∈ S, m + 1 ≤ deg G S v)
    (hM_sub : ∀ T ⊂ S, Good G T c.k → edges G T ≤ Mpwl c T.card)
    (g : AdjGadget G S c.k t j H h y) :
    edges G S ≤ Mpwl c S.card := by
  set n := S.card
  set d := m + 1
  set t_hi := min seg_hi (if t = 0 then 6 * c.k else 8 * c.k + 1)
  set t_lo := if 2 ≤ t then max seg_lo (((2 * t + 1) * (m + 1) + 1) / 2) else seg_lo
  have ht_lo_ge : seg_lo ≤ t_lo := by
    dsimp only [t_lo]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have ht_hi_le : t_hi ≤ seg_hi := Nat.min_le_left _ _
  obtain ⟨hbasic, _, hsep, hpath⟩ := checkTypeOnSeg_split ht_chk (by omega)
  unfold checkTypeBasic at hbasic
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ble_eq_true_iff, beq_eq_true_iff] at hbasic
  obtain ⟨⟨⟨⟨hH4, hHev⟩, hHlt⟩, hu_le⟩, hd_ge⟩ := hbasic
  set u := 2 * t + j + H + 3
  set J := (2 * t + j + H + 1) - 3 + H / 2
  by_cases h3 : ThreeOn G g.X
  · unfold checkTypePath at hpath
    have htmpl : checkTemplate c (certKnots c) t j H h g.sVal g.RVal
        (if t = 0 then y + 1 else 2 * c.k + 1 - t - j)
        (if t = 0 then 2 else 1) t_lo t_hi d useO1W1 = true := by
      have hh := g.hh_val
      have hy := g.hy_val
      by_cases ht0 : t = 0
      · subst ht0
        have hj0 : j = 0 := htj rfl
        subst hj0
        simp only [↓reduceIte] at hpath hh hy ⊢
        rcases hh with ⟨hh_eq, _⟩
        have h1 := allRange_sound hpath y hy.1 hy.2
        have hs_eq : g.sVal = H + 1 := by unfold AdjGadget.sVal; simp
        have hR_eq : g.RVal = y - 1 - H := by unfold AdjGadget.RVal; simp; omega
        rw [hs_eq, hR_eq, hh_eq]
        exact h1
      · have hbeq0 : Nat.beq t 0 = false := by
          cases hb : Nat.beq t 0
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) ht0
        rw [hbeq0] at hpath
        simp only [ht0, ↓reduceIte] at hh ⊢
        simp only [Bool.and_eq_true] at hpath
        have hs_eq : g.sVal = 2 * t + j + h := by unfold AdjGadget.sVal; simp [ht0]
        have hR_eq : g.RVal = 2 * c.k - 1 - t - j - h := by unfold AdjGadget.RVal; simp [ht0]; omega
        rw [hs_eq, hR_eq]
        rcases hh with rfl | rfl
        · exact hpath.1
        · exact hpath.2
    unfold checkTemplate at htmpl
    simp only [Bool.and_eq_true, ble_eq_true_iff] at htmpl
    obtain ⟨⟨⟨⟨hRpos, hs5⟩, hd_s3⟩, hEnom⟩, hstep_chk⟩ := htmpl
    have hq_ge : max 5 (g.RVal + 2) ≤ n - g.sVal := by
      have hy := g.hy_val; have hh := g.hh_val
      have hsum_Rs : g.RVal + g.sVal ≤ 2 * c.k + t := by
        unfold AdjGadget.RVal AdjGadget.sVal; split_ifs at hy hh ⊢ <;> omega
      exact max_le (by omega) (by omega)
    obtain ⟨p, hp_range, hpsz, hbd⟩ := gadget_threeOn_bound g hGood hmindeg h3 hRpos hq_ge (by omega) hM_sub
    set start := if t = 0 then y + 1 else 2 * c.k + 1 - t - j
    set step := if t = 0 then 2 else 1
    have hp_ge : start ≤ p := by
      dsimp only [start]; split_ifs with ht0
      · simp only [ht0, ↓reduceIte] at hp_range; exact hp_range.1
      · simp only [ht0, ↓reduceIte] at hp_range; exact hp_range
    have hble_t : Nat.ble (t_hi + 1) (g.sVal + start + 1) = false := by
      cases hb : Nat.ble (t_hi + 1) (g.sVal + start + 1)
      · rfl
      · exfalso; have := Nat.ble_eq.mp hb; omega
    rw [hble_t] at hstep_chk
    have hp_mod : (p - start) % step = 0 := by
      dsimp only [start, step]; split_ifs with ht0
      · simp only [ht0, ↓reduceIte] at hp_range; exact hp_range.2
      · exact Nat.mod_one _
    have hend := allStep_sound (by dsimp [step]; split_ifs <;> omega) hstep_chk p hp_ge (by omega) hp_mod
    rw [nmax_eq, qcapFast_eq] at hend
    have hbeq1_eq : (match Nat.beq t 1 with | true => 3 | false => 2) = (if t = 1 then 3 else 2) := by
      by_cases ht1 : t = 1
      · subst ht1; simp
      · have hb : Nat.beq t 1 = false := by cases h0 : Nat.beq t 1; rfl; exact absurd (Nat.beq_eq.mp h0) ht1
        simp [ht1, hb]
    rw [hbeq1_eq] at hend
    have hmax_lo : s_lo ≤ max t_lo (g.sVal + (p + 1)) := le_trans (by omega : s_lo ≤ t_lo) (le_max_left _ _)
    have hpt := checkEndpoints_sound (by omega) hv
      (fun q hq1 hq2 => hlin_M q (le_trans hmax_lo hq1) (le_trans hq2 ht_hi_le))
      hmax_lo (le_trans (Nat.le_add_left _ _) (le_max_right _ _)) (le_max_right _ _)
      (le_trans ht_hi_le hseg_hi) hend n (max_le ht_lo_le (by omega)) ht_hi_ge
    have hw2 : 2 ≤ (p - g.RVal + 2) / 2 + 1 := by omega
    have hdiag : diagSum (g.RVal - 1) ((p - g.RVal + 2) / 2 + 1) =
        diagSumFast (g.RVal - 1) ((p - g.RVal + 2) / 2 + 1) := (diagSumFast_eq_diagSum hw2).symm
    have hres := resBound_le_fast useO1W1 g.hh_val (by
      by_cases ht0 : t = 0
      · exact .inl ht0
      · right; simp only [ht0, ↓reduceIte] at hp_range; exact hp_range)
    have hsub_eq : S.card - g.sVal - (p + 1) = n - (g.sVal + (p + 1)) := by dsimp [n]; omega
    have hbd' : edges G S ≤ Mpwl c (n - (p + 1)) +
        (p + diagSumFast (g.RVal - 1) ((p - g.RVal + 2) / 2 + 1)) +
        resBoundFast c.k t j H h p useO1W1 +
        (n - (g.sVal + (p + 1))) * Qcap (p + 1) (p - g.RVal + 3) (if t = 1 then 3 else 2) := by
      rw [hdiag, hsub_eq] at hbd
      change edges G S ≤ Mpwl c (n - (p + 1)) + _ + _ + _ at hbd
      omega
    exact le_trans hbd' (by simpa [Nat.add_assoc] using hpt)
  · have hX4 : 4 ≤ n - g.sVal := by
      have hh := g.hh_val; unfold AdjGadget.sVal; split_ifs at hh ⊢ <;> omega
    obtain ⟨a, ha_lb, ha_ub, hbd⟩ := gadget_not_threeOn_bound g hGood hmindeg h3 hX4 (by omega) hM_sub
    unfold checkTypeSep at hsep
    dsimp only at hsep
    rw [nmax_eq] at hsep
    have ha_chk := allRange_sound hsep a ha_lb (by omega)
    rw [nmin_eq, nmax_eq] at ha_chk
    have hmax_lo : s_lo ≤ max t_lo (2 * a + u) := le_trans (by omega : s_lo ≤ t_lo) (le_max_left _ _)
    have hpt := checkEndpoints_sound (by omega) hv
      (fun q hq1 hq2 => hlin_M q (le_trans hmax_lo hq1) (le_trans hq2 ht_hi_le))
      hmax_lo (le_trans (by omega : a ≤ 2 * a + u) (le_max_right _ _)) (Nat.zero_le _)
      (le_trans ht_hi_le hseg_hi) ha_chk n (max_le ht_lo_le (by omega)) ht_hi_ge
    simp only [Nat.sub_zero, Nat.mul_zero, add_zero] at hpt
    exact le_trans hbd hpt

/-! ## 7. Master Induction & Main Certificate Theorem -/

/-- Extract the check record for the segment `(s_lo, s.hi]` containing `n`. -/
lemma checkAllSegs_mem {c : PwlCert} {knots : List ℕ} {lo val : ℕ} {segs : List PwlSeg}
    (hv : segsValid c.k lo val segs = true)
    (hchk : checkAllSegs c knots lo segs = true)
    {n : ℕ} (hn1 : lo < n) (hn2 : n ≤ 8 * c.k + 1) :
    ∃ s : PwlSeg, ∃ s_lo s_val : ℕ,
      lo ≤ s_lo ∧ s_lo < n ∧ n ≤ s.hi ∧ s.hi ≤ 8 * c.k + 1 ∧
      (2 * s.hi) / 15 ≤ s.slope ∧ s_lo + 1 ≤ s.segLo ∧
      (∀ x, s_lo + 1 ≤ x → x < s.segLo → fg c.k x ≤ Mpwl c x) ∧
      (∀ q, s_lo ≤ q → q ≤ s.hi → evalSegs lo val segs q = s_val + s.slope * (q - s_lo)) ∧
      (s.hi < s.segLo ∨
        (checkTypeOnSeg c knots s.segLo s.hi s.slope 0 0 false s.hBip s.useO1W1 = true ∧
         ((s.triMode = 1 ∧ checkTypeOnSeg c knots s.segLo s.hi s.slope 1 0 false s.hTri1 s.useO1W1 = true) ∨
          (s.triMode = 2 ∧ checkTypeOnSeg c knots s.segLo s.hi s.slope 1 0 true s.hTri1 s.useO1W1 = true ∧
            checkTypeOnSeg c knots s.segLo s.hi s.slope 1 1 false s.hTri2 s.useO1W1 = true)) ∧
         checkTypeOnSeg c knots s.segLo s.hi s.slope 2 0 false s.hT2 s.useO1W1 = true ∧
         checkTypeOnSeg c knots s.segLo s.hi s.slope 3 0 false s.hT3 s.useO1W1 = true ∧
         checkTypeOnSeg c knots s.segLo s.hi s.slope 4 0 false s.hT4 s.useO1W1 = true ∧
         checkTypeOnSeg c knots s.segLo s.hi s.slope 5 0 false s.hT5 s.useO1W1 = true ∧
         checkTypeOnSeg c knots s.segLo s.hi s.slope 6 0 false s.hT6 s.useO1W1 = true)) := by
  induction segs generalizing lo val with
  | nil => simp only [segsValid, beq_eq_true_iff] at hv; omega
  | cons s rest ih =>
    simp only [segsValid, Bool.and_eq_true, ble_eq_true_iff] at hv
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ := hv
    simp only [checkAllSegs, Bool.and_eq_true] at hchk
    obtain ⟨⟨hfg_ok, hseg_ok⟩, hrest_ok⟩ := hchk
    simp only [ble_eq_true_iff] at hfg_ok
    obtain ⟨hsegLo_ge, hfg_range⟩ := hfg_ok
    by_cases hle : n ≤ s.hi
    · refine ⟨s, lo, val, le_rfl, hn1, hle, h2, h4, hsegLo_ge,
        fun x hx1 hx2 => by
          have := allRange_sound hfg_range x hx1 (by omega)
          rw [ble_eq_true_iff, fgFast_eq] at this; exact this,
        fun q _ hq2 => evalSegs_le hq2, ?_⟩
      by_cases hlt : s.hi < s.segLo
      · exact .inl hlt
      · right
        have hble : Nat.ble (s.hi + 1) s.segLo = false := by
          cases hb : Nat.ble (s.hi + 1) s.segLo
          · rfl
          · exfalso; have := Nat.ble_eq.mp hb; omega
        rw [hble] at hseg_ok
        simp only [Bool.and_eq_true] at hseg_ok
        obtain ⟨⟨⟨⟨⟨⟨hB, hTri⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hseg_ok
        refine ⟨hB, ?_, h2, h3, h4, h5, h6⟩
        cases hm1 : Nat.beq s.triMode 1
        · rw [hm1] at hTri
          cases hm2 : Nat.beq s.triMode 2
          · rw [hm2] at hTri; cases hTri
          · rw [hm2] at hTri; simp only [Bool.and_eq_true] at hTri
            right; exact ⟨Nat.beq_eq.mp hm2, hTri.1, hTri.2⟩
        · rw [hm1] at hTri; left; exact ⟨Nat.beq_eq.mp hm1, hTri⟩
    · obtain ⟨s', s_lo, s_val, hlo1, hlo2, hhi1, hhi2, hg, hsg, hfg, heval, hok⟩ :=
        ih hrest hrest_ok (by omega)
      refine ⟨s', s_lo, s_val, by omega, hlo2, hhi1, hhi2, hg, hsg, hfg, fun q hq1 hq2 => ?_, hok⟩
      by_cases hqs : q ≤ s.hi
      · have hq_eq : q = s.hi := by omega
        have hlo_eq : s_lo = s.hi := by omega
        subst hq_eq; subst hlo_eq
        have h0 := heval s.hi le_rfl (by omega)
        simp only [Nat.sub_self, Nat.mul_zero, add_zero] at h0
        have hbase := evalSegs_at_lo hrest
        rw [evalSegs_le le_rfl]
        simp only [Nat.sub_self, Nat.mul_zero, add_zero]; omega
      · rw [evalSegs_gt (by omega : s.hi < q)]; exact heval q hq1 hq2

/-- Seed-free edge-count bound for all `S` (`S.card ≤ 8*c.k + 1`) from `checkPwlCert c = true`. -/
theorem seedFree_bound_of_pwlCert {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : PwlCert) (hok : checkPwlCert c = true) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → n ≤ 8 * c.k + 1 → Good G S c.k →
      edges G S ≤ Mpwl c n := by
  unfold checkPwlCert at hok
  simp only [Bool.and_eq_true, ble_eq_true_iff, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hk4, hknots_eq⟩, hv⟩, hsegs_chk⟩, _⟩ := hok
  rw [hknots_eq] at hsegs_chk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hn_ub hGood
    by_cases hle4k : n ≤ 4 * c.k
    · have hfg := furedi_gunderson_odd (by omega : 2 ≤ c.k) hGood.1
      rw [hScard] at hfg
      by_cases hlt4k : n < 4 * c.k
      · rw [Mpwl_lt_4k c hlt4k]; exact hfg
      · have hn4k : n = 4 * c.k := by omega
        subst hn4k
        have hfg4k : fg c.k (4 * c.k) = 4 * c.k * c.k := by
          unfold fg
          simp only [show ¬ 4 * c.k ≤ 2 * c.k by omega, show ¬ 4 * c.k < 4 * c.k by omega, ↓reduceIte]
          have : (4 * c.k) * (4 * c.k) = 4 * (4 * c.k * c.k) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [Mpwl_ge_4k c le_rfl, evalSegs_at_lo hv]
        omega
    · push Not at hle4k
      have hM_sub : ∀ T : Finset V, T ⊂ S → Good G T c.k → edges G T ≤ Mpwl c T.card := by
        intro T hTS hGT
        have hlt : T.card < n := hScard ▸ card_lt_card hTS
        exact ih T.card hlt T rfl (by omega) hGT
      obtain ⟨s, s_lo, s_val, hs_lo4k, hsn1, hsn2, hs_hiN, hgirth15, hseg_lo_ge, hseg_lo_fg, heval, hseg_ok⟩ :=
        checkAllSegs_mem hv hsegs_chk hle4k hn_ub
      have hlin_M : ∀ q, s_lo ≤ q → q ≤ s.hi → Mpwl c q = s_val + s.slope * (q - s_lo) := by
        intro q hq1 hq2
        rw [Mpwl_ge_4k c (by omega)]
        exact heval q hq1 hq2
      have hM_step : Mpwl c n = Mpwl c (n - 1) + s.slope := by
        rw [hlin_M n (by omega) hsn2, hlin_M (n - 1) (by omega) (by omega)]
        have : n - s_lo = (n - 1 - s_lo) + 1 := by omega
        rw [this]; ring
      set seg_lo := s.segLo
      by_cases hfg_zone : n < seg_lo
      · have h1 := furedi_gunderson_odd (by omega : 2 ≤ c.k) hGood.1
        rw [hScard] at h1
        exact h1.trans (hseg_lo_fg n (by omega) hfg_zone)
      · push Not at hfg_zone
        have hchecks := hseg_ok.resolve_left (by omega)
        obtain ⟨hBip_chk, hTri_chk, hT2_chk, hT3_chk, hT4_chk, hT5_chk, hT6_chk⟩ := hchecks
        by_cases hconn : ConnOn G S
        · set d := s.slope + 1
          by_cases hmindeg : ∀ v ∈ S, d ≤ deg G S v
          · have hdel_le : ∀ v ∈ S, deg G S v ≤ s.slope → edges G S ≤ Mpwl c n := by
              intro v hvS hdv
              have her := erase_edges G hvS
              have hM1 := hM_sub (S.erase v) (erase_ssubset hvS) (hGood.mono (erase_subset v S))
              rw [card_erase_of_mem hvS, hScard] at hM1
              omega
            have hSne : S.Nonempty := card_pos.mp (by omega)
            by_cases hbip : Bip G S
            · have hn6k : S.card ≤ 6 * c.k := by
                obtain ⟨A, B, hd, rfl, hA, hB⟩ := hbip
                rw [card_union_of_disjoint hd]
                have := hGood.2.1 A subset_union_left hA
                have := hGood.2.1 B subset_union_right hB
                omega
              have ht_hi_ge : S.card ≤ min s.hi (if (0 : ℕ) = 0 then 6 * c.k else 8 * c.k + 1) := by
                simp; omega
              obtain ⟨hB_basic, hB_thresh, _, _⟩ := checkTypeOnSeg_split hBip_chk (by simp; omega)
              unfold checkTypeBasic at hB_basic
              dsimp only at hB_basic
              simp only [nat_beq_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                ble_eq_true_iff, beq_eq_true_iff] at hB_basic
              have hH4 : 4 ≤ s.hBip := hB_basic.1.1.1.1
              have hHev' : s.hBip % 2 = 0 := hB_basic.1.1.1.2
              unfold checkTypeThresh at hB_thresh
              simp only [↓reduceIte, ble_eq_true_iff] at hB_thresh
              have htest : (s.hBip + 1) * (S.card - 2) < (d - 1) * (2 * (d - 2)) := by
                have hle_hi : S.card - 2 ≤ min s.hi (6 * c.k) - 2 := by omega
                have h1 := Nat.mul_le_mul_left (s.hBip + 1) hle_hi
                dsimp only [d]; omega
              obtain ⟨y, _, _, ⟨g⟩⟩ := build_gadget_III (k := c.k) (H := s.hBip) hH4 hHev' hbip
                (by omega) hGood.2.2 hmindeg htest
              rw [← hScard]
              exact finish_gadget_of_check hk4 hv hs_lo4k (by omega) hs_hiN (by omega) (fun _ => rfl)
                hlin_M hBip_chk (by omega) (by omega) (by simp; omega) ht_hi_ge hGood hmindeg hM_sub g
            · obtain ⟨t, ht1, ⟨f, cf⟩, hmin⟩ := exists_shortest_odd_cycle hconn hSne hbip
              by_cases ht1_eq : t = 1
              · subst ht1_eq
                rcases hTri_chk with ⟨_, hOrd_chk⟩ | ⟨_, hHi_chk, hMx_chk⟩
                · obtain ⟨hO_basic, hO_thresh, _, _⟩ := checkTypeOnSeg_split hOrd_chk (by simp; omega)
                  unfold checkTypeBasic at hO_basic
                  dsimp only at hO_basic
                  simp only [Bool.and_eq_true, ble_eq_true_iff] at hO_basic
                  have hH4 : 4 ≤ s.hTri1 := hO_basic.1.1.1.1
                  unfold checkTypeThresh at hO_thresh
                  simp only [nat_beq_self, Bool.not_false, Bool.and_true,
                    show min s.hi (if (1 : ℕ) = 0 then 6 * c.k else 8 * c.k + 1) = s.hi by simp; omega,
                    Bool.and_eq_true, ble_eq_true_iff] at hO_thresh
                  have htest : (s.hTri1 + 1) * (S.card - 3) < (d - 2) * (2 * (d - 3) - (s.hTri1 - 1)) := by
                    have h1 := Nat.mul_le_mul_left (s.hTri1 + 1) (by omega : S.card - 3 ≤ s.hi - 3)
                    dsimp only [d]; omega
                  obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_I_tri (k := c.k) (H := s.hTri1) (d := d) (dv := d)
                    hH4 hGood.1 hmindeg (cf.mem 0) (cf.mem 1) (cf.mem 2)
                    (cf.adj 0) (cf.adj 2).symm (cf.adj 1) (hmindeg _ (cf.mem 0)) htest
                  rw [← hScard]
                  exact finish_gadget_of_check hk4 hv hs_lo4k (by omega) hs_hiN (by omega) (by omega)
                    hlin_M hOrd_chk (by omega) (by omega) (by simp; omega) (by simp; omega) hGood hmindeg hM_sub g
                · by_contra hgt
                  push Not at hgt
                  set dv := max d ((2 * (Mpwl c (n - 1) + d) + n - 1) / n)
                  have hex_high : ∃ w ∈ S, dv ≤ deg G S w := by
                    by_contra hno_w
                    push Not at hno_w
                    have hsum_deg := sum_deg_eq_two_edges G S
                    have hle_sum : ∑ w ∈ S, deg G S w ≤ n * (dv - 1) := by
                      calc ∑ w ∈ S, deg G S w ≤ ∑ _ ∈ S, (dv - 1) :=
                            sum_le_sum fun w hw => by have := hno_w w hw; omega
                        _ = S.card * (dv - 1) := by simp
                        _ = n * (dv - 1) := by rw [hScard]
                    by_cases hdv_eq : dv = d
                    · obtain ⟨w, hw⟩ := hSne
                      have := hno_w w hw; have := hmindeg w hw; omega
                    · have hdv_ceil : dv = (2 * (Mpwl c (n - 1) + d) + n - 1) / n := by
                        dsimp only [dv] at hdv_eq ⊢; omega
                      have hlt_n : n * (dv - 1) < 2 * (Mpwl c (n - 1) + d) := by
                        have hpos : 0 < dv := by dsimp [dv]; omega
                        have h1 : n * dv ≤ 2 * (Mpwl c (n - 1) + d) + n - 1 := by
                          rw [hdv_ceil]; exact Nat.mul_div_le _ _
                        have h2 : n * (dv - 1) + n = n * dv := by
                          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
                        omega
                      omega
                  obtain ⟨w, hwS, hwdv⟩ := hex_high
                  by_cases hwT : OnTriangle G S w
                  · obtain ⟨u, huS, x, hxS, hwu, hwx, hux⟩ := hwT
                    obtain ⟨hH_basic, hH_thresh, _, _⟩ := checkTypeOnSeg_split hHi_chk (by simp; omega)
                    unfold checkTypeBasic at hH_basic
                    dsimp only at hH_basic
                    simp only [Bool.and_eq_true, ble_eq_true_iff] at hH_basic
                    have hH4 : 4 ≤ s.hTri1 := hH_basic.1.1.1.1
                    unfold checkTypeThresh at hH_thresh
                    simp only [nat_beq_self, Bool.not_true, Bool.and_false, Bool.and_true,
                      show (if (2 : ℕ) ≤ 1 then max seg_lo (((2 * 1 + 1) * (s.slope + 1) + 1) / 2) else seg_lo) = seg_lo by simp,
                      show min s.hi (if (1 : ℕ) = 0 then 6 * c.k else 8 * c.k + 1) = s.hi by simp; omega,
                      Bool.and_eq_true] at hH_thresh
                    have hth_n := allRange_sound hH_thresh.2 n hfg_zone hsn2
                    simp only [Bool.and_eq_true, ble_eq_true_iff, nmax_eq] at hth_n
                    have htest : (s.hTri1 + 1) * (S.card - 3) < (dv - 2) * (2 * (d - 3) - (s.hTri1 - 1)) := by
                      rw [hScard]; dsimp only [dv, d]; omega
                    obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_I_tri (k := c.k) (H := s.hTri1) (d := d) (dv := dv)
                      hH4 hGood.1 hmindeg hwS huS hxS hwu hwx hux hwdv htest
                    have hle_M := finish_gadget_of_check hk4 hv hs_lo4k (by omega) hs_hiN (by omega) (by omega)
                      hlin_M hHi_chk (by omega) (by omega) (by simp; omega) (by simp; omega) hGood hmindeg hM_sub g
                    rw [hScard] at hle_M; omega
                  · have hhasT : ∃ u ∈ S, OnTriangle G S u :=
                      ⟨f 0, cf.mem 0, f 1, cf.mem 1, f 2, cf.mem 2, cf.adj 0, (cf.adj 2).symm, cf.adj 1⟩
                    obtain ⟨hM_basic, hM_thresh, _, _⟩ := checkTypeOnSeg_split hMx_chk (by simp; omega)
                    unfold checkTypeBasic at hM_basic
                    dsimp only at hM_basic
                    simp only [Bool.and_eq_true, ble_eq_true_iff] at hM_basic
                    have hH4 : 4 ≤ s.hTri2 := hM_basic.1.1.1.1
                    unfold checkTypeThresh at hM_thresh
                    have hb10 : Nat.beq 1 0 = false := rfl
                    simp only [hb10, nat_beq_self, Bool.not_false, Bool.and_false, Bool.and_true,
                      show min s.hi (if (1 : ℕ) = 0 then 6 * c.k else 8 * c.k + 1) = s.hi by simp; omega,
                      Bool.and_eq_true, ble_eq_true_iff] at hM_thresh
                    have htest : (s.hTri2 + 1) * (S.card - 4) < (d - 1) * (2 * (d - 4)) := by
                      have h1 := Nat.mul_le_mul_left (s.hTri2 + 1) (by omega : S.card - 4 ≤ s.hi - 4)
                      dsimp only [d]; omega
                    obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_II (k := c.k) (H := s.hTri2) (d := d)
                      hH4 hconn hGood.1 hmindeg hhasT ⟨w, hwS, hwT⟩ htest
                    have hle_M := finish_gadget_of_check hk4 hv hs_lo4k (by omega) hs_hiN (by omega) (by omega)
                      hlin_M hMx_chk (by omega) (by omega) (by simp; omega) (by simp; omega) hGood hmindeg hM_sub g
                    rw [hScard] at hle_M; omega
              · have ht2 : 2 ≤ t := by omega
                by_cases hgirth : (2 * n) / (2 * t + 1) ≤ s.slope
                · obtain ⟨v, hvC, hv_bd⟩ := odd_girth_min_deg_le ht2 cf hmin
                  have hdv : deg G S v ≤ s.slope := by
                    have h1 : deg G S v ≤ (2 * S.card) / (2 * t + 1) :=
                      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t + 1)).mpr (by rw [Nat.mul_comm]; exact hv_bd)
                    rw [hScard] at h1; omega
                  exact hdel_le v (cf.sub hvC) hdv
                · have ht_le6 : t ≤ 6 := by
                    by_contra h7
                    have h1 : (2 * n) / (2 * t + 1) ≤ (2 * s.hi) / 15 := by
                      calc (2 * n) / (2 * t + 1) ≤ (2 * s.hi) / (2 * t + 1) := Nat.div_le_div_right (by omega)
                        _ ≤ (2 * s.hi) / 15 := Nat.div_le_div_left (by omega) (by omega)
                    omega
                  have hge_tlo : ((2 * t + 1) * (s.slope + 1) + 1) / 2 ≤ n := by
                    have h1 : (2 * t + 1) * (s.slope + 1) ≤ 2 * n := by
                      by_contra hlt
                      have : (2 * n) / (2 * t + 1) < s.slope + 1 := Nat.div_lt_of_lt_mul (by omega)
                      omega
                    omega
                  have hrun_ge2 : ∀ H : ℕ,
                      checkTypeOnSeg c (certKnots c) seg_lo s.hi s.slope t 0 false H s.useO1W1 = true →
                      edges G S ≤ Mpwl c n := by
                    intro H hT_chk
                    obtain ⟨hT_basic, hT_thresh, _, _⟩ := checkTypeOnSeg_split hT_chk (by simp [ht2, show t ≠ 0 by omega]; omega)
                    unfold checkTypeBasic at hT_basic
                    simp only [Bool.and_eq_true, ble_eq_true_iff] at hT_basic
                    have hH4 : 4 ≤ H := hT_basic.1.1.1.1
                    unfold checkTypeThresh at hT_thresh
                    have hb0 : Nat.beq t 0 = false := by cases h0 : Nat.beq t 0; rfl; exfalso; have := Nat.beq_eq.mp h0; omega
                    have hb1 : Nat.beq t 1 = false := by cases h0 : Nat.beq t 1; rfl; exfalso; have := Nat.beq_eq.mp h0; omega
                    simp only [hb0, hb1, Bool.false_and,
                      show min s.hi (if t = 0 then 6 * c.k else 8 * c.k + 1) = s.hi by simp [show t ≠ 0 by omega]; omega,
                      Bool.and_eq_true, ble_eq_true_iff] at hT_thresh
                    have htest : (H + 1) * (S.card - (2 * t + 1)) < (d - 2) * (2 * (d - 2)) := by
                      have h1 := Nat.mul_le_mul_left (H + 1) (by omega : S.card - (2 * t + 1) ≤ s.hi - (2 * t + 1))
                      dsimp only [d]; omega
                    obtain ⟨h, _, ⟨g⟩⟩ := build_gadget_I_ge2 ht2 hH4 hGood.1 hmindeg cf hmin htest
                    rw [← hScard]
                    exact finish_gadget_of_check hk4 hv hs_lo4k (by omega) hs_hiN ht_le6 (by omega)
                      hlin_M hT_chk (by omega) (by omega) (by simp [ht2]; omega)
                      (by simp [show t ≠ 0 by omega]; omega) hGood hmindeg hM_sub g
                  have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
                  rcases ht_cases with rfl | rfl | rfl | rfl | rfl
                  · exact hrun_ge2 s.hT2 hT2_chk
                  · exact hrun_ge2 s.hT3 hT3_chk
                  · exact hrun_ge2 s.hT4 hT4_chk
                  · exact hrun_ge2 s.hT5 hT5_chk
                  · exact hrun_ge2 s.hT6 hT6_chk
          · push Not at hmindeg
            obtain ⟨v, hvS, hvlt⟩ := hmindeg
            have her := erase_edges G hvS
            have hM1 := hM_sub (S.erase v) (erase_ssubset hvS) (hGood.mono (erase_subset v S))
            rw [card_erase_of_mem hvS, hScard] at hM1
            omega
        · obtain ⟨A, B, hAS, hBS, hdisj, hunion, hA_pos, hB_pos, hE⟩ :=
            disconnected_split (by omega : 2 ≤ S.card) hconn
          rw [hScard] at hB_pos
          have hcard_sum : A.card + B.card = n := by
            rw [← card_union_of_disjoint hdisj, hunion, hScard]
          have hA_ssub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨hAS, fun heq => by rw [heq, hScard] at hB_pos; omega⟩
          have hB_ssub : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨hBS, fun heq => by rw [heq, hScard] at hcard_sum; omega⟩
          have hMA := hM_sub A hA_ssub (hGood.mono hAS)
          have hMB := hM_sub B hB_ssub (hGood.mono hBS)
          have hsup := Mpwl_superadd (by omega : 2 ≤ c.k) hv hA_pos (by omega : A.card < n)
            (by omega) hn_ub
          have hB_eq : B.card = n - A.card := by omega
          rw [hB_eq] at hMB
          omega

/-- **Master Pure-Kernel PWL Certificate Theorem:**
Any `c : PwlCert` passing `checkPwlCert c = true` (discharged by `decide +kernel`) immediately proves
the odd-cycle upper bound for `k = c.k` (given `α ≤ 3*k` from `UniformBridge`)! -/
theorem odd_tail_of_pwlCert (cert : PwlCert) (hok : checkPwlCert cert = true)
    {c : Fin 3 → SimpleGraph (Fin (8 * cert.k + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * cert.k + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * cert.k + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * cert.k)) :
    False := by
  have hok_copy := hok
  unfold checkPwlCert at hok_copy
  simp only [Bool.and_eq_true, ble_eq_true_iff] at hok_copy
  obtain ⟨⟨⟨⟨hk4, _⟩, _⟩, _⟩, hcoup⟩ := hok_copy
  refine coupling_contradiction (k := cert.k) (M_N := Mpwl cert (8 * cert.k + 1)) hk4 hc hnoC halpha ?_
    (checkCoupling_sound hk4 hcoup)
  intro i hsf
  exact seedFree_bound_of_pwlCert cert hok (8 * cert.k + 1) univ (by simp) le_rfl ⟨hnoC i, halpha i, hsf⟩

end OddTail556
