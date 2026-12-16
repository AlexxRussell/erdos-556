module

public import Mathlib
public import Erdos556Lib.OddLocalMath
public import Erdos556Lib.OddArcWitness

@[expose] public section

/-!
# Pure-Kernel Weighted-Attachment Certificate Verifier (`OddAttachCert`)

Certifies `crossEdges G (S \ verts f) (verts f) ≤ p * u + b` for any odd cycle `f : Fin ℓ → V`
(`ℓ = 2*k + 1 + 2*m`, `m ≥ 1`) in `G[S]` avoiding odd cycles `2*k + 1, ..., ℓ - 2`, with
minimum degree `∀ i, k + 1 ≤ deg G S (f i)` and exterior count `mn ≤ u ≤ mx`.

The verifier uses `rfl` and `decide` with the standard axioms.
1. Packed-`Nat` `ArcSeg` witnesses checked by `OddMidWitness.arcCheck`.
2. Depth-6 binary lookup trie `Trie6` for O(1)-step forbidden-pair bitmask lookup (`ℓ ≤ 64`).
3. `MaskCapCert` (weighted forbidden-clique covers + optional vertex split) for O(ℓ) leaf checks.
4. `AttachNode` / `AttachEnum` recursive pinning tree with dihedral canonicalization at depth `0`
   and ascending-mask tie-breaking at depth `s ≥ 2`.
-/

open SimpleGraph Finset OddMidLocal OddMidWitness

namespace OddMidAttachV3
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-! ## 1. Bitmask & Witness Primitives -/

/-- Unpack a compact `Nat`-encoded `List ArcSeg` (low 3 bits = count, 16 bits per segment). -/
def unpackArcsAux : ℕ → ℕ → List ArcSeg → List ArcSeg
  | 0, _, acc => acc.reverse
  | n + 1, w, acc =>
    let u := w &&& 63
    let v := (w >>> 6) &&& 63
    let fwd := ((w >>> 12) &&& 1) == 1
    let viaRaw := (w >>> 13) &&& 7
    let via := if viaRaw == 0 then none else some (viaRaw - 1)
    unpackArcsAux n (w >>> 16) (⟨u, v, fwd, via⟩ :: acc)

def unpackArcs (w : ℕ) : List ArcSeg :=
  unpackArcsAux (w &&& 7) (w >>> 3) []

/-- Popcount of the lowest `ℓ` bits of `m`. -/
def popAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc => popAux n (m >>> 1) (acc + (m &&& 1))

def popCount (ℓ m : ℕ) : ℕ := popAux ℓ m 0

/-- Clear all bits of `c` from `a`: `a - (a &&& c)` (exact on `Nat`, no `~~~`). -/
@[inline] def bitDiff (a c : ℕ) : ℕ := a - (a &&& c)

private lemma testBit_one_iff (n : ℕ) : (1 : ℕ).testBit n = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (show 1 < 2 ^ (n + 1) from Nat.one_lt_two_pow (by omega))]

private lemma nat_add_eq_or_of_and_zero : ∀ a b : ℕ, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 : (a &&& b).testBit 0 = false := by rw [hab]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun x => x.testBit (j + 1)) hab
        rwa [Nat.testBit_and, Nat.zero_testBit] at this
      have hrec := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2) hdiv_and
      have hbit0 : (a % 2) + (b % 2) = (a % 2) ||| (b % 2) := by
        have hma : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmb : b % 2 < 2 := Nat.mod_lt _ (by omega)
        have h1 : a.testBit 0 = decide (a % 2 = 1) := by rw [Nat.testBit_zero]
        have h2 : b.testBit 0 = decide (b % 2 = 1) := by rw [Nat.testBit_zero]
        interval_cases a % 2 <;> interval_cases b % 2 <;> simp_all
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        have hma : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmb : b % 2 < 2 := Nat.mod_lt _ (by omega)
        have hte : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at hte
        have hmab : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (a ||| b) % 2 <;> interval_cases a % 2 <;> interval_cases b % 2 <;> simp_all
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdab := Nat.div_add_mod (a ||| b) 2
      omega

lemma testBit_bitDiff (a c i : ℕ) :
    (bitDiff a c).testBit i = (a.testBit i && !(c.testBit i)) := by
  unfold bitDiff
  have hz : (a &&& c) &&& (a ^^^ (a &&& c)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit j <;> cases c.testBit j <;> rfl
  have hxor : (a &&& c) + (a ^^^ (a &&& c)) = a := by
    rw [nat_add_eq_or_of_and_zero _ _ hz]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases a.testBit j <;> cases c.testBit j <;> rfl
  have heq : a - (a &&& c) = a ^^^ (a &&& c) := by omega
  rw [heq, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases c.testBit i <;> rfl

lemma testBit_sub_pow (a v i : ℕ) (hv : a.testBit v = true) :
    (a - (1 <<< v)).testBit i = (a.testBit i && decide (i ≠ v)) := by
  have h : a &&& (1 <<< v) = 1 <<< v := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_one_iff]
    by_cases hj : j = v
    · subst hj; simp [hv]
    · by_cases hle : v ≤ j
      · simp [hle, show j - v ≠ 0 by omega]
      · simp [hle]
  have hdiff : a - (1 <<< v) = bitDiff a (1 <<< v) := by unfold bitDiff; rw [h]
  rw [hdiff, testBit_bitDiff, Nat.testBit_shiftLeft, testBit_one_iff]
  by_cases hi : i = v
  · subst hi; simp
  · by_cases hle : v ≤ i
    · simp [hle, hi, show i - v ≠ 0 by omega]
    · simp [hle, hi]

lemma testBit_fullMask_iff (ℓ i : ℕ) : ((1 <<< ℓ) - 1).testBit i = decide (i < ℓ) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

lemma popCount_eq_card (ℓ m : ℕ) :
    popCount ℓ m = (Finset.univ.filter (fun i : Fin ℓ => m.testBit i.val = true)).card := by
  unfold popCount
  suffices ∀ n k acc,
      popAux n (m >>> k) acc =
      acc + ((Finset.range n).filter (fun j => m.testBit (k + j) = true)).card by
    have h := this ℓ 0 0
    simp only [Nat.shiftRight_zero, Nat.zero_add] at h
    rw [h]
    refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq; exact congrArg Fin.val heq
    · intro i hi; exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  intro n
  induction n with
  | zero => intro k acc; simp [popAux]
  | succ n ih =>
    intro k acc
    rw [popAux, ← Nat.shiftRight_add, ih (k + 1)]
    have hbit : (m >>> k) &&& 1 = if m.testBit k = true then 1 else 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      have hlt : m / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases m / 2 ^ k % 2 <;> simp
    have hsplit : (Finset.range (n + 1)).filter (fun j => m.testBit (k + j) = true) =
        (if m.testBit k = true then {0} else ∅) ∪
        ((Finset.range n).filter (fun j => m.testBit (k + 1 + j) = true)).image (· + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases x with
      | zero => split_ifs with hb <;> simp [hb]
      | succ x' =>
        have hk' : k + (x' + 1) = k + 1 + x' := by omega
        split_ifs with hb
        · simp only [Finset.mem_singleton, Nat.succ_ne_zero, false_or, Nat.add_right_cancel_iff,
                     exists_eq_right, hk', Nat.add_lt_add_iff_right]
        · simp only [Finset.notMem_empty, false_or, Nat.add_right_cancel_iff,
                     exists_eq_right, hk', Nat.add_lt_add_iff_right]
    have hdisj : Disjoint (if m.testBit k = true then ({0} : Finset ℕ) else ∅)
        (((Finset.range n).filter (fun j => m.testBit (k + 1 + j) = true)).image (· + 1)) := by
      split_ifs <;> simp
    rw [hbit, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty, Nat.add_zero] <;> omega

/-- Bitmask representation of `A : Finset (Fin ℓ)`. -/
def maskOfFinset {ℓ : ℕ} (A : Finset (Fin ℓ)) : ℕ :=
  A.sum (fun i => 1 <<< i.val)

lemma testBit_maskOfFinset {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    ∀ i : ℕ, (maskOfFinset A).testBit i = decide (∃ hi : i < ℓ, (⟨i, hi⟩ : Fin ℓ) ∈ A) := by
  unfold maskOfFinset
  induction A using Finset.induction_on with
  | empty => intro i; simp
  | insert a s ha ih =>
    intro i
    rw [Finset.sum_insert ha]
    have hdisj : (1 <<< a.val) &&& (s.sum fun x => 1 <<< x.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft, testBit_one_iff, ih j]
      by_cases hj : j = a.val
      · subst hj
        simp only [le_refl, decide_true, Nat.sub_self, Bool.and_self, Bool.true_and, decide_eq_false_iff_not]
        rintro ⟨_, hmem⟩; exact ha hmem
      · by_cases hle : a.val ≤ j
        · simp [hle, show j - a.val ≠ 0 by omega]
        · simp [hle]
    have hadd : (1 <<< a.val) + (s.sum fun x => 1 <<< x.val) =
        (1 <<< a.val) ||| (s.sum fun x => 1 <<< x.val) :=
      nat_add_eq_or_of_and_zero _ _ hdisj
    rw [hadd, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_iff, ih i]
    by_cases he : i = a.val
    · subst he
      simp [a.isLt]
    · have hleft : (decide (a.val ≤ i) && decide (i - a.val = 0)) = false := by
        by_cases hj : a.val ≤ i
        · simp [hj, show i - a.val ≠ 0 by omega]
        · simp [hj]
      rw [hleft, Bool.false_or]
      congr 1; apply propext
      constructor
      · rintro ⟨hi, hm⟩; exact ⟨hi, Finset.mem_insert_of_mem hm⟩
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_insert.mp hm with h | h
        · exact (he (congrArg Fin.val h)).elim
        · exact ⟨hi, h⟩

lemma popCount_maskOfFinset {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    popCount ℓ (maskOfFinset A) = A.card := by
  rw [popCount_eq_card]
  congr 1; ext i
  simp [testBit_maskOfFinset A i.val, i.isLt]

lemma maskOfFinset_inj {ℓ : ℕ} {A B : Finset (Fin ℓ)} (h : maskOfFinset A = maskOfFinset B) : A = B := by
  ext i
  have hb := congrArg (fun n => n.testBit i.val) h
  simpa [testBit_maskOfFinset, i.isLt] using hb

/-! ## 2. Dihedral Canonicalization on `Fin ℓ` -/

/-- Rotate bitmask `m` (on `ℓ` bits) left by `1`: bit `i` moves to `(i + 1) % ℓ`. -/
@[inline] def rotLeft1 (ℓ m : ℕ) : ℕ :=
  ((m <<< 1) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - 1))

def rotLeft (ℓ m : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => rotLeft ℓ (rotLeft1 ℓ m) t

def revMaskAux (ℓ m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := if m.testBit i then acc ||| (1 <<< (ℓ - 1 - i)) else acc
    revMaskAux ℓ m i acc'

def revMask (ℓ m : ℕ) : ℕ := revMaskAux ℓ m ℓ 0

def checkRotGe (ℓ m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, cur => decide (m ≤ cur) && checkRotGe ℓ m n (rotLeft1 ℓ cur)

/-- `m` is lex-min (smallest `Nat` value) among all `2 * ℓ` dihedral images of `m`. -/
def isCanonMask (ℓ m : ℕ) : Bool :=
  checkRotGe ℓ m ℓ m && checkRotGe ℓ m ℓ (revMask ℓ m)

/-- O(1) bit-shift rotation of an `ℓ`-bit mask left by `t` (`0 ≤ t < ℓ`). -/
@[inline] def rotLeftFast (ℓ m t : ℕ) : ℕ :=
  if t == 0 then m else ((m <<< t) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - t))

private lemma le_of_testBit_imp : ∀ a b : ℕ, (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b himp
    by_cases ha : a = 0
    · subst ha; exact Nat.zero_le b
    · have hdiv : a / 2 ≤ b / 2 := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2) fun j hj => by
        rw [Nat.testBit_div_two] at hj ⊢
        exact himp (j + 1) hj
      have hmod : a % 2 ≤ b % 2 := by
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb2 : b % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases h1 : a % 2 = 1
        · have hb1 : b.testBit 0 = true := himp 0 (by rw [Nat.testBit_zero]; simp [h1])
          rw [Nat.testBit_zero] at hb1; simp only [decide_eq_true_eq] at hb1; omega
        · omega
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      omega

private lemma checkRotGe_le {ℓ m : ℕ} : ∀ n cur,
    checkRotGe ℓ m n cur = true → ∀ t < n, m ≤ rotLeft ℓ cur t := by
  intro n
  induction n with
  | zero => intro _ _ t ht; omega
  | succ n ih =>
    intro cur h t ht
    simp only [checkRotGe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t' => exact ih _ h.2 t' (by omega)

private lemma testBit_revMaskAux (ℓ m : ℕ) : ∀ n acc, n ≤ ℓ →
    ∀ j, (revMaskAux ℓ m n acc).testBit j =
      (acc.testBit j || decide (∃ i < n, j = ℓ - 1 - i ∧ m.testBit i = true)) := by
  intro n
  induction n with
  | zero => intro acc _ j; simp [revMaskAux]
  | succ n ih =>
    intro acc hn j
    rw [revMaskAux, ih _ (by omega) j]
    split_ifs with hmn
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_iff]
      cases ha : acc.testBit j
      · simp only [Bool.false_or]
        by_cases hj : j = ℓ - 1 - n
        · subst hj; simp only [le_refl, decide_true, Nat.sub_self, Bool.and_self, Bool.true_or,
                               true_eq_decide_iff]; exact ⟨n, by omega, rfl, hmn⟩
        · have hbit : (decide (ℓ - 1 - n ≤ j) && decide (j - (ℓ - 1 - n) = 0)) = false := by
            by_cases hle : ℓ - 1 - n ≤ j
            · simp [hle, show j - (ℓ - 1 - n) ≠ 0 by omega]
            · simp [hle]
          rw [hbit, Bool.false_or]
          congr 1; apply propext; constructor
          · rintro ⟨i, hi, rfl, hm⟩; exact ⟨i, by omega, rfl, hm⟩
          · rintro ⟨i, hi, heq, hm⟩
            by_cases hin : i = n
            · subst hin; exact (hj heq).elim
            · exact ⟨i, by omega, heq, hm⟩
      · simp
    · cases ha : acc.testBit j
      · simp only [Bool.false_or]
        congr 1; apply propext; constructor
        · rintro ⟨i, hi, rfl, hm⟩; exact ⟨i, by omega, rfl, hm⟩
        · rintro ⟨i, hi, heq, hm⟩
          by_cases hin : i = n
          · subst hin; exact (hmn hm).elim
          · exact ⟨i, by omega, heq, hm⟩
      · simp

private lemma revMask_hi {ℓ m j : ℕ} (hj : ℓ ≤ j) : (revMask ℓ m).testBit j = false := by
  rw [revMask, testBit_revMaskAux ℓ m ℓ 0 le_rfl j, Nat.zero_testBit, Bool.false_or]
  apply decide_eq_false; rintro ⟨i, hi, hjeq, _⟩; omega

private lemma revMask_bit_imp {ℓ a b : ℕ} (himp : ∀ i < ℓ, a.testBit i = true → b.testBit i = true) :
    ∀ j, (revMask ℓ a).testBit j = true → (revMask ℓ b).testBit j = true := by
  intro j hj
  rw [revMask, testBit_revMaskAux ℓ a ℓ 0 le_rfl j, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hj
  rw [revMask, testBit_revMaskAux ℓ b ℓ 0 le_rfl j, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
  obtain ⟨i, hi, rfl, ha⟩ := hj
  exact ⟨i, hi, rfl, himp i hi ha⟩

private lemma testBit_rotLeft1 {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : ∀ j, ℓ ≤ j → m.testBit j = false)
    (i : ℕ) (hi : i < ℓ) :
    (rotLeft1 ℓ m).testBit i = m.testBit ((i + ℓ - 1) % ℓ) := by
  unfold rotLeft1
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      testBit_fullMask_iff]
  simp only [hi, decide_true, Bool.and_true]
  cases i with
  | zero =>
    simp only [Nat.not_le.mpr (by omega : 0 < 1), decide_false, Bool.false_and, Bool.false_or,
               Nat.zero_add]
    have h1 : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_zero]
  | succ i' =>
    have hhi : m.testBit (ℓ - 1 + (i' + 1)) = false := hm _ (by omega)
    rw [hhi, Bool.or_false]
    simp only [show 1 ≤ i' + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel]
    have : (i' + 1 + ℓ - 1) % ℓ = i' := by
      rw [show i' + 1 + ℓ - 1 = i' + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]

private lemma rotLeft1_lt {ℓ m : ℕ} (_hℓ : 1 ≤ ℓ) (hm : ∀ j, ℓ ≤ j → m.testBit j = false) :
    ∀ j, ℓ ≤ j → (rotLeft1 ℓ m).testBit j = false := by
  intro j hj
  unfold rotLeft1
  rw [Nat.testBit_or, Nat.testBit_and, testBit_fullMask_iff, Nat.testBit_shiftRight]
  have h1 : decide (j < ℓ) = false := decide_eq_false (by omega)
  have h2 : m.testBit (ℓ - 1 + j) = false := hm _ (by omega)
  simp [h1, h2]

private lemma testBit_rotLeft {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ t m, (∀ j, ℓ ≤ j → m.testBit j = false) →
      ∀ j, (rotLeft ℓ m t).testBit j = if j < ℓ then m.testBit ((j + t * (ℓ - 1)) % ℓ) else false := by
  intro t
  induction t with
  | zero =>
    intro m hm j
    simp only [rotLeft, Nat.zero_mul, Nat.add_zero]
    by_cases hj : j < ℓ
    · rw [if_pos hj, Nat.mod_eq_of_lt hj]
    · rw [if_neg hj]; exact hm j (by omega)
  | succ t ih =>
    intro m hm j
    rw [rotLeft, ih (rotLeft1 ℓ m) (rotLeft1_lt hℓ hm) j]
    by_cases hj : j < ℓ
    · rw [if_pos hj, if_pos hj, testBit_rotLeft1 hℓ hm _ (Nat.mod_lt _ (by omega))]
      congr 1
      have h1 : (j + t * (ℓ - 1)) % ℓ + ℓ - 1 = (j + t * (ℓ - 1)) % ℓ + (ℓ - 1) := by omega
      rw [h1, Nat.mod_add_mod, Nat.add_assoc, show t * (ℓ - 1) + (ℓ - 1) = (t + 1) * (ℓ - 1) by rw [Nat.succ_mul]]
    · rw [if_neg hj, if_neg hj]

private lemma testBit_rotLeftFast {ℓ m t : ℕ} (ht : t < ℓ)
    (hm : ∀ j, ℓ ≤ j → m.testBit j = false) (j : ℕ) :
    (rotLeftFast ℓ m t).testBit j = if j < ℓ then m.testBit ((j + t * (ℓ - 1)) % ℓ) else false := by
  unfold rotLeftFast
  by_cases ht0 : t = 0
  · subst ht0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    by_cases hj : j < ℓ
    · rw [if_pos hj, Nat.mod_eq_of_lt hj]
    · rw [if_neg hj]; exact hm j (by omega)
  · simp only [beq_iff_eq, ht0, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
               Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_fullMask_iff]
    by_cases hj : j < ℓ
    · rw [if_pos hj, decide_eq_true hj, Bool.and_true]
      by_cases htj : t ≤ j
      · have hhi : m.testBit (ℓ - t + j) = false := hm _ (by omega)
        rw [hhi, Bool.or_false, decide_eq_true htj, Bool.true_and]
        have hmod : (j + t * (ℓ - 1)) % ℓ = j - t := by
          have heq : j + t * (ℓ - 1) = (j - t) + t * ℓ := by
            have := Nat.mul_sub_left_distrib t ℓ 1
            rw [Nat.mul_one] at this
            have : t ≤ t * ℓ := Nat.le_mul_of_pos_right t (by omega)
            omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      · rw [decide_eq_false htj, Bool.false_and, Bool.false_or]
        have hmod : (j + t * (ℓ - 1)) % ℓ = ℓ - t + j := by
          have heq : j + t * (ℓ - 1) = (ℓ - t + j) + (t - 1) * ℓ := by
            have h1 := Nat.mul_sub_left_distrib t ℓ 1
            have h2 := Nat.mul_sub_right_distrib t 1 ℓ
            rw [Nat.mul_one] at h1
            rw [Nat.one_mul] at h2
            have : t ≤ t * ℓ := Nat.le_mul_of_pos_right t (by omega)
            have : ℓ ≤ t * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
            omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
    · rw [if_neg hj, decide_eq_false hj, Bool.and_false, Bool.false_or]
      exact hm _ (by omega)

private lemma testBit_rotLeftFast_sub {ℓ m t j : ℕ} (ht : t < ℓ)
    (hm : ∀ r, ℓ ≤ r → m.testBit r = false) (hj : j < ℓ) :
    (rotLeftFast ℓ m t).testBit j = m.testBit ((j + ℓ - t) % ℓ) := by
  rw [testBit_rotLeftFast ht hm j, if_pos hj]
  congr 1
  have hmul : t * (ℓ - 1) + t = t * ℓ := by
    have := Nat.mul_sub_left_distrib t ℓ 1
    rw [Nat.mul_one] at this
    have : t ≤ t * ℓ := Nat.le_mul_of_pos_right t (by omega)
    omega
  by_cases htj : t ≤ j
  · have h1 : j + t * (ℓ - 1) = (j - t) + t * ℓ := by omega
    have h2 : j + ℓ - t = (j - t) + ℓ := by omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mod_right]
  · have h1 : j + t * (ℓ - 1) = (j + ℓ - t) + (t - 1) * ℓ := by
      have := Nat.mul_sub_right_distrib t 1 ℓ
      rw [Nat.one_mul] at this
      have : ℓ ≤ t * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
      omega
    rw [h1, Nat.add_mul_mod_self_right]

private lemma mod_sub_add_cancel {ℓ x y : ℕ} (_hℓ : 0 < ℓ) (hx : x < ℓ) (hy : y < ℓ) :
    (y + (x + ℓ - y) % ℓ) % ℓ = x := by
  rw [Nat.add_mod_mod, show y + (x + ℓ - y) = x + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma mod_add_sub_cancel {ℓ x g : ℕ} (_hℓ : 0 < ℓ) (hg : g ≤ ℓ) :
    ((x + g) % ℓ + (ℓ - g)) % ℓ = x % ℓ := by
  rw [Nat.mod_add_mod, show x + g + (ℓ - g) = x + ℓ by omega, Nat.add_mod_right]

private lemma testBit_rotLeftFast_add {ℓ m g j : ℕ} (hg0 : 0 < g) (hg : g < ℓ)
    (hm : ∀ r, ℓ ≤ r → m.testBit r = false) (hj : j < ℓ) :
    (rotLeftFast ℓ m (ℓ - g)).testBit j = m.testBit ((j + g) % ℓ) := by
  rw [testBit_rotLeftFast_sub (by omega) hm hj]
  congr 1; congr 1; omega

private lemma testBit_and_ne_zero {a b : ℕ} (h : a &&& b ≠ 0) :
    ∃ r, a.testBit r = true ∧ b.testBit r = true := by
  by_contra hnone
  push Not at hnone
  apply h
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit r
  · rfl
  · have hb := hnone r ha
    cases hb' : b.testBit r
    · rfl
    · exact (hb hb').elim

private lemma rotLeftFast_eq_rotLeft {ℓ m t : ℕ} (ht : t < ℓ)
    (hm : ∀ j, ℓ ≤ j → m.testBit j = false) :
    rotLeftFast ℓ m t = rotLeft ℓ m t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_rotLeftFast ht hm, testBit_rotLeft (by omega) t m hm]

private lemma rotLeftFast_mono {ℓ a b t : ℕ} (ht : t < ℓ)
    (ha : ∀ j, ℓ ≤ j → a.testBit j = false)
    (hb : ∀ j, ℓ ≤ j → b.testBit j = false)
    (himp : ∀ j < ℓ, a.testBit j = true → b.testBit j = true) :
    rotLeftFast ℓ a t ≤ rotLeftFast ℓ b t := by
  apply le_of_testBit_imp; intro j hj
  rw [testBit_rotLeftFast ht ha] at hj
  rw [testBit_rotLeftFast ht hb]
  split_ifs at hj ⊢ with hjl
  exact himp _ (Nat.mod_lt _ (by omega)) hj

private lemma rotLeft1_maskOfFinset {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Fin ℓ → V) (x : V) :
    rotLeft1 ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i))) =
    maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (rotCycle (by omega) f (ℓ - 1) i)) := by
  have hm : ∀ j, ℓ ≤ j → (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i))).testBit j = false := by
    intro j hj; rw [testBit_maskOfFinset]; simp [show ¬ j < ℓ by omega]
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < ℓ
  · rw [testBit_rotLeft1 hℓ hm j hj, testBit_maskOfFinset, testBit_maskOfFinset]
    simp only [hj, exists_true_left, Nat.mod_lt _ (by omega : 0 < ℓ), Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rotCycle shift
    congr 1; apply propext
    have heq : (j + ℓ - 1) % ℓ = (j + (ℓ - 1)) % ℓ := by congr 1; omega
    simp [heq]
  · rw [rotLeft1_lt hℓ hm j (by omega), testBit_maskOfFinset]
    simp [hj]

private lemma revMask_eq {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (f : Fin ℓ → V) (x : V) :
    revMask ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i))) =
    maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (revCycle f i)) := by
  let m := maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i))
  suffices ∀ n acc, n ≤ ℓ →
      (∀ j, (revMaskAux ℓ m n acc).testBit j =
        (acc.testBit j || decide (∃ i < n, j = ℓ - 1 - i ∧ m.testBit i = true))) by
    apply Nat.eq_of_testBit_eq; intro j
    rw [revMask, this ℓ 0 le_rfl j, Nat.zero_testBit, Bool.false_or, testBit_maskOfFinset]
    congr 1; apply propext
    constructor
    · rintro ⟨i, hi, rfl, hmi⟩
      refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      unfold revCycle
      rw [testBit_maskOfFinset] at hmi
      simp only [decide_eq_true_eq] at hmi
      obtain ⟨_, hm'⟩ := hmi
      have hidx : ℓ - 1 - (ℓ - 1 - i) = i := by omega
      simpa [hidx] using (Finset.mem_filter.mp hm').2
    · rintro ⟨hj, hmem⟩
      refine ⟨ℓ - 1 - j, by omega, by omega, ?_⟩
      rw [testBit_maskOfFinset]
      simp only [decide_eq_true_eq]
      refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact (Finset.mem_filter.mp hmem).2
  intro n
  induction n with
  | zero => intro acc _ j; simp [revMaskAux]
  | succ n ih =>
    intro acc hn j
    rw [revMaskAux, ih _ (by omega) j]
    split_ifs with hmn
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_iff]
      cases ha : acc.testBit j
      · simp only [Bool.false_or]
        by_cases hj : j = ℓ - 1 - n
        · subst hj; simp only [le_refl, decide_true, Nat.sub_self, Bool.and_self, Bool.true_or,
                               true_eq_decide_iff]; exact ⟨n, by omega, rfl, hmn⟩
        · have hbit : (decide (ℓ - 1 - n ≤ j) && decide (j - (ℓ - 1 - n) = 0)) = false := by
            by_cases hle : ℓ - 1 - n ≤ j
            · simp [hle, show j - (ℓ - 1 - n) ≠ 0 by omega]
            · simp [hle]
          rw [hbit, Bool.false_or]
          congr 1; apply propext; constructor
          · rintro ⟨i, hi, rfl, hm⟩; exact ⟨i, by omega, rfl, hm⟩
          · rintro ⟨i, hi, heq, hm⟩
            by_cases hin : i = n
            · subst hin; exact (hj heq).elim
            · exact ⟨i, by omega, heq, hm⟩
      · simp
    · cases ha : acc.testBit j
      · simp only [Bool.false_or]
        congr 1; apply propext; constructor
        · rintro ⟨i, hi, rfl, hm⟩; exact ⟨i, by omega, rfl, hm⟩
        · rintro ⟨i, hi, heq, hm⟩
          by_cases hin : i = n
          · subst hin; exact (hmn hm).elim
          · exact ⟨i, by omega, heq, hm⟩
      · simp

/-- Every cycle `f` and exterior vertex `x` has a dihedral reindexing `f'` whose neighborhood mask
of `x` is canonical (`isCanonMask ℓ = true`), preserving `verts f`, `Injective`, `adj`, and `mem`. -/
theorem exists_dihedral_canon {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i))) (x : V) :
    ∃ f' : Fin ℓ → V,
      Function.Injective f' ∧ (∀ i, f' i ∈ S) ∧ (∀ i, G.Adj (f' i) (f' (step i))) ∧
      Finset.univ.image f' = Finset.univ.image f ∧
      isCanonMask ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f' i))) = true := by
  have hℓpos : 0 < ℓ := by omega
  let orb : Fin 2 × Fin ℓ → (Fin ℓ → V) := fun p =>
    let base := if p.1.val = 0 then f else revCycle f
    rotCycle hℓpos base (p.2.val * (ℓ - 1))
  let val : Fin 2 × Fin ℓ → ℕ := fun p =>
    maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (orb p i))
  obtain ⟨p0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 2 × Fin ℓ)) val
    ⟨(⟨0, by omega⟩, ⟨0, hℓpos⟩), Finset.mem_univ _⟩
  let f' := orb p0
  have horb_props : ∀ p, Function.Injective (orb p) ∧ (∀ i, orb p i ∈ S) ∧
      (∀ i, G.Adj (orb p i) (orb p (step i))) ∧ Finset.univ.image (orb p) = Finset.univ.image f := by
    intro ⟨b, t⟩
    have hbase_inj : Function.Injective (if b.val = 0 then f else revCycle f) := by
      split_ifs; exact hf_inj; exact revCycle_inj hf_inj
    have hbase_mem : ∀ i, (if b.val = 0 then f else revCycle f) i ∈ S := by
      intro i; split_ifs; exact hf_mem i; exact hf_mem _
    have hbase_adj : ∀ i, G.Adj ((if b.val = 0 then f else revCycle f) i)
        ((if b.val = 0 then f else revCycle f) (step i)) := by
      intro i; split_ifs; exact hf_adj i; exact revCycle_adj hf_adj i
    have hbase_img : Finset.univ.image (if b.val = 0 then f else revCycle f) = Finset.univ.image f := by
      split_ifs
      · rfl
      · ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, revCycle]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨ℓ - 1 - i.val, by omega⟩, by congr 1; apply Fin.ext; dsimp; omega⟩
    refine ⟨rotCycle_inj hℓpos hbase_inj _, fun i => hbase_mem _, rotCycle_adj hℓpos hbase_adj _, ?_⟩
    rw [← hbase_img]; ext y; simp only [orb, rotCycle, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      let s := (t.val * (ℓ - 1)) % ℓ
      refine ⟨shift hℓpos i (ℓ - s), ?_⟩
      rw [shift_add, ← shift_mod]
      have hsum : (ℓ - s + t.val * (ℓ - 1)) % ℓ = 0 := by
        rw [Nat.add_mod, show t.val * (ℓ - 1) % ℓ = s from rfl,
            show (ℓ - s) % ℓ + s = (if s = 0 then 0 else ℓ) by
              by_cases hs : s = 0
              · rw [hs]; simp
              · have hlt : s < ℓ := Nat.mod_lt _ hℓpos
                have hpos : 0 < s := Nat.pos_of_ne_zero hs
                have hlt2 : ℓ - s < ℓ := by omega
                rw [Nat.mod_eq_of_lt hlt2, if_neg hs]; omega]
        split_ifs <;> simp
      rw [hsum, shift_zero]
  -- Helper: rotating `orb p` by `ℓ - 1` stays in `orb`!
  have hrot_step : ∀ g : Fin ℓ → V, ∀ k : ℕ,
      rotLeft ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (g i))) k =
      maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (rotCycle hℓpos g (k * (ℓ - 1)) i)) := by
    intro g k
    induction k generalizing g with
    | zero =>
      simp only [rotLeft, Nat.zero_mul]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rotCycle, shift_zero]
    | succ k ih =>
      rw [rotLeft, rotLeft1_maskOfFinset (by omega), ih (rotCycle hℓpos g (ℓ - 1))]
      congr 1; ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, rotCycle, shift_add,
                 show k * (ℓ - 1) + (ℓ - 1) = (k + 1) * (ℓ - 1) by rw [Nat.succ_mul]]
  have hcheck_all : ∀ g : Fin ℓ → V,
      (∀ t : ℕ, t < ℓ → val p0 ≤ maskOfFinset (Finset.univ.filter fun i : Fin ℓ =>
        G.Adj x (rotCycle hℓpos g (t * (ℓ - 1)) i))) →
      checkRotGe ℓ (val p0) ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (g i))) = true := by
    intro g hge
    suffices ∀ n start, start + n ≤ ℓ →
        checkRotGe ℓ (val p0) n (rotLeft ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (g i))) start) = true by
      simpa [rotLeft] using this ℓ 0 (by omega)
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro start hsn
      rw [checkRotGe, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [hrot_step g start]; exact hge start (by omega)
      · have hcomm : ∀ m k, rotLeft1 ℓ (rotLeft ℓ m k) = rotLeft ℓ (rotLeft1 ℓ m) k := by
          intro m k; induction k generalizing m with
          | zero => rfl
          | succ k' ihk => rw [rotLeft, ihk, rotLeft]
        have hnext : rotLeft1 ℓ (rotLeft ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (g i))) start) =
            rotLeft ℓ (maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj x (g i))) (start + 1) := by
          rw [hcomm, ← rotLeft]
        rw [hnext]; exact ih (start + 1) (by omega)
  have hprops := horb_props p0
  refine ⟨f', hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  unfold isCanonMask
  rw [Bool.and_eq_true]
  -- Show any rotation of `f'` and any rotation of `revCycle f'` equals `orb p` for some `p`!
  have hrot_in_orb : ∀ t < ℓ, ∃ q : Fin 2 × Fin ℓ, rotCycle hℓpos f' (t * (ℓ - 1)) = orb q := by
    intro t ht
    refine ⟨(p0.1, ⟨(p0.2.val + t) % ℓ, Nat.mod_lt _ hℓpos⟩), ?_⟩
    ext i; dsimp [f', orb, rotCycle]; rw [shift_add]
    have hsh : shift hℓpos i (t * (ℓ - 1) + p0.2.val * (ℓ - 1)) =
        shift hℓpos i ((p0.2.val + t) % ℓ * (ℓ - 1)) := by
      apply Fin.ext
      change (i.val + (t * (ℓ - 1) + p0.2.val * (ℓ - 1))) % ℓ =
             (i.val + ((p0.2.val + t) % ℓ * (ℓ - 1))) % ℓ
      rw [← Nat.add_mul, Nat.add_comm t p0.2.val]
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hsh]
  have hrev_in_orb : ∀ t < ℓ, ∃ q : Fin 2 × Fin ℓ, rotCycle hℓpos (revCycle f') (t * (ℓ - 1)) = orb q := by
    intro t ht
    let b' : Fin 2 := ⟨1 - p0.1.val, by omega⟩
    let s : ℕ := (ℓ + t - p0.2.val) % ℓ
    refine ⟨(b', ⟨s, Nat.mod_lt _ hℓpos⟩), ?_⟩
    ext i; dsimp [f', orb, rotCycle, revCycle, shift]
    have hidx : ∀ j : Fin ℓ,
        (ℓ - 1 - (j.val + t * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ =
        ℓ - 1 - (j.val + s * (ℓ - 1)) % ℓ := by
      intro j
      have lhs_plus : ((ℓ - 1 - (j.val + t * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) +
          (j.val + t * (ℓ - 1)) % ℓ + 1) % ℓ = (p0.2.val * (ℓ - 1)) % ℓ := by
        have hlt : (j.val + t * (ℓ - 1)) % ℓ < ℓ := Nat.mod_lt _ hℓpos
        have : ℓ - 1 - (j.val + t * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1) + (j.val + t * (ℓ - 1)) % ℓ + 1 =
               p0.2.val * (ℓ - 1) + ℓ := by omega
        rw [this, Nat.add_mod_right]
      have rhs_plus : ((ℓ - 1 - (j.val + s * (ℓ - 1)) % ℓ) +
          (j.val + t * (ℓ - 1)) % ℓ + 1) % ℓ = (p0.2.val * (ℓ - 1)) % ℓ := by
        have hlt1 : (j.val + s * (ℓ - 1)) % ℓ < ℓ := Nat.mod_lt _ hℓpos
        have hlt2 : (j.val + t * (ℓ - 1)) % ℓ < ℓ := Nat.mod_lt _ hℓpos
        have hrel : (j.val + t * (ℓ - 1)) % ℓ = ((j.val + s * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ := by
          rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mul]
          have hst : (s + p0.2.val) % ℓ = t % ℓ := by
            dsimp [s]; rw [Nat.mod_add_mod]
            have hp2 := p0.2.isLt
            have : ℓ + t - p0.2.val + p0.2.val = t + ℓ := by omega
            rw [this, Nat.add_mod_right]
          conv_rhs => rw [Nat.add_mod j.val, Nat.mul_mod (s + p0.2.val), hst, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hrel]
        have hadd : (ℓ - 1 - (j.val + s * (ℓ - 1)) % ℓ) +
            ((j.val + s * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ + 1 =
            (ℓ - (j.val + s * (ℓ - 1)) % ℓ) + ((j.val + s * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ := by omega
        rw [hadd, Nat.add_mod_mod]
        have : ℓ - (j.val + s * (ℓ - 1)) % ℓ + ((j.val + s * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) =
               p0.2.val * (ℓ - 1) + ℓ := by omega
        rw [this, Nat.add_mod_right]
      let A := (ℓ - 1 - (j.val + t * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ
      let B := ℓ - 1 - (j.val + s * (ℓ - 1)) % ℓ
      have hA : A < ℓ := Nat.mod_lt _ hℓpos
      have hB : B < ℓ := by omega
      have hAB : (A + ((j.val + t * (ℓ - 1)) % ℓ + 1)) % ℓ = (B + ((j.val + t * (ℓ - 1)) % ℓ + 1)) % ℓ := by
        dsimp only [A, B]
        rw [Nat.mod_add_mod, ← Nat.add_assoc, ← Nat.add_assoc]
        exact lhs_plus.trans rhs_plus.symm
      have hsh : shift hℓpos ⟨A, hA⟩ (((j.val + t * (ℓ - 1)) % ℓ + 1) % ℓ) =
                 shift hℓpos ⟨B, hB⟩ (((j.val + t * (ℓ - 1)) % ℓ + 1) % ℓ) := by
        rw [shift_mod, shift_mod]; exact Fin.ext hAB
      exact congrArg Fin.val (rotCycle_inj hℓpos Function.injective_id _ hsh)
    have hp0_cases : p0.1.val = 0 ∨ p0.1.val = 1 := by have := p0.1.isLt; omega
    rcases hp0_cases with hp0 | hp0
    · simp only [hp0, ↓reduceIte, b', show 1 - 0 = 1 by rfl, one_ne_zero]
      congr 1; apply Fin.ext
      exact hidx i
    · simp only [hp0, one_ne_zero, ↓reduceIte, b', Nat.sub_self, revCycle]
      congr 1; apply Fin.ext; dsimp
      have h1 := hidx i
      have hlt : (ℓ - 1 - (i.val + t * (ℓ - 1)) % ℓ + p0.2.val * (ℓ - 1)) % ℓ < ℓ := Nat.mod_lt _ hℓpos
      have hlt2 : (i.val + s * (ℓ - 1)) % ℓ < ℓ := Nat.mod_lt _ hℓpos
      omega
  constructor
  · apply hcheck_all f'; intro t ht
    obtain ⟨q, hq⟩ := hrot_in_orb t ht
    rw [hq]; exact hmin q (Finset.mem_univ q)
  · rw [revMask_eq f' x]
    apply hcheck_all (revCycle f'); intro t ht
    obtain ⟨q, hq⟩ := hrev_in_orb t ht
    rw [hq]; exact hmin q (Finset.mem_univ q)

/-! ## 3. Depth-6 Binary Lookup Trie for Forbidden Masks (`ℓ ≤ 64`) -/

/-- Simple lookup array backed by a balanced depth-6 binary tree (exact 6-step kernel lookup). -/
inductive Trie where
  | leaf (v : ℕ)
  | node (l r : Trie)

def Trie.zero : ℕ → Trie
  | 0 => .leaf 0
  | d + 1 => let z := Trie.zero d; .node z z

def Trie.beq : Trie → Trie → Bool
  | .leaf a, .leaf b => a == b
  | .node l1 r1, .node l2 r2 => l1.beq l2 && r1.beq r2
  | _, _ => false

lemma Trie.beq_eq {t1 t2 : Trie} (h : t1.beq t2 = true) : t1 = t2 := by
  induction t1 generalizing t2 with
  | leaf a =>
    cases t2 with
    | leaf b => simp only [Trie.beq, beq_iff_eq] at h; rw [h]
    | node _ _ => cases h
  | node l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => cases h
    | node l2 r2 =>
      simp only [Trie.beq, Bool.and_eq_true] at h
      rw [ihl h.1, ihr h.2]

def Trie.get : ℕ → Trie → ℕ → ℕ
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    if idx.testBit d then Trie.get d r idx else Trie.get d l idx
  | _, _, _ => 0

def Trie.orAt : ℕ → Trie → ℕ → ℕ → Trie
  | 0, .leaf v, _, mask => .leaf (v ||| mask)
  | d + 1, .node l r, idx, mask =>
    if idx.testBit d then .node l (Trie.orAt d r idx mask)
    else .node (Trie.orAt d l idx mask) r
  | _, t, _, _ => t

def Trie.wf : ℕ → Trie → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Trie.wf d l ∧ Trie.wf d r
  | _, _ => False

lemma Trie.wf_zero (d : ℕ) : Trie.wf d (Trie.zero d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma Trie.wf_orAt (d : ℕ) (t : Trie) (idx mask : ℕ) (hwf : Trie.wf d t) :
    Trie.wf d (Trie.orAt d t idx mask) := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node l r =>
      simp only [Trie.orAt]
      split_ifs
      · exact ⟨hwf.1, ih r hwf.2⟩
      · exact ⟨ih l hwf.1, hwf.2⟩

lemma Trie.get_zero (d idx : ℕ) : Trie.get d (Trie.zero d) idx = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Trie.zero, Trie.get]
    split_ifs <;> exact ih

private lemma Trie.get_mod (d : ℕ) (tr : Trie) (x : ℕ) :
    Trie.get d tr x = Trie.get d tr (x % 2 ^ d) := by
  induction d generalizing tr x with
  | zero => cases tr <;> rfl
  | succ d' ihd =>
    cases tr with
    | leaf _ => rfl
    | node l' r' =>
      simp only [Trie.get]
      have hbm : (x % 2 ^ (d' + 1)).testBit d' = x.testBit d' := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hbm]
      have hmod2 : (x % 2 ^ (d' + 1)) % 2 ^ d' = x % 2 ^ d' := by
        rw [Nat.pow_succ, Nat.mod_mul_right_mod]
      split_ifs
      · rw [ihd r' x, ← hmod2, ← ihd r' (x % 2 ^ (d' + 1))]
      · rw [ihd l' x, ← hmod2, ← ihd l' (x % 2 ^ (d' + 1))]

private lemma Trie.orAt_mod (d : ℕ) (tr : Trie) (x mask : ℕ) :
    Trie.orAt d tr x mask = Trie.orAt d tr (x % 2 ^ d) mask := by
  induction d generalizing tr x with
  | zero => cases tr <;> rfl
  | succ d' ihd =>
    cases tr with
    | leaf _ => rfl
    | node l' r' =>
      simp only [Trie.orAt]
      have hbm : (x % 2 ^ (d' + 1)).testBit d' = x.testBit d' := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hbm]
      have hmod2 : (x % 2 ^ (d' + 1)) % 2 ^ d' = x % 2 ^ d' := by
        rw [Nat.pow_succ, Nat.mod_mul_right_mod]
      split_ifs
      · congr 1; rw [ihd r' x, ← hmod2, ← ihd r' (x % 2 ^ (d' + 1))]
      · congr 1; rw [ihd l' x, ← hmod2, ← ihd l' (x % 2 ^ (d' + 1))]

lemma Trie.get_orAt (d : ℕ) (t : Trie) (hwf : Trie.wf d t) (a mask idx : ℕ)
    (ha : a < 2 ^ d) (hi : idx < 2 ^ d) :
    Trie.get d (Trie.orAt d t a mask) idx =
      if idx = a then Trie.get d t idx ||| mask else Trie.get d t idx := by
  induction d generalizing t a idx with
  | zero =>
    have ha0 : a = 0 := by omega
    have hi0 : idx = 0 := by omega
    subst ha0; subst hi0
    cases t with
    | leaf _ => simp [Trie.orAt, Trie.get]
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node l r =>
      have bit_d : ∀ x < 2 ^ (d + 1), x.testBit d = decide (2 ^ d ≤ x) := by
        intro x hx
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt : x / 2 ^ d < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]; omega
        by_cases hge : 2 ^ d ≤ x
        · have hq : x / 2 ^ d = 1 := by
            have := Nat.div_le_div_right (c := 2 ^ d) hge
            rw [Nat.div_self (Nat.two_pow_pos d)] at this; omega
          rw [hq]; simp [hge]
        · have hq : x / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
          rw [hq]; simp [hge]
      simp only [Trie.orAt]
      by_cases hab : a.testBit d = true <;> by_cases hib : idx.testBit d = true
      · simp only [hab, hib, ↓reduceIte, Trie.get]
        rw [Trie.orAt_mod d r a mask, Trie.get_mod d (Trie.orAt d r (a % 2 ^ d) mask) idx,
            ih r hwf.2 (a % 2 ^ d) (idx % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.mod_lt _ (Nat.two_pow_pos d)),
            ← Trie.get_mod d r idx]
        have h1 := decide_eq_true_iff.mp ((bit_d a ha).symm.trans hab)
        have h2 := decide_eq_true_iff.mp ((bit_d idx hi).symm.trans hib)
        have heq_iff : idx % 2 ^ d = a % 2 ^ d ↔ idx = a := by
          rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : a - 2 ^ d < 2 ^ d),
              Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : idx - 2 ^ d < 2 ^ d)]
          omega
        simp [heq_iff]
      · simp only [hab, hib, Bool.false_eq_true, ↓reduceIte, Trie.get]
        have hne : idx ≠ a := fun h => hib (h ▸ hab)
        simp [hne]
      · simp only [hab, hib, Bool.false_eq_true, ↓reduceIte, Trie.get]
        have hne : idx ≠ a := fun h => hab (h ▸ hib)
        simp [hne]
      · simp only [hab, hib, Bool.false_eq_true, ↓reduceIte, Trie.get]
        rw [Trie.orAt_mod d l a mask, Trie.get_mod d (Trie.orAt d l (a % 2 ^ d) mask) idx,
            ih l hwf.1 (a % 2 ^ d) (idx % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.mod_lt _ (Nat.two_pow_pos d)),
            ← Trie.get_mod d l idx]
        have h1 : a < 2 ^ d := by
          have := (bit_d a ha).symm.trans (Bool.eq_false_iff.mpr hab)
          exact Nat.not_le.mp (decide_eq_false_iff_not.mp this)
        have h2 : idx < 2 ^ d := by
          have := (bit_d idx hi).symm.trans (Bool.eq_false_iff.mpr hib)
          exact Nat.not_le.mp (decide_eq_false_iff_not.mp this)
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

@[inline] def forbGet (t : Trie) (i : ℕ) : ℕ := Trie.get 6 t i

@[inline] def forbAddEdge (t : Trie) (i j : ℕ) : Trie :=
  Trie.orAt 6 (Trie.orAt 6 t i (1 <<< j)) j (1 <<< i)

lemma wf_forbAddEdge {t : Trie} (hwf : Trie.wf 6 t) (i j : ℕ) :
    Trie.wf 6 (forbAddEdge t i j) :=
  Trie.wf_orAt 6 _ j (1 <<< i) (Trie.wf_orAt 6 t i (1 <<< j) hwf)

lemma forbGet_addEdge {t : Trie} (hwf : Trie.wf 6 t) {i j a b : ℕ} (hi : i < 64) (hj : j < 64) (ha : a < 64) :
    ((forbGet (forbAddEdge t i j) a).testBit b = true) ↔
      ((forbGet t a).testBit b = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
  unfold forbGet forbAddEdge
  rw [Trie.get_orAt 6 _ (Trie.wf_orAt 6 t i (1 <<< j) hwf) j (1 <<< i) a hj ha,
      Trie.get_orAt 6 _ hwf i (1 <<< j) a hi ha]
  have bit_pow : ∀ x y : ℕ, ((1 <<< x).testBit y = true) ↔ y = x := by
    intro x y; rw [Nat.testBit_shiftLeft]
    by_cases h : x ≤ y
    · simp only [h, decide_true, Bool.true_and, testBit_one_iff, decide_eq_true_eq]
      omega
    · simp [h]; omega
  split_ifs with h1 h2 h3
  · subst h1 h2; simp only [Nat.testBit_or, Bool.or_eq_true, bit_pow]; tauto
  · subst h1; simp only [Nat.testBit_or, Bool.or_eq_true, bit_pow]; tauto
  · subst h3; simp only [Nat.testBit_or, Bool.or_eq_true, bit_pow]; tauto
  · simp [h1, h3]

def Trie.orWith : ℕ → (ℕ → ℕ) → ℕ → Trie → Trie
  | 0, f, base, .leaf v => .leaf (v ||| f base)
  | d + 1, f, base, .node l r =>
    .node (Trie.orWith d f base l) (Trie.orWith d f (base + 2 ^ d) r)
  | _, _, _, t => t

lemma Trie.wf_orWith (d : ℕ) (f : ℕ → ℕ) (base : ℕ) (t : Trie) (hwf : Trie.wf d t) :
    Trie.wf d (Trie.orWith d f base t) := by
  induction d generalizing base t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node l r => exact ⟨ih base l hwf.1, ih (base + 2 ^ d) r hwf.2⟩

lemma Trie.get_orWith (d : ℕ) (f : ℕ → ℕ) (base : ℕ) (t : Trie) (hwf : Trie.wf d t)
    (idx : ℕ) (hi : idx < 2 ^ d) :
    Trie.get d (Trie.orWith d f base t) idx = Trie.get d t idx ||| f (base + idx) := by
  induction d generalizing base t idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0
    cases t with
    | leaf _ => rfl
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node l r =>
      have bit_d : idx.testBit d = decide (2 ^ d ≤ idx) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt : idx / 2 ^ d < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]; omega
        by_cases hge : 2 ^ d ≤ idx
        · have hq : idx / 2 ^ d = 1 := by
            have := Nat.div_le_div_right (c := 2 ^ d) hge
            rw [Nat.div_self (Nat.two_pow_pos d)] at this; omega
          rw [hq]; simp [hge]
        · have hq : idx / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
          rw [hq]; simp [hge]
      simp only [Trie.orWith, Trie.get]
      by_cases hib : idx.testBit d = true
      · simp only [hib, ↓reduceIte]
        have hge : 2 ^ d ≤ idx := decide_eq_true_iff.mp (bit_d.symm.trans hib)
        rw [Trie.get_mod d (Trie.orWith d f (base + 2 ^ d) r) idx,
            ih (base + 2 ^ d) r hwf.2 (idx % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos d)),
            ← Trie.get_mod d r idx]
        have hmod : idx % 2 ^ d = idx - 2 ^ d := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show base + 2 ^ d + (idx - 2 ^ d) = base + idx by omega]
      · simp only [hib, Bool.false_eq_true, ↓reduceIte]
        have hlt : idx < 2 ^ d :=
          Nat.not_le.mp (decide_eq_false_iff_not.mp (bit_d.symm.trans (Bool.eq_false_iff.mpr hib)))
        rw [Trie.get_mod d (Trie.orWith d f base l) idx,
            ih base l hwf.1 (idx % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos d)),
            ← Trie.get_mod d l idx, Nat.mod_eq_of_lt hlt]

/-! ## 3b. Analytic `m = 1` (`ℓ = 2k + 3`) 1-Ext Pair & Chord Rules -/

private lemma hasCycleIn_two_ext_parallel {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w z : V} (hwS : w ∈ S) (hzS : z ∈ S) (hwz : w ≠ z)
    (hwf : ∀ i, w ≠ f i) (hzf : ∀ i, z ≠ f i)
    {a g1 g2 d : ℕ} (ha : a < 2 * k + 3) (hg : g1 + g2 = 6) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hd1 : g1 ≤ d) (hd2 : d ≤ 2 * k + 3 - g2)
    (hw1 : G.Adj w (f ⟨a, ha⟩))
    (hw2 : G.Adj w (f ⟨(a + g1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hz1 : G.Adj z (f ⟨(a + d) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hz2 : G.Adj z (f ⟨(a + d + g2) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let L1 := d - g1
  let L2 := ℓ - d - g2
  have hsum : L1 + L2 + 3 = 2 * k := by omega
  let c : Fin (2 * k + 1) → V := fun t =>
    if t.val ≤ L1 then f ⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩
    else if t.val = L1 + 1 then z
    else if t.val ≤ L1 + L2 + 2 then f ⟨(a + d + g2 + (t.val - (L1 + 2))) % ℓ, Nat.mod_lt _ (by omega)⟩
    else w
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Injectivity
    have hmod_ne : ∀ o1 o2 : ℕ, 1 ≤ o1 → o1 < o2 → o2 ≤ ℓ →
        (a + o1) % ℓ ≠ (a + o2) % ℓ := by
      intro o1 o2 h1 h12 h2 heq
      have hdiff : (a + o2) - (a + o1) = o2 - o1 := by omega
      have hlt : 0 < o2 - o1 ∧ o2 - o1 < ℓ := by omega
      have hdiv : ℓ ∣ (o2 - o1) := by
        have hq := Nat.modEq_iff_dvd' (show a + o1 ≤ a + o2 by omega) |>.mp heq
        simpa [hdiff] using hq
      exact absurd (Nat.le_of_dvd hlt.1 hdiv) (by omega)
    suffices hlt_ne : ∀ t1 t2 : Fin (2 * k + 1), t1.val < t2.val → c t1 ≠ c t2 by
      intro t1 t2 heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne t1 t2 hlt heq
      · exact hlt_ne t2 t1 hlt heq.symm
    intro t1 t2 hlt heq
    dsimp only [c] at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (g1 + t1.val) (g1 + t2.val) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · exact hzf _ heq.symm
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (g1 + t1.val) (d + g2 + (t2.val - (L1 + 2))) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · exact hwf _ heq.symm
    · omega
    · omega
    · exact hzf _ heq
    · exact hwz heq.symm
    · omega
    · omega
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (d + g2 + (t1.val - (L1 + 2))) (d + g2 + (t2.val - (L1 + 2))) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · exact hwf _ heq.symm
    · omega
    · omega
    · omega
    · omega
  · -- Membership in `S`
    intro t; dsimp only [c]; split_ifs <;> first | exact hf_mem _ | exact hzS | exact hwS
  · -- Adjacency along cycle
    intro t
    have hst_val : (step t).val = (t.val + 1) % (2 * k + 1) := rfl
    by_cases h1 : t.val < L1
    · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
      have hc1 : c t = f ⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      have hc2 : c (step t) = f ⟨(a + g1 + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
      rw [hc1, hc2]
      have hstep_eq : step (⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨(a + g1 + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [step, Nat.add_assoc]
      rw [← hstep_eq]; exact hf_adj _
    · by_cases h2 : t.val = L1
      · have hst : (step t).val = L1 + 1 := by rw [hst_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hc1 : c t = f ⟨(a + d) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; congr 1; omega
        have hc2 : c (step t) = z := by
          dsimp only [c]; rw [if_neg (by omega), if_pos hst]
        rw [hc1, hc2]; exact hz1.symm
      · by_cases h3 : t.val = L1 + 1
        · have hst : (step t).val = L1 + 2 := by rw [hst_val, h3, Nat.mod_eq_of_lt (by omega)]
          have hc1 : c t = z := by dsimp only [c]; rw [if_neg (by omega), if_pos h3]
          have hc2 : c (step t) = f ⟨(a + d + g2) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hst]; simp
          rw [hc1, hc2]; exact hz2
        · by_cases h4 : t.val < L1 + L2 + 2
          · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
            have hc1 : c t = f ⟨(a + d + g2 + (t.val - (L1 + 2))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have hc2 : c (step t) = f ⟨(a + d + g2 + (t.val + 1 - (L1 + 2))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              congr 1; apply Fin.ext; dsimp only; rw [hst]
            rw [hc1, hc2]
            have hstep_eq : step (⟨(a + d + g2 + (t.val - (L1 + 2))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
                ⟨(a + d + g2 + (t.val + 1 - (L1 + 2))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; simp only [step, Nat.mod_add_mod]; congr 1; omega
            rw [← hstep_eq]; exact hf_adj _
          · by_cases h5 : t.val = L1 + L2 + 2
            · have hst : (step t).val = L1 + L2 + 3 := by rw [hst_val, h5, Nat.mod_eq_of_lt (by omega)]
              have hc1 : c t = f ⟨a, ha⟩ := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                congr 1; apply Fin.ext; dsimp only
                rw [show a + d + g2 + (t.val - (L1 + 2)) = a + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
              have hc2 : c (step t) = w := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [hc1, hc2]; exact hw1.symm
            · have h6 : t.val = 2 * k := by omega
              have hst : (step t).val = 0 := by rw [hst_val, h6, Nat.mod_self]
              have hc1 : c t = w := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hc2 : c (step t) = f ⟨(a + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
                dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst, Nat.add_zero]
              rw [hc1, hc2]; exact hw2

private lemma hasCycleIn_two_ext_cross {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w z : V} (hwS : w ∈ S) (hzS : z ∈ S) (hwz : w ≠ z)
    (hwf : ∀ i, w ≠ f i) (hzf : ∀ i, z ≠ f i)
    {p g1 g2 d : ℕ} (hp : p < 2 * k + 3) (hg : g1 + g2 = 6) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hd1 : g1 ≤ d) (hd2 : d ≤ 2 * k + 3 - g2)
    (hz1 : G.Adj z (f ⟨p, hp⟩))
    (hz2 : G.Adj z (f ⟨(p + d) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw1 : G.Adj w (f ⟨(p + (d - g1)) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw2 : G.Adj w (f ⟨(p + (2 * k + 3 - g2)) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let L1 := d - g1
  let L2 := ℓ - g2 - d
  have hsum : L1 + L2 + 3 = 2 * k := by omega
  let c : Fin (2 * k + 1) → V := fun t =>
    if t.val ≤ L1 then f ⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩
    else if t.val = L1 + 1 then w
    else if t.val ≤ L1 + L2 + 2 then f ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩
    else z
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Injectivity
    have hmod_ne : ∀ o1 o2 : ℕ, o1 < ℓ → o2 < ℓ → o1 ≠ o2 → (p + o1) % ℓ ≠ (p + o2) % ℓ := by
      intro o1 o2 h1 h2 hne heq
      wlog hlt : o1 < o2 generalizing o1 o2
      · exact this o2 o1 h2 h1 (Ne.symm hne) heq.symm (by omega)
      have hdiv : ℓ ∣ (o2 - o1) := by
        have hq := Nat.modEq_iff_dvd' (show p + o1 ≤ p + o2 by omega) |>.mp heq
        simpa [show p + o2 - (p + o1) = o2 - o1 by omega] using hq
      exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
    suffices hlt_ne : ∀ t1 t2 : Fin (2 * k + 1), t1.val < t2.val → c t1 ≠ c t2 by
      intro t1 t2 heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne t1 t2 hlt heq
      · exact hlt_ne t2 t1 hlt heq.symm
    intro t1 t2 hlt heq
    dsimp only [c] at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne t1.val t2.val (by omega) (by omega) (by omega) hf
    · exact hwf _ heq.symm
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne t1.val (ℓ - g2 - (t2.val - (L1 + 2))) (by omega) (by omega) (by omega) hf
    · exact hzf _ heq.symm
    · omega
    · omega
    · exact hwf _ heq
    · exact hwz heq
    · omega
    · omega
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (ℓ - g2 - (t1.val - (L1 + 2))) (ℓ - g2 - (t2.val - (L1 + 2))) (by omega) (by omega) (by omega) hf
    · exact hzf _ heq.symm
    · omega
    · omega
    · omega
    · omega
  · intro t; dsimp only [c]; split_ifs <;> first | exact hf_mem _ | exact hwS | exact hzS
  · intro t
    have hst_val : (step t).val = (t.val + 1) % (2 * k + 1) := rfl
    by_cases h1 : t.val < L1
    · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
      have hc1 : c t = f ⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      have hc2 : c (step t) = f ⟨(p + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
      rw [hc1, hc2]
      have hstep_eq : step (⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨(p + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [step, Nat.add_assoc]
      rw [← hstep_eq]; exact hf_adj _
    · by_cases h2 : t.val = L1
      · have hst : (step t).val = L1 + 1 := by rw [hst_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hc1 : c t = f ⟨(p + (d - g1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [h2]
        have hc2 : c (step t) = w := by dsimp only [c]; rw [if_neg (by omega), if_pos hst]
        rw [hc1, hc2]; exact hw1.symm
      · by_cases h3 : t.val = L1 + 1
        · have hst : (step t).val = L1 + 2 := by rw [hst_val, h3, Nat.mod_eq_of_lt (by omega)]
          have hc1 : c t = w := by dsimp only [c]; rw [if_neg (by omega), if_pos h3]
          have hc2 : c (step t) = f ⟨(p + (ℓ - g2)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hst]; simp
          rw [hc1, hc2]; exact hw2
        · by_cases h4 : t.val < L1 + L2 + 2
          · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
            have hc1 : c t = f ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have hc2 : c (step t) = f ⟨(p + (ℓ - g2 - (t.val + 1 - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              congr 1; apply Fin.ext; dsimp only; rw [hst]
            rw [hc1, hc2]
            have hstep_eq : step (⟨(p + (ℓ - g2 - (t.val + 1 - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
                ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; simp only [step, Nat.mod_add_mod]; congr 1; omega
            rw [← hstep_eq]; exact (hf_adj _).symm
          · by_cases h5 : t.val = L1 + L2 + 2
            · have hst : (step t).val = L1 + L2 + 3 := by rw [hst_val, h5, Nat.mod_eq_of_lt (by omega)]
              have hc1 : c t = f ⟨(p + d) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                congr 1; apply Fin.ext; dsimp only; congr 1; omega
              have hc2 : c (step t) = z := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [hc1, hc2]; exact hz2.symm
            · have h6 : t.val = 2 * k := by omega
              have hst : (step t).val = 0 := by rw [hst_val, h6, Nat.mod_self]
              have hc1 : c t = z := by
                dsimp only [c]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hc2 : c (step t) = f ⟨p, hp⟩ := by
                dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only
                rw [hst, Nat.add_zero, Nat.mod_eq_of_lt hp]
              rw [hc1, hc2]; exact hz1

private lemma hasCycleIn_gap3_chord {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {p : ℕ} (hp : p < 2 * k + 3)
    (hch : G.Adj (f ⟨p, hp⟩) (f ⟨(p + 3) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let c : Fin (2 * k + 1) → V := fun t => f ⟨(p + 3 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, ?_, fun t => hf_mem _, ?_⟩
  · suffices hlt_ne : ∀ t1 t2 : Fin (2 * k + 1), t1.val < t2.val → c t1 ≠ c t2 by
      intro t1 t2 heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne t1 t2 hlt heq
      · exact hlt_ne t2 t1 hlt heq.symm
    intro t1 t2 hlt heq
    have hf := congrArg Fin.val (hf_inj heq)
    have hdiv : ℓ ∣ (t2.val - t1.val) := by
      have hq := Nat.modEq_iff_dvd' (show p + 3 + t1.val ≤ p + 3 + t2.val by omega) |>.mp hf
      simpa [show p + 3 + t2.val - (p + 3 + t1.val) = t2.val - t1.val by omega] using hq
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · intro t
    have hst_val : (step t).val = (t.val + 1) % (2 * k + 1) := rfl
    by_cases hlast : t.val < 2 * k
    · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
      dsimp only [c]; rw [hst]
      have hstep_eq : step (⟨(p + 3 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨(p + 3 + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [step, Nat.add_assoc]
      rw [← hstep_eq]; exact hf_adj _
    · have ht : t.val = 2 * k := by omega
      have hst : (step t).val = 0 := by rw [hst_val, ht, Nat.mod_self]
      dsimp only [c]; rw [ht, hst]
      have hm1 : (p + 3 + 2 * k) % ℓ = p := by
        rw [show p + 3 + 2 * k = p + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      have hm2 : (p + 3 + 0) % ℓ = (p + 3) % ℓ := by simp
      have hf1 : (⟨(p + 3 + 2 * k) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨p, hp⟩ := Fin.ext hm1
      have hf2 : (⟨(p + 3 + 0) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨(p + 3) % ℓ, Nat.mod_lt _ (by omega)⟩ := Fin.ext hm2
      rw [hf1, hf2]; exact hch

private lemma hasCycleIn_one_ext_chord_parallel {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w : V} (hwS : w ∈ S) (hwf : ∀ i, w ≠ f i)
    {a g1 g2 d : ℕ} (ha : a < 2 * k + 3) (hg : g1 + g2 = 5) (hg1 : 1 ≤ g1) (hg2 : 2 ≤ g2)
    (hd1 : g1 ≤ d) (hd2 : d ≤ 2 * k + 3 - g2)
    (hw1 : G.Adj w (f ⟨a, ha⟩))
    (hw2 : G.Adj w (f ⟨(a + g1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hch : G.Adj (f ⟨(a + d) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)
                 (f ⟨(a + d + g2) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let L1 := d - g1
  let L2 := ℓ - d - g2
  have hsum : L1 + L2 + 2 = 2 * k := by omega
  let c : Fin (2 * k + 1) → V := fun t =>
    if t.val ≤ L1 then f ⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩
    else if t.val ≤ L1 + L2 + 1 then f ⟨(a + d + g2 + (t.val - (L1 + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩
    else w
  refine ⟨c, ?_, ?_, ?_⟩
  · have hmod_ne : ∀ o1 o2 : ℕ, 1 ≤ o1 → o1 < o2 → o2 ≤ ℓ →
        (a + o1) % ℓ ≠ (a + o2) % ℓ := by
      intro o1 o2 h1 h12 h2 heq
      have hdiv : ℓ ∣ (o2 - o1) := by
        have hq := Nat.modEq_iff_dvd' (show a + o1 ≤ a + o2 by omega) |>.mp heq
        simpa [show a + o2 - (a + o1) = o2 - o1 by omega] using hq
      exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
    suffices hlt_ne : ∀ t1 t2 : Fin (2 * k + 1), t1.val < t2.val → c t1 ≠ c t2 by
      intro t1 t2 heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne t1 t2 hlt heq
      · exact hlt_ne t2 t1 hlt heq.symm
    intro t1 t2 hlt heq
    dsimp only [c] at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (g1 + t1.val) (g1 + t2.val) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (g1 + t1.val) (d + g2 + (t2.val - (L1 + 1))) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · exact hwf _ heq.symm
    · omega
    · have hf := congrArg Fin.val (hf_inj heq)
      exact hmod_ne (d + g2 + (t1.val - (L1 + 1))) (d + g2 + (t2.val - (L1 + 1))) (by omega) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hf)
    · exact hwf _ heq.symm
    · omega
    · omega
    · omega
  · intro t; dsimp only [c]; split_ifs <;> first | exact hf_mem _ | exact hwS
  · intro t
    have hst_val : (step t).val = (t.val + 1) % (2 * k + 1) := rfl
    by_cases h1 : t.val < L1
    · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
      have hc1 : c t = f ⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      have hc2 : c (step t) = f ⟨(a + g1 + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
      rw [hc1, hc2]
      have hstep_eq : step (⟨(a + g1 + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨(a + g1 + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [step, Nat.add_assoc]
      rw [← hstep_eq]; exact hf_adj _
    · by_cases h2 : t.val = L1
      · have hst : (step t).val = L1 + 1 := by rw [hst_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hc1 : c t = f ⟨(a + d) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; congr 1; omega
        have hc2 : c (step t) = f ⟨(a + d + g2) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [c]; rw [if_neg (by omega), if_pos (by omega)]
          congr 1; apply Fin.ext; dsimp only; rw [hst]; simp
        rw [hc1, hc2]; exact hch
      · by_cases h3 : t.val < L1 + L2 + 1
        · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
          have hc1 : c t = f ⟨(a + d + g2 + (t.val - (L1 + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            dsimp only [c]; rw [if_neg (by omega), if_pos (by omega)]
          have hc2 : c (step t) = f ⟨(a + d + g2 + (t.val + 1 - (L1 + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            dsimp only [c]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
          rw [hc1, hc2]
          have hstep_eq : step (⟨(a + d + g2 + (t.val - (L1 + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
              ⟨(a + d + g2 + (t.val + 1 - (L1 + 1))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; simp only [step, Nat.mod_add_mod]; congr 1; omega
          rw [← hstep_eq]; exact hf_adj _
        · by_cases h4 : t.val = L1 + L2 + 1
          · have hst : (step t).val = L1 + L2 + 2 := by rw [hst_val, h4, Nat.mod_eq_of_lt (by omega)]
            have hc1 : c t = f ⟨a, ha⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_pos (by omega)]
              congr 1; apply Fin.ext; dsimp only
              rw [show a + d + g2 + (t.val - (L1 + 1)) = a + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            have hc2 : c (step t) = w := by dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
            rw [hc1, hc2]; exact hw1.symm
          · have h5 : t.val = 2 * k := by omega
            have hst : (step t).val = 0 := by rw [hst_val, h5, Nat.mod_self]
            have hc1 : c t = w := by dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
            have hc2 : c (step t) = f ⟨(a + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst, Nat.add_zero]
            rw [hc1, hc2]; exact hw2

private lemma hasCycleIn_one_ext_chord_cross {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w : V} (hwS : w ∈ S) (hwf : ∀ i, w ≠ f i)
    {p g1 g2 d : ℕ} (hp : p < 2 * k + 3) (hg : g1 + g2 = 5) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hd1 : g1 ≤ d) (hd2 : d ≤ 2 * k + 3 - g2)
    (hch : G.Adj (f ⟨p, hp⟩) (f ⟨(p + d) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw1 : G.Adj w (f ⟨(p + (d - g1)) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw2 : G.Adj w (f ⟨(p + (2 * k + 3 - g2)) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let L1 := d - g1
  let L2 := ℓ - g2 - d
  have hsum : L1 + L2 + 2 = 2 * k := by omega
  let c : Fin (2 * k + 1) → V := fun t =>
    if t.val ≤ L1 then f ⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩
    else if t.val = L1 + 1 then w
    else f ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · have hmod_ne : ∀ o1 o2 : ℕ, o1 < ℓ → o2 < ℓ → o1 ≠ o2 → (p + o1) % ℓ ≠ (p + o2) % ℓ := by
      intro o1 o2 h1 h2 hne heq
      wlog hlt : o1 < o2 generalizing o1 o2
      · exact this o2 o1 h2 h1 (Ne.symm hne) heq.symm (by omega)
      have hdiv : ℓ ∣ (o2 - o1) := by
        have hq := Nat.modEq_iff_dvd' (show p + o1 ≤ p + o2 by omega) |>.mp heq
        simpa [show p + o2 - (p + o1) = o2 - o1 by omega] using hq
      exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
    suffices hlt_ne : ∀ t1 t2 : Fin (2 * k + 1), t1.val < t2.val → c t1 ≠ c t2 by
      intro t1 t2 heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne t1 t2 hlt heq
      · exact hlt_ne t2 t1 hlt heq.symm
    intro t1 t2 hlt heq
    dsimp only [c] at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6
    · exact hmod_ne t1.val t2.val (by omega) (by omega) (by omega) (congrArg Fin.val (hf_inj heq))
    · exact hwf _ heq.symm
    · exact hmod_ne t1.val (ℓ - g2 - (t2.val - (L1 + 2))) (by omega) (by omega) (by omega) (congrArg Fin.val (hf_inj heq))
    · omega
    · omega
    · exact hwf _ heq
    · omega
    · omega
    · exact hmod_ne (ℓ - g2 - (t1.val - (L1 + 2))) (ℓ - g2 - (t2.val - (L1 + 2))) (by omega) (by omega) (by omega) (congrArg Fin.val (hf_inj heq))
  · intro t; dsimp only [c]; split_ifs <;> first | exact hf_mem _ | exact hwS
  · intro t
    have hst_val : (step t).val = (t.val + 1) % (2 * k + 1) := rfl
    by_cases h1 : t.val < L1
    · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
      have hc1 : c t = f ⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      have hc2 : c (step t) = f ⟨(p + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
      rw [hc1, hc2]
      have hstep_eq : step (⟨(p + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          ⟨(p + (t.val + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [step, Nat.add_assoc]
      rw [← hstep_eq]; exact hf_adj _
    · by_cases h2 : t.val = L1
      · have hst : (step t).val = L1 + 1 := by rw [hst_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hc1 : c t = f ⟨(p + (d - g1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [h2]
        have hc2 : c (step t) = w := by dsimp only [c]; rw [if_neg (by omega), if_pos hst]
        rw [hc1, hc2]; exact hw1.symm
      · by_cases h3 : t.val = L1 + 1
        · have hst : (step t).val = L1 + 2 := by rw [hst_val, h3, Nat.mod_eq_of_lt (by omega)]
          have hc1 : c t = w := by dsimp only [c]; rw [if_neg (by omega), if_pos h3]
          have hc2 : c (step t) = f ⟨(p + (ℓ - g2)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hst]; simp
          rw [hc1, hc2]; exact hw2
        · by_cases h4 : t.val < 2 * k
          · have hst : (step t).val = t.val + 1 := by rw [hst_val, Nat.mod_eq_of_lt (by omega)]
            have hc1 : c t = f ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
            have hc2 : c (step t) = f ⟨(p + (ℓ - g2 - (t.val + 1 - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; rw [hst]
            rw [hc1, hc2]
            have hstep_eq : step (⟨(p + (ℓ - g2 - (t.val + 1 - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
                ⟨(p + (ℓ - g2 - (t.val - (L1 + 2)))) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; simp only [step, Nat.mod_add_mod]; congr 1; omega
            rw [← hstep_eq]; exact (hf_adj _).symm
          · have h5 : t.val = 2 * k := by omega
            have hst : (step t).val = 0 := by rw [hst_val, h5, Nat.mod_self]
            have hc1 : c t = f ⟨(p + d) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
              dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
              congr 1; apply Fin.ext; dsimp only; congr 1; omega
            have hc2 : c (step t) = f ⟨p, hp⟩ := by
              dsimp only [c]; rw [if_pos (by omega)]; congr 1; apply Fin.ext; dsimp only
              rw [hst, Nat.add_zero, Nat.mod_eq_of_lt hp]
            rw [hc1, hc2]; exact hch.symm

private lemma hasCycleIn_one_ext_chord_cross_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w : V} (hwS : w ∈ S) (hwf : ∀ i, w ≠ f i)
    {p g1 g2 d : ℕ} (hp : p < 2 * k + 3) (hg : g1 + g2 = 5) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hd1 : g2 ≤ d) (hd2 : d ≤ 2 * k + 3 - g1)
    (hch : G.Adj (f ⟨p, hp⟩) (f ⟨(p + d) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw1 : G.Adj w (f ⟨(p + g2) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩))
    (hw2 : G.Adj w (f ⟨(p + d + g1) % (2 * k + 3), Nat.mod_lt _ (by omega)⟩)) :
    HasCycleIn G S (2 * k + 1) := by
  let ℓ := 2 * k + 3
  let f' : Fin ℓ → V := fun x => f ⟨ℓ - 1 - x.val, by omega⟩
  have hf'_inj : Function.Injective f' := fun x y h => by
    have hval := congrArg Fin.val (hf_inj h); dsimp only at hval; exact Fin.ext (by omega)
  have hf'_mem : ∀ x, f' x ∈ S := fun x => hf_mem _
  have hf'_adj : ∀ x, G.Adj (f' x) (f' (step x)) := by
    intro x
    dsimp only [f']
    by_cases hx : x.val + 1 < ℓ
    · have hst : (step x).val = x.val + 1 := Nat.mod_eq_of_lt hx
      have hidx : (⟨ℓ - 1 - (step x).val, by omega⟩ : Fin ℓ) = ⟨ℓ - 1 - (x.val + 1), by omega⟩ :=
        Fin.ext (by dsimp only; rw [hst])
      have hstep : step (⟨ℓ - 1 - (x.val + 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1 - x.val, by omega⟩ := by
        apply Fin.ext; simp only [step]
        rw [show ℓ - 1 - (x.val + 1) + 1 = ℓ - 1 - x.val by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hidx, ← hstep]; exact (hf_adj _).symm
    · have hx' : x.val = ℓ - 1 := by omega
      have hst : (step x).val = 0 := by change (x.val + 1) % ℓ = 0; rw [show x.val + 1 = ℓ by omega, Nat.mod_self]
      have h1 : (⟨ℓ - 1 - x.val, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨ℓ - 1 - (step x).val, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hlast : step (⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp only [step]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
      rw [h1, h2, ← hlast]; exact (hf_adj _).symm
  have hwf' : ∀ x, w ≠ f' x := fun x => hwf _
  let p' := ℓ - 1 - p
  have hp' : p' < ℓ := by omega
  have heq_neg : ∀ r : ℕ, ℓ - 1 - (p' + r) % ℓ = (p + ℓ - r % ℓ) % ℓ := by
    intro r
    have hrm : r % ℓ < ℓ := Nat.mod_lt _ (by omega)
    by_cases hle : r % ℓ ≤ p
    · have h1 : (p' + r) % ℓ = ℓ - 1 - (p - r % ℓ) := by
        rw [Nat.add_mod, show p' % ℓ = p' from Nat.mod_eq_of_lt hp',
            Nat.mod_eq_of_lt (by omega : p' + r % ℓ < ℓ)]; omega
      have h2 : p - r % ℓ < ℓ := by omega
      rw [h1, show p + ℓ - r % ℓ = (p - r % ℓ) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt h2]; omega
    · have h1 : (p' + r) % ℓ = r % ℓ - p - 1 := by
        rw [Nat.add_mod, show p' % ℓ = p' from Nat.mod_eq_of_lt hp',
            Nat.mod_eq_sub_mod (by omega : ℓ ≤ p' + r % ℓ),
            Nat.mod_eq_of_lt (by omega : p' + r % ℓ - ℓ < ℓ)]; omega
      rw [h1, Nat.mod_eq_of_lt (by omega : p + ℓ - r % ℓ < ℓ)]; omega
  have hd1' : g1 ≤ ℓ - d := by omega
  have hd2' : ℓ - d ≤ ℓ - g2 := by omega
  have hfp' : f' ⟨p', hp'⟩ = f ⟨p, hp⟩ := by
    dsimp only [f']; congr 1; apply Fin.ext; dsimp only; omega
  have hfpd' : f' ⟨(p' + (ℓ - d)) % ℓ, Nat.mod_lt _ (by omega)⟩ = f ⟨(p + d) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [f']; congr 1; apply Fin.ext; dsimp only
    rw [heq_neg, Nat.mod_eq_of_lt (by omega : ℓ - d < ℓ), show p + ℓ - (ℓ - d) = p + d by omega]
  have hfw1' : f' ⟨(p' + ((ℓ - d) - g1)) % ℓ, Nat.mod_lt _ (by omega)⟩ = f ⟨(p + d + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [f']; congr 1; apply Fin.ext; dsimp only
    rw [heq_neg, Nat.mod_eq_of_lt (by omega : ℓ - d - g1 < ℓ), show p + ℓ - (ℓ - d - g1) = p + d + g1 by omega]
  have hfw2' : f' ⟨(p' + (ℓ - g2)) % ℓ, Nat.mod_lt _ (by omega)⟩ = f ⟨(p + g2) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [f']; congr 1; apply Fin.ext; dsimp only
    rw [heq_neg, Nat.mod_eq_of_lt (by omega : ℓ - g2 < ℓ), show p + ℓ - (ℓ - g2) = p + g2 by omega]
  exact hasCycleIn_one_ext_chord_cross hk hf'_inj hf'_mem hf'_adj hwS hwf' hp' hg hg1 hg2 hd1' hd2'
    (by rw [hfp', hfpd']; exact hch) (by rw [hfw1']; exact hw2) (by rw [hfw2']; exact hw1)

/-! Bitwise `m = 1` analytic pair & chord mask builders -/

@[inline] def analyticPairMaskStep (ℓ A baseArc g1 g2 i : ℕ) : ℕ :=
  let rotLA := rotLeftFast ℓ A g1
  let rotRA := rotLeftFast ℓ A (ℓ - g1)
  let P := A &&& rotRA
  let m1 := if (P &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ)) != 0 then 1 <<< ((i + g2) % ℓ) else 0
  let m2 := if (P &&& rotLeftFast ℓ baseArc i) != 0 then 1 <<< ((i + ℓ - g2) % ℓ) else 0
  let m3 := if A.testBit ((i + ℓ - g2) % ℓ) then rotLA &&& rotLeftFast ℓ baseArc ((i + g1) % ℓ) else 0
  let m4 := if A.testBit ((i + g2) % ℓ) then rotRA &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ) else 0
  m1 ||| m2 ||| m3 ||| m4

def analyticPairMaskM1 (ℓ A i : ℕ) : ℕ :=
  if i < ℓ then
    let baseArc := (1 <<< (ℓ - 5)) - 1
    let m := analyticPairMaskStep ℓ A baseArc 1 5 i |||
             analyticPairMaskStep ℓ A baseArc 2 4 i |||
             analyticPairMaskStep ℓ A baseArc 3 3 i |||
             analyticPairMaskStep ℓ A baseArc 4 2 i |||
             analyticPairMaskStep ℓ A baseArc 5 1 i
    bitDiff m (1 <<< i)
  else 0

def analyticPairsTrieM1 (ℓ A : ℕ) (t : Trie) : Trie :=
  Trie.orWith 6 (analyticPairMaskM1 ℓ A) 0 t

@[inline] def analyticChordMaskStep (ℓ A baseArc g1 g2 i : ℕ) : ℕ :=
  let rotLA := rotLeftFast ℓ A g1
  let rotRA := rotLeftFast ℓ A (ℓ - g1)
  let P := A &&& rotRA
  let m1 := if decide (2 ≤ g2) && ((P &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ)) != 0) then 1 <<< ((i + g2) % ℓ) else 0
  let m2 := if decide (2 ≤ g2) && ((P &&& rotLeftFast ℓ baseArc i) != 0) then 1 <<< ((i + ℓ - g2) % ℓ) else 0
  let m3 := if A.testBit ((i + ℓ - g2) % ℓ) then rotLA &&& rotLeftFast ℓ baseArc ((i + g1) % ℓ) else 0
  let m4 := if A.testBit ((i + g2) % ℓ) then rotRA &&& rotLeftFast ℓ baseArc ((i + g2) % ℓ) else 0
  m1 ||| m2 ||| m3 ||| m4

@[inline] def nonChordMask (ℓ i : ℕ) : ℕ :=
  (1 <<< i) ||| (1 <<< ((i + 1) % ℓ)) ||| (1 <<< ((i + ℓ - 1) % ℓ))

def analyticChordMaskOneM1 (ℓ A i : ℕ) : ℕ :=
  if i < ℓ then
    let baseArc := (1 <<< (ℓ - 4)) - 1
    let m := analyticChordMaskStep ℓ A baseArc 1 4 i |||
             analyticChordMaskStep ℓ A baseArc 2 3 i |||
             analyticChordMaskStep ℓ A baseArc 3 2 i |||
             analyticChordMaskStep ℓ A baseArc 4 1 i
    bitDiff m (nonChordMask ℓ i)
  else 0

def analyticChordMaskAllM1 (ℓ : ℕ) (pinned : List ℕ) (i : ℕ) : ℕ :=
  if i < ℓ then
    let g3 := (1 <<< ((i + 3) % ℓ)) ||| (1 <<< ((i + ℓ - 3) % ℓ))
    bitDiff (pinned.foldl (fun acc A => acc ||| analyticChordMaskOneM1 ℓ A i) g3) (nonChordMask ℓ i)
  else 0

def analyticChordsTrieM1 (ℓ : ℕ) (pinned : List ℕ) : Trie :=
  Trie.orWith 6 (analyticChordMaskAllM1 ℓ pinned) 0 (Trie.zero 6)

/-! ## 4. Base Cycle Forbidden Graph `forb0` & Witness Checking -/

@[inline] def rimEdge (ℓ a b : ℕ) : Bool :=
  (a + 1) % ℓ == b || (b + 1) % ℓ == a

@[inline] def rimPlusChord (ℓ i j a b : ℕ) : Bool :=
  rimEdge ℓ a b || (a == i && b == j) || (a == j && b == i)

/-- Build `forb0` containing all step-2 even gaps `2*c` (`2 ≤ c ≤ m + 1`). -/
def addEvenGapsFor (ℓ m i : ℕ) : ℕ → Trie → Trie
  | 0, t => t
  | c + 1, t =>
    let t' := if 2 ≤ c + 1 then forbAddEdge t i ((i + 2 * (c + 1)) % ℓ) else t
    addEvenGapsFor ℓ m i c t'

def buildForb0Aux (ℓ m : ℕ) : ℕ → Trie → Trie
  | 0, t => t
  | i + 1, t => buildForb0Aux ℓ m i (addEvenGapsFor ℓ m i (m + 1) t)

def buildForb0 (ℓ m : ℕ) : Trie := buildForb0Aux ℓ m ℓ (Trie.zero 6)

/-- Soundness predicate for a `Trie` of forbidden pairs: no remaining exterior vertex `z`
can be adjacent to both `f a` and `f b` when `(forbGet t a).testBit b = true`. -/
def ForbSound {V : Type*} (G : SimpleGraph V) {ℓ : ℕ} (f : Fin ℓ → V)
    (U_rem : Finset V) (t : Trie) : Prop :=
  Trie.wf 6 t ∧
  ∀ z ∈ U_rem, ∀ (a b : Fin ℓ), (forbGet t a.val).testBit b.val = true →
    ¬ (G.Adj z (f a) ∧ G.Adj z (f b))

lemma buildForb0_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S U_rem : Finset V}
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hℓ64 : 2 * k + 1 + 2 * m ≤ 64)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    (hU_sub : U_rem ⊆ S) (hU_disj : ∀ z ∈ U_rem, z ∉ Finset.univ.image f) :
    ForbSound G f U_rem (buildForb0 (2 * k + 1 + 2 * m) m) := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  have hadd_sound : ∀ i < ℓ, ∀ c ≤ m + 1, ∀ t : Trie, ForbSound G f U_rem t →
      ForbSound G f U_rem (addEvenGapsFor ℓ m i c t) := by
    intro i hi c
    induction c with
    | zero => intro _ t ht; exact ht
    | succ c ih =>
      intro hc t ht
      rw [addEvenGapsFor]
      apply ih (by omega)
      split_ifs with hc2
      · refine ⟨wf_forbAddEdge ht.1 _ _, fun z hz a b hbit ⟨hza, hzb⟩ => ?_⟩
        rw [forbGet_addEdge ht.1 (by omega) (lt_of_lt_of_le (Nat.mod_lt _ hℓpos) hℓ64) (by omega)] at hbit
        rcases hbit with hold | ⟨rfl, hbeq⟩ | ⟨haeq, rfl⟩
        · exact ht.2 z hz a b hold ⟨hza, hzb⟩
        · have hcyc := exterior_even_gap_cycle hk hm hf_inj hf_mem hf_adj (hU_sub hz) (hU_disj z hz)
            hc2 hc hza hzb hbeq.symm
          have hlen : ℓ - 2 * (c + 1) + 2 = 2 * (k + m + 1 - (c + 1)) + 1 := by omega
          rw [hlen] at hcyc
          exact hno (k + m + 1 - (c + 1)) (by omega) (by omega) hcyc
        · have hcyc := exterior_even_gap_cycle hk hm hf_inj hf_mem hf_adj (hU_sub hz) (hU_disj z hz)
            hc2 hc hzb hza haeq.symm
          have hlen : ℓ - 2 * (c + 1) + 2 = 2 * (k + m + 1 - (c + 1)) + 1 := by omega
          rw [hlen] at hcyc
          exact hno (k + m + 1 - (c + 1)) (by omega) (by omega) hcyc
      · exact ht
  have haux_sound : ∀ n ≤ ℓ, ∀ t : Trie, ForbSound G f U_rem t →
      ForbSound G f U_rem (buildForb0Aux ℓ m n t) := by
    intro n
    induction n with
    | zero => intro _ t ht; exact ht
    | succ n ih =>
      intro hn t ht
      rw [buildForb0Aux]
      exact ih (by omega) _ (hadd_sound n (by omega) (m + 1) le_rfl t ht)
  apply haux_sound ℓ le_rfl (Trie.zero 6)
  refine ⟨Trie.wf_zero 6, fun z _ a b hbit => ?_⟩
  simp [forbGet, Trie.get_zero] at hbit

/-- Check and insert a list of `(i, j, packedArcWit)` pair witnesses into `forb`. -/
def extWithPinnedZ (pinned : List ℕ) (s i j : ℕ) (e a : ℕ) : Bool :=
  if e < s then (pinned.getD e 0).testBit a else (a == i || a == j)

def checkPairWits (k ℓ : ℕ) (pinned : List ℕ) (t : Trie) : List (ℕ × ℕ × ℕ) → Option Trie
  | [] => some t
  | (i, j, wit) :: rest =>
    let s := pinned.length
    if decide (i < ℓ) && decide (j < ℓ) &&
       arcCheck ℓ (s + 1) (rimEdge ℓ) (extWithPinnedZ pinned s i j) (2 * k + 1) (ℓ - 2) (unpackArcs wit) then
      checkPairWits k ℓ pinned (forbAddEdge t i j) rest
    else none

lemma rimEdge_sound {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    {f : Fin ℓ → V} (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) (h : rimEdge ℓ a b = true) :
    G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
  unfold rimEdge at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h1 | h2
  · have hst : step ⟨a, ha⟩ = ⟨b, hb⟩ := Fin.ext h1
    rw [← hst]; exact hf_adj ⟨a, ha⟩
  · have hst : step ⟨b, hb⟩ = ⟨a, ha⟩ := Fin.ext h2
    rw [← hst]; exact (hf_adj ⟨b, hb⟩).symm

lemma checkPairWits_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S U_rem : Finset V}
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hℓ64 : 2 * k + 1 + 2 * m ≤ 64)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {pinned : List ℕ} {w : Fin pinned.length → V}
    (hw_inj : Function.Injective w) (hw_mem : ∀ e, w e ∈ S)
    (hw_disj_f : ∀ e i, w e ≠ f i)
    (hw_mask : ∀ (e : Fin pinned.length) (a : Fin (2 * k + 1 + 2 * m)),
      (pinned.getD e.val 0).testBit a.val = true → G.Adj (w e) (f a))
    (hU_sub : U_rem ⊆ S) (hU_disj_f : ∀ z ∈ U_rem, z ∉ Finset.univ.image f)
    (hU_disj_w : ∀ z ∈ U_rem, ∀ e, z ≠ w e)
    {wits : List (ℕ × ℕ × ℕ)} {t t' : Trie}
    (ht : ForbSound G f U_rem t)
    (hok : checkPairWits k (2 * k + 1 + 2 * m) pinned t wits = some t') :
    ForbSound G f U_rem t' := by
  let ℓ := 2 * k + 1 + 2 * m
  induction wits generalizing t with
  | nil =>
    simp only [checkPairWits, Option.some.injEq] at hok
    exact hok ▸ ht
  | cons hd rest ih =>
    rcases hd with ⟨i, j, wit⟩
    simp only [checkPairWits] at hok
    split_ifs at hok with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hi, hj⟩, harc⟩ := hcond
      apply ih _ hok
      refine ⟨wf_forbAddEdge ht.1 i j, fun z hz a b hbit ⟨hza, hzb⟩ => ?_⟩
      rw [forbGet_addEdge ht.1 (by omega) (by omega) (by omega)] at hbit
      rcases hbit with hold | ⟨hai, hbj⟩ | ⟨haj, hbi⟩
      · exact ht.2 z hz a b hold ⟨hza, hzb⟩
      · -- `z` is adjacent to `f i` and `f j`: construct `w' = Fin.snoc w z`!
        let s := pinned.length
        let w' : Fin (s + 1) → V := fun e => if h : e.val < s then w ⟨e.val, h⟩ else z
        have hw'_inj : Function.Injective w' := by
          intro e₁ e₂ heq
          dsimp [w'] at heq
          split_ifs at heq with h1 h2 h2
          · have hval : (⟨e₁.val, h1⟩ : Fin s).val = (⟨e₂.val, h2⟩ : Fin s).val := congrArg Fin.val (hw_inj heq)
            exact Fin.ext hval
          · exact (hU_disj_w z hz ⟨e₁.val, h1⟩ heq.symm).elim
          · exact (hU_disj_w z hz ⟨e₂.val, h2⟩ heq).elim
          · exact Fin.ext (by have := e₁.isLt; have := e₂.isLt; omega)
        have hw'_mem : ∀ e, w' e ∈ S := by
          intro e; dsimp [w']; split_ifs; exact hw_mem _; exact hU_sub hz
        have hw'_disj : ∀ e c, w' e ≠ f c := by
          intro e c; dsimp [w']; split_ifs
          · exact hw_disj_f _ c
          · intro heq; exact hU_disj_f z hz (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq.symm⟩)
        have hext : ∀ e c (he : e < s + 1) (hc : c < ℓ),
            extWithPinnedZ pinned s i j e c = true → G.Adj (w' ⟨e, he⟩) (f ⟨c, hc⟩) := by
          intro e c he hc hok_e
          unfold extWithPinnedZ at hok_e
          dsimp [w']
          split_ifs with hes
          · simp only [hes, ↓reduceIte] at hok_e
            exact hw_mask ⟨e, hes⟩ ⟨c, hc⟩ hok_e
          · simp only [hes, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hok_e
            rcases hok_e with rfl | rfl
            · have : (⟨c, hc⟩ : Fin ℓ) = a := Fin.ext hai.symm
              rw [this]; exact hza
            · have : (⟨c, hc⟩ : Fin ℓ) = b := Fin.ext hbj.symm
              rw [this]; exact hzb
        obtain ⟨L, hL1, hL2, hLodd, hcyc⟩ := hasCycleIn_of_arcCheck (by omega) (by omega)
          hf_inj hf_mem hf_adj hw'_inj hw'_mem hw'_disj
          (fun _ _ ha' hb' hr => rimEdge_sound hf_adj ha' hb' hr) hext (unpackArcs wit) harc
        have hlen : L = 2 * (L / 2) + 1 := by omega
        rw [hlen] at hcyc
        exact hno (L / 2) (by omega) (by omega) hcyc
      · -- Symmetric case `a = j, b = i`
        let s := pinned.length
        let w' : Fin (s + 1) → V := fun e => if h : e.val < s then w ⟨e.val, h⟩ else z
        have hw'_inj : Function.Injective w' := by
          intro e₁ e₂ heq
          dsimp [w'] at heq
          split_ifs at heq with h1 h2 h2
          · have hval : (⟨e₁.val, h1⟩ : Fin s).val = (⟨e₂.val, h2⟩ : Fin s).val := congrArg Fin.val (hw_inj heq)
            exact Fin.ext hval
          · exact (hU_disj_w z hz ⟨e₁.val, h1⟩ heq.symm).elim
          · exact (hU_disj_w z hz ⟨e₂.val, h2⟩ heq).elim
          · exact Fin.ext (by have := e₁.isLt; have := e₂.isLt; omega)
        have hw'_mem : ∀ e, w' e ∈ S := by
          intro e; dsimp [w']; split_ifs; exact hw_mem _; exact hU_sub hz
        have hw'_disj : ∀ e c, w' e ≠ f c := by
          intro e c; dsimp [w']; split_ifs
          · exact hw_disj_f _ c
          · intro heq; exact hU_disj_f z hz (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq.symm⟩)
        have hext : ∀ e c (he : e < s + 1) (hc : c < ℓ),
            extWithPinnedZ pinned s i j e c = true → G.Adj (w' ⟨e, he⟩) (f ⟨c, hc⟩) := by
          intro e c he hc hok_e
          unfold extWithPinnedZ at hok_e
          dsimp [w']
          split_ifs with hes
          · simp only [hes, ↓reduceIte] at hok_e
            exact hw_mask ⟨e, hes⟩ ⟨c, hc⟩ hok_e
          · simp only [hes, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hok_e
            rcases hok_e with rfl | rfl
            · have : (⟨c, hc⟩ : Fin ℓ) = b := Fin.ext hbi.symm
              rw [this]; exact hzb
            · have : (⟨c, hc⟩ : Fin ℓ) = a := Fin.ext haj.symm
              rw [this]; exact hza
        obtain ⟨L, hL1, hL2, hLodd, hcyc⟩ := hasCycleIn_of_arcCheck (by omega) (by omega)
          hf_inj hf_mem hf_adj hw'_inj hw'_mem hw'_disj
          (fun _ _ ha' hb' hr => rimEdge_sound hf_adj ha' hb' hr) hext (unpackArcs wit) harc
        have hlen : L = 2 * (L / 2) + 1 := by omega
        rw [hlen] at hcyc
        exact hno (L / 2) (by omega) (by omega) hcyc

/-- Check chord witnesses for weighted degree deficit: returns trie of certified-absent non-cycle chords. -/
def extPinned (pinned : List ℕ) (e a : ℕ) : Bool :=
  (pinned.getD e 0).testBit a

def checkChordWits (k ℓ : ℕ) (pinned : List ℕ) (t : Trie) : List (ℕ × ℕ × ℕ) → Option Trie
  | [] => some t
  | (i, j, wit) :: rest =>
    if decide (i + 1 < j) && decide (j < ℓ) && decide (!(i == 0 && j == ℓ - 1)) &&
       arcCheck ℓ pinned.length (rimPlusChord ℓ i j) (extPinned pinned) (2 * k + 1) (ℓ - 2) (unpackArcs wit) then
      checkChordWits k ℓ pinned (forbAddEdge t i j) rest
    else none

def ChordForbSound {V : Type*} (G : SimpleGraph V) {ℓ : ℕ} (f : Fin ℓ → V) (t : Trie) : Prop :=
  Trie.wf 6 t ∧
  ∀ (a b : Fin ℓ), (forbGet t a.val).testBit b.val = true →
    ¬ G.Adj (f a) (f b) ∧ a ≠ b ∧ step a ≠ b ∧ step b ≠ a

lemma checkChordWits_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hℓ64 : 2 * k + 1 + 2 * m ≤ 64)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {pinned : List ℕ} {w : Fin pinned.length → V}
    (hw_inj : Function.Injective w) (hw_mem : ∀ e, w e ∈ S)
    (hw_disj_f : ∀ e i, w e ≠ f i)
    (hw_mask : ∀ (e : Fin pinned.length) (a : Fin (2 * k + 1 + 2 * m)),
      (pinned.getD e.val 0).testBit a.val = true → G.Adj (w e) (f a))
    {wits : List (ℕ × ℕ × ℕ)} {t t' : Trie}
    (ht : ChordForbSound G f t)
    (hok : checkChordWits k (2 * k + 1 + 2 * m) pinned t wits = some t') :
    ChordForbSound G f t' := by
  let ℓ := 2 * k + 1 + 2 * m
  induction wits generalizing t with
  | nil =>
    simp only [checkChordWits, Option.some.injEq] at hok; exact hok ▸ ht
  | cons hd rest ih =>
    rcases hd with ⟨i, j, wit⟩
    simp only [checkChordWits] at hok
    split_ifs at hok with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                 Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hcond
      obtain ⟨⟨⟨hij, hjℓ⟩, hnotwrap⟩, harc⟩ := hcond
      apply ih _ hok
      have hnot_adj : ¬ G.Adj (f ⟨i, by omega⟩) (f ⟨j, hjℓ⟩) := by
        intro hadj
        have hedge : ∀ a b (ha : a < ℓ) (hb : b < ℓ),
            rimPlusChord ℓ i j a b = true → G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
          intro a b ha hb hr
          unfold rimPlusChord at hr
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
          rcases hr with (h1 | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact rimEdge_sound hf_adj ha hb h1
          · exact hadj
          · exact hadj.symm
        obtain ⟨L, hL1, hL2, hLodd, hcyc⟩ := hasCycleIn_of_arcCheck (by omega) (by omega)
          hf_inj hf_mem hf_adj hw_inj hw_mem hw_disj_f hedge
          (fun e c he hc hm' => hw_mask ⟨e, he⟩ ⟨c, hc⟩ hm') (unpackArcs wit) harc
        have hlen : L = 2 * (L / 2) + 1 := by omega
        rw [hlen] at hcyc
        exact hno (L / 2) (by omega) (by omega) hcyc
      have hnonrim : ∀ (x y : Fin ℓ), x.val = i → y.val = j →
          ¬ G.Adj (f x) (f y) ∧ x ≠ y ∧ step x ≠ y ∧ step y ≠ x := by
        intro x y hx hy
        have hx' : x = ⟨i, by omega⟩ := Fin.ext hx
        have hy' : y = ⟨j, hjℓ⟩ := Fin.ext hy
        rw [hx', hy']
        refine ⟨hnot_adj, fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h
          change (i + 1) % ℓ = j at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · intro h; have := congrArg Fin.val h
          change (j + 1) % ℓ = i at this
          by_cases hlast : j + 1 = ℓ
          · rw [hlast, Nat.mod_self] at this
            rcases hnotwrap with h0 | h1 <;> omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      refine ⟨wf_forbAddEdge ht.1 i j, fun a b hbit => ?_⟩
      rw [forbGet_addEdge ht.1 (by omega) (by omega) (by omega)] at hbit
      rcases hbit with hold | ⟨hai, hbj⟩ | ⟨haj, hbi⟩
      · exact ht.2 a b hold
      · exact hnonrim a b hai hbj
      · obtain ⟨h1, h2, h3, h4⟩ := hnonrim b a hbi haj
        exact ⟨fun h => h1 h.symm, h2.symm, h4, h3⟩

private lemma testBit_pow_one_iff (x y : ℕ) : ((1 <<< x).testBit y = true) ↔ y = x := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : x ≤ y
  · simp only [h, decide_true, Bool.true_and, testBit_one_iff, decide_eq_true_eq]; omega
  · simp [h]; omega

private lemma analyticPairMaskStep_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {w z : V} (hwS : w ∈ S) (hzS : z ∈ S) (hwz : w ≠ z)
    (hwf : ∀ i, w ≠ f i) (hzf : ∀ i, z ≠ f i)
    {A : ℕ} (hA_hi : ∀ r, 2 * k + 3 ≤ r → A.testBit r = false)
    (hA_adj : ∀ a : Fin (2 * k + 3), A.testBit a.val = true → G.Adj w (f a))
    {g1 g2 : ℕ} (hg : g1 + g2 = 6) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    {a b : Fin (2 * k + 3)}
    (hbit : (analyticPairMaskStep (2 * k + 3) A ((1 <<< (2 * k + 3 - 5)) - 1) g1 g2 a.val).testBit b.val = true)
    (hza : G.Adj z (f a)) (hzb : G.Adj z (f b)) : False := by
  let ℓ := 2 * k + 3
  have hℓ7 : 7 ≤ ℓ := by omega
  have hbase_hi : ∀ r, ℓ ≤ r → ((1 <<< (ℓ - 5)) - 1).testBit r = false := by
    intro r hr; rw [testBit_fullMask_iff]; exact decide_eq_false (by omega)
  unfold analyticPairMaskStep at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ((hm1 | hm2) | hm3) | hm4
  · split_ifs at hm1 with hne
    · rw [testBit_pow_one_iff] at hm1
      obtain ⟨r, hrP, hrArc⟩ := testBit_and_ne_zero (bne_iff_ne.mp hne)
      rw [Nat.testBit_and, Bool.and_eq_true] at hrP
      have hrℓ : r < ℓ := by
        by_contra hge; push Not at hge; rw [hA_hi r hge] at hrP; cases hrP.1
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi hrℓ] at hrP
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi hrℓ, testBit_fullMask_iff, decide_eq_true_eq] at hrArc
      let u := (r + ℓ - (a.val + g2) % ℓ) % ℓ
      let d := ℓ - g2 - u
      have hu_lt : u < ℓ - 5 := hrArc
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have h1 : (a.val + g2 + u) % ℓ = r := by
        rw [← Nat.mod_add_mod (a.val + g2) ℓ u]
        exact mod_sub_add_cancel (by omega) hrℓ (Nat.mod_lt _ (by omega))
      have hrmod : (r + d) % ℓ = a.val := by
        rw [← h1, Nat.mod_add_mod, show a.val + g2 + u + d = a.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hrmod2 : (r + d + g2) % ℓ = b.val := by
        rw [← Nat.mod_add_mod (r + d) ℓ g2, hrmod]; exact hm1.symm
      exact hno (hasCycleIn_two_ext_parallel hk hf_inj hf_mem hf_adj hwS hzS hwz hwf hzf hrℓ hg hg1 hg2 hd1 hd2
        (hA_adj ⟨r, hrℓ⟩ hrP.1)
        (hA_adj ⟨(r + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hrP.2)
        (by convert hza using 2; exact Fin.ext hrmod)
        (by convert hzb using 2; exact Fin.ext hrmod2))
    · simp at hm1
  · split_ifs at hm2 with hne
    · rw [testBit_pow_one_iff] at hm2
      obtain ⟨r, hrP, hrArc⟩ := testBit_and_ne_zero (bne_iff_ne.mp hne)
      rw [Nat.testBit_and, Bool.and_eq_true] at hrP
      have hrℓ : r < ℓ := by
        by_contra hge; push Not at hge; rw [hA_hi r hge] at hrP; cases hrP.1
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi hrℓ] at hrP
      rw [testBit_rotLeftFast_sub a.isLt hbase_hi hrℓ, testBit_fullMask_iff, decide_eq_true_eq] at hrArc
      let u := (r + ℓ - a.val) % ℓ
      let d := ℓ - g2 - u
      have hu_lt : u < ℓ - 5 := hrArc
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have h1 : (a.val + u) % ℓ = r := mod_sub_add_cancel (by omega) hrℓ a.isLt
      have hrmod_a : (r + d + g2) % ℓ = a.val := by
        rw [show r + d + g2 = r + (d + g2) by omega, ← h1, Nat.mod_add_mod,
            show a.val + u + (d + g2) = a.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hrmod_b : (r + d) % ℓ = b.val := by
        have hc := mod_add_sub_cancel (ℓ := ℓ) (x := r + d) (g := g2) (by omega) (by omega)
        rw [hrmod_a, show a.val + (ℓ - g2) = a.val + ℓ - g2 by omega] at hc
        exact hc.symm.trans hm2.symm
      exact hno (hasCycleIn_two_ext_parallel hk hf_inj hf_mem hf_adj hwS hzS hwz hwf hzf hrℓ hg hg1 hg2 hd1 hd2
        (hA_adj ⟨r, hrℓ⟩ hrP.1)
        (hA_adj ⟨(r + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hrP.2)
        (by convert hzb using 2; exact Fin.ext hrmod_b)
        (by convert hza using 2; exact Fin.ext hrmod_a))
    · simp at hm2
  · split_ifs at hm3 with hAg2
    · rw [Nat.testBit_and, Bool.and_eq_true] at hm3
      rw [testBit_rotLeftFast_sub (by omega) hA_hi b.isLt] at hm3
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi b.isLt, testBit_fullMask_iff, decide_eq_true_eq] at hm3
      let u := (b.val + ℓ - (a.val + g1) % ℓ) % ℓ
      let d := u + g1
      have hu_lt : u < ℓ - 5 := hm3.2
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have hmod_b : (a.val + d) % ℓ = b.val := by
        rw [show a.val + d = (a.val + g1) + u by omega, ← Nat.mod_add_mod (a.val + g1) ℓ u]
        exact mod_sub_add_cancel (by omega) b.isLt (Nat.mod_lt _ (by omega))
      have hmod_dg1 : (a.val + (d - g1)) % ℓ = (b.val + ℓ - g1) % ℓ := by
        have hc := mod_add_sub_cancel (ℓ := ℓ) (x := a.val + (d - g1)) (g := g1) (by omega) (by omega)
        rw [show a.val + (d - g1) + g1 = a.val + d by omega, hmod_b,
            show b.val + (ℓ - g1) = b.val + ℓ - g1 by omega] at hc
        exact hc.symm
      have hmod_ag2 : (a.val + (ℓ - g2)) % ℓ = (a.val + ℓ - g2) % ℓ := by congr 1; omega
      exact hno (hasCycleIn_two_ext_cross hk hf_inj hf_mem hf_adj hwS hzS hwz hwf hzf a.isLt hg hg1 hg2 hd1 hd2
        hza
        (by convert hzb using 2; exact Fin.ext hmod_b)
        (by convert hA_adj ⟨(b.val + ℓ - g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hm3.1 using 2; exact Fin.ext hmod_dg1)
        (by convert hA_adj ⟨(a.val + ℓ - g2) % ℓ, Nat.mod_lt _ (by omega)⟩ hAg2 using 2; exact Fin.ext hmod_ag2))
    · simp at hm3
  · split_ifs at hm4 with hAg2
    · rw [Nat.testBit_and, Bool.and_eq_true] at hm4
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi b.isLt] at hm4
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi b.isLt, testBit_fullMask_iff, decide_eq_true_eq] at hm4
      let u := (b.val + ℓ - (a.val + g2) % ℓ) % ℓ
      let p' := (a.val + g2) % ℓ
      let d' := u + g1
      have hu_lt : u < ℓ - 5 := hm4.2
      have hp' : p' < ℓ := Nat.mod_lt _ (by omega)
      have hd1' : g1 ≤ d' := by omega
      have hd2' : d' ≤ ℓ - g2 := by omega
      have hmod_b : (p' + (d' - g1)) % ℓ = b.val := by
        rw [show d' - g1 = u by omega]
        exact mod_sub_add_cancel (by omega) b.isLt hp'
      have hmod_bg1 : (p' + d') % ℓ = (b.val + g1) % ℓ := by
        rw [show p' + d' = (p' + (d' - g1)) + g1 by omega, ← Nat.mod_add_mod (p' + (d' - g1)) ℓ g1, hmod_b]
      have hmod_a : (p' + (ℓ - g2)) % ℓ = a.val := by
        have hc := mod_add_sub_cancel (ℓ := ℓ) (x := a.val) (g := g2) (by omega) (by omega)
        rwa [Nat.mod_eq_of_lt a.isLt] at hc
      exact hno (hasCycleIn_two_ext_cross hk hf_inj hf_mem hf_adj hzS hwS (Ne.symm hwz) hzf hwf hp' hg hg1 hg2 hd1' hd2'
        (hA_adj ⟨p', hp'⟩ hAg2)
        (by convert hA_adj ⟨(b.val + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hm4.1 using 2; exact Fin.ext hmod_bg1)
        (by convert hzb using 2; exact Fin.ext hmod_b)
        (by convert hza using 2; exact Fin.ext hmod_a))
    · simp at hm4

private lemma analyticPairsTrieM1_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S U_rem : Finset V}
    {k : ℕ} (hk : 2 ≤ k) (hℓ64 : 2 * k + 3 ≤ 64)
    {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {w : V} (hwS : w ∈ S) (hwf : ∀ i, w ≠ f i)
    {A : ℕ} (hA_hi : ∀ r, 2 * k + 3 ≤ r → A.testBit r = false)
    (hA_adj : ∀ a : Fin (2 * k + 3), A.testBit a.val = true → G.Adj w (f a))
    (hU_sub : U_rem ⊆ S) (hU_disj_f : ∀ z ∈ U_rem, z ∉ Finset.univ.image f)
    (hU_disj_w : ∀ z ∈ U_rem, z ≠ w)
    {t : Trie} (ht : ForbSound G f U_rem t) :
    ForbSound G f U_rem (analyticPairsTrieM1 (2 * k + 3) A t) := by
  let ℓ := 2 * k + 3
  refine ⟨Trie.wf_orWith 6 _ 0 t ht.1, fun z hz a b hbit ⟨hza, hzb⟩ => ?_⟩
  unfold analyticPairsTrieM1 forbGet at hbit
  rw [Trie.get_orWith 6 _ 0 t ht.1 a.val (by omega), Nat.zero_add, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hold | hnew
  · exact ht.2 z hz a b hold ⟨hza, hzb⟩
  · unfold analyticPairMaskM1 at hnew
    rw [if_pos a.isLt, testBit_bitDiff, Bool.and_eq_true] at hnew
    have hstep := hnew.1
    simp only [Nat.testBit_or, Bool.or_eq_true] at hstep
    have hzf : ∀ i, z ≠ f i := fun i heq => hU_disj_f z hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    rcases hstep with (((hs1 | hs2) | hs3) | hs4) | hs5
    · exact analyticPairMaskStep_sound hk hf_inj hf_mem hf_adj hno hwS (hU_sub hz) (Ne.symm (hU_disj_w z hz)) hwf hzf hA_hi hA_adj (by omega) (by omega) (by omega) hs1 hza hzb
    · exact analyticPairMaskStep_sound hk hf_inj hf_mem hf_adj hno hwS (hU_sub hz) (Ne.symm (hU_disj_w z hz)) hwf hzf hA_hi hA_adj (by omega) (by omega) (by omega) hs2 hza hzb
    · exact analyticPairMaskStep_sound hk hf_inj hf_mem hf_adj hno hwS (hU_sub hz) (Ne.symm (hU_disj_w z hz)) hwf hzf hA_hi hA_adj (by omega) (by omega) (by omega) hs3 hza hzb
    · exact analyticPairMaskStep_sound hk hf_inj hf_mem hf_adj hno hwS (hU_sub hz) (Ne.symm (hU_disj_w z hz)) hwf hzf hA_hi hA_adj (by omega) (by omega) (by omega) hs4 hza hzb
    · exact analyticPairMaskStep_sound hk hf_inj hf_mem hf_adj hno hwS (hU_sub hz) (Ne.symm (hU_disj_w z hz)) hwf hzf hA_hi hA_adj (by omega) (by omega) (by omega) hs5 hza hzb

private lemma analyticChordMaskStep_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {w : V} (hwS : w ∈ S) (hwf : ∀ i, w ≠ f i)
    {A : ℕ} (hA_hi : ∀ r, 2 * k + 3 ≤ r → A.testBit r = false)
    (hA_adj : ∀ a : Fin (2 * k + 3), A.testBit a.val = true → G.Adj w (f a))
    {g1 g2 : ℕ} (hg : g1 + g2 = 5) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    {a b : Fin (2 * k + 3)}
    (hbit : (analyticChordMaskStep (2 * k + 3) A ((1 <<< (2 * k + 3 - 4)) - 1) g1 g2 a.val).testBit b.val = true)
    (hab : G.Adj (f a) (f b)) : False := by
  let ℓ := 2 * k + 3
  have hℓ7 : 7 ≤ ℓ := by omega
  have hbase_hi : ∀ r, ℓ ≤ r → ((1 <<< (ℓ - 4)) - 1).testBit r = false := by
    intro r hr; rw [testBit_fullMask_iff]; exact decide_eq_false (by omega)
  unfold analyticChordMaskStep at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ((hm1 | hm2) | hm3) | hm4
  · split_ifs at hm1 with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rw [testBit_pow_one_iff] at hm1
      obtain ⟨r, hrP, hrArc⟩ := testBit_and_ne_zero hcond.2
      rw [Nat.testBit_and, Bool.and_eq_true] at hrP
      have hrℓ : r < ℓ := by
        by_contra hge; push Not at hge; rw [hA_hi r hge] at hrP; cases hrP.1
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi hrℓ] at hrP
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi hrℓ, testBit_fullMask_iff, decide_eq_true_eq] at hrArc
      let u := (r + ℓ - (a.val + g2) % ℓ) % ℓ
      let d := ℓ - g2 - u
      have hu_lt : u < ℓ - 4 := hrArc
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have h1 : (a.val + g2 + u) % ℓ = r := by
        rw [← Nat.mod_add_mod (a.val + g2) ℓ u]
        exact mod_sub_add_cancel (by omega) hrℓ (Nat.mod_lt _ (by omega))
      have hrmod : (r + d) % ℓ = a.val := by
        rw [← h1, Nat.mod_add_mod, show a.val + g2 + u + d = a.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hrmod2 : (r + d + g2) % ℓ = b.val := by
        rw [← Nat.mod_add_mod (r + d) ℓ g2, hrmod]; exact hm1.symm
      exact hno (hasCycleIn_one_ext_chord_parallel hk hf_inj hf_mem hf_adj hwS hwf hrℓ hg hg1 hcond.1 hd1 hd2
        (hA_adj ⟨r, hrℓ⟩ hrP.1)
        (hA_adj ⟨(r + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hrP.2)
        (by convert hab using 2; exact Fin.ext hrmod; exact Fin.ext hrmod2))
    · simp at hm1
  · split_ifs at hm2 with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      rw [testBit_pow_one_iff] at hm2
      obtain ⟨r, hrP, hrArc⟩ := testBit_and_ne_zero hcond.2
      rw [Nat.testBit_and, Bool.and_eq_true] at hrP
      have hrℓ : r < ℓ := by
        by_contra hge; push Not at hge; rw [hA_hi r hge] at hrP; cases hrP.1
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi hrℓ] at hrP
      rw [testBit_rotLeftFast_sub a.isLt hbase_hi hrℓ, testBit_fullMask_iff, decide_eq_true_eq] at hrArc
      let u := (r + ℓ - a.val) % ℓ
      let d := ℓ - g2 - u
      have hu_lt : u < ℓ - 4 := hrArc
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have h1 : (a.val + u) % ℓ = r := mod_sub_add_cancel (by omega) hrℓ a.isLt
      have hrmod_a : (r + d + g2) % ℓ = a.val := by
        rw [show r + d + g2 = r + (d + g2) by omega, ← h1, Nat.mod_add_mod,
            show a.val + u + (d + g2) = a.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hrmod_b : (r + d) % ℓ = b.val := by
        have hc := mod_add_sub_cancel (ℓ := ℓ) (x := r + d) (g := g2) (by omega) (by omega)
        rw [hrmod_a, show a.val + (ℓ - g2) = a.val + ℓ - g2 by omega] at hc
        exact hc.symm.trans hm2.symm
      exact hno (hasCycleIn_one_ext_chord_parallel hk hf_inj hf_mem hf_adj hwS hwf hrℓ hg hg1 hcond.1 hd1 hd2
        (hA_adj ⟨r, hrℓ⟩ hrP.1)
        (hA_adj ⟨(r + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hrP.2)
        (by convert hab.symm using 2; exact Fin.ext hrmod_b; exact Fin.ext hrmod_a))
    · simp at hm2
  · split_ifs at hm3 with hAg2
    · rw [Nat.testBit_and, Bool.and_eq_true] at hm3
      rw [testBit_rotLeftFast_sub (by omega) hA_hi b.isLt] at hm3
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi b.isLt, testBit_fullMask_iff, decide_eq_true_eq] at hm3
      let u := (b.val + ℓ - (a.val + g1) % ℓ) % ℓ
      let d := u + g1
      have hu_lt : u < ℓ - 4 := hm3.2
      have hd1 : g1 ≤ d := by omega
      have hd2 : d ≤ ℓ - g2 := by omega
      have hmod_b : (a.val + d) % ℓ = b.val := by
        rw [show a.val + d = (a.val + g1) + u by omega, ← Nat.mod_add_mod (a.val + g1) ℓ u]
        exact mod_sub_add_cancel (by omega) b.isLt (Nat.mod_lt _ (by omega))
      have hmod_dg1 : (a.val + (d - g1)) % ℓ = (b.val + ℓ - g1) % ℓ := by
        have hc := mod_add_sub_cancel (ℓ := ℓ) (x := a.val + (d - g1)) (g := g1) (by omega) (by omega)
        rw [show a.val + (d - g1) + g1 = a.val + d by omega, hmod_b,
            show b.val + (ℓ - g1) = b.val + ℓ - g1 by omega] at hc
        exact hc.symm
      have hmod_ag2 : (a.val + (ℓ - g2)) % ℓ = (a.val + ℓ - g2) % ℓ := by congr 1; omega
      exact hno (hasCycleIn_one_ext_chord_cross hk hf_inj hf_mem hf_adj hwS hwf a.isLt hg hg1 hg2 hd1 hd2
        (by convert hab using 2; exact Fin.ext hmod_b)
        (by convert hA_adj ⟨(b.val + ℓ - g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hm3.1 using 2; exact Fin.ext hmod_dg1)
        (by convert hA_adj ⟨(a.val + ℓ - g2) % ℓ, Nat.mod_lt _ (by omega)⟩ hAg2 using 2; exact Fin.ext hmod_ag2))
    · simp at hm3
  · split_ifs at hm4 with hAg2
    · rw [Nat.testBit_and, Bool.and_eq_true] at hm4
      rw [testBit_rotLeftFast_add (by omega) (by omega) hA_hi b.isLt] at hm4
      rw [testBit_rotLeftFast_sub (Nat.mod_lt _ (by omega)) hbase_hi b.isLt, testBit_fullMask_iff, decide_eq_true_eq] at hm4
      let u := (b.val + ℓ - (a.val + g2) % ℓ) % ℓ
      let d := u + g2
      have hu_lt : u < ℓ - 4 := hm4.2
      have hd1 : g2 ≤ d := by omega
      have hd2 : d ≤ ℓ - g1 := by omega
      have hmod_b : (a.val + d) % ℓ = b.val := by
        rw [show a.val + d = (a.val + g2) + u by omega, ← Nat.mod_add_mod (a.val + g2) ℓ u]
        exact mod_sub_add_cancel (by omega) b.isLt (Nat.mod_lt _ (by omega))
      have hmod_bg1 : (a.val + d + g1) % ℓ = (b.val + g1) % ℓ := by
        rw [← Nat.mod_add_mod (a.val + d) ℓ g1, hmod_b]
      exact hno (hasCycleIn_one_ext_chord_cross_rev hk hf_inj hf_mem hf_adj hwS hwf a.isLt hg hg1 hg2 hd1 hd2
        (by convert hab using 2; exact Fin.ext hmod_b)
        (hA_adj ⟨(a.val + g2) % ℓ, Nat.mod_lt _ (by omega)⟩ hAg2)
        (by convert hA_adj ⟨(b.val + g1) % ℓ, Nat.mod_lt _ (by omega)⟩ hm4.1 using 2; exact Fin.ext hmod_bg1))
    · simp at hm4

private lemma analyticChordsTrieM1_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) (hℓ64 : 2 * k + 3 ≤ 64)
    {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {pinned : List ℕ} {w : Fin pinned.length → V}
    (hw_mem : ∀ e, w e ∈ S) (hw_disj_f : ∀ e i, w e ≠ f i)
    (hw_hi : ∀ (e : Fin pinned.length) r, 2 * k + 3 ≤ r → (pinned.getD e.val 0).testBit r = false)
    (hw_mask : ∀ (e : Fin pinned.length) (a : Fin (2 * k + 3)),
      (pinned.getD e.val 0).testBit a.val = true → G.Adj (w e) (f a)) :
    ChordForbSound G f (analyticChordsTrieM1 (2 * k + 3) pinned) := by
  let ℓ := 2 * k + 3
  refine ⟨Trie.wf_orWith 6 _ 0 _ (Trie.wf_zero 6), fun a b hbit => ?_⟩
  unfold analyticChordsTrieM1 forbGet at hbit
  rw [Trie.get_orWith 6 _ 0 _ (Trie.wf_zero 6) a.val (by omega), Trie.get_zero, Nat.zero_add,
      Nat.zero_or] at hbit
  unfold analyticChordMaskAllM1 at hbit
  rw [if_pos a.isLt, testBit_bitDiff, Bool.and_eq_true, Bool.not_eq_true'] at hbit
  obtain ⟨hfold, hnon⟩ := hbit
  have hne : a ≠ b := by
    intro heq; subst heq
    have : (nonChordMask ℓ a.val).testBit a.val = true := by
      unfold nonChordMask; simp [Nat.testBit_or]
    rw [this] at hnon; cases hnon
  have hst1 : step a ≠ b := by
    intro heq
    have hb : b.val = (a.val + 1) % ℓ := (congrArg Fin.val heq).symm
    have : (nonChordMask ℓ a.val).testBit b.val = true := by
      unfold nonChordMask; simp [Nat.testBit_or, hb]
    rw [this] at hnon; cases hnon
  have hst2 : step b ≠ a := by
    intro heq
    have ha : (b.val + 1) % ℓ = a.val := congrArg Fin.val heq
    have hb : b.val = (a.val + ℓ - 1) % ℓ := by
      have h1 : ((b.val + 1) % ℓ + (ℓ - 1)) % ℓ = b.val := by
        rw [Nat.mod_add_mod, show b.val + 1 + (ℓ - 1) = b.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      rw [ha] at h1; simpa [show a.val + (ℓ - 1) = a.val + ℓ - 1 by omega] using h1.symm
    have : (nonChordMask ℓ a.val).testBit b.val = true := by
      unfold nonChordMask; simp [Nat.testBit_or, hb]
    rw [this] at hnon; cases hnon
  refine ⟨fun hab => ?_, hne, hst1, hst2⟩
  have hfold_or : ∀ (L : List ℕ) (acc : ℕ),
      (L.foldl (fun x A => x ||| analyticChordMaskOneM1 ℓ A a.val) acc).testBit b.val = true →
      acc.testBit b.val = true ∨ ∃ (idx : ℕ) (hidx : idx < L.length),
        (analyticChordMaskOneM1 ℓ (L.getD idx 0) a.val).testBit b.val = true := by
    intro L
    induction L with
    | nil => intro acc h; exact .inl h
    | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with hacc | ⟨idx, hidx, hbit'⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with ha' | hx'
        · exact .inl ha'
        · exact .inr ⟨0, by simp, by simpa using hx'⟩
      · exact .inr ⟨idx + 1, by simp; omega, by simpa using hbit'⟩
  rcases hfold_or pinned _ hfold with hg3 | ⟨idx, hidx, hone⟩
  · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_pow_one_iff] at hg3
    rcases hg3 with hb3 | hb3'
    · exact hno (hasCycleIn_gap3_chord hk hf_inj hf_mem hf_adj a.isLt
        (by convert hab using 2; exact Fin.ext hb3.symm))
    · have ha3 : (b.val + 3) % ℓ = a.val := by
        rw [hb3', Nat.mod_add_mod, show a.val + ℓ - 3 + 3 = a.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact hno (hasCycleIn_gap3_chord hk hf_inj hf_mem hf_adj b.isLt
        (by convert hab.symm using 2; exact Fin.ext ha3))
  · let e : Fin pinned.length := ⟨idx, hidx⟩
    unfold analyticChordMaskOneM1 at hone
    rw [if_pos a.isLt, testBit_bitDiff, Bool.and_eq_true] at hone
    have hstep := hone.1
    simp only [Nat.testBit_or, Bool.or_eq_true] at hstep
    rcases hstep with ((hs1 | hs2) | hs3) | hs4
    · exact analyticChordMaskStep_sound hk hf_inj hf_mem hf_adj hno (hw_mem e) (hw_disj_f e) (hw_hi e) (hw_mask e) (by omega) (by omega) (by omega) hs1 hab
    · exact analyticChordMaskStep_sound hk hf_inj hf_mem hf_adj hno (hw_mem e) (hw_disj_f e) (hw_hi e) (hw_mask e) (by omega) (by omega) (by omega) hs2 hab
    · exact analyticChordMaskStep_sound hk hf_inj hf_mem hf_adj hno (hw_mem e) (hw_disj_f e) (hw_hi e) (hw_mask e) (by omega) (by omega) (by omega) hs3 hab
    · exact analyticChordMaskStep_sound hk hf_inj hf_mem hf_adj hno (hw_mem e) (hw_disj_f e) (hw_hi e) (hw_mask e) (by omega) (by omega) (by omega) hs4 hab

/-! ## 5. `MaskCapCert`: Weighted Forbidden-Clique Cover + Split -/

inductive MaskCapCert where
  | triv
  | cover (cliques : List (ℕ × ℕ))
  | split (v : ℕ) (yes no : MaskCapCert)

def isForbCliqueAux (ℓ : ℕ) (forb : Trie) (K : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let ok_i := if K.testBit i then
      let hiK := K >>> (i + 1)
      (hiK &&& (forbGet forb i >>> (i + 1))) == hiK
    else true
    ok_i && isForbCliqueAux ℓ forb K i

def isForbClique (ℓ : ℕ) (forb : Trie) (K : ℕ) : Bool :=
  (K >>> ℓ == 0) && isForbCliqueAux ℓ forb K ℓ

lemma isForbClique_sound {ℓ : ℕ} {forb : Trie} {K : ℕ}
    (hok : isForbClique ℓ forb K = true) {a b : Fin ℓ}
    (ha : K.testBit a.val = true) (hb : K.testBit b.val = true) (hab : a.val < b.val) :
    (forbGet forb a.val).testBit b.val = true := by
  unfold isForbClique at hok
  have haux : ∀ n, isForbCliqueAux ℓ forb K n = true →
      ∀ i < n, K.testBit i = true →
        ((K >>> (i + 1)) &&& (forbGet forb i >>> (i + 1))) = (K >>> (i + 1)) := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro h i hi hKi
      rw [isForbCliqueAux, Bool.and_eq_true] at h
      by_cases hin : i = n
      · subst hin
        have h1 := h.1
        simp only [hKi, ↓reduceIte, beq_iff_eq] at h1
        exact h1
      · exact ih h.2 i (by omega) hKi
  have heq := haux ℓ (Bool.and_eq_true _ _ |>.mp hok).2 a.val a.isLt ha
  have hbit := congrArg (fun x => x.testBit (b.val - (a.val + 1))) heq
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.add_sub_cancel' (by omega : a.val + 1 ≤ b.val)] at hbit
  rw [hb, Bool.true_and] at hbit
  exact hbit

def coverWeightAt (cliques : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  cliques.foldl (fun acc p => if p.2.testBit i then acc + p.1 else acc) 0

def totalCoverWeight (cliques : List (ℕ × ℕ)) : ℕ :=
  cliques.foldl (fun acc p => acc + p.1) 0

def allVertsCoveredAux (avail S_mask den num : ℕ) (cliques : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let ok_i := if avail.testBit i then
      decide (den + (if S_mask.testBit i then num else 0) ≤ coverWeightAt cliques i)
    else true
    ok_i && allVertsCoveredAux avail S_mask den num cliques i

def checkMaskCap (ℓ : ℕ) (forb : Trie) (S_mask den num : ℕ) :
    ℕ → ℕ → ℕ → MaskCapCert → Bool
  | avail, cap, target, .triv =>
    decide (min cap (popCount ℓ avail) * den + min cap (popCount ℓ (avail &&& S_mask)) * num ≤ target)
  | avail, _, target, .cover cliques =>
    cliques.all (fun p => isForbClique ℓ forb p.2) &&
    allVertsCoveredAux avail S_mask den num cliques ℓ &&
    decide (totalCoverWeight cliques ≤ target)
  | avail, cap, target, .split v yes no =>
    decide (v < ℓ) && avail.testBit v &&
    checkMaskCap ℓ forb S_mask den num (avail - (1 <<< v)) cap target no &&
    if cap == 0 then true
    else
      let wv := den + (if S_mask.testBit v then num else 0)
      decide (wv ≤ target) &&
      checkMaskCap ℓ forb S_mask den num (bitDiff avail (forbGet forb v ||| (1 <<< v))) (cap - 1) (target - wv) yes

private lemma coverWeightAt_eq_sum (cliques : List (ℕ × ℕ)) (i : ℕ) :
    coverWeightAt cliques i = (cliques.map (fun p => if p.2.testBit i then p.1 else 0)).sum := by
  unfold coverWeightAt
  suffices ∀ acc (xs : List (ℕ × ℕ)),
      xs.foldl (fun a (p : ℕ × ℕ) => if p.2.testBit i then a + p.1 else a) acc =
      acc + (xs.map (fun p => if p.2.testBit i then p.1 else 0)).sum by
    simpa using this 0 cliques
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> omega

private lemma totalCoverWeight_eq_sum (cliques : List (ℕ × ℕ)) :
    totalCoverWeight cliques = (cliques.map Prod.fst).sum := by
  unfold totalCoverWeight
  suffices ∀ acc (xs : List (ℕ × ℕ)), xs.foldl (fun a p => a + p.1) acc = acc + (xs.map Prod.fst).sum by
    simpa using this 0 cliques
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

/-- Soundness of `MaskCapCert`: every `forb`-independent subset `B ⊆ avail` of size `≤ cap`
satisfies `B.card * den + (B ∩ S_mask).card * num ≤ target`. -/
lemma checkMaskCap_sound {ℓ : ℕ} {forb : Trie} {S_mask den num : ℕ}
    (cert : MaskCapCert) :
    ∀ (avail cap target : ℕ),
      checkMaskCap ℓ forb S_mask den num avail cap target cert = true →
      ∀ (B : Finset (Fin ℓ)),
        (∀ a ∈ B, avail.testBit a.val = true) →
        (∀ a ∈ B, ∀ b ∈ B, (forbGet forb a.val).testBit b.val = false) →
        B.card ≤ cap →
        B.card * den + (B.filter fun a => S_mask.testBit a.val = true).card * num ≤ target := by
  induction cert with
  | triv =>
    intro avail cap target hok B hBsub _ hBcap
    simp only [checkMaskCap, decide_eq_true_eq] at hok
    have hB_av : B.card ≤ popCount ℓ avail := by
      rw [popCount_eq_card]
      exact Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBsub a ha⟩
    have hBS_av : (B.filter fun a => S_mask.testBit a.val = true).card ≤ popCount ℓ (avail &&& S_mask) := by
      rw [popCount_eq_card]
      exact Finset.card_le_card fun a ha => by
        obtain ⟨haB, haS⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Nat.testBit_and, hBsub a haB, haS]; rfl⟩
    have hBS_cap : (B.filter fun a => S_mask.testBit a.val = true).card ≤ cap :=
      (Finset.card_filter_le _ _).trans hBcap
    have h1 : B.card ≤ min cap (popCount ℓ avail) := le_min hBcap hB_av
    have h2 : (B.filter fun a => S_mask.testBit a.val = true).card ≤ min cap (popCount ℓ (avail &&& S_mask)) :=
      le_min hBS_cap hBS_av
    have hm1 := Nat.mul_le_mul_right den h1
    have hm2 := Nat.mul_le_mul_right num h2
    omega
  | cover cliques =>
    intro avail cap target hok B hBsub hBind _
    simp only [checkMaskCap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hcliques, hcov⟩, htot⟩ := hok
    have hcov_all : ∀ a ∈ B, den + (if S_mask.testBit a.val = true then num else 0) ≤ coverWeightAt cliques a.val := by
      have aux : ∀ n, allVertsCoveredAux avail S_mask den num cliques n = true →
          ∀ i < n, avail.testBit i = true →
            den + (if S_mask.testBit i = true then num else 0) ≤ coverWeightAt cliques i := by
        intro n
        induction n with
        | zero => intro _ i hi; omega
        | succ n ih =>
          intro h i hi hav
          rw [allVertsCoveredAux, Bool.and_eq_true] at h
          by_cases hin : i = n
          · subst hin
            have h1 := h.1; simp only [hav, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
          · exact ih h.2 i (by omega) hav
      intro a ha; exact aux ℓ hcov a.val a.isLt (hBsub a ha)
    have hlhs : B.card * den + (B.filter fun a => S_mask.testBit a.val = true).card * num =
        ∑ a ∈ B, (den + (if S_mask.testBit a.val = true then num else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite, Finset.sum_const,
          smul_eq_mul, Finset.sum_const_zero, add_zero]
    rw [hlhs]
    -- Double-count over `B` and `cliques`!
    have hstep1 : ∑ a ∈ B, (den + (if S_mask.testBit a.val = true then num else 0)) ≤
        ∑ a ∈ B, (cliques.map (fun p => if p.2.testBit a.val then p.1 else 0)).sum :=
      Finset.sum_le_sum fun a ha => by rw [← coverWeightAt_eq_sum]; exact hcov_all a ha
    have hswap : ∀ (cs : List (ℕ × ℕ)),
        (∀ p ∈ cs, isForbClique ℓ forb p.2 = true) →
        ∑ a ∈ B, (cs.map (fun p => if p.2.testBit a.val then p.1 else 0)).sum ≤ (cs.map Prod.fst).sum := by
      intro cs
      induction cs with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hcs
        have hp : isForbClique ℓ forb p.2 = true := hcs p List.mem_cons_self
        have hps : ∀ q ∈ ps, isForbClique ℓ forb q.2 = true := fun q hq => hcs q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        have hcard1 : (B.filter fun a => p.2.testBit a.val = true).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          obtain ⟨haB, haK⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbB, hbK⟩ := Finset.mem_filter.mp hb
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have h1 := isForbClique_sound hp haK hbK hlt
            have h2 := hBind a haB b hbB
            rw [h1] at h2; cases h2
          · have h1 := isForbClique_sound hp hbK haK hgt
            have h2 := hBind b hbB a haB
            rw [h1] at h2; cases h2
        have hsingle : ∑ a ∈ B, (if p.2.testBit a.val = true then p.1 else 0) ≤ p.1 := by
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
          calc (B.filter fun a => p.2.testBit a.val = true).card * p.1
              ≤ 1 * p.1 := Nat.mul_le_mul_right p.1 hcard1
            _ = p.1 := Nat.one_mul _
        exact Nat.add_le_add hsingle (ih hps)
    have hstep2 := hswap cliques hcliques
    rw [← totalCoverWeight_eq_sum] at hstep2
    exact (hstep1.trans hstep2).trans htot
  | split v yes no ihyes ihno =>
    intro avail cap target hok B hBsub hBind hBcap
    simp only [checkMaskCap, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hvℓ, hvav⟩, hno_ok⟩, hyes_part⟩ := hok
    let vf : Fin ℓ := ⟨v, hvℓ⟩
    by_cases hvB : vf ∈ B
    · have hcap_ne : cap ≠ 0 := by
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨vf, hvB⟩; omega
      simp only [beq_iff_eq, hcap_ne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hyes_part
      obtain ⟨hwv, hyes_ok⟩ := hyes_part
      let B' := B.erase vf
      have hB'_sub : ∀ a ∈ B', (bitDiff avail (forbGet forb v ||| (1 <<< v))).testBit a.val = true := by
        intro a ha
        obtain ⟨hne, haB⟩ := Finset.mem_erase.mp ha
        rw [testBit_bitDiff, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff]
        refine ⟨hBsub a haB, hBind vf hvB a haB, ?_⟩
        rw [Nat.testBit_shiftLeft]
        by_cases hle : v ≤ a.val
        · simp [hle, testBit_one_iff, show a.val - v ≠ 0 by
            intro hz; exact hne (Fin.ext (by dsimp [vf]; omega))]
        · simp [hle]
      have hB'_ind : ∀ a ∈ B', ∀ b ∈ B', (forbGet forb a.val).testBit b.val = false :=
        fun a ha b hb => hBind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hB'_cap : B'.card ≤ cap - 1 := by
        rw [Finset.card_erase_of_mem hvB]; omega
      have hrec := ihyes _ _ _ hyes_ok B' hB'_sub hB'_ind hB'_cap
      have hcard_eq : B.card = B'.card + 1 := by rw [Finset.card_erase_of_mem hvB]; have := Finset.card_pos.mpr ⟨vf, hvB⟩; omega
      have hS_eq : (B.filter fun a => S_mask.testBit a.val = true).card =
          (B'.filter fun a => S_mask.testBit a.val = true).card + (if S_mask.testBit v = true then 1 else 0) := by
        have hpart : B = insert vf B' := (Finset.insert_erase hvB).symm
        conv_lhs => rw [hpart, Finset.filter_insert]
        split_ifs with hSv
        · rw [Finset.card_insert_of_notMem (by simp [B'])]
        · simp
      rw [hcard_eq, hS_eq]
      split_ifs at hwv hrec ⊢ <;> simp only [Nat.add_mul, Nat.one_mul, add_zero] at * <;> omega
    · apply ihno _ _ _ hno_ok B _ hBind hBcap
      intro a ha
      rw [testBit_sub_pow avail v a.val hvav, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hBsub a ha, fun h => hvB (by have : a = vf := Fin.ext h; exact this ▸ ha)⟩

/-! ## 6. Recursive Attachment Pinning Tree (`AttachNode` & `AttachEnum`) -/

@[inline] def withinBound (p b mn mx s rest constant scale : ℕ) : Bool :=
  decide ((mn - s) * rest + constant ≤ scale * (p * mn + b)) &&
  decide ((mx - s) * rest + constant ≤ scale * (p * mx + b))

@[inline] def withinWtBound (p b mn mx s w sum need den num : ℕ) : Bool :=
  decide ((mn - s) * w + sum * den ≤ den * (p * mn + b) + need * num) &&
  decide ((mx - s) * w + sum * den ≤ den * (p * mx + b) + need * num)

lemma affine_interval_le {mn mx u s a c rhs_slope rhs_const : ℕ}
    (hmn : s ≤ mn) (hlo : mn ≤ u) (hhi : u ≤ mx)
    (h1 : (mn - s) * a + c ≤ rhs_slope * mn + rhs_const)
    (h2 : (mx - s) * a + c ≤ rhs_slope * mx + rhs_const) :
    (u - s) * a + c ≤ rhs_slope * u + rhs_const := by
  -- Work in `ℤ` so `nlinarith` handles the convex combination `(mx - u) * h1 + (u - mn) * h2` cleanly!
  have h1z : ((mn : ℤ) - s) * a + c ≤ rhs_slope * mn + rhs_const := by
    rw [← Int.ofNat_sub hmn]; exact_mod_cast h1
  have h2z : ((mx : ℤ) - s) * a + c ≤ rhs_slope * mx + rhs_const := by
    rw [← Int.ofNat_sub (by omega : s ≤ mx)]; exact_mod_cast h2
  by_cases heq : mn = mx
  · have : u = mn := by omega
    subst this; exact h1
  · have hpos : (0 : ℤ) < (mx : ℤ) - mn := by omega
    have hl : (0 : ℤ) ≤ (mx : ℤ) - u := by omega
    have hr : (0 : ℤ) ≤ (u : ℤ) - mn := by omega
    have hcomb : ((mx : ℤ) - u) * (((mn : ℤ) - s) * a + c) + ((u : ℤ) - mn) * (((mx : ℤ) - s) * a + c) ≤
        ((mx : ℤ) - u) * (rhs_slope * mn + rhs_const) + ((u : ℤ) - mn) * (rhs_slope * mx + rhs_const) :=
      add_le_add (mul_le_mul_of_nonneg_left h1z hl) (mul_le_mul_of_nonneg_left h2z hr)
    have hmul : ((mx : ℤ) - mn) * (((u : ℤ) - s) * a + c) ≤
        ((mx : ℤ) - mn) * (rhs_slope * u + rhs_const) := by linarith
    have hfin : ((u : ℤ) - s) * a + c ≤ rhs_slope * u + rhs_const :=
      le_of_mul_le_mul_left hmul hpos
    rw [← Int.ofNat_sub (by omega : s ≤ u)] at hfin
    exact_mod_cast hfin

/-- Compute `∑_{i ∈ S_mask} (inc[i] + pinnedDeg pinned i)` where `inc[i] = (ℓ - 3) - popCount ℓ (badChords.get i)`. -/
def pinnedDegAt (pinned : List ℕ) (i : ℕ) : ℕ :=
  pinned.foldl (fun acc m => if m.testBit i then acc + 1 else acc) 0

def sumNonRemDegAux (ℓ S_mask : ℕ) (badChords : Trie) (pinned : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let add := if S_mask.testBit i then ((ℓ - 3) - popCount ℓ (forbGet badChords i)) + pinnedDegAt pinned i else 0
    sumNonRemDegAux ℓ S_mask badChords pinned i (acc + add)

def sumNonRemDeg (ℓ S_mask : ℕ) (badChords : Trie) (pinned : List ℕ) : ℕ :=
  sumNonRemDegAux ℓ S_mask badChords pinned ℓ 0

mutual
  inductive AttachNode where
    | leafUnw (top : ℕ) (forbLit : Option Trie) (pairWits : List (ℕ × ℕ × ℕ)) (capCert : MaskCapCert)
    | leafWt (S_mask den num w need : ℕ) (forbLit badChLit : Option Trie)
        (pairWits chordWits : List (ℕ × ℕ × ℕ)) (capCert : MaskCapCert)
    | branch (forbLit : Option Trie) (pairWits : List (ℕ × ℕ × ℕ)) (enumTree : AttachEnum)

  inductive AttachEnum where
    | done (top : ℕ) (capCert : MaskCapCert)
    | skipNonCanon (refl : Bool) (t : ℕ)
    | skipTie
    | pin (child : AttachNode)
    | split (v : ℕ) (yes no : AttachEnum)
end

@[inline] def matchForb (opt : Option Trie) (computed : Trie) : Option Trie :=
  match opt with
  | none => some computed
  | some lit => if computed.beq lit then some lit else none

private lemma matchForb_eq {opt : Option Trie} {computed res : Trie}
    (h : matchForb opt computed = some res) : res = computed := by
  cases opt with
  | none => simp only [matchForb, Option.some.injEq] at h; exact h.symm
  | some lit =>
    simp only [matchForb] at h
    split_ifs at h with hbeq
    simp only [Option.some.injEq] at h; rw [← h, Trie.beq_eq hbeq]

mutual
  def checkAttachNode (k m p b mn mx : ℕ) (forb : Trie)
      (pinned : List ℕ) (sum cap : ℕ) : AttachNode → Bool
    | .leafUnw top forbLit pairWits capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      withinBound p b mn mx s top sum 1 &&
      match checkPairWits k ℓ pinned forb pairWits with
      | none => false
      | some forb' =>
        match matchForb forbLit forb' with
        | none => false
        | some fl => checkMaskCap ℓ fl 0 1 0 ((1 <<< ℓ) - 1) cap top capCert
    | .leafWt S_mask den num w need forbLit badChLit pairWits chordWits capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      let badCh0 := if m == 1 then analyticChordsTrieM1 ℓ pinned else Trie.zero 6
      decide (0 < den) &&
      withinWtBound p b mn mx s w sum need den num &&
      match checkPairWits k ℓ pinned forb pairWits, checkChordWits k ℓ pinned badCh0 chordWits with
      | some forb', some badCh' =>
        match matchForb forbLit forb', matchForb badChLit badCh' with
        | some fl, some bcl =>
          decide (need + sumNonRemDeg ℓ S_mask bcl pinned ≤ popCount ℓ S_mask * (k - 1)) &&
          checkMaskCap ℓ fl S_mask den num ((1 <<< ℓ) - 1) cap w capCert
        | _, _ => false
      | _, _ => false
    | .branch forbLit pairWits enumTree =>
      let ℓ := 2 * k + 1 + 2 * m
      decide (pinned.length < mn) &&
      match checkPairWits k ℓ pinned forb pairWits with
      | none => false
      | some forb' =>
        match matchForb forbLit forb' with
        | none => false
        | some fl =>
          checkAttachEnum k m p b mn mx fl pinned sum cap 0 0 ((1 <<< ℓ) - 1) enumTree

  def checkAttachEnum (k m p b mn mx : ℕ) (forb : Trie)
      (pinned : List ℕ) (sum cap chosen cpop avail : ℕ) : AttachEnum → Bool
    | .done top capCert =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      withinBound p b mn mx s top sum 1 &&
      decide (cpop ≤ top) &&
      checkMaskCap ℓ forb 0 1 0 avail (cap - cpop) (top - cpop) capCert
    | .skipNonCanon refl t =>
      let ℓ := 2 * k + 1 + 2 * m
      let sup := chosen ||| avail
      let base := if refl then revMask ℓ sup else sup
      (pinned.length == 0) && decide (t < ℓ) && decide (rotLeftFast ℓ base t < chosen)
    | .skipTie =>
      let ℓ := 2 * k + 1 + 2 * m
      let s := pinned.length
      decide (2 ≤ s) && (avail == 0) &&
      let prev := pinned.getD (s - 1) 0
      (cpop == popCount ℓ prev) && decide (chosen < prev)
    | .pin child =>
      let ℓ := 2 * k + 1 + 2 * m
      let forb1 := if m == 1 then analyticPairsTrieM1 ℓ chosen forb else forb
      (avail == 0) && decide (cpop ≤ cap) &&
      checkAttachNode k m p b mn mx forb1 (pinned ++ [chosen]) (sum + cpop) cpop child
    | .split v yes no =>
      let ℓ := 2 * k + 1 + 2 * m
      decide (v < ℓ) && avail.testBit v &&
      checkAttachEnum k m p b mn mx forb pinned sum cap chosen cpop (avail - (1 <<< v)) no &&
      if cpop == cap then true
      else
        checkAttachEnum k m p b mn mx forb pinned sum cap
          (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb v ||| (1 <<< v))) yes
end

/-! ## 7. Master Soundness Proof (`attach_cert_sound`) -/

private lemma pinnedDegAt_eq_card {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} {f : Fin ℓ → V} {pinned : List ℕ} {w : Fin pinned.length → V}
    (hw_iff : ∀ (e : Fin pinned.length) (a : Fin ℓ),
      (pinned.getD e.val 0).testBit a.val = true ↔ G.Adj (w e) (f a))
    (i : Fin ℓ) :
    pinnedDegAt pinned i.val = (Finset.univ.filter fun e : Fin pinned.length => G.Adj (w e) (f i)).card := by
  have h1 : ∀ (L : List ℕ) acc,
      L.foldl (fun a m => if m.testBit i.val then a + 1 else a) acc =
      acc + (List.finRange L.length).countP (fun e => (L.getD e.val 0).testBit i.val) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have hfr : (List.finRange (xs.length + 1)).countP (fun e => ((x :: xs).getD e.val 0).testBit i.val) =
          (if x.testBit i.val then 1 else 0) +
          (List.finRange xs.length).countP (fun e => (xs.getD e.val 0).testBit i.val) := by
        rw [List.finRange_succ, List.countP_cons, List.countP_map]
        simp only [Fin.val_zero, List.getD_cons_zero, Function.comp_def, Fin.val_succ, List.getD_cons_succ]
        split_ifs <;> omega
      simp only [List.length_cons]
      rw [hfr]
      by_cases hx : x.testBit i.val = true
      · simp [hx]; omega
      · simp [hx]
  unfold pinnedDegAt
  rw [h1 pinned 0, Nat.zero_add]
  have hcard : (List.finRange pinned.length).countP (fun e => (pinned.getD e.val 0).testBit i.val) =
      (Finset.univ.filter fun e : Fin pinned.length => (pinned.getD e.val 0).testBit i.val = true).card := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange pinned.length).filter fun e => (pinned.getD e.val 0).testBit i.val).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext e; simp
  rw [hcard]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hw_iff e i

private lemma sumNonRemDeg_eq {ℓ S_mask : ℕ} {badChords : Trie} {pinned : List ℕ} :
    sumNonRemDeg ℓ S_mask badChords pinned =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => S_mask.testBit i.val = true),
        (((ℓ - 3) - popCount ℓ (forbGet badChords i.val)) + pinnedDegAt pinned i.val) := by
  unfold sumNonRemDeg
  suffices ∀ n acc, n ≤ ℓ →
      sumNonRemDegAux ℓ S_mask badChords pinned n acc =
      acc + ∑ i ∈ (Finset.range n).filter (fun j => S_mask.testBit j = true),
        (((ℓ - 3) - popCount ℓ (forbGet badChords i)) + pinnedDegAt pinned i) by
    rw [this ℓ 0 le_rfl, Nat.zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro i hi; exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    · intro _ _; rfl
  intro n
  induction n with
  | zero => intro acc _; simp [sumNonRemDegAux]
  | succ n ih =>
    intro acc hn
    rw [sumNonRemDegAux, ih _ (by omega), Finset.range_add_one, Finset.filter_insert]
    split_ifs with hSn
    · rw [Finset.sum_insert (by simp)]; omega
    · omega

/-- Core degree-deficit inequality on `S_mask`:
if `need + sumNonRemDeg ℓ S_mask badChords pinned ≤ popCount ℓ S_mask * (k - 1)`, then
`need ≤ ∑ z ∈ U_rem, #{i ∈ S_mask : G.Adj z (f i)}`. -/
private lemma weighted_need_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U_rem : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (_hf_mem : ∀ i, f i ∈ S)
    (_hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hdeg : ∀ i, k + 1 ≤ deg G S (f i))
    {pinned : List ℕ} {w : Fin pinned.length → V}
    (hw_inj : Function.Injective w) (_hw_mem : ∀ e, w e ∈ S)
    (_hw_disj_f : ∀ e i, w e ≠ f i)
    (hw_iff : ∀ (e : Fin pinned.length) (a : Fin (2 * k + 1 + 2 * m)),
      (pinned.getD e.val 0).testBit a.val = true ↔ G.Adj (w e) (f a))
    (hpart : S = Finset.univ.image f ∪ Finset.univ.image w ∪ U_rem)
    (hdisj_fw : Disjoint (Finset.univ.image f) (Finset.univ.image w))
    (hdisj_fU : Disjoint (Finset.univ.image f) U_rem)
    (hdisj_wU : Disjoint (Finset.univ.image w) U_rem)
    {badChords : Trie} (hch : ChordForbSound G f badChords)
    {S_mask need : ℕ}
    (hneed : need + sumNonRemDeg (2 * k + 1 + 2 * m) S_mask badChords pinned ≤
      popCount (2 * k + 1 + 2 * m) S_mask * (k - 1)) :
    need ≤ ∑ z ∈ U_rem, (Finset.univ.filter fun i : Fin (2 * k + 1 + 2 * m) =>
      S_mask.testBit i.val = true ∧ G.Adj z (f i)).card := by
  let ℓ := 2 * k + 1 + 2 * m
  let Sset : Finset (Fin ℓ) := Finset.univ.filter fun i => S_mask.testBit i.val = true
  -- First, for each `i : Fin ℓ`, bound `deg G (univ.image f) (f i) ≤ 2 + ((ℓ - 3) - popCount ℓ (badChords.get i))`
  have hcyc_deg : ∀ i : Fin ℓ,
      deg G (Finset.univ.image f) (f i) ≤ 2 + ((ℓ - 3) - popCount ℓ (forbGet badChords i.val)) := by
    intro i
    have himg : deg G (Finset.univ.image f) (f i) =
        (Finset.univ.filter fun j : Fin ℓ => G.Adj (f i) (f j)).card := by
      unfold deg; rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
    rw [himg]
    let adjSet := Finset.univ.filter fun j : Fin ℓ => G.Adj (f i) (f j)
    let badSet := Finset.univ.filter fun j : Fin ℓ => (forbGet badChords i.val).testBit j.val = true
    have hdisj : Disjoint adjSet (insert i badSet) := by
      rw [Finset.disjoint_right]; intro j hj hja
      have hadj := (Finset.mem_filter.mp hja).2
      rcases Finset.mem_insert.mp hj with rfl | hjb
      · exact G.loopless.irrefl _ hadj
      · exact (hch.2 i j (Finset.mem_filter.mp hjb).2).1 hadj
    have hi_not_bad : i ∉ badSet := fun h => (hch.2 i i (Finset.mem_filter.mp h).2).2.1 rfl
    have hle : (adjSet ∪ insert i badSet).card ≤ ℓ := by
      simpa using Finset.card_le_univ (adjSet ∪ insert i badSet)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hi_not_bad, ← popCount_eq_card] at hle
    -- Also note `badSet` has size ≤ ℓ - 3 since `i, step i, prev i ∉ badSet`!
    let prev_i : Fin ℓ := ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩
    have hstep_prev : step prev_i = i := by
      apply Fin.ext; change ((i.val + ℓ - 1) % ℓ + 1) % ℓ = i.val
      rw [Nat.mod_add_mod, show i.val + ℓ - 1 + 1 = i.val + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hbad_sub : badSet ⊆ Finset.univ \ {i, step i, prev_i} := by
      intro j hj
      have hc := hch.2 i j (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      refine ⟨hc.2.1.symm, hc.2.2.1.symm, ?_⟩
      intro heq; subst heq; exact hc.2.2.2 hstep_prev
    have h3 : ({i, step i, prev_i} : Finset (Fin ℓ)).card = 3 := by
      have hne1 : i ≠ step i := fun h => by
        have hval := congrArg Fin.val h; change i.val = (i.val + 1) % ℓ at hval
        have hi := i.isLt; by_cases h1 : i.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt h1] at hval; omega
        · rw [show i.val + 1 = ℓ by omega, Nat.mod_self] at hval; omega
      have hne2 : i ≠ prev_i := fun h => hne1 (by rw [h, hstep_prev, ← h])
      have hne3 : step i ≠ prev_i := fun h => by
        have hval := congrArg Fin.val h; change (i.val + 1) % ℓ = (i.val + ℓ - 1) % ℓ at hval
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0] at hval; simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < ℓ),
            Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)] at hval; omega
        · by_cases hl : i.val + 1 = ℓ
          · rw [hl, Nat.mod_self] at hval
            rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega), show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    have hbad_le : popCount ℓ (forbGet badChords i.val) ≤ ℓ - 3 := by
      rw [popCount_eq_card]
      have := Finset.card_le_card hbad_sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3] at this
      exact this
    have hcard_le : adjSet.card + (1 + popCount ℓ (forbGet badChords i.val)) ≤ ℓ := by omega
    change adjSet.card ≤ _
    omega
  -- Second, for each `i : Fin ℓ`, split `deg G S (f i) = deg(C) + deg(w) + deg(U_rem)`.
  have hdeg_split : ∀ i : Fin ℓ,
      k - 1 ≤ ((ℓ - 3) - popCount ℓ (forbGet badChords i.val)) + pinnedDegAt pinned i.val +
        (U_rem.filter fun z => G.Adj z (f i)).card := by
    intro i
    have hdi := hdeg i
    have hsp : deg G S (f i) = deg G (Finset.univ.image f) (f i) +
        deg G (Finset.univ.image w) (f i) + deg G U_rem (f i) := by
      unfold deg
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter (Finset.disjoint_union_left.mpr ⟨hdisj_fU, hdisj_wU⟩)),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_fw)]
    have hw_deg : deg G (Finset.univ.image w) (f i) = pinnedDegAt pinned i.val := by
      rw [pinnedDegAt_eq_card hw_iff i]
      unfold deg; rw [Finset.filter_image, Finset.card_image_of_injective _ hw_inj]
      congr 1; ext e; simp [SimpleGraph.adj_comm]
    have hU_deg : deg G U_rem (f i) = (U_rem.filter fun z => G.Adj z (f i)).card := by
      unfold deg; congr 1; ext z; simp [SimpleGraph.adj_comm]
    have hc := hcyc_deg i
    omega
  -- Sum over `i ∈ Sset` and swap sums!
  have hsum : Sset.card * (k - 1) ≤ sumNonRemDeg ℓ S_mask badChords pinned +
      ∑ i ∈ Sset, (U_rem.filter fun z => G.Adj z (f i)).card := by
    rw [sumNonRemDeg_eq, ← Finset.sum_add_distrib]
    calc Sset.card * (k - 1) = ∑ _i ∈ Sset, (k - 1) := by simp
      _ ≤ ∑ i ∈ Sset, ((((ℓ - 3) - popCount ℓ (forbGet badChords i.val)) + pinnedDegAt pinned i.val) +
            (U_rem.filter fun z => G.Adj z (f i)).card) := Finset.sum_le_sum fun i _ => hdeg_split i
  have hdouble : ∑ i ∈ Sset, (U_rem.filter fun z => G.Adj z (f i)).card =
      ∑ z ∈ U_rem, (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)).card := by
    have h1 : ∀ i : Fin ℓ, (U_rem.filter fun z => G.Adj z (f i)).card =
        ∑ z ∈ U_rem, if G.Adj z (f i) then 1 else 0 := fun i => by simp
    have h2 : ∀ z : V, (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)).card =
        ∑ i ∈ Sset, if G.Adj z (f i) then 1 else 0 := fun z => by
      simp [Sset, Finset.filter_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hdouble] at hsum
  have hS_eq : popCount ℓ S_mask = Sset.card := popCount_eq_card ℓ S_mask
  change need + sumNonRemDeg ℓ S_mask badChords pinned ≤ popCount ℓ S_mask * (k - 1) at hneed
  rw [hS_eq] at hneed
  change need ≤ ∑ z ∈ U_rem, (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)).card
  omega

/-- Mutual soundness of `checkAttachNode` and `checkAttachEnum`. -/
private theorem checkAttach_mutual_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m p b mn mx : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hℓ64 : 2 * k + 1 + 2 * m ≤ 64)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, k + 1 ≤ deg G S (f i))
    (U : Finset V) (hU : U = S \ Finset.univ.image f)
    (hU_lo : mn ≤ U.card) (hU_hi : U.card ≤ mx)
    (seq : List V) (hseq_nd : seq.Nodup) (hseq_mem : ∀ z, z ∈ seq ↔ z ∈ U)
    (hseq_ord : ∀ a b (ha : a < seq.length) (hb : b < seq.length), a < b →
      let mA := maskOfFinset (Finset.univ.filter fun i => G.Adj seq[a] (f i))
      let mB := maskOfFinset (Finset.univ.filter fun i => G.Adj seq[b] (f i))
      popCount (2 * k + 1 + 2 * m) mB ≤ popCount (2 * k + 1 + 2 * m) mA ∧
      (a ≥ 1 → popCount (2 * k + 1 + 2 * m) mB = popCount (2 * k + 1 + 2 * m) mA → mA ≤ mB))
    (hcanon0 : ∀ hpos : 0 < seq.length,
      isCanonMask (2 * k + 1 + 2 * m) (maskOfFinset (Finset.univ.filter fun i => G.Adj seq[0] (f i))) = true) :
    let ℓ := 2 * k + 1 + 2 * m
    let maskOf : V → ℕ := fun z => maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i))
    ∀ (node : AttachNode) (s : ℕ) (hs : s ≤ mn) (forb : Trie),
      let pinned := (seq.take s).map maskOf
      let sum := ((seq.take s).map fun z => popCount ℓ (maskOf z)).sum
      let cap := if h0 : s = 0 then ℓ else popCount ℓ (maskOf (seq[s - 1]'(by
        have hlen : seq.length = U.card := by
          rw [← List.toFinset_card_of_nodup hseq_nd]; congr 1; ext z; simp [hseq_mem]
        omega)))
      ForbSound G f (seq.drop s).toFinset forb →
      checkAttachNode k m p b mn mx forb pinned sum cap node = true →
      crossEdges G U (Finset.univ.image f) ≤ p * U.card + b := by
  intro ℓ maskOf
  have hseq_len : seq.length = U.card := by
    rw [← List.toFinset_card_of_nodup hseq_nd]; congr 1; ext z; simp [hseq_mem]
  have hU_sub : U ⊆ S := hU ▸ Finset.sdiff_subset
  have hU_disj_f : ∀ z ∈ U, z ∉ Finset.univ.image f := fun z hz => (Finset.mem_sdiff.mp (hU ▸ hz)).2
  -- Helper: total cross-edges = sum of `popCount ℓ (maskOf z)` over `z ∈ seq`
  have hcross_eq : ∀ s ≤ mn,
      crossEdges G U (Finset.univ.image f) =
      ((seq.take s).map fun z => popCount ℓ (maskOf z)).sum +
      ∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card := by
    intro s hs
    have hdeg_z : ∀ z : V, deg G (Finset.univ.image f) z =
        (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card := by
      intro z; unfold deg; rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
    have hcross_sum : crossEdges G U (Finset.univ.image f) =
        ∑ z ∈ U, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card := by
      have hbi : ((U ×ˢ Finset.univ.image f).filter fun p => G.Adj p.1 p.2) =
          U.biUnion (fun z => ((Finset.univ.image f).filter (G.Adj z)).map
            ⟨fun v => (z, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨z, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hz, hv⟩, ha⟩; exact ⟨z, hz, v, ⟨hv, ha⟩, rfl⟩
        · rintro ⟨z', hz', v', ⟨hv', ha⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨hz', hv'⟩, ha⟩
      unfold crossEdges; rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ => by rw [Finset.card_map]; exact hdeg_z z
      · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hcross_sum]
    have hpart : U = (seq.take s).toFinset ∪ (seq.drop s).toFinset := by
      ext z; rw [← hseq_mem, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
                 ← List.mem_append, List.take_append_drop]
    have hdisj : Disjoint (seq.take s).toFinset (seq.drop s).toFinset := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rw [List.mem_toFinset] at h1 h2
      have hnd := hseq_nd; rw [← List.take_append_drop s seq, List.nodup_append] at hnd
      exact hnd.2.2 z h1 z h2 rfl
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    have hnd_take : (seq.take s).Nodup := hseq_nd.take
    refine (Finset.sum_congr rfl fun z _ => (popCount_maskOfFinset _).symm).trans ?_
    rw [List.sum_toFinset _ hnd_take]
  -- Helper: properties of `w : Fin s → V` = `seq[e]` and `U_rem = (seq.drop s).toFinset`
  have hpin_setup : ∀ s (hs : s ≤ mn),
      let pinned := (seq.take s).map maskOf
      let U_rem := (seq.drop s).toFinset
      ∃ (w : Fin pinned.length → V),
        Function.Injective w ∧ (∀ e, w e ∈ S) ∧ (∀ e i, w e ≠ f i) ∧
        (∀ (e : Fin pinned.length) (a : Fin ℓ), (pinned.getD e.val 0).testBit a.val = true ↔ G.Adj (w e) (f a)) ∧
        U_rem ⊆ S ∧ (∀ z ∈ U_rem, z ∉ Finset.univ.image f) ∧ (∀ z ∈ U_rem, ∀ e, z ≠ w e) ∧
        S = Finset.univ.image f ∪ Finset.univ.image w ∪ U_rem ∧
        Disjoint (Finset.univ.image f) (Finset.univ.image w) ∧
        Disjoint (Finset.univ.image f) U_rem ∧
        Disjoint (Finset.univ.image w) U_rem ∧
        U_rem.card = U.card - s ∧
        (∀ z ∈ U_rem, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤
          if h0 : s = 0 then ℓ else popCount ℓ (maskOf (seq[s - 1]'(by omega)))) := by
    intro s hs pinned U_rem
    have hplen : pinned.length = s := by simp [pinned]; omega
    let w : Fin pinned.length → V := fun e => seq[e.val]'(by omega)
    have hw_inj : Function.Injective w := by
      intro e₁ e₂ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hseq_nd).mp heq)
    have hw_mem_U : ∀ e, w e ∈ U := fun e => (hseq_mem _).mp (List.getElem_mem _)
    have hw_mem : ∀ e, w e ∈ S := fun e => hU_sub (hw_mem_U e)
    have hw_disj_f : ∀ e i, w e ≠ f i := fun e i heq =>
      hU_disj_f (w e) (hw_mem_U e) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    have hw_iff : ∀ (e : Fin pinned.length) (a : Fin ℓ),
        (pinned.getD e.val 0).testBit a.val = true ↔ G.Adj (w e) (f a) := by
      intro e a
      have he_lt : e.val < pinned.length := e.isLt
      rw [List.getD_eq_getElem _ _ he_lt]
      simp only [pinned, List.getElem_map, List.getElem_take, maskOf, testBit_maskOfFinset,
                 decide_eq_true_eq, a.isLt, exists_true_left, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hUrem_sub_U : U_rem ⊆ U := fun z hz => (hseq_mem z).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hz))
    have hUrem_sub : U_rem ⊆ S := hUrem_sub_U.trans hU_sub
    have hUrem_disj_f : ∀ z ∈ U_rem, z ∉ Finset.univ.image f := fun z hz => hU_disj_f z (hUrem_sub_U hz)
    have hUrem_disj_w : ∀ z ∈ U_rem, ∀ e, z ≠ w e := by
      intro z hz e heq
      have hnd := hseq_nd; rw [← List.take_append_drop s seq, List.nodup_append] at hnd
      have h1 : w e ∈ seq.take s := by
        refine List.mem_iff_getElem.mpr ⟨e.val, by simp; omega, ?_⟩
        simp [w]
      exact hnd.2.2 (w e) h1 z (List.mem_toFinset.mp hz) heq.symm
    have hw_img : Finset.univ.image w = (seq.take s).toFinset := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, w]
      constructor
      · rintro ⟨e, rfl⟩; refine List.mem_iff_getElem.mpr ⟨e.val, by simp; omega, by simp⟩
      · intro hz; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
        simp only [List.length_take, Nat.min_eq_left (by omega : s ≤ seq.length)] at hidx
        exact ⟨⟨idx, by omega⟩, by simp⟩
    have hS_part : S = Finset.univ.image f ∪ Finset.univ.image w ∪ U_rem := by
      rw [Finset.union_assoc, hw_img]
      have hUpart : (seq.take s).toFinset ∪ U_rem = U := by
        ext z; rw [← hseq_mem, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
                   ← List.mem_append, List.take_append_drop]
      rw [hUpart, hU, Finset.union_sdiff_of_subset (Finset.image_subset_iff.mpr fun i _ => hf_mem i)]
    have hd_fw : Disjoint (Finset.univ.image f) (Finset.univ.image w) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h2
      exact hw_disj_f e i heq
    have hd_fU : Disjoint (Finset.univ.image f) U_rem := by
      rw [Finset.disjoint_right]; exact hUrem_disj_f
    have hd_wU : Disjoint (Finset.univ.image w) U_rem := by
      rw [Finset.disjoint_right]; intro z hz h2
      obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h2; exact hUrem_disj_w z hz e heq.symm
    have hUrem_card : U_rem.card = U.card - s := by
      rw [List.toFinset_card_of_nodup hseq_nd.drop, List.length_drop, hseq_len]
    have hUrem_cap : ∀ z ∈ U_rem, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤
        if h0 : s = 0 then ℓ else popCount ℓ (maskOf (seq[s - 1]'(by omega))) := by
      intro z hz
      split_ifs with h0
      · simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i))
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
        rw [List.length_drop] at hj
        have hord := (hseq_ord (s - 1) (s + j) (by omega) (by omega) (by omega)).1
        rw [List.getElem_drop, ← popCount_maskOfFinset]
        exact hord
    exact ⟨w, hw_inj, hw_mem, hw_disj_f, hw_iff, hUrem_sub, hUrem_disj_f, hUrem_disj_w,
           hS_part, hd_fw, hd_fU, hd_wU, hUrem_card, hUrem_cap⟩
  -- Prove the mutual induction on `AttachNode` / `AttachEnum`!
  refine AttachNode.rec (motive_1 := fun node => ∀ (s : ℕ) (hs : s ≤ mn) (forb : Trie),
      let pinned := (seq.take s).map maskOf
      let sum := ((seq.take s).map fun z => popCount ℓ (maskOf z)).sum
      let cap := if h0 : s = 0 then ℓ else popCount ℓ (maskOf (seq[s - 1]'(by omega)))
      ForbSound G f (seq.drop s).toFinset forb →
      checkAttachNode k m p b mn mx forb pinned sum cap node = true →
      crossEdges G U (Finset.univ.image f) ≤ p * U.card + b)
    (motive_2 := fun en => ∀ (s : ℕ) (hs : s < mn) (forb : Trie),
      let pinned := (seq.take s).map maskOf
      let sum := ((seq.take s).map fun z => popCount ℓ (maskOf z)).sum
      let cap := if h0 : s = 0 then ℓ else popCount ℓ (maskOf (seq[s - 1]'(by omega)))
      ForbSound G f (seq.drop s).toFinset forb →
      ∀ (chosen cpop avail : ℕ),
        let mNext := maskOf (seq[s]'(by omega))
        (cpop = popCount ℓ chosen) →
        (∀ i : Fin ℓ, chosen.testBit i.val = true → mNext.testBit i.val = true) →
        (∀ i : Fin ℓ, mNext.testBit i.val = true → chosen.testBit i.val = true ∨ avail.testBit i.val = true) →
        (chosen &&& avail = 0) →
        (chosen >>> ℓ = 0) →
        (avail >>> ℓ = 0) →
        checkAttachEnum k m p b mn mx forb pinned sum cap chosen cpop avail en = true →
        crossEdges G U (Finset.univ.image f) ≤ p * U.card + b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- Case `AttachNode.leafUnw`
    intro top forbLit pairWits capCert s hs forb pinned sum cap hforb_in hok
    obtain ⟨w, hw_inj, hw_mem, hw_disj_f, hw_iff, hUrem_sub, hUrem_disj_f, hUrem_disj_w,
            _, _, _, _, hUrem_card, hUrem_cap⟩ := hpin_setup s hs
    simp only [checkAttachNode, Bool.and_eq_true] at hok
    obtain ⟨hwithin, hmatch⟩ := hok
    cases hpw : checkPairWits k ℓ pinned forb pairWits with
    | none => rw [hpw] at hmatch; dsimp only at hmatch; cases hmatch
    | some forb' =>
      rw [hpw] at hmatch; dsimp only at hmatch
      cases hmf : matchForb forbLit forb' with
      | none => rw [hmf] at hmatch; dsimp only at hmatch; cases hmatch
      | some fl =>
        rw [hmf] at hmatch; dsimp only at hmatch
        have hfl_eq : fl = forb' := matchForb_eq hmf
        have hforb : ForbSound G f (seq.drop s).toFinset fl := hfl_eq ▸
          checkPairWits_sound hk hm hℓ64 hf_inj hf_mem hf_adj hno
            hw_inj hw_mem hw_disj_f (fun e a h => (hw_iff e a).mp h) hUrem_sub hUrem_disj_f hUrem_disj_w hforb_in hpw
        have hcap_z : ∀ z ∈ (seq.drop s).toFinset,
            (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤ top := by
          intro z hz
          have hres := checkMaskCap_sound capCert ((1 <<< ℓ) - 1) cap top hmatch
            (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i))
            (fun a _ => by rw [testBit_fullMask_iff]; exact decide_eq_true a.isLt)
            (fun a ha b hb => Bool.eq_false_iff.mpr fun hbit =>
              hforb.2 z hz a b hbit ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)
            (hUrem_cap z hz)
          omega
        have hsum_rem : ∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤
            (U.card - s) * top := by
          calc ∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card
              ≤ ∑ _z ∈ (seq.drop s).toFinset, top := Finset.sum_le_sum hcap_z
            _ = (U.card - s) * top := by rw [Finset.sum_const, smul_eq_mul, hUrem_card]
        rw [hcross_eq s hs]
        have hplen : pinned.length = s := by simp [pinned]; omega
        unfold withinBound at hwithin
        simp only [hplen, Bool.and_eq_true, decide_eq_true_eq, Nat.one_mul] at hwithin
        have haff := affine_interval_le hs hU_lo hU_hi hwithin.1 hwithin.2
        omega
  · -- Case `AttachNode.leafWt`
    intro S_mask den num w_cap need forbLit badChLit pairWits chordWits capCert s hs forb pinned sum cap hforb_in hok
    obtain ⟨w, hw_inj, hw_mem, hw_disj_f, hw_iff, hUrem_sub, hUrem_disj_f, hUrem_disj_w,
            hS_part, hd_fw, hd_fU, hd_wU, hUrem_card, hUrem_cap⟩ := hpin_setup s hs
    simp only [checkAttachNode, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hden, hwithin⟩, hmatch⟩ := hok
    cases hpw : checkPairWits k ℓ pinned forb pairWits with
    | none => rw [hpw] at hmatch; dsimp only at hmatch; cases hmatch
    | some forb' =>
      cases hcw : checkChordWits k ℓ pinned (if m == 1 then analyticChordsTrieM1 ℓ pinned else Trie.zero 6) chordWits with
      | none => rw [hpw, hcw] at hmatch; dsimp only at hmatch; cases hmatch
      | some badCh' =>
        rw [hpw, hcw] at hmatch; dsimp only at hmatch
        cases hmf : matchForb forbLit forb' with
        | none => rw [hmf] at hmatch; dsimp only at hmatch; cases hmatch
        | some fl =>
          cases hmb : matchForb badChLit badCh' with
          | none => rw [hmf, hmb] at hmatch; dsimp only at hmatch; cases hmatch
          | some bcl =>
            rw [hmf, hmb] at hmatch; dsimp only at hmatch
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
            obtain ⟨hneed_ok, hcap_ok⟩ := hmatch
            have hforb : ForbSound G f (seq.drop s).toFinset fl := (matchForb_eq hmf) ▸
              checkPairWits_sound hk hm hℓ64 hf_inj hf_mem hf_adj hno
                hw_inj hw_mem hw_disj_f (fun e a h => (hw_iff e a).mp h) hUrem_sub hUrem_disj_f hUrem_disj_w hforb_in hpw
            have hch0 : ChordForbSound G f (if m == 1 then analyticChordsTrieM1 ℓ pinned else Trie.zero 6) := by
              split_ifs with hm1
              · have hm_eq : m = 1 := beq_iff_eq.mp hm1
                subst hm_eq
                have hno0 : ¬ HasCycleIn G S (2 * k + 1) := hno k le_rfl (by omega)
                have hw_hi : ∀ (e : Fin pinned.length) r, 2 * k + 3 ≤ r → (pinned.getD e.val 0).testBit r = false := by
                  intro e r hr
                  have he : e.val < pinned.length := e.isLt
                  rw [List.getD_eq_getElem _ _ he]
                  simp only [pinned, List.getElem_map, List.getElem_take, maskOf, testBit_maskOfFinset]
                  exact decide_eq_false (by rintro ⟨hlt, _⟩; omega)
                exact analyticChordsTrieM1_sound hk hℓ64 hf_inj hf_mem hf_adj hno0 hw_mem hw_disj_f hw_hi
                  (fun e a h => (hw_iff e a).mp h)
              · exact ⟨Trie.wf_zero 6, fun a b hbit => by simp [forbGet, Trie.get_zero] at hbit⟩
            have hch : ChordForbSound G f bcl := (matchForb_eq hmb) ▸
              checkChordWits_sound hk hm hℓ64 hf_inj hf_mem hf_adj hno
                hw_inj hw_mem hw_disj_f (fun e a h => (hw_iff e a).mp h) hch0 hcw
            have hneed_le := weighted_need_le hk hm hf_inj hf_mem hf_adj hdeg
              hw_inj hw_mem hw_disj_f hw_iff hS_part hd_fw hd_fU hd_wU hch hneed_ok
            have hcap_z : ∀ z ∈ (seq.drop s).toFinset,
                (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card * den +
                (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)).card * num ≤ w_cap := by
              intro z hz
              have hres := checkMaskCap_sound capCert ((1 <<< ℓ) - 1) cap w_cap hcap_ok
                (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i))
                (fun a _ => by rw [testBit_fullMask_iff]; exact decide_eq_true a.isLt)
                (fun a ha b hb => Bool.eq_false_iff.mpr fun hbit =>
                  hforb.2 z hz a b hbit ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)
                (hUrem_cap z hz)
              have hfeq : ((Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).filter
                  fun a => S_mask.testBit a.val = true) =
                  (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)) := by
                ext i; simp [and_comm]
              rwa [hfeq] at hres
            have hsum_wt : (∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card) * den +
                (∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => S_mask.testBit i.val = true ∧ G.Adj z (f i)).card) * num ≤
                (U.card - s) * w_cap := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              calc _ ≤ ∑ _z ∈ (seq.drop s).toFinset, w_cap := Finset.sum_le_sum hcap_z
                _ = (U.card - s) * w_cap := by rw [Finset.sum_const, smul_eq_mul, hUrem_card]
            have hplen : pinned.length = s := by simp [pinned]; omega
            unfold withinWtBound at hwithin
            simp only [hplen, Bool.and_eq_true, decide_eq_true_eq] at hwithin
            have h1 : (mn - s) * w_cap + sum * den ≤ (den * p) * mn + (den * b + need * num) := by
              have := hwithin.1; nlinarith
            have h2 : (mx - s) * w_cap + sum * den ≤ (den * p) * mx + (den * b + need * num) := by
              have := hwithin.2; nlinarith
            have haff := affine_interval_le hs hU_lo hU_hi h1 h2
            rw [hcross_eq s hs]
            have hmul_le : (sum + ∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card) * den ≤
                (p * U.card + b) * den := by
              have hnm := Nat.mul_le_mul_right num hneed_le
              nlinarith
            exact Nat.le_of_mul_le_mul_right hmul_le hden
  · -- Case `AttachNode.branch`
    intro forbLit pairWits enumTree ihEnum s hs forb pinned sum cap hforb_in hok
    obtain ⟨w, hw_inj, hw_mem, hw_disj_f, hw_iff, hUrem_sub, hUrem_disj_f, hUrem_disj_w,
            _, _, _, _, _, _⟩ := hpin_setup s hs
    simp only [checkAttachNode, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hs_lt, hmatch⟩ := hok
    have hplen : pinned.length = s := by simp [pinned]; omega
    rw [hplen] at hs_lt
    cases hpw : checkPairWits k ℓ pinned forb pairWits with
    | none => rw [hpw] at hmatch; dsimp only at hmatch; cases hmatch
    | some forb' =>
      rw [hpw] at hmatch; dsimp only at hmatch
      cases hmf : matchForb forbLit forb' with
      | none => rw [hmf] at hmatch; dsimp only at hmatch; cases hmatch
      | some fl =>
        rw [hmf] at hmatch; dsimp only at hmatch
        have hforb : ForbSound G f (seq.drop s).toFinset fl := (matchForb_eq hmf) ▸
          checkPairWits_sound hk hm hℓ64 hf_inj hf_mem hf_adj hno
            hw_inj hw_mem hw_disj_f (fun e a h => (hw_iff e a).mp h) hUrem_sub hUrem_disj_f hUrem_disj_w hforb_in hpw
        refine ihEnum s hs_lt fl hforb 0 0 ((1 <<< ℓ) - 1) ?_ ?_ ?_ ?_ ?_ ?_ hmatch
        · rw [popCount_eq_card]; simp
        · intro i hi; simp at hi
        · intro i _; right; rw [testBit_fullMask_iff]; exact decide_eq_true i.isLt
        · simp
        · simp
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_shiftRight, testBit_fullMask_iff, Nat.zero_testBit]
          exact decide_eq_false (by omega)
  · -- Case `AttachEnum.done`
    intro top capCert s hs forb pinned sum cap hforb chosen cpop avail mNext hcpop hch_sub hcov hdisj _ _ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hUrem_card, hUrem_cap⟩ := hpin_setup s hs.le
    simp only [checkAttachEnum, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hwithin, hcpop_le⟩, hcap_ok⟩ := hok
    rw [hcpop] at hcpop_le hcap_ok
    let z0 := seq[s]'(by omega)
    have hz0_rem : z0 ∈ (seq.drop s).toFinset := by
      rw [List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, by simp [z0]⟩
    -- Bound `popCount ℓ (maskOf z0) ≤ top` using `capCert` on `B_rem = maskOf z0 \ chosen ⊆ avail`!
    let A_z0 : Finset (Fin ℓ) := Finset.univ.filter fun i => G.Adj z0 (f i)
    let C_set : Finset (Fin ℓ) := Finset.univ.filter fun i => chosen.testBit i.val = true
    let B_rem : Finset (Fin ℓ) := A_z0 \ C_set
    have hC_sub : C_set ⊆ A_z0 := by
      intro i hi
      have h1 := hch_sub i (Finset.mem_filter.mp hi).2
      rw [testBit_maskOfFinset] at h1
      simp only [decide_eq_true_eq, i.isLt, exists_true_left] at h1
      exact h1
    have hBrem_sub : ∀ a ∈ B_rem, avail.testBit a.val = true := by
      intro a ha
      obtain ⟨haA, haC⟩ := Finset.mem_sdiff.mp ha
      have hm : (maskOf z0).testBit a.val = true := by
        rw [testBit_maskOfFinset]; exact decide_eq_true ⟨a.isLt, haA⟩
      rcases hcov a hm with hc | hav
      · exact (haC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)).elim
      · exact hav
    have hBrem_ind : ∀ a ∈ B_rem, ∀ b ∈ B_rem, (forbGet forb a.val).testBit b.val = false := by
      intro a ha b hb
      apply Bool.eq_false_iff.mpr; intro hbit
      exact hforb.2 z0 hz0_rem a b hbit
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2,
         (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2⟩
    have hcard_split : A_z0.card = C_set.card + B_rem.card := by
      have := Finset.card_sdiff_add_card_eq_card hC_sub
      change B_rem.card + C_set.card = A_z0.card at this
      omega
    have hC_card : C_set.card = popCount ℓ chosen := (popCount_eq_card ℓ chosen).symm
    have hcap_z0 : A_z0.card ≤ cap := hUrem_cap z0 hz0_rem
    have hBrem_cap : B_rem.card ≤ cap - popCount ℓ chosen := by omega
    change popCount ℓ chosen ≤ top at hcpop_le
    change checkMaskCap ℓ forb 0 1 0 avail (cap - popCount ℓ chosen) (top - popCount ℓ chosen) capCert = true at hcap_ok
    have hBrem_le := checkMaskCap_sound capCert avail _ _ hcap_ok B_rem hBrem_sub hBrem_ind hBrem_cap
    have hAz0_le : A_z0.card ≤ top := by omega
    -- Since `seq` is degree-descending, EVERY `z ∈ (seq.drop s).toFinset` has `deg_C(z) ≤ A_z0.card ≤ top`!
    have hall_le : ∀ z ∈ (seq.drop s).toFinset,
        (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤ top := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
      rw [List.length_drop] at hj
      rw [List.getElem_drop]
      by_cases hj0 : j = 0
      · subst hj0; simpa [z0, A_z0] using hAz0_le
      · have hord := (hseq_ord s (s + j) (by omega) (by omega) (by omega)).1
        rw [popCount_maskOfFinset, popCount_maskOfFinset] at hord
        exact hord.trans hAz0_le
    have hsum_rem : ∑ z ∈ (seq.drop s).toFinset, (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f i)).card ≤
        (U.card - s) * top := by
      calc _ ≤ ∑ _z ∈ (seq.drop s).toFinset, top := Finset.sum_le_sum hall_le
        _ = (U.card - s) * top := by rw [Finset.sum_const, smul_eq_mul, hUrem_card]
    rw [hcross_eq s hs.le]
    have hplen : pinned.length = s := by simp [pinned]; omega
    unfold withinBound at hwithin
    simp only [hplen, Bool.and_eq_true, decide_eq_true_eq, Nat.one_mul] at hwithin
    have haff := affine_interval_le hs.le hU_lo hU_hi hwithin.1 hwithin.2
    omega
  · -- Case `AttachEnum.skipNonCanon`: O(1) early dihedral pruning on ANY `(chosen, avail)`!
    intro refl t s hs _ pinned sum cap _ chosen cpop avail mNext _ hch_sub hcov _ hch_hi hav_hi hok
    simp only [checkAttachEnum, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨hs0, htℓ⟩, hlt⟩ := hok
    have hplen : pinned.length = s := by simp [pinned]; omega
    rw [hplen] at hs0; subst hs0
    have hch_le : chosen ≤ mNext := by
      apply le_of_testBit_imp; intro j hj
      by_cases hjl : j < ℓ
      · exact hch_sub ⟨j, hjl⟩ hj
      · have h0 : chosen.testBit j = false := by
          have := congrArg (fun x => x.testBit (j - ℓ)) hch_hi
          rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega), Nat.zero_testBit] at this
        rw [h0] at hj; cases hj
    have hm_hi : ∀ j, ℓ ≤ j → mNext.testBit j = false := by
      intro j hj; dsimp only [mNext, maskOf]; rw [testBit_maskOfFinset]; simp [show ¬ j < ℓ by omega]
    have hsup_hi : ∀ j, ℓ ≤ j → (chosen ||| avail).testBit j = false := by
      intro j hj
      rw [Nat.testBit_or]
      have h1 : chosen.testBit j = false := by
        have := congrArg (fun x => x.testBit (j - ℓ)) hch_hi
        rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega), Nat.zero_testBit] at this
      have h2 : avail.testBit j = false := by
        have := congrArg (fun x => x.testBit (j - ℓ)) hav_hi
        rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega), Nat.zero_testBit] at this
      rw [h1, h2]; rfl
    have hm_sub_sup : ∀ j < ℓ, mNext.testBit j = true → (chosen ||| avail).testBit j = true := by
      intro j hj hm
      rw [Nat.testBit_or, Bool.or_eq_true]
      exact hcov ⟨j, hj⟩ hm
    have hcan := hcanon0 (by omega)
    unfold isCanonMask at hcan
    rw [Bool.and_eq_true] at hcan
    have hge : mNext ≤ rotLeftFast ℓ (if refl then revMask ℓ (chosen ||| avail) else chosen ||| avail) t := by
      cases refl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : mNext ≤ rotLeft ℓ mNext t := checkRotGe_le ℓ mNext hcan.1 t htℓ
        rw [← rotLeftFast_eq_rotLeft htℓ hm_hi] at h1
        exact h1.trans (rotLeftFast_mono htℓ hm_hi hsup_hi hm_sub_sup)
      · simp only [↓reduceIte]
        have h1 : mNext ≤ rotLeft ℓ (revMask ℓ mNext) t := checkRotGe_le ℓ (revMask ℓ mNext) hcan.2 t htℓ
        rw [← rotLeftFast_eq_rotLeft htℓ (fun j hj => revMask_hi hj)] at h1
        exact h1.trans (rotLeftFast_mono htℓ (fun j hj => revMask_hi hj) (fun j hj => revMask_hi hj)
          (fun j _ h => revMask_bit_imp hm_sub_sup j h))
    change rotLeftFast ℓ (if refl then revMask ℓ (chosen ||| avail) else chosen ||| avail) t < chosen at hlt
    omega
  · -- Case `AttachEnum.skipTie`
    intro s hs _ pinned sum cap _ chosen cpop avail mNext hcpop hch_sub hcov _ hch_hi _ hok
    simp only [checkAttachEnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hs2, hav0⟩, hpop_eq, hlt⟩ := hok
    rw [hcpop] at hpop_eq
    have hplen : pinned.length = s := by simp [pinned]; omega
    rw [hplen] at hs2
    subst hav0
    have heq : chosen = maskOf (seq[s]'(by omega)) := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < ℓ
      · cases hm : (maskOf (seq[s]'(by omega))).testBit j with
        | false =>
          apply Bool.eq_false_iff.mpr; intro hc
          have := hch_sub ⟨j, hj⟩ hc; rw [hm] at this; cases this
        | true =>
          rcases hcov ⟨j, hj⟩ hm with hc | ha
          · exact hc
          · simp at ha
      · have h1 : chosen.testBit j = false := by
          have := congrArg (fun x => x.testBit (j - ℓ)) hch_hi
          rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega), Nat.zero_testBit] at this
          exact this
        have h2 : (maskOf (seq[s]'(by omega))).testBit j = false := by
          rw [testBit_maskOfFinset]; simp [hj]
        rw [h1, h2]
    have hprev : pinned.getD (pinned.length - 1) 0 =
        maskOf (seq[s - 1]'(by omega)) := by
      rw [hplen, List.getD_eq_getElem _ _ (by omega)]
      simp [pinned]
    have hlt' : maskOf (seq[s]'(by omega)) < maskOf (seq[s - 1]'(by omega)) := by
      rw [heq, hprev] at hlt; exact hlt
    have hpop' : popCount (2 * k + 1 + 2 * m) (maskOf (seq[s]'(by omega))) =
        popCount (2 * k + 1 + 2 * m) (maskOf (seq[s - 1]'(by omega))) := by
      rw [heq, hprev] at hpop_eq; exact hpop_eq
    have hle := (hseq_ord (s - 1) s (by omega) (by omega) (by omega)).2 (by omega) hpop'
    change maskOf (seq[s - 1]'(by omega)) ≤ maskOf (seq[s]'(by omega)) at hle
    omega
  · -- Case `AttachEnum.pin`
    intro child ihChild s hs forb pinned sum cap hforb chosen cpop avail mNext hcpop hch_sub hcov _ hch_hi _ hok
    simp only [checkAttachEnum, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨hav0, _⟩, hchild_ok⟩ := hok
    rw [hcpop] at hchild_ok
    subst hav0
    have heq : chosen = maskOf (seq[s]'(by omega)) := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < ℓ
      · cases hm : (maskOf (seq[s]'(by omega))).testBit j with
        | false =>
          apply Bool.eq_false_iff.mpr; intro hc
          have := hch_sub ⟨j, hj⟩ hc; rw [hm] at this; cases this
        | true =>
          rcases hcov ⟨j, hj⟩ hm with hc | ha
          · exact hc
          · simp at ha
      · have h1 : chosen.testBit j = false := by
          have := congrArg (fun x => x.testBit (j - ℓ)) hch_hi
          rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega), Nat.zero_testBit] at this
          exact this
        have h2 : (maskOf (seq[s]'(by omega))).testBit j = false := by
          rw [testBit_maskOfFinset]; simp [hj]
        rw [h1, h2]
    have htake : seq.take (s + 1) = seq.take s ++ [seq[s]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hpin_eq : (seq.take (s + 1)).map maskOf = (seq.take s).map maskOf ++ [chosen] := by
      rw [htake, List.map_append, List.map_singleton, heq]
    have hsum_eq : ((seq.take (s + 1)).map fun z => popCount ℓ (maskOf z)).sum =
        ((seq.take s).map fun z => popCount ℓ (maskOf z)).sum + popCount ℓ chosen := by
      rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, heq]
    have hcap_eq : (if h0 : s + 1 = 0 then ℓ else popCount ℓ (maskOf (seq[s + 1 - 1]'(by omega)))) =
        popCount ℓ chosen := by
      simp [heq]
    have hforb_sub : ForbSound G f (seq.drop (s + 1)).toFinset forb := by
      refine ⟨hforb.1, fun z hz => hforb.2 z ?_⟩
      rw [List.mem_toFinset] at hz ⊢
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.length_drop] at hj
      refine List.mem_iff_getElem.mpr ⟨j + 1, by rw [List.length_drop]; omega, ?_⟩
      simp only [List.getElem_drop]; congr 1; omega
    have hforb1 : ForbSound G f (seq.drop (s + 1)).toFinset
        (if m = 1 then analyticPairsTrieM1 ℓ chosen forb else forb) := by
      split_ifs with hm_eq
      · subst hm_eq
        have hno0 : ¬ HasCycleIn G S (2 * k + 1) := hno k le_rfl (by omega)
        let w_new := seq[s]'(by omega)
        have hw_memU : w_new ∈ U := (hseq_mem w_new).mp (List.getElem_mem (by omega))
        have hwS : w_new ∈ S := hU_sub hw_memU
        have hwf : ∀ i, w_new ≠ f i := fun i h =>
          hU_disj_f w_new hw_memU (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
        have hA_hi : ∀ r, 2 * k + 3 ≤ r → chosen.testBit r = false := by
          intro r hr
          have := congrArg (fun x => x.testBit (r - (2 * k + 3))) hch_hi
          rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' hr, Nat.zero_testBit] at this
        have hA_adj : ∀ a : Fin (2 * k + 3), chosen.testBit a.val = true → G.Adj w_new (f a) := by
          intro a ha
          rw [heq] at ha
          rw [testBit_maskOfFinset] at ha
          simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ha.2
        have hUrem_sub : (seq.drop (s + 1)).toFinset ⊆ S := fun z hz =>
          hU_sub ((hseq_mem z).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hz)))
        have hUrem_disj_f : ∀ z ∈ (seq.drop (s + 1)).toFinset, z ∉ Finset.univ.image f := fun z hz =>
          hU_disj_f z ((hseq_mem z).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hz)))
        have hUrem_disj_w : ∀ z ∈ (seq.drop (s + 1)).toFinset, z ≠ w_new := by
          intro z hz heq'
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
          rw [List.length_drop] at hj
          rw [List.getElem_drop] at heq'
          have hinj := (List.Nodup.getElem_inj_iff hseq_nd).mp heq'
          omega
        exact analyticPairsTrieM1_sound hk hℓ64 hf_inj hf_mem hf_adj hno0 hwS hwf hA_hi hA_adj
          hUrem_sub hUrem_disj_f hUrem_disj_w hforb_sub
      · exact hforb_sub
    apply ihChild (s + 1) (by omega) _ hforb1
    rwa [hpin_eq, hsum_eq, hcap_eq]
  · -- Case `AttachEnum.split`
    intro v yes no ihYes ihNo s hs forb pinned sum cap hforb chosen cpop avail mNext hcpop hch_sub hcov hdisj hch_hi hav_hi hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hUrem_cap⟩ := hpin_setup s hs.le
    simp only [checkAttachEnum, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hvℓ, hvav⟩, hno_ok⟩, hyes_part⟩ := hok
    let vf : Fin ℓ := ⟨v, hvℓ⟩
    let z0 := seq[s]'(by omega)
    have hz0_rem : z0 ∈ (seq.drop s).toFinset := by
      rw [List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, by simp [z0]⟩
    have hv_not_ch : chosen.testBit v = false := by
      have h0 := congrArg (fun x => x.testBit v) hdisj
      rw [Nat.testBit_and, hvav, Bool.and_true, Nat.zero_testBit] at h0
      exact h0
    by_cases hvm : (maskOf z0).testBit v = true
    · have hvm_mem : vf ∈ (Finset.univ.filter fun i : Fin ℓ => G.Adj z0 (f i)) := by
        have h1 : decide (∃ hi : v < ℓ, (⟨v, hi⟩ : Fin ℓ) ∈ Finset.univ.filter fun i : Fin ℓ => G.Adj z0 (f i)) = true := by
          simpa [maskOf, testBit_maskOfFinset] using hvm
        obtain ⟨_, hm⟩ := decide_eq_true_eq.mp h1
        exact hm
      have hpop_lt : popCount ℓ chosen < cap := by
        have hcap : (Finset.univ.filter fun i : Fin ℓ => G.Adj z0 (f i)).card ≤ cap := hUrem_cap z0 hz0_rem
        rw [popCount_eq_card]
        let Cset := Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true
        let Aset := Finset.univ.filter fun i : Fin ℓ => G.Adj z0 (f i)
        have hsub : insert vf Cset ⊆ Aset := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hc
          · exact hvm_mem
          · have h1 := hch_sub i (Finset.mem_filter.mp hc).2
            rw [testBit_maskOfFinset] at h1
            simp only [decide_eq_true_eq, i.isLt, exists_true_left] at h1
            exact h1
        have hnotmem : vf ∉ Cset := by simp [Cset, vf, hv_not_ch]
        have hlt := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem] at hlt
        change Cset.card < cap
        change Aset.card ≤ cap at hcap
        omega
      have hne_cap : (cpop == cap) = false := by
        rw [hcpop]; simp [beq_eq_false_iff_ne]; omega
      rw [hne_cap] at hyes_part
      simp only [Bool.false_eq_true, ↓reduceIte] at hyes_part
      have hcpop_yes : cpop + 1 = popCount ℓ (chosen ||| (1 <<< v)) := by
        rw [hcpop, popCount_eq_card, popCount_eq_card]
        have hset : (Finset.univ.filter fun i : Fin ℓ => (chosen ||| (1 <<< v)).testBit i.val = true) =
            insert vf (Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
          constructor
          · rintro (hc | hv1)
            · exact .inr hc
            · left; apply Fin.ext
              simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff] at hv1
              dsimp [vf]; omega
          · rintro (rfl | hc)
            · right; simp [vf]
            · exact .inl hc
        rw [hset, Finset.card_insert_of_notMem (by simp [vf, hv_not_ch])]
      refine ihYes s hs forb hforb (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb v ||| (1 <<< v)))
        hcpop_yes ?_ ?_ ?_ ?_ ?_ hyes_part
      · intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with hc | hv1
        · exact hch_sub i hc
        · rw [Nat.testBit_shiftLeft] at hv1
          have hiv : i.val = v := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff] at hv1
            omega
          rw [hiv]; exact hvm
      · intro i hi
        rcases hcov i hi with hc | hav
        · left; rw [Nat.testBit_or, hc, Bool.true_or]
        · by_cases hiv : i.val = v
          · left; rw [Nat.testBit_or, hiv, Nat.testBit_shiftLeft]; simp
          · right
            rw [testBit_bitDiff, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff]
            refine ⟨hav, ?_, ?_⟩
            · apply Bool.eq_false_iff.mpr; intro hbit
              have hzv : G.Adj z0 (f vf) := (Finset.mem_filter.mp hvm_mem).2
              have hzi : G.Adj z0 (f i) := by
                rw [testBit_maskOfFinset] at hi
                simp only [decide_eq_true_eq, i.isLt, exists_true_left, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact hi
              exact hforb.2 z0 hz0_rem vf i hbit ⟨hzv, hzi⟩
            · rw [Nat.testBit_shiftLeft]
              by_cases hle : v ≤ i.val
              · simp [hle, testBit_one_iff, show i.val - v ≠ 0 by omega]
              · simp [hle]
      · apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_or, testBit_bitDiff, Nat.testBit_or, Nat.zero_testBit]
        have h0 := congrArg (fun x => x.testBit j) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit] at h0
        cases hc : chosen.testBit j <;> cases ha : avail.testBit j <;>
          cases h1 : (1 <<< v).testBit j <;> simp only [hc, ha] at h0 <;> simp at h0 ⊢
      · apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit]
        have h1 : chosen.testBit (ℓ + j) = false := by
          have := congrArg (fun x => x.testBit j) hch_hi
          rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
        rw [h1, Bool.false_or]
        simp [show v ≤ ℓ + j by omega, testBit_one_iff, show ℓ + j - v ≠ 0 by omega]
      · apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_shiftRight, testBit_bitDiff, Nat.zero_testBit]
        have h1 : avail.testBit (ℓ + j) = false := by
          have := congrArg (fun x => x.testBit j) hav_hi
          rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
        simp [h1]
    · -- `v ∉ maskOf z0` -> take `no` branch!
      have hvmf : (maskOf z0).testBit v = false := Bool.eq_false_iff.mpr hvm
      refine ihNo s hs forb hforb chosen cpop (avail - (1 <<< v)) hcpop hch_sub ?_ ?_ hch_hi ?_ hno_ok
      · intro i hi
        rcases hcov i hi with hc | hav
        · exact Or.inl hc
        · right
          rw [testBit_sub_pow avail v i.val hvav, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hav, fun hiv => ?_⟩
          rw [hiv, hvmf] at hi; cases hi
      · apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, testBit_sub_pow avail v j hvav, Nat.zero_testBit]
        have h0 := congrArg (fun x => x.testBit j) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit] at h0
        cases hc : chosen.testBit j <;> cases ha : avail.testBit j <;>
          simp only [hc, ha] at h0 <;> simp at h0 ⊢
      · apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_shiftRight, testBit_sub_pow avail v (ℓ + j) hvav, Nat.zero_testBit]
        have h1 : avail.testBit (ℓ + j) = false := by
          have := congrArg (fun x => x.testBit j) hav_hi
          rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
        simp [h1]

/-- **Master Attachment Certificate Theorem (`attach_cert_sound`):**
If `checkAttachNode k m p b mn mx (buildForb0 (2*k+1+2*m) m) [] 0 (2*k+1+2*m) cert = true`,
then for ANY odd cycle `f : Fin (2*k+1+2*m) → V` in `G[S]` avoiding odd cycles `2*k+1 .. ℓ-2`
with `∀ i, k + 1 ≤ deg G S (f i)` and `mn ≤ (S \ verts f).card ≤ mx`,
`crossEdges G (S \ verts f) (verts f) ≤ p * (S \ verts f).card + b`. -/
theorem attach_cert_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k m p b mn mx : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hℓ64 : 2 * k + 1 + 2 * m ≤ 64) (hmn_pos : 1 ≤ mn)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, k + 1 ≤ deg G S (f i))
    (hU_lo : mn ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ mx)
    (cert : AttachNode)
    (hok : checkAttachNode k m p b mn mx (buildForb0 (2 * k + 1 + 2 * m) m) [] 0 (2 * k + 1 + 2 * m) cert = true) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      p * (S \ Finset.univ.image f).card + b := by
  let ℓ := 2 * k + 1 + 2 * m
  let U := S \ Finset.univ.image f
  -- Step 1: Pick a max-cycle-degree vertex `z0 ∈ U`, and dihedral-canonicalize `f` to `f'` on `z0`!
  have hUne : U.Nonempty := Finset.card_pos.mp (by have : mn ≤ U.card := hU_lo; omega)
  obtain ⟨z0, hz0, hz0_max⟩ := Finset.exists_max_image U (fun z => deg G (Finset.univ.image f) z) hUne
  obtain ⟨f', hf'_inj, hf'_mem, hf'_adj, hf'_img, hcanon_z0⟩ :=
    exists_dihedral_canon (by omega) hf_inj hf_mem hf_adj z0
  have hdeg' : ∀ i, k + 1 ≤ deg G S (f' i) := by
    intro i
    have hm' : f' i ∈ Finset.univ.image f := hf'_img ▸ Finset.mem_image_of_mem f' (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm'
    exact hj ▸ hdeg j
  -- Step 2: Sort `U.erase z0` by `(popCount desc, mask asc)` and prepend `z0`!
  let maskOf : V → ℕ := fun z => maskOfFinset (Finset.univ.filter fun i : Fin ℓ => G.Adj z (f' i))
  let cmp : V → V → Bool := fun x y =>
    let px := popCount ℓ (maskOf x)
    let py := popCount ℓ (maskOf y)
    if px != py then decide (py < px) else decide (maskOf x ≤ maskOf y)
  let restSorted : List V := (U.erase z0).toList.mergeSort cmp
  let seq : List V := z0 :: restSorted
  have hcmp_total : ∀ x y, (cmp x y || cmp y x) = true := by
    intro x y; dsimp only [cmp]; rw [Bool.or_eq_true]
    by_cases h : popCount ℓ (maskOf x) = popCount ℓ (maskOf y)
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
    · have h1 : (popCount ℓ (maskOf x) != popCount ℓ (maskOf y)) = true := bne_iff_ne.mpr h
      have h2 : (popCount ℓ (maskOf y) != popCount ℓ (maskOf x)) = true := bne_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]; omega
  have hcmp_trans : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true := by
    intro x y z h1 h2; dsimp only [cmp] at h1 h2 ⊢
    by_cases hxy : popCount ℓ (maskOf x) = popCount ℓ (maskOf y) <;>
      by_cases hyz : popCount ℓ (maskOf y) = popCount ℓ (maskOf z)
    · simp only [hxy, hyz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
      omega
    · have hyz' : (popCount ℓ (maskOf y) != popCount ℓ (maskOf z)) = true := bne_iff_ne.mpr hyz
      simp only [hxy, hyz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
      omega
    · have hxz : (popCount ℓ (maskOf x) != popCount ℓ (maskOf z)) = true := bne_iff_ne.mpr (hyz ▸ hxy)
      simp only [hyz, hxz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
      omega
    · have hxy' : (popCount ℓ (maskOf x) != popCount ℓ (maskOf y)) = true := bne_iff_ne.mpr hxy
      have hyz' : (popCount ℓ (maskOf y) != popCount ℓ (maskOf z)) = true := bne_iff_ne.mpr hyz
      simp only [hxy', hyz', ↓reduceIte, decide_eq_true_eq] at h1 h2
      have hxz : (popCount ℓ (maskOf x) != popCount ℓ (maskOf z)) = true := bne_iff_ne.mpr (by omega)
      simp only [hxz, ↓reduceIte, decide_eq_true_eq]; omega
  have hrest_perm : restSorted.Perm (U.erase z0).toList := List.mergeSort_perm _ _
  have hrest_nd : restSorted.Nodup := hrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hrest_mem : ∀ z, z ∈ restSorted ↔ z ∈ U.erase z0 := fun z => by
    rw [hrest_perm.mem_iff, Finset.mem_toList]
  have hz0_not_rest : z0 ∉ restSorted := fun h => (Finset.notMem_erase z0 U) ((hrest_mem z0).mp h)
  have hseq_nd : seq.Nodup := List.nodup_cons.mpr ⟨hz0_not_rest, hrest_nd⟩
  have hseq_mem : ∀ z, z ∈ seq ↔ z ∈ U := by
    intro z; simp only [seq, List.mem_cons, hrest_mem, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hz⟩); exact hz0; exact hz
    · intro hz; by_cases h : z = z0; exact Or.inl h; exact Or.inr ⟨h, hz⟩
  have hrest_sorted : restSorted.Pairwise (fun x y => cmp x y = true) :=
    List.pairwise_mergeSort hcmp_trans hcmp_total _
  have hseq_ord : ∀ a b (ha : a < seq.length) (hb : b < seq.length), a < b →
      popCount ℓ (maskOf seq[b]) ≤ popCount ℓ (maskOf seq[a]) ∧
      (a ≥ 1 → popCount ℓ (maskOf seq[b]) = popCount ℓ (maskOf seq[a]) → maskOf seq[a] ≤ maskOf seq[b]) := by
    intro a b ha hb hab
    cases a with
    | zero =>
      have hzb : seq[b] ∈ U := (hseq_mem _).mp (List.getElem_mem hb)
      have hmax := hz0_max seq[b] hzb
      have hd_eq : ∀ z, deg G (Finset.univ.image f) z = popCount ℓ (maskOf z) := by
        intro z; rw [← hf'_img, popCount_maskOfFinset]; unfold deg
        rw [Finset.filter_image, Finset.card_image_of_injective _ hf'_inj]
      rw [hd_eq, hd_eq] at hmax
      exact ⟨hmax, fun h => by omega⟩
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [seq, List.getElem_cons_succ]
        have hpair := List.pairwise_iff_getElem.mp hrest_sorted a' b'
          (by simp only [seq, List.length_cons] at ha; omega)
          (by simp only [seq, List.length_cons] at hb; omega) (by omega)
        dsimp only [cmp] at hpair
        split_ifs at hpair with hne
        · simp only [decide_eq_true_eq] at hpair
          exact ⟨by omega, fun _ heq => by simp [heq] at hne⟩
        · simp only [bne_iff_ne, not_not] at hne
          simp only [decide_eq_true_eq] at hpair
          exact ⟨by omega, fun _ _ => hpair⟩
  have hcanon0 : ∀ hpos : 0 < seq.length, isCanonMask ℓ (maskOf seq[0]) = true := by
    intro _; simp only [seq, List.getElem_cons_zero]; exact hcanon_z0
  have hforb0_sound : ForbSound G f' (seq.drop 0).toFinset (buildForb0 ℓ m) := by
    have hUsub : (seq.drop 0).toFinset ⊆ S := fun z hz => by
      have hzU : z ∈ U := (hseq_mem z).mp (List.mem_toFinset.mp hz)
      exact (Finset.mem_sdiff.mp hzU).1
    have hUdisj : ∀ z ∈ (seq.drop 0).toFinset, z ∉ Finset.univ.image f' := fun z hz => by
      have hzU : z ∈ U := (hseq_mem z).mp (List.mem_toFinset.mp hz)
      rw [hf'_img]; exact (Finset.mem_sdiff.mp hzU).2
    exact buildForb0_sound hk hm hℓ64 hf'_inj hf'_mem hf'_adj hno hUsub hUdisj
  have hmain := checkAttach_mutual_sound (p := p) (b := b) hk hm hℓ64 hf'_inj hf'_mem hf'_adj hno hdeg' U
    (by simp [U, hf'_img]) hU_lo hU_hi seq hseq_nd hseq_mem hseq_ord hcanon0 cert 0 (by omega)
    (buildForb0 ℓ m) hforb0_sound
  rw [hf'_img] at hmain
  exact hmain hok

end OddMidAttachV3

