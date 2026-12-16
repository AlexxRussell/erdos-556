import OddMidChordFast

/-!
# Pure-Kernel Conditional `r`-Mask Chord Bound Verifier (`OddCond7Cert`)

Certifies `OddMid.edges G (OddMid.verts f) ≤ ℓ + H` for any odd cycle `f : Fin ℓ → V`
(`ℓ = 2 * k + 3`, `m = 1`) in `G[S]` avoiding `C_{2k+1}` whenever there exists an exterior vertex
`x ∈ S \ OddMid.verts f` with `r ≤ OddMid.deg G (OddMid.verts f) x` (used for `r = 7` at
`k = 12, ℓ = 27, H = 74` and `k = 13, ℓ = 29, H = 95`).

Architecture (100% pure kernel `rfl`/`decide`, strictly standard axioms):
1. Pre-verified rotation-canonical shift-invariant caches (materialized as literal normal forms!):
   - `sExtMasks[d]`: 1-chord + 1-ext(`{0, d}`) odd-cycle killings (`S_ext`),
   - `fPureMasks[t-1]`: 2-chord pure incompatibilities (`F_pure`),
   - `fExtTries[d]`: 2-chord + 1-ext(`{0, d}`) incompatibilities (`F_ext`) in depth-9 `CTrie`s.
2. MSB-first gap-4-independent `r`-subset enumeration `CondEnum` with `O(1)` early dihedral
   `.skipNonCanon` pruning and `.impossible` popcount pruning.
3. At each canonical `r`-mask leaf, pure-bitmask clique cover of `≤ H` pairwise-incompatible
   groups covering every chord not killed by `S_ext` — ZERO `arcCheck`s per mask!
-/

open SimpleGraph Finset OddMidLocal OddMidWitness OddMidChord OddMidChordFast

namespace OddMidCond7
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-! ## 1. Bitmask, Popcount & Dihedral Canonicalization Helpers -/

def popAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc => popAux n (m >>> 1) (acc + (m &&& 1))

def popCount (ℓ m : ℕ) : ℕ := popAux ℓ m 0

@[inline] def bitDiff (a c : ℕ) : ℕ := a - (a &&& c)

@[inline] def rotLeft1 (ℓ m : ℕ) : ℕ :=
  ((m <<< 1) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - 1))

def rotLeft (ℓ m : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => rotLeft ℓ (rotLeft1 ℓ m) t

@[inline] def rotLeftFast (ℓ m t : ℕ) : ℕ :=
  if t == 0 then m else ((m <<< t) &&& ((1 <<< ℓ) - 1)) ||| (m >>> (ℓ - t))

def revMaskAux (ℓ m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := if m.testBit i then acc ||| (1 <<< (ℓ - 1 - i)) else acc
    revMaskAux ℓ m i acc'

def revMask (ℓ m : ℕ) : ℕ := revMaskAux ℓ m ℓ 0

def checkRotGe (ℓ m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, cur => decide (m ≤ cur) && checkRotGe ℓ m n (rotLeft1 ℓ cur)

def isCanonMask (ℓ m : ℕ) : Bool :=
  checkRotGe ℓ m ℓ m && checkRotGe ℓ m ℓ (revMask ℓ m)

def maskOfFinset {ℓ : ℕ} (A : Finset (Fin ℓ)) : ℕ :=
  A.sum (fun i => 1 <<< i.val)

private lemma testBit_one_iff (n : ℕ) : (1 : ℕ).testBit n = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (show 1 < 2 ^ (n + 1) from Nat.one_lt_two_pow (by omega))]

private lemma testBit_pow_iff (x y : ℕ) : ((1 <<< x).testBit y = true) ↔ y = x := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : x ≤ y
  · simp only [h, decide_true, Bool.true_and, testBit_one_iff, decide_eq_true_eq]; omega
  · simp [h]; omega

private lemma testBit_fullMask_iff (ℓ i : ℕ) : ((1 <<< ℓ) - 1).testBit i = decide (i < ℓ) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma nat_add_eq_or_of_and_zero : ∀ a b : ℕ, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun x => x.testBit (j + 1)) hab
        rwa [Nat.testBit_and, Nat.zero_testBit] at this
      have hrec := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2) hdiv_and
      have h0 : (a &&& b).testBit 0 = false := by rw [hab]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        have hte : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at hte
        have hma : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmb : b % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmab : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (a ||| b) % 2 <;> interval_cases a % 2 <;> interval_cases b % 2 <;> simp_all
      have hbit0 : (a % 2) + (b % 2) = (a % 2) ||| (b % 2) := by
        have hma : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmb : b % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases a % 2 <;> interval_cases b % 2 <;> simp_all
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdab := Nat.div_add_mod (a ||| b) 2
      omega

private lemma testBit_bitDiff (a c i : ℕ) :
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

private lemma testBit_sub_pow (a v i : ℕ) (hv : a.testBit v = true) :
    (a - (1 <<< v)).testBit i = (a.testBit i && decide (i ≠ v)) := by
  have h : a &&& (1 <<< v) = 1 <<< v := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and]
    by_cases hj : j = v
    · subst j; rw [hv, (testBit_pow_iff v v).mpr rfl]; rfl
    · have hf : (1 <<< v).testBit j = false := Bool.eq_false_iff.mpr fun ht => hj ((testBit_pow_iff v j).mp ht)
      rw [hf, Bool.and_false]
  have hdiff : a - (1 <<< v) = bitDiff a (1 <<< v) := by unfold bitDiff; rw [h]
  rw [hdiff, testBit_bitDiff]
  by_cases hi : i = v
  · subst i; rw [(testBit_pow_iff v v).mpr rfl]; simp
  · have hf : (1 <<< v).testBit i = false := Bool.eq_false_iff.mpr fun ht => hi ((testBit_pow_iff v i).mp ht)
    rw [hf]; simp [hi]

private lemma popCount_eq_card (ℓ m : ℕ) :
    popCount ℓ m = (Finset.univ.filter fun i : Fin ℓ => m.testBit i.val = true).card := by
  suffices h : ∀ n k acc, popAux n (m >>> k) acc =
      acc + ((Finset.range n).filter (fun j => m.testBit (k + j) = true)).card by
    have h0 := h ℓ 0 0
    simp only [Nat.shiftRight_zero, Nat.zero_add] at h0
    unfold popCount; rw [h0]
    refine Finset.card_bij (fun j _ => ⟨j, (Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1)⟩)
      (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      (fun _ _ _ _ heq => congrArg Fin.val heq)
      (fun i hi => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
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
        (if m.testBit k = true then ({0} : Finset ℕ) else ∅) ∪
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

private lemma testBit_maskOfFinset {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    ∀ i : ℕ, (maskOfFinset A).testBit i = decide (∃ hi : i < ℓ, (⟨i, hi⟩ : Fin ℓ) ∈ A) := by
  unfold maskOfFinset
  induction A using Finset.induction_on with
  | empty => intro i; simp
  | insert a s ha ih =>
    intro i
    rw [Finset.sum_insert ha]
    have hdisj : (1 <<< a.val) &&& (s.sum fun x => 1 <<< x.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, ih j]
      by_cases hj : j = a.val
      · subst hj
        rw [(testBit_pow_iff a.val a.val).mpr rfl, Bool.true_and, decide_eq_false_iff_not]
        rintro ⟨_, hmem⟩; exact ha hmem
      · have hf : (1 <<< a.val).testBit j = false := Bool.eq_false_iff.mpr fun ht => hj ((testBit_pow_iff a.val j).mp ht)
        rw [hf, Bool.false_and]
    rw [nat_add_eq_or_of_and_zero _ _ hdisj, Nat.testBit_or, ih i]
    by_cases he : i = a.val
    · subst he; rw [(testBit_pow_iff a.val a.val).mpr rfl, Bool.true_or]; simp [a.isLt]
    · have hf : (1 <<< a.val).testBit i = false := Bool.eq_false_iff.mpr fun ht => he ((testBit_pow_iff a.val i).mp ht)
      rw [hf, Bool.false_or]
      congr 1; apply propext; constructor
      · rintro ⟨hi, hm⟩; exact ⟨hi, Finset.mem_insert_of_mem hm⟩
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_insert.mp hm with h | h
        · exact (he (congrArg Fin.val h)).elim
        · exact ⟨hi, h⟩

private lemma le_of_testBit_imp : ∀ a b : ℕ, (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b himp
    by_cases ha : a = 0
    · subst ha; exact Nat.zero_le b
    · have hdiv : a / 2 ≤ b / 2 := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (b / 2) fun j hj => by
        rw [Nat.testBit_div_two] at hj ⊢; exact himp (j + 1) hj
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
    · rw [Nat.testBit_or]
      cases ha : acc.testBit j
      · simp only [Bool.false_or]
        by_cases hj : j = ℓ - 1 - n
        · subst hj
          rw [(testBit_pow_iff _ _).mpr rfl, Bool.true_or]
          exact (decide_eq_true ⟨n, by omega, rfl, hmn⟩).symm
        · have hf : (1 <<< (ℓ - 1 - n)).testBit j = false :=
            Bool.eq_false_iff.mpr fun ht => hj ((testBit_pow_iff _ _).mp ht)
          rw [hf, Bool.false_or]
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
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_fullMask_iff]
  simp only [hi, decide_true, Bool.and_true]
  cases i with
  | zero =>
    simp only [Nat.not_le.mpr (by omega : 0 < 1), decide_false, Bool.false_and, Bool.false_or, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ), Nat.add_zero]
  | succ i' =>
    rw [hm (ℓ - 1 + (i' + 1)) (by omega), Bool.or_false]
    simp only [show 1 ≤ i' + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel]
    have : (i' + 1 + ℓ - 1) % ℓ = i' := by
      rw [show i' + 1 + ℓ - 1 = i' + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]

private lemma rotLeft1_lt {ℓ m : ℕ} (_hℓ : 1 ≤ ℓ) (hm : ∀ j, ℓ ≤ j → m.testBit j = false) :
    ∀ j, ℓ ≤ j → (rotLeft1 ℓ m).testBit j = false := by
  intro j hj
  unfold rotLeft1
  rw [Nat.testBit_or, Nat.testBit_and, testBit_fullMask_iff, Nat.testBit_shiftRight]
  rw [decide_eq_false (by omega), hm _ (by omega)]; simp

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
      · rw [hm (ℓ - t + j) (by omega), Bool.or_false, decide_eq_true htj, Bool.true_and]
        have hmod : (j + t * (ℓ - 1)) % ℓ = j - t := by
          have heq : j + t * (ℓ - 1) = (j - t) + t * ℓ := by
            have := Nat.mul_sub_left_distrib t ℓ 1; rw [Nat.mul_one] at this
            have : t ≤ t * ℓ := Nat.le_mul_of_pos_right t (by omega); omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      · rw [decide_eq_false htj, Bool.false_and, Bool.false_or]
        have hmod : (j + t * (ℓ - 1)) % ℓ = ℓ - t + j := by
          have heq : j + t * (ℓ - 1) = (ℓ - t + j) + (t - 1) * ℓ := by
            have h1 := Nat.mul_sub_left_distrib t ℓ 1; rw [Nat.mul_one] at h1
            have h2 := Nat.mul_sub_right_distrib t 1 ℓ; rw [Nat.one_mul] at h2
            have : t ≤ t * ℓ := Nat.le_mul_of_pos_right t (by omega)
            have : ℓ ≤ t * ℓ := Nat.le_mul_of_pos_left ℓ (by omega); omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
    · rw [if_neg hj, decide_eq_false hj, Bool.and_false, Bool.false_or, hm _ (by omega)]

private lemma rotLeftFast_eq_rotLeft {ℓ m t : ℕ} (ht : t < ℓ)
    (hm : ∀ j, ℓ ≤ j → m.testBit j = false) :
    rotLeftFast ℓ m t = rotLeft ℓ m t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_rotLeftFast ht hm j, testBit_rotLeft (by omega) t m hm j]

private lemma rotLeftFast_mono {ℓ a b t : ℕ} (ht : t < ℓ)
    (ha : ∀ j, ℓ ≤ j → a.testBit j = false) (hb : ∀ j, ℓ ≤ j → b.testBit j = false)
    (himp : ∀ i < ℓ, a.testBit i = true → b.testBit i = true) :
    rotLeftFast ℓ a t ≤ rotLeftFast ℓ b t := by
  apply le_of_testBit_imp; intro j hj
  rw [testBit_rotLeftFast ht ha j] at hj
  rw [testBit_rotLeftFast ht hb j]
  split_ifs at hj ⊢ with hlt
  · exact himp _ (Nat.mod_lt _ (by omega)) hj

private lemma exists_dihedral_canon {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Fin ℓ → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    {x : V} {A : Finset (Fin ℓ)} (hA : ∀ i ∈ A, G.Adj x (f i)) :
    ∃ (f' : Fin ℓ → V) (A' : Finset (Fin ℓ)),
      Function.Injective f' ∧ (∀ i, f' i ∈ S) ∧ (∀ i, G.Adj (f' i) (f' (OddMidLocal.step i))) ∧
      Finset.univ.image f' = Finset.univ.image f ∧
      A'.card = A.card ∧ (∀ i ∈ A', G.Adj x (f' i)) ∧
      isCanonMask ℓ (maskOfFinset A') = true := by
  have hℓpos : 0 < ℓ := by omega
  classical
  -- Mark the same vertices in every ordering of the cycle. Minimizing over all
  -- valid orderings makes closure under one rotation and reflection sufficient.
  let marked (g : Fin ℓ → V) := Finset.univ.filter fun i => g i ∈ A.image f
  let valid (g : Fin ℓ → V) := Function.Injective g ∧
    (∀ i, G.Adj (g i) (g (OddMidLocal.step i))) ∧ Finset.univ.image g = Finset.univ.image f
  have hex : ∃ m, ∃ g, valid g ∧ maskOfFinset (marked g) = m :=
    ⟨_, f, ⟨hf_inj, hf_adj, rfl⟩, rfl⟩
  obtain ⟨g, hg, hmin⟩ := Nat.find_spec hex
  have hclosed : ∀ {u v}, valid u → Function.Injective v →
      (∀ i, G.Adj (v i) (v (OddMidLocal.step i))) → (∀ i, ∃ j, v i = u j) → valid v := by
    intro u v hu hv hadj hsub
    refine ⟨hv, hadj, ?_⟩
    rw [← hu.2.2]
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hij⟩ := hsub i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hij.symm⟩
    · rw [Finset.card_image_of_injective _ hu.1, Finset.card_image_of_injective _ hv]
  have hmem : ∀ i, g i ∈ S := by
    intro i
    have hi := Finset.mem_image_of_mem g (Finset.mem_univ i)
    rw [hg.2.2] at hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact hj ▸ hf_mem j
  have hcard : (marked g).card = A.card := by
    have heq : (marked g).image g = A.image f := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      · intro hv
        have hv' : v ∈ Finset.univ.image g := by
          rw [hg.2.2]
          exact Finset.image_mono f (Finset.subset_univ A) hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ hg.1, heq, Finset.card_image_of_injective _ hf_inj]
  refine ⟨g, marked g, hg.1, hmem, hg.2.1, hg.2.2, hcard, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    rw [← heq]; exact hA j hj
  have hbit (u : Fin ℓ → V) (j : ℕ) (hj : j < ℓ) :
      (maskOfFinset (marked u)).testBit j = true ↔ u ⟨j, hj⟩ ∈ A.image f := by
    rw [testBit_maskOfFinset, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => (Finset.mem_filter.mp h).2,
      fun h => ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
  have hhi (u : Fin ℓ → V) (j : ℕ) (hj : ℓ ≤ j) :
      (maskOfFinset (marked u)).testBit j = false := by
    rw [testBit_maskOfFinset]; exact decide_eq_false (by rintro ⟨hlt, _⟩; omega)
  have hrot (u : Fin ℓ → V) : rotLeft1 ℓ (maskOfFinset (marked u)) =
      maskOfFinset (marked (rotCycle hℓpos u (ℓ - 1))) := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < ℓ
    · rw [testBit_rotLeft1 hℓpos (hhi u) j hj, show j + ℓ - 1 = j + (ℓ - 1) by omega]
      apply Bool.eq_iff_iff.mpr
      rw [hbit u _ (Nat.mod_lt _ hℓpos), hbit _ j hj]
      rfl
    · rw [rotLeft1_lt hℓpos (hhi u) j (by omega), hhi _ j (by omega)]
  have hcheck : ∀ n u, valid u →
      checkRotGe ℓ (maskOfFinset (marked g)) n (maskOfFinset (marked u)) = true := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro u hu
      rw [checkRotGe, Bool.and_eq_true, decide_eq_true_eq, hrot]
      refine ⟨hmin.le.trans (Nat.find_min' hex ⟨u, hu, rfl⟩), ih _ ?_⟩
      exact hclosed hu (rotCycle_inj hℓpos hu.1 _) (rotCycle_adj hℓpos hu.2.1 _)
        (fun _ => ⟨_, rfl⟩)
  have hrev : revMask ℓ (maskOfFinset (marked g)) = maskOfFinset (marked (revCycle g)) := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < ℓ
    · rw [revMask, testBit_revMaskAux ℓ _ ℓ 0 le_rfl j, Nat.zero_testBit, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hbit _ j hj]
      constructor
      · rintro ⟨i, hi, heq, h⟩
        have hi' : i = ℓ - 1 - j := by omega
        subst i
        exact (hbit g _ hi).mp h
      · intro h
        exact ⟨ℓ - 1 - j, by omega, by omega, (hbit g _ (by omega)).mpr h⟩
    · rw [revMask_hi (by omega), hhi _ j (by omega)]
  rw [isCanonMask, Bool.and_eq_true, hrev]
  exact ⟨hcheck _ _ hg, hcheck _ _ (hclosed hg (revCycle_inj hg.1) (revCycle_adj hg.2.1)
    (fun _ => ⟨_, rfl⟩))⟩

/-! ## 2. Shift-Invariant Cache Checkers (`S_ext`, `F_pure`, `F_ext`) -/

@[inline] def ext2 (a b : ℕ) (_ : ℕ) (v : ℕ) : Bool := (v == a) || (v == b)

/-- Verify a packed `ArcSeg` odd-cycle witness using chords `active` + 1 exterior vertex at `{0, d}`. -/
def checkExtChordWit (k ℓ d : ℕ) (active : List ℕ) (w : ℕ) : Bool :=
  arcCheck ℓ 1 (chordEdgeOk ℓ active) (ext2 0 d) (2 * k + 1) (2 * k + 1) (unpackArcs w)

def checkSExtOne (k ℓ d : ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  wits.all fun p => checkExtChordWit k ℓ d [p.1] p.2

def checkFPureOne (k ℓ t : ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  wits.all fun p => checkChordWit k ℓ [chordId ℓ t 0, p.1] p.2

def checkFExtOne (k ℓ d : ℕ) (entries : List (ℕ × List (ℕ × ℕ))) : Bool :=
  entries.all fun e =>
    decide (e.1 < 512) &&
    e.2.all fun p => checkExtChordWit k ℓ d [e.1, p.1] p.2

/-- Semantic soundness of `sExtMasks` (length ≥ `ℓ / 2 + 1`):
whenever `x ∈ S \ verts f` attaches to `0` and `d`, any chord bit in `sExtMasks[d]` is absent. -/
def SExtSound (k : ℕ) (sExtMasks : List ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {f : Fin (2 * k + 3) → V} {x : V},
    Function.Injective f → (∀ i, f i ∈ S) → (∀ i, G.Adj (f i) (f (OddMidLocal.step i))) →
    ¬ HasCycleIn G S (2 * k + 1) → x ∈ S → (∀ i, x ≠ f i) →
    ∀ (d : ℕ) (hd : d < 2 * k + 3), G.Adj x (f ⟨0, by omega⟩) → G.Adj x (f ⟨d, hd⟩) →
    ∀ c, (sExtMasks.getD d 0).testBit c = true →
      c ∉ presentChords (k := k) (G := G) (by omega) f

/-- Semantic soundness of `fPureMasks`: `fPureMasks[t - 1]` records chords incompatible with `(t, 0)`. -/
def FPureSound (k : ℕ) (fPureMasks : List ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {f : Fin (2 * k + 3) → V},
    Function.Injective f → (∀ i, f i ∈ S) → (∀ i, G.Adj (f i) (f (OddMidLocal.step i))) →
    ¬ HasCycleIn G S (2 * k + 1) →
    ∀ (t : ℕ), 1 ≤ t → t ≤ k - 1 →
    chordId (2 * k + 3) t 0 ∈ presentChords (k := k) (G := G) (by omega) f →
    ∀ c, (fPureMasks.getD (t - 1) 0).testBit c = true →
      c ∉ presentChords (k := k) (G := G) (by omega) f

/-- Semantic soundness of one `F_ext[d]` trie: no two chords `(c1, c2)` marked in `tr` coexist with ext `{0, d}`. -/
def FExtOneSound (k d : ℕ) (tr : CTrie) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {f : Fin (2 * k + 3) → V} {x : V},
    Function.Injective f → (∀ i, f i ∈ S) → (∀ i, G.Adj (f i) (f (OddMidLocal.step i))) →
    ¬ HasCycleIn G S (2 * k + 1) → x ∈ S → (∀ i, x ≠ f i) →
    ∀ (hd : d < 2 * k + 3), G.Adj x (f ⟨0, by omega⟩) → G.Adj x (f ⟨d, hd⟩) →
    ∀ c1 c2, (ctrieGet tr c1).testBit c2 = true →
      ¬ (c1 ∈ presentChords (k := k) (G := G) (by omega) f ∧
         c2 ∈ presentChords (k := k) (G := G) (by omega) f)

def FExtSound (k : ℕ) (fExtTries : List CTrie) : Prop :=
  ∀ d, FExtOneSound k d (fExtTries.getD d .empty)

lemma checkExtChordWit_false {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k d : ℕ} (hk : 2 ≤ k) (hd : d < 2 * k + 3)
    {f : Fin (2 * k + 3) → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {x : V} (hxS : x ∈ S) (hxf : ∀ i, x ≠ f i)
    (hx0 : G.Adj x (f ⟨0, by omega⟩)) (hxd : G.Adj x (f ⟨d, hd⟩))
    {active : List ℕ} (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    {w : ℕ} (hok : checkExtChordWit k (2 * k + 3) d active w = true) : False := by
  let ℓ := 2 * k + 3
  have hℓpos : 0 < ℓ := by omega
  have hedge : ∀ a b (ha : a < ℓ) (hb : b < ℓ),
      chordEdgeOk ℓ active a b = true → G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro a b ha hb hok'
    unfold chordEdgeOk at hok'
    obtain ⟨cid, hcid_mem, hmatch⟩ := List.any_eq_true.mp hok'
    have hpres := (mem_presentChords_iff hℓpos f cid).mp (hact cid hcid_mem)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpres.2
    · exact hpres.2.symm
  have hext : ∀ e c (he : e < 1) (hc : c < ℓ),
      ext2 0 d e c = true → G.Adj x (f ⟨c, hc⟩) := by
    intro e c _ hc h
    simp only [ext2, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact hx0
    · exact hxd
  obtain ⟨L, hlo, hhi, _, hcyc⟩ := hasCycleIn_of_arcCheck
    (w := fun _ : Fin 1 => x) (by omega : 3 ≤ ℓ) (by omega : 3 ≤ 2 * k + 1)
    hf_inj hf_mem hf_adj (fun a b _ => Subsingleton.elim a b) (fun _ => hxS) (fun _ => hxf)
    hedge hext (unpackArcs w) hok
  have hL : L = 2 * k + 1 := by omega
  exact hno (hL ▸ hcyc)

lemma fExtOneSound_empty (k d : ℕ) : FExtOneSound k d .empty := by
  intro V _ G _ S f x _ _ _ _ _ _ _ _ _ c1 c2 hbit
  unfold ctrieGet at hbit
  split_ifs at hbit
  · simp [ctrieGetAux] at hbit
  · simp at hbit

lemma fExtOneSound_of_check {k d : ℕ} (hk : 2 ≤ k)
    {entries : List (ℕ × List (ℕ × ℕ))} {tr : CTrie}
    (hcheck : checkFExtOne k (2 * k + 3) d entries = true)
    (htrie : buildCTrie entries = tr) :
    FExtOneSound k d tr := by
  intro V _ G _ S f x hf_inj hf_mem hf_adj hno hxS hxf hd hx0 hxd c1 c2 hbit ⟨hc1, hc2⟩
  rw [← htrie] at hbit
  simp only [checkFExtOne, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  -- Unfold `ctrieGet (buildCTrie entries)` using a clean induction mirroring `OddMidChordFast`
  have hex : ∃ e ∈ entries, e.1 = c1 ∧ ∃ w, (c2, w) ∈ e.2 := by
    have hlt : ∀ e ∈ entries, e.1 < 512 := fun e he => (hcheck e he).1
    unfold ctrieGet at hbit
    split_ifs at hbit with hc1_512
    · suffices ∀ (t0 : CTrie) (es : List (ℕ × List (ℕ × ℕ))),
          (∀ e ∈ es, e.1 < 512) →
          (ctrieGetAux 9 (es.foldl (fun t e => ctrieInsertAux 9 t e.1 (bitMask (e.2.map Prod.fst))) t0) c1).testBit c2 = true →
          (ctrieGetAux 9 t0 c1).testBit c2 = true ∨ ∃ e ∈ es, e.1 = c1 ∧ ∃ w, (c2, w) ∈ e.2 by
        rcases this .empty entries hlt hbit with h0 | hfound
        · simp [ctrieGetAux] at h0
        · exact hfound
      have hstep : ∀ (dep : ℕ) (t0 : CTrie) (key m idx c : ℕ),
          key < 2 ^ dep → idx < 2 ^ dep →
          (ctrieGetAux dep (ctrieInsertAux dep t0 key m) idx).testBit c = true →
          (ctrieGetAux dep t0 idx).testBit c = true ∨ (idx = key ∧ m.testBit c = true) := by
        intro dep
        induction dep with
        | zero =>
          intro t0 key m idx c hkey hidx h
          have hk0 : key = 0 := by omega
          have hi0 : idx = 0 := by omega
          subst hk0; subst hi0
          cases t0 with
          | empty => exact .inr ⟨rfl, h⟩
          | leaf old =>
            simp only [ctrieInsertAux, ctrieGetAux, Nat.testBit_or, Bool.or_eq_true] at h ⊢
            rcases h with h1 | h2
            · exact .inl h1
            · exact .inr ⟨trivial, h2⟩
          | node _ _ => exact .inr ⟨rfl, h⟩
        | succ dep ih =>
          intro t0 key m idx c hkey hidx h
          have hk' : key / 2 < 2 ^ dep := by rw [Nat.pow_succ] at hkey; omega
          have hi' : idx / 2 < 2 ^ dep := by rw [Nat.pow_succ] at hidx; omega
          cases t0 with
          | empty =>
            simp only [ctrieInsertAux] at h
            split_ifs at h with hk2
            · simp only [ctrieGetAux] at h
              split_ifs at h with hi2
              · rcases ih .empty (key / 2) m (idx / 2) c hk' hi' h with h0 | ⟨heq, hm⟩
                · cases dep <;> simp [ctrieGetAux] at h0
                · exact .inr ⟨by omega, hm⟩
              · cases dep <;> simp at h
            · simp only [ctrieGetAux] at h
              split_ifs at h with hi2
              · cases dep <;> simp at h
              · rcases ih .empty (key / 2) m (idx / 2) c hk' hi' h with h0 | ⟨heq, hm⟩
                · cases dep <;> simp [ctrieGetAux] at h0
                · exact .inr ⟨by omega, hm⟩
          | leaf _ =>
            simp only [ctrieInsertAux] at h
            split_ifs at h with hk2
            · simp only [ctrieGetAux] at h
              split_ifs at h with hi2
              · rcases ih .empty (key / 2) m (idx / 2) c hk' hi' h with h0 | ⟨heq, hm⟩
                · cases dep <;> simp [ctrieGetAux] at h0
                · exact .inr ⟨by omega, hm⟩
              · cases dep <;> simp at h
            · simp only [ctrieGetAux] at h
              split_ifs at h with hi2
              · cases dep <;> simp at h
              · rcases ih .empty (key / 2) m (idx / 2) c hk' hi' h with h0 | ⟨heq, hm⟩
                · cases dep <;> simp [ctrieGetAux] at h0
                · exact .inr ⟨by omega, hm⟩
          | node l r =>
            simp only [ctrieInsertAux] at h
            split_ifs at h with hk2
            · simp only [ctrieGetAux] at h ⊢
              split_ifs at h ⊢ with hi2
              · rcases ih l (key / 2) m (idx / 2) c hk' hi' h with hl | ⟨heq, hm⟩
                · exact .inl hl
                · exact .inr ⟨by omega, hm⟩
              · exact .inl h
            · simp only [ctrieGetAux] at h ⊢
              split_ifs at h ⊢ with hi2
              · exact .inl h
              · rcases ih r (key / 2) m (idx / 2) c hk' hi' h with hr | ⟨heq, hm⟩
                · exact .inl hr
                · exact .inr ⟨by omega, hm⟩
      intro t0 es
      induction es generalizing t0 with
      | nil => intro _ h; exact .inl h
      | cons e es ih =>
        intro hlt' h
        rw [List.foldl_cons] at h
        rcases ih _ (fun x hx => hlt' x (List.mem_cons_of_mem e hx)) h with hprev | hfound
        · rcases hstep 9 t0 e.1 (bitMask (e.2.map Prod.fst)) c1 c2 (hlt' e List.mem_cons_self) hc1_512 hprev with h0 | ⟨heq, hbm⟩
          · exact .inl h0
          · rw [testBit_bitMask_iff] at hbm
            obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbm
            dsimp at hfst; subst hfst
            exact .inr ⟨e, List.mem_cons_self, heq.symm, w, hmem⟩
        · exact .inr (by obtain ⟨e', he', hr⟩ := hfound; exact ⟨e', List.mem_cons_of_mem e he', hr⟩)
    · simp at hbit
  obtain ⟨e, he_mem, he1, w, hw_mem⟩ := hex
  have hw := (hcheck e he_mem).2 (c2, w) hw_mem
  refine checkExtChordWit_false hk hd hf_inj hf_mem hf_adj hno hxS hxf hx0 hxd ?_ hw
  intro cid hcid
  rcases List.mem_cons.mp hcid with rfl | hcid'
  · exact he1 ▸ hc1
  · rcases List.mem_cons.mp hcid' with rfl | hnil
    · exact hc2
    · simp at hnil

lemma sExtSound_of_list {k : ℕ} (hk : 2 ≤ k) {sExtWitsList : List (List (ℕ × ℕ))} {sExtMasks : List ℕ}
    (hlen : sExtMasks.length = sExtWitsList.length)
    (hcheck : (List.zipWith (fun d wits => checkSExtOne k (2 * k + 3) d wits)
        (List.range sExtWitsList.length) sExtWitsList).all id = true)
    (hmask : sExtWitsList.map (fun ws => bitMask (ws.map Prod.fst)) = sExtMasks) :
    SExtSound k sExtMasks := by
  intro V _ G _ S f x hf_inj hf_mem hf_adj hno hxS hxf d hd hx0 hxd c hbit hcP
  by_cases hd_lt : d < sExtMasks.length
  · have hd_w : d < sExtWitsList.length := by omega
    rw [← hmask, List.getD_eq_getElem _ _ (by rw [List.length_map]; assumption), List.getElem_map] at hbit
    rw [testBit_bitMask_iff] at hbit
    obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
    dsimp at hfst; subst c
    simp only [List.all_eq_true, id_eq] at hcheck
    have hmem_zip : checkSExtOne k (2 * k + 3) d sExtWitsList[d] ∈
        List.zipWith (fun d wits => checkSExtOne k (2 * k + 3) d wits)
          (List.range sExtWitsList.length) sExtWitsList := by
      rw [List.mem_iff_getElem]; exact ⟨d, by simp [hd_w], by simp⟩
    have hok_d := hcheck _ hmem_zip
    simp only [checkSExtOne, List.all_eq_true] at hok_d
    have hw := hok_d (c', w) hmem
    refine checkExtChordWit_false hk hd hf_inj hf_mem hf_adj hno hxS hxf hx0 hxd ?_ hw
    intro cid hcid; rw [List.mem_singleton.mp hcid]; exact hcP
  · rw [List.getD_eq_default _ _ (by omega)] at hbit; simp at hbit

lemma fPureSound_of_list {k : ℕ} (hk : 2 ≤ k) {fPureWitsList : List (List (ℕ × ℕ))} {fPureMasks : List ℕ}
    (hlen : fPureMasks.length = fPureWitsList.length)
    (hcheck : (List.zipWith (fun idx wits => checkFPureOne k (2 * k + 3) (idx + 1) wits)
        (List.range fPureWitsList.length) fPureWitsList).all id = true)
    (hmask : fPureWitsList.map (fun ws => bitMask (ws.map Prod.fst)) = fPureMasks) :
    FPureSound k fPureMasks := by
  intro V _ G _ S f hf_inj hf_mem hf_adj hno t ht1 htk ht0 c hbit hcP
  by_cases ht_lt : t - 1 < fPureMasks.length
  · have ht_w : t - 1 < fPureWitsList.length := by omega
    rw [← hmask, List.getD_eq_getElem _ _ (by rw [List.length_map]; assumption), List.getElem_map] at hbit
    rw [testBit_bitMask_iff] at hbit
    obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
    dsimp at hfst; subst c
    simp only [List.all_eq_true, id_eq] at hcheck
    have hmem_zip : checkFPureOne k (2 * k + 3) (t - 1 + 1) fPureWitsList[t - 1] ∈
        List.zipWith (fun idx wits => checkFPureOne k (2 * k + 3) (idx + 1) wits)
          (List.range fPureWitsList.length) fPureWitsList := by
      rw [List.mem_iff_getElem]; exact ⟨t - 1, by simp [ht_w], by simp⟩
    have hok_t := hcheck _ hmem_zip
    rw [show t - 1 + 1 = t by omega] at hok_t
    simp only [checkFPureOne, List.all_eq_true] at hok_t
    have hw := hok_t (c', w) hmem
    refine checkChordWit_false (m := 1) hk le_rfl hf_inj hf_mem hf_adj
      (fun u hu1 hu2 => by rw [show u = k by omega]; exact hno) ?_ w hw
    intro cid hcid
    rcases List.mem_cons.mp hcid with rfl | hcid'
    · exact ht0
    · rw [List.mem_singleton.mp hcid']; exact hcP
  · rw [List.getD_eq_default _ _ (by omega)] at hbit; simp at hbit

/-! ## 3. Per-Mask Pure-Bitmask Clique-Cover & `CondEnum` Tree Verifier -/

inductive CondPairProof where
  | pure
  | ext (a d : ℕ)

inductive CondGroup where
  | singleExt (a d : ℕ) (cs : List ℕ)
  | general (entries : List (ℕ × List CondPairProof))

def condGroupMembers : CondGroup → List ℕ
  | .singleExt _ _ cs => cs
  | .general entries => entries.map Prod.fst

def condGroupsMask : List CondGroup → ℕ
  | [] => 0
  | g :: gs => bitMask (condGroupMembers g) ||| condGroupsMask gs

def checkSingleExtAux (ℓ : ℕ) (tr : CTrie) (a : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | prevSh, c :: rest =>
    let sc := shiftCid ℓ c a
    prevSh.all (fun sp => (ctrieGet tr sp).testBit sc) &&
    checkSingleExtAux ℓ tr a (sc :: prevSh) rest

def checkGeneralCondAux (ℓ : ℕ) (fPureMasks : List ℕ) (fExtTries : List CTrie) (M : ℕ) :
    List ℕ → List (ℕ × List CondPairProof) → Bool
  | _, [] => true
  | prev, (c, pfs) :: rest =>
    pfs.length == prev.length &&
    (List.zipWith (fun p pf =>
      match pf with
      | .pure => (fPureMasks.getD (p / ℓ) 0).testBit (shiftCid ℓ c (p % ℓ))
      | .ext a d =>
        decide (a < ℓ) && decide (d < ℓ) &&
        M.testBit a && M.testBit ((a + d) % ℓ) &&
        (ctrieGet (fExtTries.getD d .empty) (shiftCid ℓ p a)).testBit (shiftCid ℓ c a))
      prev pfs).all id &&
    checkGeneralCondAux ℓ fPureMasks fExtTries M (prev ++ [c]) rest

def checkCondGroup (ℓ : ℕ) (fPureMasks : List ℕ) (fExtTries : List CTrie) (M : ℕ) : CondGroup → Bool
  | .singleExt a d cs =>
    decide (a < ℓ) && decide (d < ℓ) &&
    M.testBit a && M.testBit ((a + d) % ℓ) &&
    checkSingleExtAux ℓ (fExtTries.getD d .empty) a [] cs
  | .general entries =>
    checkGeneralCondAux ℓ fPureMasks fExtTries M [] entries

/-- The first `a` positions in each of `rows` consecutive ℓ-bit chord rows. -/
def rowPrefix (ℓ a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((1 <<< a) - 1) ||| (rowPrefix ℓ a n <<< ℓ)

/-- Rotate all chord rows in parallel. Only the first `a` bits of each row
wrap around from the right shift. -/
def rotateRows (ℓ rows a mask : ℕ) : ℕ :=
  let wrap := rowPrefix ℓ a rows
  bitDiff (mask <<< a) wrap ||| ((mask >>> (ℓ - a)) &&& wrap)

def blockedMask (ℓ rows : ℕ) (sExtMasks : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, d) :: rest =>
    rotateRows ℓ rows a (sExtMasks.getD d 0) ||| blockedMask ℓ rows sExtMasks rest

def checkAllCovered (ℓ rows : ℕ) (sExtMasks : List ℕ) (gMask : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  -- A left shift may also set bits just beyond the final chord row.
  let full := (1 <<< (rows * ℓ)) - 1
  ((gMask ||| blockedMask ℓ rows sExtMasks pairs) &&& full) == full

inductive CondEnum where
  | impossible
  | skipNonCanon (refl : Bool) (t : ℕ)
  | leaf (gMaskLit : ℕ) (pairs : List (ℕ × ℕ)) (groups : List CondGroup)
  | split (v : ℕ) (yes no : CondEnum)

@[inline] def gap4Forb (ℓ v : ℕ) : ℕ :=
  (1 <<< v) ||| (1 <<< ((v + 4) % ℓ)) ||| (1 <<< ((v + ℓ - 4) % ℓ))

def checkCondEnum (k H r : ℕ) (sExtMasks fPureMasks : List ℕ) (fExtTries : List CTrie)
    (chosen cpop avail : ℕ) : CondEnum → Bool
  | .impossible =>
    let ℓ := 2 * k + 3
    decide (cpop + popCount ℓ avail < r)
  | .skipNonCanon refl t =>
    let ℓ := 2 * k + 3
    let sup := if cpop == r then chosen else chosen ||| avail
    let base := if refl then revMask ℓ sup else sup
    decide (t < ℓ) && decide (rotLeftFast ℓ base t < chosen)
  | .leaf gMaskLit pairs groups =>
    let ℓ := 2 * k + 3
    (cpop == r) &&
    decide (groups.length ≤ H) &&
    pairs.all (fun ad =>
      decide (ad.1 < ℓ) && decide (ad.2 < ℓ) &&
      chosen.testBit ad.1 && chosen.testBit ((ad.1 + ad.2) % ℓ)) &&
    (condGroupsMask groups == gMaskLit) &&
    checkAllCovered ℓ (k - 1) sExtMasks gMaskLit pairs &&
    groups.all (fun g => checkCondGroup ℓ fPureMasks fExtTries chosen g)
  | .split v yes no =>
    let ℓ := 2 * k + 3
    decide (v < ℓ) && avail.testBit v &&
    checkCondEnum k H r sExtMasks fPureMasks fExtTries chosen cpop (avail - (1 <<< v)) no &&
    if cpop == r then true
    else
      checkCondEnum k H r sExtMasks fPureMasks fExtTries
        (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (gap4Forb ℓ v)) yes

/-! ## 4. Soundness Proof (`cond7_bound_of_cert`) -/

private lemma shiftCid_mem_presentChords' {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hℓ : 0 < 2 * k + 3) {f : Fin (2 * k + 3) → V}
    {a c : ℕ} (ha : a < 2 * k + 3)
    (hc : c ∈ presentChords (k := k) (G := G) hℓ f) :
    shiftCid (2 * k + 3) c a ∈ presentChords (k := k) (G := G) hℓ (rotCycle hℓ f a) := by
  let ℓ := 2 * k + 3
  rw [mem_presentChords_iff hℓ] at hc ⊢
  obtain ⟨hc_lt, hadj⟩ := hc
  have hmod_lt : (c % ℓ + ℓ - a) % ℓ < ℓ := Nat.mod_lt _ hℓ
  have hst : shiftCid ℓ c a % ℓ = (c % ℓ + ℓ - a) % ℓ := by
    unfold shiftCid; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
  have hdiv : shiftCid ℓ c a / ℓ = c / ℓ := by
    unfold shiftCid; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt hmod_lt, zero_add]
  refine ⟨?_, ?_⟩
  · change shiftCid ℓ c a < (k - 1) * ℓ
    unfold shiftCid
    have hq : c / ℓ < k - 1 := by
      have := Nat.div_lt_of_lt_mul (show c < ℓ * (k - 1) by rw [Nat.mul_comm]; exact hc_lt); exact this
    have hle : (c / ℓ + 1) * ℓ ≤ (k - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    exact lt_of_lt_of_le (Nat.add_lt_add_left hmod_lt _) hle
  · have h1 : OddMidLocal.shift hℓ ⟨cidStart ℓ (shiftCid ℓ c a), Nat.mod_lt _ hℓ⟩ a =
        ⟨cidStart ℓ c, Nat.mod_lt _ hℓ⟩ := by
      apply Fin.ext; change (shiftCid ℓ c a % ℓ + a) % ℓ = c % ℓ
      rw [hst, Nat.mod_add_mod, show c % ℓ + ℓ - a + a = c % ℓ + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hℓ)]
    have h2 : OddMidLocal.shift hℓ ⟨cidEnd ℓ (shiftCid ℓ c a), Nat.mod_lt _ hℓ⟩ a =
        ⟨cidEnd ℓ c, Nat.mod_lt _ hℓ⟩ := by
      apply Fin.ext; change (cidEnd ℓ (shiftCid ℓ c a) + a) % ℓ = (c % ℓ + 2 * (c / ℓ + 1)) % ℓ
      change ((shiftCid ℓ c a % ℓ + 2 * (shiftCid ℓ c a / ℓ + 1)) % ℓ + a) % ℓ = _
      rw [hst, hdiv, Nat.mod_add_mod]
      have hassoc : ((c % ℓ + ℓ - a) % ℓ + 2 * (c / ℓ + 1) + a) % ℓ =
          ((c % ℓ + ℓ - a) + 2 * (c / ℓ + 1) + a) % ℓ := by rw [Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc]
      rw [hassoc, show (c % ℓ + ℓ - a) + 2 * (c / ℓ + 1) + a = (c % ℓ + 2 * (c / ℓ + 1)) + ℓ by omega,
          Nat.add_mod_right]
    unfold rotCycle; rw [h1, h2]; exact hadj

private lemma ext_rot_adj {V : Type} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 0 < ℓ)
    {f : Fin ℓ → V} {x : V} {a d : ℕ} (ha : a < ℓ) (hd : d < ℓ)
    (hxa : G.Adj x (f ⟨a, ha⟩)) (hxad : G.Adj x (f ⟨(a + d) % ℓ, Nat.mod_lt _ hℓ⟩)) :
    G.Adj x (rotCycle hℓ f a ⟨0, hℓ⟩) ∧ G.Adj x (rotCycle hℓ f a ⟨d, hd⟩) := by
  constructor
  · unfold rotCycle OddMidLocal.shift
    convert hxa using 2; apply Fin.ext; simp [Nat.mod_eq_of_lt ha]
  · unfold rotCycle OddMidLocal.shift
    convert hxad using 2; apply Fin.ext; dsimp only; rw [Nat.add_comm]

private lemma testBit_condGroupsMask_iff (gs : List CondGroup) (c : ℕ) :
    (condGroupsMask gs).testBit c = true ↔ ∃ g ∈ gs, c ∈ condGroupMembers g := by
  induction gs with
  | nil => simp [condGroupsMask]
  | cons g gs ih =>
    rw [condGroupsMask, Nat.testBit_or, Bool.or_eq_true, testBit_bitMask_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨g', hg', hc⟩); exact ⟨g, .inl rfl, h⟩; exact ⟨g', .inr hg', hc⟩
    · rintro ⟨g', rfl | hg', hc⟩; exact .inl hc; exact .inr ⟨g', hg', hc⟩

private lemma checkCondGroup_pairwise {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} (hk : 2 ≤ k)
    {f : Fin (2 * k + 3) → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {x : V} (hxS : x ∈ S) (hxf : ∀ i, x ≠ f i)
    {M : ℕ} (hM_adj : ∀ i : Fin (2 * k + 3), M.testBit i.val = true → G.Adj x (f i))
    {fPureMasks : List ℕ} {fExtTries : List CTrie}
    (hFPure : FPureSound k fPureMasks) (hFExt : FExtSound k fExtTries)
    {g : CondGroup} (hok : checkCondGroup (2 * k + 3) fPureMasks fExtTries M g = true) :
    ∀ c1 ∈ condGroupMembers g, ∀ c2 ∈ condGroupMembers g, c1 ≠ c2 →
      ¬ (c1 ∈ presentChords (k := k) (G := G) (by omega) f ∧
         c2 ∈ presentChords (k := k) (G := G) (by omega) f) := by
  let ℓ := 2 * k + 3
  have hℓ : 0 < ℓ := by omega
  have hpair_ext : ∀ a d p c, a < ℓ → d < ℓ →
      M.testBit a = true → M.testBit ((a + d) % ℓ) = true →
      (ctrieGet (fExtTries.getD d .empty) (shiftCid ℓ p a)).testBit (shiftCid ℓ c a) = true →
      ¬ (p ∈ presentChords (k := k) (G := G) hℓ f ∧ c ∈ presentChords (k := k) (G := G) hℓ f) := by
    intro a d p c ha hd hMa hMad hbit ⟨hpP, hcP⟩
    obtain ⟨h0, h1⟩ := ext_rot_adj hℓ ha hd (hM_adj ⟨a, ha⟩ hMa) (hM_adj ⟨(a + d) % ℓ, Nat.mod_lt _ hℓ⟩ hMad)
    exact hFExt d (rotCycle_inj hℓ hf_inj a) (fun _ => hf_mem _) (rotCycle_adj hℓ hf_adj a)
      hno hxS (fun _ => hxf _) hd h0 h1 _ _ hbit
      ⟨shiftCid_mem_presentChords' hℓ ha hpP, shiftCid_mem_presentChords' hℓ ha hcP⟩
  have hpair_pure : ∀ p c,
      (fPureMasks.getD (p / ℓ) 0).testBit (shiftCid ℓ c (p % ℓ)) = true →
      ¬ (p ∈ presentChords (k := k) (G := G) hℓ f ∧ c ∈ presentChords (k := k) (G := G) hℓ f) := by
    intro p c hbit ⟨hpP, hcP⟩
    have hp_lt := (mem_presentChords_iff hℓ f p).mp hpP |>.1
    have hq : p / ℓ < k - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp_lt)
    let t := p / ℓ + 1
    let u := p % ℓ
    have hu : u < ℓ := Nat.mod_lt _ hℓ
    have hsh_p : shiftCid ℓ p u = chordId ℓ t 0 := by
      unfold shiftCid chordId; dsimp [t, u]
      rw [show p % ℓ + ℓ - p % ℓ = ℓ by omega, Nat.mod_self, Nat.add_zero]
    have hp_rot : chordId ℓ t 0 ∈ presentChords (k := k) (G := G) hℓ (rotCycle hℓ f u) := by
      rw [← hsh_p]; exact shiftCid_mem_presentChords' hℓ hu hpP
    have hc_rot : shiftCid ℓ c u ∈ presentChords (k := k) (G := G) hℓ (rotCycle hℓ f u) :=
      shiftCid_mem_presentChords' hℓ hu hcP
    exact hFPure (rotCycle_inj hℓ hf_inj u) (fun _ => hf_mem _) (rotCycle_adj hℓ hf_adj u) hno
      t (Nat.succ_pos _) hq hp_rot _ hbit hc_rot
  cases g with
  | singleExt a d cs =>
    simp only [checkCondGroup, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨ha, hd⟩, hMa⟩, hMad⟩, haux⟩ := hok
    suffices ∀ (prev : List ℕ) (rest : List ℕ),
        (∀ x ∈ prev, ∀ y ∈ prev, x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f)) →
        checkSingleExtAux ℓ (fExtTries.getD d .empty) a (prev.map fun p => shiftCid ℓ p a) rest = true →
        ∀ x ∈ prev ++ rest, ∀ y ∈ prev ++ rest, x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f) by
      simpa [condGroupMembers] using this [] cs (by simp) haux
    intro prev rest
    induction rest generalizing prev with
    | nil => intro hp _; simpa using hp
    | cons c rest ih =>
      intro hprev hok'
      simp only [checkSingleExtAux, Bool.and_eq_true, List.all_eq_true] at hok'
      have hc_vs_prev : ∀ p ∈ prev,
          ¬ (p ∈ presentChords (k := k) (G := G) hℓ f ∧ c ∈ presentChords (k := k) (G := G) hℓ f) := by
        intro p hp
        have hbit := hok'.1 (shiftCid ℓ p a) (List.mem_map_of_mem hp)
        exact hpair_ext a d p c ha hd hMa hMad hbit
      have hprev' : ∀ x ∈ c :: prev, ∀ y ∈ c :: prev, x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f) := by
        intro x hx y hy hne
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hne rfl).elim
        · intro h; exact hc_vs_prev y hy' ⟨h.2, h.1⟩
        · exact hc_vs_prev x hx'
        · exact hprev x hx' y hy' hne
      have hfin := ih (c :: prev) hprev' (by simpa [List.map_cons] using hok'.2)
      intro x hx y hy hne
      have hx' : x ∈ (c :: prev) ++ rest := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have hy' : y ∈ (c :: prev) ++ rest := by
        simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
      exact hfin x hx' y hy' hne
  | general entries =>
    unfold checkCondGroup at hok
    suffices ∀ (prev : List ℕ) (es : List (ℕ × List CondPairProof)),
        (∀ x ∈ prev, ∀ y ∈ prev, x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f)) →
        checkGeneralCondAux ℓ fPureMasks fExtTries M prev es = true →
        ∀ x ∈ prev ++ es.map Prod.fst, ∀ y ∈ prev ++ es.map Prod.fst, x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f) by
      simpa [condGroupMembers] using this [] entries (by simp) hok
    intro prev es
    induction es generalizing prev with
    | nil => intro hp _; simpa using hp
    | cons hd tl ih =>
      rcases hd with ⟨c, pfs⟩
      intro hprev hok'
      simp only [checkGeneralCondAux, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at hok'
      obtain ⟨⟨hlen, hpfs⟩, hrest⟩ := hok'
      have hc_vs_prev : ∀ p ∈ prev,
          ¬ (p ∈ presentChords (k := k) (G := G) hℓ f ∧ c ∈ presentChords (k := k) (G := G) hℓ f) := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjp : j < pfs.length := by omega
        have hmem_zip : (match pfs[j] with
            | .pure => (fPureMasks.getD (prev[j] / ℓ) 0).testBit (shiftCid ℓ c (prev[j] % ℓ))
            | .ext a d => decide (a < ℓ) && decide (d < ℓ) && M.testBit a && M.testBit ((a + d) % ℓ) &&
                (ctrieGet (fExtTries.getD d .empty) (shiftCid ℓ prev[j] a)).testBit (shiftCid ℓ c a)) ∈
            List.zipWith (fun p pf => match pf with
            | .pure => (fPureMasks.getD (p / ℓ) 0).testBit (shiftCid ℓ c (p % ℓ))
            | .ext a d => decide (a < ℓ) && decide (d < ℓ) && M.testBit a && M.testBit ((a + d) % ℓ) &&
                (ctrieGet (fExtTries.getD d .empty) (shiftCid ℓ p a)).testBit (shiftCid ℓ c a)) prev pfs := by
          rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj, hjp], by simp⟩
        have htrue := hpfs _ hmem_zip
        cases hpf : pfs[j] with
        | pure =>
          rw [hpf] at htrue; exact hpair_pure prev[j] c htrue
        | ext a d =>
          rw [hpf] at htrue
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
          obtain ⟨⟨⟨⟨ha, hd⟩, hMa⟩, hMad⟩, hbit⟩ := htrue
          exact hpair_ext a d prev[j] c ha hd hMa hMad hbit
      have hprev' : ∀ x ∈ prev ++ [c], ∀ y ∈ prev ++ [c], x ≠ y →
          ¬ (x ∈ presentChords (k := k) (G := G) hℓ f ∧ y ∈ presentChords (k := k) (G := G) hℓ f) := by
        intro x hx y hy hne
        rcases List.mem_append.mp hx with hx1 | hx2 <;> rcases List.mem_append.mp hy with hy1 | hy2
        · exact hprev x hx1 y hy1 hne
        · rw [List.mem_singleton.mp hy2]; exact hc_vs_prev x hx1
        · rw [List.mem_singleton.mp hx2]; intro h; exact hc_vs_prev y hy1 ⟨h.2, h.1⟩
        · rw [List.mem_singleton.mp hx2, List.mem_singleton.mp hy2] at hne; exact (hne rfl).elim
      have hfin := ih (prev ++ [c]) hprev' hrest
      have heq : prev ++ ((c, pfs) :: tl).map Prod.fst = (prev ++ [c]) ++ tl.map Prod.fst := by
        simp [List.append_assoc]
      rwa [heq]

private lemma testBit_rowPrefix {ℓ a : ℕ} (ha : a < ℓ) (rows c : ℕ) (hc : c < rows * ℓ) :
    (rowPrefix ℓ a rows).testBit c = decide (c % ℓ < a) := by
  induction rows generalizing c with
  | zero => simp at hc
  | succ n ih =>
    rw [rowPrefix, Nat.testBit_or, testBit_fullMask_iff, Nat.testBit_shiftLeft]
    by_cases h : c < ℓ
    · rw [decide_eq_false (show ¬c ≥ ℓ by omega), Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt h]
    · rw [decide_eq_false (show ¬c < a by omega), Bool.false_or, decide_eq_true (show c ≥ ℓ by omega),
          Bool.true_and, ih (c - ℓ) (by rw [Nat.succ_mul] at hc; omega),
          ← Nat.mod_eq_sub_mod (by omega : ℓ ≤ c)]

private lemma testBit_rotateRows {ℓ rows a c : ℕ} (mask : ℕ) (ha : a < ℓ) (hc : c < rows * ℓ) :
    (rotateRows ℓ rows a mask).testBit c = mask.testBit (shiftCid ℓ c a) := by
  have hdiv : c / ℓ * ℓ + c % ℓ = c := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod := Nat.mod_lt c (by omega : 0 < ℓ)
  simp only [rotateRows, Nat.testBit_or, testBit_bitDiff, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_rowPrefix ha rows c hc, shiftCid]
  by_cases h : c % ℓ < a
  · rw [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
        Nat.mod_eq_of_lt (by omega : c % ℓ + ℓ - a < ℓ)]
    congr 1; omega
  · rw [decide_eq_false h, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
        decide_eq_true (show c ≥ a by omega), Bool.true_and,
        show c % ℓ + ℓ - a = c % ℓ - a + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : c % ℓ - a < ℓ)]
    congr 1; omega

private lemma checkAllCovered_sound {ℓ rows : ℕ} {sExtMasks : List ℕ} {gMask : ℕ}
    {pairs : List (ℕ × ℕ)} (hok : checkAllCovered ℓ rows sExtMasks gMask pairs = true)
    (hvalid : ∀ ad ∈ pairs, ad.1 < ℓ) (c : ℕ) (hc : c < rows * ℓ) :
    gMask.testBit c = true ∨ ∃ ad ∈ pairs, (sExtMasks.getD ad.2 0).testBit (shiftCid ℓ c ad.1) = true := by
  have h := congrArg (fun m : ℕ => m.testBit c) (beq_iff_eq.mp hok)
  rw [Nat.testBit_and, Nat.testBit_or, testBit_fullMask_iff, decide_eq_true hc, Bool.and_true,
      Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  right
  clear hok
  induction pairs with
  | nil => simp [blockedMask] at h
  | cons ad rest ih =>
    obtain ⟨a, d⟩ := ad
    have ha : a < ℓ := hvalid _ List.mem_cons_self
    rw [blockedMask, Nat.testBit_or, Bool.or_eq_true, testBit_rotateRows _ ha hc] at h
    rcases h with h | h
    · exact ⟨(a, d), List.mem_cons_self, h⟩
    · obtain ⟨ad, hmem, hbit⟩ := ih (fun p hp => hvalid p (List.mem_cons_of_mem _ hp)) h
      exact ⟨ad, List.mem_cons_of_mem _ hmem, hbit⟩

private lemma exterior_gap4_forbidden {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k + 3) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ¬ HasCycleIn G S (2 * k + 1))
    {x : V} (hxS : x ∈ S) (hxf : ∀ i, x ≠ f i)
    {a b : Fin (2 * k + 3)} (hxa : G.Adj x (f a)) (hxb : G.Adj x (f b))
    (hgap : b.val = (a.val + 4) % (2 * k + 3)) : False := by
  have hcyc := exterior_even_gap_cycle (m := 1) hk le_rfl hf_inj hf_mem hf_adj hxS
    (fun h => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hxf i hi.symm)
    (c := 2) (by omega) (by omega) hxa hxb hgap.symm
  rw [show 2 * k + 1 + 2 * 1 - 2 * 2 + 2 = 2 * k + 1 by omega] at hcyc
  exact hno hcyc

/-- Master soundness theorem for `checkCondEnum`:
certifies `OddMid.edges G (OddMid.verts f) ≤ (2 * k + 3) + H` whenever `∃ x ∈ S \ verts f, r ≤ deg G (verts f) x`! -/
theorem cond7_bound_of_cert {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k H r : ℕ} (hk : 2 ≤ k)
    {sExtMasks fPureMasks : List ℕ} {fExtTries : List CTrie} {tree : CondEnum}
    (hSExt : SExtSound k sExtMasks)
    (hFPure : FPureSound k fPureMasks)
    (hFExt : FExtSound k fExtTries)
    (htree : checkCondEnum k H r sExtMasks fPureMasks fExtTries 0 0 ((1 <<< (2 * k + 3)) - 1) tree = true)
    {f : Fin (2 * k + 3) → V} (hf : OddMid.Cyc G S f)
    (hno : ¬ OddMid.HasC G S (2 * k + 1))
    {x : V} (hxS : x ∈ S) (hx_notC : x ∉ OddMid.verts f)
    (hxdeg : r ≤ OddMid.deg G (OddMid.verts f) x) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * k + 3) + H := by
  let ℓ := 2 * k + 3
  have hℓpos : 0 < ℓ := by omega
  have hno' : ¬ HasCycleIn G S (2 * k + 1) := fun h => hno (hasCycleIn_iff_hasC.mp h)
  -- Pick an `r`-subset `A₀` of `N_C(x)` indexed on `Fin ℓ`.
  let N_idx : Finset (Fin ℓ) := Finset.univ.filter fun i => G.Adj x (f i)
  have hN_card : N_idx.card = OddMid.deg G (OddMid.verts f) x := by
    unfold OddMid.deg OddMid.verts
    refine Finset.card_bij (fun i _ => f i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => hf.inj h)
      (fun v hv => by
        obtain ⟨hv_img, hxv⟩ := Finset.mem_filter.mp hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv_img
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, rfl⟩)
  obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq (hN_card ▸ hxdeg)
  -- Dihedrally canonicalize `(f, A₀)` -> `(f', A)`!
  obtain ⟨f', A, hf'_inj, hf'_mem, hf'_adj, hf'_img, hA_card, hA_adj, hA_canon⟩ :=
    exists_dihedral_canon (ℓ := ℓ) (by omega) hf.inj hf.mem hf.adj (fun i hi => (Finset.mem_filter.mp (hA₀_sub hi)).2)
  have hxf' : ∀ i, x ≠ f' i := fun i heq =>
    hx_notC (by rw [OddMid.verts, ← hf'_img]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
  let M := maskOfFinset A
  have hM_hi : ∀ j, ℓ ≤ j → M.testBit j = false := by
    intro j hj; dsimp only [M]; rw [testBit_maskOfFinset]; exact decide_eq_false (by rintro ⟨hlt, _⟩; omega)
  have hM_card : (Finset.univ.filter fun i : Fin ℓ => M.testBit i.val = true).card = r := by
    have hEq : (Finset.univ.filter fun i : Fin ℓ => M.testBit i.val = true) = A := by
      ext i
      dsimp only [M]
      rw [Finset.mem_filter, testBit_maskOfFinset, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, hi⟩ => hi, fun hi => ⟨Finset.mem_univ _, i.isLt, hi⟩⟩
    rw [hEq, hA_card, hA₀_card]
  have hM_adj : ∀ i : Fin ℓ, M.testBit i.val = true → G.Adj x (f' i) := by
    intro i hi; dsimp only [M] at hi; rw [testBit_maskOfFinset] at hi
    obtain ⟨_, h⟩ := of_decide_eq_true hi
    exact hA_adj i h
  -- Main structural induction on `tree` proving `(presentChords f').card ≤ H`!
  have hind : ∀ (tr : CondEnum) (chosen cpop avail : ℕ),
      cpop = popCount ℓ chosen →
      (∀ i : Fin ℓ, chosen.testBit i.val = true → M.testBit i.val = true) →
      (∀ i : Fin ℓ, M.testBit i.val = true → chosen.testBit i.val = true ∨ avail.testBit i.val = true) →
      chosen &&& avail = 0 →
      chosen >>> ℓ = 0 →
      avail >>> ℓ = 0 →
      checkCondEnum k H r sExtMasks fPureMasks fExtTries chosen cpop avail tr = true →
      (presentChords (k := k) (G := G) hℓpos f').card ≤ H := by
    intro tr
    induction tr with
    | impossible =>
      intro chosen cpop avail hcpop hch_sub hcov hdisj _ _ hok
      simp only [checkCondEnum, decide_eq_true_eq] at hok
      rw [hcpop, popCount_eq_card, popCount_eq_card] at hok
      have hsub : (Finset.univ.filter fun i : Fin ℓ => M.testBit i.val = true) ⊆
          (Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true) ∪
          (Finset.univ.filter fun i : Fin ℓ => avail.testBit i.val = true) := by
        intro i hi; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hcov i (Finset.mem_filter.mp hi).2 with h | h
        · exact .inl ⟨Finset.mem_univ _, h⟩
        · exact .inr ⟨Finset.mem_univ _, h⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hM_card] at hle
      exact (Nat.not_lt_of_ge hle hok).elim
    | skipNonCanon refl t =>
      intro chosen cpop avail hcpop hch_sub hcov _ hch_hi hav_hi hok
      simp only [checkCondEnum, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨htℓ, hlt⟩ := hok
      have hch_hi' : ∀ j, ℓ ≤ j → chosen.testBit j = false := by
        intro j hj
        have := congrArg (fun z => z.testBit (j - ℓ)) hch_hi
        rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' hj, Nat.zero_testBit] at this
      have hav_hi' : ∀ j, ℓ ≤ j → avail.testBit j = false := by
        intro j hj
        have := congrArg (fun z => z.testBit (j - ℓ)) hav_hi
        rwa [Nat.testBit_shiftRight, Nat.add_sub_cancel' hj, Nat.zero_testBit] at this
      have hch_le : chosen ≤ M := by
        apply le_of_testBit_imp; intro j hj
        by_cases hjl : j < ℓ
        · exact hch_sub ⟨j, hjl⟩ hj
        · rw [hch_hi' j (by omega)] at hj; cases hj
      let sup := if cpop == r then chosen else chosen ||| avail
      have hsup_hi : ∀ j, ℓ ≤ j → sup.testBit j = false := by
        intro j hj; dsimp only [sup]; split_ifs
        · exact hch_hi' j hj
        · rw [Nat.testBit_or, hch_hi' j hj, hav_hi' j hj]; rfl
      have hM_sub_sup : ∀ j < ℓ, M.testBit j = true → sup.testBit j = true := by
        intro j hj hMj
        dsimp only [sup]; split_ifs with hcr
        · -- `cpop = r`, so `chosen` and `M` have the same cardinality `r` and `chosen ⊆ M` => `chosen = M`!
          have hce : (Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true) =
              (Finset.univ.filter fun i : Fin ℓ => M.testBit i.val = true) := by
            apply Finset.eq_of_subset_of_card_le
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch_sub i (Finset.mem_filter.mp hi).2⟩
            · rw [hM_card, ← popCount_eq_card, ← hcpop, beq_iff_eq.mp hcr]
          have hmem : (⟨j, hj⟩ : Fin ℓ) ∈ Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true := by
            rw [hce]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMj⟩
          exact (Finset.mem_filter.mp hmem).2
        · rw [Nat.testBit_or, Bool.or_eq_true]; exact hcov ⟨j, hj⟩ hMj
      unfold isCanonMask at hA_canon; rw [Bool.and_eq_true] at hA_canon
      have hge : M ≤ rotLeftFast ℓ (if refl then revMask ℓ sup else sup) t := by
        cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := checkRotGe_le ℓ M hA_canon.1 t htℓ
          rw [← rotLeftFast_eq_rotLeft htℓ hM_hi] at h1
          exact h1.trans (rotLeftFast_mono htℓ hM_hi hsup_hi hM_sub_sup)
        · simp only [↓reduceIte]
          have h1 := checkRotGe_le ℓ (revMask ℓ M) hA_canon.2 t htℓ
          rw [← rotLeftFast_eq_rotLeft htℓ (fun _ hj => revMask_hi hj)] at h1
          exact h1.trans (rotLeftFast_mono htℓ (fun _ hj => revMask_hi hj) (fun _ hj => revMask_hi hj) (fun j _ h => revMask_bit_imp hM_sub_sup j h))
      change rotLeftFast ℓ (if refl then revMask ℓ sup else sup) t < chosen at hlt
      omega
    | leaf gMaskLit pairs groups =>
      intro chosen cpop avail hcpop hch_sub _ _ hch_hi _ hok
      simp only [checkCondEnum, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨hcr, hglen⟩, hpairs⟩, hgmask⟩, hcovAll⟩, hgrps⟩ := hok
      -- Since `cpop = r` and `chosen ⊆ M` and `|M| = r`, every bit of `chosen` is in `M` (so `hch_adj` holds!).
      have hch_adj : ∀ i : Fin ℓ, chosen.testBit i.val = true → G.Adj x (f' i) :=
        fun i hi => hM_adj i (hch_sub i hi)
      -- Every `c ∈ presentChords f'` must lie in `gMaskLit = condGroupsMask groups`!
      have hall_in_groups : ∀ c ∈ presentChords (k := k) (G := G) hℓpos f',
          ∃ g ∈ groups, c ∈ condGroupMembers g := by
        intro c hcP
        have hc_lt : c < (k - 1) * ℓ := ((mem_presentChords_iff hℓpos f' c).mp hcP).1
        rcases checkAllCovered_sound hcovAll (fun p hp => (hpairs p hp).1.1.1) c hc_lt with hin | ⟨⟨a, d⟩, had_mem, hblk⟩
        · rw [← hgmask] at hin; exact (testBit_condGroupsMask_iff groups c).mp hin
        · have had_ok := hpairs (a, d) had_mem
          obtain ⟨⟨⟨ha, hd⟩, hca⟩, hcad⟩ := had_ok
          obtain ⟨h0, h1⟩ := ext_rot_adj hℓpos ha hd (hch_adj ⟨a, ha⟩ hca) (hch_adj ⟨(a + d) % ℓ, Nat.mod_lt _ hℓpos⟩ hcad)
          exact (hSExt (rotCycle_inj hℓpos hf'_inj a) (fun _ => hf'_mem _) (rotCycle_adj hℓpos hf'_adj a)
            hno' hxS (fun _ => hxf' _) d hd h0 h1 _ hblk (shiftCid_mem_presentChords' hℓpos ha hcP)).elim
      -- Each group contains ≤ 1 chord from `presentChords f'`, so `(presentChords f').card ≤ groups.length ≤ H`!
      have hgrp_card : ∀ g ∈ groups, ((presentChords (k := k) (G := G) hℓpos f').filter (· ∈ condGroupMembers g)).card ≤ 1 := by
        intro g hg
        rw [Finset.card_le_one]
        intro c1 hc1 c2 hc2
        by_contra hne
        obtain ⟨hc1P, hc1g⟩ := Finset.mem_filter.mp hc1
        obtain ⟨hc2P, hc2g⟩ := Finset.mem_filter.mp hc2
        exact checkCondGroup_pairwise hk hf'_inj hf'_mem hf'_adj hno' hxS hxf' hch_adj hFPure hFExt (hgrps g hg)
          c1 hc1g c2 hc2g hne ⟨hc1P, hc2P⟩
      have hsub : presentChords (k := k) (G := G) hℓpos f' ⊆
          (List.finRange groups.length).toFinset.biUnion fun idx =>
            (presentChords (k := k) (G := G) hℓpos f').filter (· ∈ condGroupMembers groups[idx.val]) := by
        intro c hcP
        obtain ⟨g, hg_mem, hcg⟩ := hall_in_groups c hcP
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg_mem
        refine Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, by simp, Finset.mem_filter.mpr ⟨hcP, hcg⟩⟩
      calc (presentChords (k := k) (G := G) hℓpos f').card
          ≤ ((List.finRange groups.length).toFinset.biUnion fun idx =>
              (presentChords (k := k) (G := G) hℓpos f').filter (· ∈ condGroupMembers groups[idx.val])).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ idx ∈ (List.finRange groups.length).toFinset,
              ((presentChords (k := k) (G := G) hℓpos f').filter (· ∈ condGroupMembers groups[idx.val])).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ (List.finRange groups.length).toFinset, 1 :=
            Finset.sum_le_sum fun idx _ => hgrp_card groups[idx.val] (List.getElem_mem idx.isLt)
        _ = (List.finRange groups.length).toFinset.card := by simp
        _ = groups.length := by rw [List.toFinset_card_of_nodup (List.nodup_finRange _), List.length_finRange]
        _ ≤ H := hglen
    | split v yes no ihYes ihNo =>
      intro chosen cpop avail hcpop hch_sub hcov hdisj hch_hi hav_hi hok
      simp only [checkCondEnum, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hvℓ, hvav⟩, hno_ok⟩, hyes_part⟩ := hok
      have hv_not_ch : chosen.testBit v = false := by
        have h0 := congrArg (fun z => z.testBit v) hdisj
        rwa [Nat.testBit_and, hvav, Bool.and_true, Nat.zero_testBit] at h0
      by_cases hvm : M.testBit v = true
      · -- `v ∈ A`, so `cpop < r` (since `chosen ⊆ M \ {v}`!) and `yes` branch applies!
        have hcpop_lt : cpop < r := by
          rw [hcpop, popCount_eq_card]
          have hss : (Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true) ⊂
              (Finset.univ.filter fun i : Fin ℓ => M.testBit i.val = true) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch_sub i (Finset.mem_filter.mp hi).2⟩, ?_⟩
            intro heq
            have : (⟨v, hvℓ⟩ : Fin ℓ) ∈ Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩
            rw [(Finset.mem_filter.mp this).2] at hv_not_ch; cases hv_not_ch
          have := Finset.card_lt_card hss; omega
        have hne_r : (cpop == r) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hne_r] at hyes_part; simp only [Bool.false_eq_true, ↓reduceIte] at hyes_part
        refine ihYes (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (gap4Forb ℓ v)) ?_ ?_ ?_ ?_ ?_ ?_ hyes_part
        · rw [hcpop, popCount_eq_card, popCount_eq_card]
          have heq : (Finset.univ.filter fun i : Fin ℓ => (chosen ||| (1 <<< v)).testBit i.val = true) =
              insert ⟨v, hvℓ⟩ (Finset.univ.filter fun i : Fin ℓ => chosen.testBit i.val = true) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Nat.testBit_or, Bool.or_eq_true, testBit_pow_iff, Fin.ext_iff]; tauto
          rw [heq, Finset.card_insert_of_notMem (by simp [hv_not_ch])]
        · intro i hi
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_pow_iff] at hi
          rcases hi with hc | hiv
          · exact hch_sub i hc
          · exact hiv ▸ hvm
        · intro i hMi
          rcases hcov i hMi with hc | ha
          · left; rw [Nat.testBit_or, hc]; rfl
          · by_cases hiv : i.val = v
            · left; rw [Nat.testBit_or, (testBit_pow_iff v i.val).mpr hiv]; simp
            · right; rw [testBit_bitDiff, ha, Bool.true_and, Bool.not_eq_true']
              apply Bool.eq_false_iff.mpr; intro hgap
              unfold gap4Forb at hgap
              simp only [Nat.testBit_or, Bool.or_eq_true, testBit_pow_iff] at hgap
              rcases hgap with (h1 | h2) | h3
              · exact hiv h1
              · exact exterior_gap4_forbidden hk hf'_inj hf'_mem hf'_adj hno' hxS hxf'
                  (hM_adj ⟨v, hvℓ⟩ hvm) (hM_adj i hMi) h2
              · have hv_eq : v = (i.val + 4) % ℓ := by
                  rw [h3, Nat.mod_add_mod, show v + ℓ - 4 + 4 = v + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hvℓ]
                exact exterior_gap4_forbidden hk hf'_inj hf'_mem hf'_adj hno' hxS hxf'
                  (hM_adj i hMi) (hM_adj ⟨v, hvℓ⟩ hvm) hv_eq
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_or, testBit_bitDiff, Nat.zero_testBit]
          have hd0 : (chosen &&& avail).testBit j = false := by rw [hdisj, Nat.zero_testBit]
          rw [Nat.testBit_and] at hd0
          by_cases hjv : j = v
          · subst j
            have hg : (gap4Forb ℓ v).testBit v = true := by
              unfold gap4Forb; rw [Nat.testBit_or, Nat.testBit_or, (testBit_pow_iff v v).mpr rfl]; rfl
            rw [hg]; simp
          · have hf : (1 <<< v).testBit j = false := Bool.eq_false_iff.mpr fun h => hjv ((testBit_pow_iff v j).mp h)
            rw [hf, Bool.or_false]
            rw [← Bool.and_assoc, hd0, Bool.false_and]
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.zero_testBit]
          have h1 : chosen.testBit (ℓ + j) = false := by
            have := congrArg (fun z => z.testBit j) hch_hi; rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
          have h2 : (1 <<< v).testBit (ℓ + j) = false := Bool.eq_false_iff.mpr fun h => by
            have := (testBit_pow_iff v (ℓ + j)).mp h; omega
          rw [h1, h2]; rfl
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_shiftRight, testBit_bitDiff, Nat.zero_testBit]
          have h1 : avail.testBit (ℓ + j) = false := by
            have := congrArg (fun z => z.testBit j) hav_hi; rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
          rw [h1]; rfl
      · -- `v ∉ A`, so `no` branch applies!
        refine ihNo chosen cpop (avail - (1 <<< v)) hcpop hch_sub ?_ ?_ hch_hi ?_ hno_ok
        · intro i hMi
          rcases hcov i hMi with hc | ha
          · exact .inl hc
          · right; rw [testBit_sub_pow avail v i.val hvav, ha, Bool.true_and, decide_eq_true_eq]
            intro hiv; exact hvm (hiv ▸ hMi)
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, testBit_sub_pow avail v j hvav, Nat.zero_testBit]
          have hd0 : (chosen &&& avail).testBit j = false := by rw [hdisj, Nat.zero_testBit]
          rw [Nat.testBit_and] at hd0
          rw [← Bool.and_assoc, hd0, Bool.false_and]
        · apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_shiftRight, testBit_sub_pow avail v (ℓ + j) hvav, Nat.zero_testBit]
          have h1 : avail.testBit (ℓ + j) = false := by
            have := congrArg (fun z => z.testBit j) hav_hi; rwa [Nat.testBit_shiftRight, Nat.zero_testBit] at this
          rw [h1]; rfl
  have hpres_le := hind tree 0 0 ((1 <<< ℓ) - 1)
    (by rw [popCount_eq_card]; simp)
    (fun i hi => by simp at hi)
    (fun i _ => .inr (by rw [testBit_fullMask_iff]; exact decide_eq_true i.isLt))
    (by simp) (by simp)
    (by apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_shiftRight, testBit_fullMask_iff, Nat.zero_testBit]; exact decide_eq_false (by omega))
    htree
  have hcard_eq := presentChords_card (m := 1) hk le_rfl hf'_inj hf'_mem hf'_adj
    (fun u hu1 hu2 => by rw [show u = k by omega]; exact hno')
  rw [OddMid.verts, ← localEdges_eq_edges, ← hf'_img]
  omega

#check cond7_bound_of_cert
#print axioms cond7_bound_of_cert
end OddMidCond7
