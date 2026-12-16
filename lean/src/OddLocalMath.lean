import Mathlib

/-!
# Pure-Math Local Cycle, Chord, Attachment, and Zarankiewicz Bounds (General `k ≥ 3`)

1. `disjoint_shadow_bound`: For any `B ⊆ Fin ℓ` avoiding cyclic differences `{2, ..., m + 1}`,
   `B.card + (m + 1) * ((B.card + 1) / 2) ≤ ℓ` (hence `(m + 3) * B.card ≤ 2 * ℓ`).
2. `step2_mask_bound`: For any exterior vertex `x` outside an odd cycle `C_ℓ` (`ℓ = 2k + 1 + 2m`,
   `m ≥ 1`) in a graph avoiding odd cycles of lengths `2k + 1, ..., ℓ - 2`, its attachment count
   `i = deg_C(x)` satisfies `i + (m + 1) * ((i + 1) / 2) ≤ ℓ`.
3. `spacing_chord_bound` & `chord_quota_pigeonhole`: Every chord of `C_ℓ` has even-arc length
   `r ∈ {2, 4, ..., 2k - 2}`, each class `S_r` avoids cyclic differences `{2, ..., m + 1}`,
   classes with `r ≤ m + 1` have `|S_r| ≤ 2`, and total chords satisfy
   `h ≤ 2 * s + (k - 1 - s) * (2 * ℓ / (m + 3))` where `s = min (k - 1) ((m + 1) / 2)`.
4. `zarankiewicz_bound`: Exact single-vertex deletion DP bound for bipartite `SeedFree` graphs.
5. `k12_conditional_combine`: Exact conditional combination for `(k = 12, ℓ = 27, u ≥ 22)`.
-/

open SimpleGraph Finset

namespace OddMidLocal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

def step {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def orderedEdgesIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

def edges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  orderedEdgesIn G S / 2

def deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

def Ind {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def HasCycleIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (step i))

/-- Helper: modular addition of natural offsets on `Fin ℓ`. -/
def shift {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (d : ℕ) : Fin ℓ :=
  ⟨(a.val + d) % ℓ, Nat.mod_lt _ hℓ⟩

lemma shift_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) : shift hℓ a 0 = a := by
  apply Fin.ext; simp [shift, Nat.mod_eq_of_lt a.isLt]

lemma shift_add {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (d₁ d₂ : ℕ) :
    shift hℓ (shift hℓ a d₁) d₂ = shift hℓ a (d₁ + d₂) := by
  apply Fin.ext
  change ((a.val + d₁) % ℓ + d₂) % ℓ = (a.val + (d₁ + d₂)) % ℓ
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma step_eq_shift_one {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) : step a = shift hℓ a 1 := rfl

lemma shift_mod {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (d : ℕ) :
    shift hℓ a (d % ℓ) = shift hℓ a d := by
  apply Fin.ext
  change (a.val + d % ℓ) % ℓ = (a.val + d) % ℓ
  rw [Nat.add_mod_mod]

lemma shift_inj_of_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) {d₁ d₂ : ℕ}
    (h1 : d₁ < ℓ) (h2 : d₂ < ℓ) (heq : shift hℓ a d₁ = shift hℓ a d₂) : d₁ = d₂ := by
  have hv := congrArg Fin.val heq
  change (a.val + d₁) % ℓ = (a.val + d₂) % ℓ at hv
  have ha := a.isLt
  have mod_split : ∀ x, x < ℓ → (a.val + x) % ℓ = if a.val + x < ℓ then a.val + x else a.val + x - ℓ := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [mod_split d₁ h1, mod_split d₂ h2] at hv
  split_ifs at hv <;> omega

lemma cyclic_dist_shift {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : Fin ℓ) :
    shift hℓ a ((b.val + ℓ - a.val) % ℓ) = b := by
  apply Fin.ext
  change (a.val + (b.val + ℓ - a.val) % ℓ) % ℓ = b.val
  rw [Nat.add_mod_mod]
  have ha := a.isLt; have hb := b.isLt
  have : a.val + (b.val + ℓ - a.val) = b.val + ℓ := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma cyclic_dist_eq_zero_iff {ℓ : ℕ} (a b : Fin ℓ) :
    (b.val + ℓ - a.val) % ℓ = 0 ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h
    apply Fin.ext
    by_cases hle : a.val ≤ b.val
    · have : b.val + ℓ - a.val = (b.val - a.val) + ℓ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    have : a.val + ℓ - a.val = ℓ := by omega
    rw [this, Nat.mod_self]

lemma cyclic_dist_symm {ℓ : ℕ} (a b : Fin ℓ) (hne : a ≠ b) :
    (b.val + ℓ - a.val) % ℓ + (a.val + ℓ - b.val) % ℓ = ℓ := by
  have ha := a.isLt; have hb := b.isLt
  have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  by_cases hlt : a.val < b.val
  · have h1 : (b.val + ℓ - a.val) % ℓ = b.val - a.val := by
      have : b.val + ℓ - a.val = (b.val - a.val) + ℓ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + ℓ - b.val) % ℓ = a.val + ℓ - b.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (b.val + ℓ - a.val) % ℓ = b.val + ℓ - a.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (a.val + ℓ - b.val) % ℓ = a.val - b.val := by
      have : a.val + ℓ - b.val = (a.val - b.val) + ℓ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 1. Disjoint Shadow Bound -/

/-- If `B ⊆ Fin ℓ` avoids cyclic differences `{2, ..., m + 1}` (`m ≥ 1`, `m + 2 ≤ ℓ`), then
`B.card + (m + 1) * ((B.card + 1) / 2) ≤ ℓ`. -/
theorem disjoint_shadow_bound {ℓ m : ℕ} (hm : 1 ≤ m) (hℓ : m + 2 ≤ ℓ)
    (B : Finset (Fin ℓ))
    (hforb : ∀ x ∈ B, ∀ y ∈ B, ∀ d : ℕ, 2 ≤ d → d ≤ m + 1 → (x.val + d) % ℓ ≠ y.val) :
    B.card + (m + 1) * ((B.card + 1) / 2) ≤ ℓ := by
  have hℓpos : 0 < ℓ := by omega
  let R : Finset (Fin ℓ) := B.filter (fun x => shift hℓpos x 1 ∉ B)
  -- Step 1: Every `x ∈ B` either lies in `R` or `shift x 1 ∈ R`, hence `B.card ≤ 2 * R.card`.
  have hB_le : B.card ≤ 2 * R.card := by
    let B1 : Finset (Fin ℓ) := B.filter (fun x => shift hℓpos x 1 ∈ B)
    have hsub_R : B1.image (fun x => shift hℓpos x 1) ⊆ R := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxB, hx1B⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx1B, ?_⟩
      intro hx2B
      have := hforb x hxB (shift hℓpos (shift hℓpos x 1) 1) hx2B 2 (by omega) (by omega)
      rw [shift_add] at this
      exact this rfl
    have hinj : Function.Injective (fun x : Fin ℓ => shift hℓpos x 1) := by
      intro a b hab
      have hv := congrArg Fin.val hab
      change (a.val + 1) % ℓ = (b.val + 1) % ℓ at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : a.val + 1 < ℓ <;> by_cases h2 : b.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · have hb' : b.val + 1 = ℓ := by omega
        rw [Nat.mod_eq_of_lt h1, hb', Nat.mod_self] at hv; omega
      · have ha' : a.val + 1 = ℓ := by omega
        rw [ha', Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · exact Fin.ext (by omega)
    have hB1_le : B1.card ≤ R.card := by
      rw [← Finset.card_image_of_injective B1 hinj]
      exact Finset.card_le_card hsub_R
    have hpart : B = R ∪ B1 := by
      ext x; simp only [R, B1, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint R B1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  -- Step 2: Shadow sets `F x = {shift x d | 1 ≤ d ≤ m + 1}` for `x ∈ R` are pairwise disjoint
  -- and disjoint from `B`.
  let F : Fin ℓ → Finset (Fin ℓ) := fun x =>
    (Finset.Icc 1 (m + 1)).image (fun d => shift hℓpos x d)
  have hF_card : ∀ x, (F x).card = m + 1 := by
    intro x
    rw [Finset.card_image_of_injOn]
    · simp
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
      exact shift_inj_of_lt hℓpos x (by omega) (by omega) heq
  have hF_disj_B : ∀ x ∈ R, Disjoint B (F x) := by
    intro x hx
    obtain ⟨hxB, hx1⟩ := Finset.mem_filter.mp hx
    rw [Finset.disjoint_right]
    intro y hyF hyB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hyF
    rw [Finset.mem_Icc] at hd
    by_cases hd1 : d = 1
    · subst hd1; exact hx1 hyB
    · exact hforb x hxB (shift hℓpos x d) hyB d (by omega) hd.2 rfl
  have hF_pair_disj : Set.PairwiseDisjoint (R : Set (Fin ℓ)) F := by
    intro x hx y hy hxy
    change Disjoint (F x) (F y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hzx
    obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hzy
    rw [Finset.mem_Icc] at hd₁ hd₂
    have hxB := (Finset.mem_filter.mp hx).1
    have hx1 := (Finset.mem_filter.mp hx).2
    have hyB := (Finset.mem_filter.mp hy).1
    have hy1 := (Finset.mem_filter.mp hy).2
    -- Compare `d₁` and `d₂`:
    have hv := congrArg Fin.val heq
    change (y.val + d₂) % ℓ = (x.val + d₁) % ℓ at hv
    have shift_diff : ∀ (u v : Fin ℓ) (a b : ℕ), a < b → b ≤ m + 1 →
        (u.val + b) % ℓ = (v.val + a) % ℓ → shift hℓpos u (b - a) = v := by
      intro u v a b hab hb he
      have h1 : shift hℓpos (shift hℓpos u (b - a)) a = shift hℓpos v a := by
        rw [shift_add, Nat.sub_add_cancel hab.le]
        exact Fin.ext he
      have hu' : (shift hℓpos u (b - a)).val = v.val := by
        have h2 := congrArg Fin.val h1
        change ((shift hℓpos u (b - a)).val + a) % ℓ = (v.val + a) % ℓ at h2
        have hlt1 := (shift hℓpos u (b - a)).isLt
        have hlt2 := v.isLt
        have mod_s : ∀ w, w < ℓ → (w + a) % ℓ = if w + a < ℓ then w + a else w + a - ℓ := by
          intro w hw
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [mod_s _ hlt1, mod_s _ hlt2] at h2
        split_ifs at h2 <;> omega
      exact Fin.ext hu'
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · have hsh := shift_diff y x d₁ d₂ hlt hd₂.2 hv
      by_cases hdiff : d₂ - d₁ = 1
      · rw [hdiff] at hsh; exact hy1 (hsh.symm ▸ hxB)
      · exact hforb y hyB x hxB (d₂ - d₁) (by omega) (by omega) (congrArg Fin.val hsh)
    · have hsh : shift hℓpos x d₁ = shift hℓpos y d₁ := heq.symm
      have hv' := congrArg Fin.val hsh
      change (x.val + d₁) % ℓ = (y.val + d₁) % ℓ at hv'
      have hxlt := x.isLt; have hylt := y.isLt
      have mod_s : ∀ w, w < ℓ → (w + d₁) % ℓ = if w + d₁ < ℓ then w + d₁ else w + d₁ - ℓ := by
        intro w hw
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [mod_s _ hxlt, mod_s _ hylt] at hv'
      exact hxy (Fin.ext (by split_ifs at hv' <;> omega))
    · have hsh := shift_diff x y d₂ d₁ hgt hd₁.2 hv.symm
      by_cases hdiff : d₁ - d₂ = 1
      · rw [hdiff] at hsh; exact hx1 (hsh.symm ▸ hyB)
      · exact hforb x hxB y hyB (d₁ - d₂) (by omega) (by omega) (congrArg Fin.val hsh)
  have hunion_disj : Disjoint B (R.biUnion F) := by
    rw [Finset.disjoint_biUnion_right]
    exact hF_disj_B
  have hcard_le : (B ∪ R.biUnion F).card ≤ ℓ := by
    simpa using Finset.card_le_univ (B ∪ R.biUnion F)
  rw [Finset.card_union_of_disjoint hunion_disj, Finset.card_biUnion hF_pair_disj] at hcard_le
  have hsum : ∑ x ∈ R, (F x).card = R.card * (m + 1) := by
    rw [Finset.sum_congr rfl (fun x _ => hF_card x), Finset.sum_const, smul_eq_mul]
  rw [hsum] at hcard_le
  have hceil : (B.card + 1) / 2 ≤ R.card := by omega
  have hmul : (m + 1) * ((B.card + 1) / 2) ≤ R.card * (m + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right (m + 1) hceil
  omega

theorem disjoint_shadow_div {ℓ m : ℕ} (hm : 1 ≤ m) (hℓ : m + 2 ≤ ℓ)
    (B : Finset (Fin ℓ))
    (hforb : ∀ x ∈ B, ∀ y ∈ B, ∀ d : ℕ, 2 ≤ d → d ≤ m + 1 → (x.val + d) % ℓ ≠ y.val) :
    (m + 3) * B.card ≤ 2 * ℓ := by
  have h := disjoint_shadow_bound hm hℓ B hforb
  have h2 : B.card ≤ 2 * ((B.card + 1) / 2) := by omega
  nlinarith

/-! ## 2. Step-2 Exterior Mask Bound (`step2_mask_bound`) -/

/-- If `x ∉ image f` has two neighbors on an odd cycle `C_ℓ` at even cyclic distance
`2c` with `2 ≤ c ≤ m + 1`, then `S` contains an odd cycle of length `ℓ - 2c + 2 ∈ [2k + 1, ℓ - 2]`. -/
lemma exterior_even_gap_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {k m : ℕ} (hk : 2 ≤ k) (_hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {x : V} (hxS : x ∈ S) (hxC : x ∉ Finset.univ.image f)
    {i j : Fin (2 * k + 1 + 2 * m)} {c : ℕ} (hc1 : 2 ≤ c) (hc2 : c ≤ m + 1)
    (hxi : G.Adj x (f i)) (hxj : G.Adj x (f j))
    (hdist : (i.val + 2 * c) % (2 * k + 1 + 2 * m) = j.val) :
    HasCycleIn G S (2 * k + 1 + 2 * m - 2 * c + 2) := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  let L := ℓ - 2 * c + 2
  have hL_ge : 2 * k + 1 ≤ L := by omega
  have h2c_lt : 2 * c < ℓ := by omega
  let g : Fin L → V := fun t =>
    if t.val = 0 then x
    else f (shift hℓpos j (t.val - 1))
  have hj_eq : shift hℓpos i (2 * c) = j := Fin.ext hdist
  refine ⟨g, ?_, ?_, ?_⟩
  · -- Injectivity
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · exfalso
      simp only [g, if_pos ha0, if_neg hb0] at hab
      exact hxC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)
    · exfalso
      simp only [g, if_neg ha0, if_pos hb0] at hab
      exact hxC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)
    · simp only [g, if_neg ha0, if_neg hb0] at hab
      have hsh := hf_inj hab
      have h1 : a.val - 1 < ℓ := by have := a.isLt; omega
      have h2 : b.val - 1 < ℓ := by have := b.isLt; omega
      have heq := shift_inj_of_lt hℓpos j h1 h2 hsh
      exact Fin.ext (by omega)
  · -- Membership in `S`
    intro t
    dsimp [g]; split_ifs
    · exact hxS
    · exact hf_mem _
  · -- Adjacency
    intro t
    have hLpos : 0 < L := by omega
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % L = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [g, if_pos ht0, if_neg (show (step t).val ≠ 0 by omega), hst]
      rw [show 1 - 1 = 0 from rfl, shift_zero]
      exact hxj
    · by_cases htlast : t.val + 1 = L
      · have hst : (step t).val = 0 := by
          change (t.val + 1) % L = 0; rw [htlast, Nat.mod_self]
        simp only [g, if_neg ht0, if_pos hst]
        have hi_eq : shift hℓpos j (t.val - 1) = i := by
          rw [← hj_eq, shift_add]
          have hsum : 2 * c + (t.val - 1) = ℓ := by omega
          rw [hsum]; apply Fin.ext
          change (i.val + ℓ) % ℓ = i.val
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [hi_eq]; exact hxi.symm
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % L = t.val + 1
          exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
        simp only [g, if_neg ht0, if_neg (show (step t).val ≠ 0 by omega), hst]
        have hstep_sh : shift hℓpos j (t.val + 1 - 1) = step (shift hℓpos j (t.val - 1)) := by
          rw [step_eq_shift_one hℓpos, shift_add]
          congr 1; omega
        rw [hstep_sh]
        exact hf_adj _

/-- Pure-math step-2 exterior mask bound: `i + (m + 1) * ((i + 1) / 2) ≤ ℓ`. -/
theorem step2_mask_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ t : ℕ, k ≤ t → t < k + m → ¬ HasCycleIn G S (2 * t + 1))
    {x : V} (hxS : x ∈ S) (hxC : x ∉ Finset.univ.image f) :
    let A := Finset.univ.filter (fun i : Fin (2 * k + 1 + 2 * m) => G.Adj x (f i))
    A.card + (m + 1) * ((A.card + 1) / 2) ≤ 2 * k + 1 + 2 * m := by
  intro A
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  -- Pull back `A` along the bijection `j ↦ 2 * j mod ℓ` (since `ℓ` is odd).
  let dbl : Fin ℓ → Fin ℓ := fun j => ⟨(2 * j.val) % ℓ, Nat.mod_lt _ hℓpos⟩
  have hdbl_inj : Function.Injective dbl := by
    intro a b hab
    have hv := congrArg Fin.val hab
    change (2 * a.val) % ℓ = (2 * b.val) % ℓ at hv
    have ha := a.isLt; have hb := b.isLt
    have mod2 : ∀ w, w < ℓ → (2 * w) % ℓ = if 2 * w < ℓ then 2 * w else 2 * w - ℓ := by
      intro w hw
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [mod2 a.val ha, mod2 b.val hb] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hdbl_bij : Function.Bijective dbl := Finite.injective_iff_bijective.mp hdbl_inj
  let B : Finset (Fin ℓ) := Finset.univ.filter (fun j => dbl j ∈ A)
  have hcard : B.card = A.card := by
    have himg : B.image dbl = A := by
      ext y
      simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hy; obtain ⟨j, rfl⟩ := hdbl_bij.2 y; exact ⟨j, hy, rfl⟩
    rw [← himg, Finset.card_image_of_injective B hdbl_inj]
  rw [← hcard]
  apply disjoint_shadow_bound hm (by omega : m + 2 ≤ ℓ) B
  intro a ha b hb d hd1 hd2 hmod
  have haA : G.Adj x (f (dbl a)) := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
  have hbA : G.Adj x (f (dbl b)) := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
  have h2mod : ((dbl a).val + 2 * d) % ℓ = (dbl b).val := by
    change ((2 * a.val) % ℓ + 2 * d) % ℓ = (2 * b.val) % ℓ
    rw [Nat.mod_add_mod, show 2 * a.val + 2 * d = 2 * (a.val + d) by omega,
        Nat.mul_mod, hmod, Nat.mod_eq_of_lt (show 2 < ℓ by omega)]
  have hcyc := exterior_even_gap_cycle hk hm hf_inj hf_mem hf_adj hxS hxC hd1 hd2 haA hbA h2mod
  have hlen : ℓ - 2 * d + 2 = 2 * (k + m + 1 - d) + 1 := by omega
  rw [hlen] at hcyc
  exact hno (k + m + 1 - d) (by omega) (by omega) hcyc

/-! ## 3. General Chord Spacing Bound (`spacing_chord_bound`) -/

/-- A single chord of even length `r` (`2k ≤ r ≤ ℓ - 3`) directly creates an odd cycle of length
`r + 1 ∈ [2k + 1, ℓ - 2]`. -/
lemma single_chord_forbidden_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {a : Fin ℓ} {r : ℕ} (_hr1 : 2 ≤ r) (hr2 : r + 1 < ℓ)
    (hadj : G.Adj (f a) (f (shift (by omega) a r))) :
    HasCycleIn G S (r + 1) := by
  have hℓpos : 0 < ℓ := by omega
  let g : Fin (r + 1) → V := fun t => f (shift hℓpos a t.val)
  refine ⟨g, ?_, fun t => hf_mem _, ?_⟩
  · intro x y hxy
    exact Fin.ext (shift_inj_of_lt hℓpos a (by omega) (by omega) (hf_inj hxy))
  · intro t
    by_cases hlast : t.val = r
    · have hst : (step t).val = 0 := by
        change (t.val + 1) % (r + 1) = 0; rw [hlast, Nat.mod_self]
      dsimp [g]
      rw [hlast, hst, shift_zero]
      exact hadj.symm
    · have hst : (step t).val = t.val + 1 := by
        change (t.val + 1) % (r + 1) = t.val + 1
        exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
      dsimp [g]
      rw [hst, show shift hℓpos a (t.val + 1) = step (shift hℓpos a t.val) by
        rw [step_eq_shift_one hℓpos, shift_add]]
      exact hf_adj _

/-- Crossing chords of equal even length `r` at cyclic start distance `d` (`2 ≤ d < r`, `r + d < ℓ`)
form a simple cycle of length `ℓ - 2 * d + 2`. -/
lemma crossing_chords_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {ℓ r d : ℕ} (hd1 : 2 ≤ d) (hdr : d < r) (hrd : r + d < ℓ)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {a : Fin ℓ}
    (h1 : G.Adj (f a) (f (shift (by omega) a r)))
    (h2 : G.Adj (f (shift (by omega) a d)) (f (shift (by omega) a (d + r)))) :
    HasCycleIn G S (ℓ - 2 * d + 2) := by
  have hℓpos : 0 < ℓ := by omega
  set L := ℓ - 2 * d + 2
  have hLpos : 0 < L := by omega
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ r - d + 1 then r + 1 - t
    else t + 2 * d - 2
  have hoff_lt : ∀ t < L, off t < ℓ := by
    intro t ht; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t₁ < L, ∀ t₂ < L, off t₁ = off t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp [off] at heq
    split_ifs at heq <;> omega
  let g : Fin L → V := fun t => f (shift hℓpos a (off t.val))
  refine ⟨g, ?_, fun t => hf_mem _, ?_⟩
  · intro x y hxy
    exact Fin.ext (hoff_inj x.val x.isLt y.val y.isLt
      (shift_inj_of_lt hℓpos a (hoff_lt x.val x.isLt) (hoff_lt y.val y.isLt) (hf_inj hxy)))
  · intro t
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % L = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      dsimp [g]; rw [ht0, hst]
      have ho0 : off 0 = 0 := rfl
      have ho1 : off 1 = r := by simp only [off, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 ≤ r - d + 1 by omega]; omega
      rw [ho0, ho1, shift_zero]
      exact h1
    · by_cases ht_arc1 : t.val < r - d + 1
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
        dsimp [g]; rw [hst]
        have ho1 : off t.val = r + 1 - t.val := by dsimp [off]; split_ifs <;> omega
        have ho2 : off (t.val + 1) = r - t.val := by dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep : shift hℓpos a (r + 1 - t.val) = step (shift hℓpos a (r - t.val)) := by
          rw [step_eq_shift_one hℓpos, shift_add]; congr 1; omega
        rw [hstep]
        exact (hf_adj _).symm
      · by_cases ht_mid : t.val = r - d + 1
        · have hst : (step t).val = r - d + 2 := by
            change (t.val + 1) % L = r - d + 2; rw [ht_mid]; exact Nat.mod_eq_of_lt (by omega)
          dsimp [g]; rw [ht_mid, hst]
          have ho1 : off (r - d + 1) = d := by dsimp [off]; split_ifs <;> omega
          have ho2 : off (r - d + 2) = d + r := by dsimp [off]; split_ifs <;> omega
          rw [ho1, ho2]
          exact h2
        · by_cases ht_last : t.val + 1 = L
          · have hst : (step t).val = 0 := by
              change (t.val + 1) % L = 0; rw [ht_last, Nat.mod_self]
            dsimp [g]; rw [hst]
            have ho1 : off t.val = ℓ - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off 0 = 0 := rfl
            rw [ho1, ho2, shift_zero]
            have hstep : a = step (shift hℓpos a (ℓ - 1)) := by
              rw [step_eq_shift_one hℓpos, shift_add]
              have : ℓ - 1 + 1 = ℓ := by omega
              rw [this]; apply Fin.ext
              change a.val = (a.val + ℓ) % ℓ
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            conv_rhs => rw [hstep]
            exact hf_adj _
          · have hst : (step t).val = t.val + 1 := by
              change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
            dsimp [g]; rw [hst]
            have ho1 : off t.val = t.val + 2 * d - 2 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off (t.val + 1) = t.val + 2 * d - 1 := by dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep : shift hℓpos a (t.val + 2 * d - 1) = step (shift hℓpos a (t.val + 2 * d - 2)) := by
              rw [step_eq_shift_one hℓpos, shift_add]; congr 1; omega
            rw [hstep]
            exact hf_adj _

/-- Disjoint or endpoint-sharing chords of equal even length `r` (`2 ≤ r ≤ d`, `d + r ≤ ℓ`)
form a simple cycle of length `ℓ - 2 * r + 2`. -/
lemma disjoint_chords_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {ℓ r d : ℕ} (hr1 : 2 ≤ r) (hrd : r ≤ d) (hdrℓ : d + r ≤ ℓ)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {a : Fin ℓ}
    (h1 : G.Adj (f a) (f (shift (by omega) a r)))
    (h2 : G.Adj (f (shift (by omega) a d)) (f (shift (by omega) a (d + r)))) :
    HasCycleIn G S (ℓ - 2 * r + 2) := by
  have hℓpos : 0 < ℓ := by omega
  set L := ℓ - 2 * r + 2
  have hLpos : 0 < L := by omega
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ d - r + 1 then r + t - 1
    else t + 2 * r - 2
  have hoff_lt : ∀ t < L, off t < ℓ := by
    intro t ht; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t₁ < L, ∀ t₂ < L, off t₁ = off t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp [off] at heq
    split_ifs at heq <;> omega
  let g : Fin L → V := fun t => f (shift hℓpos a (off t.val))
  refine ⟨g, ?_, fun t => hf_mem _, ?_⟩
  · intro x y hxy
    exact Fin.ext (hoff_inj x.val x.isLt y.val y.isLt
      (shift_inj_of_lt hℓpos a (hoff_lt x.val x.isLt) (hoff_lt y.val y.isLt) (hf_inj hxy)))
  · intro t
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by
        change (t.val + 1) % L = 1; rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      dsimp [g]; rw [ht0, hst]
      have ho0 : off 0 = 0 := rfl
      have ho1 : off 1 = r := by simp only [off, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 ≤ d - r + 1 by omega]; omega
      rw [ho0, ho1, shift_zero]
      exact h1
    · by_cases ht_arc1 : t.val < d - r + 1
      · have hst : (step t).val = t.val + 1 := by
          change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
        dsimp [g]; rw [hst]
        have ho1 : off t.val = r + t.val - 1 := by dsimp [off]; split_ifs <;> omega
        have ho2 : off (t.val + 1) = r + t.val := by dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep : shift hℓpos a (r + t.val) = step (shift hℓpos a (r + t.val - 1)) := by
          rw [step_eq_shift_one hℓpos, shift_add]; congr 1; omega
        rw [hstep]
        exact hf_adj _
      · by_cases ht_mid : t.val = d - r + 1
        · by_cases htouch : d + r = ℓ
          · have hst : (step t).val = 0 := by
              change (t.val + 1) % L = 0
              have : t.val + 1 = L := by omega
              rw [this, Nat.mod_self]
            dsimp [g]; rw [ht_mid, hst]
            have ho1 : off (d - r + 1) = d := by dsimp [off]; split_ifs <;> omega
            have ho2 : off 0 = 0 := rfl
            rw [ho1, ho2, shift_zero]
            have hwrap : shift hℓpos a (d + r) = a := by
              rw [htouch]; apply Fin.ext
              change (a.val + ℓ) % ℓ = a.val
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            rwa [hwrap] at h2
          · have hst : (step t).val = d - r + 2 := by
              change (t.val + 1) % L = d - r + 2; rw [ht_mid]; exact Nat.mod_eq_of_lt (by omega)
            dsimp [g]; rw [ht_mid, hst]
            have ho1 : off (d - r + 1) = d := by dsimp [off]; split_ifs <;> omega
            have ho2 : off (d - r + 2) = d + r := by dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            exact h2
        · by_cases ht_last : t.val + 1 = L
          · have hst : (step t).val = 0 := by
              change (t.val + 1) % L = 0; rw [ht_last, Nat.mod_self]
            dsimp [g]; rw [hst]
            have ho1 : off t.val = ℓ - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off 0 = 0 := rfl
            rw [ho1, ho2, shift_zero]
            have hstep : a = step (shift hℓpos a (ℓ - 1)) := by
              rw [step_eq_shift_one hℓpos, shift_add]
              have : ℓ - 1 + 1 = ℓ := by omega
              rw [this]; apply Fin.ext
              change a.val = (a.val + ℓ) % ℓ
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            conv_rhs => rw [hstep]
            exact hf_adj _
          · have hst : (step t).val = t.val + 1 := by
              change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
            dsimp [g]; rw [hst]
            have ho1 : off t.val = t.val + 2 * r - 2 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off (t.val + 1) = t.val + 2 * r - 1 := by dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep : shift hℓpos a (t.val + 2 * r - 1) = step (shift hℓpos a (t.val + 2 * r - 2)) := by
              rw [step_eq_shift_one hℓpos, shift_add]; congr 1; omega
            rw [hstep]
            exact hf_adj _

/-- Exact per-length chord set `chordSet G f r` of starting indices `a : Fin ℓ` with
`G.Adj (f a) (f (shift a r))`. -/
def chordSet {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (f : Fin ℓ → V) (r : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun a => G.Adj (f a) (f (shift hℓ a r)))

/-- Exact chord count decomposition: in an odd `C_ℓ` avoiding odd cycles `2k + 1, ..., ℓ - 2`,
every chord has unique even-arc length `2 * t` for `1 ≤ t ≤ k - 1`, and
`edges G (univ.image f) = ℓ + ∑ t ∈ Icc 1 (k - 1), (chordSet G f (2 * t)).card`. -/
theorem edges_cycle_eq_add_sum_chords {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ t : ℕ, k ≤ t → t < k + m → ¬ HasCycleIn G S (2 * t + 1)) :
    edges G (Finset.univ.image f) =
      (2 * k + 1 + 2 * m) + ∑ t ∈ Finset.Icc 1 (k - 1),
        (chordSet (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f (2 * t)).card := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  let E : Finset (Fin ℓ × Fin ℓ) := (Finset.univ ×ˢ Finset.univ).filter (fun p => G.Adj (f p.1) (f p.2))
  have hord : orderedEdgesIn G (Finset.univ.image f) = E.card := by
    symm
    unfold orderedEdgesIn
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
         Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, hp'⟩
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (hf_inj heq.1) (hf_inj heq.2)
    · rintro ⟨q₁, q₂⟩ hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq1
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hq2⟩, rfl⟩
  -- Partition `E` into cycle edges (`d = 1` or `d = ℓ - 1`), even-arc chords (`2 ≤ d ≤ ℓ - 2`, even),
  -- and odd-arc chords (`2 ≤ d ≤ ℓ - 2`, odd).
  let dist : Fin ℓ × Fin ℓ → ℕ := fun p => (p.2.val + ℓ - p.1.val) % ℓ
  let E_fwd : Finset (Fin ℓ × Fin ℓ) := E.filter (fun p => dist p = 1)
  let E_bwd : Finset (Fin ℓ × Fin ℓ) := E.filter (fun p => dist p = ℓ - 1)
  let E_even : Finset (Fin ℓ × Fin ℓ) := E.filter (fun p => 2 ≤ dist p ∧ dist p ≤ ℓ - 2 ∧ dist p % 2 = 0)
  let E_odd : Finset (Fin ℓ × Fin ℓ) := E.filter (fun p => 2 ≤ dist p ∧ dist p ≤ ℓ - 2 ∧ dist p % 2 = 1)
  have hdist_pos : ∀ p ∈ E, 1 ≤ dist p ∧ dist p ≤ ℓ - 1 := by
    intro p hp
    have hadj := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
    have hnz : dist p ≠ 0 := fun hz => hne ((cyclic_dist_eq_zero_iff p.1 p.2).mp hz)
    have hlt : dist p < ℓ := Nat.mod_lt _ hℓpos
    omega
  have hpart : E = E_fwd ∪ E_bwd ∪ E_even ∪ E_odd := by
    ext p
    simp only [E_fwd, E_bwd, E_even, E_odd, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hd := hdist_pos p hp
      by_cases h1 : dist p = 1
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · by_cases h2 : dist p = ℓ - 1
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
        · by_cases he : dist p % 2 = 0
          · exact Or.inl (Or.inr ⟨hp, by omega, by omega, he⟩)
          · exact Or.inr ⟨hp, by omega, by omega, by omega⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd_fb : Disjoint E_fwd E_bwd := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_fbe : Disjoint (E_fwd ∪ E_bwd) E_even := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have := (Finset.mem_filter.mp ha).2; omega
    · have := (Finset.mem_filter.mp hb).2; omega
  have hd_fbee : Disjoint (E_fwd ∪ E_bwd ∪ E_even) E_odd := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_union.mp h1a with ha | hb
      · have := (Finset.mem_filter.mp ha).2; omega
      · have := (Finset.mem_filter.mp hb).2; omega
    · have := (Finset.mem_filter.mp h1b).2; omega
  have hE_card : E.card = E_fwd.card + E_bwd.card + E_even.card + E_odd.card := by
    rw [hpart, Finset.card_union_of_disjoint hd_fbee, Finset.card_union_of_disjoint hd_fbe,
        Finset.card_union_of_disjoint hd_fb]
  have hfwd_card : E_fwd.card = ℓ := by
    have hbij : E_fwd = Finset.univ.image (fun a : Fin ℓ => (a, step a)) := by
      ext ⟨a, b⟩
      simp only [E_fwd, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                 Finset.mem_image]
      constructor
      · rintro ⟨_, hd⟩
        refine ⟨a, ?_⟩
        have hb : shift hℓpos a 1 = b := by rw [← hd]; exact cyclic_dist_shift hℓpos a b
        exact Prod.ext rfl hb
      · rintro ⟨a', heq⟩
        have h1 : a' = a := (Prod.mk.inj heq).1
        have h2 : step a' = b := (Prod.mk.inj heq).2
        subst h1; subst h2
        refine ⟨hf_adj a', ?_⟩
        change ((a'.val + 1) % ℓ + ℓ - a'.val) % ℓ = 1
        have ha := a'.isLt
        by_cases hlt : a'.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hlt]
          have : a'.val + 1 + ℓ - a'.val = 1 + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have ha' : a'.val + 1 = ℓ := by omega
          rw [ha', Nat.mod_self]
          have : 0 + ℓ - a'.val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hbwd_card : E_bwd.card = E_fwd.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, hdp⟩ := Finset.mem_filter.mp hp
      have hadj := (Finset.mem_filter.mp hpE).2
      have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl _ (h ▸ hadj)
      have hsum := cyclic_dist_symm p.1 p.2 hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩
      change (p.1.val + ℓ - p.2.val) % ℓ = 1
      change (p.2.val + ℓ - p.1.val) % ℓ = ℓ - 1 at hdp
      omega
    · intro p₁ _ p₂ _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq
      obtain ⟨hqE, hdq⟩ := Finset.mem_filter.mp hq
      have hadj := (Finset.mem_filter.mp hqE).2
      have hne : q.1 ≠ q.2 := fun h => G.loopless.irrefl _ (h ▸ hadj)
      have hsum := cyclic_dist_symm q.1 q.2 hne
      refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩, rfl⟩
      change (q.1.val + ℓ - q.2.val) % ℓ = ℓ - 1
      change (q.2.val + ℓ - q.1.val) % ℓ = 1 at hdq
      omega
  have hodd_card : E_odd.card = E_even.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, h1, h2, h3⟩ := Finset.mem_filter.mp hp
      have hadj := (Finset.mem_filter.mp hpE).2
      have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl _ (h ▸ hadj)
      have hsum := cyclic_dist_symm p.1 p.2 hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩
      change 2 ≤ (p.1.val + ℓ - p.2.val) % ℓ ∧ (p.1.val + ℓ - p.2.val) % ℓ ≤ ℓ - 2 ∧
             ((p.1.val + ℓ - p.2.val) % ℓ) % 2 = 0
      change 2 ≤ (p.2.val + ℓ - p.1.val) % ℓ at h1
      change (p.2.val + ℓ - p.1.val) % ℓ ≤ ℓ - 2 at h2
      change ((p.2.val + ℓ - p.1.val) % ℓ) % 2 = 1 at h3
      omega
    · intro p₁ _ p₂ _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq
      obtain ⟨hqE, h1, h2, h3⟩ := Finset.mem_filter.mp hq
      have hadj := (Finset.mem_filter.mp hqE).2
      have hne : q.1 ≠ q.2 := fun h => G.loopless.irrefl _ (h ▸ hadj)
      have hsum := cyclic_dist_symm q.1 q.2 hne
      refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, ?_⟩, rfl⟩
      change 2 ≤ (q.1.val + ℓ - q.2.val) % ℓ ∧ (q.1.val + ℓ - q.2.val) % ℓ ≤ ℓ - 2 ∧
             ((q.1.val + ℓ - q.2.val) % ℓ) % 2 = 1
      change 2 ≤ (q.2.val + ℓ - q.1.val) % ℓ at h1
      change (q.2.val + ℓ - q.1.val) % ℓ ≤ ℓ - 2 at h2
      change ((q.2.val + ℓ - q.1.val) % ℓ) % 2 = 0 at h3
      omega
  -- Every `(a, b) ∈ E_even` has `dist (a, b) ≤ 2 * k - 2`, else `single_chord_forbidden_cycle`!
  have heven_le : ∀ p ∈ E_even, dist p ≤ 2 * k - 2 := by
    intro p hp
    obtain ⟨hpE, h1, h2, h3⟩ := Finset.mem_filter.mp hp
    by_contra hgt
    have hadj := (Finset.mem_filter.mp hpE).2
    have hshift : shift hℓpos p.1 (dist p) = p.2 := cyclic_dist_shift hℓpos p.1 p.2
    have hadj' : G.Adj (f p.1) (f (shift hℓpos p.1 (dist p))) := by rwa [hshift]
    have hcyc := single_chord_forbidden_cycle (by omega) hf_inj hf_mem hf_adj h1 (by omega) hadj'
    have hlen : dist p + 1 = 2 * (dist p / 2) + 1 := by omega
    rw [hlen] at hcyc
    exact hno (dist p / 2) (by omega) (by omega) hcyc
  -- Biject `E_even` with `∑ t ∈ Icc 1 (k - 1), (chordSet G f (2 * t)).card`.
  have heven_sum : E_even.card =
      ∑ t ∈ Finset.Icc 1 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card := by
    have hbi : E_even = (Finset.Icc 1 (k - 1)).biUnion (fun t =>
        (chordSet (G := G) hℓpos f (2 * t)).image (fun a => (a, shift hℓpos a (2 * t)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, chordSet,
                 Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have hle := heven_le (a, b) hp
        obtain ⟨hpE, h1, h2, h3⟩ := Finset.mem_filter.mp hp
        have hadj := (Finset.mem_filter.mp hpE).2
        refine ⟨dist (a, b) / 2, ⟨by omega, by omega⟩, a, ?_, ?_⟩
        · have hd2 : 2 * (dist (a, b) / 2) = dist (a, b) := by omega
          rw [hd2, cyclic_dist_shift hℓpos a b]; exact hadj
        · refine Prod.ext rfl ?_
          have hd2 : 2 * (dist (a, b) / 2) = dist (a, b) := by omega
          rw [hd2]; exact cyclic_dist_shift hℓpos a b
      · rintro ⟨t, ⟨ht1, ht2⟩, a', hadj, heq⟩
        have h1 : a' = a := (Prod.mk.inj heq).1
        have h2 : shift hℓpos a' (2 * t) = b := (Prod.mk.inj heq).2
        subst h1; subst h2
        have hdist_eq : dist (a', shift hℓpos a' (2 * t)) = 2 * t := by
          have hsh := cyclic_dist_shift hℓpos a' (shift hℓpos a' (2 * t))
          exact shift_inj_of_lt hℓpos a' (Nat.mod_lt _ hℓpos) (by omega) hsh
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, ?_⟩
        rw [hdist_eq]
        exact ⟨by omega, by omega, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨a₂, _, heq⟩ := Finset.mem_image.mp hp2
      have ha : a₂ = a₁ := (Prod.mk.inj heq).1
      subst ha
      have hsh : shift hℓpos a₂ (2 * t₂) = shift hℓpos a₂ (2 * t₁) := (Prod.mk.inj heq).2
      have := shift_inj_of_lt hℓpos a₂ (by omega) (by omega) hsh
      exact hne (by omega)
  unfold edges
  rw [hord, hE_card, hbwd_card, hfwd_card, hodd_card, heven_sum]
  omega

/-- Each chord class `chordSet G f (2 * t)` (`1 ≤ t ≤ k - 1`) avoids cyclic start differences
`{2, ..., m + 1}`, hence satisfies both the disjoint shadow bound and `(m + 3) * card ≤ 2 * ℓ`. -/
theorem chordSet_shadow_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1)) :
    let C := chordSet (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f (2 * t)
    C.card + (m + 1) * ((C.card + 1) / 2) ≤ 2 * k + 1 + 2 * m ∧
    (m + 3) * C.card ≤ 2 * (2 * k + 1 + 2 * m) := by
  intro C
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  have hforb : ∀ a ∈ C, ∀ b ∈ C, ∀ d : ℕ, 2 ≤ d → d ≤ m + 1 → (a.val + d) % ℓ ≠ b.val := by
    intro a ha b hb d hd1 hd2 hmod
    have h1 : G.Adj (f a) (f (shift hℓpos a (2 * t))) := (Finset.mem_filter.mp ha).2
    have h2 : G.Adj (f b) (f (shift hℓpos b (2 * t))) := (Finset.mem_filter.mp hb).2
    have hb_eq : shift hℓpos a d = b := Fin.ext hmod
    have h2' : G.Adj (f (shift hℓpos a d)) (f (shift hℓpos a (d + 2 * t))) := by
      rw [← shift_add, hb_eq]; exact h2
    by_cases hlt : d < 2 * t
    · have hcyc := crossing_chords_cycle hd1 hlt (by omega) hf_inj hf_mem hf_adj h1 h2'
      have hlen : ℓ - 2 * d + 2 = 2 * (k + m + 1 - d) + 1 := by omega
      rw [hlen] at hcyc
      exact hno (k + m + 1 - d) (by omega) (by omega) hcyc
    · have hcyc := disjoint_chords_cycle (by omega : 2 ≤ 2 * t) (by omega : 2 * t ≤ d)
        (by omega : d + 2 * t ≤ ℓ) hf_inj hf_mem hf_adj h1 h2'
      have hlen : ℓ - 2 * (2 * t) + 2 = 2 * (k + m + 1 - 2 * t) + 1 := by omega
      rw [hlen] at hcyc
      exact hno (k + m + 1 - 2 * t) (by omega) (by omega) hcyc
  exact ⟨disjoint_shadow_bound hm (by omega) C hforb, disjoint_shadow_div hm (by omega) C hforb⟩

/-- Every chord class with even length `2 * t ≤ m + 1` has at most `2` chords. -/
theorem chordSet_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ m + 1) (_ht3 : t ≤ k - 1)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1)) :
    (chordSet (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f (2 * t)).card ≤ 2 := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  let C := chordSet (G := G) hℓpos f (2 * t)
  have hno_dist : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (b.val + ℓ - a.val) % ℓ = 1 ∨ (b.val + ℓ - a.val) % ℓ = ℓ - 1 := by
    intro a ha b hb hne
    set d := (b.val + ℓ - a.val) % ℓ
    have hdz : d ≠ 0 := fun hz => hne ((cyclic_dist_eq_zero_iff a b).mp hz)
    have hdlt : d < ℓ := Nat.mod_lt _ hℓpos
    by_contra hbad
    have hd_mid : 2 ≤ d ∧ d ≤ ℓ - 2 := by omega
    have h1 : G.Adj (f a) (f (shift hℓpos a (2 * t))) := (Finset.mem_filter.mp ha).2
    have h2 : G.Adj (f b) (f (shift hℓpos b (2 * t))) := (Finset.mem_filter.mp hb).2
    have hb_eq : shift hℓpos a d = b := cyclic_dist_shift hℓpos a b
    have h2' : G.Adj (f (shift hℓpos a d)) (f (shift hℓpos a (d + 2 * t))) := by
      rw [← shift_add, hb_eq]; exact h2
    by_cases h1c : d < 2 * t
    · have hcyc := crossing_chords_cycle hd_mid.1 h1c (by omega) hf_inj hf_mem hf_adj h1 h2'
      have hlen : ℓ - 2 * d + 2 = 2 * (k + m + 1 - d) + 1 := by omega
      rw [hlen] at hcyc
      exact hno (k + m + 1 - d) (by omega) (by omega) hcyc
    · by_cases h2c : d + 2 * t ≤ ℓ
      · have hcyc := disjoint_chords_cycle (by omega : 2 ≤ 2 * t) (by omega : 2 * t ≤ d) h2c
          hf_inj hf_mem hf_adj h1 h2'
        have hlen : ℓ - 2 * (2 * t) + 2 = 2 * (k + m + 1 - 2 * t) + 1 := by omega
        rw [hlen] at hcyc
        exact hno (k + m + 1 - 2 * t) (by omega) (by omega) hcyc
      · -- Swap `a` and `b`: `d' = ℓ - d` satisfies `2 ≤ d' < 2 * t ≤ m + 1`.
        set d' := (a.val + ℓ - b.val) % ℓ
        have hsum := cyclic_dist_symm a b hne
        have ha_eq : shift hℓpos b d' = a := cyclic_dist_shift hℓpos b a
        have h1' : G.Adj (f (shift hℓpos b d')) (f (shift hℓpos b (d' + 2 * t))) := by
          rw [← shift_add, ha_eq]; exact h1
        have hcyc := crossing_chords_cycle (by omega : 2 ≤ d') (by omega : d' < 2 * t) (by omega)
          hf_inj hf_mem hf_adj h2 h1'
        have hlen : ℓ - 2 * d' + 2 = 2 * (k + m + 1 - d') + 1 := by omega
        rw [hlen] at hcyc
        exact hno (k + m + 1 - d') (by omega) (by omega) hcyc
  -- Any set `C ⊆ Fin ℓ` (`ℓ ≥ 5`) whose distinct elements are at cyclic distance `1` or `ℓ - 1`
  -- has cardinality `≤ 2`.
  change C.card ≤ 2
  by_contra hgt
  have hcard : 3 ≤ C.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (C.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbC : b ∈ C := (Finset.mem_erase.mp hb).2
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((C.erase a).erase b).card by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcC : c ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hab := hno_dist a ha b hbC hba.symm
  have hac := hno_dist a ha c hcC hca.symm
  have hbc := hno_dist b hbC c hcC hcb.symm
  have hshift_b := cyclic_dist_shift hℓpos a b
  have hshift_c := cyclic_dist_shift hℓpos a c
  rcases hab with hb1 | hb2 <;> rcases hac with hc1 | hc2
  · rw [hb1] at hshift_b; rw [hc1] at hshift_c
    exact hcb (hshift_c.symm.trans hshift_b)
  · rw [hb1] at hshift_b; rw [hc2] at hshift_c
    have hbc_val : (c.val + ℓ - b.val) % ℓ = ℓ - 2 := by
      have h1 : shift hℓpos b (ℓ - 2) = c := by
        rw [← hshift_b, shift_add, ← hshift_c]
        congr 1; omega
      exact shift_inj_of_lt hℓpos b (Nat.mod_lt _ hℓpos) (by omega) ((cyclic_dist_shift hℓpos b c).trans h1.symm)
    rcases hbc with h | h <;> omega
  · rw [hb2] at hshift_b; rw [hc1] at hshift_c
    have hbc_val : (c.val + ℓ - b.val) % ℓ = 2 := by
      have h1 : shift hℓpos b 2 = c := by
        rw [← hshift_b, shift_add, ← hshift_c]
        have : ℓ - 1 + 2 = 1 + ℓ := by omega
        rw [this, ← shift_mod, Nat.add_mod_right, shift_mod]
      exact shift_inj_of_lt hℓpos b (Nat.mod_lt _ hℓpos) (by omega) ((cyclic_dist_shift hℓpos b c).trans h1.symm)
    rcases hbc with h | h <;> omega
  · rw [hb2] at hshift_b; rw [hc2] at hshift_c
    exact hcb (hshift_c.symm.trans hshift_b)

/-- Exact general chord spacing bound (`§7.2`):
`edges G (univ.image f) ≤ ℓ + 2 * s + (k - 1 - s) * (2 * ℓ / (m + 3))`
where `ℓ = 2*k + 1 + 2*m` and `s = min (k - 1) ((m + 1) / 2)`. -/
theorem spacing_chord_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1)) :
    let ℓ := 2 * k + 1 + 2 * m
    let s := min (k - 1) ((m + 1) / 2)
    edges G (Finset.univ.image f) ≤ ℓ + 2 * s + (k - 1 - s) * (2 * ℓ / (m + 3)) := by
  intro ℓ s
  have hℓpos : 0 < ℓ := by omega
  rw [edges_cycle_eq_add_sum_chords hk hm hf_inj hf_mem hf_adj hno]
  have hsplit : Finset.Icc 1 (k - 1) = Finset.Icc 1 s ∪ Finset.Icc (s + 1) (k - 1) := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) (k - 1)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ t ∈ Finset.Icc 1 s, (chordSet (G := G) hℓpos f (2 * t)).card ≤ 2 * s := by
    calc ∑ t ∈ Finset.Icc 1 s, (chordSet (G := G) hℓpos f (2 * t)).card
        ≤ ∑ _t ∈ Finset.Icc 1 s, 2 := Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_Icc] at ht
          exact chordSet_le_two hk hm ht.1 (by omega) (by omega) hf_inj hf_mem hf_adj hno
      _ = (Finset.Icc 1 s).card * 2 := by simp
      _ = 2 * s := by rw [Nat.card_Icc]; omega
  have h2 : ∑ t ∈ Finset.Icc (s + 1) (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card ≤
      (k - 1 - s) * (2 * ℓ / (m + 3)) := by
    calc ∑ t ∈ Finset.Icc (s + 1) (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card
        ≤ ∑ _t ∈ Finset.Icc (s + 1) (k - 1), (2 * ℓ / (m + 3)) := Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_Icc] at ht
          have hdiv := (chordSet_shadow_bound hk hm (by omega) ht.2 hf_inj hf_mem hf_adj hno).2
          exact (Nat.le_div_iff_mul_le (by omega : 0 < m + 3)).mpr (by rw [Nat.mul_comm]; exact hdiv)
      _ = (Finset.Icc (s + 1) (k - 1)).card * (2 * ℓ / (m + 3)) := by simp
      _ = (k - 1 - s) * (2 * ℓ / (m + 3)) := by rw [Nat.card_Icc]; congr 1; omega
  omega

/-- Pigeonhole quota lemma for `cycles.cpp` (`Threshold`):
- General (`omitFour = false`): if `chords > H` and `2 + (q - 1) * (k - 2) ≤ H`, then some
  `t ∈ [2, k - 1]` has `(chordSet (2*t)).card ≥ q`.
- Omitting `r = 4` (`omitFour = true`): if `chords > H` and
  `2 + (2 * ℓ / (m + 3)) + (q - 1) * (k - 3) ≤ H`, then some `t ∈ [3, k - 1]` has `card ≥ q`. -/
theorem chord_quota_pigeonhole {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m H q : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    (hgt : (2 * k + 1 + 2 * m) + H < edges G (Finset.univ.image f))
    (hquota : 2 + (q - 1) * (k - 2) ≤ H) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ k - 1 ∧
      q ≤ (chordSet (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f (2 * t)).card := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  rw [edges_cycle_eq_add_sum_chords (by omega) hm hf_inj hf_mem hf_adj hno] at hgt
  by_contra hnone
  push Not at hnone
  have h1 : (chordSet (G := G) hℓpos f (2 * 1)).card ≤ 2 :=
    chordSet_le_two (t := 1) (by omega) hm (by omega) (by omega) (by omega) hf_inj hf_mem hf_adj hno
  have hsplit : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hgt
  have hrest : ∑ t ∈ Finset.Icc 2 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card ≤
      (k - 2) * (q - 1) := by
    calc ∑ t ∈ Finset.Icc 2 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card
        ≤ ∑ _t ∈ Finset.Icc 2 (k - 1), (q - 1) := Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_Icc] at ht
          have := hnone t ht.1 ht.2; omega
      _ = (Finset.Icc 2 (k - 1)).card * (q - 1) := by simp
      _ = (k - 2) * (q - 1) := by rw [Nat.card_Icc, show k - 1 + 1 - 2 = k - 2 by omega]
  have hcomm : (k - 2) * (q - 1) = (q - 1) * (k - 2) := Nat.mul_comm _ _
  omega

theorem chord_quota_pigeonhole_omit4 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k m H q : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    (hgt : (2 * k + 1 + 2 * m) + H < edges G (Finset.univ.image f))
    (hquota : 2 + 2 * (2 * k + 1 + 2 * m) / (m + 3) + (q - 1) * (k - 3) ≤ H) :
    ∃ t : ℕ, 3 ≤ t ∧ t ≤ k - 1 ∧
      q ≤ (chordSet (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f (2 * t)).card := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  rw [edges_cycle_eq_add_sum_chords (by omega) hm hf_inj hf_mem hf_adj hno] at hgt
  by_contra hnone
  push Not at hnone
  have h1 : (chordSet (G := G) hℓpos f (2 * 1)).card ≤ 2 :=
    chordSet_le_two (t := 1) (by omega) hm (by omega) (by omega) (by omega) hf_inj hf_mem hf_adj hno
  have h2 : (chordSet (G := G) hℓpos f (2 * 2)).card ≤ 2 * ℓ / (m + 3) := by
    have hdiv := (chordSet_shadow_bound (t := 2) (by omega) hm (by omega : 1 ≤ 2) (by omega : 2 ≤ k - 1)
      hf_inj hf_mem hf_adj hno).2
    exact (Nat.le_div_iff_mul_le (by omega : 0 < m + 3)).mpr (by rw [Nat.mul_comm]; exact hdiv)
  have hsplit : Finset.Icc 1 (k - 1) = insert 1 (insert 2 (Finset.Icc 3 (k - 1))) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hgt
  have hrest : ∑ t ∈ Finset.Icc 3 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card ≤
      (k - 3) * (q - 1) := by
    calc ∑ t ∈ Finset.Icc 3 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card
        ≤ ∑ _t ∈ Finset.Icc 3 (k - 1), (q - 1) := Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_Icc] at ht
          have := hnone t ht.1 ht.2; omega
      _ = (Finset.Icc 3 (k - 1)).card * (q - 1) := by simp
      _ = (k - 3) * (q - 1) := by rw [Nat.card_Icc, show k - 1 + 1 - 3 = k - 3 by omega]
  have hcomm : (k - 3) * (q - 1) = (q - 1) * (k - 3) := Nat.mul_comm _ _
  have h2' : (chordSet (G := G) hℓpos f (2 * 2)).card ≤ 2 * (2 * k + 1 + 2 * m) / (m + 3) := h2
  omega

/-! ## 4. Exact Zarankiewicz Single-Vertex Deletion Recurrence (`zarankiewicz_bound`) -/

/-- Exact Zarankiewicz DP upper bound for `K_{k+1,k+1}` minus `k` edges (`DenseSeed k`-free
bipartite graphs) with parts of sizes `a, b`. -/
def zBound (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 =>
    let base := if a + 1 = k + 1 ∧ b + 1 = k + 1 then (k + 1) ^ 2 - k else (a + 1) * (b + 1)
    let byA := if a = 0 then base else (a + 1) * zBound k a (b + 1) / a
    let byB := if b = 0 then base else (b + 1) * zBound k (a + 1) b / b
    min base (min byA byB)

lemma sum_crossEdges_erase_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ x ∈ A, crossEdges G (A.erase x) B = (A.card - 1) * crossEdges G A B := by
  have hdeg : ∀ S : Finset V, crossEdges G S B = ∑ u ∈ S, deg G B u := by
    intro S
    unfold crossEdges deg
    have hbi : (S ×ˢ B).filter (fun p => G.Adj p.1 p.2) =
        S.biUnion (fun u => (B.filter (G.Adj u)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hu, hv⟩, hadj⟩; exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
        have h1 : u' = u := (Prod.mk.inj heq).1
        have h2 : v' = v := (Prod.mk.inj heq).2
        subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ⟨_, _⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_map.mp h2
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  rw [hdeg A]
  have hrewrite : ∑ x ∈ A, crossEdges G (A.erase x) B =
      ∑ x ∈ A, ((∑ u ∈ A, deg G B u) - deg G B x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hdeg (A.erase x)]
    have hadd := Finset.add_sum_erase A (fun u => deg G B u) hx
    omega
  rw [hrewrite]
  have hle : ∀ x ∈ A, deg G B x ≤ ∑ u ∈ A, deg G B u :=
    fun x hx => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  have hsub : ∑ x ∈ A, ((∑ u ∈ A, deg G B u) - deg G B x) + ∑ x ∈ A, deg G B x =
      ∑ _x ∈ A, ∑ u ∈ A, deg G B u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hle x hx)
  rw [Finset.sum_const, smul_eq_mul] at hsub
  cases hA : A.card with
  | zero =>
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    subst hAe; simp
  | succ m =>
    rw [hA] at hsub
    simp only [Nat.add_sub_cancel]
    have : (m + 1) * (∑ u ∈ A, deg G B u) = m * (∑ u ∈ A, deg G B u) + ∑ u ∈ A, deg G B u := by
      ring
    omega

lemma crossEdges_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hp2.symm⟩
  · intro p₁ _ p₂ _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hp2.symm⟩, rfl⟩

/-- Any disjoint independent sets `A, B` containing no `DenseSeed k` (`|A'| = |B'| = k + 1` with
`≥ (k+1)^2 - k + 1` cross-edges) satisfy `crossEdges G A B ≤ zBound k A.card B.card`. -/
theorem zarankiewicz_cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ}
    (hseed : ∀ A' B' : Finset V, Disjoint A' B' → A'.card = k + 1 → B'.card = k + 1 →
      Ind G A' → Ind G B' → crossEdges G A' B' ≤ (k + 1) ^ 2 - k) :
    ∀ n : ℕ, ∀ A B : Finset V, A.card + B.card = n →
      Disjoint A B → Ind G A → Ind G B → crossEdges G A B ≤ zBound k A.card B.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hsum hdisj hIA hIB
    cases ha : A.card with
    | zero =>
      have hAe := Finset.card_eq_zero.mp ha; subst hAe
      simp [crossEdges, zBound]
    | succ a' =>
      cases hb : B.card with
      | zero =>
        have hBe := Finset.card_eq_zero.mp hb; subst hBe
        simp [crossEdges, zBound]
      | succ b' =>
        have hbase : crossEdges G A B ≤
            (if a' + 1 = k + 1 ∧ b' + 1 = k + 1 then (k + 1) ^ 2 - k else (a' + 1) * (b' + 1)) := by
          split_ifs with hkk
          · exact hseed A B hdisj (ha.trans hkk.1) (hb.trans hkk.2) hIA hIB
          · unfold crossEdges
            exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, ha, hb])
        unfold zBound
        dsimp only
        refine le_min hbase (le_min ?_ ?_)
        · -- `byA` bound
          by_cases ha0 : a' = 0
          · simp only [ha0, ↓reduceIte]
            simpa [ha0] using hbase
          · simp only [ha0, ↓reduceIte]
            have ha_pos : 0 < a' := by omega
            refine (Nat.le_div_iff_mul_le ha_pos).mpr ?_
            have hdel := sum_crossEdges_erase_left G A B
            rw [ha, Nat.add_sub_cancel] at hdel
            rw [Nat.mul_comm, ← hdel]
            calc ∑ x ∈ A, crossEdges G (A.erase x) B
                ≤ ∑ _x ∈ A, zBound k a' (b' + 1) := Finset.sum_le_sum fun x hx => by
                  have hca : (A.erase x).card = a' := by rw [Finset.card_erase_of_mem hx, ha]; omega
                  have hsub := ih (a' + (b' + 1)) (by omega) (A.erase x) B (by omega)
                    (hdisj.mono_left (Finset.erase_subset _ _))
                    (fun u hu v hv => hIA u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
                    hIB
                  rwa [hca, hb] at hsub
              _ = (a' + 1) * zBound k a' (b' + 1) := by rw [Finset.sum_const, smul_eq_mul, ha]
        · -- `byB` bound
          by_cases hb0 : b' = 0
          · simp only [hb0, ↓reduceIte]
            simpa [hb0] using hbase
          · simp only [hb0, ↓reduceIte]
            have hb_pos : 0 < b' := by omega
            refine (Nat.le_div_iff_mul_le hb_pos).mpr ?_
            have hdel := sum_crossEdges_erase_left G B A
            rw [hb, Nat.add_sub_cancel, crossEdges_symm G B A] at hdel
            rw [Nat.mul_comm, ← hdel]
            calc ∑ y ∈ B, crossEdges G (B.erase y) A
                ≤ ∑ _y ∈ B, zBound k (a' + 1) b' := Finset.sum_le_sum fun y hy => by
                  have hcb : (B.erase y).card = b' := by rw [Finset.card_erase_of_mem hy, hb]; omega
                  rw [crossEdges_symm G (B.erase y) A]
                  have hsub := ih ((a' + 1) + b') (by omega) A (B.erase y) (by omega)
                    (hdisj.mono_right (Finset.erase_subset _ _))
                    hIA
                    (fun u hu v hv => hIB u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
                  rwa [ha, hcb] at hsub
              _ = (b' + 1) * zBound k (a' + 1) b' := by rw [Finset.sum_const, smul_eq_mul, hb]

/-! ## 5. Conditional Combination for `(k = 12, ℓ = 27)` -/

theorem k12_conditional_combine {h X u j : ℕ}
    (hj : j = 1 ∨ j = 2) (hu : 22 ≤ u)
    (huncond : h ≤ 85)
    (hattach : X ≤ 7 * u + 4)
    (hcond : h ≤ 74 ∨ X ≤ 6 * u) :
    j * h + X ≤ 74 * j + 7 * u + 4 := by
  rcases hcond with h1 | h2
  · rcases hj with rfl | rfl <;> omega
  · rcases hj with rfl | rfl <;> omega

#print axioms disjoint_shadow_bound
#print axioms step2_mask_bound
#print axioms edges_cycle_eq_add_sum_chords
#print axioms spacing_chord_bound
#print axioms chord_quota_pigeonhole
#print axioms chord_quota_pigeonhole_omit4
#print axioms zarankiewicz_cross_bound
#print axioms k12_conditional_combine
end OddMidLocal

