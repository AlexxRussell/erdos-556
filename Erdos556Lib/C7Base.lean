module

public import Erdos556Lib.OddSmallBase

@[expose] public section

/-! # Seven-cycle extremal bounds and dense bipartite seeds -/

open SimpleGraph Finset

namespace R3OddSmall

def exC7 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15
  | 7 => 16 | 8 => 18 | 9 => 21 | 10 => 25 | 11 => 30
  | n => n * n / 4

def M14_val : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15
  | 7 => 16 | 8 => 18 | 9 => 21 | 10 => 25 | 11 => 30 | 12 => 31
  | 13 => 33 | 14 => 37 | 15 => 42 | 16 => 47 | 17 => 52 | 18 => 58
  | 19 => 64 | 20 => 70 | 21 => 76 | 22 => 81 | 23 => 87 | 24 => 93 | 25 => 99
  | n => n * n / 4

def M22 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15
  | 7 => 16 | 8 => 18 | 9 => 21 | 10 => 25 | 11 => 30 | 12 => 32
  | 13 => 36 | 14 => 42 | 15 => 50 | 16 => 58 | 17 => 66
  | n => n * n / 4

def HasK55Minus3e {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 5 ∧ 22 ≤ crossEdges G A B

def HasK44Minus2e {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = 4 ∧ B.card = 4 ∧ 14 ≤ crossEdges G A B

namespace C7Bondy
set_option maxHeartbeats 2500000

def step {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def verts {V : Type*} [DecidableEq V] {n : ℕ} (f : Fin n → V) : Finset V :=
  Finset.univ.image f

structure Cyc {V : Type*} (G : SimpleGraph V) (S : Finset V) {n : ℕ} (f : Fin n → V) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  adj : ∀ i, G.Adj (f i) (f (step i))

def HasC {V : Type*} (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Cyc G S f

section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma deg_union {A B : Finset V} (hd : Disjoint A B) (x : V) :
    degIn G (A ∪ B) x = degIn G A x + degIn G B x := by
  simp only [degIn, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

private lemma deg_image {T : Type*} [DecidableEq T] (f : T → V) (hf : Function.Injective f)
    (A : Finset T) (x : V) :
    degIn G (A.image f) x = (A.filter (fun i => G.Adj x (f i))).card := by
  rw [degIn, filter_image, card_image_of_injective _ hf]

end

private lemma cyc_mem_verts {V : Type*} [DecidableEq V]
    {n : ℕ} {f : Fin n → V} (i : Fin n) : f i ∈ verts f :=
  mem_image_of_mem f (mem_univ i)

private lemma cyc_verts_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : verts f ⊆ S := by
  intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact c.mem i

private lemma cyc_verts_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : (verts f).card = n := by
  rw [verts, card_image_of_injective _ c.inj, card_univ, Fintype.card_fin]

private lemma cyc_le_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) : n ≤ S.card := by
  rw [← cyc_verts_card c]; exact card_le_card (cyc_verts_sub c)

private lemma cyc_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n → V} (hsub : verts f ⊆ T) (c : Cyc G S f) : Cyc G T f :=
  ⟨c.inj, fun i => hsub (cyc_mem_verts i), c.adj⟩

private lemma cyc_mono {V : Type*} {G : SimpleGraph V} {S T : Finset V} {n : ℕ}
    (hsub : S ⊆ T) (h : HasC G S n) : HasC G T n := by
  obtain ⟨f, c⟩ := h; exact ⟨f, c.inj, fun i => hsub (c.mem i), c.adj⟩

private lemma rotate_cancel {n : ℕ} (i : Fin n) (x y : ℕ) (hx : x < n) (hy : y < n)
    (h : (i.val + x) % n = (i.val + y) % n) : x = y := by
  let _ : NeZero n := ⟨by omega⟩
  have he : i + (⟨x, hx⟩ : Fin n) = i + (⟨y, hy⟩ : Fin n) :=
    Fin.ext (by simpa only [Fin.val_add] using h)
  exact congrArg Fin.val (add_left_cancel he)

private lemma shift_inj {n r : ℕ} (hr : r < n) :
    Function.Injective (fun i : Fin n => (⟨(i.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hr)⟩ : Fin n)) := by
  intro i j h
  apply Fin.ext
  apply rotate_cancel ⟨r, hr⟩ _ _ i.isLt j.isLt
  have e := congrArg Fin.val h
  dsimp only at e ⊢
  rwa [Nat.add_comm r, Nat.add_comm r]

private lemma distance_pos {n : ℕ} {i j : Fin n} (ne : i ≠ j) :
    1 ≤ (j.val + n - i.val) % n := by
  have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
  by_cases lt : j.val < i.val
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

private lemma cyc_adj_shift {V : Type*} {G : SimpleGraph V} {S : Finset V}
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
private lemma cyc_skip_one_of_chord2 {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} (hn : 4 ≤ n) {f : Fin n → V} (c : Cyc G S f) (i : Fin n)
    (hchord : G.Adj (f i) (f ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩)) :
    HasC G S (n - 1) := by
  let g : Fin (n - 1) → V := fun t =>
    if t.val = 0 then f i
    else f ⟨(i.val + t.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    have hmod_inj := rotate_cancel i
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
private lemma cyc_skip_one_of_shift {V : Type*} {G : SimpleGraph V} {S : Finset V}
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
  have hmod_inj := rotate_cancel i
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

/-- **Bondy (1971) `C_n → C_{n-1}` Lemma:** Every Hamiltonian graph on `n ≥ 5` vertices
with `n^2 / 4 < e` contains `C_{n-1}`. -/
private theorem bondy_cn_minus_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hn : 5 ≤ S.card) (he : S.card ^ 2 / 4 < edgeCount G S)
    (hham : HasC G S S.card) : HasC G S (S.card - 1) := by
  set n := S.card
  obtain ⟨f, c⟩ := hham
  have hS : verts f = S := eq_of_subset_of_card_le (cyc_verts_sub c) (by rw [cyc_verts_card c])
  by_contra hno
  -- Shift the neighbours of each cycle vertex by two positions.
  have hn5 : 5 ≤ n := by omega
  have hpair : ∀ i : Fin n, degIn G S (f i) + degIn G S (f (step i)) ≤ n := by
    intro i
    rw [← hS, verts, deg_image G f c.inj, deg_image G f c.inj]
    let A := univ.filter fun j : Fin n => G.Adj (f i) (f j)
    let B := univ.filter fun j : Fin n => G.Adj (f (step i)) (f j)
    let sh : Fin n → Fin n := fun j => ⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩
    have hsh_inj : Function.Injective sh := shift_inj (show 2 < n by omega)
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
  have hstep_bij : Function.Bijective (step : Fin n → Fin n) :=
    Finite.injective_iff_bijective.mp (shift_inj (show 1 < n by omega))
  have hsum_deg : ∑ i : Fin n, degIn G S (f i) = 2 * edgeCount G S := by
    have h1 : orderedEdgesIn G S = ∑ i : Fin n, degIn G S (f i) := by
      change crossEdges G S S = _
      rw [crossEdges_eq_sum_deg, ← hS, verts, sum_image (fun _ _ _ _ h => c.inj h)]
    have h2 := two_mul_edgeCount G S
    clear * - h1 h2
    omega
  have hsum_step : ∑ i : Fin n, degIn G S (f (step i)) = 2 * edgeCount G S := by
    rw [← hsum_deg]
    exact Fintype.sum_bijective step hstep_bij _ _ (fun _ => rfl)
  have htot : ∑ i : Fin n, (degIn G S (f i) + degIn G S (f (step i))) ≤ n * n := by
    calc ∑ i : Fin n, (degIn G S (f i) + degIn G S (f (step i)))
        ≤ ∑ _i : Fin n, n := sum_le_sum fun i _ => hpair i
      _ = n * n := by simp
  rw [sum_add_distrib, hsum_deg, hsum_step] at htot
  have hsq : n ^ 2 = n * n := sq n
  clear * - hsq htot he
  omega

/-- More than half the cycle vertices neighbour the exterior vertex.
Intersect its neighbourhood with a shift by `m - 2` to obtain a cycle of length `m`. -/
private lemma cycles_of_high_deg_outside {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {f : Fin n → V} (c : Cyc G S f) {v : V} (hv : v ∈ S \ verts f)
    (hdeg : n / 2 + 1 ≤ degIn G (verts f) v) {m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    HasC G S m := by
  let d := m - 2
  have hd1 : 1 ≤ d := by omega
  have hdn : d < n := by omega
  let N := univ.filter fun i : Fin n => G.Adj v (f i)
  have hNcard : N.card = degIn G (verts f) v := by rw [verts, deg_image G f c.inj]
  let sh : Fin n → Fin n := fun i => ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩
  have hsh_inj : Function.Injective sh := shift_inj hdn
  have hnotdisj : ¬ Disjoint N (N.image sh) := by
    intro hd
    have h := card_le_univ (N ∪ N.image sh)
    rw [card_union_of_disjoint hd, card_image_of_injective _ hsh_inj, Fintype.card_fin] at h
    clear * - h hNcard hdeg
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
  have hmod_inj := rotate_cancel i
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

/-! ## Extending a longest cycle through its exterior -/

/-- Replacing the arc from `f i` to `f (i + d)` along `C` by a path `u - ... - w` of `h` vertices
inside `S \ verts f` produces a cycle of length `c - d + h + 1`. -/
private lemma cyc_replace_arc_by_cyc_path {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {c h : ℕ} (hc : 4 ≤ c) (hh : 3 ≤ h)
    {f : Fin c → V} (cf : Cyc G S f)
    {g : Fin h → V} (cg : Cyc G (S \ verts f) g)
    (i : Fin c) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < c)
    (hu : G.Adj (f i) (g ⟨0, by omega⟩))
    (hw : G.Adj (g ⟨h - 1, by omega⟩) (f ⟨(i.val + d) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    HasC G S (c - d + h + 1) := by
  let L := c - d + h + 1
  -- Traverse the exterior path, then the complementary arc from `i+d` to `i`.
  let p : Fin L → V := fun t =>
    if ht : t.val < h then g ⟨t.val, ht⟩
    else f ⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hdisj_fg : ∀ (a : Fin h) (b : Fin c), g a ≠ f b := fun a b heq =>
    (mem_sdiff.mp (cg.mem a)).2 (heq ▸ cyc_mem_verts b)
  have hmod_inj := rotate_cancel i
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
      have heq := hmod_inj _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hval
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
          have heq : (⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c) = i := by
            apply Fin.ext; dsimp
            rw [show i.val + d + (t.val - h) = i.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; exact hu
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % L = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [p, show ¬ t.val < h by omega, hst, show ¬ t.val + 1 < h by omega, ↓reduceDIte]
          have h1 : (⟨(i.val + d + (t.val - h)) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c) =
              ⟨(i.val + (d + (t.val - h))) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := Fin.ext (by dsimp; congr 1; omega)
          have h2 : (⟨(i.val + d + (t.val + 1 - h)) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c) =
              ⟨(i.val + (d + (t.val - h) + 1)) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := Fin.ext (by dsimp; congr 1; omega)
          rw [h1, h2]; exact cyc_adj_shift (by omega) cf i (d + (t.val - h))

/-! A longest path closes up when every degree exceeds half the order.
This supplies the Hamiltonian cycle needed in the complement of a longest cycle. -/

private structure ChainOn {V : Type*} (G : SimpleGraph V) (H : Finset V)
    {n : ℕ} (f : Fin n → V) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ H
  adj : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j)

private lemma hamiltonian_of_half_plus {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}
    (hh : 3 ≤ H.card) (hd : ∀ v ∈ H, H.card + 1 ≤ 2 * degIn G H v) :
    HasC G H H.card := by
  classical
  let P := fun n => ∃ f : Fin n → V, ChainOn G H f
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < H.card)
  have one : P 1 := ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _, fun _ => hu,
    fun i j h => by omega⟩
  have leH : ∀ n, P n → n ≤ H.card := by
    rintro n ⟨f, hf⟩
    have sub : verts f ⊆ H := image_subset_iff.mpr fun i _ => hf.mem i
    simpa [verts, card_image_of_injective _ hf.inj] using card_le_card sub
  obtain ⟨n, hn, hmax⟩ := exists_max_image ((range (H.card + 1)).filter P) id
    ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), one⟩⟩
  have mx (m) (h : P m) : m ≤ n :=
    hmax m (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (leH m h)), h⟩)
  have hn1 := mx 1 one
  have hnH := leH n (mem_filter.mp hn).2
  obtain ⟨f, hf⟩ := (mem_filter.mp hn).2
  let a : Fin n := ⟨0, hn1⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have neigh (g : Fin n → V) (hg : ChainOn G H g) :
      H.filter (G.Adj (g a)) ⊆ verts g := by
    intro x hx
    by_contra hnot
    obtain ⟨hxH, hxg⟩ := mem_filter.mp hx
    have ne (i) : x ≠ g i := fun h => hnot (h ▸ cyc_mem_verts i)
    let t : Fin (n + 1) → V := Fin.cons x g
    apply Nat.not_succ_le_self n
    refine mx _ ⟨t, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · exact fun _ => rfl
      · intro h; exact (ne l (by simpa [t] using h)).elim
      · simpa [t] using (ne k).symm
      · simp [t, hg.inj.eq_iff]
    · exact Fin.cases hxH (fun k => by simpa [t] using hg.mem k)
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · simp
      · intro h
        have hl : l = a := Fin.ext (by simp [a] at h ⊢; omega)
        simpa [t, hl] using hxg.symm
      · simp
      · intro h
        simp only [Fin.val_succ] at h
        simpa [t] using hg.adj k l (by omega)
  have hr : ChainOn G H (f ∘ Fin.rev) :=
    ⟨hf.inj.comp Fin.rev_injective, fun i => hf.mem _,
      fun i j e => (hf.adj j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm⟩
  have nr : H.filter (G.Adj (f b)) ⊆ verts f := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp (neigh _ hr (show x ∈ H.filter (G.Adj (f a.rev)) from hx))
    exact cyc_mem_verts _
  let N (i : Fin n) := univ.filter fun j => G.Adj (f i) (f j)
  have lower (i) (hs : H.filter (G.Adj (f i)) ⊆ verts f) : H.card + 1 ≤ 2 * (N i).card := by
    have le : degIn G H (f i) ≤ degIn G (verts f) (f i) :=
      card_le_card fun x hx => mem_filter.mpr ⟨hs hx, (mem_filter.mp hx).2⟩
    rw [verts, deg_image G f hf.inj] at le
    exact (hd _ (hf.mem i)).trans (Nat.mul_le_mul_left _ le)
  have la := lower a (neigh _ hf)
  have lb := lower b nr
  have sz : H.card < 2 * n := by
    have h := card_le_univ (N a)
    rw [Fintype.card_fin] at h
    clear * - la h
    omega
  -- The successor of some neighbour of the last vertex neighbours the first.
  have meet : ¬ Disjoint (N a) ((N b).image step) := by
    intro ds
    have inj : Set.InjOn (step : Fin n → Fin n) (N b : Set (Fin n)) := by
      have h (i : Fin n) (hi : i ∈ N b) : (step i).val = i.val + 1 := by
        have ne := (mem_filter.mp hi).2.ne
        have e : n - 1 ≠ i.val := fun he => ne (congrArg f (Fin.ext he))
        exact Nat.mod_eq_of_lt (by omega)
      intro i hi j hj hij
      exact Fin.ext (Nat.add_right_cancel ((h i hi).symm.trans
        ((congrArg Fin.val hij).trans (h j hj))))
    have h := card_le_univ (N a ∪ (N b).image step)
    rw [card_union_of_disjoint ds, card_image_of_injOn inj, Fintype.card_fin] at h
    clear * - la lb h hnH
    omega
  obtain ⟨_, hj, hi'⟩ := not_disjoint_iff.mp meet
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hi'
  have e1 := (mem_filter.mp hj).2
  have e2 := (mem_filter.mp hi).2
  have ilt : i.val < n - 1 := by
    have : n - 1 ≠ i.val := fun e => e2.ne (congrArg f (Fin.ext e))
    omega
  let r (j : Fin n) : Fin n :=
    if _ : j.val ≤ i.val then j else ⟨n - 1 - j.val + (i.val + 1), by omega⟩
  have cyc : Cyc G H (f ∘ r) := by
    refine ⟨hf.inj.comp ?_, fun j => hf.mem _, fun j => ?_⟩
    · intro j k h
      have he := congrArg Fin.val h
      have rv (l : Fin n) : (r l).val =
          if l.val ≤ i.val then l.val else n - 1 - l.val + (i.val + 1) := by
        dsimp only [r]; split_ifs <;> rfl
      rw [rv, rv] at he
      split_ifs at he <;> exact Fin.ext (by omega)
    · by_cases last : j.val = n - 1
      · have z : r (step j) = a := by
          have h : step j = a := Fin.ext (by simp [step, a, last, Nat.sub_add_cancel hn1])
          simp only [h, r, dif_pos (show a.val ≤ i.val from Nat.zero_le _)]
        have t : r j = step i := by
          apply Fin.ext
          simp only [r, last, not_le.mpr ilt, ↓reduceDIte, Nat.sub_self, zero_add, step,
            Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
        simp only [Function.comp_apply, z, t]
        exact e1.symm
      have sj : (step j).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      change G.Adj (f (r j)) (f (r (step j)))
      rcases lt_trichotomy j.val i.val with h | h | h
      · exact hf.adj _ _ (by simp only [r, sj, h.le, Nat.succ_le_of_lt h, ↓reduceDIte])
      · have t : r (step j) = b := by
          apply Fin.ext
          simp only [r, sj, h, Nat.not_succ_le_self, ↓reduceDIte, b]; omega
        have ji := Fin.ext h
        rw [t, ji, show r i = i by simp [r]]
        exact e2.symm
      · exact (hf.adj _ _ (by simp only [r, sj, not_le.mpr h, show ¬j.val + 1 ≤ i.val by omega, ↓reduceDIte]; omega)).symm
  by_cases eq : n = H.card
  · exact eq ▸ (show HasC G H n from ⟨_, cyc⟩)
  -- An outside vertex must touch the cycle and can extend the rotated path.
  let g := f ∘ r
  have sub := cyc_verts_sub cyc
  obtain ⟨x, hx, hnX⟩ := exists_mem_notMem_of_card_lt_card
    (show (verts g).card < H.card by rw [cyc_verts_card cyc]; omega)
  have htouch : ¬ Disjoint (verts g) (H.filter (G.Adj x)) := by
    intro ds
    have hc := card_le_card (union_subset sub (filter_subset (G.Adj x) H))
    rw [card_union_of_disjoint ds, cyc_verts_card cyc] at hc
    have d := hd x hx
    unfold degIn at d
    clear * - hc sz d
    omega
  obtain ⟨_, hv, hxv⟩ := not_disjoint_iff.mp htouch
  obtain ⟨k, _, rfl⟩ := mem_image.mp hv
  let _ : NeZero n := ⟨by omega⟩
  have shift : ChainOn G H (fun j : Fin n => g (k + j)) := by
    refine ⟨fun _ _ he => add_left_cancel (cyc.inj he), fun _ => cyc.mem _, fun j l h => ?_⟩
    have e : step (k + j) = k + l := by
      apply Fin.ext
      simp only [step, Fin.val_add, Nat.mod_add_mod, ← h, Nat.add_assoc]
    rw [← e]
    exact cyc.adj _
  have ax : k + a = k := add_zero k
  obtain ⟨j, _, ej⟩ := mem_image.mp (neigh _ shift (mem_filter.mpr ⟨hx, by
    rw [ax]; exact (mem_filter.mp hxv).2.symm⟩))
  exact (hnX (ej ▸ cyc_mem_verts (k + j))).elim

private lemma exists_low_deg_outside_longest {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {c : ℕ}
    (hc4 : 4 ≤ c) (hclt : c < S.card)
    {f : Fin c → V} (cf : Cyc G S f) (hmax : ∀ c', c < c' → ¬ HasC G S c') :
    ∃ v ∈ S \ verts f, degIn G S v ≤ S.card / 2 := by
  have cpos : 0 < c := by clear * - hc4; omega
  by_contra hhigh; push Not at hhigh
  set H := S \ verts f
  have hHc : H.card + c = S.card := by
    have := card_sdiff_add_card_eq_card (cyc_verts_sub cf); rw [cyc_verts_card cf] at this; exact this
  have hno_adj : ∀ (v : V) (hv : v ∈ H) (i : Fin c), ¬ (G.Adj v (f i) ∧ G.Adj v (f (step i))) := by
    intro v hv i ⟨hvi, hvs⟩
    have hvNot : ∀ t : Fin c, v ≠ f t := fun t h => (mem_sdiff.mp hv).2 (h ▸ cyc_mem_verts t)
    let q : Fin (c + 1) → V := fun t =>
      if t.val = 0 then v else f ⟨(i.val + t.val) % c, Nat.mod_lt _ cpos⟩
    have hmod_inj := rotate_cancel i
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
        have heq := hmod_inj _ _ (Nat.mod_lt _ cpos) (Nat.mod_lt _ cpos) hval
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
          have : (⟨(i.val + t.val) % c, Nat.mod_lt _ cpos⟩ : Fin c) = i := by
            apply Fin.ext; dsimp; rw [htL, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [this]; exact hvi.symm
        · have hst : (step t).val = t.val + 1 := by
            change (t.val + 1) % (c + 1) = t.val + 1; exact Nat.mod_eq_of_lt (by omega)
          simp only [q, ht0, hst, ↓reduceIte, show ¬ t.val + 1 = 0 by omega]
          exact cyc_adj_shift (by omega) cf i t.val
  -- Neighbours on a longest cycle cannot be consecutive.
  have hdegC : ∀ v ∈ H, 2 * degIn G (verts f) v ≤ c := by
    intro v hv
    by_contra hgt
    let N := univ.filter fun i : Fin c => G.Adj v (f i)
    have hNcard : N.card = degIn G (verts f) v := by rw [verts, deg_image G f cf.inj]
    have hstep_inj : Function.Injective (step : Fin c → Fin c) := shift_inj (show 1 < c by omega)
    have hnotdisj : ¬ Disjoint N (N.image step) := by
      intro hd
      have h := card_le_univ (N ∪ N.image step)
      rw [card_union_of_disjoint hd, card_image_of_injective _ hstep_inj, Fintype.card_fin] at h
      clear * - h hNcard hgt
      omega
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨j, hjN, hjIm⟩ := hnotdisj
    obtain ⟨i, hiN, rfl⟩ := mem_image.mp hjIm
    have hvi : G.Adj v (f i) := (mem_filter.mp hiN).2
    have hvs : G.Adj v (f (step i)) := (mem_filter.mp hjN).2
    exact hno_adj v hv i ⟨hvi, hvs⟩
  -- Subtracting the cycle degrees leaves more than half the exterior order.
  have hdegH : ∀ v ∈ H, H.card + 1 ≤ 2 * degIn G H v := by
    intro v hv
    have hs := hhigh v hv
    have hc := hdegC v hv
    have hsplit : degIn G S v = degIn G (verts f) v + degIn G H v := by
      have hu : verts f ∪ H = S := union_sdiff_of_subset (cyc_verts_sub cf)
      rw [← hu, deg_union G disjoint_sdiff v]
    clear * - hs hc hsplit hHc
    omega
  have hH3 : 3 ≤ H.card := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < H.card)
    have h1 := hdegH v hv
    have hle := degIn_le_card_sub_one G hv
    clear * - h1 hle
    omega
  -- Close a longest path in the exterior.
  obtain ⟨g, cg⟩ := hamiltonian_of_half_plus hH3 hdegH
  -- Maximality of the original cycle bounds the exterior order.
  have hHlec : H.card ≤ c := by
    by_contra hgt; exact hmax H.card (by omega) (cyc_mono sdiff_subset ⟨g, cg⟩)
  -- The two ends of the exterior path each have at least two contacts on the cycle.
  let u := g ⟨0, by omega⟩
  let w := g ⟨H.card - 1, by omega⟩
  have hdegC_lo : ∀ x ∈ H, S.card / 2 + 2 - H.card ≤ degIn G (verts f) x := by
    intro x hx
    have hs := hhigh x hx
    have hsplit : degIn G S x = degIn G (verts f) x + degIn G H x := by
      have hu : verts f ∪ H = S := union_sdiff_of_subset (cyc_verts_sub cf)
      rw [← hu, deg_union G disjoint_sdiff x]
    have hle := degIn_le_card_sub_one G hx
    clear * - hs hsplit hle hH3
    omega
  let A := univ.filter fun i : Fin c => G.Adj u (f i)
  let B := univ.filter fun i : Fin c => G.Adj w (f i)
  have hAcard : A.card = degIn G (verts f) u := by rw [verts, deg_image G f cf.inj]
  have hBcard : B.card = degIn G (verts f) w := by rw [verts, deg_image G f cf.inj]
  have hA_lo : S.card / 2 + 2 - H.card ≤ A.card := by rw [hAcard]; exact hdegC_lo u (cg.mem _)
  have hB_lo : S.card / 2 + 2 - H.card ≤ B.card := by rw [hBcard]; exact hdegC_lo w (cg.mem _)
  -- A shorter arc in either direction could be replaced by the exterior path.
  have hdist : ∀ i ∈ A, ∀ j ∈ B, i ≠ j →
      H.card + 1 ≤ (j.val + c - i.val) % c ∧ H.card + 1 ≤ (i.val + c - j.val) % c := by
    intro i hi j hj hne
    have hui : G.Adj (f i) u := ((mem_filter.mp hi).2).symm
    have hwj : G.Adj w (f j) := (mem_filter.mp hj).2
    let d1 := (j.val + c - i.val) % c
    let d2 := (i.val + c - j.val) % c
    have hd1_pos : 1 ≤ d1 := distance_pos hne
    have hd1_lt : d1 < c := Nat.mod_lt _ cpos
    have hj_eq : j = ⟨(i.val + d1) % c, Nat.mod_lt _ cpos⟩ := by
      apply Fin.ext; dsimp [d1]
      rw [Nat.add_mod_mod, show i.val + (j.val + c - i.val) = j.val + c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have h1 : H.card + 1 ≤ d1 := by
      by_contra hlt
      exact hmax (c - d1 + H.card + 1) (by clear * - hlt hd1_lt; omega)
        (cyc_replace_arc_by_cyc_path hc4 hH3 cf cg i hd1_pos hd1_lt hui (hj_eq ▸ hwj))
    -- Reverse the exterior path to use the other arc.
    let grev : Fin H.card → V := fun t => g ⟨H.card - 1 - t.val, by omega⟩
    have cgrev : Cyc G (S \ verts f) grev := by
      clear * - grev cg hH3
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
    have hd2_pos : 1 ≤ d2 := distance_pos hne.symm
    have hd2_lt : d2 < c := Nat.mod_lt _ cpos
    have hi_eq : i = ⟨(j.val + d2) % c, Nat.mod_lt _ cpos⟩ := by
      apply Fin.ext; dsimp [d2]
      rw [Nat.add_mod_mod, show j.val + (i.val + c - j.val) = i.val + c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have h2 : H.card + 1 ≤ d2 := by
      by_contra hlt
      exact hmax (c - d2 + H.card + 1) (by clear * - hlt hd2_lt; omega)
        (cyc_replace_arc_by_cyc_path hc4 hH3 cf cgrev j hd2_pos hd2_lt
          (by simpa [grev, w] using hwj.symm)
          (by
            have hlast : grev ⟨H.card - 1, by omega⟩ = u := by simp [grev, u]
            rw [hlast, ← hi_eq]; exact hui.symm))
    exact ⟨h1, h2⟩
  -- The two arcs between distinct contacts exhaust the cycle.
  have hH_half : 2 * H.card + 2 ≤ c := by
    obtain ⟨i, hi⟩ := card_pos.mp (by clear * - hA_lo hHc hHlec; omega : 0 < A.card)
    obtain ⟨j, hj⟩ := card_pos.mp (by
      have : (B.erase i).card ≥ B.card - 1 := by
        by_cases hm : i ∈ B; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      clear * - hB_lo hHc hHlec this; omega : 0 < (B.erase i).card)
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    obtain ⟨h1, h2⟩ := hdist i hi j (mem_of_mem_erase hj) hne
    have hsum_d : (j.val + c - i.val) % c + (i.val + c - j.val) % c = c := by
      clear * - hne
      by_cases hlt : i.val < j.val
      · rw [show j.val + c - i.val = (j.val - i.val) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun e => hne (Fin.ext e)
          omega
        rw [Nat.mod_eq_of_lt (by omega),
            show i.val + c - j.val = (i.val - j.val) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
    clear * - h1 h2 hsum_d
    omega
  -- The four shifts A, A+1, B+2 and B+3 must be pairwise disjoint.
  let sh (r : ℕ) (i : Fin c) : Fin c := ⟨(i.val + r) % c, Nat.mod_lt _ cpos⟩
  have hsh_inj : ∀ r, r < c → Function.Injective (sh r) := fun _ hr => shift_inj hr
  have hno_shift_AB : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ a ∈ A, ∀ b ∈ B, a ≠ sh r b := by
    intro r hr1 hr3 a ha b hb heq
    have hne : a ≠ b := by
      clear * - heq hc4 hr1 hr3
      intro h; rw [h] at heq
      have hv := congrArg Fin.val heq; dsimp [sh] at hv
      have : (b.val + r) % c = if b.val + r < c then b.val + r else b.val + r - c := by
        split_ifs with hl; exact Nat.mod_eq_of_lt hl
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv; split_ifs at hv <;> omega
    have h2 := (hdist a ha b hb hne).2
    have hval : (a.val + c - b.val) % c = r := by
      clear * - heq hc4 hr1 hr3
      rw [heq]; dsimp [sh]
      by_cases hl : b.val + r < c
      · rw [Nat.mod_eq_of_lt hl, show b.val + r + c - b.val = r + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmr : (b.val + r) % c = b.val + r - c := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmr, show b.val + r - c + c - b.val = r by omega, Nat.mod_eq_of_lt (by omega)]
    clear * - h2 hval hH3 hr3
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
      exact hsh_inj 2 (by clear * - hc4; omega) (Fin.ext (by dsimp [sh, step]; exact h1.trans h2.symm))
    exact hno_adj w (cg.mem _) b2 ⟨(mem_filter.mp hb2).2, hstep_b ▸ (mem_filter.mp hb1).2⟩
  have hd_AB : Disjoint (A ∪ A.image (sh 1)) (B.image (sh 2) ∪ B.image (sh 3)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases mem_union.mp hz1 with hA | hA1 <;> rcases mem_union.mp hz2 with hB2 | hB3
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hB2; exact hno_shift_AB 2 (by omega) (by omega) _ hA b hb rfl
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hB3; exact hno_shift_AB 3 (by omega) (by omega) _ hA b hb rfl
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA1; obtain ⟨b, hb, heq⟩ := mem_image.mp hB2
      have hab : a = sh 1 b := hsh_inj 1 (by clear * - hc4; omega) (by
        apply Fin.ext; dsimp [sh]
        have hv := congrArg Fin.val heq; dsimp [sh] at hv
        rw [Nat.mod_add_mod, show b.val + 1 + 1 = b.val + 2 by omega]; exact hv.symm)
      exact hno_shift_AB 1 (by omega) (by omega) a ha b hb hab
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA1; obtain ⟨b, hb, heq⟩ := mem_image.mp hB3
      have hab : a = sh 2 b := hsh_inj 1 (by clear * - hc4; omega) (by
        apply Fin.ext; dsimp [sh]
        have hv := congrArg Fin.val heq; dsimp [sh] at hv
        rw [Nat.mod_add_mod, show b.val + 2 + 1 = b.val + 3 by omega]; exact hv.symm)
      exact hno_shift_AB 2 (by omega) (by omega) a ha b hb hab
  have htot := card_le_univ ((A ∪ A.image (sh 1)) ∪ (B.image (sh 2) ∪ B.image (sh 3)))
  rw [card_union_of_disjoint hd_AB, card_union_of_disjoint hd01, card_union_of_disjoint hd23,
      card_image_of_injective _ (hsh_inj 1 (by clear * - hc4; omega)),
      card_image_of_injective _ (hsh_inj 2 (by clear * - hc4; omega)),
      card_image_of_injective _ (hsh_inj 3 (by clear * - hc4; omega)), Fintype.card_fin] at htot
  clear * - htot hH_half hA_lo hB_lo hHc
  omega

/-! ## Weak pancyclicity above the quadratic threshold -/

/-- Bondy's argument, restricted here to target lengths at least four. -/
private theorem bondy_weakly_pancyclic {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (he : S.card ^ 2 / 4 < edgeCount G S) {m ℓ : ℕ} (hm : 4 ≤ m) (hmℓ : m ≤ ℓ)
    (hℓ : HasC G S ℓ) : HasC G S m := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S ℓ with
  | _ n ih =>
    subst hn
    by_cases hmeq : m = ℓ
    · exact hmeq ▸ hℓ
    have hℓ_le : ℓ ≤ S.card := by obtain ⟨f, c⟩ := hℓ; exact cyc_le_card c
    have hn4 : 5 ≤ S.card := by omega
    -- Deleting a vertex of degree at most half the order preserves the density inequality.
    have hpeel : ∀ v ∈ S, degIn G S v ≤ S.card / 2 →
        (S.erase v).card ^ 2 / 4 < edgeCount G (S.erase v) := by
      intro v hv hd
      have hcard := card_erase_of_mem hv
      have hedge := edgeCount_erase G hv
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
    -- Choose a longest cycle.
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
    · -- Shorten the Hamiltonian cycle, leaving one exterior vertex.
      obtain ⟨f', cf'⟩ := bondy_cn_minus_one hn4 he (hham ▸ ⟨f, cf⟩)
      have hcard_sd : (S \ verts f').card = 1 := by
        have := card_sdiff_add_card_eq_card (cyc_verts_sub cf'); rw [cyc_verts_card cf'] at this; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (S \ verts f').card)
      have hvS : v ∈ S := (mem_sdiff.mp hv).1
      have hsub_er : verts f' ⊆ S.erase v := by
        intro x hx; exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hx), cyc_verts_sub cf' hx⟩
      by_cases hlow : degIn G S v ≤ S.card / 2
      · exact cyc_mono (erase_subset v S)
          (ih (S.erase v).card (by rw [card_erase_of_mem hvS]; omega)
            (hpeel v hvS hlow) (by omega : m ≤ S.card - 1) ⟨f', cyc_sub hsub_er cf'⟩ rfl)
      · have hvf : degIn G (verts f') v = degIn G S v := by
          have heq : verts f' = S.erase v := eq_of_subset_of_card_le hsub_er
            (by rw [cyc_verts_card cf', card_erase_of_mem hvS])
          rw [heq]; unfold degIn; congr 1; ext x; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
        exact cycles_of_high_deg_outside cf' hv (by omega) (by omega) (by omega)
    · -- Peel a low-degree exterior vertex without disturbing the cycle.
      obtain ⟨v, hv, hlow⟩ := exists_low_deg_outside_longest (by omega) (by omega) cf hmax
      have hvS : v ∈ S := (mem_sdiff.mp hv).1
      have hsub_er : verts f ⊆ S.erase v := by
        intro x hx; exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hx), cyc_verts_sub cf hx⟩
      exact cyc_mono (erase_subset v S)
        (ih (S.erase v).card (by rw [card_erase_of_mem hvS]; omega)
          (hpeel v hvS hlow) (by omega : m ≤ c) ⟨f, cyc_sub hsub_er cf⟩ rfl)

private theorem cycle_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    (hn : 3 ≤ n) : cycleGraph n ⊑ G.induce (S : Set V) ↔ HasC G S n := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val, fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property, fun i => f.toHom.map_rel ?_⟩
    by_cases hi : i.val + 1 < n
    · have t : step i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      rw [t]
      exact cycleGraph_step_adj hn hi
    · have t : step i = ⟨0, by omega⟩ := Fin.ext (by
        simp only [step, show i.val + 1 = n by omega, Nat.mod_self])
      rw [t]
      have e : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [e]
      exact cycleGraph_wrap_adj hn
  · rintro ⟨f, c⟩
    exact cycleGraph_copy_of_fin hn (fun i => ⟨f i, c.mem i⟩)
      (fun _ _ e => c.inj (congrArg Subtype.val e)) c.adj

end C7Bondy

open C7Bondy in
theorem bondy_weakly_pancyclic_c7 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (he : S.card * S.card / 4 < edgeCount G S)
    (hl : ∃ L ≥ 7, cycleGraph L ⊑ G.induce (S : Set V)) :
    cycleGraph 7 ⊑ G.induce (S : Set V) := by
  obtain ⟨L, hL, c⟩ := hl
  exact (cycle_iff (by omega)).mpr (bondy_weakly_pancyclic (by rwa [sq])
    (by omega) hL ((cycle_iff (by omega)).mp c))

/-! ## The extremal bound across a cut vertex -/

def c7AllUpTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && c7AllUpTo p n

lemma c7AllUpTo_spec {p : ℕ → Bool} {n i : ℕ}
    (h : c7AllUpTo p n = true) (hi : i ≤ n) : p i = true := by
  induction n with
  | zero => exact (show i = 0 by omega).symm ▸ h
  | succ n ih =>
    rw [c7AllUpTo, Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega)

private lemma exC7_large {n : ℕ} (hn : 12 ≤ n) : exC7 n = n * n / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]; rfl

private lemma exC7_large_cut {a b : ℕ} (ha : 2 ≤ a) (hb : 12 ≤ b) :
    exC7 a + exC7 b ≤ exC7 (a + b - 1) := by
  have u : 4 * exC7 a ≤ (a - 1) * (a - 1) + 8 * (a - 1) := by
    by_cases h : 12 ≤ a
    · rw [exC7_large h]
      have e := Nat.sub_add_cancel (show 1 ≤ a by omega)
      have f : a * a ≤ (a - 1) * (a - 1) + 8 * (a - 1) := by nlinarith
      omega
    · interval_cases a <;> norm_num [exC7]
  rw [exC7_large hb, exC7_large (n := a + b - 1) (by omega), show a + b - 1 = a - 1 + b by omega]
  have e : (a - 1) * (a - 1) + 8 * (a - 1) + b * b ≤
      (a - 1 + b) * (a - 1 + b) := by nlinarith [Nat.mul_le_mul_left (a - 1) hb]
  omega

private lemma exC7_cut {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    exC7 a + exC7 b ≤ exC7 (a + b - 1) := by
  by_cases h : 12 ≤ b
  · exact exC7_large_cut ha h
  by_cases g : 12 ≤ a
  · rw [add_comm a b, add_comm (exC7 a)]; exact exC7_large_cut hb g
  have cert : c7AllUpTo (fun x => c7AllUpTo (fun y =>
      decide (exC7 (x+2) + exC7 (y+2) ≤ exC7 (x+y+3))) 9) 9 = true := by decide
  have h1 := c7AllUpTo_spec cert (show a - 2 ≤ 9 by omega)
  have h2 := c7AllUpTo_spec (n := 9) h1 (show b - 2 ≤ 9 by omega)
  have r := of_decide_eq_true h2
  rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
    show a - 2 + (b - 2) + 3 = a + b - 1 by omega] at r

private lemma exC7_ge {n : ℕ} (hn : 7 ≤ n) :
    n * n / 4 ≤ exC7 n ∧ max (2 * n) (3 * n - 6) ≤ exC7 n := by
  by_cases h : 12 ≤ n
  · rw [exC7_large h]
    have := Nat.mul_le_mul_right n h
    omega
  · interval_cases n <;> norm_num [exC7]


private lemma c7_separate {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hn : 7 ≤ S.card) {z : V} (hz : z ∈ S)
    (nc : ¬ (G.induce ((S.erase z : Finset V) : Set V)).Connected) :
    ∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card - 1 = S.card ∧ edgeCount G S = edgeCount G A + edgeCount G B := by
  classical
  let D := S.erase z
  let H := G.induce (D : Set V)
  have ne : Nonempty (↥D) := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by unfold D; rw [card_erase_of_mem hz]; omega)
    exact ⟨⟨x, hx⟩⟩
  have h : ¬ H.Preconnected := fun h => nc ⟨h⟩
  unfold SimpleGraph.Preconnected at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  let T := (univ.filter fun i : D => H.Reachable u i).image Subtype.val
  let B := S \ T
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => mem_of_mem_erase i.property
  have zt : z ∉ T := by
    intro hz'
    obtain ⟨i, _, e⟩ := mem_image.mp hz'
    exact (mem_erase.mp i.property).1 e
  have zb : z ∈ B := mem_sdiff.mpr ⟨hz, zt⟩
  have vt : v.val ∉ T := by
    intro hv
    obtain ⟨i, hi, e⟩ := mem_image.mp hv
    exact huv ((Subtype.ext e : i = v) ▸ (mem_filter.mp hi).2)
  have ut : u.val ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩)
  have vb : v.val ∈ B.erase z := mem_erase.mpr ⟨(mem_erase.mp v.property).1,
    mem_sdiff.mpr ⟨mem_of_mem_erase v.property, vt⟩⟩
  have ha := card_pos.mpr (show T.Nonempty from ⟨_, ut⟩)
  have hb := card_pos.mpr (show (B.erase z).Nonempty from ⟨_, vb⟩)
  rw [card_erase_of_mem zb] at hb
  have sz := card_insert_of_notMem zt
  have sb : B.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  refine ⟨insert z T, insert_subset hz ts, B, sdiff_subset, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  have he : crossEdges G B T = degIn G T z := by
    rw [crossEdges_eq_sum_deg, sum_eq_single_of_mem _ zb]
    intro b hb' bn
    apply card_eq_zero.mpr
    refine filter_eq_empty_iff.mpr ?_
    intro w hw e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    let j : D := ⟨b, mem_erase.mpr ⟨bn, (mem_sdiff.mp hb').1⟩⟩
    have hij : H.Adj i j := e.symm
    exact (mem_sdiff.mp hb').2 (mem_image_of_mem Subtype.val
      (mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hi).2.trans hij.reachable⟩))
  have s := edgeCount_union_disjoint G (show Disjoint T B from disjoint_sdiff)
  rw [show T ∪ B = S from union_sdiff_of_subset ts, crossEdges_comm, he] at s
  rw [edgeCount_insert G zt]
  omega

open C7Bondy in
theorem ex_c7_of_kopylov {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hkop : ∀ T : Finset V, 7 ≤ T.card →
      (3 ≤ T.card ∧ ∀ x ∈ T, (G.induce ((T.erase x : Finset V) : Set V)).Connected) →
      (∀ L : ℕ, 7 ≤ L → ¬ (cycleGraph L ⊑ G.induce (T : Set V))) →
      edgeCount G T ≤ max (2 * T.card) (3 * T.card - 6))
    (S : Finset V) (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V))) :
    edgeCount G S ≤ exC7 S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    by_cases lo : 7 ≤ S.card
    · by_cases hc : ∀ x ∈ S, (G.induce ((S.erase x : Finset V) : Set V)).Connected
      · by_cases high : S.card * S.card / 4 < edgeCount G S
        · exact (hkop S lo ⟨by omega, hc⟩ fun L hL c =>
            h7 (bondy_weakly_pancyclic_c7 G S high ⟨L, hL, c⟩)).trans (exC7_ge lo).2
        · exact (le_of_not_gt high).trans (exC7_ge lo).1
      push Not at hc
      obtain ⟨x, hx, hnc⟩ := hc
      obtain ⟨A, asub, B, bsub, ha, hb, la, lb, sz, edges⟩ := c7_separate G lo hx hnc
      have sub (T : Finset V) (ht : T ⊆ S) (lt : T.card < S.card) : edgeCount G T ≤ exC7 T.card :=
        ih _ lt T (fun c => h7 ((cycle_iff (by omega)).mpr
          (cyc_mono ht ((cycle_iff (by omega)).mp c)))) rfl
      rw [edges, ← sz]
      exact (Nat.add_le_add (sub A asub la) (sub B bsub lb)).trans (exC7_cut ha hb)
    · have h := edgeCount_le_choose2 G S
      generalize S.card = t at lo h ⊢
      interval_cases t <;> norm_num [exC7] at h ⊢ <;> omega


/-! ## Short simple paths and the two dense seeds -/

namespace C7Seed

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B S : Finset V} {x y z : V} {n : ℕ}

/-- A simple path of positive length, with all vertices in the indicated set. -/
def Route (G : SimpleGraph V) (U : Finset V) (n : ℕ) (x y : V) : Prop :=
  ∃ l : List V, l.length + 1 = n ∧ (x :: (l ++ [y])).Nodup ∧
    (x :: (l ++ [y])).IsChain G.Adj ∧ ∀ v ∈ x :: (l ++ [y]), v ∈ U

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Route.flip (p : Route G U n x y) : Route G U n y x := by
  obtain ⟨l, e, nd, ch, sub⟩ := p
  have rev : y :: (l.reverse ++ [x]) = (x :: (l ++ [y])).reverse := by simp
  refine ⟨l.reverse, by simpa using e, ?_⟩
  rw [rev, List.nodup_reverse, List.isChain_reverse]
  exact ⟨nd, ch.imp (fun _ _ h => h.symm), fun v hv => sub v (List.mem_reverse.mp hv)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Route.mono (p : Route G U n x y) (h : U ⊆ S) : Route G S n x y := by
  obtain ⟨l, e, nd, ch, sub⟩ := p
  exact ⟨l, e, nd, ch, fun v hv => h (sub v hv)⟩

omit [DecidableRel G.Adj] in
lemma Route.pre (p : Route G U n x y) (e : G.Adj z x) (hz : z ∉ U) :
    Route G (insert z U) (n + 1) z y := by
  obtain ⟨l, rfl, nd, ch, sub⟩ := p
  refine ⟨x :: l, rfl, List.nodup_cons.mpr ⟨fun h => hz (sub z h), nd⟩,
    List.isChain_cons_cons.mpr ⟨e, ch⟩, ?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (sub _ hv)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Route.close (p : Route G U 6 x y) (e : G.Adj x y) : cycleGraph 7 ⊑ G := by
  obtain ⟨l, len, nd, ch, sub⟩ := p
  obtain ⟨a,b,c,d,f,rfl⟩ : ∃ a b c d f, l = [a,b,c,d,f] := by
    clear nd ch sub
    cases l <;> [simp at len; rename_i _ l]
    cases l <;> [simp at len; rename_i _ l]
    cases l <;> [simp at len; rename_i _ l]
    cases l <;> [simp at len; rename_i _ l]
    cases l <;> [simp at len; rename_i _ l]
    cases l <;> simp_all
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at ch
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := ch
  exact has_c7_of_nodup _ _ _ _ _ _ _ nd e1 e2 e3 e4 e5 e6.1 e.symm

omit [DecidableEq V] in
lemma avoid (h : 2 ≤ A.card) (x : V) : ∃ y ∈ A, y ≠ x := by
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < A.card by rw [card_singleton]; omega)
  exact ⟨y, hy, fun e => hn (mem_singleton.mpr e)⟩

lemma neighbor_ne (h : 2 ≤ degIn G A x) (y : V) : ∃ b ∈ A, G.Adj x b ∧ b ≠ y := by
  obtain ⟨b, hb, ne⟩ := avoid (A := A.filter (G.Adj x)) h y
  exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2, ne⟩

/-- Path properties in one orientation of a bipartite pair. -/
structure Side (G : SimpleGraph V) [DecidableRel G.Adj] (U A B : Finset V) : Prop where
  deg : ∀ x ∈ A, 2 ≤ degIn G B x
  two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Route G U 2 x y
  three : ∀ x ∈ A, ∀ y ∈ B, Route G U 3 x y
  four : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Route G U 4 x y
  five : ∀ x ∈ A, ∀ y ∈ B, Route G U 5 x y
  six : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Route G U 6 x y

def full (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  A.filter (fun x => ∀ y ∈ B, G.Adj x y)

omit [DecidableEq V] in
lemma full_sub : full G A B ⊆ A := filter_subset _ _

omit [DecidableEq V] in
lemma full_adj (hx : x ∈ full G A B) (hy : y ∈ B) : G.Adj x y :=
  (mem_filter.mp hx).2 _ hy

/-- Each incomplete row consumes a missing edge. -/
lemma full_count (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B + A.card ≤ A.card * B.card + (full G A B).card := by
  rw [crossEdges_eq_sum_deg, full, card_filter, show A.card * B.card = ∑ _ ∈ A, B.card by simp]
  have ea : A.card = ∑ _ ∈ A, (1 : ℕ) := by simp
  conv_lhs => rhs; rw [ea]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  split
  · exact Nat.add_le_add_right (degIn_le_card G _ _) _
  · rename_i h
    have lt : B.filter (G.Adj u) ⊂ B := by
      refine ⟨filter_subset _ _, fun sub => h fun y hy => (mem_filter.mp (sub hy)).2⟩
    exact card_lt_card lt


lemma cut_le {b : ℕ} (h : ∀ u ∈ A, degIn G B u ≤ b) :
    crossEdges G A B ≤ A.card * b := by
  rw [crossEdges_eq_sum_deg]
  simpa using sum_le_sum (s := A) (g := fun _ => b) h

private lemma avoid_pair (h : 3 ≤ A.card) (x y : V) :
    ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < A.card from
      lt_of_le_of_lt (card_insert_le ..) (by rw [card_singleton]; omega))
  simp only [mem_insert, mem_singleton, not_or] at ne
  exact ⟨z,hz,ne⟩

private lemma extra_column (ha : A.card = n) (hb : B.card = n) (hn : 4 ≤ n)
    (he : n*n + 2 ≤ crossEdges G A B + n)
    {c d : V} (hc : c ∈ B) (hd : d ∈ B) (hne : c ≠ d) :
    ∃ e ∈ B, e ≠ c ∧ e ≠ d ∧ n ≤ degIn G A e + 1 := by
  let T := (B.erase c).erase d
  have st : T ⊆ B := (erase_subset ..).trans (erase_subset ..)
  have sz : T.card + 2 = n := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hd⟩), card_erase_of_mem hc, hb]
    omega
  by_contra! h
  have t : crossEdges G T A ≤ T.card * (n - 2) := by
    apply cut_le
    intro e he'
    obtain ⟨ed, ec, heb⟩ := show e ≠ d ∧ e ≠ c ∧ e ∈ B by simpa [T] using he'
    have := h e heb ec ed
    omega
  have sub : (B \ T).card = 2 := by
    have := card_sdiff_add_card_eq_card st
    omega
  have p := crossEdges_le_mul G (B \ T) A
  rw [sub, ha] at p
  have l := crossEdges_union_left G (T := A) (show Disjoint T (B \ T) from disjoint_sdiff)
  rw [union_sdiff_of_subset st, crossEdges_comm G B A] at l
  have h2 : n - 2 = T.card := by omega
  rw [h2] at t
  clear * - sz hn he l p t
  nlinarith

private lemma six_aux (ds : Disjoint A B) (hx : x ∈ A) (hy : y ∈ A) (xy : x ≠ y)
    {r e c d : V} (hr : r ∈ A) (rx : r ≠ x) (ry : r ≠ y)
    (he : e ∈ B) (ec : e ≠ c) (ed : e ≠ d) (xe : G.Adj x e) (er : G.Adj e r)
    (hc : c ∈ full G B A) (hd : d ∈ full G B A) (cd : c ≠ d) (ha : 4 ≤ A.card) :
    Route G (A ∪ B) 6 x y := by
  obtain ⟨s, hs, sn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,r} : Finset V).card < A.card from lt_of_le_of_lt (card_insert_le ..)
      (by have t := card_insert_le y ({r} : Finset V); rw [card_singleton] at t; omega))
  have cb := full_sub hc
  have db := full_sub hd
  have sep {i j : V} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j :=
    fun e => disjoint_left.mp ds hi (e ▸ hj)
  refine ⟨[e,r,c,s,d], rfl, ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton, not_or] at sn
    simp [sep hx he, rx.symm, sep hx cb, Ne.symm sn.1,
      sep hx db, xy, (sep hr he).symm, ec, (sep hs he).symm, ed, (sep hy he).symm, sep hr cb, Ne.symm sn.2.2,
      sep hr db, ry, (sep hs cb).symm, cd, (sep hy cb).symm, sep hs db, sn.2.1,
      (sep hy db).symm]
  · exact .cons_cons xe (.cons_cons er (.cons_cons (full_adj hc hr).symm
      (.cons_cons (full_adj hc hs) (.cons_cons (full_adj hd hs).symm
      (.cons_cons (full_adj hd hy) (.singleton _))))))
  · simp [hx, hy, hr, hs, he, cb, db]

/-- There are two complete columns, and among any remaining columns
one misses at most one row. These suffice even for the six-edge path. -/
theorem seed_side (ds : Disjoint A B) (ha : A.card = n) (hb : B.card = n) (hn : 4 ≤ n)
    (he : n*n + 2 ≤ crossEdges G A B + n) : Side G (A ∪ B) A B := by
  have ac : 2 ≤ (full G A B).card := by
    have := full_count G A B
    rw [ha, hb] at this
    omega
  have bc : 2 ≤ (full G B A).card := by
    have := full_count G B A
    rw [ha, hb, crossEdges_comm] at this
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (full G B A).card by omega)
  obtain ⟨d,hd,dc⟩ := avoid bc c
  have cb := full_sub hc
  have db := full_sub hd
  have sep {i j : V} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j :=
    fun e => disjoint_left.mp ds hi (e ▸ hj)
  constructor
  · intro x hx
    exact bc.trans (card_le_card fun b h => mem_filter.mpr ⟨full_sub h, (full_adj h hx).symm⟩)
  · intro x hx y hy xy
    refine ⟨[c], rfl, ?_, ?_, ?_⟩
    · simp [xy, (sep hx cb), (sep hy cb).symm]
    · simp [List.isChain_cons_cons, (full_adj hc hx).symm, full_adj hc hy]
    · simp [hx, hy, cb]
  · intro x hx y hy
    obtain ⟨r,hr,rx⟩ := avoid ac x
    obtain ⟨b,hh,by'⟩ := avoid bc y
    have ra := full_sub hr
    have bb := full_sub hh
    refine ⟨[b,r], rfl, ?_, ?_, ?_⟩
    · simp [by', rx.symm, sep hx bb, sep hx hy, (sep ra bb).symm, sep ra hy]
    · simp [List.isChain_cons_cons, (full_adj hh hx).symm, full_adj hh ra, full_adj hr hy]
    · simp [hx, hy, ra, bb]
  · intro x hx y hy xy
    obtain ⟨r,hr,rx,ry⟩ := avoid_pair (A := A) (by omega) x y
    refine ⟨[c,r,d], rfl, ?_, ?_, ?_⟩
    · simp [xy, rx.symm, ry, dc.symm, sep hx cb, sep hx db, (sep hr cb).symm,
        sep hr db, (sep hy cb).symm, (sep hy db).symm]
    · simp [List.isChain_cons_cons, (full_adj hc hx).symm, full_adj hc hr,
        (full_adj hd hr).symm, full_adj hd hy]
    · simp [hx, hy, hr, cb, db]
  · intro x hx y hy
    obtain ⟨r,hr,rx⟩ := avoid ac x
    obtain ⟨b,hh,by'⟩ := avoid bc y
    have ra := full_sub hr
    have bb := full_sub hh
    obtain ⟨e,eb,ey,eb',de⟩ := extra_column ha hb hn he hy bb by'.symm
    obtain ⟨s,hs,sx,sr⟩ := avoid_pair (A := A.filter (G.Adj e)) (by unfold degIn at de; omega) x r
    obtain ⟨sa,es⟩ := mem_filter.mp hs
    refine ⟨[b,s,e,r], rfl, ?_, ?_, ?_⟩
    · simp [sep hx bb, sx.symm, sep hx eb, rx.symm,
        sep hx hy, (sep sa bb).symm, eb'.symm, (sep ra bb).symm,
        by', sep sa eb, sr, sep sa hy, (sep ra eb).symm, ey, sep ra hy]
    · simp [List.isChain_cons_cons, (full_adj hh hx).symm, full_adj hh sa, es.symm,
        (full_adj hr eb).symm, full_adj hr hy]
    · simp [hx, hy, ra, bb, sa, eb]
  · intro x hx y hy xy
    obtain ⟨e,eb,ec,ed,de⟩ := extra_column ha hb hn he cb db dc.symm
    obtain ⟨r,hr,rx,ry⟩ := avoid_pair (A := A.filter (G.Adj e)) (by unfold degIn at de; omega) x y
    obtain ⟨ra,er⟩ := mem_filter.mp hr
    by_cases ex : G.Adj e x
    · exact six_aux ds hx hy xy ra rx ry eb ec ed ex.symm er hc hd dc.symm (by omega)
    have ey : G.Adj e y := by
      by_contra en
      have sub : A.filter (G.Adj e) ⊆ (A.erase x).erase y := by
        intro u hu
        obtain ⟨hu, eu⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨fun eq => en (eq ▸ eu), mem_erase.mpr ⟨fun eq => ex (eq ▸ eu), hu⟩⟩
      have le := card_le_card sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩), card_erase_of_mem hx] at le
      unfold degIn at de
      clear * - le de ha hn
      omega
    exact (six_aux ds hy hx xy.symm ra ry rx eb ec ed ey.symm er hc hd dc.symm (by omega)).flip


/-- Summing over all single-vertex deletions preserves a linear density bound. -/
private lemma average_five (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (r b : ℕ) (ha : 5 ≤ A.card)
    (base : ∀ T ⊆ A, T.card = 5 → r * crossEdges G T B ≤ T.card * b) :
    r * crossEdges G A B ≤ A.card * b := by
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    subst h
    by_cases heq : A.card = 5
    · exact base A Subset.rfl heq
    obtain ⟨v,hv,hmin⟩ := exists_min_image A (degIn G B) (card_pos.mp (by omega))
    have hlow : A.card * degIn G B v ≤ crossEdges G A B := by
      rw [crossEdges_eq_sum_deg]
      simpa using sum_le_sum (s := A) (f := fun _ => degIn G B v) hmin
    have dec := card_erase_lt_of_mem hv
    have ec := card_erase_add_one hv
    have recb := ih _ dec (A := A.erase v) (by omega)
      (fun T ht => base T (ht.trans (erase_subset ..))) rfl
    have split : crossEdges G (A.erase v) B + degIn G B v = crossEdges G A B := by
      rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, sum_erase_add _ _ hv]
    have aux : (A.erase v).card * crossEdges G A B ≤ A.card * crossEdges G (A.erase v) B := by
      rw [← ec, ← split] at hlow ⊢
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (A.erase v).card by omega)
    calc
      _ = r * ((A.erase v).card * crossEdges G A B) := by ring
      _ ≤ r * (A.card * crossEdges G (A.erase v) B) := Nat.mul_le_mul_left _ aux
      _ = A.card * (r * crossEdges G (A.erase v) B) := by ring
      _ ≤ A.card * ((A.erase v).card * b) := Nat.mul_le_mul_left _ recb
      _ = _ := by ring

theorem no55_density (ds : Disjoint A B) (asub : A ⊆ S) (bsub : B ⊆ S)
    (ha : 5 ≤ A.card) (hb : 5 ≤ B.card) (no : ¬ HasK55Minus3e G S) :
    25 * crossEdges G A B ≤ A.card * (21 * B.card) := by
  apply average_five G B _ _ ha
  intro T tsub ht
  rw [ht, crossEdges_comm, show 5 * (21 * B.card) = B.card * 105 by ring]
  apply average_five G T _ _ hb
  intro U usub hu
  have le : crossEdges G U T < 22 := by
    by_contra! h
    exact no ⟨U,T,usub.trans bsub,tsub.trans asub,ds.symm.mono usub tsub,hu,ht,h⟩
  omega

end C7Seed


/-- A four-edge path on one side prevents adjacent exterior vertices from
having distinct attachments there. In particular the vertices with two
or more attachments form an independent set. -/
theorem cap_indep_B_4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U B W : Finset V} (h7 : ¬ (cycleGraph 7 ⊑ G)) (ds : Disjoint W U)
    (p4 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → C7Seed.Route G U 4 x y)
    (deg : ∀ x ∈ W, 2 ≤ degIn G B x) :
    ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
  intro x hx y hy e
  obtain ⟨b, hb, xb, _⟩ := C7Seed.neighbor_ne (deg x hx) x
  obtain ⟨c, hc, yc, cb⟩ := C7Seed.neighbor_ne (deg y hy) b
  have r := (p4 b hb c hc cb.symm).pre xb (disjoint_left.mp ds hx)
  have out : y ∉ insert x U := by
    rw [mem_insert]
    exact not_or.mpr ⟨e.ne', disjoint_left.mp ds hy⟩
  exact h7 ((r.flip.pre yc out).close e.symm)

end R3OddSmall
