module

public import Erdos556Lib.EvenShortcutPacking

@[expose] public section

/-! Sum the oriented chord counts and bound the edges on the cycle. -/
open SimpleGraph Finset
namespace Even556
open Shortcut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {m k d : ℕ} {f : Fin m → V}

/-- The shorter distances have one start per chord. Diameters have two. -/
def shortcutSum (k m : ℕ) : ℕ :=
  (∑ d ∈ Ico 2 (m/2), shortcutCap k m d) + shortcutCap k m (m/2) / 2

private theorem deg_distances (c : Cyc G S f) (i : Fin m) :
    deg G (verts f) (f i) =
      ((range m).filter (fun d => G.Adj (f i) (f (shiftIndex i d)))).card := by
  rw [verts, deg_image G _ c.inj]
  symm
  apply card_bij (fun d _ => shiftIndex i d)
  · intro d hd
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩
  · intro a ha b hb e
    exact shift_unique i (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hb).1) e
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := shift_exists i j
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,(mem_filter.mp hj).2⟩,rfl⟩

private theorem oriented_sum (c : Cyc G S f) :
    2 * edges G (verts f) = ∑ d ∈ range m, (shortcutStarts G f d).card := by
  rw [double]
  change crossEdges G (verts f) (verts f) = _
  rw [crossEdges_eq_sum_deg]
  change (∑ x ∈ univ.image f, deg G (verts f) x) = _
  rw [sum_image c.inj.injOn]
  simp_rw [deg_distances c, shortcutStarts, card_filter]
  exact sum_comm

private theorem reverse_count (f : Fin m → V) (hd : d ≤ m) :
    (shortcutStarts G f d).card = (shortcutStarts G f (m-d)).card := by
  apply card_bij (fun i _ => shiftIndex i d)
  · intro i hi
    rw [mem_starts, shift_back _ hd]
    exact (mem_starts.mp hi).symm
  · exact fun _ _ _ _ e => shift_inj hd e
  · intro i hi
    have e : shiftIndex (shiftIndex i (m-d)) d = i := by
      rw [shift_add, Nat.sub_add_cancel hd, shift_full]
    refine ⟨shiftIndex i (m-d), ?_, e⟩
    rw [mem_starts, e]
    exact (mem_starts.mp hi).symm

private theorem twice_sum (hm : 4 ≤ m) (he : Even m) (c : Cyc G S f) :
    2 * edges G (verts f) =
      2*m + 2*(∑ d ∈ Ico 2 (m/2), (shortcutStarts G f d).card) +
      (shortcutStarts G f (m/2)).card := by
  have me := Nat.even_iff.mp he
  let p := fun d => (shortcutStarts G f d).card
  have p0 : p 0 = 0 := by simp [p, shortcutStarts]
  have p1 : p 1 = m := by
    have u : shortcutStarts G f 1 = univ := by
      ext i
      simp only [mem_starts, mem_univ, iff_true]
      exact c.adj i
    simp [p,u]
  have rev : (∑ d ∈ Ico (m/2+1) m, p d) = ∑ d ∈ Ico 1 (m/2), p d := by
    apply sum_bij (fun d _ => m-d)
    · intro d hd
      obtain ⟨_,_⟩ := mem_Ico.mp hd
      exact mem_Ico.mpr (by omega)
    · intro d hd e he h
      obtain ⟨_,_⟩ := mem_Ico.mp hd
      obtain ⟨_,_⟩ := mem_Ico.mp he
      omega
    · intro d hd
      obtain ⟨_,_⟩ := mem_Ico.mp hd
      exact ⟨m-d, mem_Ico.mpr (by omega), by omega⟩
    · intro d hd
      exact reverse_count f (mem_Ico.mp hd).2.le
  rw [oriented_sum c]
  change (∑ d ∈ range m, p d) = 2*m + 2*(∑ d ∈ Ico 2 (m/2), p d) + p (m/2)
  rw [← sum_range_add_sum_Ico p (by omega : 1 ≤ m), sum_range_one, p0,
    ← sum_Ico_consecutive p (by omega : 1 ≤ m/2+1) (by omega : m/2+1 ≤ m),
    sum_Ico_succ_top (by omega : 1 ≤ m/2), rev,
    ← sum_Ico_consecutive p (by omega : 1 ≤ 2) (by omega : 2 ≤ m/2),
    Nat.Ico_succ_singleton 1, sum_singleton, p1]
  omega

/-- The parity follows from pairing opposite starts. -/
theorem shortcut_diameter_even (hm : 4 ≤ m) (he : Even m) (c : Cyc G S f) :
    Even (shortcutStarts G f (m/2)).card := by
  have := twice_sum hm he c
  exact Nat.even_iff.mpr (by omega)

/-- The closing cycle edge and every chord, with each diameter counted once. -/
theorem shortcut_edges_eq (hm : 4 ≤ m) (he : Even m) (c : Cyc G S f) :
    edges G (verts f) = m + ((∑ d ∈ Ico 2 (m/2), (shortcutStarts G f d).card) +
      (shortcutStarts G f (m/2)).card / 2) := by
  have := twice_sum hm he c
  omega

/-- This also permits tighter bounds on the starts after restricting the available edges. -/
theorem shortcut_edges_le_of_caps (hm : 4 ≤ m) (he : Even m) (c : Cyc G S f)
    (cap : ℕ → ℕ) (hcap : ∀ d, 2 ≤ d → d ≤ m/2 → (shortcutStarts G f d).card ≤ cap d) :
    edges G (verts f) ≤ m + ((∑ d ∈ Ico 2 (m/2), cap d) + cap (m/2) / 2) := by
  rw [shortcut_edges_eq hm he c]
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · exact sum_le_sum (fun d hd => hcap d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2.le)
  · exact Nat.div_le_div_right (hcap _ (by omega) le_rfl)

theorem shortcut_edges_le (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j) :
    edges G (verts f) ≤ m + shortcutSum k m :=
  shortcut_edges_le_of_caps (by omega) he c (shortcutCap k m)
    (fun _ => shortcut_starts_le hk hm he c hmin)

private theorem cap_half (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (d : ℕ) :
    shortcutCap k m d ≤ m/2 := by
  unfold shortcutCap
  split_ifs <;> omega

/-- Remove the odd distances 3,5,...,m-2k+1. Exactly k-3 ordinary
distances then remain strictly between distance two and the diameter. -/
private theorem ordinary_caps (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m)
    (small : m < 4*k-2) :
    (∑ d ∈ Ico 3 (m/2), shortcutCap k m d) ≤ (k-3)*(m/2) := by
  have me := Nat.even_iff.mp he
  let A := (range (m/2-k)).image fun i => 2*i+3
  have sub : A ⊆ Ico 3 (m/2) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have := mem_range.mp hi
    exact mem_Ico.mpr (by omega)
  have zero : (∑ d ∈ A, shortcutCap k m d) = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have := mem_range.mp hi
    unfold shortcutCap
    rw [if_pos (by omega)]
  have size : A.card = m/2-k := by
    unfold A
    rw [card_image_of_injective _ (by intro a b e; dsimp at e; omega), card_range]
  have remain : (Ico 3 (m/2) \ A).card = k-3 := by
    rw [card_sdiff_of_subset sub, Nat.card_Ico, size]
    omega
  rw [← sum_sdiff sub, zero, add_zero]
  calc
    _ ≤ ∑ _ ∈ Ico 3 (m/2) \ A, m/2 := sum_le_sum fun d _ => cap_half hk hm d
    _ = _ := by rw [sum_const, remain, smul_eq_mul]

theorem shortcut_edges_coarse (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (small : m < 4*k-2) :
    4 * edges G (verts f) ≤ (2*k-1)*m + 8 := by
  have h := shortcut_edges_le hk hm he c hmin
  have me := Nat.even_iff.mp he
  have two : shortcutCap k m 2 = 2 := by simp [shortcutCap]
  unfold shortcutSum at h
  rw [← sum_Ico_consecutive _ (by omega : 2 ≤ 3) (by omega : 3 ≤ m/2),
    Nat.Ico_succ_singleton 2, sum_singleton, two] at h
  have ordinary := ordinary_caps hk hm he small
  have diam := cap_half hk hm (m/2)
  calc
    _ ≤ 4 * (m + (2 + (k-3)*(m/2) + m/4)) := by omega
    _ ≤ (2*k-1)*m + 8 := by
      have eq : 2*(m/2) = m := by omega
      have mul : 2*((k-3)*(m/2)) = (k-3)*m := by
        rw [← mul_assoc, mul_comm 2, mul_assoc, eq]
      rw [show 2*k-1 = 2*(k-3)+5 by omega]
      nlinarith [show 4*(m/4) ≤ m by omega]

private theorem chord_degree (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (large : 4*k-2 ≤ m) (i : Fin m) : deg G (verts f) (f i) ≤ k+1 := by
  rw [deg_distances c]
  let A := (range m).filter fun d => G.Adj (f i) (f (shiftIndex i d))
  let B := A.filter fun d => 2 ≤ d ∧ d+2 ≤ m
  have me := Nat.even_iff.mp he
  have adj (a : ℕ) (ha : a ∈ B) : G.Adj (f i) (f (shiftIndex i a)) :=
    (mem_filter.mp (mem_filter.mp ha).1).2
  have bd (a : ℕ) (ha : a ∈ B) : 2 ≤ a ∧ a+2 ≤ m := (mem_filter.mp ha).2
  have par (a : ℕ) (ha : a ∈ B) : a%2 = 0 := by
    obtain ⟨lo,hi⟩ := bd a ha
    have e := adj a ha
    by_contra hn
    by_cases h : a ≤ m-2*k+1
    · exact no_odd hm he c hmin lo h (by omega) (by omega) i e
    apply no_odd hm he c hmin (d:=m-a) (by omega) (by omega) (by omega)
      (by omega) (shiftIndex i a)
    rw [shift_back _ (by omega)]
    exact e.symm
  have card : B.card ≤ k-1 := by
    rcases B.eq_empty_or_nonempty with h|hne
    · simp [h]
    let a := B.min' hne
    have ha : a ∈ B := B.min'_mem hne
    have par₀ := par a ha
    obtain ⟨lo,hi⟩ := bd a ha
    have width (b : ℕ) (hb : b ∈ B) : b-a ≤ 2*k-4 := by
      have ab : a ≤ b := B.min'_le _ hb
      obtain ⟨_,hi'⟩ := bd b hb
      have par' := par b hb
      by_contra hn
      apply hmin (b-a+2) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
      apply via_vertex c (shiftIndex i a) (by omega : b-a < m) (c.mem i) _ (adj _ ha)
      · rw [shift_add, Nat.add_sub_of_le ab]
        exact adj _ hb
      · intro t ht eq
        rw [shift_add] at eq
        have e : shiftIndex i 0 = shiftIndex i (a+t) := (shift_zero i).trans (c.inj eq)
        have := shift_unique i (by omega) (by omega) e
        omega
    suffices B.card ≤ (range (k-1)).card by simpa using this
    apply card_le_card_of_injOn (fun b => (b-a)/2)
    · intro b hb
      have := width b hb
      exact mem_range.mpr (by dsimp; omega)
    · intro b hb d hd e
      have hb' : a ≤ b := B.min'_le _ hb
      have hd' : a ≤ d := B.min'_le _ hd
      have := par b hb
      have := par d hd
      dsimp at e
      omega
  have sub : A ⊆ insert 1 (insert (m-1) B) := by
    intro d hd
    obtain ⟨dr,e⟩ := mem_filter.mp hd
    have := mem_range.mp dr
    have nz : d ≠ 0 := by
      intro h
      subst d
      rw [shift_zero] at e
      exact e.ne rfl
    simp only [mem_insert]
    by_cases h : d = 1
    · exact Or.inl h
    by_cases h' : d = m-1
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (mem_filter.mpr ⟨hd,by omega⟩))
  change A.card ≤ k+1
  have h := card_le_card sub
  have h₁ := card_insert_le 1 (insert (m-1) B)
  have h₂ := card_insert_le (m-1) B
  omega

/-- Only even chord offsets remain, and their span bounds each vertex degree. -/
theorem shortcut_edges_large (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (large : 4*k-2 ≤ m) : 2 * edges G (verts f) ≤ m*(k+1) := by
  rw [double]
  change crossEdges G (verts f) (verts f) ≤ _
  have h : crossEdges G (verts f) (verts f) ≤ (verts f).card*(k+1) := by
    apply cut_bound
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact chord_degree hk hm he c hmin large i
  rwa [vc c.inj] at h

/-- Total exterior incidences, also when the cycle spans all of S. -/
theorem shortcut_cross_le (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j) :
    crossEdges G (S \ verts f) (verts f) ≤
      (S.card - m) * (if 4*k-4 ≤ m then 4 else m/2) := by
  have sz : (S \ verts f).card = S.card - m := by
    rw [card_sdiff_of_subset c.sub, vc c.inj]
  rw [← sz]
  apply cut_bound
  intro x hx
  split
  · exact shortcut_deg_four hk hm he c hmin (by assumption) hx
  · exact shortcut_deg_half hk hm he c hmin hx

end Even556
