module

public import Erdos556Lib.EvenShortcutArcs

@[expose] public section

/-! Count forbidden translates and deduce the chord and exterior degree caps. -/
open SimpleGraph Finset
namespace Even556
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {m k d t : ℕ} {f : Fin m → V}

/-- Oriented starts at clockwise distance d. A diameter has both orientations. -/
def shortcutStarts (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin m → V) (d : ℕ) :
    Finset (Fin m) := univ.filter fun i => G.Adj (f i) (f (shiftIndex i d))

/-- Cap before halving the diameter count. -/
def shortcutCap (k m d : ℕ) : ℕ :=
  if d % 2 = 1 ∧ d ≤ m - 2*k + 1 then 0 else if d = 2 then 2 else 2*(m/4)

namespace Shortcut

private theorem pair_bound (A : Finset (Fin m)) (ht : 0 < t) (hm : 3*t < m)
    (near : ∀ i ∈ A, ∀ j ∈ A, i.val < j.val →
      j.val - i.val = t ∨ j.val - i.val = m - t) : A.card ≤ 2 := by
  by_cases h : 1 < A.card
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
    have pairs (a : Fin m) (ha : a ∈ A) (b : Fin m) (hb : b ∈ A) :
        a.val = b.val ∨ a.val+t = b.val ∨ b.val+t = a.val ∨
          a.val+(m-t) = b.val ∨ b.val+(m-t) = a.val := by
      rcases lt_trichotomy a.val b.val with l|e|g
      · have := near a ha b hb l
        omega
      · exact Or.inl e
      · have := near b hb a ha g
        omega
    suffices A ⊆ {i,j} from (card_le_card this).trans card_le_two
    intro a ha
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    have ij := pairs i hi j hj
    have ai := pairs a ha i hi
    have aj := pairs a ha j hj
    have n : i.val ≠ j.val := fun e => ne (Fin.ext e)
    omega
  · omega

private theorem parity_bound (A : Finset (Fin m)) (b : ℕ)
    (h : ∀ B ⊆ A, ∀ p : ℕ, (∀ i ∈ B, i.val%2 = p) → B.card ≤ b) :
    A.card ≤ 2*b := by
  let P (i : Fin m) := i.val%2 = 0
  have h0 := h (A.filter P) (filter_subset _ _) 0 (fun _ hi => (mem_filter.mp hi).2)
  have h1 := h (A.filter fun i => ¬ P i) (filter_subset _ _) 1 (by
    intro i hi
    have hn : i.val%2 ≠ 0 := (mem_filter.mp hi).2
    omega)
  have hc := card_filter_add_card_filter_not (s:=A) P
  omega

private theorem translate_bound (A : Finset (Fin m)) (hd : d ≤ m)
    (avoid : ∀ i ∈ A, shiftIndex i d ∉ A) :
    (A ∪ A.image (fun i => shiftIndex i d)).card = 2*A.card := by
  have dis : Disjoint A (A.image (fun i => shiftIndex i d)) := by
    rw [Finset.disjoint_left]
    intro j hj h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact avoid i hi hj
  rw [card_union_of_disjoint dis, card_image_of_injective _ (shift_inj hd)]
  omega

private theorem no_step_two (A : Finset (Fin m)) (hm : 2 < m) (he : Even m)
    (avoid : ∀ i ∈ A, shiftIndex i 2 ∉ A) : A.card ≤ 2*(m/4) := by
  rw [Nat.even_iff] at he
  apply parity_bound
  intro B hB p hp
  let C := B ∪ B.image (fun i => shiftIndex i 2)
  have size : C.card = 2*B.card :=
    translate_bound B hm.le (fun i hi hj => avoid i (hB hi) (hB hj))
  have par (i : Fin m) (hi : i ∈ C) : i.val%2 = p := by
    rcases mem_union.mp hi with h|h
    · exact hp _ h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := hp _ hj
    rw [shift_val _ hm]
    split <;> omega
  have hc : C.card ≤ (range (m/2)).card := by
    apply card_le_card_of_injOn (fun i : Fin m => i.val/2)
    · intro i _
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj e
      have := par i hi
      have := par j hj
      exact Fin.ext (by dsimp at e; omega)
  rw [card_range, size] at hc
  omega

theorem mem_starts {i : Fin m} :
    i ∈ shortcutStarts G f d ↔ G.Adj (f i) (f (shiftIndex i d)) := by
  simp [shortcutStarts]

theorem no_odd (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (lo : 2 ≤ d) (hi : d ≤ m-2*k+1) (le : d ≤ m) (odd : d%2 = 1)
    (i : Fin m) : ¬ G.Adj (f i) (f (shiftIndex i d)) := by
  rw [Nat.even_iff] at he
  intro e
  exact hmin (m-d+1) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
    (chord_cycle c i (by omega) le e)

private theorem forward (i j : Fin m) (h : i.val < j.val) :
    shiftIndex i (j.val - i.val) = j := by
  apply Fin.ext
  rw [shift_val _ (by omega)]
  split <;> omega

end Shortcut
open Shortcut

/-- Necessary oriented bounds, including the two starts of each diameter. -/
theorem shortcut_starts_le (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (lo : 2 ≤ d) (hi : d ≤ m/2) :
    (shortcutStarts G f d).card ≤ shortcutCap k m d := by
  have me : m%2 = 0 := Nat.even_iff.mp he
  have bad := hmin (m-2) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
  unfold shortcutCap
  split
  next h =>
    suffices shortcutStarts G f d = ∅ by simp [this]
    exact eq_empty_iff_forall_notMem.mpr fun i hi' =>
      no_odd hm he c hmin lo h.2 (by omega) h.1 i (mem_starts.mp hi')
  next h =>
    split
    next eq =>
      subst d
      apply pair_bound _ (t:=1) (by decide) (by omega)
      intro i hi' j hj lt
      by_contra! hn
      have e := mem_starts.mp hj
      rw [← forward i j lt] at e
      exact bad (double_two c i (t:=j.val-i.val) (by omega) (by omega)
        (mem_starts.mp hi') e)
    next ne =>
      apply no_step_two _ (by omega) he
      intro i hi' hj
      exact bad (crossed c i (d:=d) (by omega) (by omega)
        (mem_starts.mp hi') (mem_starts.mp hj))

/-- Each exterior neighbourhood avoids its translate by four positions. -/
theorem shortcut_deg_half (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    {x : V} (hx : x ∈ S \ verts f) : deg G (verts f) x ≤ m/2 := by
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  have me := Nat.even_iff.mp he
  let A := univ.filter fun i => G.Adj x (f i)
  have avoid (i : Fin m) (hi : i ∈ A) (hj : shiftIndex i 4 ∈ A) : False := by
    apply hmin (m-4+2) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
    apply via_vertex c (shiftIndex i 4) (by omega : m-4 < m) hx
      (fun _ _ eq => ho (eq.symm ▸ vm _ _)) (mem_filter.mp hj).2
    rw [shift_back _ (by omega)]
    exact (mem_filter.mp hi).2
  have size := translate_bound A (by omega : 4 ≤ m) avoid
  have h := card_le_univ (A ∪ A.image (fun i => shiftIndex i 4))
  rw [Fintype.card_fin, size] at h
  rw [verts, deg_image G _ c.inj]
  change A.card ≤ _
  omega

/-- In the large range, each parity class contributes at most two neighbours. -/
theorem shortcut_deg_four (hk : 3 ≤ k) (hm : 2*k+2 ≤ m) (he : Even m) (c : Cyc G S f)
    (hmin : ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)
    (large : 4*k-4 ≤ m) {x : V} (hx : x ∈ S \ verts f) :
    deg G (verts f) x ≤ 4 := by
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  have me := Nat.even_iff.mp he
  rw [verts, deg_image G _ c.inj]
  apply parity_bound _ 2
  intro B hB p hp
  apply pair_bound _ (t:=2) (by decide) (by omega)
  intro i hi j hj lt
  have ip := hp _ hi
  have jp := hp _ hj
  by_contra! hn
  let a := j.val-i.val
  have low : 4 ≤ a := by unfold a; omega
  have high : a+4 ≤ m := by unfold a; omega
  have par : a%2 = 0 := by unfold a; omega
  have e : G.Adj x (f i) := (mem_filter.mp (hB hi)).2
  have e' : G.Adj x (f (shiftIndex i a)) := by
    rw [forward i j lt]
    exact (mem_filter.mp (hB hj)).2
  by_cases h : 2*k ≤ a+2
  · exact hmin (a+2) h (by omega) (Nat.even_iff.mpr (by omega))
      (via_vertex c i (by omega : a < m) hx (fun _ _ eq => ho (eq.symm ▸ vm _ _)) e e')
  apply hmin (m-a+2) (by omega) (by omega) (Nat.even_iff.mpr (by omega))
  apply via_vertex c (shiftIndex i a) (by omega : m-a < m) hx
    (fun _ _ eq => ho (eq.symm ▸ vm _ _)) e'
  rw [shift_back _ (by omega)]
  exact e

end Even556
