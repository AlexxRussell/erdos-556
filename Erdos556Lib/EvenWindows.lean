module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Keeping every edge incident with a vertex of weight at least two. -/
open SimpleGraph Finset
namespace Even556

variable {V : Type} {G : SimpleGraph V} {U : Finset V} {w : V → ℕ} {L : ℕ}

def retained (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (2 ≤ w x ∨ 2 ≤ w y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance retainedDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) :
    DecidableRel (retained G w).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ (2 ≤ w x ∨ 2 ≤ w y)))

lemma retained_deg [DecidableRel G.Adj] (x : V) (hx : 2 ≤ w x) :
    deg (retained G w) U x = deg G U x := by
  unfold deg
  congr 1
  ext y
  simp [retained, hx]

lemma retained_path {l : List V} (hp : IsSimplePath (retained G w) l) :
    IsSimplePath G l := ⟨hp.1, hp.2.imp (fun _ _ h => h.1)⟩

/-- Pairing consecutive vertices pays at least two per pair. -/
theorem retained_even_sum (l : List V) (h : l.IsChain (retained G w).Adj)
    (he : Even l.length) : l.length ≤ (l.map w).sum := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => simp at he
  | cons_cons x y l ih =>
    obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp h
    have ht' : Even l.length := by
      simp only [List.length_cons, Nat.even_iff] at he ⊢
      omega
    have := ih ht.tail ht'
    have h2 : 2 ≤ w x ∨ 2 ≤ w y := hxy.2
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A tight odd window has weights 0, 2, 0, 2, …, 0. Pairing from
the second position forces the first zero. The first edge then forces a
heavy second vertex, with no room for more than weight two. -/
theorem window_alternates (l : List V) (h : l.IsChain (retained G w).Adj)
    (ho : l.length % 2 = 1) (hs : (l.map w).sum + 1 ≤ l.length) :
    ∀ i (hi : i < l.length), w l[i] = 2 * (i % 2) := by
  induction l using List.twoStepInduction with
  | nil => simp at ho
  | singleton x =>
    simp at hs
    intro i hi
    rw [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simpa using hs
  | cons_cons x y l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hs ho
    have h₁ := retained_even_sum (y :: l) h.tail
      (by rw [Nat.even_iff,List.length_cons]; omega)
    have h₂ := retained_even_sum l.tail h.tail.tail.tail
      (by rw [Nat.even_iff,List.length_tail]; omega)
    have h₃ : (l.tail.map w).sum ≤ (l.map w).sum := by
      cases l <;> simp
    simp only [List.length_cons,List.map_cons,List.sum_cons] at h₁
    rw [List.length_tail] at h₂
    have hxy : 2 ≤ w x ∨ 2 ≤ w y := (List.isChain_cons_cons.mp h).1.2
    have hx : w x = 0 := by omega
    have hy : w y = 2 := by omega
    rintro (_|(_|i)) hi
    · exact hx
    · exact hy
    · simp only [List.length_cons] at hi
      have t := ih h.tail.tail (by omega) (by omega) i (by omega)
      simp only [List.getElem_cons_succ, t]
      omega

/-- On an odd window of L+1 vertices, the last L already use the entire
allowance. In particular the first weight vanishes. -/
theorem window_first_zero (he : Even L)
    (hw : ∀ l : List V, IsSimplePath G l → (∀ v ∈ l, v ∈ U) →
      l.length ≤ L+1 → (l.map w).sum ≤ L)
    {x : V} {xs : List V} (hp : IsSimplePath (retained G w) (x :: xs))
    (hs : ∀ v ∈ x :: xs, v ∈ U) (hl : L ≤ xs.length) : w x = 0 := by
  have ht : (xs.take L).length = L := by simp [min_eq_left hl]
  have h2 := hw ((x :: xs).take (L+1))
    (retained_path ⟨hp.1.take, hp.2.take _⟩)
    (fun v hv => hs v (List.take_subset _ _ hv))
    (by rw [List.length_take]; exact min_le_left ..)
  have hlen : ((x :: xs).take (L+1)).length = L+1 := by
    rw [List.take_succ_cons,List.length_cons,ht]
  have hodd := Nat.even_iff.mp he
  have h := window_alternates _ (hp.2.take (L+1)) (by omega) (by omega) 0 (by omega)
  simpa using h

/-- The first two vertices of a longer path would both begin saturated
windows. Their edge forbids two consecutive zero weights. -/
theorem retained_window (he : Even L)
    (hw : ∀ l : List V, IsSimplePath G l → (∀ v ∈ l, v ∈ U) →
      l.length ≤ L+1 → (l.map w).sum ≤ L)
    (l : List V) (hp : IsSimplePath (retained G w) l) (hs : ∀ v ∈ l, v ∈ U) :
    (l.map w).sum ≤ L := by
  apply hw l (retained_path hp) hs
  by_contra! h
  match l with
  | [] => simp at h
  | [x] => simp at h
  | x :: y :: ys =>
    simp only [List.length_cons] at h
    have h1 := window_first_zero he hw hp hs (by simp only [List.length_cons]; omega)
    have h2 := window_first_zero he hw (xs := ys) (x := y)
      ⟨(List.nodup_cons.mp hp.1).2,hp.2.tail⟩
      (fun v hv => hs v (List.mem_cons_of_mem _ hv)) (by omega)
    have hxy : 2 ≤ w x ∨ 2 ≤ w y := (List.isChain_cons_cons.mp hp.2).1.2
    omega

/-- The weaker budget on the original exterior graph, by taking blocks
of L vertices with at most one short block. -/
theorem block_window (hL : 0 < L)
    (hw : ∀ l : List V, IsSimplePath G l → (∀ v ∈ l, v ∈ U) →
      l.length ≤ L+1 → (l.map w).sum ≤ L)
    (l : List V) (hp : IsSimplePath G l) (hs : ∀ v ∈ l, v ∈ U) :
    (l.map w).sum ≤ l.length + L - 1 := by
  by_cases hl : L < l.length
  · have h1 := hw (l.take L) ⟨hp.1.take,hp.2.take _⟩
      (fun v hv => hs v (List.take_subset _ _ hv)) (by rw [List.length_take]; omega)
    have h2 := block_window hL hw (l.drop L) ⟨hp.1.drop,hp.2.drop _⟩
      (fun v hv => hs v (List.drop_subset _ _ hv))
    rw [List.length_drop] at h2
    have eq := congrArg (fun t : List V => (t.map w).sum) (List.take_append_drop L l)
    simp only [List.map_append, List.sum_append] at eq
    omega
  · cases l with
    | nil => simp
    | cons x xs =>
      have := hw (x :: xs) hp hs (by omega)
      simp only [List.length_cons] at *
      omega
termination_by l.length
decreasing_by rw [List.length_drop]; omega

end Even556
