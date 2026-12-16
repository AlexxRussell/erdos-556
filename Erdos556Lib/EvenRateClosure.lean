module

public import Erdos556Lib.EvenRateDefs

@[expose] public section

/-! Degree-sum closure on a finite vertex set. The path enumeration, reversal
and rotation proofs are adapted from UniversalStability3k1, Section 7.
We only need paths spanning the entire set. -/
open SimpleGraph Finset
namespace Even556.RateClosure
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {W : Type} {G : SimpleGraph W} {n r : ℕ} {S : Finset W}

/-- Paths recorded by their vertex sequences, with order counted in vertices. -/
structure Seq (G : SimpleGraph W) (S : Finset W) (n : ℕ) (f : ℕ → W) : Prop where
  mem : ∀ i, i < n → f i ∈ S
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  adj : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))

def Short (G : SimpleGraph W) (S : Finset W) (r : ℕ) : Prop :=
  ∀ n, r ≤ n → ∀ f, Seq G S n f → ¬ G.Adj (f (n-1)) (f 0)

/-- A pair of endpoint chords closes the path with the second segment reversed. -/
theorem Short.no_turn (hs : Short G S r) (hr : 3 ≤ r) {f : ℕ → W}
    (h : Seq G S n f) (i j : ℕ) (hij : i ≤ j) (hj : j+1 < n) (hn : r + j ≤ n + i)
    (ha : G.Adj (f 0) (f (j+1))) (hb : G.Adj (f (n-1)) (f i)) : False := by
  let m := n+i-j
  let p := fun a : ℕ => if a ≤ i then a else n+i-a
  have hm : r ≤ m := by unfold m; omega
  have hp (a) (h' : a < m) : p a < n := by unfold p; unfold m at h'; split <;> omega
  have h0 : p 0 = 0 := if_pos (by omega)
  have hl : p (m-1) = j+1 := by unfold p m; split <;> omega
  apply hs m hm (fun a => f (p a))
  · constructor
    · exact fun a ha' => h.mem _ (hp a ha')
    · intro a b ha' hb' he
      have hh := h.inj _ _ (hp a ha') (hp b hb') he
      unfold p at hh
      unfold m at ha' hb'
      split at hh <;> split at hh <;> omega
    · intro a ha'
      have hn' := hp a (by omega)
      unfold m at ha'
      rcases lt_trichotomy a i with h'|h'|h'
      · rw [show p a = a from if_pos (by omega), show p (a+1) = a+1 from if_pos (by omega)]
        exact h.adj a (by omega)
      · subst a
        rw [show p i = i from if_pos le_rfl, show p (i+1) = n-1 by unfold p; split <;> omega]
        exact hb.symm
      · rw [show p a = p (a+1)+1 by unfold p; split <;> split <;> omega] at hn' ⊢
        exact (h.adj _ hn').symm
  · simpa only [hl, h0] using (show G.Adj (f (p (m-1))) (f (p 0)) by rw [hl,h0]; exact ha.symm)

variable [DecidableEq W]

/-- The two sets of path gaps to which the two endpoints are adjacent. -/
theorem seq_gap_counts [DecidableRel G.Adj] {f : ℕ → W} (hn : 2 ≤ n) (h : Seq G S n f) :
    let T := (range n).image f
    T ⊆ S ∧ T.card = n ∧
    (T.filter (G.Adj (f 0))).card =
      ((range (n-1)).filter fun i => G.Adj (f 0) (f (i+1))).card ∧
    (T.filter (G.Adj (f (n-1)))).card =
      ((range (n-1)).filter fun i => G.Adj (f (n-1)) (f i)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i hi => h.mem _ (mem_range.mp hi)
  · rw [card_image_of_injOn, card_range]
    exact fun i hi j hj => h.inj i j (mem_range.mp hi) (mem_range.mp hj)
  · symm
    apply card_bij (fun i _ => f (i+1))
    · intro i hi
      obtain ⟨hu,ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩,ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact Nat.succ.inj (h.inj _ _ (by omega) (by omega) he)
    · intro v hv
      obtain ⟨hu,ha⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      cases i with
      | zero => exact False.elim (ha.ne rfl)
      | succ i =>
        have := mem_range.mp hi
        exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,rfl⟩
  · symm
    apply card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨hu,ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact h.inj _ _ (by omega) (by omega) he
    · intro v hv
      obtain ⟨hu,ha⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      have := mem_range.mp hi
      have hne : i ≠ n-1 := fun e => ha.ne (congrArg f e.symm)
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,rfl⟩

omit [DecidableEq W] in
theorem Short.gap_disjoint [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    Disjoint ((range (n-1)).filter fun i => G.Adj (f 0) (f (i+1)))
      ((range (n-1)).filter fun i => G.Adj (f (n-1)) (f i)) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := mem_range.mp (mem_filter.mp hi).1
  exact hs.no_turn hr h i i le_rfl (by omega) (by omega) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Short.bound [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r) (hsize : S.card = r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    (S.filter (G.Adj (f 0))).card + (S.filter (G.Adj (f (n-1)))).card < S.card := by
  let T := (range n).image f
  obtain ⟨hst,ht,ht₁,ht₂⟩ := seq_gap_counts (by omega) h
  have him : (T.filter (G.Adj (f 0))).card + (T.filter (G.Adj (f (n-1)))).card ≤ n-1 := by
    rw [ht₁,ht₂,← card_union_of_disjoint (hs.gap_disjoint hr h hn)]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
      (le_of_eq (card_range _))
  have hEq : T = S := eq_of_subset_of_card_le hst (hsize.le.trans (hn.trans ht.ge))
  rw [← hEq, show T.card = n from ht]
  omega

/-- Adding an edge with endpoint degree sum at least the order preserves
the absence of a spanning cycle on `S`. -/
theorem Short.add_edge [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r) (hsize : S.card = r)
    (x y : W) (hxy : S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card) :
    Short (G ⊔ edge x y) S r := by
  intro n hn f h hc
  let nxt := fun a : ℕ => if a+1 < n then a+1 else 0
  have step (a : ℕ) (ha : a < n) : (G ⊔ edge x y).Adj (f a) (f (nxt a)) := by
    unfold nxt
    split
    · exact h.adj a ‹_›
    · rw [show a = n-1 by omega]; exact hc
  obtain ⟨a,ha,hbad⟩ : ∃ a < n, ¬ G.Adj (f a) (f (nxt a)) := by
    by_contra! hall
    apply hs n hn f ⟨h.mem,h.inj,?_⟩
    · simpa [nxt,show n-1+1 = n by omega] using hall (n-1) (by omega)
    · intro i hi
      simpa [nxt,hi] using hall i (by omega)
  let p := fun i : ℕ => if a+1+i < n then a+1+i else a+1+i-n
  have hp (i) (hi : i < n) : p i < n := by unfold p; split <;> omega
  have hp₀ : p 0 = nxt a := by unfold p nxt; split <;> omega
  have hp₁ : p (n-1) = a := by unfold p; split <;> omega
  have hinj (i j) (hi : i < n) (hj : j < n) (he : f (p i) = f (p j)) : i = j := by
    have hh := h.inj _ _ (hp i hi) (hp j hj) he
    unfold p at hh
    split at hh <;> split at hh <;> omega
  have hlast : f (p (n-1)) = x ∧ f (p 0) = y ∨ f (p (n-1)) = y ∧ f (p 0) = x := by
    rw [hp₁,hp₀]
    exact ((edge_adj ..).mp ((step a ha).resolve_left hbad)).1
  have hpath : Seq G S n (fun i => f (p i)) := by
    refine ⟨fun i hi => h.mem _ (hp i hi),hinj,?_⟩
    intro i hi
    have hp' : nxt (p i) = p (i+1) := by
      unfold nxt p
      split <;> split <;> split <;> omega
    have hadj := step (p i) (hp i (by omega))
    rw [hp'] at hadj
    rcases hadj with hadj|hadj
    · exact hadj
    exfalso
    have he := ((edge_adj ..).mp hadj).1
    have hneq : f (p i) ≠ f (p (n-1)) := fun e => by
      have := hinj i (n-1) (by omega) (by omega) e
      omega
    have hforb : f (p i) ≠ f (p 0) ∨ f (p (i+1)) ≠ f (p (n-1)) := by
      by_contra! he'
      have := hinj i 0 (by omega) (by omega) he'.1
      have := hinj (i+1) (n-1) (by omega) (by omega) he'.2
      omega
    rcases hlast with hlast|hlast <;> rcases he with he|he <;> rcases hforb with hh|hh <;>
      first | exact hneq (he.1.trans hlast.1.symm) | exact hh (he.1.trans hlast.2.symm)
            | exact hh (he.2.trans hlast.1.symm)
  have hlt := hs.bound hr hsize hpath hn
  rcases hlast with ⟨e,e'⟩|⟨e,e'⟩ <;> rw [e,e'] at hlt <;> omega

theorem pick_vertices {S : Finset W} (hn : n ≤ S.card) (x : W) :
    ∃ f : ℕ → W, (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) := by
  let e := S.equivFin.symm
  refine ⟨fun i => if h : i < S.card then (e ⟨i,h⟩).val else x, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [dif_pos (hi.trans_le hn)]
    exact Subtype.prop _
  · intro i j hi hj h
    dsimp only at h
    rw [dif_pos (hi.trans_le hn), dif_pos (hj.trans_le hn)] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))

lemma short_of_no_cycle [DecidableRel G.Adj] (hr : 3 ≤ r) (hsize : S.card = r)
    (hn : ¬ HasC G S r) : Short G S r := by
  intro n hn' f h hc
  obtain ⟨hs,ht,_,_⟩ := seq_gap_counts (by omega) h
  have hle := card_le_card hs
  rw [ht] at hle
  have he : n = r := by omega
  subst n
  apply hn
  refine ⟨fun i => f i.val, fun i j e => Fin.ext (h.inj _ _ i.isLt j.isLt e),
    fun i => h.mem _ i.isLt, ?_⟩
  intro i
  change G.Adj (f i.val) (f ((i.val + 1) % r))
  by_cases hi : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt hi]
    exact h.adj _ hi
  · rw [show i.val + 1 = r by omega, Nat.mod_self, show i.val = r - 1 by omega]
    exact hc

lemma Short.nonedge (h : Short G S r) (hr : 3 ≤ r) (hs : S.card = r) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! hcl
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f,hmem,hi⟩ := pick_vertices hs.ge x
  apply h r le_rfl f ⟨hmem,hi,?_⟩
  · exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega
  · intro i hi'
    exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega

/-- Each added edge lowers the number of missing ordered pairs in `S`, even
when the ambient vertex type is infinite. -/
theorem closure {G : SimpleGraph W} [DecidableRel G.Adj] (hr : 3 ≤ r) (hs : S.card = r) (h : Short G S r) :
    ∃ (H : SimpleGraph W) (_ : DecidableRel H.Adj), G ≤ H ∧ Short H S r ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ H.Adj x y → deg H S x + deg H S y < r := by
  by_cases stop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y → deg G S x + deg G S y < r
  · exact ⟨G, inferInstance, le_rfl, h, stop⟩
  push Not at stop
  obtain ⟨x,hx,y,hy,hxy,hn,hlarge⟩ := stop
  have h' := h.add_edge hr hs x y (hs.le.trans hlarge)
  obtain ⟨H,inst,leH,hH,closed⟩ := closure hr hs h'
  exact ⟨H,inst,le_sup_left.trans leH,hH,closed⟩
termination_by S.card * S.card - orderedEdgesIn G S
decreasing_by
  have hle : orderedEdgesIn (G ⊔ edge x y) S ≤ S.card * S.card :=
    crossEdges_le_card_mul_card _ S S
  have hlt : orderedEdgesIn G S < orderedEdgesIn (G ⊔ edge x y) S := by
    apply card_lt_card
    refine ⟨fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩, ?_⟩
    intro hsub
    have hmem : (x,y) ∈ (S ×ˢ S).filter (fun p => (G ⊔ edge x y).Adj p.1 p.2) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, Or.inr ((edge_adj ..).mpr
        ⟨Or.inl ⟨rfl,rfl⟩,hxy⟩)⟩
    exact hn (mem_filter.mp (hsub hmem)).2
  omega

end Even556.RateClosure
