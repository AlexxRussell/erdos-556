module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! A vertex-weighted path estimate by rotation and deletion, and its unit-weight case. -/

open Finset

namespace Even556
variable {V : Type} [DecidableEq V]

namespace Weighted

variable {G : SimpleGraph V} {S : Finset V} {w : V → ℕ} {l : List V} {a b : V}

/-- The endpoints are recorded explicitly to allow paths of order one. -/
private structure Ends (G : SimpleGraph V) (l : List V) (a b : V) : Prop where
  chain : l.IsChain G.Adj
  first : l.head? = some a
  last : l.getLast? = some b

private structure Best (G : SimpleGraph V) (S : Finset V) (w : V → ℕ)
    (l : List V) (a b : V) : Prop extends Ends G l a b where
  nd : l.Nodup
  sub : ∀ x ∈ l, x ∈ S
  longest : ∀ t : List V, IsSimplePath G t → (∀ x ∈ t, x ∈ S) → t.length ≤ l.length
  cheap : ∀ t : List V, t.Perm l → ∀ x y, Ends G t x y → w a + w b ≤ w x + w y

private lemma best_exists (G : SimpleGraph V) (w : V → ℕ) (hS : S.Nonempty) :
    ∃ (l : List V) (a b : V), Best G S w l a b := by
  classical
  obtain ⟨v, hv⟩ := hS
  let P := fun n : ℕ => ∃ t : List V, IsSimplePath G t ∧ (∀ x ∈ t, x ∈ S) ∧ t.length = n
  have h1 : P 1 := ⟨[v], by simp [IsSimplePath], by simp [hv], rfl⟩
  have hbound : 1 ≤ S.card := card_pos.mpr ⟨v, hv⟩
  let n := Nat.findGreatest P S.card
  have hn : 1 ≤ n := Nat.le_findGreatest hbound h1
  have hmax : ∀ t : List V, IsSimplePath G t → (∀ x ∈ t, x ∈ S) → t.length ≤ n := by
    intro t ht hs
    have hts : t.toFinset ⊆ S := fun x hx => hs x (List.mem_toFinset.mp hx)
    apply Nat.le_findGreatest _ (show P t.length from ⟨t, ht, hs, rfl⟩)
    rw [← List.toFinset_card_of_nodup ht.1]
    exact card_le_card hts
  let Q := fun m : ℕ => ∃ (t : List V) (x y : V), Ends G t x y ∧ t.Nodup ∧
    (∀ z ∈ t, z ∈ S) ∧ t.length = n ∧ w x + w y = m
  have hQ : ∃ m, Q m := by
    obtain ⟨t, ht, hs, he⟩ := Nat.findGreatest_spec hbound h1
    have hne : t ≠ [] := by
      intro h
      rw [h, List.length_nil] at he
      exact (show n ≠ 0 from Nat.ne_of_gt hn) he.symm
    exact ⟨_, t, _, _, ⟨ht.2, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne⟩,
      ht.1, hs, he, rfl⟩
  obtain ⟨l, a, b, he, hnd, hs, hl, hw⟩ := Nat.find_spec hQ
  refine ⟨l, a, b, he, hnd, hs, ?_, ?_⟩
  · rw [hl]
    exact hmax
  · intro t ht x y hxy
    rw [hw]
    exact Nat.find_min' hQ ⟨t, x, y, hxy, ht.symm.nodup hnd,
      fun z hz => hs z (ht.mem_iff.mp hz), ht.length_eq.trans hl, rfl⟩

/-- Every neighbour of a possible first vertex already belongs to the path. -/
private lemma Best.covers (h : Best G S w l a b) {t : List V} (ht : t.Perm l)
    (hc : t.IsChain G.Adj) {x : V} (hx : t.head? = some x) {z : V} (hz : z ∈ S)
    (hadj : G.Adj x z) : z ∈ l := by
  by_contra hn
  have hpath : IsSimplePath G (z :: t) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hn (ht.mem_iff.mp hm), ht.symm.nodup h.nd⟩,
      hc.cons ?_⟩
    simpa [hx] using hadj.symm
  have hs : ∀ u ∈ z :: t, u ∈ S := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hz
    · exact h.sub u (ht.mem_iff.mp hu)
  have hl := h.longest _ hpath hs
  rw [List.length_cons, ht.length_eq] at hl
  omega

/-- Closing a permutation of the longest path allows every vertex to come first. -/
private lemma Best.closed (h : Best G S w l a b) {t : List V} (ht : t.Perm l)
    {x y : V} (he : Ends G t x y) (hxy : G.Adj x y) :
    ∀ u ∈ l, ∀ z ∈ S, G.Adj u z → z ∈ l := by
  intro u hu z hz huz
  obtain ⟨L, R, rfl⟩ := List.mem_iff_append.mp (ht.mem_iff.mpr hu)
  by_cases hl : L = []
  · subst L
    exact h.covers ht he.chain rfl hz huz
  have hf : L.head? = some x :=
    (List.head?_append_of_ne_nil _ hl).symm.trans he.first
  have hb : (u :: R).getLast? = some y :=
    (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).symm.trans he.last
  have hc : ((u :: R) ++ L).IsChain G.Adj :=
    he.chain.right_of_append.append he.chain.left_of_append (by simpa [hf, hb] using hxy.symm)
  exact h.covers (List.perm_append_comm.trans ht) hc rfl hz huz

omit [DecidableEq V] in
private lemma reverse_chain {t : List V} (h : t.IsChain G.Adj) :
    t.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ ha => ha.symm)

variable [DecidableRel G.Adj]

private def fee (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (x y : V) : ℕ :=
  if G.Adj x y then w x + w y else 0

/-- Opposite endpoint charges on a single path edge. A double charge would close the path. -/
private lemma Best.charge (h : Best G S w l a b)
    (hout : ¬ ∀ u ∈ l, ∀ z ∈ S, G.Adj u z → z ∈ l)
    (L R : List V) (hl : l = L ++ R) (x y : V)
    (hx : L.getLast? = some x) (hy : R.head? = some y) :
    fee G w a y + fee G w b x ≤ w x + w y := by
  subst l
  have hnL : L ≠ [] := by rintro rfl; simp at hx
  have hnR : R ≠ [] := by rintro rfl; simp at hy
  have ha : L.head? = some a :=
    (List.head?_append_of_ne_nil _ hnL).symm.trans h.first
  have hb : R.getLast? = some b :=
    (List.getLast?_append_of_ne_nil _ hnR).symm.trans h.last
  by_cases h1 : G.Adj a y
  · have rot : Ends G (L.reverse ++ R) x b := by
      refine ⟨(reverse_chain h.chain.left_of_append).append h.chain.right_of_append ?_, ?_, ?_⟩
      · simpa [ha, hy] using h1
      · rw [List.head?_append_of_ne_nil _ (by simpa using hnL), List.head?_reverse, hx]
      · rw [List.getLast?_append_of_ne_nil _ hnR, hb]
    have hperm := (List.reverse_perm L).append_right R
    have h2 : ¬ G.Adj b x := fun h2 => hout (h.closed hperm rot h2.symm)
    have hc := h.cheap _ hperm _ _ rot
    simp only [fee, if_pos h1, if_neg h2]
    omega
  · by_cases h2 : G.Adj b x
    · have rot : Ends G (L ++ R.reverse) a y := by
        refine ⟨h.chain.left_of_append.append (reverse_chain h.chain.right_of_append) ?_, ?_, ?_⟩
        · simpa [hx, hb] using h2.symm
        · rw [List.head?_append_of_ne_nil _ hnL, ha]
        · rw [List.getLast?_append_of_ne_nil _ (by simpa using hnR), List.getLast?_reverse, hy]
      have hc := h.cheap _ ((List.reverse_perm R).append_left L) _ _ rot
      simp only [fee, if_neg h1, if_pos h2]
      omega
    · simp [fee, h1, h2]

omit [DecidableEq V] in
/-- Sum the charges by moving one edge to the right at a time. The two boundary
terms account for the missing charges before the first and after the last vertex. -/
private lemma sum_charges (f g w : V → ℕ) (x : V) (xs : List V) (b : V)
    (hb : (x :: xs).getLast? = some b)
    (hc : ∀ L R : List V, x :: xs = L ++ R → ∀ u v : V,
      L.getLast? = some u → R.head? = some v → f v + g u ≤ w u + w v) :
    ((x :: xs).map f).sum + ((x :: xs).map g).sum + w x + w b ≤
      2 * ((x :: xs).map w).sum + f x + g b := by
  induction xs generalizing x with
  | nil =>
    have hxb : x = b := by simpa using hb
    subst b
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega
  | cons y ys ih =>
    have hedge := hc [x] (y :: ys) rfl x y rfl rfl
    have htail := ih y (List.getLast?_cons_cons.symm.trans hb) (by
      intro L R he u v hu hv
      have hne : L ≠ [] := by rintro rfl; simp at hu
      apply hc (x :: L) R (by rw [List.cons_append, he]) u v _ hv
      exact (List.getLast?_append_of_ne_nil [x] hne).trans hu)
    simp only [List.map_cons, List.sum_cons] at htail ⊢
    omega

private lemma Best.fees (h : Best G S w l a b)
    (hout : ¬ ∀ u ∈ l, ∀ z ∈ S, G.Adj u z → z ∈ l) :
    (∑ x ∈ S, fee G w a x) + (∑ x ∈ S, fee G w b x) ≤ 2 * (l.map w).sum := by
  have hls : l.toFinset ⊆ S := fun x hx => h.sub x (List.mem_toFinset.mp hx)
  have hf : ∀ x, (∀ z ∈ S, G.Adj x z → z ∈ l) →
      (∑ y ∈ S, fee G w x y) = (l.map (fee G w x)).sum := by
    intro x hx
    rw [← List.sum_toFinset _ h.nd]
    refine (sum_subset hls ?_).symm
    intro y hy hny
    have hn : ¬ G.Adj x y := fun hadj => hny (List.mem_toFinset.mpr (hx y hy hadj))
    simp [fee, hn]
  rw [hf a (fun _ hz ha => h.covers (List.Perm.refl l) h.chain h.first hz ha),
    hf b (fun _ hz hb => h.covers (List.reverse_perm l) (reverse_chain h.chain)
      (List.head?_reverse.trans h.last) hz hb)]
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp h.first
  have hsum := sum_charges (fee G w a) (fee G w b) w a xs b h.last (h.charge hout)
  have haa : fee G w a a = 0 := by simp [fee]
  have hbb : fee G w b b = 0 := by simp [fee]
  rw [haa, hbb] at hsum
  omega

/-- Deleting a vertex removes the sum of both endpoint weights over its incident edges. -/
private lemma erase_weight (w : V → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : a ∈ S) :
    (∑ x ∈ S, w x * deg G S x) =
      (∑ x ∈ S.erase a, w x * deg G (S.erase a) x) + ∑ x ∈ S, fee G w a x := by
  have hd : ∀ x, w x * deg G S x = w x * deg G (S.erase a) x +
      (if G.Adj a x then w x else 0) := by
    intro x
    have he := deg_union G (disjoint_singleton_right.mpr (notMem_erase a S)) x
    rw [union_singleton, insert_erase ha] at he
    rw [he, Nat.mul_add]
    by_cases hax : G.Adj a x
    · simp [deg, filter_singleton, hax, hax.symm]
    · have hxa : ¬ G.Adj x a := fun h => hax h.symm
      simp [deg, filter_singleton, hax, hxa]
  have hf : (∑ x ∈ S, fee G w a x) = w a * deg G S a +
      ∑ x ∈ S.erase a, if G.Adj a x then w x else 0 := by
    unfold fee
    rw [← sum_filter, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm,
      sum_filter, ← add_sum_erase S (fun x => if G.Adj a x then w x else 0) ha]
    simp [deg]
  rw [hf, ← add_sum_erase S (fun x => w x * deg G S x) ha,
    sum_congr rfl (fun x (_ : x ∈ S.erase a) => hd x), sum_add_distrib]
  omega

omit [DecidableEq V] in
private lemma deg_inside {T : Finset V} (hT : T ⊆ S) (x : V)
    (hclosed : ∀ y ∈ S, G.Adj x y → y ∈ T) : deg G S x = deg G T x := by
  have he : S.filter (G.Adj x) = T.filter (G.Adj x) := by
    apply Subset.antisymm _ (filter_subset_filter _ hT)
    intro y hy
    obtain ⟨hs, ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hclosed y hs ha, ha⟩
  exact congrArg Finset.card he

private lemma split_weight {T : Finset V} (w : V → ℕ) (hT : T ⊆ S)
    (hclosed : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T) :
    (∑ x ∈ S, w x * deg G S x) =
      (∑ x ∈ T, w x * deg G T x) + ∑ x ∈ S \ T, w x * deg G (S \ T) x := by
  have hs := sum_union (disjoint_sdiff : Disjoint T (S \ T))
    (f := fun x => w x * deg G S x)
  rw [union_sdiff_of_subset hT] at hs
  rw [hs]
  congr 1
  · exact sum_congr rfl fun x hx => congrArg (w x * ·) (deg_inside hT x (hclosed x hx))
  · refine sum_congr rfl fun x hx => congrArg (w x * ·) (deg_inside sdiff_subset x ?_)
    intro y hy hxy
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hy, fun hyT => hxT (hclosed y hyT x hxS hxy.symm)⟩

end Weighted

open Weighted in
/-- If every simple path has weight at most `p`, the weighted degree sum is at most
`p` times the order. The graph need not be connected. -/
theorem weighted_path (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : V → ℕ) (p : ℕ)
    (hp : ∀ l : List V, IsSimplePath G l → (∀ x ∈ l, x ∈ S) → (l.map w).sum ≤ p) :
    (∑ x ∈ S, w x * deg G S x) ≤ p * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have small : ∀ T : Finset V, T ⊂ S → (∑ x ∈ T, w x * deg G T x) ≤ p * T.card :=
      fun T ht => ih T ht fun l hl hs => hp l hl fun x hx => ht.1 (hs x hx)
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨l, a, b, h⟩ := best_exists G w hS
    have ha : a ∈ l := List.mem_of_mem_head? h.first
    have hb : b ∈ l := List.mem_of_mem_getLast? h.last
    have hw := hp l ⟨h.nd, h.chain⟩ h.sub
    by_cases hclosed : ∀ u ∈ l, ∀ z ∈ S, G.Adj u z → z ∈ l
    · -- The path spans a whole component. Bound that part directly and remove it.
      let T := l.toFinset
      have hT : T ⊆ S := fun x hx => h.sub x (List.mem_toFinset.mp hx)
      have hn : T.Nonempty := ⟨a, List.mem_toFinset.mpr ha⟩
      have hleft : (∑ x ∈ T, w x * deg G T x) ≤ p * T.card := by
        calc
          _ ≤ ∑ x ∈ T, w x * T.card := sum_le_sum fun x _ =>
            Nat.mul_le_mul_left _ (deg_le G T x)
          _ = (l.map w).sum * T.card := by rw [← sum_mul, List.sum_toFinset _ h.nd]
          _ ≤ _ := Nat.mul_le_mul_right _ hw
      rw [split_weight (G := G) w hT (fun x hx y hy hxy =>
        List.mem_toFinset.mpr (hclosed x (List.mem_toFinset.mp hx) y hy hxy))]
      refine (Nat.add_le_add hleft (small _ (sdiff_ssubset hT hn))).trans ?_
      rw [← Nat.mul_add, card_sdiff_of_subset hT, Nat.add_sub_of_le (card_le_card hT)]
    · -- The cheaper endpoint can be deleted at cost at most p.
      have hfees := h.fees hclosed
      have cheap : ∃ x ∈ S, (∑ y ∈ S, fee G w x y) ≤ p := by
        by_cases hc : (∑ y ∈ S, fee G w a y) ≤ p
        · exact ⟨a, h.sub a ha, hc⟩
        · exact ⟨b, h.sub b hb, by omega⟩
      obtain ⟨x, hx, hc⟩ := cheap
      rw [erase_weight w G hx]
      refine (Nat.add_le_add (small _ (erase_ssubset hx)) hc).trans ?_
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hx]

/-- The unit weight specialization forces a path with at least `2*k-1` vertices. -/
theorem dense_path (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k : ℕ) (hk : 1 ≤ k) (he : (k-1)*S.card < edges G S) :
    ∃ l : List V, IsSimplePath G l ∧ (∀ x ∈ l, x ∈ S) ∧ 2*k-1 ≤ l.length := by
  by_contra h
  have hw : ∀ l : List V, IsSimplePath G l → (∀ x ∈ l, x ∈ S) →
      (l.map (fun _ => 1 : V → ℕ)).sum ≤ 2 * (k-1) := by
    intro l hl hs
    have hn : ¬ 2*k-1 ≤ l.length := fun hh => h ⟨l, hl, hs, hh⟩
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
    omega
  have hb := weighted_path G S _ _ hw
  simp only [Nat.one_mul] at hb
  have hd : 2 * edges G S = ∑ x ∈ S, deg G S x :=
    (double G S).trans (crossEdges_eq_sum_deg G S S)
  rw [← hd, Nat.mul_assoc] at hb
  omega

end Even556
