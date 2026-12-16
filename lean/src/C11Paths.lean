import C11PathsBasic

/-!
# Lemma 3. Robust alternating paths

After removing the endpoints, restrict to a single type of helper.
The degree bounds give the two end intersections and all three middle
intersections.  A pair of helpers, or the union of consecutive middle
intersections, supplies the fifth choice for the ten-edge path.
-/

namespace C11StrongBridge
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {R : SimpleGraph V} {A U S D T : Finset V} {u v : V}

private lemma inter_bound {X Y : Finset V} (hx : X ⊆ A) (hy : Y ⊆ A) :
    X.card + Y.card ≤ A.card + (X ∩ Y).card := by
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter X Y
  omega

private lemma common_bound (R : SimpleGraph V) (A : Finset V) (x y : V) :
    (A.filter (R.Adj x)).card + (A.filter (R.Adj y)).card ≤
      A.card + (common R A x y).card :=
  inter_bound (filter_subset _ _) (filter_subset _ _)

private lemma degree_restrict (R : SimpleGraph V) (x : V) (hs : S ⊆ A) :
    (A.filter (R.Adj x)).card + S.card ≤ A.card + (S.filter (R.Adj x)).card := by
  have he : (A.filter (R.Adj x)) ∩ S = S.filter (R.Adj x) := by
    ext z
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  simpa only [he] using inter_bound (filter_subset (R.Adj x) A) hs

private lemma common_mono (R : SimpleGraph V) (x y : V) (hs : S ⊆ A) :
    common R S x y ⊆ common R A x y :=
  inter_subset_inter (filter_subset_filter _ hs) (filter_subset_filter _ hs)

/-- Five helpers of degree at least six in an eight-set supply a pair
sharing five neighbors. Otherwise their omitted pairs would be disjoint. -/
lemma fiveHighPair (na : A.card = 8) (nt : 5 ≤ T.card)
    (deg : ∀ w ∈ T, 6 ≤ (A.filter (R.Adj w)).card) :
    ∃ w ∈ T, ∃ x ∈ T, w ≠ x ∧ 5 ≤ (common R A w x).card := by
  by_contra! h
  let miss := fun w => A \ A.filter (R.Adj w)
  have small (w) (hw : w ∈ T) : (miss w).card = 2 := by
    obtain ⟨x,hx,xw⟩ := pickOne (T := T) (by omega) w
    have := common_bound R A w x
    have := h w hw x hx xw.symm
    have := deg x hx
    have := deg w hw
    dsimp [miss]
    rw [card_sdiff_of_subset (filter_subset _ _)]
    omega
  have dis : (T : Set V).PairwiseDisjoint miss := by
    intro w hw x hx ne
    have cover : A.filter (R.Adj w) ∪ A.filter (R.Adj x) = A := by
      apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      have b := h w hw x hx ne
      unfold common at b
      have := card_union_add_card_inter (A.filter (R.Adj w)) (A.filter (R.Adj x))
      have := deg w hw
      have := deg x hx
      omega
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have m := (mem_sdiff.mp ha).1
    rw [← cover] at m
    exact (mem_union.mp m).elim (mem_sdiff.mp ha).2 (mem_sdiff.mp ha').2
  have sub : T.biUnion miss ⊆ A := by
    intro a ha
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp ha
    exact (mem_sdiff.mp hw).1
  have b := card_le_card sub
  rw [card_biUnion dis, sum_congr rfl small, sum_const, smul_eq_mul] at b
  omega

private def FirstTwo (R : SimpleGraph V) (A T : Finset V) : Prop :=
  ∃ w ∈ T, ∃ x ∈ T, w ≠ x ∧ ∀ y ∈ T, w ≠ y →
    5 ≤ (common R A w x ∪ common R A x y).card

/-- If no two helpers share five positions, the first and third helpers
cover the six-set. The middle helper then contributes its full five-set. -/
private lemma sixSetFirstTwo (ns : S.card = 6) (nt : 4 ≤ T.card)
    (deg : ∀ w ∈ T, 5 ≤ (S.filter (R.Adj w)).card) : FirstTwo R S T := by
  by_cases h : ∃ w ∈ T, ∃ x ∈ T, w ≠ x ∧ 5 ≤ (common R S w x).card
  · obtain ⟨w,hw,x,hx,wx,b⟩ := h
    exact ⟨w,hw,x,hx,wx,fun _ _ _ => b.trans (card_le_card subset_union_left)⟩
  push Not at h
  obtain ⟨w,hw,x,hx,wx⟩ := one_lt_card.mp (show 1 < T.card by omega)
  refine ⟨w,hw,x,hx,wx,?_⟩
  intro y hy wy
  have cover : S.filter (R.Adj w) ∪ S.filter (R.Adj y) = S := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    have b := h w hw y hy wy
    unfold common at b
    have := card_union_add_card_inter (S.filter (R.Adj w)) (S.filter (R.Adj y))
    have := deg w hw
    have := deg y hy
    omega
  apply le_trans (deg x hx)
  apply card_le_card
  intro a ha
  have m := (mem_filter.mp ha).1
  rw [← cover] at m
  rcases mem_union.mp m with hw' | hy'
  · exact mem_union_left _ (mem_inter.mpr ⟨hw',ha⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨ha,hy'⟩)

/-- The two profile parameters are the lower bounds at either end and in
the middle, respectively. The helpers in T avoid both endpoints. -/
private def Pool (R : SimpleGraph V) (A U : Finset V) (u v : V) : Prop :=
  ∃ T ⊆ U \ {u,v}, 4 ≤ T.card ∧ FirstTwo R A T ∧
    ∃ l m : ℕ, 2 ≤ l ∧ 4 ≤ m ∧
      (∀ w ∈ T, l ≤ (common R A u w).card ∧ l ≤ (common R A w v).card) ∧
      (∀ w ∈ T, ∀ x ∈ T, m ≤ (common R A w x).card)

private lemma poolOfDegree (l m t : ℕ) (hs : S ⊆ A) (ht : T ⊆ U \ {u,v})
    (nt : 4 ≤ T.card) (bl : 2 ≤ l) (bm : 4 ≤ m) (bs : S.card + m ≤ t + t)
    (bu : S.card + l ≤ (S.filter (R.Adj u)).card + t)
    (bv : S.card + l ≤ (S.filter (R.Adj v)).card + t)
    (deg : ∀ w ∈ T, t ≤ (S.filter (R.Adj w)).card)
    (choice : 5 ≤ m ∨ (S.card = 8 ∧ t = 6 ∧ 5 ≤ T.card) ∨ (S.card = 6 ∧ t = 5)) :
    Pool R A U u v := by
  have mid (w) (hw : w ∈ T) (x) (hx : x ∈ T) : m ≤ (common R S w x).card := by
    have := common_bound R S w x
    have := deg w hw
    have := deg x hx
    omega
  have pair : FirstTwo R S T := by
    rcases choice with five | ⟨ns,rfl,n⟩ | ⟨ns,rfl⟩
    · obtain ⟨w,hw,x,hx,wx⟩ := one_lt_card.mp (show 1 < T.card by omega)
      exact ⟨w,hw,x,hx,wx,fun _ _ _ =>
        (five.trans (mid w hw x hx)).trans (card_le_card subset_union_left)⟩
    · obtain ⟨w,hw,x,hx,wx,b⟩ := fiveHighPair ns n deg
      exact ⟨w,hw,x,hx,wx,fun _ _ _ => b.trans (card_le_card subset_union_left)⟩
    · exact sixSetFirstTwo ns nt deg
  obtain ⟨w,hw,x,hx,wx,b⟩ := pair
  refine ⟨T,ht,nt,⟨w,hw,x,hx,wx,?_⟩,l,m,bl,bm,?_,?_⟩
  · intro y hy wy
    exact (b y hy wy).trans (card_le_card (union_subset_union (common_mono R w x hs)
      (common_mono R x y hs)))
  · intro y hy
    have := deg y hy
    have := common_bound R S u y
    have := common_bound R S y v
    have := card_le_card (common_mono R u y hs)
    have := card_le_card (common_mono R y v hs)
    omega
  · intro i hi j hj
    exact (mid i hi j hj).trans (card_le_card (common_mono R i j hs))

private lemma poolPaths (ds : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (p : Pool R A U u v) :
    HasSimplePathIn R (A ∪ U) 6 u v ∧ HasSimplePathIn R (A ∪ U) 8 u v ∧
    HasSimplePathIn R (A ∪ U) 10 u v ∧
    ∀ f g : V, ∃ w ∈ U, w ≠ u ∧ w ≠ v ∧ w ≠ f ∧ w ≠ g ∧
      ∃ a ∈ common R A u w, ∃ b ∈ common R A w v, a ≠ b := by
  obtain ⟨T,ht,nt,⟨w,hw,x,hx,wx,two⟩,l,m,bl,bm,ends,mids⟩ := p
  have mem (i) (hi : i ∈ T) : i ∈ U ∧ i ≠ u ∧ i ≠ v := by
    simpa using ht hi
  have left (i) (hi : i ∈ T) := bl.trans (ends i hi).1
  have right (i) (hi : i ∈ T) := bl.trans (ends i hi).2
  have mid (i) (hi : i ∈ T) (j) (hj : j ∈ T) := bm.trans (mids i hi j hj)
  have mid' (i) (hi : i ∈ T) (j) (hj : j ∈ T) :=
    (show 3 ≤ 4 by decide).trans (mid i hi j hj)
  obtain ⟨y,hy,yw,yx⟩ := pickTwo (T := T) (by omega) w x
  obtain ⟨z,hz,zw,zx,zy⟩ := pickOutsideThree nt w x y
  obtain ⟨wu,wn,wm⟩ := mem w hw
  obtain ⟨xu,xn,xm⟩ := mem x hx
  obtain ⟨yu,yn,ym⟩ := mem y hy
  obtain ⟨zu,zn,zm⟩ := mem z hz
  have many := two y hy yw.symm
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,c,hc,h⟩ := exists_three_distinct (left w hw) (mid' w hw x hx) (right x hx)
    exact alt6 ds hu wu xu hv (by simp [wn.symm,xn.symm,hne,wx,wm,xm]) ha hb hc h
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,h⟩ := exists_four_distinct (left w hw) (mid' w hw x hx)
      (mid' x hx y hy) (right y hy) (by omega)
    exact alt8 ds hu wu xu yu hv
      (by simp [wn.symm,xn.symm,yn.symm,hne,wx,yw.symm,yx.symm,wm,xm,ym]) ha hb hc hd h
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,h⟩ := exists_five_distinct (left w hw) (mid w hw x hx)
      (mid x hx y hy) (mid y hy z hz) (right z hz) many
    exact alt10 ds hu wu xu yu zu hv
      (by simp [wn.symm,xn.symm,yn.symm,zn.symm,hne,wx,yw.symm,yx.symm,zw.symm,zx.symm,
        zy.symm,wm,xm,ym,zm]) ha hb hc hd he h
  · intro f g
    obtain ⟨i,hi,hf,hg⟩ := pickTwo (T := T) (by omega) f g
    exact ⟨i,(mem i hi).1,(mem i hi).2.1,(mem i hi).2.2,hf,hg,
      exists_two_distinct (left i hi) (right i hi)⟩

private lemma robustOfPool (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (p : ∀ u ∈ U, ∀ v ∈ U, Pool R A U u v) : Robust R A U := by
  have paths (u) (hu : u ∈ U) (v) (hv : v ∈ U) (ne : u ≠ v) :=
    poolPaths ds hu hv ne (p u hu v hv)
  refine ⟨fun u hu v hv e => no (cycle11_of_edge_path10 e (paths u hu v hv e.ne).2.2.1), ?_,
    fun u hu v hv ne => (paths u hu v hv ne).1,
    fun u hu v hv ne => (paths u hu v hv ne).2.1,
    fun u hu v hv ne => (paths u hu v hv ne).2.2.2,
    fun u hu v hv ne => (paths u hu v hv ne).2.2.1⟩
  intro u hu v hv ne
  obtain ⟨w,hw,wu,wv,_,_,a,ha,b,hb,ab⟩ := (paths u hu v hv ne).2.2.2 u v
  exact alt4 ds hu hw hv (by simp [wu.symm,wv,ne]) ha hb ab

private lemma without_two (T : Finset V) (u v : V) :
    T.card ≤ (T \ {u,v}).card + 2 := by
  have := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at this
  have := le_card_sdiff ({u,v} : Finset V) T
  omega

private lemma splitPool (k : ℕ) (h : k + k ≤ T.card + 1) (p q : V → Prop)
    (hp : ∀ w ∈ T, p w ∨ q w) :
    (∃ X ⊆ T, k ≤ X.card ∧ ∀ w ∈ X, p w) ∨
    (∃ X ⊆ T, k ≤ X.card ∧ ∀ w ∈ X, q w) := by
  have cover : T ⊆ T.filter p ∪ T.filter q := by
    intro w hw
    simp [hw,hp w hw]
  have := (card_le_card cover).trans (card_union_le _ _)
  by_cases b : k ≤ (T.filter p).card
  · exact .inl ⟨_,filter_subset _ _,b,fun _ hw => (mem_filter.mp hw).2⟩
  · exact .inr ⟨T.filter q,filter_subset _ _,by omega,fun _ hw => (mem_filter.mp hw).2⟩

/-- Variant 1. All five intersections have size at least |A| - 4.
This gives five on a nine-set and six on a ten-set. -/
lemma anchorDense (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U) (nu : 6 ≤ U.card)
    (na : 9 ≤ A.card) (deg : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) :
    Robust R A U := by
  apply robustOfPool no ds
  intro u hu v hv
  have := deg u hu
  have := deg v hv
  have := without_two U u v
  refine poolOfDegree (A.card - 4) (A.card - 4) (A.card - 2)
    (S := A) (T := U \ {u,v}) Subset.rfl Subset.rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_ (.inl (by omega))
  intro x hx
  have := deg x (mem_sdiff.mp hx).1
  omega

/-- Variants 2 and 4. On a nine-set, seven available helpers leave four
of one type, with profile (4,5,5,5,4). On an eight-set, nine available
helpers leave five of one type, with profile (3,4,4,4,3). -/
lemma anchorPairBound (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (nu : 27 ≤ U.card + 2 * A.card) (na : A.card = 8 ∨ A.card = 9) (sub : S ⊆ A)
    (ns : S.card + 2 = A.card)
    (deg : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2 ∨
      S.card ≤ (S.filter (R.Adj x)).card + 1) : Robust R A U := by
  have bounds (x) (hx : x ∈ U) :
      A.card ≤ (A.filter (R.Adj x)).card + 3 ∧ S.card ≤ (S.filter (R.Adj x)).card + 2 := by
    have := degree_restrict R x sub
    have := card_le_card (filter_subset_filter (R.Adj x) sub)
    rcases deg x hx with b | b <;> omega
  apply robustOfPool no ds
  intro u hu v hv
  have := bounds u hu
  have := bounds v hv
  have := without_two U u v
  rcases splitPool (T := U \ {u,v}) (13 - A.card) (by omega)
      (fun x => A.card ≤ (A.filter (R.Adj x)).card + 2)
      (fun x => S.card ≤ (S.filter (R.Adj x)).card + 1)
      (fun x hx => deg x (mem_sdiff.mp hx).1) with ⟨X,hX,n,h⟩ | ⟨X,hX,n,h⟩
  · refine poolOfDegree (A.card - 5) (A.card - 4) (A.card - 2) (S := A) Subset.rfl hX
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (by omega)
    intro x hx
    have := h x hx
    omega
  · refine poolOfDegree (A.card - 5) (A.card - 4) (S.card - 1) sub hX
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (by omega)
    intro x hx
    have := h x hx
    omega

lemma anchorNinePair (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (nu : 9 ≤ U.card) (na : A.card = 9) (sub : S ⊆ A) (ns : S.card + 2 = A.card)
    (deg : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2 ∨
      S.card ≤ (S.filter (R.Adj x)).card + 1) : Robust R A U :=
  anchorPairBound no ds (by omega) (.inr na) sub ns deg

lemma anchorPair (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (nu : 11 ≤ U.card) (na : A.card = 8 ∨ A.card = 9) (sub : S ⊆ A) (ns : S.card + 2 = A.card)
    (deg : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2 ∨
      S.card ≤ (S.filter (R.Adj x)).card + 1) : Robust R A U :=
  anchorPairBound no ds (by omega) na sub ns deg

/-- Variant 3. The endpoints can lie outside D. High helpers give
(2,4,4,4,2) with a middle of size at least five. Helpers containing
the fixed five-set give (2,5,5,5,2) by using that set as the anchor. -/
lemma anchorDesignated (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (du : D ⊆ U) (nd : 11 ≤ D.card) (na : A.card = 8) (sub : S ⊆ A) (ns : S.card = 5)
    (deg : ∀ x ∈ U, 4 ≤ (A.filter (R.Adj x)).card ∧ 2 ≤ (S.filter (R.Adj x)).card)
    (good : ∀ x ∈ D, 6 ≤ (A.filter (R.Adj x)).card ∨ S ⊆ A.filter (R.Adj x)) :
    Robust R A U := by
  apply robustOfPool no ds
  intro u hu v hv
  have := deg u hu
  have := deg v hv
  have := without_two D u v
  have ht : D \ {u,v} ⊆ U \ {u,v} :=
    fun _ hx => mem_sdiff.mpr ⟨du (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  rcases splitPool (T := D \ {u,v}) 5 (by omega)
      (fun x => 6 ≤ (A.filter (R.Adj x)).card) (fun x => S ⊆ A.filter (R.Adj x))
      (fun x hx => good x (mem_sdiff.mp hx).1) with ⟨X,hX,n,h⟩ | ⟨X,hX,n,h⟩
  · exact poolOfDegree 2 4 6 (S := A) Subset.rfl (hX.trans ht)
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) h (.inr (.inl ⟨na,rfl,n⟩))
  · refine poolOfDegree 2 5 5 sub (hX.trans ht) (by omega) le_rfl (by omega)
      (by omega) (by omega) (by omega) ?_ (.inl le_rfl)
    intro x hx
    have inc : S ⊆ S.filter (R.Adj x) :=
      fun _ ha => mem_filter.mpr ⟨ha,(mem_filter.mp (h x hx ha)).2⟩
    exact ns ▸ card_le_card inc

/-- In the high-degree-only alternative of Variant 3, the five-set
condition on the endpoints is unnecessary. -/
lemma anchorHigh (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint A U)
    (du : D ⊆ U) (nd : 11 ≤ D.card) (na : A.card = 8)
    (deg : ∀ x ∈ U, 4 ≤ (A.filter (R.Adj x)).card)
    (good : ∀ x ∈ D, 6 ≤ (A.filter (R.Adj x)).card) : Robust R A U := by
  apply robustOfPool no ds
  intro u hu v hv
  have := deg u hu
  have := deg v hv
  have := without_two D u v
  have ht : D \ {u,v} ⊆ U \ {u,v} :=
    fun _ hx => mem_sdiff.mpr ⟨du (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact poolOfDegree 2 4 6 (S := A) Subset.rfl ht (by omega) le_rfl le_rfl
    (by omega) (by omega) (by omega) (fun x hx => good x (mem_sdiff.mp hx).1)
    (.inr (.inl ⟨na,rfl,by omega⟩))

#print axioms fiveHighPair
#print axioms anchorHigh
#print axioms anchorDense
#print axioms anchorPairBound
#print axioms anchorNinePair
#print axioms anchorPair
#print axioms anchorDesignated
end C11StrongBridge
