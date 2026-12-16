module

public import Erdos556Lib.EvenTailPaths

@[expose] public section

/-! Exterior masks on a cycle that cannot be extended by two vertices. -/
open SimpleGraph Finset
open scoped Fin.CommRing
namespace Even556
open Splice
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {L : ℕ} [NeZero L] {f : Fin L → V} {x y : V}

/-- The contact positions, translated by minus the offset. -/
def shiftedMask (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin L → V)
    (x : V) (i : Fin L) := univ.filter fun z => G.Adj x (f (z + i))

theorem shiftedMask_card (c : Cyc G S f) (x : V) (i : Fin L) :
    (shiftedMask G f x i).card = deg G (verts f) x := by
  have h : verts f = univ.image (fun z => f (z+i)) := by
    ext v
    simp only [verts, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z-i, by rw [sub_add_cancel]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z+i,rfl⟩
  rw [h, deg_image G _ (fun a b e => add_right_cancel (c.inj e))]
  rfl

/-- A collision at distance d replaces d edges by d+2. At distance L the
complementary arc has a single vertex, the common contact. -/
theorem collision_cycle (c : Cyc G S f) (hL : 2 ≤ L)
    {l : List V} (hp : IsSimplePath G l) (hs : ∀ v ∈ l, v ∈ S \ verts f)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) (hd : j-i ≤ L)
    (z : Fin L) (hi : G.Adj (l[i]'(by omega)) (f (z + (i : Fin L))))
    (hj' : G.Adj l[j] (f (z + (j : Fin L)))) : HasC G S (L+2) := by
  have p := segment_list hp hs hij.le hj
  have q := arc (A := verts f) (n := L-(j-i)+1) c hL (z + (j : Fin L))
    (by omega) (by omega) (fun _ _ => vm _ _)
  have eq : z + (j : Fin L) + (↑(L-(j-i)+1-1) : Fin L) = z + (i : Fin L) := by
    rw [add_assoc, ← Nat.cast_add, show j + (L-(j-i)+1-1) = i+L by omega,
      Nat.cast_add, Fin.natCast_self, add_zero]
  rw [eq] at q
  have t := ((p.append q sdiff_disjoint hj').mono (union_subset sdiff_subset c.sub)).close hi.symm
  rwa [show j-i+1+(L-(j-i)+1) = L+2 by omega] at t

theorem shiftedMask_disjoint (c : Cyc G S f) (hL : 2 ≤ L)
    (hc : ¬ HasC G S (L+2)) {l : List V} (hp : IsSimplePath G l)
    (hs : ∀ v ∈ l, v ∈ S \ verts f) {i j : Fin l.length}
    (hij : i < j) (hd : j.val-i.val ≤ L) :
    Disjoint (shiftedMask G f (l.get i) i.val) (shiftedMask G f (l.get j) j.val) := by
  rw [Finset.disjoint_left]
  intro z hi hj
  exact hc (collision_cycle c hL hp hs (Fin.lt_def.mp hij) j.isLt hd z
    (mem_filter.mp hi).2 (mem_filter.mp hj).2)

theorem mask_window (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2))
    {l : List V} (hp : IsSimplePath G l) (hs : ∀ v ∈ l, v ∈ S \ verts f)
    (hl : l.length ≤ L+1) : (l.map (deg G (verts f))).sum ≤ L := by
  let B (i : Fin l.length) := shiftedMask G f (l.get i) i.val
  have hd : (↑(univ : Finset (Fin l.length)) : Set (Fin l.length)).PairwiseDisjoint B := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact shiftedMask_disjoint c hL hc hp hs h (by omega)
    · exact (shiftedMask_disjoint c hL hc hp hs h (by omega)).symm
  have he : (l.map (deg G (verts f))).sum = ∑ i : Fin l.length, (B i).card := by
    calc
      _ = ((List.ofFn l.get).map (deg G (verts f))).sum := by rw [List.ofFn_get]
      _ = _ := by
        rw [List.map_ofFn, List.sum_ofFn]
        exact sum_congr rfl fun i _ => (shiftedMask_card c _ _).symm
  rw [he, ← card_biUnion hd]
  simpa using card_le_univ (univ.biUnion B)

/-- Cutting at two distinct oriented edges leaves two nonempty arcs. -/
private theorem cut_arcs (c : Cyc G S f) (hL : 2 ≤ L)
    {i j : Fin L} (hne : i ≠ j) :
    ∃ (A B : Finset V) (a b : ℕ), a+b = L ∧ A ⊆ verts f ∧ B ⊆ verts f ∧
      Disjoint A B ∧ Segment G A a (f (i+1)) (f j) ∧ Segment G B b (f (j+1)) (f i) := by
  let a := (j-i).val
  have ha : a < L := (j-i).isLt
  have eq : i + (a : Fin L) = j := by simp [a]
  have hp : 0 < a := by
    by_contra! hz
    rw [show a = 0 by omega, Nat.cast_zero, add_zero] at eq
    exact hne eq
  have eq' : j + (↑(L-a) : Fin L) = i := by
    calc
      _ = i + (a : Fin L) + ↑(L-a) := by rw [eq]
      _ = _ := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le ha.le, Fin.natCast_self, add_zero]
  let A := (range a).image fun t : ℕ => f (i+1+(t : Fin L))
  let B := (range (L-a)).image fun t : ℕ => f (j+1+(t : Fin L))
  have p := arc (A := A) (n := a) c hL (i+1) hp ha.le
    (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have q := arc (A := B) (n := L-a) c hL (j+1) (by omega) (by omega)
    (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have h1 : i+1+(↑(a-1) : Fin L) = j := by
    rw [add_assoc, ← Nat.cast_one (R := Fin L), ← Nat.cast_add, show 1+(a-1) = a by omega, eq]
  have h2 : j+1+(↑(L-a-1) : Fin L) = i := by
    rw [add_assoc, ← Nat.cast_one (R := Fin L), ← Nat.cast_add, show 1+(L-a-1) = L-a by omega, eq']
  rw [h1] at p
  rw [h2] at q
  refine ⟨A,B,a,L-a,by omega,image_subset_iff.mpr (fun _ _ => vm _ _),
    image_subset_iff.mpr (fun _ _ => vm _ _), ?_, p, q⟩
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  obtain ⟨t,ht,he⟩ := mem_image.mp hw
  have hs := mem_range.mp hs
  have ht := mem_range.mp ht
  have ei := c.inj he
  have ej : j+1+(t : Fin L) = i+1+(↑(a+t) : Fin L) := by
    rw [← eq, Nat.cast_add]
    abel
  rw [ej] at ei
  have := shift_inj (i+1) (a := a+t) (b := s) (by omega) (by omega) ei
  omega

private theorem join_arcs (c : Cyc G S f)
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y)
    {A B : Finset V} {a b : ℕ} {u v z t : V}
    (hab : a+b = L) (ha : A ⊆ verts f) (hb : B ⊆ verts f) (hd : Disjoint A B)
    (p : Segment G A a u v) (q : Segment G B b z t)
    (hu : G.Adj x u) (hv : G.Adj y v) (hz : G.Adj y z) (ht : G.Adj x t) :
    HasC G S (L+2) := by
  obtain ⟨hxs,hx⟩ := mem_sdiff.mp hx
  obtain ⟨hys,hy⟩ := mem_sdiff.mp hy
  have hd' : Disjoint (insert x A) (insert y B) := by
    rw [disjoint_insert_left, disjoint_insert_right, mem_insert]
    exact ⟨not_or.mpr ⟨hne,fun h => hx (hb h)⟩,fun h => hy (ha h),hd⟩
  have p' := p.prepend (fun h => hx (ha h)) hu
  have q' := q.prepend (fun h => hy (hb h)) hz
  have h := ((p'.append q' hd' hv.symm).mono (union_subset
    (insert_subset hxs (ha.trans c.sub)) (insert_subset hys (hb.trans c.sub)))).close ht.symm
  rwa [show a+1+(b+1) = L+2 by omega] at h

theorem distinct_insertions (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2))
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y)
    {i j : Fin L} (hi : G.Adj x (f i)) (hi' : G.Adj x (f (i+1)))
    (hj : G.Adj y (f j)) (hj' : G.Adj y (f (j+1))) : i = j := by
  by_contra h
  obtain ⟨A,B,a,b,hab,ha,hb,hd,p,q⟩ := cut_arcs c hL h
  exact hc (join_arcs c hx hy hne hab ha hb hd p q hi' hj hj' hi)

theorem unit_shift_inter (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2))
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y) :
    (shiftedMask G f x 0 ∩ shiftedMask G f y 1).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra h
  obtain ⟨A,B,a,b,hab,ha,hb,hd,p,q⟩ := cut_arcs c hL h
  simp only [shiftedMask, mem_inter, mem_filter, mem_univ, true_and, add_zero] at hi hj
  exact hc (join_arcs c hx hy hne hab ha hb hd p.rev q hj.1 hi.2 hj.2 hi.1)

/-- The opposite shift follows by exchanging the contacts and translating
both sets back one step. -/
theorem unit_shift_inter_neg (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2))
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y) :
    (shiftedMask G f x 0 ∩ shiftedMask G f y (-1)).card ≤ 1 := by
  have hm (i : Fin L) (hi : i ∈ shiftedMask G f x 0 ∩ shiftedMask G f y (-1)) :
      i + (-1) ∈ shiftedMask G f y 0 ∩ shiftedMask G f x 1 := by
    simp only [shiftedMask, mem_inter, mem_filter, mem_univ, true_and, add_zero,
      add_assoc, neg_add_cancel] at hi ⊢
    exact hi.symm
  refine card_le_one.mpr fun i hi j hj => add_right_cancel (b := -1) ?_
  exact card_le_one.mp (unit_shift_inter c hL hc hy hx hne.symm)
    _ (hm i hi) _ (hm j hj)

theorem mask_pair_bound (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2))
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y) :
    deg G (verts f) x + deg G (verts f) y ≤ L+1 := by
  rw [← shiftedMask_card c x 0, ← shiftedMask_card c y 1, ← card_union_add_card_inter]
  refine Nat.add_le_add ?_ (unit_shift_inter c hL hc hx hy hne)
  simpa using card_le_univ (shiftedMask G f x 0 ∪ shiftedMask G f y 1)

theorem large_mask_unique (c : Cyc G S f) (hL : 2 ≤ L) (he : Even L)
    (hc : ¬ HasC G S (L+2)) (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f)
    (h1 : L/2 < deg G (verts f) x) (h2 : L/2 < deg G (verts f) y) : x = y := by
  by_contra h
  have := mask_pair_bound c hL hc hx hy h
  obtain ⟨r,hr⟩ := he
  omega

end Even556
