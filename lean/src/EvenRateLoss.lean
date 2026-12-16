import EvenRateClosure

/-! Chvátal's degree obstruction and the missing-pair cost on the original cycle. -/
open Finset
namespace Even556
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {n L : ℕ}

private def nonNeighbours (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (x : V) :=
  S.erase x \ S.filter (H.Adj x)

private lemma mem_nonNeighbours {x y : V} :
    y ∈ nonNeighbours G S x ↔ y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y := by
  simp only [nonNeighbours, mem_sdiff, mem_erase, mem_filter]
  tauto

/-- A graph of minimum degree two with no spanning cycle has at least `i`
vertices of degree at most `i` for some `2 ≤ i < n / 2` (real division). -/
theorem rate_degree_obstruction (hn : 3 ≤ n) (hs : S.card = n) (hc : ¬ HasC G S n)
    (hd : ∀ x ∈ S, 2 ≤ deg G S x) :
    ∃ i, 2 ≤ i ∧ 2 * i < n ∧ i ≤ (S.filter fun x => deg G S x ≤ i).card := by
  obtain ⟨H,inst,hle,hH,hclosed⟩ := RateClosure.closure hn hs
    (RateClosure.short_of_no_cycle hn hs hc)
  obtain ⟨u,hu,v,hv,huv,hno⟩ := hH.nonedge hn hs
  let A := S.filter (fun x => (nonNeighbours H S x).Nonempty)
  have hnA : A.Nonempty := ⟨u,mem_filter.mpr ⟨hu,
    v,mem_nonNeighbours.mpr ⟨hv,huv.symm,hno⟩⟩⟩
  obtain ⟨x,hx,hxmax⟩ := A.exists_max_image (deg H S) hnA
  obtain ⟨hxS,hxN⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hymax⟩ := (nonNeighbours H S x).exists_max_image (deg H S) hxN
  obtain ⟨hyS,hyx,hxy⟩ := mem_nonNeighbours.mp hy
  have hyA : y ∈ A := mem_filter.mpr ⟨hyS,
    x,mem_nonNeighbours.mpr ⟨hxS,hyx.symm,fun e => hxy e.symm⟩⟩
  have hyx' := hxmax y hyA
  have hxy' := hclosed _ hxS _ hyS hyx.symm hxy
  have hmono (z : V) : deg G S z ≤ deg H S z := by
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1, hle (mem_filter.mp hw).2⟩
  refine ⟨deg H S y, (hd y hyS).trans (hmono _), by omega, ?_⟩
  have hsub : S.filter (H.Adj x) ⊆ S.erase x := by
    intro z hz
    exact mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm, (mem_filter.mp hz).1⟩
  have he : (nonNeighbours H S x).card + deg H S x = n - 1 := by
    rw [nonNeighbours, deg, card_sdiff_add_card_eq_card hsub, card_erase_of_mem hxS, hs]
  refine le_trans (show deg H S y ≤ (nonNeighbours H S x).card by omega) (card_le_card ?_)
  intro z hz
  exact mem_filter.mpr ⟨(mem_nonNeighbours.mp hz).1, (hmono _).trans (hymax z hz)⟩

/-- Each of the low-degree vertices misses at least `C.card - 1 - i` pairs.
Deleting them in succession allows one unit of overlap per earlier deletion. -/
theorem rate_missing_count {C T : Finset V} {i : ℕ} (hsub : T ⊆ C)
    (hd : ∀ x ∈ T, deg G C x ≤ i) :
    T.card * (C.card - 1 - i) ≤ C.card.choose 2 - edges G C + T.card.choose 2 := by
  induction T using Finset.induction_on generalizing C with
  | empty => simp
  | @insert x T hx ih =>
    have hxC := hsub (mem_insert_self _ _)
    have hsub' : T ⊆ C.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => hx (e ▸ hy), hsub (mem_insert_of_mem hy)⟩
    have hdeg := hd x (mem_insert_self _ _)
    have h := ih hsub' fun y hy =>
      (deg_mono G (erase_subset x C) y).trans (hd _ (mem_insert_of_mem hy))
    have he := erase_edges G hxC
    have hcard := card_erase_add_one hxC
    rw [card_insert_of_notMem hx, Nat.choose_succ_succ T.card 1, Nat.choose_one_right,
      ← hcard, Nat.choose_succ_succ _ 1, Nat.choose_one_right, Nat.succ_sub_one, Nat.add_mul, one_mul]
    simp only [Nat.reduceSucc]
    have hmul := Nat.mul_le_mul_left T.card
      (show (C.erase x).card - i ≤ (C.erase x).card - 1 - i + 1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hcomp : edges G (C.erase x) ≤ (C.erase x).card.choose 2 := by
      rw [Nat.choose_two_right]
      have := complete_bound G (C.erase x)
      omega
    by_cases hsmall : (C.erase x).card < i
    · rw [Nat.sub_eq_zero_of_le hsmall.le, Nat.mul_zero]
      omega
    omega

private lemma cycle_min_degree {f : Fin L → V} (hf : Cyc G S f) (h4 : 4 ≤ L) :
    ∀ z ∈ verts f, 2 ≤ deg G (verts f) z := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  let j : Fin L := ⟨if i.val = 0 then L - 1 else i.val - 1, by split <;> omega⟩
  have hj : step j = i := by
    apply Fin.ext
    change ((if i.val = 0 then L - 1 else i.val - 1) + 1) % L = i.val
    split
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
  have hne : step i ≠ j := by
    intro he
    have he' := congrArg Fin.val he
    change (i.val + 1) % L = if i.val = 0 then L - 1 else i.val - 1 at he'
    by_cases hi : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hi] at he'
      split at he' <;> omega
    · rw [show i.val + 1 = L by omega, Nat.mod_self] at he'
      split at he' <;> omega
  have he := (hf.adj j).symm
  rw [hj] at he
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨vm f _,hf.adj i⟩,
    _,mem_filter.mpr ⟨vm f _,he⟩,fun e => hne (hf.inj e)⟩

private lemma low_insert {C A : Finset V} (h : C ⊆ A) (T : Finset V) (x : V) (i : ℕ) :
    ((insert x T).filter (fun z => deg G A z ≤ i)).card ≤
      (T.filter (fun z => deg G A z ≤ i)).card + if deg G C x ≤ i then 1 else 0 := by
  rw [filter_insert]
  split
  · rename_i hx
    rw [if_pos ((deg_mono G h x).trans hx)]
    exact card_insert_le _ _
  · exact Nat.le_add_right _ _

/-- The absence of an `L + 2` cycle forces the Chvátal loss for any two
distinct exterior vertices with at least two contacts each. -/
theorem rate_missing {f : Fin L → V} (hf : Cyc G S f) (hL : Even L) (h4 : 4 ≤ L)
    (hn : ¬ HasC G S (L + 2)) :
    ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      deg G (verts f) y ≤ deg G (verts f) x → 2 ≤ deg G (verts f) y →
      ∃ i, 2 ≤ i ∧ i ≤ L / 2 ∧
        lossAt L (deg G (verts f) x) (deg G (verts f) y) i ≤ L.choose 2 - edges G (verts f) := by
  intro x hx y hy hxy hyx hdy
  obtain ⟨hxS,hxC⟩ := mem_sdiff.mp hx
  obtain ⟨hyS,hyC⟩ := mem_sdiff.mp hy
  let A := insert x (insert y (verts f))
  have hsub : verts f ⊆ A := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hAS : A ⊆ S := insert_subset hxS (insert_subset hyS hf.sub)
  have hA : A.card = L + 2 := by
    rw [show A = insert x (insert y (verts f)) by rfl,
      card_insert_of_notMem (by simp [hxy,hxC]), card_insert_of_notMem hyC, vc hf.inj]
  have hno : ¬ HasC G A (L + 2) := by
    rintro ⟨g,hg⟩
    exact hn ⟨g,hg.mono hAS⟩
  have hd : ∀ z ∈ A, 2 ≤ deg G A z := by
    intro z hz
    apply le_trans _ (deg_mono G hsub z)
    rcases mem_insert.mp hz with rfl | hz
    · exact hdy.trans hyx
    rcases mem_insert.mp hz with rfl | hz
    · exact hdy
    exact cycle_min_degree hf h4 z hz
  obtain ⟨i,hi,h2i,hcount⟩ := rate_degree_obstruction (by omega) hA hno hd
  refine ⟨i,hi,by obtain ⟨_,h⟩ := hL; omega,?_⟩
  let j := i - (if deg G (verts f) x ≤ i then 1 else 0) -
    (if deg G (verts f) y ≤ i then 1 else 0)
  have hj : j ≤ ((verts f).filter (fun z => deg G A z ≤ i)).card := by
    have h1 := low_insert (G := G) hsub (insert y (verts f)) x i
    have h2 := low_insert (G := G) hsub (verts f) y i
    have h3 := hcount.trans h1
    unfold j
    omega
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hj
  have hmiss := rate_missing_count (G := G) (i := i)
    (hT.trans (filter_subset _ _)) fun z hz =>
      (deg_mono G hsub z).trans (mem_filter.mp (hT hz)).2
  rw [hcard,vc hf.inj] at hmiss
  exact Nat.sub_le_iff_le_add.mpr hmiss

#print axioms rate_degree_obstruction
#print axioms rate_missing_count
#print axioms rate_missing
end Even556
