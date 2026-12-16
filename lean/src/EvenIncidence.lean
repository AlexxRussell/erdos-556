import EvenWitnessRotate

/-! Labelled incidence bounds for the weighted deletion tests in Lemma 6. -/
open SimpleGraph Finset
namespace Even556.Witness

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {m : ℕ} {g : Fin m → V}

/-- Ordered pairs transfer directly to labels, even if the two sets overlap. -/
theorem cross_image_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℕ → V} {N : ℕ} {R B : Finset ℕ}
    (hf : ∀ i < N, ∀ j < N, f i = f j → i = j)
    (hR : R ⊆ range N) (hB : B ⊆ range N) :
    crossEdges G (R.image f) (B.image f) =
      ((R ×ˢ B).filter (fun e => G.Adj (f e.1) (f e.2))).card := by
  unfold crossEdges
  symm
  apply card_bij (fun e _ => (f e.1, f e.2))
  · intro e he
    obtain ⟨h,ha⟩ := mem_filter.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f hi, mem_image_of_mem f hj⟩, ha⟩
  · intro e he d hd h
    obtain ⟨ei,ej⟩ := mem_product.mp (mem_filter.mp he).1
    obtain ⟨di,dj⟩ := mem_product.mp (mem_filter.mp hd).1
    exact Prod.ext
      (hf _ (mem_range.mp (hR ei)) _ (mem_range.mp (hR di)) (Prod.mk.inj h).1)
      (hf _ (mem_range.mp (hB ej)) _ (mem_range.mp (hB dj)) (Prod.mk.inj h).2)
  · rintro ⟨x,y⟩ he
    obtain ⟨h,ha⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, ha⟩, rfl⟩

theorem start_image (g : Fin m → V) (hm : 0 < m) :
    (range m).image (start g hm) = verts g := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun _ _ => vm g _
  · apply image_subset_iff.mpr
    intro i _
    exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, start_lt g hm i.isLt⟩

/-- Every selected position contributes at most one forward and one backward
rim incidence. For a chord, each selected endpoint contributes once. -/
theorem chord_incidence (c : Cyc G S g) (hm : 0 < m) {R : Finset ℕ} (hR : R ⊆ range m) :
    let f := start g hm
    let C := chords G f m
    crossEdges G (R.image f) (verts g) ≤ 2 * R.card +
      (C.filter (fun e => e.1 ∈ R ∨ e.2 ∈ R)).card +
      (C.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)).card := by
  intro f C
  have hinj : ∀ i < m, ∀ j < m, f i = f j → i = j := (bare c hm).inj
  rw [← start_image g hm, cross_image_subset G hinj hR (Subset.refl _)]
  let F := (R ×ˢ range m).filter fun e => (e.1 + 1) % m = e.2
  let B := (R ×ˢ range m).filter fun e => (e.2 + 1) % m = e.1
  have hf : F.card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ he => (mem_product.mp (mem_filter.mp he).1).1
    · intro e he d hd h
      apply Prod.ext h
      have ho := (mem_filter.mp he).2
      have ho' := (mem_filter.mp hd).2
      exact ho.symm.trans ((congrArg (fun i : ℕ => (i+1)%m) h).trans ho')
  have hb : B.card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ he => (mem_product.mp (mem_filter.mp he).1).1
    · intro e he d hd h
      apply Prod.ext h
      obtain ⟨eh,ho⟩ := mem_filter.mp he
      obtain ⟨dh,ho'⟩ := mem_filter.mp hd
      have heq : Nat.ModEq m (e.2 + 1) (d.2 + 1) := ho.trans (h.trans ho'.symm)
      exact (Nat.ModEq.add_right_cancel' 1 heq).eq_of_lt_of_lt
        (mem_range.mp (mem_product.mp eh).2) (mem_range.mp (mem_product.mp dh).2)
  let A := C.filter fun e => e.1 ∈ R
  let D := C.filter fun e => e.2 ∈ R
  have hu : A ∪ D = C.filter (fun e => e.1 ∈ R ∨ e.2 ∈ R) := by
    ext e
    simp only [A, D, mem_union, mem_filter]
    tauto
  have hi : A ∩ D = C.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R) := by
    ext e
    simp only [A, D, mem_inter, mem_filter]
    tauto
  have sub : ((R ×ˢ range m).filter (fun e => G.Adj (f e.1) (f e.2))) ⊆
      (F ∪ B) ∪ (A ∪ D.image Prod.swap) := by
    intro e he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨hr,hj⟩ := mem_product.mp he
    by_cases h : rim m e.1 e.2 = true
    · apply mem_union_left
      simp only [rim, Bool.or_eq_true, beq_iff_eq] at h
      exact mem_union.mpr (h.imp (fun hs => mem_filter.mpr ⟨he,hs⟩)
        (fun hs => mem_filter.mpr ⟨he,hs⟩))
    · apply mem_union_right
      have hrim := Bool.eq_false_iff.mpr h
      have hne : e.1 ≠ e.2 := fun eq => ha.ne (congrArg f eq)
      rcases lt_or_gt_of_ne hne with lt | gt
      · apply mem_union_left
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hR hr,hj⟩,lt,hrim,ha⟩,hr⟩
      · apply mem_union_right
        have hrim' : rim m e.2 e.1 = false := by simpa [rim, Bool.or_comm] using hrim
        exact mem_image.mpr ⟨e.swap, mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hj,hR hr⟩,gt,hrim',ha.symm⟩,hr⟩, Prod.swap_swap e⟩
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hswap : (D.image Prod.swap).card ≤ D.card := card_image_le
  rw [← hu, ← hi, add_assoc, card_union_add_card_inter]
  omega

#print axioms cross_image_subset
#print axioms chord_incidence
end Even556.Witness
