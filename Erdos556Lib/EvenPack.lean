module

public import Erdos556Lib.EvenPackCheck

@[expose] public section

/-! Transfer the four finite checks to the neighbourhoods of any cycle.
The hypotheses describe the two-extension obstructions from Lemma 8. -/
open Finset SimpleGraph
namespace Even556
namespace Packing

variable {L t : ℕ}

/-- Choose exactly the threshold number of contacts, in the order of a
given list of available positions. -/
private lemma pick (X : Finset (Fin L)) (ht : t ≤ X.card)
    (F : List (Fin L)) (hn : F.Nodup) (hF : ∀ i ∈ X, i ∈ F) :
    ∃ A ∈ List.sublistsLen t F, ∀ i ∈ A, i ∈ X := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq ht
  let A := F.filter (fun i => decide (i ∈ T))
  have hsub : A.Sublist F := List.filter_sublist
  have hmem (i : Fin L) : i ∈ A ↔ i ∈ T := by
    simp only [A, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hF i (hT h), h⟩⟩
  have he : A.toFinset = T := by ext i; simp [hmem]
  have hlen : A.length = t := by
    rw [← List.toFinset_card_of_nodup (hn.sublist hsub), he, hc]
  exact ⟨A, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, fun i hi => hT ((hmem i).mp hi)⟩

private lemma distinct_spec {A B : List (Fin L)} (h : distinct A B = true) :
    ∃ i ∈ A, ∃ j ∈ B, i ≠ j := by
  simpa only [distinct, List.any_eq_true, bne_iff_ne] using h

private lemma starts_spec {A B : List (Fin L)} {i : Fin L} (h : i ∈ starts A B) :
    i ∈ A ∧ step i ∈ B := by
  simpa [starts] using h

private lemma unit_conflict {X Y : Finset (Fin L)} {A B : List (Fin L)}
    (hA : ∀ i ∈ A, i ∈ X) (hB : ∀ i ∈ B, i ∈ Y)
    (h : ∀ i j, i ∈ X → step i ∈ Y → j ∈ X → step j ∈ Y → i = j)
    (hc : distinct (starts A B) (starts A B) = true) : False := by
  obtain ⟨i,hi,j,hj,hne⟩ := distinct_spec hc
  obtain ⟨ia,ib⟩ := starts_spec hi
  obtain ⟨ja,jb⟩ := starts_spec hj
  exact hne (h _ _ (hA _ ia) (hB _ ib) (hA _ ja) (hB _ jb))

theorem impossible (hc : check L t = true) (X Y : Finset (Fin L))
    (hx : t ≤ X.card) (hy : t ≤ Y.card)
    (hxy : ∀ i ∈ X, step (step i) ∉ Y)
    (hyx : ∀ i ∈ Y, step (step i) ∉ X)
    (hu : ∀ i j, i ∈ X → step i ∈ Y → j ∈ X → step j ∈ Y → i = j)
    (hv : ∀ i j, i ∈ Y → step i ∈ X → j ∈ Y → step j ∈ X → i = j)
    (hi : ∀ i j, i ∈ X → step i ∈ X → j ∈ Y → step j ∈ Y → i = j) : False := by
  obtain ⟨A,hpick,hA⟩ := pick X hx (List.finRange L) (List.nodup_finRange L) (by simp)
  have hfree (j : Fin L) (hj : j ∈ Y) : j ∈ free A := by
    refine List.mem_filter.mpr ⟨List.mem_finRange _, List.all_eq_true.mpr ?_⟩
    intro i hi
    rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
    exact ⟨fun he => hxy i (hA i hi) (he.symm ▸ hj),
      fun he => hyx j hj (he.symm ▸ hA i hi)⟩
  obtain ⟨B,hpick',hB⟩ := pick Y hy (free A) ((List.nodup_finRange L).filter _) hfree
  have hlen := List.mem_sublistsLen.mp hpick'
  have hbig : t ≤ (free A).length := hlen.2 ▸ hlen.1.length_le
  have hs := List.all_eq_true.mp hc A hpick
  simp only [not_lt.mpr hbig, decide_false, Bool.false_or] at hs
  have hconf := List.all_eq_true.mp hs B hpick'
  rw [conflict, Bool.or_eq_true, Bool.or_eq_true] at hconf
  rcases hconf with (hc | hc) | hc
  · exact unit_conflict hA hB hu hc
  · exact unit_conflict hB hA hv hc
  · obtain ⟨i,hii,j,hjj,hne⟩ := distinct_spec hc
    obtain ⟨ia,ib⟩ := starts_spec hii
    obtain ⟨ja,jb⟩ := starts_spec hjj
    exact hne (hi _ _ (hA _ ia) (hA _ ib) (hB _ ja) (hB _ jb))

theorem checked (h : packThreshold L ≤ L) : check L (packThreshold L) = true := by
  unfold packThreshold at h ⊢
  split_ifs with h8 h10 h12 h14
  · subst L; exact check8
  · subst L; exact check10
  · subst L; exact check12
  · subst L; exact check14
  · simp [h8, h10, h12, h14] at h

end Packing

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : ℕ} {f : Fin L → V}

/-- Packing for the four exceptional cycle lengths. At all other lengths
the threshold exceeds the cycle order. -/
theorem pack_graph (hf : Cyc G S f)
    (hunit : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y → ∀ i j,
      G.Adj x (f i) → G.Adj y (f (step i)) → G.Adj x (f j) → G.Adj y (f (step j)) → i = j)
    (hins : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y → ∀ i j,
      G.Adj x (f i) → G.Adj x (f (step i)) → G.Adj y (f j) → G.Adj y (f (step j)) → i = j)
    (htwo : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y → ∀ z ∈ S \ verts f,
      G.Adj x z → G.Adj y z → ∀ i, G.Adj x (f i) → ¬ G.Adj y (f (step (step i)))) :
    ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      packThreshold L ≤ deg G (verts f) x → packThreshold L ≤ deg G (verts f) y →
      Disjoint ((S \ verts f).filter (G.Adj x)) ((S \ verts f).filter (G.Adj y)) := by
  intro x hx y hy hxy htx hty
  have hc := Packing.checked (htx.trans ((deg_le G _ _).trans_eq (vc hf.inj)))
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨hz,hxz⟩ := mem_filter.mp hzx
  have hyz := (mem_filter.mp hzy).2
  rw [verts, deg_image G f hf.inj] at htx hty
  apply Packing.impossible hc _ _ htx hty
  · simpa only [mem_filter, mem_univ, true_and] using htwo x hx y hy hxy z hz hxz hyz
  · simpa only [mem_filter, mem_univ, true_and] using htwo y hy x hx hxy.symm z hz hyz hxz
  · simpa only [mem_filter, mem_univ, true_and] using hunit x hx y hy hxy
  · simpa only [mem_filter, mem_univ, true_and] using hunit y hy x hx hxy.symm
  · simpa only [mem_filter, mem_univ, true_and] using hins x hx y hy hxy

end Even556
