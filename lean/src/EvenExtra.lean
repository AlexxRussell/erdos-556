import EvenIncidence

/-! Deleting the whole skeleton requires two more bounds. Count possible
edges among the selected exterior vertices, then bound each unused vertex's
degree into the skeleton subject to its known cap on cycle neighbours. -/

open Finset
namespace Even556.Witness
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {f : ℕ → V} {m k : ℕ} {T : List ℕ}

/-- Selected labels begin at `m`. Both orientations of an edge use one
candidate, with the lesser label first. -/
def extraCandidates (m : ℕ) (T : List ℕ) : List Edge :=
  (List.range T.length).flatMap fun i =>
    (List.range T.length).filterMap fun j =>
      if i < j then some (m+i,m+j) else none

def extraCheck (k m : ℕ) (T : List ℕ) (h : ℕ) (b : Blocks) : Bool :=
  b.all (fun a => blockEdge k m T a.1 a.2) &&
    (remove (extraCandidates m T) (b.map Prod.fst)).length ≤ h

theorem extra_image (r : Realizes G S m T f) :
    (Ico m (m+T.length)).image f =
      (range (m+T.length)).image f \ (range m).image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_range.mpr hu),?_⟩
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have hj' := mem_range.mp hj
    have := r.inj _ (by omega) _ hu he
    omega
  · intro hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    refine mem_image_of_mem _ (mem_Ico.mpr ⟨?_,mem_range.mp hi⟩)
    by_contra! hl
    exact hn (mem_image_of_mem _ (mem_range.mpr hl))

variable [DecidableRel G.Adj]

theorem extra_edges (r : Realizes G S m T f) (no : NoShorter G S k m)
    {h : ℕ} {b : Blocks} (ok : extraCheck k m T h b = true) :
    edges G ((Ico m (m+T.length)).image f) ≤ h := by
  rw [extraCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  let E := Ico m (m+T.length)
  let C := (remove (extraCandidates m T) (b.map Prod.fst)).toFinset
  have sub : E ⊆ range (m + T.length) := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have cover (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) (ha : G.Adj (f i) (f j)) :
      (i,j) ∈ C := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩)
    · refine List.mem_flatMap.mpr ⟨i-m,List.mem_range.mpr (by omega),?_⟩
      refine List.mem_filterMap.mpr ⟨j-m,List.mem_range.mpr (by omega),?_⟩
      rw [if_pos (by omega),Nat.add_sub_of_le h₁,Nat.add_sub_of_le h₃]
    · rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hm
      obtain ⟨a,ha',he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
      have bad := blockEdge_sound r no (List.all_eq_true.mp ok.1 _ ha')
      rw [he] at bad
      exact bad ha
  have hs : ((E ×ˢ E).filter fun e => G.Adj (f e.1) (f e.2)) ⊆ C ∪ C.image Prod.swap := by
    rintro ⟨i,j⟩ he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp he
    have hne : i ≠ j := fun h => ha.ne (congrArg f h)
    rcases lt_or_gt_of_ne hne with h|h
    · exact mem_union_left _ (cover i j hi hj h ha)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),cover j i hj hi h ha.symm,rfl⟩)
  have hc : C.card ≤ h := (List.toFinset_card_le _).trans ok.2
  have hd : 2 * edges G (E.image f) = crossEdges G (E.image f) (E.image f) :=
    double G _
  rw [cross_image_subset G r.inj sub sub] at hd
  have htotal := (card_le_card hs).trans (card_union_le _ _)
  have hswap : (C.image Prod.swap).card ≤ C.card := card_image_le
  change edges G (E.image f) ≤ h
  omega

theorem skeleton_degree (r : Realizes G S m T f) (y : V) :
    deg G ((range (m+T.length)).image f) y = (mask G f (m+T.length) y).card := by
  rw [deg,filter_image,card_image_of_injOn]
  · rfl
  · exact fun _ hi _ hj => r.inj _ (mem_range.mp (mem_filter.mp hi).1)
      _ (mem_range.mp (mem_filter.mp hj).1)

theorem extra_degree (r : Realizes G S m T f) (no : NoShorter G S k m)
    {y : V} {a s : ℕ} {ps : List Row}
    (hy : Fresh S (m+T.length) f y) (hm : (mask G f m y).card ≤ a)
    (ok : masks k m T (m+T.length) ps
      (fun L => decide ((L.filter (· < m)).length ≤ a → L.length ≤ s)) = true) :
    deg G ((range (m+T.length)).image f) y ≤ s := by
  obtain ⟨L,hnd,he,hcheck⟩ := masks_sound r no ok hy
  have hsmall : (L.filter (· < m)).toFinset = mask G f m y := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    rw [← List.mem_toFinset,he]
    simp only [mask,mem_filter,mem_range]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by omega,h.2⟩,h.1⟩
  rw [skeleton_degree r, ← he, List.toFinset_card_of_nodup hnd]
  rw [← hsmall, List.toFinset_card_of_nodup (hnd.filter _)] at hm
  exact of_decide_eq_true hcheck hm

#print axioms extra_image
#print axioms extra_edges
#print axioms skeleton_degree
#print axioms extra_degree
end Even556.Witness
