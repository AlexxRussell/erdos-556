module

public import Erdos556Lib.EvenRateClosure

@[expose] public section

/-! The exact constant-weight Erdős–Gallai bound. The vertex count of a
longest path is one more than the degree bound, including in small components. -/
open Finset
namespace Even556
namespace RateClosure
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {n : ℕ} {f : ℕ → V}

omit [DecidableEq V] in
private lemma Seq.asList (h : Seq G S n f) :
    ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧ P.length = n := by
  let P := List.ofFn (fun i : Fin n => f i.val)
  refine ⟨P,⟨?_,?_⟩,?_,List.length_ofFn⟩
  · rw [List.nodup_iff_injective_get]
    intro i j he
    simp only [P,List.get_eq_getElem,List.getElem_ofFn] at he
    apply Fin.ext
    apply h.inj _ _ _ _ he
    · simpa [P] using i.isLt
    · simpa [P] using j.isLt
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [P,List.length_ofFn] at hi
    simpa only [P,List.getElem_ofFn] using h.adj i hi
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h.mem _ i.isLt

private lemma Seq.size (h : Seq G S n f) : ((range n).image f).card = n := by
  rw [card_image_of_injOn,card_range]
  exact fun i hi j hj => h.inj i j (mem_range.mp hi) (mem_range.mp hj)

private lemma Seq.inside (h : Seq G S n f) : (range n).image f ⊆ S :=
  image_subset_iff.mpr fun i hi => h.mem i (mem_range.mp hi)

private lemma Seq.first {x : V} (h : Seq G S n f) (hmax : ∀ g, ¬ Seq G S (n+1) g)
    (hn : 0 < n) (hx : x ∈ S) (ha : G.Adj (f 0) x) :
    x ∈ (range n).image f := by
  by_contra hno
  have hne (i : ℕ) (hi : i < n) : f i ≠ x :=
    fun he => hno (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
  apply hmax (fun i => if i = 0 then x else f (i-1))
  constructor
  · intro i hi
    split
    · exact hx
    · exact h.mem _ (by omega)
  · intro i j hi hj he
    split at he <;> split at he
    · omega
    · exact False.elim (hne _ (by omega) he.symm)
    · exact False.elim (hne _ (by omega) he)
    · have := h.inj _ _ (by omega) (by omega) he
      omega
  · intro i hi
    cases i with
    | zero => simpa using ha.symm
    | succ j => simpa using h.adj j (by omega)

omit [DecidableEq V] in
private lemma Seq.reverse (h : Seq G S n f) : Seq G S n (fun i => f (n - 1 - i)) := by
  constructor
  · intro i hi
    exact h.mem _ (by omega)
  · intro i j hi hj he
    have := h.inj _ _ (by omega) (by omega) he
    omega
  · intro i hi
    rw [show n - 1 - i = n - 1 - (i+1) + 1 by omega]
    exact (h.adj _ (by omega)).symm

private lemma Seq.closed (h : Seq G S n f) (hmax : ∀ g, ¬ Seq G S (n+1) g)
    (hc : G.Adj (f (n-1)) (f 0)) {x : V} (hx : x ∈ S)
    (i : ℕ) (hi : i < n) (ha : G.Adj (f i) x) :
    x ∈ (range n).image f := by
  let p := fun j : ℕ => if i+j < n then i+j else i+j-n
  have hp (j) (hj : j < n) : p j < n := by unfold p; split <;> omega
  have hrot : Seq G S n (fun j => f (p j)) := by
    refine ⟨fun j hj => h.mem _ (hp j hj),?_,?_⟩
    · intro j k hj hk he
      have h' := h.inj _ _ (hp j hj) (hp k hk) he
      unfold p at h'
      split at h' <;> split at h' <;> omega
    · intro j hj
      by_cases hstep : p j + 1 < n
      · have he : p (j+1) = p j + 1 := by unfold p at *; split_ifs at * <;> omega
        rw [he]
        exact h.adj _ hstep
      · have he : p (j+1) = 0 := by unfold p at *; split_ifs at * <;> omega
        rw [he, show p j = n-1 by have := hp j (by omega); omega]
        exact hc
  obtain ⟨j,hj,he⟩ := mem_image.mp
    (hrot.first hmax (by omega) hx (by simpa [p,hi] using ha))
  exact mem_image.mpr ⟨p j,mem_range.mpr (hp j (mem_range.mp hj)),he⟩


variable [DecidableRel G.Adj]

/-- If no path with this many vertices closes, its endpoints together see
at most the number of gaps along the path. -/
private lemma Seq.endpoint_bound (h : Seq G S n f) (hmax : ∀ g, ¬ Seq G S (n+1) g)
    (hn : 2 ≤ n) (hs : Short G S n) :
    deg G S (f 0) + deg G S (f (n-1)) ≤ n-1 := by
  have hn₃ : 3 ≤ n := by
    by_contra! ht
    have ha := (h.adj 0 (by omega)).symm
    exact hs n le_rfl f h (by simpa only [show n-1 = 1 by omega] using ha)
  let T := (range n).image f
  have hfirst : deg G S (f 0) ≤ deg G T (f 0) := by
    apply card_le_card
    intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.first hmax (by omega) hy ha,ha⟩
  have hlast : deg G S (f (n-1)) ≤ deg G T (f (n-1)) := by
    apply card_le_card
    intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    obtain ⟨i,hi,hiy⟩ := mem_image.mp
      (h.reverse.first hmax (by omega) hy (by simpa using ha))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨n-1-i,mem_range.mpr (by omega),hiy⟩,ha⟩
  refine (Nat.add_le_add hfirst hlast).trans ?_
  obtain ⟨_,_,h₀,h₁⟩ := seq_gap_counts hn h
  rw [deg,deg,h₀,h₁,← card_union_of_disjoint (hs.gap_disjoint hn₃ h le_rfl)]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
    (card_range _)

private lemma longest (hS : S.Nonempty) :
    ∃ (n : ℕ) (f : ℕ → V), 0 < n ∧ Seq G S n f ∧ ∀ m g, Seq G S m g → m ≤ n := by
  classical
  let p := fun n => ∃ g : ℕ → V, Seq G S n g
  obtain ⟨x,hx⟩ := hS
  have h1 : p 1 := ⟨fun _ => x,fun _ _ => hx,fun _ _ _ _ _ => by omega,fun _ _ => by omega⟩
  have hbound : 1 ≤ S.card := card_pos.mpr ⟨x,hx⟩
  obtain ⟨f,hf⟩ := Nat.findGreatest_spec hbound h1
  refine ⟨_,f,Nat.le_findGreatest hbound h1,hf,?_⟩
  intro m g hg
  have hm := card_le_card hg.inside
  rw [hg.size] at hm
  exact Nat.le_findGreatest hm (show p m from ⟨g,hg⟩)

private lemma Seq.component {l : ℕ} (h : Seq G S n f) (hn : 0 < n)
    (hmax : ∀ m g, Seq G S m g → m ≤ n)
    (hd : ∀ x ∈ S, l < 2 * deg G S x) (hl : n ≤ l + 1) :
    ∃ T ⊆ S, T.card = n ∧ crossEdges G (S \ T) T = 0 := by
  have hnext (g) : ¬ Seq G S (n+1) g := fun hg => by
    have := hmax _ _ hg
    omega
  have hn₂ : 2 ≤ n := by
    have hdeg : deg G S (f 0) ≤ (((range n).image f).erase (f 0)).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hy,ha⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨ha.ne.symm,h.first hnext hn hy ha⟩
    rw [card_erase_of_mem (mem_image_of_mem f (mem_range.mpr hn)),h.size] at hdeg
    have := hd _ (h.mem 0 hn)
    omega
  have hc : ¬ Short G S n := by
    intro hs
    have hsum := h.endpoint_bound hnext hn₂ hs
    have h₀ := hd _ (h.mem 0 hn)
    have h₁ := hd _ (h.mem (n-1) (by omega))
    omega
  unfold Short at hc
  push Not at hc
  obtain ⟨m,hm,g,hg,hclose⟩ := hc
  have he := hm.antisymm (hmax _ _ hg)
  subst m
  refine ⟨(range n).image g,hg.inside,hg.size,?_⟩
  rw [crossEdges,card_eq_zero,filter_eq_empty_iff]
  rintro ⟨x,y⟩ hxy ha
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨i,hi,he⟩ := mem_image.mp hy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  apply hx'
  apply hg.closed hnext hclose hx i (mem_range.mp hi)
  rw [he]
  exact ha.symm

end RateClosure

open RateClosure in
theorem rate_long_path {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (l : ℕ) (he : l * S.card < 2 * edges G S) :
    ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧ l + 1 < P.length := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra! hno
    have hsmall (T : Finset V) (hT : T ⊂ S) : 2 * edges G T ≤ l * T.card := by
      by_contra! h
      obtain ⟨P,hp,hsub,hlen⟩ := ih T hT h
      exact hlen.not_ge (hno P hp fun _ hy => hT.1 (hsub _ hy))
    have hS : S.Nonempty := by
      by_contra hn
      have hc := complete_bound G S
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hc he
      rw [zero_mul] at hc
      omega
    have hd (x : V) (hx : x ∈ S) : l < 2 * deg G S x := by
      have h := hsmall _ (erase_ssubset hx)
      have hs := congrArg (l * ·) (card_erase_add_one hx)
      rw [Nat.mul_add, Nat.mul_one] at hs
      rw [erase_edges G hx] at he
      omega
    obtain ⟨n,f,hn,h,hmax⟩ := longest (G := G) hS
    obtain ⟨P,hp,hsub,hP⟩ := h.asList
    have hl := hno P hp hsub
    obtain ⟨T,hT,hcard,hzero⟩ := h.component hn hmax hd (by omega)
    have hs := hsmall _ (sdiff_ssubset hT (card_pos.mp (hcard.symm ▸ hn)))
    have ht := (complete_bound G T).trans
      (Nat.mul_le_mul_left T.card (show T.card - 1 ≤ l by omega))
    rw [Nat.mul_comm T.card] at ht
    have hsize := congrArg (l * ·) (card_sdiff_add_card_eq_card hT)
    rw [Nat.mul_add] at hsize
    rw [split_sub G hT,hzero] at he
    omega

end Even556
