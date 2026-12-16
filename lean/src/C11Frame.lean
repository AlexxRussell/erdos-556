import C11Base

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

def Side {W : Type} [DecidableEq W] (B G : SimpleGraph W) (P Q : Finset W) : Prop :=
  (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧
  (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) ∧
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) ∧
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) ∧
  (∃ s : W, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s)

def Stability11 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    16 ≤ Fintype.card W →
    (∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v) →
    (∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v)) →
    ¬ (cycleGraph 11 ⊑ B) → ¬ (cycleGraph 11 ⊑ G) →
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 10 ∧ (Side B G P Q ∨ Side G B P Q)

theorem no_two_coloring_21 (hst : Stability11) {W : Type} [Fintype W] [DecidableEq W]
    (B G : SimpleGraph W) (size : 21 ≤ Fintype.card W) (col : IsTwoEdgeColoring B G)
    (nb : ¬ cycleGraph 11 ⊑ B) (ng : ¬ cycleGraph 11 ⊑ G) : False := by
  obtain ⟨P,Q,ds,all',le,lt,_⟩ := hst W B G (by omega) col.1 col.2 nb ng
  have h := card_union_of_disjoint ds
  rw [all',card_univ] at h
  omega

section Stability
variable {V : Type} {R B G : SimpleGraph V} {P Q I : Finset V} {m : ℕ}

structure Layout (B G : SimpleGraph V) (P Q : Finset V) : Prop where
  ip : IsIndep B P
  iq : IsIndep B Q
  cp : IsCliqueSet G P
  cq : IsCliqueSet G Q
  star : CrossEdgesFormStar G P Q

lemma Layout.flip (h : Layout B G P Q) : Layout B G Q P := by
  obtain ⟨s,hs,e⟩ := h.star
  exact ⟨h.iq,h.ip,h.cq,h.cp,s,by rwa [union_comm],
    fun q hq p hp a => (e p hp q hq a.symm).symm⟩

lemma star_mem {s : V} (h : s ∈ P ∪ Q) : s ∈ P ∨ s ∈ Q := mem_union.mp h

lemma lift_layout {C D : Finset ↥I}
    (h : Layout (B.induce (I : Set V)) (G.induce (I : Set V)) C D) :
    Layout B G (C.map (Function.Embedding.subtype (· ∈ I)))
      (D.map (Function.Embedding.subtype (· ∈ I))) := by
  let f := Function.Embedding.subtype (· ∈ I)
  have ind (S : Finset ↥I) (i : IsIndep (B.induce (I : Set V)) S) : IsIndep B (S.map f) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb
  have cl (S : Finset ↥I) (i : IsCliqueSet (G.induce (I : Set V)) S) :
      IsCliqueSet G (S.map f) := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb (fun e => ne (congrArg f e))
  obtain ⟨s,hs,e⟩ := h.star
  refine ⟨ind _ h.ip,ind _ h.iq,cl _ h.cp,cl _ h.cq,f s,?_,?_⟩
  · rcases star_mem hs with h | h
    · exact mem_union_left _ (mem_map.mpr ⟨s,h,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨s,h,rfl⟩)
  · intro x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (e a ha b hb adj).imp (congrArg f) (congrArg f)

lemma stability_on (hst : Stability11) (size : 16 ≤ I.card)
    (noB : ¬ cycleGraph 11 ⊑ B) (noG : ¬ cycleGraph 11 ⊑ G)
    (cov : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → B.Adj x y ∨ G.Adj x y)
    (dis : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = I ∧ Q.card ≤ P.card ∧ P.card ≤ 10 ∧
      (Layout B G P Q ∨ Layout G B P Q) := by
  let b := B.induce (I : Set V)
  let g := G.induce (I : Set V)
  have nb : ¬ cycleGraph 11 ⊑ b := fun h =>
    noB (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have ng : ¬ cycleGraph 11 ⊑ g := fun h =>
    noG (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have col : IsTwoEdgeColoring b g :=
    ⟨fun x y ne => cov x x.property y y.property (fun e => ne (Subtype.ext e)),
     fun x y => dis x y⟩
  obtain ⟨C,D,ds,all',le,lt,cases⟩ :=
    hst ↥I b g (by rwa [Fintype.card_coe]) col.1 col.2 nb ng
  let f := Function.Embedding.subtype (· ∈ I)
  refine ⟨C.map f,D.map f,?_,?_,by simpa using le,by simpa using lt,?_⟩
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,e⟩ := mem_map.mp hy
    exact disjoint_left.mp ds ha (f.injective e ▸ hb)
  · ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h <;> obtain ⟨a,_,rfl⟩ := mem_map.mp h <;> exact a.property
    · intro hx
      have hx' : (⟨x,hx⟩ : ↥I) ∈ C ∪ D := by rw [all']; exact mem_univ _
      rcases mem_union.mp hx' with h | h
      · exact mem_union_left _ (mem_map.mpr ⟨_,h,rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨_,h,rfl⟩)
  · rcases cases with ⟨i,j,k,l,x,hx,e⟩ | ⟨i,j,k,l,x,hx,e⟩
    · exact .inl (lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩)
    · exact .inr (lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩)

/-- Data invariant under permutations of the three colors. -/
structure Colors (R B G : SimpleGraph V) (m : ℕ) : Prop where
  stab : Stability11
  noR : ¬ cycleGraph 11 ⊑ R
  noB : ¬ cycleGraph 11 ⊑ B
  noG : ¬ cycleGraph 11 ⊑ G
  maxR : AlphaBound R m
  maxB : AlphaBound B m
  maxG : AlphaBound G m
  cover : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y
  rb : ∀ x y, ¬ (R.Adj x y ∧ B.Adj x y)
  rg : ∀ x y, ¬ (R.Adj x y ∧ G.Adj x y)
  bg : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)

lemma Colors.swap (c : Colors R B G m) : Colors R G B m :=
  ⟨c.stab,c.noR,c.noG,c.noB,c.maxR,c.maxG,c.maxB,
   fun x y ne => (c.cover x y ne).imp_right Or.symm,c.rg,c.rb,fun x y e => c.bg x y e.symm⟩

lemma Colors.red (c : Colors R B G m) {x y : V} (ne : x ≠ y)
    (nb : ¬ B.Adj x y) (ng : ¬ G.Adj x y) : R.Adj x y :=
  (c.cover x y ne).resolve_right (not_or.mpr ⟨nb,ng⟩)

/-- The two stable parts and the remaining vertices. -/
structure Frame (R B G : SimpleGraph V) (m : ℕ) (P Q J : Finset V) : Prop where
  c : Colors R B G m
  pq : Disjoint P Q
  pj : Disjoint P J
  qj : Disjoint Q J
  size : P.card + Q.card = m
  total : m + J.card = 41
  red : IsIndep R (P ∪ Q)
  lay : Layout B G P Q

variable {J : Finset V}

lemma Frame.flip (f : Frame R B G m P Q J) : Frame R B G m Q P J :=
  ⟨f.c,f.pq.symm,f.qj,f.pj,by rw [add_comm,f.size],f.total,by rw [union_comm]; exact f.red,
    f.lay.flip⟩

lemma Frame.cross (f : Frame R B G m P Q J) (p) (hp : p ∈ P) (q) (hq : q ∈ Q) :
    B.Adj p q ∨ G.Adj p q :=
  (f.c.cover p q (apart f.pq hp hq)).resolve_left
    (f.red p (mem_union_left _ hp) q (mem_union_right _ hq))

lemma Frame.clean (f : Frame R B G m P Q J) :
    ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := by
  obtain ⟨s,hs,h⟩ := f.lay.star
  exact ⟨s,hs,fun p hp q hq a b =>
    (f.cross p hp q hq).resolve_right fun e => (h p hp q hq e).elim a b⟩

lemma Frame.redQ (f : Frame R B G m P Q J) : IsIndep R Q :=
  f.red.mono subset_union_right

end Stability


section Degrees
variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V} {m : ℕ}

lemma Colors.count (c : Colors R B G m) {x : V} (hx : x ∉ A) :
    A.card ≤ (A.filter (R.Adj x)).card + (A.filter (B.Adj x)).card +
      (A.filter (G.Adj x)).card := by
  have sub : A ⊆ A.filter (R.Adj x) ∪ A.filter (B.Adj x) ∪ A.filter (G.Adj x) := by
    intro a ha
    have h := c.cover x a (fun e => hx (e.symm ▸ ha))
    simp only [mem_union,mem_filter,ha,true_and]
    exact (or_assoc).mpr h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

lemma Colors.count_two (c : Colors R B G m) (ds : Disjoint Q Y)
    (ind : IsIndep B (Q ∪ Y)) (y) (hy : y ∈ Y) :
    Q.card ≤ (Q.filter (R.Adj y)).card + (Q.filter (G.Adj y)).card := by
  have h := c.count (disjoint_left.mp ds.symm hy)
  have e : Q.filter (B.Adj y) = ∅ := by
    ext x
    simp only [notMem_empty,iff_false,mem_filter]
    exact fun he => ind y (mem_union_right _ hy) x (mem_union_left _ he.1) he.2
  rw [e,card_empty,add_zero] at h
  exact h

end Degrees

#print Side
#print Stability11
#print axioms no_two_coloring_21
#print axioms stability_on

end C11StrongBridge
