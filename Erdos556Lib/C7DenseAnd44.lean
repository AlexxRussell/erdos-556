module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C7Base

@[expose] public section

/-! # Edge bounds from dense bipartite seeds

Maximise a pair retaining the paths of lengths two through six. A vertex
added in the next simultaneous expansion must miss at least two edges
to the old opposite side. This saving pays for the possible extra edges
from the remaining vertices into the expanded pair.
-/

open Finset SimpleGraph

namespace R3OddSmall
namespace C7Seed

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B U P Q T W : Finset V} {x y : V} {k n : ℕ}

private def Indep (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

private def Same (G : SimpleGraph V) (U A : Finset V) (n : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Route G U n x y

private def Across (G : SimpleGraph V) (U A B : Finset V) (n : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, Route G U n x y

private def Adds (G : SimpleGraph V) [DecidableRel G.Adj] (U A B P : Finset V) : Prop :=
  ∀ x ∈ P, x ∈ A ∨ (x ∉ U ∧ 2 ≤ degIn G B x)

omit [DecidableRel G.Adj] in
private lemma both_new {a b : V} (p : Route G U n a b) (xa : G.Adj x a) (yb : G.Adj y b)
    (xo : x ∉ U) (yo : y ∉ U) (ne : x ≠ y) (xs : x ∈ T) (ys : y ∈ T) (ut : U ⊆ T) :
    Route G T (n+2) x y := by
  have yout : y ∉ insert x U := fun h => (mem_insert.mp h).elim ne.symm yo
  exact ((p.pre xa xo).flip.pre yb yout).flip.mono (insert_subset ys (insert_subset xs ut))

/-- Attach a new endpoint using a path one edge shorter. For two new
endpoints choose distinct neighbours and use a path two edges shorter. -/
private lemma grow_same (add : Adds G U A B P) (ut : U ⊆ T) (pt : P ⊆ T)
    (even : Same G U A (n+2)) (odd : Across G U A B (n+1)) (prev : Same G U B n) :
    Same G T P (n+2) := by
  intro x hx y hy ne
  rcases add x hx with ax | ⟨xo,dx⟩ <;> rcases add y hy with ay | ⟨yo,dy⟩
  · exact (even x ax y ay ne).mono ut
  · obtain ⟨b,hb,yb,_⟩ := neighbor_ne dy y
    exact ((odd x ax b hb).flip.pre yb yo).flip.mono (insert_subset (pt hy) ut)
  · obtain ⟨b,hb,xb,_⟩ := neighbor_ne dx x
    exact ((odd y ay b hb).flip.pre xb xo).mono (insert_subset (pt hx) ut)
  · obtain ⟨b,hb,xb,_⟩ := neighbor_ne dx x
    obtain ⟨c,hc,yc,cb⟩ := neighbor_ne dy b
    exact both_new (prev b hb c hc cb.symm) xb yc xo yo ne (pt hx) (pt hy) ut

private lemma grow_across (add : Adds G U A B P) (add' : Adds G U B A Q)
    (ut : U ⊆ T) (pt : P ⊆ T) (qt : Q ⊆ T) (ds : Disjoint P Q)
    (odd : Across G U A B (n+2)) (pa : Same G U A (n+1)) (pb : Same G U B (n+1))
    (prev : Across G U A B n) : Across G T P Q (n+2) := by
  intro x hx y hy
  rcases add x hx with ax | ⟨xo,dx⟩ <;> rcases add' y hy with by' | ⟨yo,dy⟩
  · exact (odd x ax y by').mono ut
  · obtain ⟨a,ha,ya,ne⟩ := neighbor_ne dy x
    exact ((pa a ha x ax ne).pre ya yo).flip.mono (insert_subset (qt hy) ut)
  · obtain ⟨b,hb,xb,ne⟩ := neighbor_ne dx y
    exact ((pb b hb y by' ne).pre xb xo).mono (insert_subset (pt hx) ut)
  · obtain ⟨b,hb,xb,_⟩ := neighbor_ne dx x
    obtain ⟨a,ha,ya,_⟩ := neighbor_ne dy y
    exact both_new (prev a ha b hb).flip xb ya xo yo
      (fun e => disjoint_left.mp ds hx (e ▸ hy)) (pt hx) (qt hy) ut

private structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) (k : ℕ) : Prop where
  asub : A ⊆ S
  bsub : B ⊆ S
  ds : Disjoint A B
  ka : k ≤ A.card
  kb : k ≤ B.card
  left : Side G (A ∪ B) A B
  right : Side G (A ∪ B) B A

private lemma Core.swap (c : Core G S A B k) : Core G S B A k :=
  ⟨c.bsub,c.asub,c.ds.symm,c.kb,c.ka,by rw [union_comm]; exact c.right,
    by rw [union_comm]; exact c.left⟩

private lemma deg_mono (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ B) (x : V) :
    degIn G A x ≤ degIn G B x := card_le_card (filter_subset_filter _ h)

/-- Missing at most one edge preserves two-edge paths, since each old
vertex on this side has at least two neighbours on the opposite side. -/
private lemma Core.insert_left (c : Core G S A B k) (xs : x ∈ S) (xo : x ∉ A ∪ B)
    (dx : 2 ≤ degIn G B x) (hi : B.card ≤ degIn G B x + 1) :
    Core G S (insert x A) B k := by
  have inc : A ∪ B ⊆ insert x A ∪ B := union_subset_union (subset_insert ..) Subset.rfl
  have add : Adds G (A ∪ B) A B (insert x A) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact .inr ⟨xo,dx⟩
    · exact .inl h
  have ds : Disjoint (insert x A) B := disjoint_insert_left.mpr
    ⟨fun h => xo (mem_union_right _ h),c.ds⟩
  have pt : insert x A ⊆ insert x A ∪ B := subset_union_left
  have qt : B ⊆ insert x A ∪ B := subset_union_right
  have pair (y : V) (hy : y ∈ A) : Route G (insert x A ∪ B) 2 x y := by
    have meet : ¬ Disjoint (B.filter (G.Adj x)) (B.filter (G.Adj y)) := by
      intro d
      have h := card_le_card (union_subset (filter_subset (G.Adj x) B)
        (filter_subset (G.Adj y) B))
      rw [card_union_of_disjoint d] at h
      have h2 := c.left.deg y hy
      unfold degIn at hi h2
      clear * - hi h2 h
      omega
    obtain ⟨b, h, h'⟩ := not_disjoint_iff.mp meet
    obtain ⟨hb, xb⟩ := mem_filter.mp h
    have yb := (mem_filter.mp h').2
    have ne : x ≠ y := fun e => xo (mem_union_left _ (e ▸ hy))
    exact ⟨[b],rfl,by simp [ne, xb.ne, yb.ne'],by simp [List.isChain_cons_cons, xb, yb.symm],
      by simp [hy,hb]⟩
  have two : Same G (insert x A ∪ B) (insert x A) 2 := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | au
    · exact pair v ((mem_insert.mp hv).resolve_left ne.symm)
    rcases mem_insert.mp hv with rfl | av
    · exact (pair u au).flip
    exact (c.left.two u au v av ne).mono inc
  have three : Across G (insert x A ∪ B) (insert x A) B 3 := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | au
    · obtain ⟨b,hb,ub,ne⟩ := neighbor_ne dx v
      exact ((c.right.two b hb v hv ne).pre ub xo).mono (insert_subset (pt hu) inc)
    exact (c.left.three u au v hv).mono inc
  have five := grow_across (n := 3) add (fun _ h => .inl h) inc pt qt ds
    c.left.five c.left.four c.right.four c.left.three
  refine ⟨insert_subset xs c.asub,c.bsub,ds,c.ka.trans (card_le_card (subset_insert ..)),c.kb,
    ⟨?_,two,three, grow_same (n := 2) add inc pt c.left.four c.left.three c.right.two,
      five, grow_same (n := 4) add inc pt c.left.six c.left.five c.right.four⟩,
    ⟨fun y hy => (c.right.deg y hy).trans (deg_mono G (subset_insert ..) y),
      fun u hu v hv ne => (c.right.two u hu v hv ne).mono inc,
      fun u hu v hv => (three v hv u hu).flip,
      fun u hu v hv ne => (c.right.four u hu v hv ne).mono inc,
      fun u hu v hv => (five v hv u hu).flip,
      fun u hu v hv ne => (c.right.six u hu v hv ne).mono inc⟩⟩
  intro u hu
  rcases mem_insert.mp hu with rfl | h
  · exact dx
  exact c.left.deg _ h


private def Maximal (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) (k : ℕ) :=
  ∀ C D, Core G S C D k → C.card + D.card ≤ A.card + B.card

private lemma choose_core (init : Core G S A B k) :
    ∃ P Q, Core G S P Q k ∧ Maximal G S P Q k := by
  classical
  let F := (S.powerset ×ˢ S.powerset).filter fun p => Core G S p.1 p.2 k
  have mem {C D} (c : Core G S C D k) : (C,D) ∈ F :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr c.asub,mem_powerset.mpr c.bsub⟩,c⟩
  obtain ⟨⟨P,Q⟩,h,m⟩ := exists_max_image F (fun p => p.1.card + p.2.card) ⟨_,mem init⟩
  exact ⟨P,Q,(mem_filter.mp h).2,fun C D c => m (C,D) (mem c)⟩

private def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (W A : Finset V) :=
  W.filter (fun v => 2 ≤ degIn G A v)

private lemma loss (c : Core G S A B k) (mx : Maximal G S A B k)
    {X : Finset V} (h : X ⊆ heavy G (S \ (A ∪ B)) B) :
    crossEdges G X B + 2 * X.card ≤ X.card * B.card := by
  have b (x) (hx : x ∈ X) : degIn G B x + 2 ≤ B.card := by
    obtain ⟨hv,dx⟩ := mem_filter.mp (h hx)
    obtain ⟨xs,xo⟩ := mem_sdiff.mp hv
    by_contra! bad
    have gt := mx _ _ (c.insert_left xs xo dx (by omega))
    rw [card_insert_of_notMem (fun a => xo (mem_union_left _ a))] at gt
    omega
  have t := sum_le_sum b
  simpa [sum_add_distrib, Nat.mul_comm X.card 2, crossEdges_eq_sum_deg] using t

omit [DecidableRel G.Adj] in
private lemma one_side (h7 : ¬ (cycleGraph 7 ⊑ G)) (p : Across G U P Q 5) (xo : x ∉ U)
    {a b : V} (ap : a ∈ P) (bq : b ∈ Q) (xa : G.Adj x a) (xb : G.Adj x b) : False :=
  h7 (((p a ap b bq).pre xa xo).close xb)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma indep_six (h7 : ¬ (cycleGraph 7 ⊑ G)) (s : Same G T P 6) : Indep G P :=
  fun x hx y hy e => h7 ((s x hx y hy e.ne).close e)

private structure Expanded (G : SimpleGraph V) [DecidableRel G.Adj]
    (S A B P Q : Finset V) (k : ℕ) : Prop where
  ap : A ⊆ P
  bq : B ⊆ Q
  ps : P ⊆ S
  qs : Q ⊆ S
  ds : Disjoint P Q
  ip : Indep G P
  iq : Indep G Q
  fourP : Same G (P ∪ Q) P 4
  fourQ : Same G (P ∪ Q) Q 4
  five : Across G (P ∪ Q) P Q 5
  ka : k ≤ A.card
  kb : k ≤ B.card
  cost : crossEdges G P Q + 2 * (P.card - A.card) + 2 * (Q.card - B.card) ≤ P.card * Q.card
  lowA : ∀ x ∈ S \ (P ∪ Q), degIn G A x ≤ 1
  lowB : ∀ x ∈ S \ (P ∪ Q), degIn G B x ≤ 1

private lemma expand (c : Core G S A B k) (mx : Maximal G S A B k)
    (h7 : ¬ (cycleGraph 7 ⊑ G)) : ∃ P Q, Expanded G S A B P Q k := by
  let R := S \ (A ∪ B)
  let X := heavy G R A
  let Y := heavy G R B
  let P := A ∪ Y
  let Q := B ∪ X
  have xr : X ⊆ R := filter_subset _ _
  have yr : Y ⊆ R := filter_subset _ _
  have sub : R ⊆ S := sdiff_subset
  have ax : Disjoint A X := disjoint_left.mpr fun v h hv => (mem_sdiff.mp (xr hv)).2 (mem_union_left _ h)
  have by' : Disjoint B Y := disjoint_left.mpr fun v h hv => (mem_sdiff.mp (yr hv)).2 (mem_union_right _ h)
  have ay : Disjoint A Y := disjoint_left.mpr fun v h hv => (mem_sdiff.mp (yr hv)).2 (mem_union_left _ h)
  have bx : Disjoint B X := disjoint_left.mpr fun v h hv => (mem_sdiff.mp (xr hv)).2 (mem_union_right _ h)
  have yx : Disjoint Y X := by
    apply Finset.disjoint_left.mpr
    intro v hv hx
    obtain ⟨a,ha,va,_⟩ := neighbor_ne (mem_filter.mp hx).2 v
    obtain ⟨b,hb,vb,_⟩ := neighbor_ne (mem_filter.mp hv).2 v
    exact one_side h7 (U := A ∪ B) (P := A) (Q := B) (x := v) c.left.five
      (mem_sdiff.mp (xr hx)).2 ha hb va vb
  have ds : Disjoint P Q := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨c.ds,ax⟩,disjoint_union_right.mpr ⟨by'.symm,yx⟩⟩
  have ap : A ⊆ P := subset_union_left
  have bq : B ⊆ Q := subset_union_left
  have pt : P ⊆ P ∪ Q := subset_union_left
  have qt : Q ⊆ P ∪ Q := subset_union_right
  have ut : A ∪ B ⊆ P ∪ Q := union_subset_union ap bq
  have add : Adds G (A ∪ B) A B P := by
    intro x hx
    exact (mem_union.mp hx).imp_right fun h => ⟨(mem_sdiff.mp (yr h)).2,(mem_filter.mp h).2⟩
  have add' : Adds G (A ∪ B) B A Q := by
    intro x hx
    exact (mem_union.mp hx).imp_right fun h => ⟨(mem_sdiff.mp (xr h)).2,(mem_filter.mp h).2⟩
  refine ⟨P,Q,ap,bq,union_subset c.asub (yr.trans sub),union_subset c.bsub (xr.trans sub),ds,
    indep_six h7 (grow_same (n := 4) add ut pt c.left.six c.left.five c.right.four),
    indep_six h7 (grow_same (n := 4) add' ut qt c.right.six c.right.five c.left.four),
    grow_same (n := 2) add ut pt c.left.four c.left.three c.right.two,
    grow_same (n := 2) add' ut qt c.right.four c.right.three c.left.two,
    grow_across (n := 3) add add' ut pt qt ds c.left.five c.left.four c.right.four c.left.three,
    c.ka,c.kb,?_,?_,?_⟩
  · have ly := loss c mx (X := Y) Subset.rfl
    have mx' : Maximal G S B A k := by unfold Maximal; rw [add_comm B.card]; exact mx
    have lx := loss c.swap mx' (X := X) (by rw [union_comm B A])
    rw [crossEdges_comm, mul_comm X.card A.card] at lx
    have ab := crossEdges_le_mul G A B
    have extra := crossEdges_le_mul G Y X
    unfold P Q
    rw [crossEdges_union_left G ay, crossEdges_union_right G bx, crossEdges_union_right G bx,
      card_union_of_disjoint ay, card_union_of_disjoint bx, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left, add_mul, mul_add, mul_add]
    clear * - ly lx ab extra
    omega
  · intro x hx
    obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
    by_contra! h
    exact xo (qt (mem_union_right _ (show x ∈ X from mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨xs,fun e => xo (ut e)⟩,h⟩)))
  · intro x hx
    obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
    by_contra! h
    exact xo (pt (mem_union_right _ (show x ∈ Y from mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨xs,fun e => xo (ut e)⟩,h⟩)))


private def Alpha (G : SimpleGraph V) (S : Finset V) :=
  ∀ I : Finset V, I ⊆ S → Indep G I → I.card ≤ 9

omit [DecidableRel G.Adj] in
private lemma alpha_join (al : Alpha G S) (qs : Q ⊆ S) (ws : W ⊆ S) (ds : Disjoint W Q)
    (iq : Indep G Q) (iw : Indep G W) (no : ∀ x ∈ W, ∀ y ∈ Q, ¬ G.Adj x y) :
    W.card + Q.card ≤ 9 := by
  rw [← card_union_of_disjoint ds]
  apply al _ (union_subset ws qs)
  intro x hx y hy e
  rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
  · exact iw x h y g e
  · exact no x h y g e
  · exact no y g x h e.symm
  · exact iq x h y g e

private lemma pos_neighbor (h : 0 < degIn G P x) : ∃ a ∈ P, G.Adj x a := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (P.filter (G.Adj x)).card from h)
  exact ⟨a,mem_filter.mp ha⟩

private lemma saturated (al : Alpha G S) (ps : P ⊆ S) (ip : Indep G P)
    (nine : P.card = 9) (xs : x ∈ S) (xo : x ∉ P) : 0 < degIn G P x := by
  by_contra bad
  have no : ∀ z ∈ ({x} : Finset V), ∀ y ∈ P, ¬ G.Adj z y := by
    intro z hz y hy zy
    obtain rfl := mem_singleton.mp hz
    exact bad (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,zy⟩⟩)
  have h := alpha_join al ps (singleton_subset_iff.mpr xs) (disjoint_singleton_left.mpr xo)
    ip (by intro u hu v hv; simp only [mem_singleton] at hu hv; simp [hu,hv]) no
  rw [card_singleton,nine] at h
  omega

/-- Every remaining vertex with at least two neighbours in P can join
the independent set Q, and all of them can do so simultaneously. -/
private lemma heavy_bound (h7 : ¬ (cycleGraph 7 ⊑ G)) (al : Alpha G S)
    (qs : Q ⊆ S) (ws : W ⊆ S) (qt : Q ⊆ T) (ds : Disjoint W T) (iq : Indep G Q)
    (four : Same G T P 4)
    (single : ∀ v ∈ W, 0 < degIn G P v → 0 < degIn G Q v → False) :
    (heavy G W P).card ≤ min W.card (9 - Q.card) := by
  have sub : heavy G W P ⊆ W := filter_subset _ _
  have dh := ds.mono_left sub
  have ih := cap_indep_B_4 G h7 dh four (fun _ h => (mem_filter.mp h).2)
  have h := alpha_join al qs (sub.trans ws) (dh.mono_right qt) iq ih (by
    intro x hx y hy e
    have d : 2 ≤ degIn G P x := (mem_filter.mp hx).2
    exact single x (sub hx) (by omega) (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩))
  exact le_min (card_le_card sub) (by omega)

private lemma deg_extra (ap : A ⊆ P) (h : degIn G A x ≤ 1) :
    degIn G P x ≤ 1 + (if 2 ≤ degIn G P x then 1 else 0) * (P.card - A.card) := by
  split
  · rw [one_mul]
    have sz := card_sdiff_add_card_eq_card ap
    have hu : degIn G P x = degIn G A x + degIn G (P \ A) x := by
      conv_lhs => rw [← union_sdiff_of_subset ap]
      simp only [degIn, filter_union,
        card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
    have := degIn_le_card G (P \ A) x
    omega
  · rw [zero_mul]; omega

private lemma charge (ap : A ⊆ P) (bq : B ⊆ Q)
    (lo : ∀ x ∈ W, degIn G A x ≤ 1) (lo' : ∀ x ∈ W, degIn G B x ≤ 1)
    (single : ∀ v ∈ W, 0 < degIn G P v → 0 < degIn G Q v → False) :
    crossEdges G W (P ∪ Q) ≤ W.card +
      (heavy G W P).card * (P.card - A.card) + (heavy G W Q).card * (Q.card - B.card) := by
  rw [crossEdges_eq_sum_deg, heavy, heavy, card_filter, card_filter, sum_mul, sum_mul]
  conv_rhs => lhs; lhs; rw [show W.card = ∑ _ ∈ W, (1 : ℕ) by simp]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have h : degIn G (P ∪ Q) v ≤ degIn G P v + degIn G Q v := by
    unfold degIn
    rw [filter_union]
    exact card_union_le ..
  have l := deg_extra ap (lo v hv)
  have r := deg_extra bq (lo' v hv)
  have s := single v hv
  have zero : degIn G P v = 0 ∨ degIn G Q v = 0 := by
    by_cases hp : 0 < degIn G P v
    · exact .inr (Nat.eq_zero_of_not_pos (s hp))
    exact .inl (Nat.eq_zero_of_not_pos hp)
  clear * - h l r zero
  omega

-- Each exterior vertex pays one edge. At most min(w,9-q) vertices
-- can pay anything further into P, and then only up to p-a extra edges
-- for an initial side of size a. The net term deducts the two missing
-- edges for each vertex in the expansion before using the lower bound k.
private def bonus (p q w k : ℕ) := min w (9 - q) * (p - k)

private def net (p q w k : ℕ) := (min w (9 - q) - 2) * (p - k)

private lemma net_le {k a p q w : ℕ} (ka : k ≤ a) :
    bonus p q w a ≤ 2 * (p-a) + net p q w k := by
  unfold bonus net
  have t := Nat.mul_le_mul_right (p-a)
    (show min w (9-q) ≤ 2 + (min w (9-q) - 2) by omega)
  rw [add_mul] at t
  exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ka _)) _)

private def rectangle (k p q : ℕ) :=
  if k = 4 ∧ 5 ≤ p ∧ 5 ≤ q then p * (21 * q) / 25 else p * q

private def costBound (k p q w : ℕ) :=
  min (rectangle k p q + bonus p q w k + bonus q p w k)
      (p*q + net p q w k + net q p w k) + w

private lemma combine {a b p q w e t k : ℕ}
    (ka : k ≤ a) (kb : k ≤ b)
    (paid : e + 2 * (p-a) + 2 * (q-b) ≤ p*q)
    (rect : e ≤ rectangle k p q)
    (cross : t ≤ w + bonus p q w a + bonus q p w b) :
    e + t ≤ costBound k p q w := by
  have h1 : bonus p q w a ≤ bonus p q w k :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ka _)
  have h2 : bonus q p w b ≤ bonus q p w k :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left kb _)
  have h3 := net_le (p := p) (q := q) (w := w) ka
  have h4 := net_le (p := q) (q := p) (w := w) kb
  unfold costBound
  omega

private lemma count_expanded (c : Expanded G S A B P Q k) (h7 : ¬ (cycleGraph 7 ⊑ G))
    (al : Alpha G S) (no : k = 4 → ¬ HasK55Minus3e G S)
    (hn : S.card ≤ 17 ∨ S.card = 25) :
    P.card ≤ 9 ∧ Q.card ≤ 9 ∧ P.card + Q.card ≤ 17 ∧
    edgeCount G S ≤ costBound k P.card Q.card (S \ (P ∪ Q)).card + edgeCount G (S \ (P ∪ Q)) := by
  let W := S \ (P ∪ Q)
  have ws : W ⊆ S := sdiff_subset
  have ds : Disjoint W (P ∪ Q) := disjoint_sdiff.symm
  have us := union_subset c.ps c.qs
  have p9 := al P c.ps c.ip
  have q9 := al Q c.qs c.iq
  have single (x) (hx : x ∈ W) (a : 0 < degIn G P x) (b : 0 < degIn G Q x) : False := by
    obtain ⟨u,hu,xu⟩ := pos_neighbor a
    obtain ⟨v,hv,xv⟩ := pos_neighbor b
    exact one_side h7 (U := P ∪ Q) (P := P) (Q := Q) c.five (mem_sdiff.mp hx).2 hu hv xu xv
  refine ⟨p9,q9,?_,?_⟩
  · have sz : W.card + (P.card + Q.card) = S.card := by
      rw [← card_union_of_disjoint c.ds]; exact card_sdiff_add_card_eq_card us
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by clear * - hn sz p9 q9 big; omega)
    have out := (mem_sdiff.mp hx).2
    exact single x hx
      (saturated al c.ps c.ip (by clear * - p9 q9 big; omega) (ws hx) (fun h => out (mem_union_left _ h)))
      (saturated al c.qs c.iq (by clear * - p9 q9 big; omega) (ws hx) (fun h => out (mem_union_right _ h)))
  have xp := heavy_bound h7 al c.qs ws subset_union_right ds c.iq c.fourP single
  have xq := heavy_bound h7 al c.ps ws subset_union_left ds c.ip c.fourQ (fun v hv a b => single v hv b a)
  have rect : crossEdges G P Q ≤ rectangle k P.card Q.card := by
    unfold rectangle
    split
    · rename_i h
      have t := no55_density c.ds c.ps c.qs h.2.1 h.2.2 (no h.1)
      clear * - t
      omega
    exact crossEdges_le_mul ..
  have bound := combine (t := crossEdges G W (P ∪ Q)) (w := W.card) c.ka c.kb c.cost rect
    ((charge c.ap c.bq c.lowA c.lowB single).trans
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ xp) _) (Nat.mul_le_mul_right _ xq)))
  have split := edgeCount_union_disjoint G ds.symm
  rw [show P ∪ Q ∪ W = S from union_sdiff_of_subset us, crossEdges_comm,
    edgeCount_union_disjoint G c.ds, edgeCount_indep_eq_zero G c.ip, edgeCount_indep_eq_zero G c.iq] at split
  change edgeCount G S ≤ costBound k P.card Q.card W.card + edgeCount G W
  clear * - bound split
  omega


/-! ## Numerical certificates

After the missing edges are charged, only the two expanded side sizes vary.
The remaining order is determined by these two sizes. -/

private def checkSizes (k n : ℕ) (b : ℕ → ℕ) (goal : ℕ) : Bool :=
  c7AllUpTo (fun p => c7AllUpTo (fun q =>
    decide (k ≤ p ∧ k ≤ q ∧ p+q ≤ n ∧ p+q ≤ 17 →
      costBound k p q (n-(p+q)) + b (n-(p+q)) ≤ goal)) 9) 9

private lemma sizes_spec {b : ℕ → ℕ} {goal p q : ℕ} (h : checkSizes k n b goal = true)
    (kp : k ≤ p) (kq : k ≤ q) (p9 : p ≤ 9) (q9 : q ≤ 9)
    (tot : p+q ≤ n) (small : p+q ≤ 17) :
    costBound k p q (n-(p+q)) + b (n-(p+q)) ≤ goal := by
  unfold checkSizes at h
  have h1 := c7AllUpTo_spec h p9
  have h2 := c7AllUpTo_spec (n := 9) h1 q9
  exact of_decide_eq_true h2 ⟨kp,kq,tot,small⟩

private lemma cert55 : checkSizes 5 25 exC7 98 = true := by decide
private lemma cert44 : checkSizes 4 25 M22 99 = true := by decide

private lemma certSmall (lo : 12 ≤ n) (hi : n ≤ 17) :
    checkSizes 4 n exC7 (M22 n) = true := by
  interval_cases n <;> decide

private lemma m14_le (hi : n ≤ 17) : M14_val n ≤ M22 n := by
  have cert : c7AllUpTo (fun i => decide (M14_val i ≤ M22 i)) 17 = true := by decide
  exact of_decide_eq_true (c7AllUpTo_spec cert hi)

private lemma ex_le (hi : n ≤ 11) : exC7 n ≤ M22 n := by
  have cert : c7AllUpTo (fun i => decide (exC7 i ≤ M22 i)) 11 = true := by decide
  exact of_decide_eq_true (c7AllUpTo_spec cert hi)

private lemma seed_bound {b : ℕ → ℕ} {goal : ℕ}
    (hn : S.card ≤ 17 ∨ S.card = 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G)) (al : Alpha G S)
    (no : k = 4 → ¬ HasK55Minus3e G S)
    (asub : A ⊆ S) (bsub : B ⊆ S) (ds : Disjoint A B)
    (ha : A.card = k) (hb : B.card = k) (hk : 4 ≤ k)
    (he : k*k + 2 ≤ crossEdges G A B + k)
    (rem : ∀ T ⊆ S, T.card + 2*k ≤ S.card → edgeCount G T ≤ b T.card)
    (cert : checkSizes k S.card b goal = true) :
    edgeCount G S ≤ goal := by
  have init : Core G S A B k := by
    refine ⟨asub,bsub,ds,ha.ge,hb.ge,seed_side ds ha hb hk he,?_⟩
    rw [union_comm]
    exact seed_side ds.symm hb ha hk (by rwa [crossEdges_comm])
  obtain ⟨C,D,c,mx⟩ := choose_core init
  obtain ⟨P,Q,e⟩ := expand c mx h7
  obtain ⟨p9,q9,tot,bound⟩ := count_expanded e h7 al no hn
  have kp := e.ka.trans (card_le_card e.ap)
  have kq := e.kb.trans (card_le_card e.bq)
  have sz := card_sdiff_add_card_eq_card (union_subset e.ps e.qs)
  rw [card_union_of_disjoint e.ds] at sz
  have rest := rem (S \ (P ∪ Q)) sdiff_subset (by clear * - kp kq sz; omega)
  refine (bound.trans (Nat.add_le_add_left rest _)).trans ?_
  rw [show (S \ (P ∪ Q)).card = S.card - (P.card + Q.card) by clear * - sz; omega]
  exact sizes_spec cert kp kq p9 q9 (by clear * - sz; omega) tot

end C7Seed

open C7Seed

theorem c7_dense_55_le_99 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h25 : S.card = 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset V, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (hex7 : ∀ T : Finset V, T ⊆ S → edgeCount G T ≤ exC7 T.card)
    (h55 : HasK55Minus3e G S) :
    edgeCount G S ≤ 99 := by
  obtain ⟨A,B,asub,bsub,ds,ha,hb,he⟩ := h55
  exact (seed_bound (b := exC7) (goal := 98) (.inr h25) h7 halpha (k := 5)
    (by omega) asub bsub ds ha hb (by omega) (by clear * - he; omega) (fun T sub _ => hex7 T sub)
    (by rw [h25]; exact cert55)).trans (by omega)

theorem c7_44_seed_le_M22 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h17 : S.card ≤ 17)
    (h7 : ¬ (cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset V, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (hno55 : ¬ HasK55Minus3e G S)
    (hex7 : ∀ T : Finset V, T ⊆ S → edgeCount G T ≤ exC7 T.card)
    (hM14 : ∀ T : Finset V, T ⊆ S → ¬ HasK44Minus2e G T → edgeCount G T ≤ M14_val T.card) :
    edgeCount G S ≤ M22 S.card := by
  by_cases small : S.card ≤ 11
  · exact (hex7 S Subset.rfl).trans (ex_le small)
  by_cases seed : HasK44Minus2e G S
  · obtain ⟨A,B,asub,bsub,ds,ha,hb,he⟩ := seed
    exact seed_bound (.inl h17) h7 halpha (fun _ => hno55) asub bsub ds ha hb le_rfl
      (by clear * - he; omega) (fun T sub _ => hex7 T sub) (certSmall (by omega) h17)
  · exact (hM14 S Subset.rfl seed).trans (m14_le h17)

theorem c7_44_seed_le_99 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h25 : S.card = 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset V, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (hno55 : ¬ HasK55Minus3e G S)
    (hex7 : ∀ T : Finset V, T ⊆ S → edgeCount G T ≤ exC7 T.card)
    (hM14 : ∀ T : Finset V, T ⊆ S → T.card ≤ 17 → ¬ HasK44Minus2e G T → edgeCount G T ≤ M14_val T.card)
    (h44 : HasK44Minus2e G S) :
    edgeCount G S ≤ 99 := by
  obtain ⟨A,B,asub,bsub,ds,ha,hb,he⟩ := h44
  refine seed_bound (b := M22) (.inr h25) h7 halpha (fun _ => hno55) asub bsub ds ha hb
    le_rfl (by clear * - he; omega) ?_ (by rw [h25]; exact cert44)
  intro T ts ht
  have bound : T.card ≤ 17 := by clear * - ht h25; omega
  have no : ¬ HasK55Minus3e G T := by
    rintro ⟨P,Q,pt,qt,dis,p5,q5,cross⟩
    exact hno55 ⟨P,Q,pt.trans ts,qt.trans ts,dis,p5,q5,cross⟩
  exact c7_44_seed_le_M22 G T bound h7 (fun I sub => halpha I (sub.trans ts)) no
    (fun U sub => hex7 U (sub.trans ts))
    (fun U sub => hM14 U (sub.trans ts) ((card_le_card sub).trans bound))

end R3OddSmall
