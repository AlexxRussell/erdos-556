import C11Blue

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

variable {V : Type} {R B G : SimpleGraph V} {P Q J : Finset V} {m : ℕ}

private lemma chain5 {x y : V} (cl : IsCliqueSet G P) (np : 5 ≤ P.card)
    (hx : x ∈ P) (hy : y ∈ P) (xy : x ≠ y) :
    ∃ a b c, [x,a,b,c,y].Nodup ∧ (∀ t ∈ [x,a,b,c,y], t ∈ P) ∧
      G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y := by
  have := le_card_sdiff ({x,y} : Finset V) P
  have := card_insert_le x ({y} : Finset V)
  rw [card_singleton] at this
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := chooseThree (show 3 ≤ (P \ {x,y}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at ha hb hc
  refine ⟨a,b,c,?_,?_,cl x hx a ha.1 (Ne.symm ha.2.1),cl a ha.1 b hb.1 ab,
    cl b hb.1 c hc.1 bc,cl c hc.1 y hy hc.2.2⟩
  · simp [xy,Ne.symm ha.2.1,Ne.symm hb.2.1,Ne.symm hc.2.1,ab,ac,bc,ha.2.2,hb.2.2,hc.2.2]
  · simp [hx,hy,ha.1,hb.1,hc.1]

/-- A green cross-edge joins two five-vertex clique paths. The single
exterior vertex closes their nine-edge concatenation. -/
lemma green_cross_obstruction (no : ¬ cycleGraph 11 ⊑ G) (pq : Disjoint P Q)
    (cp : IsCliqueSet G P) (cq : IsCliqueSet G Q) (np : 5 ≤ P.card) (nq : 5 ≤ Q.card)
    {x p q : V} (xp : x ∉ P) (xq : x ∉ Q) (hp : p ∈ P) (hq : q ∈ Q) (e : G.Adj p q) :
    (P.filter (G.Adj x)).card ≤ 1 ∨ (Q.filter (G.Adj x)).card ≤ 1 := by
  by_contra! big
  obtain ⟨u,hu,up⟩ := pickOne big.1 p
  obtain ⟨v,hv,vq⟩ := pickOne big.2 q
  obtain ⟨up',xu⟩ := mem_filter.mp hu
  obtain ⟨vq',xv⟩ := mem_filter.mp hv
  obtain ⟨a,b,c,nd₁,m₁,e1,e2,e3,e4⟩ := chain5 cp np up' hp up
  obtain ⟨d,f,g,nd₂,m₂,e6,e7,e8,e9⟩ := chain5 cq nq hq vq' vq.symm
  have nd : ([u,a,b,c,p] ++ [q,d,f,g,v]).Nodup :=
    List.nodup_append.mpr ⟨nd₁,nd₂,fun t h z k => apart pq (m₁ t h) (m₂ z k)⟩
  have path : HasSimplePathIn G (P ∪ Q) 9 u v := by
    refine ⟨[u,a,b,c,p,q,d,f,g,v].get,List.nodup_iff_injective_get.mp nd,?_,rfl,rfl,?_⟩
    · intro i
      have h := List.get_mem ([u,a,b,c,p] ++ [q,d,f,g,v]) i
      exact mem_union.mpr ((List.mem_append.mp h).imp (m₁ _) (m₂ _))
    · intro i
      fin_cases i
      exact e1
      exact e2
      exact e3
      exact e4
      exact e
      exact e6
      exact e7
      exact e8
      exact e9
  exact no (cycle11_of_ext1_path9 path (by simp [xp,xq]) xv.symm xu)

def Good (B G : SimpleGraph V) (P : Finset V) (x : V) : Prop :=
  (P.filter (B.Adj x)).card = 0 ∨
    (P.filter (B.Adj x)).card ≤ 1 ∧ (P.filter (G.Adj x)).card ≤ 1

lemma Good.light {x : V} (h : Good B G P x) : (P.filter (B.Adj x)).card ≤ 1 :=
  h.elim (fun e => by omega) And.left

noncomputable def goodSet (B G : SimpleGraph V) (P J : Finset V) :=
  J.filter (Good B G P)

/-- Use the live star in each orientation before choosing the larger good set.
This works even when the side with more good vertices omits the star center. -/
lemma Frame.good_either (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8)
    {s : V} (l : Live B P Q s) (x : V) (hx : x ∈ J) : Good B G P x ∨ Good B G Q x := by
  by_cases hp : (P.filter (B.Adj x)).card = 0
  · exact .inl (.inl hp)
  by_cases hq : (Q.filter (B.Adj x)).card = 0
  · exact .inr (.inl hq)
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hq)
  obtain ⟨ap,xa⟩ := mem_filter.mp ha
  obtain ⟨bq,xb⟩ := mem_filter.mp hb
  have bp : (P.filter (B.Adj x)).card ≤ 1 := by
    by_contra! h
    exact f.heavy_indep (Subset.rfl : P ⊆ P) (by omega) (by omega) l
      x (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)) b (mem_union_left _ bq) xb
  have bq' : (Q.filter (B.Adj x)).card ≤ 1 := by
    by_contra! h
    exact f.flip.heavy_indep (Subset.rfl : Q ⊆ Q) (by omega) (by omega) l.flip
      x (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)) a (mem_union_left _ ap) xa
  have xp := disjoint_left.mp f.pj.symm hx
  have xq := disjoint_left.mp f.qj.symm hx
  have cross : ∃ p ∈ P, ∃ q ∈ Q, G.Adj p q := by
    by_contra! h
    exact not_both f.c.noB f.pq (by omega) (by omega)
      (fun p hp q hq => (f.cross p hp q hq).resolve_right (h p hp q hq))
      x xp xq ⟨⟨a,ap,xa⟩,b,bq,xb⟩
  obtain ⟨p,hp',q,hq',e⟩ := cross
  exact (green_cross_obstruction f.c.noG f.pq f.lay.cp f.lay.cq (by omega) (by omega)
    xp xq hp' hq' e).imp (fun t => .inr ⟨bp,t⟩) (fun t => .inr ⟨bq',t⟩)

lemma Frame.good_side (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8)
    {s : V} (l : Live B P Q s) :
    13 ≤ (goodSet B G P J).card ∨ 13 ≤ (goodSet B G Q J).card := by
  have sub : J ⊆ goodSet B G P J ∪ goodSet B G Q J := by
    intro x hx
    exact mem_union.mpr ((f.good_either np nq l x hx).imp
      (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := f.size
  have := f.total
  omega

#print axioms green_cross_obstruction
#print axioms Frame.good_either
#print axioms Frame.good_side
end C11StrongBridge
