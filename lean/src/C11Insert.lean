import C11Base

namespace C11StrongBridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {L U : Finset V}

/-! Clique insertion. Each component of the linear forest is recorded as a
list, already subdivided by the exterior vertices assigned to its edges.
A singleton is an isolated vertex. Orienting the components lets us count
one available endpoint per component, even in the equality case. -/
namespace Insertion

private structure Piece (V : Type) where
  left : V
  right : V
  seq : List V

private structure Good (G : SimpleGraph V) (L : Finset V) (p : Piece V) : Prop where
  left : p.left ∈ L
  right : p.right ∈ L
  first : p.seq.head? = some p.left
  last : p.seq.getLast? = some p.right
  simple : p.seq.Nodup
  chain : p.seq.IsChain G.Adj

private structure Forest (G : SimpleGraph V) (L T : Finset V)
    (F : Finset (Piece V)) : Prop where
  good : ∀ p ∈ F, Good G L p
  sep : ∀ p ∈ F, ∀ q ∈ F, ∀ z ∈ p.seq, z ∈ q.seq → p = q
  cover : ∀ z, z ∈ T ↔ ∃ p ∈ F, z ∈ p.seq

variable {T S : Finset V} {F : Finset (Piece V)} {p q : Piece V}

private lemma Good.mem_left (g : Good G L p) : p.left ∈ p.seq := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.mp g.first
  simp [e]

private lemma Good.mem_right (g : Good G L p) : p.right ∈ p.seq := by
  obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp g.last
  simp [e]

private lemma Good.reverse (g : Good G L p) :
    Good G L ⟨p.right, p.left, p.seq.reverse⟩ := by
  refine ⟨g.right, g.left, by simp [g.last], by simp [g.first], by simp [g.simple], ?_⟩
  exact List.isChain_reverse.mpr (g.chain.imp fun _ _ h => h.symm)

private lemma Good.concat (gp : Good G L p) (gq : Good G L q)
    (sep : ∀ z ∈ p.seq, z ∉ q.seq) (adj : G.Adj p.right q.left) :
    Good G L ⟨p.left, q.right, p.seq ++ q.seq⟩ := by
  refine ⟨gp.left, gq.right, by simp [gp.first], by simp [gq.last], ?_, ?_⟩
  · exact List.nodup_append.mpr
      ⟨gp.simple, gq.simple, fun u hu v hv e => sep u hu (e ▸ hv)⟩
  · exact gp.chain.append gq.chain (by simp [gp.last, gq.first, adj])

private lemma Good.subdivide {x : V} (gp : Good G L p) (gq : Good G L q)
    (sep : ∀ z ∈ p.seq, z ∉ q.seq) (xp : x ∉ p.seq) (xq : x ∉ q.seq)
    (ep : G.Adj x p.left) (eq : G.Adj x q.left) :
    Good G L ⟨p.right, q.right, p.seq.reverse ++ x :: q.seq⟩ := by
  refine ⟨gp.right, gq.right, by simp [gp.last], ?_, ?_, ?_⟩
  · have h : (x :: q.seq).getLast? = some q.right := by
      change ([x] ++ q.seq).getLast? = some q.right
      rw [List.getLast?_append, gq.last]
      rfl
    change (p.seq.reverse ++ x :: q.seq).getLast? = some q.right
    rw [List.getLast?_append, h]
    rfl
  · refine List.nodup_append.mpr ⟨by simp [gp.simple], List.nodup_cons.mpr ⟨xq,gq.simple⟩, ?_⟩
    intro u hu v hv e
    subst v
    rw [List.mem_reverse] at hu
    rcases List.mem_cons.mp hv with rfl | hv
    · exact xp hu
    exact sep u hu hv
  · apply gp.reverse.chain.append
    · exact List.isChain_cons.mpr ⟨by simp [gq.first,eq], gq.chain⟩
    · simp [gp.first,ep.symm]

private lemma Good.close (g : Good G L p) (cl : IsCliqueSet G L)
    (len : p.seq.length = 11) : cycleGraph 11 ⊑ G := by
  have ne : p.seq ≠ [] := by intro h; simp [h] at len
  let f : Fin 11 → V := fun i => p.seq[i.val]'(by omega)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val p.seq.length) (List.nodup_iff_injective_get.mp g.simple
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h))
  have hl : f 0 = p.left := by
    have h := g.first
    rw [List.head?_eq_some_head ne, List.head_eq_getElem] at h
    exact Option.some.inj h
  have hr : f 10 = p.right := by
    have h := g.last
    rw [List.getLast?_eq_some_getLast ne, List.getLast_eq_getElem] at h
    have e : p.seq.length - 1 = 10 := by omega
    simp only [e, Option.some.injEq] at h
    exact h
  have step (j : ℕ) (hj : j + 1 < 11) :
      G.Adj (f ⟨j,by omega⟩) (f ⟨j+1,hj⟩) :=
    List.isChain_iff_getElem.mp g.chain j (by omega)
  apply mkCopyCycle11 f inj
  intro i
  fin_cases i
  · exact step 0 (by decide)
  · exact step 1 (by decide)
  · exact step 2 (by decide)
  · exact step 3 (by decide)
  · exact step 4 (by decide)
  · exact step 5 (by decide)
  · exact step 6 (by decide)
  · exact step 7 (by decide)
  · exact step 8 (by decide)
  · exact step 9 (by decide)
  · exact cl (f 10) (hr ▸ g.right) (f 0) (hl ▸ g.left) (inj.ne (by decide))

private lemma Forest.distinct (h : Forest G L T F) (hp : p ∈ F) (hq : q ∈ F)
    (ne : p ≠ q) : ∀ z ∈ p.seq, z ∉ q.seq :=
  fun z hzp hzq => ne (h.sep p hp q hq z hzp hzq)

/-- Replacing two paths by one merged path preserves vertex disjointness,
and decreases the number of components by one. -/
private lemma Forest.merge (h : Forest G L T F)
    (hp : p ∈ F) (hq : q ∈ F) (ne : p ≠ q) {w : Piece V}
    (gw : Good G L w) (ds : Disjoint S T)
    (cov : ∀ z, z ∈ w.seq ↔ z ∈ p.seq ∨ z ∈ q.seq ∨ z ∈ S) :
    ∃ F', Forest G L (S ∪ T) F' ∧ F'.card + 1 = F.card ∧
      ∀ b ∈ F', b = w ∨ b ∈ F ∧ b ≠ p ∧ b ≠ q := by
  let A := (F.erase p).erase q
  have mem (b : Piece V) : b ∈ A ↔ b ∈ F ∧ b ≠ p ∧ b ≠ q := by
    simp only [A, mem_erase]
    tauto
  have dis (b) (hb : b ∈ A) (z) (hz : z ∈ b.seq) (hz' : z ∈ w.seq) : False := by
    obtain ⟨bf,bp,bq⟩ := (mem b).mp hb
    rcases (cov z).mp hz' with hzp | hzq | hzs
    · exact bp (h.sep b bf p hp z hz hzp)
    · exact bq (h.sep b bf q hq z hz hzq)
    · exact disjoint_left.mp ds hzs ((h.cover z).mpr ⟨b,bf,hz⟩)
  have nw : w ∉ A := fun hw => dis w hw w.left gw.mem_left gw.mem_left
  refine ⟨insert w A, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | ha
    · exact gw
    · exact h.good b ((mem b).mp ha).1
  · intro b hb c hc z zb zc
    rcases mem_insert.mp hb with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc'
    · rfl
    · exact (dis _ hc' z zc zb).elim
    · exact (dis _ ha z zb zc).elim
    · exact h.sep b ((mem b).mp ha).1 c ((mem c).mp hc').1 z zb zc
  · intro z
    rw [mem_union, h.cover]
    constructor
    · rintro (hS | ⟨b,bf,hb⟩)
      · exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inr (.inr hS))⟩
      by_cases bp : b = p
      · subst b
        exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inl hb)⟩
      by_cases bq : b = q
      · subst b
        exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inr (.inl hb))⟩
      exact ⟨b, mem_insert_of_mem ((mem b).mpr ⟨bf,bp,bq⟩), hb⟩
    · rintro ⟨b,hb,hz⟩
      rcases mem_insert.mp hb with rfl | ha
      · rcases (cov z).mp hz with hzp | hzq | hS
        · exact .inr ⟨p,hp,hzp⟩
        · exact .inr ⟨q,hq,hzq⟩
        · exact .inl hS
      · exact .inr ⟨b,((mem b).mp ha).1,hz⟩
  · rw [card_insert_of_notMem nw]
    have cp := card_erase_add_one hp
    have cq := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hq⟩)
    unfold A
    omega
  · intro b hb
    exact (mem_insert.mp hb).imp_right ((mem b).mp)

/-- Close a nonempty forest on eleven vertices. Merging along edges of the
clique also takes care of isolated vertices, including the last one. -/
private lemma Forest.close (h : Forest G L T F) (cl : IsCliqueSet G L)
    (nt : T.card = 11) : cycleGraph 11 ⊑ G := by
  induction nf : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨p,hp,_⟩ := (h.cover v).mp hv
    by_cases many : 2 ≤ F.card
    · obtain ⟨q,hq,ne⟩ := pickOne many p
      have gp := h.good p hp
      have gq := h.good q hq
      have sep := h.distinct hp hq ne.symm
      have adj := cl p.right gp.right q.left gq.left
        (fun e => sep p.right gp.mem_right (e ▸ gq.mem_left))
      obtain ⟨F',h',n',_⟩ := h.merge hp hq ne.symm (gp.concat gq sep adj)
        (S := ∅) (by simp) (by simp)
      rw [empty_union] at h'
      exact ih F'.card (by omega) h' rfl
    · have one : p.seq.toFinset = T := by
        ext z
        rw [List.mem_toFinset, h.cover]
        refine ⟨fun hz => ⟨p,hp,hz⟩, ?_⟩
        rintro ⟨q,hq,hz⟩
        have e := card_le_one.mp (show F.card ≤ 1 by omega) q hq p hp
        exact e ▸ hz
      have gp := h.good p hp
      apply gp.close cl
      rw [← List.toFinset_card_of_nodup gp.simple, one, nt]

private def single (x : V) : Piece V := ⟨x,x,[x]⟩

private lemma initial (G : SimpleGraph V) (L : Finset V) :
    Forest G L L (L.image single) := by
  constructor
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact ⟨hx,hx,rfl,rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  · intro p hp q hq z zp zq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    simp [single] at zp zq
    rw [← zp, ← zq]
  · intro z
    simp [single]

private lemma Forest.heads (h : Forest G L T F) : (F.image Piece.left).card = F.card :=
  card_image_of_injOn (by
    intro p hp q hq e
    exact h.sep p hp q hq p.left (h.good p hp).mem_left (e ▸ (h.good q hq).mem_left))

private lemma Forest.step (h : Forest G L T F) (hp : p ∈ F) (hq : q ∈ F)
    (ne : p ≠ q) {x a : V} (fresh : x ∉ T)
    (xp : G.Adj x p.left) (xq : G.Adj x q.left)
    (old : ∀ b ∈ F, b ≠ p → b ≠ q → b.left ≠ a) :
    ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
      ∀ b ∈ F', b.left ≠ a := by
  have aux (r s) (hr : r ∈ F) (hs : s ∈ F) (rs : r ≠ s)
      (xr : G.Adj x r.left) (xs : G.Adj x s.left) (ra : r.right ≠ a)
      (keep : ∀ b ∈ F, b ≠ r → b ≠ s → b.left ≠ a) :
      ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
        ∀ b ∈ F', b.left ≠ a := by
    have gr := h.good r hr
    have gs := h.good s hs
    have nx (b) (hb : b ∈ F) : x ∉ b.seq := fun e => fresh ((h.cover x).mpr ⟨b,hb,e⟩)
    have gw := gr.subdivide gs (h.distinct hr hs rs) (nx r hr) (nx s hs) xr xs
    obtain ⟨F',h',n',d⟩ := h.merge hr hs rs gw (S := {x})
      (by simp [fresh]) (by simp [or_comm])
    rw [singleton_union] at h'
    refine ⟨F',h',n',?_⟩
    intro b hb
    rcases d b hb with rfl | ⟨bf,br,bs⟩
    · exact ra
    · exact keep b bf br bs
  by_cases pa : p.right = a
  · have qa : q.right ≠ a := fun qa =>
      h.distinct hp hq ne p.right (h.good p hp).mem_right
        ((pa.trans qa.symm) ▸ (h.good q hq).mem_right)
    exact aux q p hq hp ne.symm xq xp qa (fun b hb bq bp => old b hb bp bq)
  exact aux p q hp hq ne xp xq pa old

private lemma firstStep {x a b : V} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (hx : x ∉ L) :
    ∃ F, Forest G L (insert x L) F ∧ F.card + 1 = L.card ∧
      ∀ p ∈ F, p.left ≠ a := by
  have h := initial G L
  have nl : (L.image single).card = L.card :=
    card_image_of_injective L (fun _ _ e => congrArg Piece.left e)
  obtain ⟨F,hF,nF,hd⟩ := h.step (mem_image_of_mem single ha) (mem_image_of_mem single hb)
    (fun e => ab (congrArg Piece.left e)) (a := a) hx xa xb (by
      intro c hc ca _ e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
      exact ca (congrArg single e))
  exact ⟨F,hF,nF.trans nl,hd⟩

private lemma Forest.left_subset (h : Forest G L T F) : F.image Piece.left ⊆ L := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (h.good p hp).left

private lemma Forest.extend (h : Forest G L T F) {a x : V} (hx : x ∉ T)
    (old : ∀ p ∈ F, p.left ≠ a) (adj : ∀ z ∈ S, G.Adj x z)
    (size : (F.image Piece.left ∪ S).card + 2 ≤ F.card + S.card) :
    ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
      ∀ p ∈ F', p.left ≠ a := by
  have count := card_union_add_card_inter (F.image Piece.left) S
  rw [h.heads] at count
  have two : 2 ≤ (F.image Piece.left ∩ S).card := by omega
  obtain ⟨u,hu,v,hv,uv⟩ := exists_two_distinct two two
  obtain ⟨hu,su⟩ := mem_inter.mp hu
  obtain ⟨hv,sv⟩ := mem_inter.mp hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  exact h.step hp hq (fun e => uv (congrArg Piece.left e)) hx
    (adj _ su) (adj _ sv) (fun p hp _ _ => old p hp)

/-- This count starts with one edge, already containing the marked vertex.
At stage j ≥ 1 there are |L| - j recorded endpoints. In particular there
are at most j - 1 degree-two vertices since the other end of any nontrivial
component is also available. -/
private lemma middle {x a b : V} {r : ℕ} {W : Finset V}
    (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (hx : x ∉ L)
    (ds : Disjoint W (insert x L)) (nw : W.card + 2 ≤ r)
    (deg : ∀ z ∈ W, r ≤ (L.filter (G.Adj z)).card) :
    ∃ F, Forest G L (W ∪ insert x L) F ∧ F.card + W.card + 1 = L.card ∧
      ∀ p ∈ F, p.left ≠ a := by
  induction W using Finset.induction_on with
  | empty => simpa using firstStep ha hb ab xa xb hx
  | @insert z W hz ih =>
    rw [card_insert_of_notMem hz] at nw ⊢
    rw [disjoint_insert_left] at ds
    obtain ⟨F,h,n,old⟩ := ih ds.2 (by omega) (fun t ht => deg t (mem_insert_of_mem ht))
    have fresh : z ∉ W ∪ insert x L := fun hz' => (mem_union.mp hz').elim hz ds.1
    have sz := card_le_card (union_subset h.left_subset (filter_subset (G.Adj z) L))
    have dz := deg z (mem_insert_self _ _)
    obtain ⟨F',h',n',old'⟩ := h.extend (S := L.filter (G.Adj z)) fresh old
      (fun _ ht => (mem_filter.mp ht).2) (by omega)
    rw [insert_union]
    exact ⟨F',h',by omega,old'⟩

/-- The first vertex sees only the prescribed r-set of the last vertex.
Otherwise mark a neighbor outside that set. At the last turn, all heads
and the prescribed set lie in L minus the mark, gaining exactly the missing
unit in the count. -/
private lemma force {r : ℕ} (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (ds : Disjoint L U) (hr : 2 ≤ r) (nl : L.card + r = 11) (nu : r ≤ U.card)
    (deg : ∀ z ∈ U, r ≤ (L.filter (G.Adj z)).card)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y)
    (sy : S ⊆ L.filter (G.Adj y)) (ns : S.card = r) :
    L.filter (G.Adj x) = S := by
  apply eq_of_subset_of_card_le _ (ns ▸ deg x hx)
  intro a ha
  by_contra miss
  obtain ⟨la,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,ba⟩ := pickOne (hr.trans (deg x hx)) a
  obtain ⟨lb,xb⟩ := mem_filter.mp hb
  have nx := disjoint_right.mp ds hx
  have ny := disjoint_right.mp ds hy
  obtain ⟨W,sub,nw⟩ := exists_subset_card_eq
    (show r - 2 ≤ ((U.erase x).erase y).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩), card_erase_of_mem hx]
      omega)
  have wu : W ⊆ U := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have dis : Disjoint W (insert x L) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases mem_insert.mp hz' with e | h
    · exact (mem_erase.mp (mem_erase.mp (sub hz)).2).1 e
    · exact disjoint_left.mp ds h (wu hz)
  obtain ⟨F,h,n,old⟩ := middle la lb ba.symm xa xb nx dis
    (r := r) (by omega) (fun z hz => deg z (wu hz))
  have fresh : y ∉ W ∪ insert x L := by
    have yw : y ∉ W := fun e => (mem_erase.mp (sub e)).1 rfl
    simp [yw,xy.symm,ny]
  have small : F.image Piece.left ∪ S ⊆ L.erase a := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨old p hp,(h.good p hp).left⟩
    · exact mem_erase.mpr ⟨fun e => miss (e ▸ hz), (mem_filter.mp (sy hz)).1⟩
  have bound := card_le_card small
  rw [card_erase_of_mem la] at bound
  obtain ⟨F',h',_,_⟩ := h.extend (S := S) fresh old
    (fun z hz => (mem_filter.mp (sy hz)).2) (by omega)
  apply no
  apply h'.close cl
  rw [card_insert_of_notMem fresh, card_union_of_disjoint dis, card_insert_of_notMem nx]
  omega

end Insertion

/-- Lemma 2, including arbitrary collections of at least r high vertices.
Choosing an arbitrary r-subset at the last vertex handles excess degree. -/
theorem clique_insertion (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (ds : Disjoint L U) {r : ℕ} (hr : 2 ≤ r) (nl : L.card + r = 11)
    (nu : r ≤ U.card) (deg : ∀ x ∈ U, r ≤ (L.filter (G.Adj x)).card) :
    ∃ S ⊆ L, S.card = r ∧ ∀ x ∈ U, L.filter (G.Adj x) = S := by
  obtain ⟨x,hx,y,hy,xy⟩ := exists_two_distinct (hr.trans nu) (hr.trans nu)
  obtain ⟨S,sy,ns⟩ := exists_subset_card_eq (deg y hy)
  have force := @Insertion.force V G L U S r no cl ds hr nl nu deg
  refine ⟨S,sy.trans (filter_subset _ _),ns,?_⟩
  intro z hz
  by_cases zy : z = y
  · subst z
    exact force hy hx xy.symm (force hx hy xy sy ns).symm.subset ns
  exact force hz hy zy sy ns

/-- The one-edge case needs no degree-two count. -/
theorem clique10 (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (nl : L.card = 10) {x : V} (hx : x ∉ L) :
    (L.filter (G.Adj x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨la,xa⟩ := mem_filter.mp ha
  obtain ⟨lb,xb⟩ := mem_filter.mp hb
  by_contra ab
  obtain ⟨F,h,_,_⟩ := Insertion.firstStep la lb ab xa xb hx
  exact no (h.close cl (by rw [card_insert_of_notMem hx,nl]))

/-- For orders nine through six, discard all high vertices if fewer than r
exist. Otherwise their common r-set serves without any discard. -/
theorem trim (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (ds : Disjoint L U) {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 5)
    (nl : L.card + r = 11) :
    ∃ W ⊆ U, U.card ≤ W.card + (r-1) ∧ ∃ S ⊆ L, S.card = r ∧
      ∀ x ∈ W, (L.filter (G.Adj x)).card < r ∨ L.filter (G.Adj x) = S := by
  let H := U.filter fun x => r ≤ (L.filter (G.Adj x)).card
  have sub : H ⊆ U := filter_subset _ _
  by_cases many : r ≤ H.card
  · obtain ⟨S,sl,ns,same⟩ := clique_insertion no cl (ds.mono_right sub) hr nl many
      (fun _ hx => (mem_filter.mp hx).2)
    refine ⟨U,Subset.rfl,by omega,S,sl,ns,?_⟩
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn => same x (mem_filter.mpr ⟨hx,le_of_not_gt hn⟩)
  obtain ⟨S,sl,ns⟩ := exists_subset_card_eq (show r ≤ L.card by omega)
  refine ⟨U \ H,sdiff_subset,?_,S,sl,ns,?_⟩
  · rw [card_sdiff_of_subset sub]
    omega
  · intro x hx
    obtain ⟨hu,nh⟩ := mem_sdiff.mp hx
    exact .inl (lt_of_not_ge fun e => nh (mem_filter.mpr ⟨hu,e⟩))

/-- For a seven-clique, at most three exterior vertices can see five or more
members. This records the exceptional count with the original collection. -/
theorem clique7 (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (ds : Disjoint L U) (nl : L.card = 7) :
    (U.filter (fun x => 5 ≤ (L.filter (G.Adj x)).card)).card ≤ 3 := by
  let H := U.filter fun x => 5 ≤ (L.filter (G.Adj x)).card
  change H.card ≤ 3
  by_contra! big
  have sub : H ⊆ U := filter_subset _ _
  have deg : ∀ x ∈ H, 5 ≤ (L.filter (G.Adj x)).card := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨S,_,ns,same⟩ := clique_insertion no cl (ds.mono_right sub)
    (r := 4) (by decide) (by omega) big (fun x hx => le_trans (by decide) (deg x hx))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have bad := deg x hx
  rw [same x hx, ns] at bad
  omega

#print axioms clique_insertion
#print axioms clique10
#print axioms trim
#print axioms clique7

private lemma freshList (S : Finset V) (l : List V) (h : l.length < S.card) :
    ∃ x ∈ S, x ∉ l := by
  simpa using pickOutside (lt_of_le_of_lt (List.toFinset_card_le (l := l)) h)

/-- In a six-clique the common five-set and the remaining clique vertex
yield the cycle a,u,v,b,w,c,x,d,y,e,f whenever u and v are adjacent. -/
theorem clique6 (no : ¬ cycleGraph 11 ⊑ G) (cl : IsCliqueSet G L)
    (ds : Disjoint L U) (nl : L.card = 6) (nu : 5 ≤ U.card)
    (deg : ∀ x ∈ U, 5 ≤ (L.filter (G.Adj x)).card) :
    IsIndep G U ∧ ∃ S ⊆ L, S.card = 5 ∧ ∀ x ∈ U, L.filter (G.Adj x) = S := by
  obtain ⟨S,sl,ns,same⟩ := clique_insertion no cl ds (by decide) (by omega) nu deg
  have adj : ∀ x ∈ U, ∀ a ∈ S, G.Adj x a := by
    intro x hx a ha
    rw [← same x hx] at ha
    exact (mem_filter.mp ha).2
  refine ⟨?_,S,sl,ns,same⟩
  intro u hu v hv uv
  have une := uv.ne
  obtain ⟨w,hw,nw⟩ := freshList U [u,v] (by simp; omega)
  obtain ⟨x,hx,nx⟩ := freshList U [u,v,w] (by simp; omega)
  obtain ⟨y,hy,ny⟩ := freshList U [u,v,w,x] (by simp; omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,nb⟩ := freshList S [a] (by simp [ns])
  obtain ⟨c,hc,nc⟩ := freshList S [a,b] (by simp [ns])
  obtain ⟨d,hd,nd⟩ := freshList S [a,b,c] (by simp [ns])
  obtain ⟨e,he,ne⟩ := freshList S [a,b,c,d] (by simp [ns])
  obtain ⟨f,hf,nf⟩ := pickOutside (T := L) (F := S) (by omega)
  have ef : e ≠ f := fun eq => nf (eq ▸ he)
  have sep : ∀ p ∈ L, ∀ q ∈ U, p ≠ q := fun _ hp _ hq => apart ds hp hq
  let t : Insertion.Piece V := ⟨a,f,[a,u,v,b,w,c,x,d,y,e,f]⟩
  have g : Insertion.Good G L t := by
    refine ⟨sl ha,hf,rfl,rfl,?_,?_⟩
    · have la := sl ha
      have lb := sl hb
      have lc := sl hc
      have ld := sl hd
      have le' := sl he
      simp only [t, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or] at *
      grind (splits := 80)
    · simp only [t, List.isChain_cons_cons]
      exact ⟨(adj u hu a ha).symm, uv, adj v hv b hb, (adj w hw b hb).symm,
        adj w hw c hc, (adj x hx c hc).symm, adj x hx d hd, (adj y hy d hd).symm,
        adj y hy e he, cl e (sl he) f hf ef, List.isChain_singleton _⟩
  exact no (g.close cl rfl)

#print axioms clique6
end C11StrongBridge
