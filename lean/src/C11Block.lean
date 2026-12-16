import C11Blue
import C11Insert

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

section Deficits
variable {V : Type} {R B G : SimpleGraph V} {A Q U Y C D : Finset V} {m : ℕ}

/-- The disjoint regions and paths used in deficit extension. -/
structure Block (R B G : SimpleGraph V) (m : ℕ) (A U Q Y : Finset V) : Prop where
  c : Colors R B G m
  paths : Robust R A U
  dq : Disjoint (A ∪ U) Q
  dy : Disjoint (A ∪ U) Y
  qy : Disjoint Q Y
  iq : IsIndep R Q
  cq : IsCliqueSet G Q
  blue : IsIndep B (Q ∪ Y)

lemma Block.limit (b : Block R B G m A U Q Y) {T : Finset V} (sub : T ⊆ Y)
    (deg : ∀ y ∈ T, m - U.card + 2 ≤ (Q.filter (R.Adj y)).card) : T.card ≤ m - U.card := by
  have size := b.c.maxR U b.paths.indep
  exact (deficit_extension b.c.noR b.c.maxR b.paths.indep b.iq (by omega : U.card + (m - U.card) = m)
    b.dq (b.dy.mono_right sub) (b.qy.mono_right sub) b.paths.six b.paths.eight deg).2


/-- The ordinary counts from the green 9-, 8- and 7-cliques. -/
lemma Block.insertion (b : Block R B G m A U Q Y) (r : ℕ)
    (lo : 2 ≤ r) (hi : r ≤ 4) (nr : Q.card + r = 11)
    (enough : m - U.card + 2 + r ≤ Q.card)
    (many : m - U.card + (r - 1) < Y.card) : False := by
  obtain ⟨T,sub,n,E,_,ne,h⟩ := trim b.c.noG b.cq b.qy lo (by omega) nr
  have lim := b.limit sub (by
    intro y hy
    have := b.c.count_two b.qy b.blue y (sub hy)
    rcases h y hy with k | k
    · omega
    · rw [k] at this
      omega)
  omega

private lemma clique_meets_indep (cl : IsCliqueSet G Q) (ind : IsIndep G C) :
    (Q ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx',hx''⟩ := mem_inter.mp hx
  obtain ⟨hy',hy''⟩ := mem_inter.mp hy
  exact by_contra fun ne => ind x hx'' y hy'' (cl x hx' y hy' ne)


/-- Removing s handles all orientations simultaneously. If Q and s are
both in C, then D \ {s} is all of D and no vertex is lost. -/
lemma Block.opposite (b : Block R B G m A U Q Y)
    (ds : Disjoint C D) (all' : C ∪ D = Q ∪ Y) (nc : C.card ≤ 10)
    (s : V) (sub : Q \ {s} ⊆ C)
    (star : ∀ a ∈ C, ∀ x ∈ D, G.Adj a x → a = s ∨ x = s) :
    ∃ T ⊆ Y, Q.card + Y.card ≤ T.card + 11 ∧
      ∀ x ∈ T, Q.card - 1 ≤ (Q.filter (R.Adj x)).card := by
  have td : D \ {s} ⊆ Y := by
    intro x hx
    obtain ⟨hd,ne⟩ := mem_sdiff.mp hx
    have hm : x ∈ Q ∪ Y := by rw [← all']; exact mem_union_right _ hd
    exact (mem_union.mp hm).resolve_left fun hq =>
      disjoint_left.mp ds (sub (mem_sdiff.mpr ⟨hq,ne⟩)) hd
  refine ⟨D \ {s},td,?_,?_⟩
  · have n := le_card_sdiff ({s} : Finset V) D
    rw [card_singleton] at n
    have tot := congrArg Finset.card all'
    rw [card_union_of_disjoint ds,card_union_of_disjoint b.qy] at tot
    omega
  · intro x hx
    obtain ⟨hd,ne⟩ := mem_sdiff.mp hx
    have n := le_card_sdiff ({s} : Finset V) Q
    rw [card_singleton] at n
    refine le_trans (show Q.card - 1 ≤ (Q \ {s}).card by omega) (card_le_card ?_)
    intro q hq
    have qa := sub hq
    have qq := (mem_sdiff.mp hq).1
    refine mem_filter.mpr ⟨qq,b.c.red (apart ds.symm hd qa)
      (b.blue x (mem_union_right _ (td hx)) q (mem_union_left _ qq)) ?_⟩
    intro e
    rcases star q qa x hd e.symm with h | h
    · exact (mem_sdiff.mp hq).2 (mem_singleton.mpr h)
    · exact ne (mem_singleton.mpr h)

/-- At order at least 16 use stability a second time. Deleting the
center puts the rest of the green clique wholly on one side. -/
lemma Block.secondary (b : Block R B G m A U Q Y)
    (nq : 6 ≤ Q.card) (big : 16 ≤ Q.card + Y.card) :
    ∃ T ⊆ Y, Q.card + Y.card ≤ T.card + 11 ∧
      ∀ x ∈ T, Q.card - 1 ≤ (Q.filter (R.Adj x)).card := by
  have size : 16 ≤ (Q ∪ Y).card := by rwa [card_union_of_disjoint b.qy]
  obtain ⟨C,D,ds,all',le,lt,lay⟩ := stability_on b.c.stab size b.c.noR b.c.noG
    (fun x hx y hy ne => (b.c.cover x y ne).imp_right
      (fun h => h.resolve_left (b.blue x hx y hy))) b.c.rg
  rw [← all',card_union_of_disjoint ds] at size
  have cover : Q ⊆ C ∪ D := by rw [all']; exact subset_union_left
  rcases lay with lay | lay
  · obtain ⟨s,_,star⟩ := lay.star
    by_cases sub : Q \ {s} ⊆ C
    · exact b.opposite ds all' lt s sub star
    have sub' : Q \ {s} ⊆ D := by
      obtain ⟨a,ha,hac⟩ := not_subset.mp sub
      have hd := (mem_union.mp (cover (mem_sdiff.mp ha).1)).resolve_left hac
      intro x hx
      refine (mem_union.mp (cover (mem_sdiff.mp hx).1)).resolve_left ?_
      intro hxc
      have e := b.cq x (mem_sdiff.mp hx).1 a (mem_sdiff.mp ha).1 (apart ds hxc hd)
      rcases star x hxc a hd e with h | h
      · exact (mem_sdiff.mp hx).2 (mem_singleton.mpr h)
      · exact (mem_sdiff.mp ha).2 (mem_singleton.mpr h)
    exact b.opposite ds.symm (by rw [union_comm,all']) (by omega) s sub'
      (fun x hx y hy e => (star y hy x hx e.symm).symm)
  · have sub : Q ⊆ Q ∩ C ∪ Q ∩ D := by
      intro x hx
      rcases mem_union.mp (cover hx) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := clique_meets_indep b.cq lay.ip
    have := clique_meets_indep b.cq lay.iq
    omega


lemma Block.large (b : Block R B G m A U Q Y) (nq : 6 ≤ Q.card)
    (big : 16 ≤ Q.card + Y.card) (enough : m - U.card + 3 ≤ Q.card)
    (many : m - U.card + 11 < Q.card + Y.card) : False := by
  obtain ⟨T,sub,nt,deg⟩ := b.secondary nq big
  have := b.limit sub (fun x hx => le_trans (by omega) (deg x hx))
  omega

lemma Block.full (b : Block R B G m A U Q Y) (sat : U.card = m)
    {L : Finset V} (out : Disjoint L (A ∪ U)) (nl : L.card = 10) (cl : IsCliqueSet R L) :
    False := by
  have touch (a) (ha : a ∈ L) : ∃ u ∈ U, R.Adj a u := by
    by_contra! h
    have sing : IsIndep R {a} := by
      intro x hx y hy
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
      exact R.loopless.irrefl _
    have ind := indep_union sing b.paths.indep (by
      intro x hx
      rw [mem_singleton.mp hx]
      exact h)
    have lim := b.c.maxR _ ind
    have na := disjoint_left.mp (disjoint_union_right.mp out).2 ha
    rw [singleton_union,card_insert_of_notMem na] at lim
    omega
  obtain ⟨a,ha,z,hz,az⟩ := one_lt_card.mp (show 1 < L.card by omega)
  obtain ⟨u,hu,au⟩ := touch a ha
  obtain ⟨v,hv,zv⟩ := touch z hz
  have ne : u ≠ v := by
    intro e
    subst v
    have nu := disjoint_left.mp (disjoint_union_right.mp out).2.symm hu
    have lim := clique10 b.c.noR cl nl nu
    exact az (card_le_one.mp lim a (mem_filter.mpr ⟨ha,au.symm⟩)
      z (mem_filter.mpr ⟨hz,zv.symm⟩))
  exact b.c.noR (cycle11_of_ext2_path8 (b.paths.eight u hu v hv ne)
    (disjoint_left.mp out hz) (disjoint_left.mp out ha) zv.symm (cl a ha z hz az).symm au)

lemma Block.six (b : Block R B G m A U Q Y) (nq : Q.card = 6)
    (ny : Y.card = 9) (sat : U.card = m) : False := by
  have green (y) (hy : y ∈ Y) : 5 ≤ (Q.filter (G.Adj y)).card := by
    have := b.c.count_two b.qy b.blue y hy
    by_contra! k
    have lim := b.limit (show ({y} : Finset V) ⊆ Y from singleton_subset_iff.mpr hy) (by
      intro x hx
      rw [mem_singleton.mp hx]
      omega)
    rw [card_singleton] at lim
    omega
  obtain ⟨ig,E,_,ne,common'⟩ := clique6 b.c.noG b.cq b.qy nq (by omega) green
  obtain ⟨q,hq,qe⟩ := pickOutside (F := E) (T := Q) (by omega)
  have cl : IsCliqueSet R Y := by
    intro x hx y hy ne
    exact b.c.red ne (b.blue x (mem_union_right _ hx) y (mem_union_right _ hy)) (ig x hx y hy)
  have outside : Disjoint (insert q Y) (A ∪ U) := by
    refine disjoint_left.mpr ?_
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact disjoint_left.mp b.dq.symm hq
    · exact disjoint_left.mp b.dy.symm hx
  refine b.full sat outside (by rw [card_insert_of_notMem (disjoint_left.mp b.qy hq),ny])
    (clique_insert cl ?_)
  intro y hy
  refine b.c.red (apart b.qy.symm hy hq)
    (b.blue y (mem_union_right _ hy) q (mem_union_left _ hq)) ?_
  intro e
  exact qe (by rw [← common' y hy]; exact mem_filter.mpr ⟨hq,e⟩)

end Deficits


section Cases
variable {V : Type} {R B G : SimpleGraph V} {P Q A J U W X Y : Finset V} {m : ℕ}

lemma Frame.block (f : Frame R B G m P Q J) (ap : A ⊆ P) (yj : Y ⊆ J)
    (sub : U ⊆ J \ Y) (paths : Robust R A U) (blue : IsIndep B (Q ∪ Y)) :
    Block R B G m A U Q Y := by
  have uj : U ⊆ J := sub.trans sdiff_subset
  exact ⟨f.c,paths,disjoint_union_left.mpr ⟨f.pq.mono_left ap,f.qj.symm.mono_left uj⟩,
    disjoint_union_left.mpr ⟨f.pj.mono ap yj,(diff_disjoint J Y).mono_left sub⟩,
    f.qj.mono_right yj,f.redQ,f.lay.cq,blue⟩

end Cases

#print axioms Block.limit
#print axioms Block.insertion
#print axioms Block.opposite
#print axioms Block.secondary
#print axioms Block.large
#print axioms Block.full
#print axioms Block.six

end C11StrongBridge
