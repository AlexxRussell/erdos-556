import C11Anchors

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

variable {V : Type} {R B G : SimpleGraph V} {P Q A J U W X Y : Finset V} {m : ℕ}

private lemma inter_bound {X Y : Finset V} (hx : X ⊆ A) (hy : Y ⊆ A) :
    X.card + Y.card ≤ A.card + (X ∩ Y).card := by
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter X Y
  omega

private lemma common_bound (R : SimpleGraph V) (A : Finset V) (x y : V) :
    (A.filter (R.Adj x)).card + (A.filter (R.Adj y)).card ≤
      A.card + (common R A x y).card :=
  inter_bound (filter_subset _ _) (filter_subset _ _)


/-- Join at w, taking the helper on the four-edge side outside the entire
six-edge path. Its seven vertices and x exclude at most eight choices. -/
lemma join_indep (no : ¬ cycleGraph 11 ⊑ R)
    (ds : Disjoint A Q) (dj : Disjoint (A ∪ Q) J) (uj : U ⊆ J) (wj : W ⊆ J)
    (r : Robust R A U) (t : Robust R Q W) (large : J.card < U.card + W.card)
    (nu : 9 ≤ U.card) (na : 9 ≤ A.card)
    (dense : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) :
    IsIndep R (U ∪ W) := by
  have := inter_bound uj wj
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (U ∩ W).card by omega)
  obtain ⟨wu,ww⟩ := mem_inter.mp hw
  refine indep_union r.indep t.indep ?_
  intro x hx y hy e
  by_cases xw : x ∈ W
  · exact t.indep x xw y hy e
  by_cases wy : w = y
  · subst y
    exact r.indep x hx w wu e
  obtain ⟨f,hi,hm,h0,h6,adj⟩ := t.six w ww y hy wy
  let S := univ.image f
  have inside : S ⊆ Q ∪ W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hm i
  have path : HasSimplePathIn R S 6 w y :=
    ⟨f,hi,fun i => mem_image_of_mem f (mem_univ i),h0,h6,adj⟩
  have n : S.card ≤ 7 := by
    exact card_image_le.trans (by simp)
  obtain ⟨h,hh,fresh⟩ := pickOutside (T := U) (F := insert x S) (by
    have := card_insert_le x S
    omega)
  have hx' : h ≠ x := fun he => fresh (mem_insert.mpr (.inl he))
  have hs : h ∉ S := fun he => fresh (mem_insert_of_mem he)
  obtain ⟨aj,qj⟩ := disjoint_union_left.mp dj
  have xs : x ∉ S := fun he =>
    (mem_union.mp (inside he)).elim (disjoint_left.mp qj.symm (uj hx)) xw
  have das := (disjoint_union_right.mpr ⟨ds,aj.mono_right wj⟩).mono_right inside
  have many (u) (hu : u ∈ U) (v) (hv : v ∈ U) : 2 ≤ (common R A u v).card := by
    have := common_bound R A u v
    have := dense u hu
    have := dense v hv
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := exists_two_distinct (many x hx h hh) (many h hh w wu)
  obtain ⟨am,xa⟩ := mem_filter.mp (mem_inter.mp ha).1
  have ah := (mem_filter.mp (mem_inter.mp ha).2).2.symm
  obtain ⟨bm,hb'⟩ := mem_filter.mp (mem_inter.mp hb).1
  have bw := (mem_filter.mp (mem_inter.mp hb).2).2.symm
  have nd : [x,a,h,b].Nodup := by
    simp [xa.ne,hx'.symm,apart aj.symm (uj hx) bm,ah.ne,ab,hb'.ne]
  exact no (cycle11_of_ext4_path6 path xs (disjoint_left.mp das am) hs
    (disjoint_left.mp das bm) nd e.symm xa ah hb' bw)

lemma Frame.join (f : Frame R B G m P Q J) (ap : A ⊆ P)
    (yj : Y ⊆ J) (ds : Disjoint X Y)
    (r : Robust R A (J \ Y)) (ws : W ⊆ J \ X) (t : Robust R Q W)
    (e : ℕ) (loss : (J \ X).card ≤ W.card + e) (big : m + e < J.card)
    (overlap : J.card < (J \ Y).card + W.card) (nu : 9 ≤ (J \ Y).card) (na : 9 ≤ A.card)
    (dense : ∀ x ∈ J \ Y, A.card ≤ (A.filter (R.Adj x)).card + 2) : False := by
  have dj := disjoint_union_left.mpr ⟨f.pj.mono_left ap,f.qj⟩
  have ind := join_indep f.c.noR (f.pq.mono_left ap) dj sdiff_subset
    (ws.trans sdiff_subset) r t overlap nu na dense
  have bound := f.c.maxR _ ind
  have sub : Y ⊆ J \ X := fun _ h => mem_sdiff.mpr ⟨yj h,disjoint_left.mp ds.symm h⟩
  have gap := inter_bound sub ws
  have d := (diff_disjoint J Y).mono_right (show Y ∩ W ⊆ Y from inter_subset_left)
  have low := card_le_card (union_subset_union (Subset.rfl : J \ Y ⊆ J \ Y)
    (show Y ∩ W ⊆ W from inter_subset_right))
  rw [card_union_of_disjoint d] at low
  have := card_sdiff_add_card_eq_card yj
  omega

lemma Frame.ten_neighbor (f : Frame R B G m P Q J) (nq : Q.card = 10)
    (s) (hs : s ∈ P) : ∃ q ∈ Q, B.Adj s q := by
  have k := clique10 f.c.noG f.lay.cq nq (disjoint_left.mp f.pq hs)
  obtain ⟨q,hq,h⟩ := pickOutside (T := Q) (F := Q.filter (G.Adj s)) (by omega)
  exact ⟨q,hq,(f.cross s hs q hq).resolve_right fun e => h (mem_filter.mpr ⟨hq,e⟩)⟩

lemma Frame.cut (f : Frame R B G m P Q J) (np : P.card = 10) :
    ∃ A ⊆ P, A.card = 9 ∧ ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q := by
  obtain ⟨s,hs,h⟩ := f.clean
  have good : ∃ p ∈ P, ∀ a ∈ P, ∀ q ∈ Q, a ≠ p → B.Adj a q := by
    rcases mem_union.mp hs with hp | hq
    · exact ⟨s,hp,fun a ha q hb ne => h a ha q hb ne (apart f.pq.symm hb hp)⟩
    have k := clique10 f.c.noG f.lay.cp np (disjoint_left.mp f.pq.symm hq)
    by_cases has : ∃ p ∈ P, G.Adj s p
    · obtain ⟨p,hp,e⟩ := has
      refine ⟨p,hp,?_⟩
      intro a ha q hb ne
      by_cases eq : q = s
      · subst q
        exact (f.cross a ha s hq).resolve_right fun g => ne
          (card_le_one.mp k a (mem_filter.mpr ⟨ha,g.symm⟩) p (mem_filter.mpr ⟨hp,e⟩))
      exact h a ha q hb (apart f.pq ha hq) eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    refine ⟨p,hp,?_⟩
    intro a ha q hb _
    by_cases eq : q = s
    · subst q
      exact (f.cross a ha s hq).resolve_right fun g => has ⟨a,ha,g.symm⟩
    exact h a ha q hb (apart f.pq ha hq) eq
  obtain ⟨p,hp,hb⟩ := good
  exact ⟨P.erase p,erase_subset _ _,by rw [card_erase_of_mem hp,np],
    fun a ha q hq => hb a (mem_erase.mp ha).2 q hq (mem_erase.mp ha).1⟩


/-- The ten-vertex anchors give common red neighborhoods of size at
least six, by the dense bound on each side. -/
lemma case_10_10 (f : Frame R B G m P Q J) (np : P.card = 10) (nq : Q.card = 10) : False := by
  obtain ⟨s,_,core⟩ := f.clean
  have live : Live B P Q s :=
    ⟨core,f.ten_neighbor nq s,fun hs => by
      obtain ⟨p,hp,e⟩ := f.flip.ten_neighbor np s hs
      exact ⟨p,hp,e.symm⟩⟩
  have np' : 6 ≤ P.card := by omega
  have nq' : 6 ≤ Q.card := by omega
  have iy := f.heavy_indep Subset.rfl np' nq' live
  have ix := f.flip.heavy_indep Subset.rfl nq' np' live.flip
  have yj := heavy_sub B P J
  have xj := heavy_sub B Q J
  have sep := live.separate f.c.noB f.pq f.pj f.qj np' nq'
  have := f.bound yj iy
  have := f.flip.bound xj ix
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := card_sdiff_add_card_eq_card xj
  have r := f.c.robustTen f.pj np f.lay.cp Subset.rfl (by omega) (by omega)
  have t := f.c.robustTen f.qj nq f.lay.cq Subset.rfl (by omega) (by omega)
  exact f.join Subset.rfl yj sep r Subset.rfl t 0 (by omega) (by omega)
    (by omega) (by omega) (by omega) (f.c.denseTen f.pj np f.lay.cp Subset.rfl)

/-- The bound on X uses the nine-vertex anchor A. The possible loss of
one vertex on the Q side still leaves a common vertex in J. -/
lemma case_10_9 (f : Frame R B G m P Q J) (np : P.card = 10) (nq : Q.card = 9) : False := by
  obtain ⟨A,ap,na,full⟩ := f.cut np
  have na' : 6 ≤ A.card := by omega
  have nq' : 6 ≤ Q.card := by omega
  obtain ⟨s,live⟩ := Live.complete na' nq' full
  have aq := f.pq.mono_left ap
  have aj := f.pj.mono_left ap
  have iy := f.heavy_indep ap na' nq' live
  have ix := star_extension f.c.noB aq.symm f.qj aj nq' na' (f.lay.ip.mono ap)
    s live.flip.core live.flip.left live.flip.right
  have yj := heavy_sub B A J
  have xj := heavy_sub B Q J
  have sep := live.separate f.c.noB aq aj f.qj na' nq'
  have := f.size
  have := f.total
  have := f.bound yj iy
  have xb := f.c.maxB _ ix
  rw [card_union_of_disjoint (aj.mono_right xj)] at xb
  have nx : (heavy B Q J).card ≤ 10 := by omega
  have := card_sdiff_add_card_eq_card yj
  have := card_sdiff_add_card_eq_card xj
  have r := f.c.robustTen f.pj np f.lay.cp ap (by omega) (by omega)
  obtain ⟨W,sub,loss,t⟩ := f.c.robustNine f.qj nq f.lay.cq Subset.rfl (.inr nq) (by omega)
  exact f.join ap yj sep r sub t 1 loss (by omega) (by omega) (by omega) (by omega)
    (f.c.denseTen f.pj np f.lay.cp ap)

#print axioms join_indep
#print axioms Frame.join
#print axioms Frame.cut
#print axioms case_10_10
#print axioms case_10_9

end C11StrongBridge
