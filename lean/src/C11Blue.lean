import C11Deficit
import C11PathsBasic
import C11Frame

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V} {m : ℕ}

private lemma in_common {x y a : V} (ha : a ∈ A) (h : R.Adj x a) (k : R.Adj y a) :
    a ∈ common R A x y :=
  mem_inter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,mem_filter.mpr ⟨ha,k⟩⟩


lemma chooseThree {D : Finset V} (hd : 3 ≤ D.card) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨z,hz,zx,zy⟩ := pickTwo hd x y
  exact ⟨x,hx,y,hy,z,hz,xy,zx.symm,zy.symm⟩

/-- The first endpoint need only see a single vertex on the opposite side. -/
lemma blue8 {D : Finset V} {x y : V}
    (ds : Disjoint P D) (ap : A ⊆ P) (na : 5 ≤ A.card) (nd : 4 ≤ D.card)
    (full : ∀ p ∈ A, ∀ q ∈ D, R.Adj p q)
    (hx : x ∈ P) (hy : y ∈ A) (ne : x ≠ y) (e : ∃ q ∈ D, R.Adj x q) :
    HasSimplePathIn R (D ∪ P) 8 x y := by
  obtain ⟨a,ha,xa⟩ := e
  obtain ⟨b,hb,ba⟩ := pickOne (T := D) (by omega) a
  obtain ⟨c,hc,ca,cb⟩ := pickTwo (T := D) (by omega) a b
  obtain ⟨d,hd,da,db,dc⟩ := pickOutsideThree nd a b c
  have := le_card_sdiff ({x,y} : Finset V) A
  have := card_insert_le x ({y} : Finset V)
  rw [card_singleton] at this
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := chooseThree (show 3 ≤ (A \ {x,y}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hu hv hw
  exact alt8 ds.symm hx (ap hu.1) (ap hv.1) (ap hw.1) (ap hy)
    (by simp [ne,Ne.symm hu.2.1,Ne.symm hv.2.1,Ne.symm hw.2.1,uv,uw,vw,hu.2.2,hv.2.2,hw.2.2])
    (in_common ha xa (full u hu.1 a ha))
    (in_common hb (full u hu.1 b hb) (full v hv.1 b hb))
    (in_common hc (full v hv.1 c hc) (full w hw.1 c hc))
    (in_common hd (full w hw.1 d hd) (full y hy d hd))
    (by simp [ba.symm,ca.symm,cb.symm,da.symm,db.symm,dc.symm])

lemma blue9 {x y : V} (ds : Disjoint P Q) (np : 5 ≤ P.card) (nq : 5 ≤ Q.card)
    (full : ∀ p ∈ P, ∀ q ∈ Q, R.Adj p q) (hx : x ∈ P) (hy : y ∈ Q) :
    HasSimplePathIn R (P ∪ Q) 9 x y := by
  obtain ⟨z,hz,zy⟩ := pickOne (T := Q) (by omega) y
  have n : 4 ≤ (P.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (P.erase x).card by omega)
  have path := blue8 (ds.symm.mono_right (erase_subset x P)) (Subset.rfl : Q ⊆ Q) nq n
    (fun q hq p hp => (full p (mem_erase.mp hp).2 q hq).symm) hz hy zy
    ⟨a,ha,(full a (mem_erase.mp ha).2 z hz).symm⟩
  have out : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp ds hx]
  have p := path.prepend out (full x hx z hz)
  rwa [← insert_union, insert_erase hx] at p

lemma not_both (no : ¬ cycleGraph 11 ⊑ R) (ds : Disjoint P Q)
    (np : 5 ≤ P.card) (nq : 5 ≤ Q.card) (full : ∀ p ∈ P, ∀ q ∈ Q, R.Adj p q)
    (x : V) (xp : x ∉ P) (xq : x ∉ Q) :
    ¬ ((∃ p ∈ P, R.Adj x p) ∧ (∃ q ∈ Q, R.Adj x q)) := by
  rintro ⟨⟨a,ha,xa⟩,b,hb,xb⟩
  exact no (cycle11_of_ext1_path9 (blue9 ds np nq full ha hb) (by simp [xp,xq]) xb.symm xa)

noncomputable def heavy (B : SimpleGraph V) (P J : Finset V) :=
  J.filter (fun x => 2 ≤ (P.filter (B.Adj x)).card)

lemma heavy_sub (B : SimpleGraph V) (P J : Finset V) : heavy B P J ⊆ J :=
  filter_subset _ _

lemma light {x : V} (h : x ∈ Y \ heavy R A Y) : (A.filter (R.Adj x)).card ≤ 1 := by
  simp only [heavy,mem_sdiff,mem_filter] at h
  by_contra! big
  exact h.2 ⟨h.1,big⟩


/-- A star on either side. When the center lies in Q its surviving neighbor
must belong to the actual anchor A. Both complete parts have order at least five. -/
lemma star_extension (no : ¬ cycleGraph 11 ⊑ R)
    (ds : Disjoint A Q) (da : Disjoint A Y) (dq : Disjoint Q Y)
    (na : 6 ≤ A.card) (nq : 6 ≤ Q.card) (iq : IsIndep R Q)
    (s : V) (star : ∀ a ∈ A, ∀ q ∈ Q, a ≠ s → q ≠ s → R.Adj a q)
    (ea : s ∈ A → ∃ q ∈ Q, R.Adj s q) (eq : s ∈ Q → ∃ a ∈ A, R.Adj a s) :
    IsIndep R (Q ∪ heavy R A Y) := by
  let P := A \ {s}
  let D := Q \ {s}
  have pa : P ⊆ A := sdiff_subset
  have dQ : D ⊆ Q := sdiff_subset
  have np : 5 ≤ P.card := by
    have := le_card_sdiff ({s} : Finset V) A
    rw [card_singleton] at this
    unfold P
    omega
  have nd : 5 ≤ D.card := by
    have := le_card_sdiff ({s} : Finset V) Q
    rw [card_singleton] at this
    unfold D
    omega
  have full (a) (ha : a ∈ P) (q) (hq : q ∈ D) : R.Adj a q :=
    star a (pa ha) q (dQ hq) (by simpa [P] using (mem_sdiff.mp ha).2)
      (by simpa [D] using (mem_sdiff.mp hq).2)
  have neighbor (a) (ha : a ∈ A) : ∃ q ∈ D, R.Adj a q := by
    by_cases h : a = s
    · subst a
      obtain ⟨q,hq,e⟩ := ea ha
      exact ⟨q,mem_sdiff.mpr ⟨hq,by simpa using (apart ds.symm hq ha)⟩,e⟩
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < D.card by omega)
    exact ⟨q,hq,full a (by simp [P,ha,h]) q hq⟩
  have pick (x) (hx : x ∈ heavy R A Y) (a : V) : ∃ b ∈ A, b ≠ a ∧ R.Adj x b := by
    obtain ⟨b,hb,ne⟩ := pickOne (mem_filter.mp hx).2 a
    exact ⟨b,(mem_filter.mp hb).1,ne,(mem_filter.mp hb).2⟩
  have out (x) (hx : x ∈ heavy R A Y) : x ∉ D ∪ A := by
    have hy := heavy_sub R A Y hx
    exact fun h => (mem_union.mp h).elim (fun hd => disjoint_left.mp dq (dQ hd) hy)
      (fun ha => disjoint_left.mp da ha hy)
  refine indep_union iq ?_ ?_
  · intro x hx y hy e
    obtain ⟨b,hb,bs,yb⟩ := pick y hy s
    obtain ⟨a,ha,ab,xa⟩ := pick x hx b
    have path := blue8 (ds.mono_right dQ) pa (by omega) (by omega) full ha
      (show b ∈ P by simp [P,hb,bs]) ab (neighbor a ha)
    exact no (cycle11_of_ext2_path8 path (out y hy) (out x hx) yb.symm e.symm xa)
  · intro q hq y hy e
    by_cases hs : s ∈ Q
    · have allB (a) (ha : a ∈ A) (r) (hr : r ∈ D) : R.Adj a r :=
        star a ha r (dQ hr) (apart ds ha hs) (by simpa using (mem_sdiff.mp hr).2)
      have ex : ∃ b ∈ A, R.Adj b q := by
        by_cases h : q = s
        · subst q
          exact eq hs
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨b,hb,allB b hb q (by simp [D,hq,h])⟩
      obtain ⟨b,hb,bq⟩ := ex
      obtain ⟨a,ha,ab,ya⟩ := pick y hy b
      let T := D \ {q}
      have nt : 4 ≤ T.card := by
        have := le_card_sdiff ({q} : Finset V) D
        rw [card_singleton] at this
        unfold T
        omega
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < T.card by omega)
      have path := blue8 (ds.mono_right (show T ⊆ Q from sdiff_subset.trans dQ))
        (Subset.rfl : A ⊆ A) (by omega) nt
        (fun a ha r hr => allB a ha r (mem_sdiff.mp hr).1) ha hb ab
        ⟨r,hr,allB a ha r (mem_sdiff.mp hr).1⟩
      have oq : q ∉ T ∪ A := by simp [T,disjoint_left.mp ds.symm hq]
      have oy : y ∉ T ∪ A := fun h => out y hy (union_subset_union sdiff_subset Subset.rfl h)
      exact no (cycle11_of_ext2_path8 path oq oy bq e ya)
    · have full' (a) (ha : a ∈ P) (r) (hr : r ∈ Q) : R.Adj a r :=
        full a ha r (mem_sdiff.mpr ⟨hr,by simp; exact fun h => hs (h ▸ hr)⟩)
      have both := not_both no (ds.mono_left pa) np (by omega) full'
      obtain ⟨a,ha,ne,ya⟩ := pick y hy s
      have hy' := heavy_sub R A Y hy
      exact both y (fun h => disjoint_left.mp da (pa h) hy') (disjoint_left.mp dq.symm hy')
        ⟨⟨a,by simp [P,ha,ne],ya⟩,q,hq,e.symm⟩

/-- A live star allows the independence and separation conclusions in both orientations. -/
structure Live (B : SimpleGraph V) (P Q : Finset V) (s : V) : Prop where
  core : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q
  left : s ∈ P → ∃ q ∈ Q, B.Adj s q
  right : s ∈ Q → ∃ p ∈ P, B.Adj p s

lemma Live.flip {s : V} (l : Live B P Q s) : Live B Q P s :=
  ⟨fun q hq p hp a b => (l.core p hp q hq b a).symm,
   fun h => by obtain ⟨p,hp,e⟩ := l.right h; exact ⟨p,hp,e.symm⟩,
   fun h => by obtain ⟨q,hq,e⟩ := l.left h; exact ⟨q,hq,e.symm⟩⟩

lemma Live.complete (na : 6 ≤ A.card) (nq : 6 ≤ Q.card)
    (full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q) : ∃ s, Live B A Q s := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Q.card by omega)
  exact ⟨a,fun p hp r hr _ _ => full p hp r hr,fun _ => ⟨q,hq,full a ha q hq⟩,
    fun h => ⟨a,ha,full a ha a h⟩⟩

lemma Live.separate {s : V} (l : Live B A Q s) (no : ¬ cycleGraph 11 ⊑ B)
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : 6 ≤ A.card) (nq : 6 ≤ Q.card) :
    Disjoint (heavy B Q J) (heavy B A J) := by
  refine disjoint_left.mpr ?_
  intro x hq ha
  obtain ⟨a,ha',as'⟩ := pickOne (mem_filter.mp ha).2 s
  obtain ⟨q,hq',qs⟩ := pickOne (mem_filter.mp hq).2 s
  have hj := (mem_filter.mp ha).1
  exact not_both no (ds.mono (erase_subset s A) (erase_subset s Q))
    (le_trans (by omega : 5 ≤ A.card - 1) pred_card_le_card_erase)
    (le_trans (by omega : 5 ≤ Q.card - 1) pred_card_le_card_erase)
    (fun p hp r hr => l.core p (mem_erase.mp hp).2 r (mem_erase.mp hr).2
      (mem_erase.mp hp).1 (mem_erase.mp hr).1)
    x (fun h => disjoint_left.mp da (mem_erase.mp h).2 hj)
      (fun h => disjoint_left.mp dq (mem_erase.mp h).2 hj)
      ⟨⟨a,mem_erase.mpr ⟨as',(mem_filter.mp ha').1⟩,(mem_filter.mp ha').2⟩,
       q,mem_erase.mpr ⟨qs,(mem_filter.mp hq').1⟩,(mem_filter.mp hq').2⟩

lemma Frame.heavy_indep (f : Frame R B G m P Q J) (ap : A ⊆ P)
    (na : 6 ≤ A.card) (nq : 6 ≤ Q.card) {s : V} (l : Live B A Q s) :
    IsIndep B (Q ∪ heavy B A J) :=
  star_extension f.c.noB (f.pq.mono_left ap) (f.pj.mono_left ap) f.qj na nq
    f.lay.iq s l.core l.left l.right

lemma Frame.bound (f : Frame R B G m P Q J) (sub : Y ⊆ J)
    (ind : IsIndep B (Q ∪ Y)) : Y.card ≤ P.card := by
  have k := f.c.maxB _ ind
  rw [card_union_of_disjoint (f.qj.mono_right sub)] at k
  have := f.size
  omega

lemma clique_insert {q : V} (cl : IsCliqueSet R Y) (h : ∀ y ∈ Y, R.Adj y q) :
    IsCliqueSet R (insert q Y) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (ne rfl).elim
  · exact (h y hy').symm
  · exact h x hx'
  · exact cl x hx' y hy' ne

lemma Frame.move (f : Frame R B G m P Q J) {s : V} (hs : s ∈ Q)
    (full : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (none : ¬ ∃ p ∈ P, B.Adj p s) :
    Frame R B G m (insert s P) (Q.erase s) J := by
  have sp := disjoint_left.mp f.pq.symm hs
  have sj := disjoint_left.mp f.qj hs
  have g : IsCliqueSet G (insert s P) :=
    clique_insert f.lay.cp fun p hp => (f.cross p hp s hs).resolve_left fun b => none ⟨p,hp,b⟩
  have i : IsIndep B (insert s P) := fun x hx y hy e =>
    f.c.bg x y ⟨e,g x hx y hy e.ne⟩
  have eq : insert s P ∪ Q.erase s = P ∪ Q := by
    ext x
    simp only [mem_union,mem_insert,mem_erase]
    grind
  have ds : Disjoint (insert s P) (Q.erase s) := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    exact (mem_insert.mp hx).elim (mem_erase.mp hq).1
      (fun hp => disjoint_left.mp f.pq hp (mem_erase.mp hq).2)
  have dj : Disjoint (insert s P) J := by
    refine disjoint_left.mpr ?_
    intro x hx hj
    exact (mem_insert.mp hx).elim (fun e => sj (e ▸ hj)) (fun hp => disjoint_left.mp f.pj hp hj)
  have size : (insert s P).card + (Q.erase s).card = m := by
    rw [← card_union_of_disjoint ds,eq,card_union_of_disjoint f.pq,f.size]
  refine ⟨f.c,ds,dj,f.qj.mono_left (erase_subset _ _),size,f.total,by rw [eq]; exact f.red,
    i,f.lay.iq.mono (erase_subset _ _),g,f.lay.cq.mono (erase_subset _ _),
    s,mem_union_left _ (mem_insert_self _ _),?_⟩
  intro p hp q hq e
  rcases mem_insert.mp hp with h | h
  · exact .inl h
  have b := full p h q (mem_erase.mp hq).2 (apart f.pq h hs) (mem_erase.mp hq).1
  exact (f.c.bg p q ⟨b,e⟩).elim


#print axioms blue8
#print axioms blue9
#print axioms not_both
#print axioms star_extension
#print axioms Live.flip
#print axioms Live.separate
#print axioms Frame.heavy_indep
#print axioms Frame.move

end C11StrongBridge
