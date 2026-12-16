module

public import Erdos556Lib.EvenPaths

@[expose] public section

/-! Two disjoint connections from a pair of vertices to a set. The auxiliary
paths have unrestricted interiors until the final trimming and endpoint choice. -/
open SimpleGraph
namespace Even556
namespace Linkage

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} {S J C : Finset V} {x y z u v a b c d r : V}
variable {P Q A B T : List V}

private structure Route (G : SimpleGraph V) (S : Finset V) (x y : V) (P : List V) : Prop where
  path : IsSimplePath G P
  sub : ∀ v ∈ P, v ∈ S
  ne : P ≠ []
  start : P.head ne = x
  finish : P.getLast ne = y

private lemma Route.left (p : Route G S x y P) : x ∈ P :=
  p.start ▸ List.head_mem p.ne

private lemma Route.right (p : Route G S x y P) : y ∈ P :=
  p.finish ▸ List.getLast_mem p.ne

private lemma Route.rev (p : Route G S x y P) : Route G S y x P.reverse :=
  ⟨isSimplePath_reverse p.path, fun v hv => p.sub v (List.mem_reverse.mp hv),
    by simpa using p.ne, by rw [List.head_reverse, p.finish],
    by rw [List.getLast_reverse, p.start]⟩

/-- Concatenation at the only common vertex. -/
private lemma Route.join (p : Route G S x y P) (q : Route G S y z Q)
    (h : ∀ v ∈ P, v ∈ Q → v = y) :
    ∃ R, Route G S x z R ∧ ∀ v ∈ R, v ∈ P ∨ v ∈ Q := by
  have ex : ∀ v ∈ P, v ∈ Q.tail → False := by
    intro v hv hv'
    have he := h v hv (List.mem_of_mem_tail hv')
    have nd := q.path.1
    rw [← List.cons_head_tail q.ne, q.start] at nd
    exact nd.notMem (he ▸ hv')
  have hsub : ∀ v ∈ P ++ Q.tail, v ∈ P ∨ v ∈ Q :=
    fun _ hv => (List.mem_append.mp hv).imp_right List.mem_of_mem_tail
  refine ⟨_, ⟨isSimplePath_append_tail p.path q.path p.ne q.ne
    (p.finish.trans q.start.symm) ex, fun v hv => (hsub v hv).elim (p.sub v) (q.sub v),
    by simp [p.ne], by rw [List.head_append_of_ne_nil p.ne, p.start], ?_⟩, hsub⟩
  have eql : y :: Q.tail = Q := by rw [← q.start, List.cons_head_tail]
  by_cases hQ : Q.tail = []
  · simp only [hQ, List.append_nil, p.finish]
    have hlast := q.finish
    have hsingle : Q = [y] := by simpa [hQ] using eql.symm
    simpa [hsingle] using hlast
  rw [List.getLast_append_of_ne_nil _ hQ]
  have hlast : (y :: Q.tail).getLast (by simp) = z := by
    simpa only [eql] using q.finish
  rwa [List.getLast_cons hQ] at hlast

/-- Cut a path at a vertex. Only a cut at the start can retain the full length. -/
private lemma Route.cut (p : Route G S x y P) (hz : z ∈ P) :
    ∃ L M, Route G S x z L ∧ Route G S z y M ∧ L ⊆ P ∧ M ⊆ P ∧
      (∀ v ∈ L, v ∈ M → v = z) ∧ (z ≠ x → M.length < P.length) := by
  obtain ⟨l,m,rfl⟩ := List.append_of_mem hz
  have pr : l ++ [z] <+: l ++ z :: m := ⟨m, by simp⟩
  have sf : z :: m <:+ l ++ z :: m := ⟨l, rfl⟩
  refine ⟨_, _, ⟨⟨p.path.1.sublist pr.sublist, p.path.2.prefix pr⟩,
    fun v hv => p.sub _ (pr.subset hv), by simp, ?_, List.getLast_concat⟩,
    ⟨⟨p.path.1.sublist sf.sublist, p.path.2.suffix sf⟩, fun v hv => p.sub _ (sf.subset hv),
      by simp, rfl, ?_⟩, pr.subset, sf.subset, ?_, ?_⟩
  · have h := p.start
    cases l <;> simpa using h
  · simpa only [List.getLast_append_of_ne_nil p.ne (show z :: m ≠ [] by simp)] using p.finish
  · intro v hv hv'
    rcases List.mem_append.mp hv with hv | hv
    · exact False.elim ((List.nodup_append.mp p.path.1).2.2 _ hv _ hv' rfl)
    · exact List.mem_singleton.mp hv
  · intro he
    cases l with
    | nil => exact False.elim (he p.start)
    | cons w l => simp

/-- Take the prefix ending on the first visit to a predicate. -/
private lemma Route.first (p : Route G S x y P) (F : V → Prop) (h : ∃ v ∈ P, F v) :
    ∃ z L, F z ∧ Route G S x z L ∧ L ⊆ P ∧ (∀ v ∈ L, F v → v = z) := by
  classical
  have ex : ∃ n, ∃ z L, F z ∧ Route G S x z L ∧ L ⊆ P ∧ L.length = n := by
    obtain ⟨z,hz,hf⟩ := h
    obtain ⟨L,_,pl,_,lp,_⟩ := p.cut hz
    exact ⟨_,z,L,hf,pl,lp,rfl⟩
  obtain ⟨z,L,hz,pl,lp,le⟩ := Nat.find_spec ex
  refine ⟨z,L,hz,pl,lp,fun v hv hf => ?_⟩
  by_contra ne
  obtain ⟨_,M,_,pm,_,ml,_,lt⟩ := pl.rev.cut (List.mem_reverse.mpr hv)
  have hlt : M.reverse.length < Nat.find ex := by
    rw [List.length_reverse, ← le, ← List.length_reverse (as := L)]
    exact lt ne
  exact Nat.find_min ex hlt ⟨v,_,hf,pm.rev,
    fun _ hw => lp (List.mem_reverse.mp (ml (List.mem_reverse.mp hw))),rfl⟩

private lemma Route.last (p : Route G S x y P) (F : V → Prop) (h : ∃ v ∈ P, F v) :
    ∃ z L, F z ∧ Route G S z y L ∧ L ⊆ P ∧ (∀ v ∈ L, F v → v = z) := by
  obtain ⟨v,hv,hf⟩ := h
  obtain ⟨z,L,hz,pl,lp,he⟩ := p.rev.first F ⟨v,List.mem_reverse.mpr hv,hf⟩
  exact ⟨z,_,hz,pl.rev,fun _ hw => List.mem_reverse.mp (lp (List.mem_reverse.mp hw)),
    fun w hw => he w (List.mem_reverse.mp hw)⟩

private lemma avoid (hc : TwoOn G S) (hu : u ∈ S) (hv : v ∈ S) (hc' : c ∈ S)
    (hu' : u ≠ c) (hv' : v ≠ c) : ∃ P, Route G S u v P ∧ c ∉ P := by
  obtain ⟨P,hp,ex,e,hs,ht⟩ := hc.2 ⟨c,hc'⟩ ⟨u,hu⟩ ⟨v,hv⟩
      (fun h => hu' (congrArg Subtype.val h)) (fun h => hv' (congrArg Subtype.val h))
  refine ⟨P.map Subtype.val, ⟨⟨hp.1.map Subtype.val_injective,
    (List.isChain_map _).mpr hp.2⟩, ?_, fun h => e (List.map_eq_nil_iff.mp h), ?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
    exact w.prop
  · rw [List.head_map, hs]
  · rw [List.getLast_map, ht]
  · intro h
    obtain ⟨w,hw,he⟩ := List.mem_map.mp h
    exact ex ((Subtype.ext he : w = ⟨c,hc'⟩) ▸ hw)

/-- Separate routes into C with prescribed origins. -/
private def Pair (G : SimpleGraph V) (S C : Finset V) (x y : V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, ∃ A B, Route G S x a A ∧ Route G S y b B ∧ List.Disjoint A B

private lemma Pair.symm (h : Pair G S C x y) : Pair G S C y x := by
  obtain ⟨a,ha,b,hb,A,B,p,q,hd⟩ := h
  exact ⟨b,hb,a,ha,B,A,q,p,hd.symm⟩

/-- The arms from x and y and the stem to C meet only at the pivot c.
Any one of the three paths may consist of the pivot alone. -/
private def Fork (G : SimpleGraph V) (S C : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∃ a ∈ C, ∃ c A B T, Route G S x c A ∧ Route G S y c B ∧ Route G S c a T ∧
    (∀ v ∈ A, v ∈ B → v = c) ∧ (∀ v ∈ A, v ∈ T → v = c) ∧
    (∀ v ∈ B, v ∈ T → v = c) ∧ T.length = n

private lemma Fork.symm {n : ℕ} (h : Fork G S C x y n) : Fork G S C y x n := by
  obtain ⟨a,ha,c,A,B,T,p,q,t,ab,at',bt,eq⟩ := h
  exact ⟨a,ha,c,B,A,T,q,p,t,fun v hv hv' => ab v hv' hv,bt,at',eq⟩

/-- Follow the free route B until it first meets the stem. Missing it gives
the two disjoint paths outright. Meeting it strictly shortens the stem. -/
private lemma advance (p : Route G S x c A) (q : Route G S y b B) (t : Route G S c a T)
    (ha : a ∈ C) (hb : b ∈ C) (ab : List.Disjoint A B)
    (at' : ∀ v ∈ A, v ∈ T → v = c) :
    Pair G S C x y ∨ ∃ m < T.length, Fork G S C x y m := by
  by_cases h : ∃ v ∈ B, v ∈ T
  · obtain ⟨w,L,wt,l,lb,lt⟩ := q.first (· ∈ T) h
    obtain ⟨U,W,u,s,ut,st,us,len⟩ := t.cut wt
    have wc : w ≠ c := fun eq => ab p.right (eq ▸ lb l.right)
    have cs : c ∉ W := fun h' => wc (us _ u.left h').symm
    obtain ⟨R,rp,rs⟩ := p.join u (fun v hv hv' => at' v hv (ut hv'))
    right
    refine ⟨_,len wc,a,ha,w,R,L,W,rp,l,s,?_,?_,fun v hv hv' => lt v hv (st hv'),rfl⟩
    · intro v hv hv'
      rcases rs v hv with av | uv
      · exact False.elim (ab av (lb hv'))
      · exact lt v hv' (ut uv)
    · intro v hv hv'
      rcases rs v hv with av | uv
      · exact False.elim (cs (at' v av (st hv') ▸ hv'))
      · exact us v uv hv'
  · obtain ⟨R,rp,rs⟩ := p.join t at'
    left
    refine ⟨a,ha,b,hb,R,B,rp,q,?_⟩
    intro v hv hv'
    rcases rs v hv with av | tv
    · exact ab av hv'
    · exact h ⟨v,hv',tv⟩

/-- Starting on arm A, a detour off both arms supplies a free route
disjoint from B. Retain B and either finish or shorten the stem. -/
private lemma detour (p : Route G S x c A) (q : Route G S y c B) (t : Route G S c a T)
    (ha : a ∈ C) (ab : ∀ v ∈ A, v ∈ B → v = c) (bt : ∀ v ∈ B, v ∈ T → v = c)
    (r' : Route G S u b P) (hb : b ∈ C) (ua : u ∈ A) (off : c ∉ P)
    (free : ∀ v ∈ P, v ∈ A ∨ v ∈ B → v = u)
    (ih : ∀ m < T.length, Fork G S C x y m → Pair G S C x y) : Pair G S C x y := by
  obtain ⟨L,M,l,m,la,_,lm,_⟩ := p.cut ua
  obtain ⟨R,rp,rs⟩ := l.join r' (fun v hv hv' => free v hv' (.inl (la hv)))
  have disj : List.Disjoint B R := by
    intro v bv rv
    have uc : u ≠ c := fun e => off (e ▸ r'.left)
    rcases rs v rv with lv | pv
    · have vc := ab v (la lv) bv
      exact uc ((lm v lv (vc.symm ▸ m.right)).symm.trans vc)
    · have vu := free v pv (.inr bv)
      exact uc (ab u ua (vu ▸ bv))
  rcases advance q rp t ha hb disj bt with yes | ⟨m',lt,f⟩
  · exact yes.symm
  · exact ih m' lt f.symm

/-- Delete the pivot and reach C from one of the two starting vertices.
On the resulting path take the last visit to either arm. -/
private lemma resolve_fork (hc : TwoOn G S) (cs : C ⊆ S) (hC : 2 ≤ C.card) (xy : x ≠ y)
    {n : ℕ} (f : Fork G S C x y n) : Pair G S C x y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨a,ha,c,A,B,T,p,q,t,ab,at',bt,rfl⟩ := f
    obtain ⟨b,hb,bc⟩ := Finset.exists_mem_ne hC c
    have src : ∃ w, (w ∈ A ∨ w ∈ B) ∧ w ≠ c := by
      by_cases h : x = c
      · exact ⟨y,.inr q.left,fun e => xy (h.trans e.symm)⟩
      · exact ⟨x,.inl p.left,h⟩
    obtain ⟨w,hw,wc⟩ := src
    have ws : w ∈ S := hw.elim (p.sub _) (q.sub _)
    obtain ⟨P,rp,cp⟩ := avoid hc ws (cs hb) (t.sub _ t.left) wc bc
    obtain ⟨u,L,hu,l,lp,off⟩ := rp.last (fun v => v ∈ A ∨ v ∈ B) ⟨w,rp.left,hw⟩
    have cl : c ∉ L := fun h => cp (lp h)
    rcases hu with ua | ub
    · exact detour p q t ha ab bt l hb ua cl off ih
    · exact (detour q p t ha (fun v hv hv' => ab v hv' hv) at' l hb ub cl
        (fun v hv hv' => off v hv hv'.symm)
        (fun m lt z => (ih m lt z.symm).symm)).symm

/-- Start with the given prefix as stem and the trivial arm at x. -/
private lemma disjoint_routes (hc : TwoOn G S) (cs : C ⊆ S) (hC : 2 ≤ C.card)
    (p : Route G S x a P) (ha : a ∈ C) (hy : y ∈ S) (yx : y ≠ x) : Pair G S C x y := by
  obtain ⟨b,hb,bx⟩ := Finset.exists_mem_ne hC x
  have hx := p.sub _ p.left
  obtain ⟨Q,q,off⟩ := avoid hc hy (cs hb) hx yx bx
  have single : Route G S x x [x] :=
    ⟨by simp [IsSimplePath], by simp [hx], by simp, rfl, rfl⟩
  rcases advance single q p ha hb (by simpa using off)
      (fun _ h _ => List.mem_singleton.mp h) with yes | ⟨_,_,f⟩
  · exact yes
  · exact resolve_fork hc cs hC yx.symm f

private def Target (G : SimpleGraph V) (S J C : Finset V) (r : V) : Prop :=
  ∃ j ∈ J, j ≠ r ∧ ∃ b ∈ C, ∃ d ∈ C, ∃ L M,
    Link G S J C r b L ∧ Link G S J C j d M ∧ List.Disjoint L M

/-- Once neither route returns to J, stop each on first reaching C. -/
private lemma stop (p : Route G S r a P) (q : Route G S y b Q)
    (ha : a ∈ C) (hb : b ∈ C) (hy : y ∈ J)
    (pj : ∀ v ∈ P, v ∈ J → v = r) (qj : ∀ v ∈ Q, v ∈ J → v = y)
    (hd : List.Disjoint P Q) : Target G S J C r := by
  obtain ⟨c,L,hc,l,lp,lc⟩ := p.first (· ∈ C) ⟨a,p.right,ha⟩
  obtain ⟨d,M,hd',m,mq,mc⟩ := q.first (· ∈ C) ⟨b,q.right,hb⟩
  exact ⟨y,hy,fun eq => hd p.left (eq ▸ q.left),c,hc,d,hd',L,M,
    ⟨l.path,l.sub,fun v hv => pj v (lp hv), lc, l.ne,l.start,l.finish⟩,
    ⟨m.path,m.sub,fun v hv => qj v (mq hv), mc, m.ne,m.start,m.finish⟩,
    fun _ hv hv' => hd (lp hv) (mq hv')⟩

/-- Replace the start of A with the prefix up to its first meeting with either
route. The suffix of A and the whole of B stay disjoint. -/
private lemma replace_start (p : Route G S r z P) (l : Route G S x a A) (m : Route G S y b B)
    (ha : a ∈ C) (hb : b ∈ C) (hy : y ∈ J)
    (pj : ∀ v ∈ P, v ∈ J → v = r)
    (aj : ∀ v ∈ A, v ∈ J → v = x) (bj : ∀ v ∈ B, v ∈ J → v = y)
    (ab : List.Disjoint A B) (za : z ∈ A) (first : ∀ v ∈ P, v ∈ A ∨ v ∈ B → v = z) :
    Target G S J C r := by
  obtain ⟨U,W,u,w,_,wa,uw,_⟩ := l.cut za
  obtain ⟨R,rp,rs⟩ := p.join w (fun v hv hv' => first v hv (.inl (wa hv')))
  refine stop rp m ha hb hy ?_ bj ?_
  · intro v hv vj
    rcases rs v hv with pv | wv
    · exact pj v pv vj
    · have vx := aj v (wa wv) vj
      have vz := uw v (vx.symm ▸ u.left) wv
      exact pj v (vz.symm ▸ p.right) vj
  · intro v hv bv
    rcases rs v hv with pv | wv
    · exact ab za (first v pv (.inr bv) ▸ bv)
    · exact ab (wa wv) bv

private lemma prescribe (p : Route G S r a P) (ha : a ∈ C) (hr : r ∈ J)
    (pj : ∀ v ∈ P, v ∈ J → v = r) (hy : y ∈ J) (h : Pair G S C r y) :
    Target G S J C r := by
  obtain ⟨c,hc,d,hd,L,M,l,m,lm⟩ := h
  obtain ⟨i,A,hi,s,al,aj⟩ := l.last (· ∈ J) ⟨r,l.left,hr⟩
  obtain ⟨j,B,hj,t,bm,bj⟩ := m.last (· ∈ J) ⟨y,m.left,hy⟩
  have ab : List.Disjoint A B := fun _ av bv => lm (al av) (bm bv)
  by_cases h' : ∃ v ∈ P, v ∈ A ∨ v ∈ B
  · obtain ⟨z,R,hz,rp,rs,first⟩ := p.first _ h'
    have rj : ∀ v ∈ R, v ∈ J → v = r := fun v hv => pj v (rs hv)
    rcases hz with za | zb
    · exact replace_start rp s t hc hd hj rj aj bj ab za first
    · exact replace_start rp t s hd hc hi rj bj aj ab.symm zb
        (fun v hv hv' => first v hv hv'.symm)
  · exact stop p t ha hd hj pj bj (fun v hv bv => h' ⟨v,hv,.inr bv⟩)

end Linkage

open Linkage

/-- Two disjoint paths from J to C, one starting at the prescribed r.
The proof allows an arbitrary intersection of J and C, including a zero-edge
connection at r in the touching case. -/
theorem two_links {V : Type} [DecidableEq V] {G : SimpleGraph V} {S J C : Finset V} {r a : V} {P : List V}
    (hc : TwoOn G S) (js : J ⊆ S) (cs : C ⊆ S) (hj : 2 ≤ J.card) (hC : 2 ≤ C.card)
    (hr : r ∈ J) (ha : a ∈ C) (pre : Link G S J C r a P) :
    ∃ j ∈ J, j ≠ r ∧ ∃ b ∈ C, ∃ d ∈ C, ∃ L M, Link G S J C r b L ∧ Link G S J C j d M ∧ List.Disjoint L M := by
  obtain ⟨j,hj',jr⟩ := Finset.exists_mem_ne hj r
  obtain ⟨hp,ps,pj,_,ne,hs,ht⟩ := pre
  have p : Route G S r a P := ⟨hp,ps,ne,hs,ht⟩
  exact prescribe p ha hr pj hj' (disjoint_routes hc cs hC p ha (js hj') jr)

end Even556
