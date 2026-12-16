module

public import Erdos556Lib.EvenLink

@[expose] public section

/-! A long ear from a terminal vertex whose neighbours all lie on its path. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 2000000

namespace Suffix
variable {V : Type} {G : SimpleGraph V} {P Q : List V} {a b c d : V}

/-- A nonempty simple path with named endpoints. Singleton paths are allowed. -/
private structure Along (G : SimpleGraph V) (P : List V) (a b : V) : Prop where
  path : IsSimplePath G P
  ne : P ≠ []
  first : P.head ne = a
  last : P.getLast ne = b

private theorem Along.rev (p : Along G P a b) : Along G P.reverse b a :=
  ⟨isSimplePath_reverse p.path, List.reverse_ne_nil_iff.mpr p.ne,
    by rw [List.head_reverse, p.last], by rw [List.getLast_reverse, p.first]⟩

private theorem segment (hp : IsSimplePath G P) {u v : ℕ} (huv : u ≤ v) (hv : v < P.length) :
    Along G (sliceFwd P u v) (P[u]'(by omega)) P[v] := by
  have hlen := sliceFwd_length huv hv
  refine ⟨sliceFwd_isSimplePath hp huv hv, List.length_pos_iff.mp (by omega), ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, sliceFwd_getElem huv hv]
    simp only [Nat.add_zero]
  · rw [List.getLast_eq_getElem, sliceFwd_getElem huv hv]
    congr 1
    omega

private theorem Along.across (p : Along G P a b) (q : Along G Q c d)
    (edge : G.Adj b c) (dis : ∀ z ∈ P, z ∈ Q → False) :
    Along G (P ++ Q) a d := by
  have ne : P ++ Q ≠ [] := by simp [p.ne]
  refine ⟨⟨?_, ?_⟩, ne, (List.head_append_of_ne_nil p.ne).trans p.first,
    (List.getLast_append_of_ne_nil ne q.ne).trans q.last⟩
  · exact List.nodup_append.mpr ⟨p.path.1, q.path.1, fun z hz w hw e => dis z hz (e ▸ hw)⟩
  · apply p.path.2.append q.path.2
    simpa [List.getLast?_eq_some_getLast p.ne, List.head?_eq_some_head q.ne, p.last, q.first] using edge

private theorem Along.join (p : Along G P a b) (q : Along G Q b c)
    (meet : ∀ z ∈ P, z ∈ Q → z = b) : Along G (P ++ Q.tail) a c := by
  have ne : P ++ Q.tail ≠ [] := by simp [p.ne]
  have off : b ∉ Q.tail := by
    rw [← q.first]
    have hn := q.ne
    have nd := q.path.1
    cases Q with
    | nil => contradiction
    | cons x xs => exact nd.notMem
  have hpath := isSimplePath_append_tail p.path q.path p.ne q.ne
    (p.last.trans q.first.symm) (by
      intro z hz ht
      have eq := meet z hz (List.mem_of_mem_tail ht)
      exact off (eq ▸ ht))
  refine ⟨hpath, ne, (List.head_append_of_ne_nil p.ne).trans p.first, ?_⟩
  by_cases ht : Q.tail = []
  · have hbc : b = c := by
      refine q.first.symm.trans (Eq.trans ?_ q.last)
      have hn := q.ne
      cases Q with
      | nil => contradiction
      | cons x xs =>
        change xs = [] at ht
        subst xs
        rfl
    simpa [ht] using p.last.trans hbc
  · rw [List.getLast_append_of_ne_nil ne ht, List.getLast_tail, q.last]

variable [DecidableEq V] [DecidableRel G.Adj] {S J C : Finset V} {k : ℕ} {x : V}

/-- Jump to the last vertex from its final neighbour strictly before the target.
The two retained intervals are disjoint, and the skipped interval contains no
neighbour. This includes a target at the last vertex itself. -/
private theorem jump (hp : IsSimplePath G P) (ne : P ≠ []) (pl : P.getLast ne = x)
    (hd : k ≤ deg G S x) (hn : S.filter (G.Adj x) ⊆ J)
    {r : ℕ} (hr : r < P.length) (he : G.Adj x P[r])
    (hJ : ∀ v, v ∈ J ↔ ∃ i : ℕ, r ≤ i ∧ ∃ hi : i < P.length, P[i]'hi = v)
    {j : ℕ} (hrj : r < j) (hj : j < P.length) :
    ∃ Q, Along G Q P[r] P[j] ∧ (∀ v ∈ Q, v ∈ J) ∧ k+1 ≤ Q.length := by
  let T := univ.filter fun i : Fin P.length => r ≤ i.val ∧ i.val < j ∧ G.Adj x (P.get i)
  have hT : T.Nonempty := ⟨⟨r, hr⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, hrj, he⟩⟩
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image Fin.val hT
  obtain ⟨hri, hij, hxi⟩ := (mem_filter.mp hi).2
  let p := P.length - 1
  have hp' : p < P.length := by dsimp [p]; omega
  have hjp : j ≤ p := by dsimp [p]; omega
  have hlast : P[p] = x := (List.getLast_eq_getElem ne).symm.trans pl
  let A := sliceFwd P r i.val
  let B := sliceFwd P j p
  have dis : ∀ v ∈ A, v ∈ B.reverse → False := by
    intro v hv hw
    obtain ⟨u, _, hui, hu, eu⟩ := (mem_sliceFwd_iff hri i.isLt).mp hv
    obtain ⟨w, hjw, _, hw, ew⟩ := (mem_sliceFwd_iff hjp hp').mp (List.mem_reverse.mp hw)
    have := hp.1.getElem_inj_iff.mp (eu.trans ew.symm)
    omega
  have edge : G.Adj P[i.val] P[p] := by rw [hlast]; exact hxi.symm
  have hq : Along G (A ++ B.reverse) P[r] P[j] :=
    (segment hp hri i.isLt).across (segment hp hjp hp').rev edge dis
  refine ⟨A ++ B.reverse, hq, ?_, ?_⟩
  · intro v hv
    apply (hJ v).mpr
    rcases List.mem_append.mp hv with ha | hb
    · obtain ⟨u, hru, _, hu, eu⟩ := (mem_sliceFwd_iff hri i.isLt).mp ha
      exact ⟨u, hru, hu, eu⟩
    · obtain ⟨w, hjw, _, hw, ew⟩ := (mem_sliceFwd_iff hjp hp').mp (List.mem_reverse.mp hb)
      exact ⟨w, by omega, hw, ew⟩
  · have sub : insert x (S.filter (G.Adj x)) ⊆ (A ++ B.reverse).toFinset := by
      intro v hv
      rw [List.mem_toFinset, List.mem_append, List.mem_reverse]
      rcases mem_insert.mp hv with rfl | hv
      · exact Or.inr ((mem_sliceFwd_iff hjp hp').mpr ⟨p, hjp, le_rfl, hp', hlast⟩)
      obtain ⟨w, hrw, hw, ew⟩ := (hJ v).mp (hn hv)
      by_cases h : w < j
      · have hew : G.Adj x P[w] := ew.symm ▸ (mem_filter.mp hv).2
        have hwi : w ≤ i.val :=
          hmax ⟨w, hw⟩ (mem_filter.mpr ⟨mem_univ _, hrw, h, hew⟩)
        exact Or.inl ((mem_sliceFwd_iff hri i.isLt).mpr ⟨w, hrw, hwi, hw, ew⟩)
      · exact Or.inr ((mem_sliceFwd_iff hjp hp').mpr ⟨w, by omega, by dsimp [p]; omega, hw, ew⟩)
    have hcard := (card_le_card sub).trans (List.toFinset_card_le _)
    rw [card_insert_of_notMem (by simp)] at hcard
    exact (Nat.add_le_add_right hd 1).trans hcard

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Traverse one connection backwards, the middle path in the suffix, and the
second connection forwards. A vertex of the old cycle on the middle path can
only be the initial attachment, in which case the first connection is trivial. -/
private theorem assemble {L M : List V} {r j : V}
    (js : J ⊆ S) (meet : ∀ v ∈ J, v ∈ C → v = r)
    (hb : b ∈ C) (hd : d ∈ C) (hl : Link G S J C r b L) (hm : Link G S J C j d M)
    (dis : List.Disjoint L M)
    (q : Along G Q r j) (qj : ∀ v ∈ Q, v ∈ J) (hlen : k+1 ≤ Q.length) :
    ∃ (R : List V), IsSimplePath G R ∧ (∀ v ∈ R, v ∈ S) ∧ ∃ h : k+1 ≤ R.length,
      R[0]'(by omega) ∈ C ∧ R[R.length-1]'(by omega) ∈ C ∧
      (∀ t : ℕ, 0 < t → ∀ ht : t+1 < R.length, R[t]'(by omega) ∉ C) := by
  obtain ⟨lp, ls, lj, lc, ln, lh, lt⟩ := hl
  obtain ⟨mp, ms, mj, mc, mn, mh, mt⟩ := hm
  have l : Along G L r b := ⟨lp, ln, lh, lt⟩
  have m : Along G M j d := ⟨mp, mn, mh, mt⟩
  let R := L.reverse ++ Q.tail ++ M.tail
  have path : Along G R b d := by
    refine (l.rev.join q (fun v hv hq => lj v (List.mem_reverse.mp hv) (qj v hq))).join m ?_
    intro v hv hw
    rcases List.mem_append.mp hv with lv | qv
    · exact (dis (List.mem_reverse.mp lv) hw).elim
    · exact mj v hw (qj v (List.mem_of_mem_tail qv))
  have len : k+1 ≤ R.length := by
    have := List.length_pos_of_ne_nil ln
    simp only [R, List.length_append, List.length_reverse, List.length_tail]
    omega
  have parts (v : V) (hv : v ∈ R) : v ∈ L ∨ v ∈ Q ∨ v ∈ M := by
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact .inl (List.mem_reverse.mp hv)
      · exact .inr (.inl (List.mem_of_mem_tail hv))
    · exact .inr (.inr (List.mem_of_mem_tail hv))
  have first : R[0] = b := (List.head_eq_getElem_zero path.ne).symm.trans path.first
  have last : R[R.length-1] = d := (List.getLast_eq_getElem path.ne).symm.trans path.last
  refine ⟨R, path.path, ?_, len, first.symm ▸ hb, last.symm ▸ hd, ?_⟩
  · intro v hv
    rcases parts v hv with lv | qv | mv
    · exact ls v lv
    · exact js (qj v qv)
    · exact ms v mv
  · intro t ht htv hc
    have ends : R[t] = b ∨ R[t] = d := by
      rcases parts R[t] (List.getElem_mem _) with lv | qv | mv
      · exact .inl (lc _ lv hc)
      · have eq := meet _ (qj _ qv) hc
        have lv : R[t] ∈ L := (eq.trans lh.symm).symm ▸ List.head_mem ln
        exact .inl (lc _ lv hc)
      · exact .inr (mc _ mv hc)
    rcases ends with h | h
    · have := path.path.1.getElem_inj_iff.mp (h.trans first.symm)
      omega
    · have := path.path.1.getElem_inj_iff.mp (h.trans last.symm)
      omega

end Suffix

/-- If the endpoint of an exterior path sees at least `k` vertices, all on that
path, a prescribed pair of connections to the earliest-neighbour suffix yields
an ear with at least `k` edges. -/
theorem suffix_ear {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k : ℕ} {P : List V} {x a : V}
    (hc : TwoOn G S) (cs : C ⊆ S) (hC : 2 ≤ C.card) (hk : 3 ≤ k)
    (hp : IsSimplePath G P) (ps : ∀ v ∈ P, v ∈ S) (ha : a ∈ C)
    (po : ∀ v ∈ P, v ∈ C → v = a) (ne : P ≠ []) (ph : P.head ne = a) (pl : P.getLast ne = x)
    (hd : k ≤ deg G S x) (hn : ∀ v ∈ S, G.Adj x v → v ∈ P) :
    ∃ (L : List V), IsSimplePath G L ∧ (∀ v ∈ L, v ∈ S) ∧ ∃ h : k+1 ≤ L.length,
      L[0]'(by omega) ∈ C ∧ L[L.length-1]'(by omega) ∈ C ∧
      (∀ t : ℕ, 0 < t → ∀ ht : t+1 < L.length, L[t]'(by omega) ∉ C) := by
  let T := univ.filter fun i : Fin P.length => G.Adj x (P.get i)
  have hT : T.Nonempty := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (S.filter (G.Adj x)).card from
      lt_of_lt_of_le (by omega) hd)
    obtain ⟨hs, he⟩ := mem_filter.mp hv
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hn _ hs he)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ he⟩⟩
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image Fin.val hT
  have he : G.Adj x P[r.val] := (mem_filter.mp hr).2
  let J := (P.drop r.val).toFinset
  have hJ (v : V) : v ∈ J ↔ ∃ i : ℕ, r.val ≤ i ∧ ∃ hi : i < P.length, P[i]'hi = v := by
    unfold J
    rw [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, eq⟩
      rw [List.getElem_drop] at eq
      exact ⟨r.val + i, by omega, by rw [List.length_drop] at hi; omega, eq⟩
    · rintro ⟨i, hri, hi, rfl⟩
      refine ⟨i - r.val, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
  have hsub : S.filter (G.Adj x) ⊆ J := by
    intro v hv
    obtain ⟨hs, h⟩ := mem_filter.mp hv
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hn _ hs h)
    have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ _, hi.symm ▸ h⟩
    exact (hJ _).mpr ⟨i.val, hmin _ hiT, i.isLt, hi⟩
  have hj : 2 ≤ J.card := (show 2 ≤ k by omega).trans (hd.trans (card_le_card hsub))
  have jr : P[r.val] ∈ J := (hJ _).mpr ⟨r.val, le_rfl, r.isLt, rfl⟩
  have js : J ⊆ S := by
    intro v hv
    exact ps v (List.mem_of_mem_drop (List.mem_toFinset.mp hv))
  have meet : ∀ v ∈ J, v ∈ C → v = P[r.val] := by
    intro v hv hc'
    obtain ⟨i, hri, hi, eq⟩ := (hJ v).mp hv
    have hv0 := (po v (List.mem_iff_getElem.mpr ⟨i, hi, eq⟩) hc').trans ph.symm
    have hi0 := hp.1.getElem_inj_iff.mp ((eq.trans hv0).trans (List.head_eq_getElem_zero ne))
    exact eq.symm.trans (hp.1.getElem_inj_iff.mpr (by omega))
  let A := (sliceFwd P 0 r.val).reverse
  have pre : Link G S J C P[r.val] a A := by
    have seg := (Suffix.segment hp (Nat.zero_le _) r.isLt).rev
    have sub : ∀ v ∈ A, v ∈ P := by
      intro v hv
      obtain ⟨i, _, _, hi, eq⟩ :=
        (mem_sliceFwd_iff (Nat.zero_le _) r.isLt).mp (List.mem_reverse.mp hv)
      exact List.mem_iff_getElem.mpr ⟨i, hi, eq⟩
    refine ⟨seg.path, fun v hv => ps _ (sub v hv), ?_, fun v hv => po _ (sub v hv),
      seg.ne, seg.first, seg.last.trans ((List.head_eq_getElem_zero ne).symm.trans ph)⟩
    intro v hv hjv
    obtain ⟨i, _, hir, hi, eq⟩ :=
      (mem_sliceFwd_iff (Nat.zero_le _) r.isLt).mp (List.mem_reverse.mp hv)
    obtain ⟨j, hrj, hj', eq'⟩ := (hJ v).mp hjv
    have := hp.1.getElem_inj_iff.mp (eq.trans eq'.symm)
    exact eq.symm.trans (hp.1.getElem_inj_iff.mpr (by omega))
  obtain ⟨y, hy, hne, b, hb, d, hd', L, M, hl, hm, dis⟩ :=
    two_links hc js cs hj hC jr ha pre
  obtain ⟨j, hrj, hj', eq⟩ := (hJ y).mp hy
  have lt : r.val < j := lt_of_le_of_ne hrj (by
    intro h
    exact hne (eq.symm.trans (hp.1.getElem_inj_iff.mpr h.symm)))
  obtain ⟨Q, q, qj, len⟩ := Suffix.jump hp ne pl hd hsub r.isLt he hJ lt hj'
  rw [eq] at q
  exact Suffix.assemble js meet hb hd' hl hm dis q qj len

end Even556
