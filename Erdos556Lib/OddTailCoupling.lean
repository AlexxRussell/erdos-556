module

public import Erdos556Lib.OddTailGadgetBuild

@[expose] public section

/-!
# OddTailCoupling — Two-Round Seed Enlargement `(10)`–`(11)` & Eight-Label 3-Color Coupling `(12)`

Self-contained Part IV §§4.7–4.8:
1. `HasAllPaths`, `no_ext_meets_both`, `seed_enlarge_step`.
2. `Fk`: exact formula `(11)`.
3. `seeded_graph_bound`: proves `(10)` (`4k ≤ s ≤ 6k - 2`) and `(11)` (`e(G) ≤ F_k(s)`).
4. `coupling_contradiction`: Eight-Label Lemma `(12)` (`s_R + s_B + s_G ≤ 2N + 8`) + edge sum `4kN`
   implies that `Q_k < 4kN` rules out any `C_{2k+1}`-free 3-coloring of `K_{8k+1}` with `α ≤ 3k`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

/-- Exact seeded full-order bound `F_k(s)` of §4.7 `(11)` (with `F_k(0) = M_N`). -/
def Fk (k M_N s : ℕ) : ℕ :=
  if s = 0 then M_N
  else
    let r := (8 * k + 1) - s
    s * s / 4 + r + fg k r + (5 * k + 1 - s) * (s - 4 * k)

section Enlargement
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Path-richness predicate for a bipartite set `(A, B)` at lower threshold `L`. -/
def HasAllPaths (G : SimpleGraph V) (A B : Finset V) (L k : ℕ) : Prop :=
  ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u ≠ v →
    ∀ ℓ, L ≤ ℓ → ℓ ≤ 2 * k - 1 →
      (((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) → ℓ % 2 = 0 → HasPathIn G (A ∪ B) u v ℓ) ∧
      (((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) → ℓ % 2 = 1 → HasPathIn G (A ∪ B) u v ℓ)

/-- No vertex outside `A ∪ B` can have neighbors in BOTH `A` and `B`. -/
lemma no_ext_meets_both {A B : Finset V} {L k : ℕ}
    (hk : 4 ≤ k) (hL : L ≤ 2 * k - 1)
    (hnoC : ¬ HasC G univ (2 * k + 1))
    (hdisj : Disjoint A B) (hpaths : HasAllPaths G A B L k)
    {w : V} (hw : w ∉ A ∪ B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ¬ (G.Adj w a ∧ G.Adj w b) := by
  rintro ⟨hwa, hwb⟩
  have hab : a ≠ b := fun e => Finset.disjoint_left.mp hdisj ha (e ▸ hb)
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  obtain ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ :=
    (hpaths a (mem_union_left _ ha) b (mem_union_right _ hb) hab (2 * k - 1) hL le_rfl).2
      (.inl ⟨ha, hb⟩) hodd
  have hQ : IsSimplePath G [a, w, b] :=
    ⟨by simp [hwa.ne.symm, hab, hwb.ne], by simp [hwa.symm, hwb]⟩
  have hc := cyc_of_two_paths (a := 2 * k - 1) (b := 2) (P := P) (Q := [a, w, b])
    (by omega) (by omega) (by omega)
    hPp (fun _ _ => mem_univ _) hPlen hPne hPhd hPtl
    hQ (fun _ _ => mem_univ _) rfl (by simp) rfl rfl
    (fun z hzP hzQ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzQ
      rcases hzQ with hza | hzw | hzb
      · exact .inl hza
      · exact absurd (hzw ▸ hPsub z hzP) hw
      · exact .inr hzb)
  have hsum : 2 * k - 1 + 2 = 2 * k + 1 := by omega
  exact hnoC (hsum ▸ hc)

/-- One enlargement round (§4.7): adds every exterior vertex with `≥ 2` neighbors on the
opposite side. Preserves disjointness and independence; if `L + 2 ≤ 2k - 1`, preserves
all applicable paths in `[L + 2, 2k - 1]`. -/
lemma seed_enlarge_step {A B : Finset V} {L k : ℕ}
    (hk : 4 ≤ k) (hL_lo : 2 ≤ L) (hL_hi : L ≤ 2 * k - 2)
    (hnoC : ¬ HasC G univ (2 * k + 1))
    (hdisj : Disjoint A B) (hIndA : Ind G A) (hIndB : Ind G B)
    (hpaths : HasAllPaths G A B L k) :
    let Anew := (univ \ (A ∪ B)).filter (fun w => 2 ≤ deg G B w)
    let Bnew := (univ \ (A ∪ B)).filter (fun w => 2 ≤ deg G A w)
    let A' := A ∪ Anew
    let B' := B ∪ Bnew
    Disjoint A' B' ∧ Ind G A' ∧ Ind G B' ∧
    (∀ w ∈ univ \ (A ∪ B), deg G A w = 0 ∨ deg G B w = 0) ∧
    (∀ w ∈ univ \ (A' ∪ B'), deg G (A ∪ B) w ≤ 1) ∧
    HasAllPaths G A' B' (L + 2) k := by
  intro Anew Bnew A' B'
  have hno_both : ∀ w ∈ univ \ (A ∪ B), deg G A w = 0 ∨ deg G B w = 0 := by
    intro w hw
    have hw_not : w ∉ A ∪ B := (mem_sdiff.mp hw).2
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := card_pos.mp (by dsimp only [deg] at h; omega : 0 < (A.filter (G.Adj w)).card)
    obtain ⟨b, hb⟩ := card_pos.mp (by dsimp only [deg] at h; omega : 0 < (B.filter (G.Adj w)).card)
    exact no_ext_meets_both hk (by omega) hnoC hdisj hpaths hw_not
      (mem_filter.mp ha).1 (mem_filter.mp hb).1 ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  have hdisj_new : Disjoint Anew Bnew := by
    rw [Finset.disjoint_left]; intro w hA hB
    have h1 := (mem_filter.mp hA).2
    have h2 := (mem_filter.mp hB).2
    rcases hno_both w (mem_filter.mp hA).1 with h0 | h0 <;> omega
  have hdisj_A'B' : Disjoint A' B' := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdisj, ?_⟩,
      disjoint_union_right.mpr ⟨?_, hdisj_new⟩⟩
    · rw [Finset.disjoint_left]; intro w hwA hwBn
      exact (mem_sdiff.mp (mem_filter.mp hwBn).1).2 (mem_union_left _ hwA)
    · rw [Finset.disjoint_left]; intro w hwAn hwB
      exact (mem_sdiff.mp (mem_filter.mp hwAn).1).2 (mem_union_right _ hwB)
  -- Helper: two distinct vertices `w1, w2` each with `≥ 2` neighbors in a set `T` have distinct neighbors `t1 ≠ t2 ∈ T`!
  have hpick_diff : ∀ {T : Finset V} {w1 w2 : V}, 2 ≤ deg G T w1 → 2 ≤ deg G T w2 →
      ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 ∧ G.Adj w1 t1 ∧ G.Adj w2 t2 := by
    intro T w1 w2 h1 h2
    dsimp only [deg] at h1 h2
    obtain ⟨t1, ht1⟩ := card_pos.mp (by omega : 0 < (T.filter (G.Adj w1)).card)
    have hpos2 : 0 < ((T.filter (G.Adj w2)).erase t1).card := by
      by_cases hm : t1 ∈ T.filter (G.Adj w2)
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨t2, ht2⟩ := card_pos.mp hpos2
    obtain ⟨ht2_ne, ht2_f⟩ := mem_erase.mp ht2
    exact ⟨t1, (mem_filter.mp ht1).1, t2, (mem_filter.mp ht2_f).1, ht2_ne.symm,
      (mem_filter.mp ht1).2, (mem_filter.mp ht2_f).2⟩
  -- Independence of `A'` (and symmetrically `B'`):
  have hInd_side : ∀ {X Y Xnew : Finset V}, Disjoint X Y → Ind G X →
      X ∪ Y = A ∪ B →
      (∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, u ≠ v → ∀ ℓ, L ≤ ℓ → ℓ ≤ 2 * k - 1 →
        (u ∈ Y ∧ v ∈ Y → ℓ % 2 = 0 → HasPathIn G (X ∪ Y) u v ℓ)) →
      Xnew = (univ \ (X ∪ Y)).filter (fun w => 2 ≤ deg G Y w) →
      (∀ w ∈ univ \ (X ∪ Y), deg G X w = 0 ∨ deg G Y w = 0) →
      Ind G (X ∪ Xnew) := by
    intro X Y Xnew hXY hIndX hXYeq hpathY hXnew hnb u hu v hv huv
    rcases mem_union.mp hu with huX | huN <;> rcases mem_union.mp hv with hvX | hvN
    · exact hIndX u huX v hvX huv
    · rw [hXnew] at hvN
      obtain ⟨hvOut, hvdeg⟩ := mem_filter.mp hvN
      rcases hnb v hvOut with h0 | h0
      · have : u ∈ X.filter (G.Adj v) := mem_filter.mpr ⟨huX, huv.symm⟩
        have := card_pos.mpr ⟨u, this⟩; change 0 < deg G X v at this; omega
      · omega
    · rw [hXnew] at huN
      obtain ⟨huOut, hudeg⟩ := mem_filter.mp huN
      rcases hnb u huOut with h0 | h0
      · have : v ∈ X.filter (G.Adj u) := mem_filter.mpr ⟨hvX, huv⟩
        have := card_pos.mpr ⟨v, this⟩; change 0 < deg G X u at this; omega
      · omega
    · rw [hXnew] at huN hvN
      obtain ⟨huOut, hudeg⟩ := mem_filter.mp huN
      obtain ⟨hvOut, hvdeg⟩ := mem_filter.mp hvN
      obtain ⟨y1, hy1Y, y2, hy2Y, hy12, huy1, hvy2⟩ := hpick_diff hudeg hvdeg
      obtain ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ :=
        hpathY y1 (mem_union_right _ hy1Y) y2 (mem_union_right _ hy2Y) hy12 (2 * k - 2) hL_hi (by omega)
          ⟨hy1Y, hy2Y⟩ (by omega)
      have huNot : u ∉ X ∪ Y := (mem_sdiff.mp huOut).2
      have hvNot : v ∉ X ∪ Y := (mem_sdiff.mp hvOut).2
      have huy2 : u ≠ y2 := fun e => huNot (e ▸ mem_union_right _ hy2Y)
      have hvy1 : v ≠ y1 := fun e => hvNot (e ▸ mem_union_right _ hy1Y)
      have hQ : IsSimplePath G [y1, u, v, y2] :=
        ⟨by simp [huy1.ne.symm, hvy1.symm, hy12, huv.ne, huy2, hvy2.ne], by simp [huy1.symm, huv, hvy2]⟩
      have hc := cyc_of_two_paths (a := 2 * k - 2) (b := 3) (P := P) (Q := [y1, u, v, y2])
        (by omega) (by omega) (by omega)
        hPp (fun _ _ => mem_univ _) hPlen hPne hPhd hPtl
        hQ (fun _ _ => mem_univ _) rfl (by simp) rfl rfl
        (fun z hzP hzQ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzQ
          rcases hzQ with h1 | h2 | h3 | h4
          · exact .inl h1
          · exact absurd (h2 ▸ hPsub z hzP) huNot
          · exact absurd (h3 ▸ hPsub z hzP) hvNot
          · exact .inr h4)
      have hsum : 2 * k - 2 + 3 = 2 * k + 1 := by omega
      exact hnoC (hsum ▸ hc)
  have hIndA' : Ind G A' := hInd_side hdisj hIndA rfl
    (fun u hu v hv huv ℓ hlo hhi hY hev => (hpaths u hu v hv huv ℓ hlo hhi).1 (.inr hY) hev) rfl hno_both
  have hIndB' : Ind G B' := hInd_side hdisj.symm hIndB (union_comm B A)
    (fun u hu v hv huv ℓ hlo hhi hA hev => by
      rw [union_comm B A] at hu hv ⊢
      exact (hpaths u hu v hv huv ℓ hlo hhi).1 (.inl hA) hev)
    (by simp only [Bnew, union_comm B A]) (fun w hw => by
      rw [union_comm B A] at hw; exact (hno_both w hw).symm)
  -- Exterior of `A' ∪ B'` has degree `≤ 1` into `A ∪ B`:
  have hdeg_out : ∀ w ∈ univ \ (A' ∪ B'), deg G (A ∪ B) w ≤ 1 := by
    intro w hw
    have hwNot' : w ∉ A' ∪ B' := (mem_sdiff.mp hw).2
    have hwOut : w ∈ univ \ (A ∪ B) := mem_sdiff.mpr ⟨mem_univ w, fun hm =>
      hwNot' (by rcases mem_union.mp hm with h1 | h2
                 · exact mem_union_left _ (mem_union_left _ h1)
                 · exact mem_union_right _ (mem_union_left _ h2))⟩
    have hnotAnew : w ∉ Anew := fun hm => hwNot' (mem_union_left _ (mem_union_right _ hm))
    have hnotBnew : w ∉ Bnew := fun hm => hwNot' (mem_union_right _ (mem_union_right _ hm))
    have hdB : deg G B w ≤ 1 := by
      by_contra hgt; exact hnotAnew (mem_filter.mpr ⟨hwOut, by omega⟩)
    have hdA : deg G A w ≤ 1 := by
      by_contra hgt; exact hnotBnew (mem_filter.mpr ⟨hwOut, by omega⟩)
    rw [deg_union G hdisj]
    rcases hno_both w hwOut with h0 | h0 <;> omega
  -- Path preservation for `ℓ ∈ [L + 2, 2k - 1]` inside `A' ∪ B'`!
  have hsub_old : A ∪ B ⊆ A' ∪ B' :=
    union_subset (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_right)
  have hpaths' : HasAllPaths G A' B' (L + 2) k := by
    -- Helper: prepend a new vertex `u ∉ A ∪ B` adjacent to `u1 ∈ A ∪ B` onto a path `u1 → v` in `A ∪ B`!
    have hprepend : ∀ {u u1 v : V} {m : ℕ}, u ∈ A' ∪ B' → u ∉ A ∪ B → G.Adj u u1 →
        HasPathIn G (A ∪ B) u1 v m → HasPathIn G (A' ∪ B') u v (m + 1) := by
      intro u u1 v m hu' huOut huu1 ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩
      have huNotP : u ∉ P := fun hm => huOut (hPsub u hm)
      refine ⟨u :: P, ⟨List.nodup_cons.mpr ⟨huNotP, hPp.1⟩, ?_⟩, fun z hz => ?_,
        by simp [hPlen], by simp, rfl, by simpa [List.getLast_cons hPne] using hPtl⟩
      · cases P with
        | nil => contradiction
        | cons hd tl => change hd = u1 at hPhd; subst hd; exact List.isChain_cons_cons.mpr ⟨huu1, hPp.2⟩
      · rcases List.mem_cons.mp hz with rfl | hzP
        · exact hu'
        · exact hsub_old (hPsub z hzP)
    -- Helper: attach TWO distinct new vertices `u, v ∉ A ∪ B` onto a path `u1 → v1` in `A ∪ B`!
    have hattach2 : ∀ {u v u1 v1 : V} {m : ℕ}, u ∈ A' ∪ B' → v ∈ A' ∪ B' →
        u ∉ A ∪ B → v ∉ A ∪ B → u ≠ v → G.Adj u u1 → G.Adj v v1 →
        HasPathIn G (A ∪ B) u1 v1 m → HasPathIn G (A' ∪ B') u v (m + 2) := by
      intro u v u1 v1 m hu' hv' huOut hvOut huv huu1 hvv1 ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩
      have huNotP : u ∉ P := fun hm => huOut (hPsub u hm)
      have hvNotP : v ∉ P := fun hm => hvOut (hPsub v hm)
      let Q1 := u :: P
      have hQ1p : IsSimplePath G Q1 := by
        refine ⟨List.nodup_cons.mpr ⟨huNotP, hPp.1⟩, ?_⟩
        cases P with
        | nil => contradiction
        | cons hd tl => change hd = u1 at hPhd; subst hd; exact List.isChain_cons_cons.mpr ⟨huu1, hPp.2⟩
      have hQ1ne : Q1 ≠ [] := by simp [Q1]
      have hQ1tl : Q1.getLast hQ1ne = v1 := by simpa [Q1, List.getLast_cons hPne] using hPtl
      have hvNotQ1 : v ∉ Q1 := fun hm => by
        rcases List.mem_cons.mp hm with rfl | hP
        · exact huv rfl
        · exact hvNotP hP
      let Q := Q1 ++ [v]
      refine ⟨Q, ⟨List.nodup_append.mpr ⟨hQ1p.1, List.nodup_singleton v, fun a ha b hb hab => hvNotQ1 ((List.mem_singleton.mp hb) ▸ hab ▸ ha)⟩, ?_⟩,
        fun z hz => ?_, by simp [Q, Q1, hPlen], by simp [Q], by simp [Q, Q1], by simp [Q]⟩
      · rw [Kopylov.isChain_iff_get]
        intro idx hidx; simp only [Q, List.length_append, List.length_singleton] at hidx
        by_cases h1 : idx + 1 < Q1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact (Kopylov.isChain_iff_get Q1).mp hQ1p.2 idx h1
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [show idx + 1 - Q1.length = 0 by omega, List.getElem_singleton]
          have : Q1[idx]'(by omega) = v1 := by rw [← hQ1tl, List.getLast_eq_getElem]; congr 1; omega
          rw [this]; exact hvv1.symm
      · rcases List.mem_append.mp hz with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | hP
          · exact hu'
          · exact hsub_old (hPsub z hP)
        · exact (List.mem_singleton.mp h2) ▸ hv'
    -- Helper: pick neighbor of `w ∈ Anew` in `B` distinct from `z` (and similarly `Bnew` in `A`)!
    have hnbr_Anew : ∀ {w : V} (hw : w ∈ Anew) (z : V), ∃ y ∈ B, y ≠ z ∧ G.Adj w y := by
      intro w hw z
      have h2 := (mem_filter.mp hw).2
      dsimp only [deg] at h2
      have hpos : 0 < ((B.filter (G.Adj w)).erase z).card := by
        by_cases hm : z ∈ B.filter (G.Adj w)
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      obtain ⟨hyz, hyf⟩ := mem_erase.mp hy
      exact ⟨y, (mem_filter.mp hyf).1, hyz, (mem_filter.mp hyf).2⟩
    have hnbr_Bnew : ∀ {w : V} (hw : w ∈ Bnew) (z : V), ∃ y ∈ A, y ≠ z ∧ G.Adj w y := by
      intro w hw z
      have h2 := (mem_filter.mp hw).2
      dsimp only [deg] at h2
      have hpos : 0 < ((A.filter (G.Adj w)).erase z).card := by
        by_cases hm : z ∈ A.filter (G.Adj w)
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      obtain ⟨hyz, hyf⟩ := mem_erase.mp hy
      exact ⟨y, (mem_filter.mp hyf).1, hyz, (mem_filter.mp hyf).2⟩
    -- Unify the 2 parity obligations into one helper on `(u, v, sameSide, ℓ)`:
    have hcore : ∀ u v : V, u ≠ v → ∀ ℓ, L + 2 ≤ ℓ → ℓ ≤ 2 * k - 1 →
        (((u ∈ A' ∧ v ∈ A') ∨ (u ∈ B' ∧ v ∈ B')) → ℓ % 2 = 0 → HasPathIn G (A' ∪ B') u v ℓ) ∧
        (((u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A')) → ℓ % 2 = 1 → HasPathIn G (A' ∪ B') u v ℓ) := by
      intro u v huv ℓ hlo hhi
      -- Symmetry helper: swap `u` and `v` via `HasPathIn.symm`!
      have hone_new_A : ∀ {x y : V} {m : ℕ}, x ∈ Anew → y ∈ A ∪ B → L + 1 ≤ m → m ≤ 2 * k - 1 →
          ((y ∈ A ∧ m % 2 = 0) ∨ (y ∈ B ∧ m % 2 = 1)) → HasPathIn G (A' ∪ B') x y m := by
        intro x y m hx hy hm_lo hm_hi hpar
        obtain ⟨b1, hb1B, hb1y, hxb1⟩ := hnbr_Anew hx y
        have hxOut : x ∉ A ∪ B := (mem_sdiff.mp (mem_filter.mp hx).1).2
        have hx' : x ∈ A' ∪ B' := mem_union_left _ (mem_union_right _ hx)
        have hpath_old : HasPathIn G (A ∪ B) b1 y (m - 1) := by
          rcases hpar with ⟨hyA, hev⟩ | ⟨hyB, hodd⟩
          · exact (hpaths b1 (mem_union_right _ hb1B) y hy hb1y (m - 1) (by omega) (by omega)).2 (.inr ⟨hb1B, hyA⟩) (by omega)
          · exact (hpaths b1 (mem_union_right _ hb1B) y hy hb1y (m - 1) (by omega) (by omega)).1 (.inr ⟨hb1B, hyB⟩) (by omega)
        have := hprepend hx' hxOut hxb1 hpath_old
        rwa [show m - 1 + 1 = m by omega] at this
      have hone_new_B : ∀ {x y : V} {m : ℕ}, x ∈ Bnew → y ∈ A ∪ B → L + 1 ≤ m → m ≤ 2 * k - 1 →
          ((y ∈ B ∧ m % 2 = 0) ∨ (y ∈ A ∧ m % 2 = 1)) → HasPathIn G (A' ∪ B') x y m := by
        intro x y m hx hy hm_lo hm_hi hpar
        obtain ⟨a1, ha1A, ha1y, hxa1⟩ := hnbr_Bnew hx y
        have hxOut : x ∉ A ∪ B := (mem_sdiff.mp (mem_filter.mp hx).1).2
        have hx' : x ∈ A' ∪ B' := mem_union_right _ (mem_union_right _ hx)
        have hpath_old : HasPathIn G (A ∪ B) a1 y (m - 1) := by
          rcases hpar with ⟨hyB, hev⟩ | ⟨hyA, hodd⟩
          · exact (hpaths a1 (mem_union_left _ ha1A) y hy ha1y (m - 1) (by omega) (by omega)).2 (.inl ⟨ha1A, hyB⟩) (by omega)
          · exact (hpaths a1 (mem_union_left _ ha1A) y hy ha1y (m - 1) (by omega) (by omega)).1 (.inl ⟨ha1A, hyA⟩) (by omega)
        have := hprepend hx' hxOut hxa1 hpath_old
        rwa [show m - 1 + 1 = m by omega] at this
      constructor
      · -- Same side, even `ℓ`:
        intro hsame hev
        rcases hsame with ⟨huA', hvA'⟩ | ⟨huB', hvB'⟩
        · rcases mem_union.mp huA' with huA | huN <;> rcases mem_union.mp hvA' with hvA | hvN
          · exact ((hpaths u (mem_union_left _ huA) v (mem_union_left _ hvA) huv ℓ (by omega) hhi).1
              (.inl ⟨huA, hvA⟩) hev).mono hsub_old
          · exact (hone_new_A hvN (mem_union_left _ huA) (by omega) hhi (.inl ⟨huA, hev⟩)).symm
          · exact hone_new_A huN (mem_union_left _ hvA) (by omega) hhi (.inl ⟨hvA, hev⟩)
          · obtain ⟨b1, hb1B, b2, hb2B, hb12, hub1, hvb2⟩ := hpick_diff (mem_filter.mp huN).2 (mem_filter.mp hvN).2
            have hpo := (hpaths b1 (mem_union_right _ hb1B) b2 (mem_union_right _ hb2B) hb12 (ℓ - 2) (by omega) (by omega)).1
              (.inr ⟨hb1B, hb2B⟩) (by omega)
            have := hattach2 (mem_union_left _ huA') (mem_union_left _ hvA')
              (mem_sdiff.mp (mem_filter.mp huN).1).2 (mem_sdiff.mp (mem_filter.mp hvN).1).2 huv hub1 hvb2 hpo
            rwa [show ℓ - 2 + 2 = ℓ by omega] at this
        · rcases mem_union.mp huB' with huB | huN <;> rcases mem_union.mp hvB' with hvB | hvN
          · exact ((hpaths u (mem_union_right _ huB) v (mem_union_right _ hvB) huv ℓ (by omega) hhi).1
              (.inr ⟨huB, hvB⟩) hev).mono hsub_old
          · exact (hone_new_B hvN (mem_union_right _ huB) (by omega) hhi (.inl ⟨huB, hev⟩)).symm
          · exact hone_new_B huN (mem_union_right _ hvB) (by omega) hhi (.inl ⟨hvB, hev⟩)
          · obtain ⟨a1, ha1A, a2, ha2A, ha12, hua1, hva2⟩ := hpick_diff (mem_filter.mp huN).2 (mem_filter.mp hvN).2
            have hpo := (hpaths a1 (mem_union_left _ ha1A) a2 (mem_union_left _ ha2A) ha12 (ℓ - 2) (by omega) (by omega)).1
              (.inl ⟨ha1A, ha2A⟩) (by omega)
            have := hattach2 (mem_union_right _ huB') (mem_union_right _ hvB')
              (mem_sdiff.mp (mem_filter.mp huN).1).2 (mem_sdiff.mp (mem_filter.mp hvN).1).2 huv hua1 hva2 hpo
            rwa [show ℓ - 2 + 2 = ℓ by omega] at this
      · -- Opposite sides, odd `ℓ`:
        intro hopp hodd
        rcases hopp with ⟨huA', hvB'⟩ | ⟨huB', hvA'⟩
        · rcases mem_union.mp huA' with huA | huN <;> rcases mem_union.mp hvB' with hvB | hvN
          · exact ((hpaths u (mem_union_left _ huA) v (mem_union_right _ hvB) huv ℓ (by omega) hhi).2
              (.inl ⟨huA, hvB⟩) hodd).mono hsub_old
          · exact (hone_new_B hvN (mem_union_left _ huA) (by omega) hhi (.inr ⟨huA, hodd⟩)).symm
          · exact hone_new_A huN (mem_union_right _ hvB) (by omega) hhi (.inr ⟨hvB, hodd⟩)
          · obtain ⟨b1, hb1B, _, hub1⟩ := hnbr_Anew huN u
            obtain ⟨a1, ha1A, _, hva1⟩ := hnbr_Bnew hvN v
            have hb1a1 : b1 ≠ a1 := fun e => Finset.disjoint_left.mp hdisj ha1A (e ▸ hb1B)
            have hpo := (hpaths b1 (mem_union_right _ hb1B) a1 (mem_union_left _ ha1A) hb1a1 (ℓ - 2) (by omega) (by omega)).2
              (.inr ⟨hb1B, ha1A⟩) (by omega)
            have := hattach2 (mem_union_left _ huA') (mem_union_right _ hvB')
              (mem_sdiff.mp (mem_filter.mp huN).1).2 (mem_sdiff.mp (mem_filter.mp hvN).1).2 huv hub1 hva1 hpo
            rwa [show ℓ - 2 + 2 = ℓ by omega] at this
        · rcases mem_union.mp huB' with huB | huN <;> rcases mem_union.mp hvA' with hvA | hvN
          · exact ((hpaths u (mem_union_right _ huB) v (mem_union_left _ hvA) huv ℓ (by omega) hhi).2
              (.inr ⟨huB, hvA⟩) hodd).mono hsub_old
          · exact (hone_new_A hvN (mem_union_right _ huB) (by omega) hhi (.inr ⟨huB, hodd⟩)).symm
          · exact hone_new_B huN (mem_union_left _ hvA) (by omega) hhi (.inr ⟨hvA, hodd⟩)
          · obtain ⟨a1, ha1A, _, hua1⟩ := hnbr_Bnew huN u
            obtain ⟨b1, hb1B, _, hvb1⟩ := hnbr_Anew hvN v
            have ha1b1 : a1 ≠ b1 := fun e => Finset.disjoint_left.mp hdisj ha1A (e ▸ hb1B)
            have hpo := (hpaths a1 (mem_union_left _ ha1A) b1 (mem_union_right _ hb1B) ha1b1 (ℓ - 2) (by omega) (by omega)).2
              (.inl ⟨ha1A, hb1B⟩) (by omega)
            have := hattach2 (mem_union_right _ huB') (mem_union_left _ hvA')
              (mem_sdiff.mp (mem_filter.mp huN).1).2 (mem_sdiff.mp (mem_filter.mp hvN).1).2 huv hua1 hvb1 hpo
            rwa [show ℓ - 2 + 2 = ℓ by omega] at this
    intro u _ v _ huv ℓ hlo hhi
    exact hcore u v huv ℓ hlo hhi
  exact ⟨hdisj_A'B', hIndA', hIndB', hno_both, hdeg_out, hpaths'⟩

/-- **Full-Order Seeded Bound (§4.7, `(10)`–`(11)`):**
If `|V| = 8k + 1` (`k ≥ 4`), `G` is `C_{2k+1}`-free with `α(G) ≤ 3k`, and `G` contains a seed,
then the twice-enlarged bipartite set `(A₂, B₂)` satisfies `4k ≤ |A₂ ∪ B₂| ≤ 6k - 2`
and `e(G) ≤ F_k(|A₂ ∪ B₂|)`. -/
theorem seeded_graph_bound {k : ℕ} (hk : 4 ≤ k)
    (hcardV : Fintype.card V = 8 * k + 1)
    (hnoC : ¬ HasC G univ (2 * k + 1))
    (halpha : AlphaLe G univ (3 * k))
    {A0 B0 : Finset V} (hseed : IsSeed G univ k A0 B0) :
    ∃ A2 B2 : Finset V, Disjoint A2 B2 ∧ Ind G A2 ∧ Ind G B2 ∧
      4 * k ≤ (A2 ∪ B2).card ∧ (A2 ∪ B2).card ≤ 6 * k - 2 ∧
      edges G univ ≤ Fk k 0 (A2 ∪ B2).card := by
  obtain ⟨_, _, hdisj0, hIndA0, hIndB0, h4k0, hpaths0⟩ := hseed
  have hA0_le : A0.card ≤ 3 * k := halpha A0 (subset_univ _) hIndA0
  have hB0_le : B0.card ≤ 3 * k := halpha B0 (subset_univ _) hIndB0
  have hS0_eq : (A0 ∪ B0).card = A0.card + B0.card := card_union_of_disjoint hdisj0
  have hA0_ge : k ≤ A0.card := by omega
  have hB0_ge : k ≤ B0.card := by omega
  -- Round 1 (`2k - 6 → 2k - 4`):
  obtain ⟨hdisj1, hIndA1, hIndB1, _, hdeg_out1, hpaths1⟩ :=
    seed_enlarge_step (G := G) hk (by omega) (by omega) hnoC hdisj0 hIndA0 hIndB0 hpaths0
  let A1new := (univ \ (A0 ∪ B0)).filter (fun w => 2 ≤ deg G B0 w)
  let B1new := (univ \ (A0 ∪ B0)).filter (fun w => 2 ≤ deg G A0 w)
  let A1 := A0 ∪ A1new
  let B1 := B0 ∪ B1new
  -- Round 2 (`2k - 4 → 2k - 2`):
  obtain ⟨hdisj2, hIndA2, hIndB2, _, hdeg_out2, hpaths2⟩ :=
    seed_enlarge_step (G := G) hk (by omega) (by omega) hnoC hdisj1 hIndA1 hIndB1 hpaths1
  let A2new := (univ \ (A1 ∪ B1)).filter (fun w => 2 ≤ deg G B1 w)
  let B2new := (univ \ (A1 ∪ B1)).filter (fun w => 2 ≤ deg G A1 w)
  let A2 := A1 ∪ A2new
  let B2 := B1 ∪ B2new
  -- Round 3 (independence only, `2k - 2`):
  have hpaths2' : HasAllPaths G A2 B2 (2 * k - 2) k := by
    have heq : 2 * k - 6 + 2 + 2 = 2 * k - 2 := by omega
    exact heq ▸ hpaths2
  obtain ⟨hdisj3, hIndA3, hIndB3, hno_both2, _, _⟩ :=
    seed_enlarge_step (G := G) hk (by omega) le_rfl hnoC hdisj2 hIndA2 hIndB2 hpaths2'
  let A3new := (univ \ (A2 ∪ B2)).filter (fun w => 2 ≤ deg G B2 w)
  let B3new := (univ \ (A2 ∪ B2)).filter (fun w => 2 ≤ deg G A2 w)
  let A3 := A2 ∪ A3new
  let B3 := B2 ∪ B3new
  change ∀ w ∈ univ \ (A2 ∪ B2), deg G A2 w = 0 ∨ deg G B2 w = 0 at hno_both2
  change ∀ w ∈ univ \ (A1 ∪ B1), deg G (A0 ∪ B0) w ≤ 1 at hdeg_out1
  change ∀ w ∈ univ \ (A2 ∪ B2), deg G (A1 ∪ B1) w ≤ 1 at hdeg_out2
  let S0 := A0 ∪ B0
  let S1 := A1 ∪ B1
  let S2 := A2 ∪ B2
  let Z := univ \ S2
  set s := S2.card
  set r := (8 * k + 1) - s
  have hA2_le : A2.card ≤ 3 * k := halpha A2 (subset_univ _) hIndA2
  have hB2_le : B2.card ≤ 3 * k := halpha B2 (subset_univ _) hIndB2
  have hS2_eq : s = A2.card + B2.card := card_union_of_disjoint hdisj2
  have hS0_sub1 : S0 ⊆ S1 := union_subset (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_right)
  have hS1_sub2 : S1 ⊆ S2 := union_subset (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_right)
  have hs_ge4k : 4 * k ≤ s := h4k0.trans (card_le_card (hS0_sub1.trans hS1_sub2))
  have hs_le6k : s ≤ 6 * k := by omega
  have hZ_card : Z.card = r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardV]
  -- Independent set bound in `Z`: `α(G[Z]) ≤ 6k - s`!
  have halphaZ : ∀ I : Finset V, I ⊆ Z → Ind G I → I.card ≤ 6 * k - s := by
    intro I hIZ hIndI
    let IA := I.filter (fun w => deg G A2 w = 0)
    let IB := I \ IA
    have hIA_ind : Ind G (A2 ∪ IA) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hxA | hxI <;> rcases mem_union.mp hy with hyA | hyI
      · exact hIndA2 x hxA y hyA hxy
      · have h0 := (mem_filter.mp hyI).2
        have : x ∈ A2.filter (G.Adj y) := mem_filter.mpr ⟨hxA, hxy.symm⟩
        have := card_pos.mpr ⟨x, this⟩; change 0 < deg G A2 y at this; omega
      · have h0 := (mem_filter.mp hxI).2
        have : y ∈ A2.filter (G.Adj x) := mem_filter.mpr ⟨hyA, hxy⟩
        have := card_pos.mpr ⟨y, this⟩; change 0 < deg G A2 x at this; omega
      · exact hIndI x (mem_filter.mp hxI).1 y (mem_filter.mp hyI).1 hxy
    have hIB_ind : Ind G (B2 ∪ IB) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hxB | hxI <;> rcases mem_union.mp hy with hyB | hyI
      · exact hIndB2 x hxB y hyB hxy
      · have hyZ : y ∈ univ \ (A2 ∪ B2) := hIZ (mem_sdiff.mp hyI).1
        have hnotA : deg G A2 y ≠ 0 := fun h0 => (mem_sdiff.mp hyI).2 (mem_filter.mpr ⟨(mem_sdiff.mp hyI).1, h0⟩)
        have h0 := (hno_both2 y hyZ).resolve_left hnotA
        have : x ∈ B2.filter (G.Adj y) := mem_filter.mpr ⟨hxB, hxy.symm⟩
        have := card_pos.mpr ⟨x, this⟩; change 0 < deg G B2 y at this; omega
      · have hxZ : x ∈ univ \ (A2 ∪ B2) := hIZ (mem_sdiff.mp hxI).1
        have hnotA : deg G A2 x ≠ 0 := fun h0 => (mem_sdiff.mp hxI).2 (mem_filter.mpr ⟨(mem_sdiff.mp hxI).1, h0⟩)
        have h0 := (hno_both2 x hxZ).resolve_left hnotA
        have : y ∈ B2.filter (G.Adj x) := mem_filter.mpr ⟨hyB, hxy⟩
        have := card_pos.mpr ⟨y, this⟩; change 0 < deg G B2 x at this; omega
      · exact hIndI x (mem_sdiff.mp hxI).1 y (mem_sdiff.mp hyI).1 hxy
    have hdA : Disjoint A2 IA := by
      rw [Finset.disjoint_left]; intro w hwA hwI
      exact (mem_sdiff.mp (hIZ (mem_filter.mp hwI).1)).2 (mem_union_left _ hwA)
    have hdB : Disjoint B2 IB := by
      rw [Finset.disjoint_left]; intro w hwB hwI
      exact (mem_sdiff.mp (hIZ (mem_sdiff.mp hwI).1)).2 (mem_union_right _ hwB)
    have h1 := halpha (A2 ∪ IA) (subset_univ _) hIA_ind
    have h2 := halpha (B2 ∪ IB) (subset_univ _) hIB_ind
    rw [card_union_of_disjoint hdA] at h1
    rw [card_union_of_disjoint hdB] at h2
    have h3 : IA.card + IB.card = I.card := by
      have := card_sdiff_add_card_eq_card (filter_subset (s := I) (p := fun w => deg G A2 w = 0))
      change IB.card + IA.card = I.card at this; omega
    omega
  -- Prove `(10)`: `s ≤ 6 * k - 2`!
  have hs_le : s ≤ 6 * k - 2 := by
    by_contra hgt
    by_cases h6k : s = 6 * k
    · obtain ⟨w, hwZ⟩ := card_pos.mp (by omega : 0 < Z.card)
      have := halphaZ {w} (singleton_subset_iff.mpr hwZ) (by simp [Ind])
      simp at this; omega
    · have hs1 : s = 6 * k - 1 := by omega
      -- `α(G[Z]) ≤ 1`, so `Z` is a clique of size `2k + 2 ≥ 2k + 1`, containing `C_{2k+1}`!
      have hclique : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → G.Adj x y := by
        intro x hx y hy hxy
        by_contra hna
        have hI : Ind G ({x, y} : Finset V) := by
          intro a ha b hb hab
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab.ne rfl
          · exact hna hab
          · exact hna hab.symm
          · exact hab.ne rfl
        have hle := halphaZ {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) hI
        rw [card_pair hxy] at hle; omega
      have hZge : 2 * k + 1 ≤ Z.card := by omega
      obtain ⟨T, hTZ, hTcard⟩ := exists_subset_card_eq hZge
      let emb := T.equivFinOfCardEq hTcard
      let f : Fin (2 * k + 1) → V := fun i => (emb.symm i).val
      apply hnoC
      refine ⟨f, ⟨?_, fun _ => mem_univ _, ?_⟩⟩
      · intro a b hab; exact emb.symm.injective (Subtype.ext hab)
      · intro i
        apply hclique (f i) (hTZ (emb.symm i).prop) (f (step i)) (hTZ (emb.symm (step i)).prop)
        intro heq
        have hst : i = step i := emb.symm.injective (Subtype.ext heq)
        have hval := congrArg Fin.val hst
        dsimp [step] at hval
        by_cases hlast : i.val + 1 = 2 * k + 1
        · rw [hlast, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] at hval; omega
  -- Now prove `(11)`: `edges G univ ≤ Fk k 0 s`!
  set v := (S2 \ S1).card
  have hv_le : v ≤ s - 4 * k := by
    have h1 := card_sdiff_of_subset hS1_sub2
    have h2 : 4 * k ≤ S1.card := h4k0.trans (card_le_card hS0_sub1)
    omega
  have hv_eq : v = A2new.card + B2new.card := by
    have hdisj_2n : Disjoint A2new B2new := hdisj2.mono subset_union_right subset_union_right
    have heq : S2 \ S1 = A2new ∪ B2new := by
      ext w; simp only [S2, S1, A2, B2, mem_sdiff, mem_union]
      constructor
      · rintro ⟨(hA1 | hAn) | (hB1 | hBn), hnot⟩
        · exact absurd (.inl hA1) hnot
        · exact .inl hAn
        · exact absurd (.inr hB1) hnot
        · exact .inr hBn
      · rintro (hAn | hBn)
        · exact ⟨.inl (.inr hAn), fun hm => (mem_sdiff.mp (mem_filter.mp hAn).1).2 (mem_union.mpr hm)⟩
        · exact ⟨.inr (.inr hBn), fun hm => (mem_sdiff.mp (mem_filter.mp hBn).1).2 (mem_union.mpr hm)⟩
    rw [← card_union_of_disjoint hdisj_2n, ← heq]
  -- Term 1: `edges G S2 + (k - 1) * v ≤ s * s / 4`!
  have hE_S2 : edges G S2 + (k - 1) * v ≤ s * s / 4 := by
    have hS2_cross : edges G S2 = crossEdges G A2 B2 := by
      rw [split_edges G hdisj2, no_edges G hIndA2, no_edges G hIndB2, zero_add, zero_add]
    rw [hS2_cross]
    have hfilter_add : ∀ {α : Type} [DecidableEq α] (U : Finset α) (P : α → Prop)
        [DecidablePred P] [DecidablePred (fun x => ¬ P x)],
        (U.filter P).card + (U.filter (fun x => ¬ P x)).card = U.card := by
      intro α _ U P _ _
      rw [← card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)]
      congr 1; ext x; simp only [mem_union, mem_filter]; tauto
    -- Count non-edges in `A2 ×ˢ B2`:
    let nonE := (A2 ×ˢ B2).filter (fun p => ¬ G.Adj p.1 p.2)
    have hsum_AB : crossEdges G A2 B2 + nonE.card = A2.card * B2.card := by
      unfold crossEdges
      have := hfilter_add (A2 ×ˢ B2) (fun p => G.Adj p.1 p.2)
      rwa [card_product] at this
    -- Non-edges in `(A2new ×ˢ B0)` and `(A0 ×ˢ B2new)` are disjoint subsets of `nonE`!
    let N1 := (A2new ×ˢ B0).filter (fun p => ¬ G.Adj p.1 p.2)
    let N2 := (A0 ×ˢ B2new).filter (fun p => ¬ G.Adj p.1 p.2)
    have hN1_sub : N1 ⊆ nonE := by
      intro p hp; obtain ⟨hp', hna⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_right _ (mem_product.mp hp').1,
        mem_union_left _ (mem_union_left _ (mem_product.mp hp').2)⟩, hna⟩
    have hN2_sub : N2 ⊆ nonE := by
      intro p hp; obtain ⟨hp', hna⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ (mem_union_left _ (mem_product.mp hp').1),
        mem_union_right _ (mem_product.mp hp').2⟩, hna⟩
    have hdisj_N : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hp1 : p.1 ∈ A2new := (mem_product.mp (mem_filter.mp h1).1).1
      have hp2 : p.1 ∈ A0 := (mem_product.mp (mem_filter.mp h2).1).1
      exact (mem_sdiff.mp (mem_filter.mp hp1).1).2 (mem_union_left _ (mem_union_left _ hp2))
    have hN1_card : A2new.card * (k - 1) ≤ N1.card := by
      have hbij : N1.card = ∑ w ∈ A2new, (B0.filter (fun b => ¬ G.Adj w b)).card := by
        have hbi : N1 = A2new.biUnion (fun w => (B0.filter (fun b => ¬ G.Adj w b)).map
            ⟨fun b => (w, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          ext ⟨x, y⟩; simp only [N1, mem_filter, mem_product, mem_biUnion, mem_map]
          constructor
          · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨x, hx, y, ⟨hy, hna⟩, rfl⟩
          · rintro ⟨x', hx', y', ⟨hy', hna⟩, heq⟩
            have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
            subst h1 h2; exact ⟨⟨hx', hy'⟩, hna⟩
        rw [hbi, card_biUnion]
        · exact sum_congr rfl fun _ _ => card_map _
        · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, e1⟩ := mem_map.mp h1; obtain ⟨_, _, e2⟩ := mem_map.mp h2
          exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
      rw [hbij]
      calc A2new.card * (k - 1) = ∑ _ ∈ A2new, (k - 1) := by simp
        _ ≤ ∑ w ∈ A2new, (B0.filter (fun b => ¬ G.Adj w b)).card := by
            refine sum_le_sum fun w hw => ?_
            have hwOut1 : w ∈ univ \ (A1 ∪ B1) := (mem_filter.mp hw).1
            have hle1 : deg G B0 w ≤ 1 := (deg_mono G subset_union_right w).trans (hdeg_out1 w hwOut1)
            have htot := hfilter_add B0 (fun b => G.Adj w b)
            have heq : (B0.filter (fun b => G.Adj w b)).card = deg G B0 w := rfl
            omega
    have hN2_card : B2new.card * (k - 1) ≤ N2.card := by
      have hbij : N2.card = ∑ w ∈ B2new, (A0.filter (fun a => ¬ G.Adj a w)).card := by
        have hbi : N2 = B2new.biUnion (fun w => (A0.filter (fun a => ¬ G.Adj a w)).map
            ⟨fun a => (a, w), fun _ _ h => (Prod.mk.inj h).1⟩) := by
          ext ⟨x, y⟩; simp only [N2, mem_filter, mem_product, mem_biUnion, mem_map]
          constructor
          · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨y, hy, x, ⟨hx, hna⟩, rfl⟩
          · rintro ⟨y', hy', x', ⟨hx', hna⟩, heq⟩
            have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
            subst h1 h2; exact ⟨⟨hx', hy'⟩, hna⟩
        rw [hbi, card_biUnion]
        · exact sum_congr rfl fun _ _ => card_map _
        · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, e1⟩ := mem_map.mp h1; obtain ⟨_, _, e2⟩ := mem_map.mp h2
          exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
      rw [hbij]
      calc B2new.card * (k - 1) = ∑ _ ∈ B2new, (k - 1) := by simp
        _ ≤ ∑ w ∈ B2new, (A0.filter (fun a => ¬ G.Adj a w)).card := by
            refine sum_le_sum fun w hw => ?_
            have hwOut1 : w ∈ univ \ (A1 ∪ B1) := (mem_filter.mp hw).1
            have hle1 : deg G A0 w ≤ 1 := (deg_mono G subset_union_left w).trans (hdeg_out1 w hwOut1)
            have htot := hfilter_add A0 (fun a => G.Adj a w)
            have heq : (A0.filter (fun a => G.Adj a w)).card = deg G A0 w := by
              rw [deg]; congr 1; ext a; simp [SimpleGraph.adj_comm]
            omega
    have hnonE_ge : (k - 1) * v ≤ nonE.card := by
      have h1 : N1.card + N2.card ≤ nonE.card := by
        rw [← card_union_of_disjoint hdisj_N]; exact card_le_card (union_subset hN1_sub hN2_sub)
      have : (k - 1) * v = A2new.card * (k - 1) + B2new.card * (k - 1) := by rw [hv_eq]; ring
      omega
    have hAB_le : 4 * (A2.card * B2.card) ≤ s * s := by
      have : (A2.card : ℤ) + B2.card = s := by exact_mod_cast hS2_eq.symm
      nlinarith [sq_nonneg ((A2.card : ℤ) - B2.card)]
    omega
  -- Term 2: `crossEdges G Z S2 ≤ r + (6 * k - s) * v`!
  have hE_cut : crossEdges G Z S2 ≤ r + (6 * k - s) * v := by
    let Zqual := Z.filter (fun w => 2 ≤ deg G S2 w)
    let Zrest := Z \ Zqual
    have hZqual_sub : Zqual ⊆ A3new ∪ B3new := by
      intro w hw
      obtain ⟨hwZ, h2⟩ := mem_filter.mp hw
      have hdisj2' : Disjoint A2 B2 := hdisj2
      rw [deg_union G hdisj2'] at h2
      rcases hno_both2 w hwZ with h0 | h0
      · exact mem_union_left _ (mem_filter.mpr ⟨hwZ, by omega⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hwZ, by omega⟩)
    have hZqual_le : Zqual.card ≤ 6 * k - s := by
      have hA3_le : A3.card ≤ 3 * k := halpha A3 (subset_univ _) hIndA3
      have hB3_le : B3.card ≤ 3 * k := halpha B3 (subset_univ _) hIndB3
      have hdisj_A2n : Disjoint A2 A3new := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_union_left _ h1)
      have hdisj_B2n : Disjoint B2 B3new := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_union_right _ h1)
      have hA3c : A3.card = A2.card + A3new.card := card_union_of_disjoint hdisj_A2n
      have hB3c : B3.card = B2.card + B3new.card := card_union_of_disjoint hdisj_B2n
      have h1 := (card_le_card hZqual_sub).trans (card_union_le A3new B3new)
      omega
    have hdisj_Z : Disjoint Zqual Zrest := disjoint_sdiff
    have hunion_Z : Zqual ∪ Zrest = Z := union_sdiff_of_subset (filter_subset _ _)
    rw [← hunion_Z, crossEdges_union_left G hdisj_Z]
    have h1 : crossEdges G Zrest S2 ≤ Zrest.card * 1 := by
      apply cut_bound G; intro w hw
      by_contra hgt; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, by omega⟩)
    have h2 : crossEdges G Zqual S2 ≤ Zqual.card * (1 + v) := by
      apply cut_bound G; intro w hw
      have hwZ : w ∈ Z := (mem_filter.mp hw).1
      have hle1 : deg G S1 w ≤ 1 := hdeg_out2 w hwZ
      have hadd := deg_add G hS1_sub2 w
      have hdiff : S2.card - S1.card = v := (card_sdiff_of_subset hS1_sub2).symm
      omega
    have hcard_Z : Zqual.card + Zrest.card = r := by
      rw [← card_union_of_disjoint hdisj_Z, hunion_Z, hZ_card]
    have hmul : Zqual.card * v ≤ (6 * k - s) * v := Nat.mul_le_mul_right v hZqual_le
    nlinarith
  -- Term 3: `edges G Z ≤ fg k r` (by Füredi–Gunderson)!
  have hE_Z : edges G Z ≤ fg k r := by
    rw [← hZ_card]
    exact furedi_gunderson_odd (by omega) (fun hc => hnoC (hc.mono (subset_univ _)))
  -- Combine Terms 1, 2, 3 into `Fk k 0 s`!
  have hsplit := split_sub G (subset_univ S2)
  change edges G univ = edges G S2 + edges G Z + crossEdges G Z S2 at hsplit
  refine ⟨A2, B2, hdisj2, hIndA2, hIndB2, hs_ge4k, hs_le, ?_⟩
  have hs_ne : s ≠ 0 := by omega
  change edges G univ ≤ Fk k 0 s
  dsimp only [Fk]
  rw [if_neg hs_ne]
  change edges G univ ≤ s * s / 4 + r + fg k r + (5 * k + 1 - s) * (s - 4 * k)
  by_cases h5k : s ≤ 5 * k + 1
  · have hlin : (6 * k - s) * v - (k - 1) * v = (5 * k + 1 - s) * v := by
      rw [← Nat.sub_mul]; congr 1; omega
    have hle_v : (5 * k + 1 - s) * v ≤ (5 * k + 1 - s) * (s - 4 * k) :=
      Nat.mul_le_mul_left _ hv_le
    have hge_sub : (k - 1) * v ≤ (6 * k - s) * v := Nat.mul_le_mul_right v (by omega)
    omega
  · have hge_sub : (6 * k - s) * v ≤ (k - 1) * v := Nat.mul_le_mul_right v (by omega)
    omega

end Enlargement

/-! ## 2. Eight-Label Lemma & 3-Color Coupling (§4.8) -/

/-- **Main Coupling Theorem (§4.8):**
For `k ≥ 4`, if every seed-free `C_{2k+1}`-free graph on `N = 8k + 1` vertices with `α ≤ 3k`
has `≤ M_N` edges, and every admissible triple `(s₀, s₁, s₂)` (`s_i ∈ {0} ∪ [4k, 6k - 2]`,
`s₀ + s₁ + s₂ ≤ 2N + 8`) satisfies `F_k(s₀) + F_k(s₁) + F_k(s₂) < 4kN`,
then no `C_{2k+1}`-free 3-coloring of `K_N` can have `α(c i) ≤ 3k` for all 3 colors. -/
theorem coupling_contradiction {k M_N : ℕ} (hk : 4 ≤ k)
    {c : Fin 3 → SimpleGraph (Fin (8 * k + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * k + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * k))
    (hM_N : ∀ i : Fin 3, SeedFree (c i) univ k → edges (c i) univ ≤ M_N)
    (hQ : ∀ s0 s1 s2 : ℕ,
      (s0 = 0 ∨ (4 * k ≤ s0 ∧ s0 ≤ 6 * k - 2)) →
      (s1 = 0 ∨ (4 * k ≤ s1 ∧ s1 ≤ 6 * k - 2)) →
      (s2 = 0 ∨ (4 * k ≤ s2 ∧ s2 ≤ 6 * k - 2)) →
      s0 + s1 + s2 ≤ 2 * (8 * k + 1) + 8 →
      Fk k M_N s0 + Fk k M_N s1 + Fk k M_N s2 < 4 * k * (8 * k + 1)) :
    False := by
  let N := 8 * k + 1
  -- For each color `i : Fin 3`, pick `(A i, B i)` (empty if seed-free, twice-enlarged if seeded)!
  have hchoose : ∀ i : Fin 3, ∃ A B : Finset (Fin N),
      Disjoint A B ∧ Ind (c i) A ∧ Ind (c i) B ∧
      ((A ∪ B).card = 0 ∨ (4 * k ≤ (A ∪ B).card ∧ (A ∪ B).card ≤ 6 * k - 2)) ∧
      edges (c i) univ ≤ Fk k M_N (A ∪ B).card := by
    intro i
    by_cases hsf : SeedFree (c i) univ k
    · exact ⟨∅, ∅, disjoint_empty_left _, by simp [Ind], by simp [Ind], .inl (by simp),
        by simpa [Fk] using hM_N i hsf⟩
    · have hex : ∃ A0 B0, IsSeed (c i) univ k A0 B0 := by
        unfold SeedFree at hsf; push Not at hsf; exact hsf
      obtain ⟨A0, B0, hseed⟩ := hex
      obtain ⟨A2, B2, hd2, hIA, hIB, hlo, hhi, hedges⟩ :=
        seeded_graph_bound hk (Fintype.card_fin N) (hnoC i) (halpha i) hseed
      refine ⟨A2, B2, hd2, hIA, hIB, .inr ⟨hlo, hhi⟩, ?_⟩
      have hne : (A2 ∪ B2).card ≠ 0 := by omega
      simpa [Fk, hne] using hedges
  choose A B hdisj hIndA hIndB hrange hedges using hchoose
  let S : Fin 3 → Finset (Fin N) := fun i => A i ∪ B i
  -- **Eight-Label Lemma:** `|S 0 ∩ S 1 ∩ S 2| ≤ 8`!
  let Triple := S 0 ∩ S 1 ∩ S 2
  have hTriple_le8 : Triple.card ≤ 8 := by
    let lbl : Fin N → Bool × Bool × Bool :=
      fun x => (decide (x ∈ A 0), decide (x ∈ A 1), decide (x ∈ A 2))
    have hinj : Set.InjOn lbl (Triple : Set (Fin N)) := by
      intro x hx y hy hxy
      by_contra hne
      have htop : (⊤ : SimpleGraph (Fin N)).Adj x y := hne
      rw [hc.1, SimpleGraph.iSup_adj] at htop
      obtain ⟨i, hadj⟩ := htop
      have hxS : x ∈ S i := by
        fin_cases i
        · exact (mem_inter.mp (mem_inter.mp hx).1).1
        · exact (mem_inter.mp (mem_inter.mp hx).1).2
        · exact (mem_inter.mp hx).2
      have hyS : y ∈ S i := by
        fin_cases i
        · exact (mem_inter.mp (mem_inter.mp hy).1).1
        · exact (mem_inter.mp (mem_inter.mp hy).1).2
        · exact (mem_inter.mp hy).2
      have hsame_bit : decide (x ∈ A i) = decide (y ∈ A i) := by
        fin_cases i
        · exact (Prod.mk.inj hxy).1
        · exact (Prod.mk.inj (Prod.mk.inj hxy).2).1
        · exact (Prod.mk.inj (Prod.mk.inj hxy).2).2
      by_cases hxA : x ∈ A i
      · have hyA : y ∈ A i := of_decide_eq_true (hsame_bit.symm.trans (decide_eq_true hxA))
        exact hIndA i x hxA y hyA hadj
      · have hyNotA : y ∉ A i := fun hyA => hxA (of_decide_eq_true (hsame_bit.trans (decide_eq_true hyA)))
        have hxB : x ∈ B i := (mem_union.mp hxS).resolve_left hxA
        have hyB : y ∈ B i := (mem_union.mp hyS).resolve_left hyNotA
        exact hIndB i x hxB y hyB hadj
    have hcard := card_le_card_of_injOn lbl (fun _ _ => mem_univ _) hinj
    simpa using hcard
  -- Double counting `(12)`: `(S 0).card + (S 1).card + (S 2).card ≤ 2 * N + 8`!
  have hsum_s : (S 0).card + (S 1).card + (S 2).card ≤ 2 * N + 8 := by
    have hpt : ∀ x : Fin N,
        (if x ∈ S 0 then 1 else 0) + (if x ∈ S 1 then 1 else 0) + (if x ∈ S 2 then 1 else 0) ≤
        2 + (if x ∈ Triple then 1 else 0) := by
      intro x
      by_cases h0 : x ∈ S 0 <;> by_cases h1 : x ∈ S 1 <;> by_cases h2 : x ∈ S 2 <;>
        simp [Triple, h0, h1, h2]
    have hsum := sum_le_sum (s := (univ : Finset (Fin N))) (fun x _ => hpt x)
    simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, filter_mem_eq_inter, univ_inter] at hsum
    omega
  -- Total edges across the 3 colors equal `4 * k * N`!
  have hsum_edges : edges (c 0) univ + edges (c 1) univ + edges (c 2) univ = 4 * k * N := by
    have htot_ord : orderedEdgesIn (c 0) univ + orderedEdgesIn (c 1) univ + orderedEdgesIn (c 2) univ =
        orderedEdgesIn (⊤ : SimpleGraph (Fin N)) univ := by
      unfold orderedEdgesIn
      let E (i : Fin 3) := ((univ ×ˢ univ : Finset (Fin N × Fin N)).filter (fun p => (c i).Adj p.1 p.2))
      have hd01 : Disjoint (E 0) (E 1) := by
        rw [Finset.disjoint_left]; intro p h0 h1
        exact (hc.2 0 1 (by decide)).le_bot (⟨(mem_filter.mp h0).2, (mem_filter.mp h1).2⟩ : (c 0 ⊓ c 1).Adj p.1 p.2)
      have hd02 : Disjoint (E 0) (E 2) := by
        rw [Finset.disjoint_left]; intro p h0 h2
        exact (hc.2 0 2 (by decide)).le_bot (⟨(mem_filter.mp h0).2, (mem_filter.mp h2).2⟩ : (c 0 ⊓ c 2).Adj p.1 p.2)
      have hd12 : Disjoint (E 1) (E 2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (hc.2 1 2 (by decide)).le_bot (⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩ : (c 1 ⊓ c 2).Adj p.1 p.2)
      have hunion : E 0 ∪ E 1 ∪ E 2 = (univ ×ˢ univ).filter (fun p => (⊤ : SimpleGraph (Fin N)).Adj p.1 p.2) := by
        ext ⟨x, y⟩; simp only [E, mem_union, mem_filter, mem_product, mem_univ, true_and]
        rw [hc.1, SimpleGraph.iSup_adj]
        constructor
        · rintro ((h | h) | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
        · rintro ⟨i, hi⟩; fin_cases i
          · exact .inl (.inl hi)
          · exact .inl (.inr hi)
          · exact .inr hi
      rw [← hunion, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
          card_union_of_disjoint hd01]
    have htop_ord : orderedEdgesIn (⊤ : SimpleGraph (Fin N)) univ = N * (N - 1) := by
      rw [← double, ← sum_deg_eq_two_edges]
      have hdeg_top : ∀ x : Fin N, deg (⊤ : SimpleGraph (Fin N)) univ x = N - 1 := by
        intro x
        have heq : (univ : Finset (Fin N)).filter (fun y => (⊤ : SimpleGraph (Fin N)).Adj x y) = univ.erase x := by
          ext y; simp [ne_comm]
        rw [deg, heq, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
      rw [sum_congr rfl (fun x _ => hdeg_top x), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h0 := double (c 0) univ
    have h1 := double (c 1) univ
    have h2 := double (c 2) univ
    have hN : N * (N - 1) = 2 * (4 * k * N) := by dsimp only [N]; simp only [Nat.add_sub_cancel]; ring
    omega
  have hQ_lt := hQ (S 0).card (S 1).card (S 2).card (hrange 0) (hrange 1) (hrange 2) hsum_s
  have he0 := hedges 0
  have he1 := hedges 1
  have he2 := hedges 2
  dsimp only [S, N] at hsum_edges hQ_lt
  omega

end OddTail556
