module

public import Erdos556Lib.OddTailGadgetCore

@[expose] public section

/-!
# OddTailGadgetBuild — Constructions I (`t = 1`, `t ≥ 2`), II (`t = 1, j = 1`), and III (`t = 0`)

Constructs `AdjGadget` instances for all 4 cases of Part IV §4.3:
1. `path_edges_ge`, `tf_path_deg_le`, `build_odd_gadget` (shared odd-case engine).
2. `build_gadget_I_tri` (ordinary & high triangle pivots).
3. `build_gadget_I_ge2` (shortest odd cycle `2t + 1`, `t ≥ 2`).
4. `build_gadget_II` (mixed triangle / non-triangle vertex).
5. `build_gadget_III` (bipartite seed-free graph on `n ≥ 4k`).
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

section BuildHelpers
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A simple path on `m` vertices contains at least `m - 1` edges inside its vertex set. -/
lemma path_edges_ge {L : List V} (hLp : IsSimplePath G L) :
    L.length - 1 ≤ edges G L.toFinset := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      have hnd := List.nodup_cons.mp hLp.1
      have hch := List.isChain_cons_cons.mp hLp.2
      have ha_not : a ∉ (b :: r).toFinset := by simpa using hnd.1
      have hsub : (a :: b :: r).toFinset = insert a (b :: r).toFinset := by
        ext x; simp
      rw [hsub, erase_edges G (mem_insert_self a _), erase_insert ha_not]
      have hdeg1 : 1 ≤ deg G (insert a (b :: r).toFinset) a :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_insert_of_mem (by simp), hch.1⟩⟩
      have hih := ih ⟨hnd.2, hch.2⟩
      simp only [List.length_cons] at hih ⊢
      omega

/-- In a triangle-free graph on `S`, any vertex `u ∈ S` has at most `(L.length + 1) / 2`
neighbors on any simple path `L` in `S`. -/
lemma tf_path_deg_le {S : Finset V} (htf : ¬ HasC G S 3)
    {L : List V} (hLp : IsSimplePath G L) (hLsub : ∀ w ∈ L, w ∈ S)
    {u : V} (hu : u ∈ S) :
    deg G L.toFinset u ≤ (L.length + 1) / 2 := by
  let A := (range L.length).filter (fun i => ∃ hi : i < L.length, G.Adj u (L[i]'hi))
  have hdeg_eq : deg G L.toFinset u = A.card := by
    rw [deg]
    refine card_bij (fun w _ => L.idxOf w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwL, hadj⟩ := mem_filter.mp hw
      have hlt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hwL)
      refine mem_filter.mpr ⟨mem_range.mpr hlt, hlt, ?_⟩
      rwa [List.getElem_idxOf hlt]
    · intro w1 h1 w2 h2 heq
      have hl1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (mem_filter.mp h1).1)
      have hl2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (mem_filter.mp h2).1)
      rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]; congr 1
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := mem_filter.mp hi
      have hidx : L.idxOf (L[i]'hlt) = i := by
        have hlt' := List.idxOf_lt_length_of_mem (List.getElem_mem hlt)
        exact (hLp.1.getElem_inj_iff).mp (List.getElem_idxOf hlt')
      exact ⟨L[i]'hlt, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩, hidx⟩
  rw [hdeg_eq]
  have hcap : A.card ≤ Qcap L.length 2 1 := by
    apply card_le_Qcap_of_forbid_dist (D := 1) le_rfl (by omega) (filter_subset _ _)
    intro i hi j hj hij ⟨_, hle1⟩
    have hji : j = i + 1 := by omega
    obtain ⟨_, hi_lt, hadji⟩ := mem_filter.mp hi
    obtain ⟨_, hj_lt, hadjj⟩ := mem_filter.mp hj
    have hadjL : G.Adj (L[i]'hi_lt) (L[j]'hj_lt) := by
      have := (Kopylov.isChain_iff_get L).mp hLp.2 i (by omega)
      convert this using 2
    apply htf
    let f3 : Fin 3 → V := ![u, L[i]'hi_lt, L[j]'hj_lt]
    refine ⟨f3, ⟨?_, ?_, ?_⟩⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f3] at hab ⊢ <;>
        first | exact absurd hab hadji.ne | exact absurd hab hadjj.ne
              | exact absurd hab.symm hadji.ne | exact absurd hab.symm hadjj.ne
              | exact absurd hab hadjL.ne | exact absurd hab.symm hadjL.ne
    · intro a; fin_cases a <;> simp [f3, hu, hLsub _ (List.getElem_mem _)]
    · intro a; fin_cases a
      · exact hadji
      · exact hadjL
      · exact hadjj.symm
  have hq : Qcap L.length 2 1 = (L.length + 1) / 2 := by
    unfold Qcap; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, one_mul]; omega
  omega

/-- Vertex `u` belongs to a triangle inside `S`. -/
def OnTriangle (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  ∃ x ∈ S, ∃ w ∈ S, G.Adj u x ∧ G.Adj u w ∧ G.Adj x w

lemma hasC3_of_onTriangle {S : Finset V} {u : V} (hu : u ∈ S) (h : OnTriangle G S u) :
    HasC G S 3 := by
  obtain ⟨x, hx, w, hw, hux, huw, hxw⟩ := h
  let f3 : Fin 3 → V := ![u, x, w]
  refine ⟨f3, ⟨?_, ?_, ?_⟩⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f3] at hab ⊢ <;>
      first | exact absurd hab hux.ne | exact absurd hab huw.ne
            | exact absurd hab.symm hux.ne | exact absurd hab.symm huw.ne
            | exact absurd hab hxw.ne | exact absurd hab.symm hxw.ne
  · intro a; fin_cases a <;> simp [f3, hu, hx, hw]
  · intro a; fin_cases a
    · exact hux
    · exact hxw
    · exact huw.symm

lemma onTriangle_of_hasC3 {S : Finset V} (h : HasC G S 3) :
    ∃ u ∈ S, OnTriangle G S u := by
  obtain ⟨f, cf⟩ := h
  exact ⟨f 0, cf.mem 0, f 1, cf.mem 1, f 2, cf.mem 2, cf.adj 0, (cf.adj 2).symm, cf.adj 1⟩

/-- Shared constructor for all odd-case adjustable gadgets (`t > 0`: I `t = 1`, I `t ≥ 2`, II). -/
lemma build_odd_gadget {S : Finset V} {k t j H h : ℕ}
    (ht_pos : 1 ≤ t) (hH : 4 ≤ H) (hh : h = H ∨ h = H + 1)
    (hnoC : ¬ HasC G S (2 * k + 1))
    {x v : V} {D_init L : Finset V} {Z Init1 Init2 : List V}
    (hD_sub : D_init ⊆ S) (hx_mem : x ∈ S) (hx_notD : x ∉ D_init) (hv_mem : v ∈ D_init)
    (hD_card : D_init.card = 2 * t + j) (hD_edges : 2 * t - 1 + j ≤ edges G D_init)
    (hL_adj : ∀ w ∈ L, G.Adj v w)
    (hI1_p : IsSimplePath G Init1) (hI1_sub : ∀ w ∈ Init1, w ∈ insert x D_init)
    (hI1_len : Init1.length = t + j + 1) (hI1_ne : Init1 ≠ [])
    (hI1_hd : Init1.head hI1_ne = x) (hI1_tl : Init1.getLast hI1_ne = v)
    (hI2_p : IsSimplePath G Init2) (hI2_sub : ∀ w ∈ Init2, w ∈ insert x D_init)
    (hI2_len : Init2.length = t + j + 2) (hI2_ne : Init2 ≠ [])
    (hI2_hd : Init2.head hI2_ne = x) (hI2_tl : Init2.getLast hI2_ne = v)
    (hZ_p : IsSimplePath G Z) (hZ_sub : ∀ w ∈ Z, w ∈ S) (hZ_len : Z.length = h + 1)
    (hZ_disj : Disjoint (insert x D_init) Z.toFinset)
    (hZ0 : Z[0]'(by omega) ∈ L) (hZh : Z[h]'(by omega) ∈ L)
    (hZ_gap : ∀ i (hi : i + 1 < Z.length), Z[i]'(by omega) ∈ L ∨ Z[i + 1]'hi ∈ L)
    (hno_tri : t ≠ 1 → ¬ HasC G S 3)
    (hres_ge2 : 2 ≤ t → ∀ w ∈ S \ (D_init ∪ Z.dropLast.toFinset), deg G D_init w ≤ 2) :
    Nonempty (AdjGadget G S k t j H h (2 * k + 1)) := by
  have ht0 : t ≠ 0 := by omega
  let b := Z[h]'(by omega)
  have hx_notZ : x ∉ Z := fun hm =>
    Finset.disjoint_left.mp hZ_disj (mem_insert_self x D_init) (List.mem_toFinset.mpr hm)
  have hdisj_DZ : Disjoint D_init Z.toFinset := hZ_disj.mono_left (subset_insert x D_init)
  have hdisj_Ddrop : Disjoint D_init Z.dropLast.toFinset :=
    hdisj_DZ.mono_right (fun w hw => List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hw)))
  -- Internal edges in `D = D_init ∪ Z.dropLast.toFinset`:
  have hEdges_D : (2 * t + j + H + 1) - 3 + H / 2 ≤ edges G (D_init ∪ Z.dropLast.toFinset) := by
    rw [split_edges G hdisj_Ddrop]
    have hZdrop_p : IsSimplePath G Z.dropLast :=
      ⟨hZ_p.1.sublist (List.dropLast_sublist _), hZ_p.2.prefix (List.dropLast_prefix _)⟩
    have hE_Z : h - 1 ≤ edges G Z.dropLast.toFinset := by
      have := path_edges_ge hZdrop_p
      rwa [List.length_dropLast, hZ_len, Nat.add_sub_cancel] at this
    have hE_spokes : (h + 1) / 2 ≤ crossEdges G D_init Z.dropLast.toFinset := by
      rw [crossEdges_eq_sum_deg]
      have hsingle : deg G Z.dropLast.toFinset v ≤ ∑ u ∈ D_init, deg G Z.dropLast.toFinset u :=
        single_le_sum (fun _ _ => Nat.zero_le _) hv_mem
      have hdeg_v : (h + 1) / 2 ≤ deg G Z.dropLast.toFinset v := by
        have hcnt := spoke_count_dropLast (by omega : 1 ≤ h) hZ_len hZ0 hZ_gap
        refine hcnt.trans ?_
        let idxL := (range h).filter (fun i => ∃ hi : i < Z.length, Z[i]'hi ∈ L)
        refine card_le_card_of_injOn (fun i => if hi : i < Z.length then Z[i]'hi else b) ?_ ?_
        · intro i hi
          obtain ⟨hi_r, hi_lt, hi_L⟩ := mem_filter.mp hi
          have hi_h := mem_range.mp hi_r
          simp only [hi_lt, ↓reduceDIte]
          refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hL_adj _ hi_L⟩
          rw [List.mem_iff_getElem]
          exact ⟨i, by rw [List.length_dropLast, hZ_len]; omega, by rw [List.getElem_dropLast]⟩
        · intro i1 h1 i2 h2 heq
          obtain ⟨_, h1_lt, _⟩ := mem_filter.mp h1
          obtain ⟨_, h2_lt, _⟩ := mem_filter.mp h2
          simp only [h1_lt, h2_lt, ↓reduceDIte] at heq
          exact (hZ_p.1.getElem_inj_iff).mp heq
      exact hdeg_v.trans hsingle
    rcases hh with rfl | rfl <;> omega
  -- Helper: given spoke index `i ≤ h` with `Z[i] ∈ L` and `pick2 : Bool`, build simple `x, b`-path
  -- inside `insert x D_init ∪ (sliceFwd Z i h).toFinset` of edge-length `t + j + (if pick2 then 2 else 1) + (h - i)`!
  have hroute : ∀ (i : ℕ) (hi : i ≤ h), Z[i]'(by omega) ∈ L → ∀ (pick2 : Bool),
      ∃ Q : List V, IsSimplePath G Q ∧
        (∀ w ∈ Q, w ∈ insert x D_init ∨ w ∈ Kopylov.sliceFwd Z i h) ∧
        Q.length = (t + j + (if pick2 then 2 else 1) + (h - i)) + 1 ∧
        ∃ hne : Q ≠ [], Q.head hne = x ∧ Q.getLast hne = b := by
    intro i hi hiL pick2
    let Init := if pick2 then Init2 else Init1
    have hIp : IsSimplePath G Init := by dsimp [Init]; split_ifs <;> assumption
    have hIsub : ∀ w ∈ Init, w ∈ insert x D_init := by dsimp [Init]; split_ifs <;> assumption
    have hIlen : Init.length = t + j + (if pick2 then 2 else 1) := by dsimp [Init]; split_ifs <;> omega
    have hIne : Init ≠ [] := by dsimp [Init]; split_ifs <;> assumption
    have hIhd : Init.head hIne = x := by dsimp [Init]; split_ifs <;> assumption
    have hItl : Init.getLast hIne = v := by dsimp [Init]; split_ifs <;> assumption
    let Suf := Kopylov.sliceFwd Z i h
    have hSp : IsSimplePath G Suf := Kopylov.sliceFwd_isSimplePath (a := i) (b := h) hZ_p hi (by omega)
    have hSlen : Suf.length = h - i + 1 := Kopylov.sliceFwd_length (a := i) (b := h) hi (by omega)
    have hSne : Suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hShd : Suf.head hSne = Z[i]'(by omega) := by
      rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := i) (b := h) hi (by omega)]; congr 1
    have hStl : Suf.getLast hSne = b := by
      rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := i) (b := h) hi (by omega)]
      dsimp only [b]; congr 1; omega
    let Q := Init ++ Suf
    have hQnd : Q.Nodup := by
      refine List.nodup_append.mpr ⟨hIp.1, hSp.1, fun w1 h1 w2 h2 heq => ?_⟩
      subst heq
      exact Finset.disjoint_left.mp hZ_disj (hIsub w1 h1)
        (List.mem_toFinset.mpr (sliceFwd_subset (a := i) (b := h) hi (by omega) h2))
    have hQch : Q.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro idx hidx; rw [List.length_append] at hidx
      by_cases h1 : idx + 1 < Init.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (Kopylov.isChain_iff_get Init).mp hIp.2 idx h1
      · by_cases h2 : idx + 1 = Init.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hA : Init[idx]'(by omega) = v := by rw [← hItl, List.getLast_eq_getElem]; congr 1; omega
          have hB : Suf[idx + 1 - Init.length]'(by omega) = Z[i]'(by omega) := by
            rw [← hShd, List.head_eq_getElem_zero]; congr 1; omega
          rw [hA, hB]; exact hL_adj _ hiL
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have := (Kopylov.isChain_iff_get Suf).mp hSp.2 (idx - Init.length) (by omega)
          convert this using 2; omega
    have hQne : Q ≠ [] := by intro h0; exact hIne (List.append_eq_nil_iff.mp h0).1
    refine ⟨Q, ⟨hQnd, hQch⟩, fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact .inl (hIsub w h1)
      · exact .inr h2,
      by simp only [Q, List.length_append]; omega,
      hQne, by rw [List.head_append_of_ne_nil hIne]; exact hIhd,
      by rw [List.getLast_append_of_ne_nil _ hSne]; exact hStl⟩
  refine ⟨⟨x, b, D_init, Z, hD_sub, hZ_p, hZ_sub, hZ_len, rfl, hx_mem, hx_notD, hx_notZ,
    hdisj_DZ, by simp [ht0, hD_card], hH, by simp [ht0, hh], by simp [ht0], hEdges_D,
    ?_, ?_, hno_tri, ?_⟩⟩
  · -- `hno_short`:
    intro P p hPp hPsub hPlen hPne hPhd hPtl
    simp only [ht0, ↓reduceIte]
    by_contra hmid
    push Not at hmid
    rcases hmid with ⟨hp_lo, hp_hi⟩
    have hm_ge : 1 ≤ (2 * k + 1) - p - (t + j) := by omega
    have hm_le : (2 * k + 1) - p - (t + j) ≤ h + 2 := by omega
    obtain ⟨i, hi_lt, hiL, hm_eq⟩ := spoke_cover_all hZ_len hZ0 hZh hZ_gap hm_ge hm_le
    let pick2 : Bool := decide ((2 * k + 1) - p - (t + j) ≠ h - i + 1)
    obtain ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hroute i (by omega) hiL pick2
    have hQlen' : Q.length = ((2 * k + 1) - p) + 1 := by
      dsimp only [pick2] at hQlen
      rcases hm_eq with h1 | h2
      · simp [h1] at hQlen; omega
      · simp [show (2 * k + 1) - p - (t + j) ≠ h - i + 1 by omega] at hQlen; omega
    have hp_pos : 1 ≤ p := by
      by_contra h0
      have : P.head hPne = P.getLast hPne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      exact hx_notZ (by rw [← hPhd, this, hPtl]; exact List.getElem_mem _)
    have hQsubS : ∀ w ∈ Q, w ∈ S := fun w hw => by
      rcases hQsub w hw with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hD; exact hx_mem; exact hD_sub hD
      · exact hZ_sub w (sliceFwd_subset (a := i) (b := h) (by omega) (by omega) h2)
    have hdisj_PQ : ∀ w ∈ P, w ∈ Q → w = x ∨ w = b := by
      intro w hwP hwQ
      have hwX := mem_sdiff.mp (hPsub w hwP)
      rcases hQsub w hwQ with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hD
        · exact .inl rfl
        · exact absurd (mem_union_left _ hD) hwX.2
      · obtain ⟨k1, hk1, hkeq⟩ := List.mem_iff_getElem.mp h2
        rw [Kopylov.sliceFwd_length (a := i) (b := h) (by omega) (by omega)] at hk1
        rw [Kopylov.sliceFwd_getElem (a := i) (b := h) (by omega) (by omega)] at hkeq
        by_cases hlast : i + k1 = h
        · right; rw [← hkeq]; dsimp only [b]; congr 1
        · exfalso; apply hwX.2; refine mem_union_right _ (List.mem_toFinset.mpr ?_)
          rw [List.mem_iff_getElem]
          exact ⟨i + k1, by rw [List.length_dropLast, hZ_len]; omega, by rw [List.getElem_dropLast]; exact hkeq⟩
    have hc := cyc_of_two_paths (a := p) (b := (2 * k + 1) - p) (P := P) (Q := Q)
      hp_pos (by omega) (by omega) hPp (fun w hw => sdiff_subset (hPsub w hw)) hPlen hPne hPhd hPtl
      hQp hQsubS hQlen' hQne hQhd hQtl hdisj_PQ
    have hsum : p + (2 * k + 1 - p) = 2 * k + 1 := by omega
    exact hnoC (hsum ▸ hc)
  · -- `hno_detour`:
    intro _ f hf P' p' hP'p hP'sub hP'len hP'ne hP'hd hP'tl ⟨hlo, hhi, hp'le⟩
    have hm_ge : 1 ≤ (2 * k + 1) - p' - (t + j) := by omega
    have hm_le : (2 * k + 1) - p' - (t + j) ≤ h - f := by omega
    obtain ⟨i, hi_lt, hfi, hiL, hm_eq⟩ := spoke_cover_after hZ_len hZh hZ_gap hf hm_ge hm_le
    let pick2 : Bool := decide ((2 * k + 1) - p' - (t + j) ≠ h - i + 1)
    obtain ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hroute i (by omega) hiL pick2
    have hQlen' : Q.length = ((2 * k + 1) - p') + 1 := by
      dsimp only [pick2] at hQlen
      rcases hm_eq with h1 | h2
      · simp [h1] at hQlen; omega
      · simp [show (2 * k + 1) - p' - (t + j) ≠ h - i + 1 by omega] at hQlen; omega
    have hp'_pos : 1 ≤ p' := by
      by_contra h0
      have : P'.head hP'ne = P'.getLast hP'ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      exact hx_notZ (by rw [← hP'hd, this, hP'tl]; exact List.getElem_mem _)
    have hP'subS : ∀ w ∈ P', w ∈ S := fun w hw => by
      rcases hP'sub w hw with h1 | h2
      · exact sdiff_subset h1
      · rw [h2]; exact hZ_sub _ (List.getElem_mem _)
    have hQsubS : ∀ w ∈ Q, w ∈ S := fun w hw => by
      rcases hQsub w hw with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hD; exact hx_mem; exact hD_sub hD
      · exact hZ_sub w (sliceFwd_subset (a := i) (b := h) (by omega) (by omega) h2)
    have hdisj_PQ : ∀ w ∈ P', w ∈ Q → w = x ∨ w = b := by
      intro w hwP hwQ
      rcases hP'sub w hwP with hwX | hwZf
      · have hwXm := mem_sdiff.mp hwX
        rcases hQsub w hwQ with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hD
          · exact .inl rfl
          · exact absurd (mem_union_left _ hD) hwXm.2
        · obtain ⟨k1, hk1, hkeq⟩ := List.mem_iff_getElem.mp h2
          rw [Kopylov.sliceFwd_length (a := i) (b := h) (by omega) (by omega)] at hk1
          rw [Kopylov.sliceFwd_getElem (a := i) (b := h) (by omega) (by omega)] at hkeq
          by_cases hlast : i + k1 = h
          · right; rw [← hkeq]; dsimp only [b]; congr 1
          · exfalso; apply hwXm.2; refine mem_union_right _ (List.mem_toFinset.mpr ?_)
            rw [List.mem_iff_getElem]
            exact ⟨i + k1, by rw [List.length_dropLast, hZ_len]; omega, by rw [List.getElem_dropLast]; exact hkeq⟩
      · exfalso
        rw [hwZf] at hwQ
        rcases hQsub _ hwQ with h1 | h2
        · exact Finset.disjoint_left.mp hZ_disj h1 (List.mem_toFinset.mpr (List.getElem_mem _))
        · obtain ⟨k1, hk1, hkeq⟩ := List.mem_iff_getElem.mp h2
          rw [Kopylov.sliceFwd_length (a := i) (b := h) (by omega) (by omega)] at hk1
          rw [Kopylov.sliceFwd_getElem (a := i) (b := h) (by omega) (by omega)] at hkeq
          have := (hZ_p.1.getElem_inj_iff).mp hkeq
          omega
    have hc := cyc_of_two_paths (a := p') (b := (2 * k + 1) - p') (P := P') (Q := Q)
      hp'_pos (by omega) (by omega) hP'p hP'subS hP'len hP'ne hP'hd hP'tl
      hQp hQsubS hQlen' hQne hQhd hQtl hdisj_PQ
    have hsum : p' + (2 * k + 1 - p') = 2 * k + 1 := by omega
    exact hnoC (hsum ▸ hc)
  · -- `hres_extra`:
    intro w hw
    refine ⟨fun ht2 => ?_, fun h0 => absurd h0 ht0⟩
    rw [deg_union G hdisj_Ddrop]
    have h1 := hres_ge2 ht2 w hw
    have hZdrop_p : IsSimplePath G Z.dropLast :=
      ⟨hZ_p.1.sublist (List.dropLast_sublist _), hZ_p.2.prefix (List.dropLast_prefix _)⟩
    have h2 := tf_path_deg_le (hno_tri (by omega)) hZdrop_p
      (fun u hu => hZ_sub u (List.dropLast_subset _ hu)) (sdiff_subset hw)
    rw [List.length_dropLast, hZ_len, Nat.add_sub_cancel] at h2
    omega

/-! ## 2. The Four Concrete Gadget Builders (§4.3) -/

/-- **Construction I (`t = 1, j = 0`, ordinary or high triangle pivot):**
Given a triangle `(v, u, x)` in `S` with `d_v ≤ deg G S v`, `∀ w ∈ S, d ≤ deg G S w`, and test `(2)`:
`(H + 1) * (|S| - 3) < (d_v - 2) * (2 * (d - 3) - (H - 1))`, builds an `AdjGadget G S k 1 0 H h (2k+1)`. -/
theorem build_gadget_I_tri {S : Finset V} {k H d dv : ℕ}
    (hH : 4 ≤ H) (hnoC : ¬ HasC G S (2 * k + 1))
    (hdeg : ∀ w ∈ S, d ≤ deg G S w)
    {v u x : V} (hv : v ∈ S) (hu : u ∈ S) (hx : x ∈ S)
    (hvu : G.Adj v u) (hvx : G.Adj v x) (hux : G.Adj u x)
    (hdv : dv ≤ deg G S v)
    (htest : (H + 1) * (S.card - 3) < (dv - 2) * (2 * (d - 3) - (H - 1))) :
    ∃ h, (h = H ∨ h = H + 1) ∧ Nonempty (AdjGadget G S k 1 0 H h (2 * k + 1)) := by
  let D_init : Finset V := {v, u}
  let Init : Finset V := insert x D_init
  let R := S \ Init
  let L := R.filter (G.Adj v)
  have hInit_sub : Init ⊆ S := insert_subset hx (insert_subset hv (singleton_subset_iff.mpr hu))
  have hInit_card : Init.card = 3 := by
    rw [card_insert_of_notMem (by simp [D_init, hvx.ne.symm, hux.ne.symm]),
        card_insert_of_notMem (by simp [hvu.ne]), card_singleton]
  have hR_card : R.card = S.card - 3 := by rw [card_sdiff_of_subset hInit_sub, hInit_card]
  have hL_card : dv - 2 ≤ L.card := by
    have hsub : (S.filter (G.Adj v)) \ ({u, x} : Finset V) ⊆ L := by
      intro w hw
      obtain ⟨hwN, hwNot⟩ := mem_sdiff.mp hw
      obtain ⟨hwS, hadj⟩ := mem_filter.mp hwN
      simp only [mem_insert, mem_singleton, not_or] at hwNot
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwS, ?_⟩, hadj⟩
      simp only [Init, D_init, mem_insert, mem_singleton, not_or]
      exact ⟨hwNot.2, hadj.ne.symm, hwNot.1⟩
    have hle := card_le_card hsub
    have hsdiff : (S.filter (G.Adj v)).card - 2 ≤ ((S.filter (G.Adj v)) \ ({u, x} : Finset V)).card := by
      have := card_sdiff_add_card_inter (S.filter (G.Adj v)) ({u, x} : Finset V)
      have h2 : (S.filter (G.Adj v) ∩ ({u, x} : Finset V)).card ≤ 2 :=
        (card_le_card inter_subset_right).trans card_le_two
      omega
    change dv ≤ (S.filter (G.Adj v)).card at hdv
    omega
  have hcdeg : ∀ w ∈ L, d - 3 ≤ deg G R w := by
    intro w hw
    have hwS : w ∈ S := sdiff_subset (mem_filter.mp hw).1
    have hadd := deg_add G (sdiff_subset : R ⊆ S) w
    change deg G S w ≤ deg G R w + (S.card - R.card) at hadd
    have hdw := hdeg w hwS
    omega
  have htest' : (H + 1) * R.card < L.card * (2 * (d - 3) - (H - 1)) := by
    rw [hR_card]
    exact lt_of_lt_of_le htest (Nat.mul_le_mul_right _ hL_card)
  obtain ⟨Z, hZp, hZsubR, hZlen, hZ0, hZlast, hZgap⟩ := extract_chain_gen (filter_subset _ _) hH hcdeg htest'
  set h := Z.length - 1
  have hh_val : h = H ∨ h = H + 1 := by rcases hZlen with h1 | h2 <;> [left; right] <;> omega
  have hZlen' : Z.length = h + 1 := by rcases hZlen with h1 | h2 <;> omega
  have hZ_disj : Disjoint (insert x D_init) Z.toFinset := by
    rw [Finset.disjoint_left]; intro w hwI hwZ
    exact (mem_sdiff.mp (hZsubR w (List.mem_toFinset.mp hwZ))).2 hwI
  refine ⟨h, hh_val, build_odd_gadget (t := 1) (j := 0) le_rfl hH hh_val hnoC
    (insert_subset hv (singleton_subset_iff.mpr hu)) hx
    (by simp [hvx.ne.symm, hux.ne.symm]) (mem_insert_self v {u})
    (by rw [card_insert_of_notMem (by simp [hvu.ne]), card_singleton])
    (by have := path_edges_ge (G := G) (L := [v, u]) ⟨by simp [hvu.ne], by simp [hvu]⟩
        simpa [D_init] using this)
    (fun w hw => (mem_filter.mp hw).2)
    (Init1 := [x, v]) ⟨by simp [hvx.ne.symm], by simp [hvx.symm]⟩
    (fun w hw => by simp at hw ⊢; tauto) rfl (by simp) rfl rfl
    (Init2 := [x, u, v]) ⟨by simp [hux.ne.symm, hvx.ne.symm, hvu.ne.symm], by simp [hux.symm, hvu.symm]⟩
    (fun w hw => by simp at hw ⊢; tauto) rfl (by simp) rfl rfl
    hZp (fun w hw => sdiff_subset (hZsubR w hw)) hZlen' hZ_disj
    (hZ0 (by omega)) (by convert hZlast (by omega) using 2) hZgap
    (fun hne => absurd rfl hne) (fun h2 => by omega)⟩

/-- **Construction I (`t ≥ 2, j = 0`, shortest odd cycle `2t + 1`):** -/
theorem build_gadget_I_ge2 {S : Finset V} {k t H d : ℕ}
    (ht : 2 ≤ t) (hH : 4 ≤ H) (hnoC : ¬ HasC G S (2 * k + 1))
    (hdeg : ∀ w ∈ S, d ≤ deg G S w)
    {f : Fin (2 * t + 1) → V} (cf : Cyc G S f)
    (hmin : ∀ t', 1 ≤ t' → t' < t → ¬ HasC G S (2 * t' + 1))
    (htest : (H + 1) * (S.card - (2 * t + 1)) < (d - 2) * (2 * (d - 2))) :
    ∃ h, (h = H ∨ h = H + 1) ∧ Nonempty (AdjGadget G S k t 0 H h (2 * k + 1)) := by
  have htf : ¬ HasC G S 3 := hmin 1 le_rfl (by omega)
  let m := 2 * t + 1
  let v := f ⟨0, by omega⟩
  let x := f ⟨t, by omega⟩
  let Cset := verts f
  let D_init := Cset.erase x
  let R := S \ Cset
  let L := R.filter (G.Adj v)
  have hIns_eq : insert x D_init = Cset := insert_erase (vm f ⟨t, by omega⟩)
  have hR_card : R.card = S.card - m := by rw [card_sdiff_of_subset cf.sub, vc cf.inj]
  have hdegC_le2 := shortest_odd_cycle_deg_le_two ht cf hmin
  have hL_card : d - 2 ≤ L.card := by
    have hdv := hdeg v (cf.mem ⟨0, by omega⟩)
    have hsplit : deg G S v = deg G Cset v + deg G R v := by
      rw [← deg_union G disjoint_sdiff, union_sdiff_of_subset cf.sub]
    have hvC : deg G Cset v ≤ 2 := hdegC_le2 v (cf.mem ⟨0, by omega⟩)
    change d - 2 ≤ deg G R v; omega
  have hL_ind : Ind G L := by
    intro a ha b hb hab
    have hva := (mem_filter.mp ha).2
    have hvb := (mem_filter.mp hb).2
    exact htf (hasC3_of_onTriangle (cf.mem ⟨0, by omega⟩)
      ⟨a, sdiff_subset (mem_filter.mp ha).1, b, sdiff_subset (mem_filter.mp hb).1, hva, hvb, hab⟩)
  have hcdeg : ∀ w ∈ L, d - 2 ≤ deg G R w := by
    intro w hw
    have hwS : w ∈ S := sdiff_subset (mem_filter.mp hw).1
    have hsplit : deg G S w = deg G Cset w + deg G R w := by
      rw [← deg_union G disjoint_sdiff, union_sdiff_of_subset cf.sub]
    have hwC : deg G Cset w ≤ 2 := hdegC_le2 w hwS
    have hdw := hdeg w hwS
    omega
  have htest' : (H + 1) * R.card < L.card * (2 * (d - 2)) := by
    rw [hR_card]
    exact lt_of_lt_of_le htest (Nat.mul_le_mul_right _ hL_card)
  obtain ⟨Z, hZp, hZsubR, hZlen, _, hh_even, halt⟩ := extract_chain_ind (filter_subset _ _) hL_ind hH hcdeg htest'
  set h := Z.length - 1
  have hh_val : h = H ∨ h = H + 1 := by rcases hZlen with h1 | h2 <;> [left; right] <;> omega
  have hZlen' : Z.length = h + 1 := by rcases hZlen with h1 | h2 <;> omega
  -- Two `x, v`-arcs along `C`:
  -- Arc 1 (backward from `t` to `0`, length `t`): reverse of `cyc_arc_path 0 t`!
  obtain ⟨A1, hA1p, hA1sub, hA1len, _, hA1ne, hA1hd, hA1tl⟩ :=
    cyc_arc_path (by omega) cf ⟨0, by omega⟩ (by omega : 1 ≤ t) (by omega)
  have hA1tl' : A1.getLast hA1ne = x := by
    rw [hA1tl]; congr 1; apply Fin.ext; dsimp [m]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  let Init1 := A1.reverse
  have hI1p := Kopylov.isSimplePath_reverse hA1p
  have hI1ne : Init1 ≠ [] := by simp [Init1, hA1ne]
  have hI1len : Init1.length = t + 0 + 1 := by simp [Init1, hA1len]
  have hI1hd : Init1.head hI1ne = x := by rw [List.head_reverse]; exact hA1tl'
  have hI1tl : Init1.getLast hI1ne = v := by rw [List.getLast_reverse]; exact hA1hd
  -- Arc 2 (forward from `t` to `0`, length `t + 1`): `cyc_arc_path t (t + 1)`!
  obtain ⟨Init2, hI2p, hI2sub, hI2len, _, hI2ne, hI2hd, hI2tl⟩ :=
    cyc_arc_path (by omega) cf ⟨t, by omega⟩ (by omega : 1 ≤ t + 1) (by omega)
  have hI2tl' : Init2.getLast hI2ne = v := by
    rw [hI2tl]; congr 1; apply Fin.ext; dsimp [m]; rw [show t + (t + 1) = 2 * t + 1 by omega, Nat.mod_self]
  -- Path on `D_init = Cset.erase x`: `cyc_arc_path (t + 1) (2 * t - 1)` has `2 * t` vertices all in `D_init`!
  have hD_edges : 2 * t - 1 + 0 ≤ edges G D_init := by
    obtain ⟨DP, hDPp, hDPsub, hDPlen, hDPget, _, _, _⟩ :=
      cyc_arc_path (by omega) cf ⟨t + 1, by omega⟩ (by omega : 1 ≤ 2 * t - 1) (by omega)
    have hDP_subD : DP.toFinset ⊆ D_init := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      rw [hDPget r hr]
      refine mem_erase.mpr ⟨fun heq => ?_, vm f _⟩
      have hfv := congrArg Fin.val (cf.inj heq)
      dsimp at hfv
      have hmod : (t + 1 + r) % (2 * t + 1) = if t + 1 + r < 2 * t + 1 then t + 1 + r else t + 1 + r - (2 * t + 1) := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hfv; split_ifs at hfv <;> omega
    have hpe := path_edges_ge hDPp
    rw [hDPlen] at hpe
    exact (by omega : 2 * t - 1 + 0 ≤ (2 * t - 1 + 1) - 1).trans (hpe.trans (edges_mono G hDP_subD))
  have hZ_disj : Disjoint (insert x D_init) Z.toFinset := by
    rw [hIns_eq, Finset.disjoint_left]; intro w hwC hwZ
    exact (mem_sdiff.mp (hZsubR w (List.mem_toFinset.mp hwZ))).2 hwC
  refine ⟨h, hh_val, build_odd_gadget (t := t) (j := 0) (by omega) hH hh_val hnoC
    ((erase_subset _ _).trans cf.sub) (cf.mem ⟨t, by omega⟩) (notMem_erase _ _)
    (mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val (cf.inj heq); dsimp at this; omega, vm f _⟩)
    (by rw [card_erase_of_mem (vm f _), vc cf.inj]; omega) hD_edges
    (fun w hw => (mem_filter.mp hw).2)
    hI1p (fun w hw => by rw [hIns_eq]; exact hA1sub w (List.mem_reverse.mp hw)) hI1len hI1ne hI1hd hI1tl
    hI2p (fun w hw => by rw [hIns_eq]; exact hI2sub w hw) (by omega) hI2ne hI2hd hI2tl'
    hZp (fun w hw => sdiff_subset (hZsubR w hw)) hZlen' hZ_disj
    ((halt 0 (by omega)).mp rfl) ((halt h (by omega)).mp hh_even)
    (fun i hi => by
      by_cases hev : i % 2 = 0
      · exact .inl ((halt i (by omega)).mp hev)
      · exact .inr ((halt (i + 1) hi).mp (by omega)))
    (fun _ => htf)
    (fun _ w hw => (deg_mono G (erase_subset _ _) w).trans (hdegC_le2 w (sdiff_subset hw)))⟩

/-- **Construction II (`t = 1, j = 1`, mixed triangle / non-triangle vertex):** -/
theorem build_gadget_II {S : Finset V} {k H d : ℕ}
    (hH : 4 ≤ H) (hconn : ConnOn G S) (hnoC : ¬ HasC G S (2 * k + 1))
    (hdeg : ∀ w ∈ S, d ≤ deg G S w)
    (hhas : ∃ u ∈ S, OnTriangle G S u) (hno : ∃ w ∈ S, ¬ OnTriangle G S w)
    (htest : (H + 1) * (S.card - 4) < (d - 1) * (2 * (d - 4))) :
    ∃ h, (h = H ∨ h = H + 1) ∧ Nonempty (AdjGadget G S k 1 1 H h (2 * k + 1)) := by
  -- Find an edge `u ~ v` in `S` with `OnTriangle G S u` and `¬ OnTriangle G S v`!
  obtain ⟨u0, hu0S, hu0T⟩ := hhas
  obtain ⟨v0, hv0S, hv0N⟩ := hno
  obtain ⟨P, hPp, hPsub, hPne, hPhd, hPtl⟩ := (connOn_iff.mp hconn) u0 hu0S v0 hv0S
  let idxT := (range P.length).filter (fun i => ∃ hi : i < P.length, OnTriangle G S (P[i]'hi))
  have h0_mem : 0 ∈ idxT := mem_filter.mpr ⟨mem_range.mpr (List.length_pos_iff.mpr hPne),
    List.length_pos_iff.mpr hPne, by rw [← List.head_eq_getElem_zero hPne, hPhd]; exact hu0T⟩
  let imax := idxT.max' ⟨0, h0_mem⟩
  obtain ⟨hmax_lt, hmax_T⟩ := (mem_filter.mp (idxT.max'_mem ⟨0, h0_mem⟩)).2
  have hmax_lt1 : imax + 1 < P.length := by
    by_contra hge
    have : P[imax]'hmax_lt = v0 := by rw [← hPtl, List.getLast_eq_getElem]; congr 1; omega
    exact hv0N (this ▸ hmax_T)
  have hnext_N : ¬ OnTriangle G S (P[imax + 1]'hmax_lt1) := fun hT => by
    have := idxT.le_max' (imax + 1) (mem_filter.mpr ⟨mem_range.mpr hmax_lt1, hmax_lt1, hT⟩)
    omega
  let u := P[imax]'hmax_lt
  let v := P[imax + 1]'hmax_lt1
  have huS : u ∈ S := hPsub u (List.getElem_mem _)
  have hvS : v ∈ S := hPsub v (List.getElem_mem _)
  have huv : G.Adj u v := (Kopylov.isChain_iff_get P).mp hPp.2 imax hmax_lt1
  obtain ⟨x, hxS, w, hwS, hux, huw, hxw⟩ := hmax_T
  change G.Adj u x at hux
  change G.Adj u w at huw
  change ¬ OnTriangle G S v at hnext_N
  -- `v` has NO adjacency to `x` or `w` (else `v, u, x` or `v, u, w` is a triangle at `v`)!
  have hvnx : ¬ G.Adj v x := fun h => hnext_N ⟨u, huS, x, hxS, huv.symm, h, hux⟩
  have hvnw : ¬ G.Adj v w := fun h => hnext_N ⟨u, huS, w, hwS, huv.symm, h, huw⟩
  have hvx_ne : v ≠ x := fun e => hnext_N (e ▸ ⟨u, huS, w, hwS, hux.symm, hxw, huw⟩)
  have hvw_ne : v ≠ w := fun e => hnext_N (e ▸ ⟨u, huS, x, hxS, huw.symm, hxw.symm, hux⟩)
  let D_init : Finset V := {u, w, v}
  let Init : Finset V := insert x D_init
  let R := S \ Init
  let L := R.filter (G.Adj v)
  have hInit_sub : Init ⊆ S := insert_subset hxS (insert_subset huS (insert_subset hwS (singleton_subset_iff.mpr hvS)))
  have hD_card : D_init.card = 3 := by
    rw [card_insert_of_notMem (by simp [huw.ne, huv.ne]),
        card_insert_of_notMem (by simp [hvw_ne.symm]), card_singleton]
  have hx_notD : x ∉ D_init := by simp [D_init, hux.ne.symm, hxw.ne, hvx_ne.symm]
  have hInit_card : Init.card = 4 := by rw [card_insert_of_notMem hx_notD, hD_card]
  have hR_card : R.card = S.card - 4 := by rw [card_sdiff_of_subset hInit_sub, hInit_card]
  have hL_card : d - 1 ≤ L.card := by
    have hsub : (S.filter (G.Adj v)).erase u ⊆ L := by
      intro z hz
      obtain ⟨hzu, hzN⟩ := mem_erase.mp hz
      obtain ⟨hzS, hadj⟩ := mem_filter.mp hzN
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS, ?_⟩, hadj⟩
      simp only [Init, D_init, mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hvnx (e ▸ hadj), hzu, fun e => hvnw (e ▸ hadj), hadj.ne.symm⟩
    have h1 := card_le_card hsub
    have h3 : (S.filter (G.Adj v)).card - 1 ≤ ((S.filter (G.Adj v)).erase u).card := by
      by_cases hm : u ∈ S.filter (G.Adj v)
      · rw [card_erase_of_mem hm]
      · rw [erase_eq_of_notMem hm]; omega
    have hdv := hdeg v hvS
    change d ≤ (S.filter (G.Adj v)).card at hdv
    omega
  have hL_ind : Ind G L := by
    intro a ha b hb hab
    exact hnext_N ⟨a, sdiff_subset (mem_filter.mp ha).1, b, sdiff_subset (mem_filter.mp hb).1,
      (mem_filter.mp ha).2, (mem_filter.mp hb).2, hab⟩
  have hcdeg : ∀ z ∈ L, d - 4 ≤ deg G R z := by
    intro z hz
    have hzS : z ∈ S := sdiff_subset (mem_filter.mp hz).1
    have hadd := deg_add G (sdiff_subset : R ⊆ S) z
    change deg G S z ≤ deg G R z + (S.card - R.card) at hadd
    have hdz := hdeg z hzS
    omega
  have htest' : (H + 1) * R.card < L.card * (2 * (d - 4)) := by
    rw [hR_card]
    exact lt_of_lt_of_le htest (Nat.mul_le_mul_right _ hL_card)
  obtain ⟨Z, hZp, hZsubR, hZlen, _, hh_even, halt⟩ := extract_chain_ind (filter_subset _ _) hL_ind hH hcdeg htest'
  set h := Z.length - 1
  have hh_val : h = H ∨ h = H + 1 := by rcases hZlen with h1 | h2 <;> [left; right] <;> omega
  have hZlen' : Z.length = h + 1 := by rcases hZlen with h1 | h2 <;> omega
  have hZ_disj : Disjoint (insert x D_init) Z.toFinset := by
    rw [Finset.disjoint_left]; intro z hzI hzZ
    exact (mem_sdiff.mp (hZsubR z (List.mem_toFinset.mp hzZ))).2 hzI
  have hD_edges : 2 * 1 - 1 + 1 ≤ edges G D_init := by
    have hpe : 2 ≤ edges G ([w, u, v] : List V).toFinset := by
      have := path_edges_ge (G := G) (L := [w, u, v])
        ⟨by simp [huw.ne.symm, hvw_ne.symm, huv.ne], by simp [huw.symm, huv]⟩
      simpa using this
    have hsub : ([w, u, v] : List V).toFinset ⊆ D_init := by
      intro z hz; simp [D_init] at hz ⊢; tauto
    exact hpe.trans (edges_mono G hsub)
  refine ⟨h, hh_val, build_odd_gadget (t := 1) (j := 1) le_rfl hH hh_val hnoC
    (insert_subset huS (insert_subset hwS (singleton_subset_iff.mpr hvS))) hxS hx_notD
    (by simp) hD_card hD_edges (fun z hz => (mem_filter.mp hz).2)
    (Init1 := [x, u, v]) ⟨by simp [hux.ne.symm, hvx_ne.symm, huv.ne], by simp [hux.symm, huv]⟩
    (fun z hz => by simp at hz ⊢; tauto) rfl (by simp) rfl rfl
    (Init2 := [x, w, u, v]) ⟨by simp [hxw.ne, hux.ne.symm, hvx_ne.symm, huw.ne.symm, hvw_ne.symm, huv.ne],
      by simp [hxw, huw.symm, huv]⟩
    (fun z hz => by simp at hz ⊢; tauto) rfl (by simp) rfl rfl
    hZp (fun z hz => sdiff_subset (hZsubR z hz)) hZlen' hZ_disj
    ((halt 0 (by omega)).mp rfl) ((halt h (by omega)).mp hh_even)
    (fun i hi => by
      by_cases hev : i % 2 = 0
      · exact .inl ((halt i (by omega)).mp hev)
      · exact .inr ((halt (i + 1) hi).mp (by omega)))
    (fun hne => absurd rfl hne) (fun h2 => by omega)⟩

/-- Parity of any simple path in a bipartite graph `(A, B)`:
same side ⇒ even length; opposite sides ⇒ odd length. -/
lemma bip_path_parity {A B : Finset V} (hdisj : Disjoint A B) (hA : Ind G A) (hB : Ind G B)
    {P : List V} (hPp : IsSimplePath G P) (hPsub : ∀ w ∈ P, w ∈ A ∪ B) (hne : P ≠ []) :
    ((P.head hne ∈ A ∧ P.getLast hne ∈ A) ∨ (P.head hne ∈ B ∧ P.getLast hne ∈ B)) ↔
      (P.length - 1) % 2 = 0 := by
  induction P with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, List.length_singleton, Nat.sub_self, Nat.zero_mod, iff_true]
      rcases mem_union.mp (hPsub a (by simp)) with h1 | h2
      · exact .inl ⟨h1, h1⟩
      · exact .inr ⟨h2, h2⟩
    | cons b r =>
      have hnd := List.nodup_cons.mp hPp.1
      have hch := List.isChain_cons_cons.mp hPp.2
      have hih := ih ⟨hnd.2, hch.2⟩ (fun w hw => hPsub w (List.mem_cons_of_mem a hw)) (by simp)
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r), List.length_cons] at hih ⊢
      have ha_mem := mem_union.mp (hPsub a (by simp))
      have hb_mem := mem_union.mp (hPsub b (by simp))
      have hl_mem := mem_union.mp (hPsub ((b :: r).getLast (by simp)) (List.mem_cons_of_mem a (List.getLast_mem _)))
      have hdisj_ab : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => Finset.disjoint_left.mp hdisj h1 h2
      rcases ha_mem with haA | haB <;> rcases hb_mem with hbA | hbB
      · exact absurd hch.1 (hA a haA b hbA)
      · rcases hl_mem with hlA | hlB
        · have hneB : (b :: r).getLast (by simp) ∉ B := fun h => hdisj_ab _ hlA h
          have h1 : (r.length + 1 - 1) % 2 ≠ 0 := by
            intro h0; rcases hih.mpr h0 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hdisj_ab b h hbB
            · exact hneB h
          constructor <;> intro _ <;> [omega; exact .inl ⟨haA, hlA⟩]
        · have h1 : (r.length + 1 - 1) % 2 = 0 := hih.mp (.inr ⟨hbB, hlB⟩)
          constructor <;> intro h
          · rcases h with ⟨_, hlA⟩ | ⟨haB', _⟩
            · exact absurd hlB (fun h' => hdisj_ab _ hlA h')
            · exact absurd haB' (fun h' => hdisj_ab _ haA h')
          · omega
      · rcases hl_mem with hlA | hlB
        · have h1 : (r.length + 1 - 1) % 2 = 0 := hih.mp (.inl ⟨hbA, hlA⟩)
          constructor <;> intro h
          · rcases h with ⟨haA', _⟩ | ⟨_, hlB'⟩
            · exact absurd haA' (fun h' => hdisj_ab _ h' haB)
            · exact absurd hlB' (fun h' => hdisj_ab _ hlA h')
          · omega
        · have hneA : (b :: r).getLast (by simp) ∉ A := fun h => hdisj_ab _ h hlB
          have h1 : (r.length + 1 - 1) % 2 ≠ 0 := by
            intro h0; rcases hih.mpr h0 with ⟨_, h⟩ | ⟨h, _⟩
            · exact hneA h
            · exact hdisj_ab b hbA h
          constructor <;> intro _ <;> [omega; exact .inr ⟨haB, hlB⟩]
      · exact absurd hch.1 (hB a haB b hbB)

/-- **Construction III (`t = 0, j = 0`, bipartite seed-free graph on `4k ≤ |S|`):** -/
theorem build_gadget_III {S : Finset V} {k H d : ℕ}
    (hH : 4 ≤ H) (hHev : H % 2 = 0)
    (hbip : Bip G S) (h4k : 4 * k ≤ S.card) (hsf : SeedFree G S k)
    (hdeg : ∀ w ∈ S, d ≤ deg G S w)
    (htest : (H + 1) * (S.card - 2) < (d - 1) * (2 * (d - 2))) :
    ∃ y, 2 * k - 6 ≤ y ∧ y ≤ 2 * k - 1 ∧ Nonempty (AdjGadget G S k 0 0 H H y) := by
  obtain ⟨A, B, hdisjAB, hAB_eq, hIndA, hIndB⟩ := hbip
  -- Since `SeedFree G S k`, `(A, B)` is NOT a seed ⇒ some pair `(v, x)` misses some applicable length `y ∈ [2k-6, 2k-1]`!
  have hmiss : ∃ v ∈ S, ∃ x ∈ S, v ≠ x ∧ ∃ y, 2 * k - 6 ≤ y ∧ y ≤ 2 * k - 1 ∧
      ((((v ∈ A ∧ x ∈ A) ∨ (v ∈ B ∧ x ∈ B)) ∧ y % 2 = 0) ∨
       (((v ∈ A ∧ x ∈ B) ∨ (v ∈ B ∧ x ∈ A)) ∧ y % 2 = 1)) ∧
      ¬ HasPathIn G S v x y := by
    by_contra! hall
    apply hsf A B
    refine ⟨hAB_eq ▸ subset_union_left, hAB_eq ▸ subset_union_right, hdisjAB, hIndA, hIndB,
      hAB_eq.symm ▸ h4k, fun u hu v hv huv ℓ hlo hhi => ?_⟩
    rw [hAB_eq] at hu hv ⊢
    constructor
    · intro hsame hev; exact hall u hu v hv huv ℓ hlo hhi (.inl ⟨hsame, hev⟩)
    · intro hopp hodd; exact hall u hu v hv huv ℓ hlo hhi (.inr ⟨hopp, hodd⟩)
  obtain ⟨v, hvS, x, hxS, hvx, y, hy_lo, hy_hi, hy_par, hno_path⟩ := hmiss
  let D_init : Finset V := {v}
  let Init : Finset V := {v, x}
  let R := S \ Init
  let L := R.filter (G.Adj v)
  have hInit_sub : Init ⊆ S := insert_subset hvS (singleton_subset_iff.mpr hxS)
  have hInit_card : Init.card = 2 := by rw [card_insert_of_notMem (by simp [hvx]), card_singleton]
  have hR_card : R.card = S.card - 2 := by rw [card_sdiff_of_subset hInit_sub, hInit_card]
  have hL_card : d - 1 ≤ L.card := by
    have hsub : (S.filter (G.Adj v)).erase x ⊆ L := by
      intro z hz
      obtain ⟨hzx, hzN⟩ := mem_erase.mp hz
      obtain ⟨hzS, hadj⟩ := mem_filter.mp hzN
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS, ?_⟩, hadj⟩
      simp only [Init, mem_insert, mem_singleton, not_or]
      exact ⟨hadj.ne.symm, hzx⟩
    have h1 := card_le_card hsub
    have h2 : (S.filter (G.Adj v)).card - 1 ≤ ((S.filter (G.Adj v)).erase x).card := by
      by_cases hm : x ∈ S.filter (G.Adj v)
      · rw [card_erase_of_mem hm]
      · rw [erase_eq_of_notMem hm]; omega
    have hdv := hdeg v hvS
    change d ≤ (S.filter (G.Adj v)).card at hdv
    omega
  -- Every neighbor of `v` lies on the opposite bipartition side from `v`, so `L` is independent!
  have hL_opp : ∀ w ∈ L, (v ∈ A → w ∈ B) ∧ (v ∈ B → w ∈ A) := by
    intro w hw
    have hwS : w ∈ S := sdiff_subset (mem_filter.mp hw).1
    have hadj : G.Adj v w := (mem_filter.mp hw).2
    rcases mem_union.mp (hAB_eq.symm ▸ hwS) with hwA | hwB
    · exact ⟨fun hvA => absurd hadj (hIndA v hvA w hwA), fun _ => hwA⟩
    · exact ⟨fun _ => hwB, fun hvB => absurd hadj (hIndB v hvB w hwB)⟩
  have hL_ind : Ind G L := by
    rcases mem_union.mp (hAB_eq.symm ▸ hvS) with hvA | hvB
    · intro a ha b hb; exact hIndB a ((hL_opp a ha).1 hvA) b ((hL_opp b hb).1 hvA)
    · intro a ha b hb; exact hIndA a ((hL_opp a ha).2 hvB) b ((hL_opp b hb).2 hvB)
  have hcdeg : ∀ z ∈ L, d - 2 ≤ deg G R z := by
    intro z hz
    have hzS : z ∈ S := sdiff_subset (mem_filter.mp hz).1
    have hadd := deg_add G (sdiff_subset : R ⊆ S) z
    change deg G S z ≤ deg G R z + (S.card - R.card) at hadd
    have hdz := hdeg z hzS
    omega
  have htest' : (H + 1) * R.card < L.card * (2 * (d - 2)) := by
    rw [hR_card]
    exact lt_of_lt_of_le htest (Nat.mul_le_mul_right _ hL_card)
  obtain ⟨Z, hZp, hZsubR, _, hZlen_ev, _, halt⟩ := extract_chain_ind (filter_subset _ _) hL_ind hH hcdeg htest'
  have hZlen : Z.length = H + 1 := hZlen_ev hHev
  let b := Z[H]'(by omega)
  have hbL : b ∈ L := (halt H (by omega)).mp hHev
  have hZ0 : Z[0]'(by omega) ∈ L := (halt 0 (by omega)).mp rfl
  have hZ_disj_Init : Disjoint Init Z.toFinset := by
    rw [Finset.disjoint_left]; intro z hzI hzZ
    exact (mem_sdiff.mp (hZsubR z (List.mem_toFinset.mp hzZ))).2 hzI
  have hx_notZ : x ∉ Z := fun hm =>
    Finset.disjoint_left.mp hZ_disj_Init (by simp [Init]) (List.mem_toFinset.mpr hm)
  have hdisj_DZ : Disjoint D_init Z.toFinset :=
    hZ_disj_Init.mono_left (singleton_subset_iff.mpr (mem_insert_self v {x}))
  have hdisj_Ddrop : Disjoint D_init Z.dropLast.toFinset :=
    hdisj_DZ.mono_right (fun w hw => List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hw)))
  -- Side of every vertex `Z[i]`: even `i` ⇒ opposite side from `v`, odd `i` ⇒ same side as `v`!
  have hZ_side : ∀ i (hi : i < Z.length),
      (i % 2 = 0 → (v ∈ A → Z[i]'hi ∈ B) ∧ (v ∈ B → Z[i]'hi ∈ A)) ∧
      (i % 2 = 1 → (v ∈ A → Z[i]'hi ∈ A) ∧ (v ∈ B → Z[i]'hi ∈ B)) := by
    intro i hi
    constructor
    · intro hev; exact hL_opp _ ((halt i hi).mp hev)
    · intro hodd
      have hi1 : i - 1 + 1 < Z.length := by omega
      have hprev_L : Z[i - 1]'(by omega) ∈ L := (halt (i - 1) (by omega)).mp (by omega)
      have hadj : G.Adj (Z[i - 1]'(by omega)) (Z[i]'hi) := by
        have := (Kopylov.isChain_iff_get Z).mp hZp.2 (i - 1) hi1
        convert this using 2; omega
      have hzS : Z[i]'hi ∈ S := sdiff_subset (hZsubR _ (List.getElem_mem hi))
      rcases mem_union.mp (hAB_eq.symm ▸ hzS) with hzA | hzB
      · exact ⟨fun _ => hzA, fun hvB => absurd hadj (hIndA _ ((hL_opp _ hprev_L).2 hvB) _ hzA)⟩
      · exact ⟨fun hvA => absurd hadj (hIndB _ ((hL_opp _ hprev_L).1 hvA) _ hzB), fun _ => hzB⟩
  -- Internal edges in `D = {v} ∪ Z.dropLast.toFinset`:
  have hEdges_D : (2 * 0 + 0 + H + 1) - 3 + H / 2 ≤ edges G (D_init ∪ Z.dropLast.toFinset) := by
    rw [split_edges G hdisj_Ddrop]
    have hZdrop_p : IsSimplePath G Z.dropLast :=
      ⟨hZp.1.sublist (List.dropLast_sublist _), hZp.2.prefix (List.dropLast_prefix _)⟩
    have hE_Z : H - 1 ≤ edges G Z.dropLast.toFinset := by
      have := path_edges_ge hZdrop_p
      rwa [List.length_dropLast, hZlen, Nat.add_sub_cancel] at this
    have hE_spokes : (H + 1) / 2 ≤ crossEdges G D_init Z.dropLast.toFinset := by
      rw [crossEdges_eq_sum_deg, sum_singleton]
      have hcnt := spoke_count_dropLast (by omega : 1 ≤ H) hZlen hZ0 (fun i hi => by
        by_cases hev : i % 2 = 0
        · exact .inl ((halt i (by omega)).mp hev)
        · exact .inr ((halt (i + 1) hi).mp (by omega)))
      refine hcnt.trans ?_
      refine card_le_card_of_injOn (fun i => if hi : i < Z.length then Z[i]'hi else b) ?_ ?_
      · intro i hi
        obtain ⟨hi_r, hi_lt, hi_L⟩ := mem_filter.mp hi
        have hi_H := mem_range.mp hi_r
        simp only [hi_lt, ↓reduceDIte]
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, (mem_filter.mp hi_L).2⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_dropLast, hZlen]; omega, by rw [List.getElem_dropLast]⟩
      · intro i1 h1 i2 h2 heq
        obtain ⟨_, h1_lt, _⟩ := mem_filter.mp h1
        obtain ⟨_, h2_lt, _⟩ := mem_filter.mp h2
        simp only [h1_lt, h2_lt, ↓reduceDIte] at heq
        exact (hZp.1.getElem_inj_iff).mp heq
    omega
  -- Bipartite ⇒ triangle-free:
  have hno3 : ¬ HasC G S 3 := by
    rintro ⟨f, cf⟩
    have h0 := mem_union.mp (hAB_eq.symm ▸ cf.mem 0)
    have h1 := mem_union.mp (hAB_eq.symm ▸ cf.mem 1)
    have h2 := mem_union.mp (hAB_eq.symm ▸ cf.mem 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hIndA _ h0 _ h1 (cf.adj 0)
    · exact hIndA _ h0 _ h1 (cf.adj 0)
    · exact hIndA _ h0 _ h2 (cf.adj 2).symm
    · exact hIndB _ h1 _ h2 (cf.adj 1)
    · exact hIndA _ h1 _ h2 (cf.adj 1)
    · exact hIndB _ h0 _ h2 (cf.adj 2).symm
    · exact hIndB _ h0 _ h1 (cf.adj 0)
    · exact hIndB _ h0 _ h1 (cf.adj 0)
  refine ⟨y, hy_lo, hy_hi, ⟨⟨x, b, D_init, Z, singleton_subset_iff.mpr hvS, hZp,
    fun w hw => sdiff_subset (hZsubR w hw), hZlen, rfl, hxS, by simp [D_init, hvx.symm], hx_notZ,
    hdisj_DZ, by simp [D_init], hH, by simp [hHev], by simp [hy_lo, hy_hi], hEdges_D,
    ?_, fun h => by omega, fun _ => hno3, ?_⟩⟩⟩
  · -- `hno_short` for III (`t = 0`):
    intro P p hPp hPsub hPlen hPne hPhd hPtl
    simp only [↓reduceIte]
    have hP_AB : ∀ w ∈ P, w ∈ A ∪ B := fun w hw => hAB_eq.symm ▸ sdiff_subset (hPsub w hw)
    have hpar_P := bip_path_parity hdisjAB hIndA hIndB hPp hP_AB hPne
    rw [hPhd, hPtl, hPlen, Nat.add_sub_cancel] at hpar_P
    -- Since `b ∈ L` is on the OPPOSITE side from `v`, `(x, b)` same-side ↔ `(v, x)` opposite-side ↔ `y % 2 = 1`!
    have hpar_py : (p + y) % 2 = 1 := by
      have hv_ab := mem_union.mp (hAB_eq.symm ▸ hvS)
      have hx_ab := mem_union.mp (hAB_eq.symm ▸ hxS)
      have hdisj_ab : ∀ w, w ∈ A → w ∈ B → False := fun w h1 h2 => Finset.disjoint_left.mp hdisjAB h1 h2
      rcases hv_ab with hvA | hvB
      · have hbB : b ∈ B := (hL_opp b hbL).1 hvA
        rcases hx_ab with hxA | hxB
        · have hy0 : y % 2 = 0 := by
            rcases hy_par with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · rcases h with ⟨_, hxB'⟩ | ⟨hvB', _⟩
              · exact absurd hxB' (fun h' => hdisj_ab x hxA h')
              · exact absurd hvB' (fun h' => hdisj_ab v hvA h')
          have hp1 : p % 2 ≠ 0 := by
            intro h0; rcases hpar_P.mpr h0 with ⟨_, hbA⟩ | ⟨hxB', _⟩
            · exact hdisj_ab b hbA hbB
            · exact hdisj_ab x hxA hxB'
          omega
        · have hy1 : y % 2 = 1 := by
            rcases hy_par with ⟨h, _⟩ | ⟨_, h⟩
            · rcases h with ⟨_, hxA'⟩ | ⟨hvB', _⟩
              · exact absurd hxA' (fun h' => hdisj_ab x h' hxB)
              · exact absurd hvB' (fun h' => hdisj_ab v hvA h')
            · exact h
          have hp0 : p % 2 = 0 := hpar_P.mp (.inr ⟨hxB, hbB⟩)
          omega
      · have hbA : b ∈ A := (hL_opp b hbL).2 hvB
        rcases hx_ab with hxA | hxB
        · have hy1 : y % 2 = 1 := by
            rcases hy_par with ⟨h, _⟩ | ⟨_, h⟩
            · rcases h with ⟨hvA', _⟩ | ⟨_, hxB'⟩
              · exact absurd hvA' (fun h' => hdisj_ab v h' hvB)
              · exact absurd hxB' (fun h' => hdisj_ab x hxA h')
            · exact h
          have hp0 : p % 2 = 0 := hpar_P.mp (.inl ⟨hxA, hbA⟩)
          omega
        · have hy0 : y % 2 = 0 := by
            rcases hy_par with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · rcases h with ⟨hvA', _⟩ | ⟨_, hxA'⟩
              · exact absurd hvA' (fun h' => hdisj_ab v h' hvB)
              · exact absurd hxA' (fun h' => hdisj_ab x h' hxB)
          have hp1 : p % 2 ≠ 0 := by
            intro h0; rcases hpar_P.mpr h0 with ⟨hxA', _⟩ | ⟨_, hbB⟩
            · exact hdisj_ab x hxA' hxB
            · exact hdisj_ab b hbA hbB
          omega
    refine ⟨hpar_py, ?_⟩
    by_contra hmid
    push Not at hmid
    rcases hmid with ⟨hp_lo, hp_hi⟩
    -- Since `(p + y) % 2 = 1` and `p < y + 1`, `r = y - p` is ODD with `1 ≤ r ≤ H + 1`!
    -- So `i = H + 1 - r` is EVEN (`0 ≤ i ≤ H`), `Z[i] ∈ L`, and `[v] ++ Z[i..H] ++ P.reverse.tail` is a `v, x`-path of length `y`!
    let r := y - p
    have hr_odd : r % 2 = 1 := by omega
    have hr_lo : 1 ≤ r := by omega
    have hr_hi : r ≤ H + 1 := by omega
    let i := H + 1 - r
    have hi_le : i ≤ H := by omega
    have hi_ev : i % 2 = 0 := by omega
    have hiL : Z[i]'(by omega) ∈ L := (halt i (by omega)).mp hi_ev
    let Suf := Kopylov.sliceFwd Z i H
    have hSp : IsSimplePath G Suf := Kopylov.sliceFwd_isSimplePath (a := i) (b := H) hZp hi_le (by omega)
    have hSlen : Suf.length = H - i + 1 := Kopylov.sliceFwd_length (a := i) (b := H) hi_le (by omega)
    have hSne : Suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hShd : Suf.head hSne = Z[i]'(by omega) := by
      rw [List.head_eq_getElem_zero, Kopylov.sliceFwd_getElem (a := i) (b := H) hi_le (by omega)]; congr 1
    have hStl : Suf.getLast hSne = b := by
      rw [List.getLast_eq_getElem, Kopylov.sliceFwd_getElem (a := i) (b := H) hi_le (by omega)]
      dsimp only [b]; congr 1; omega
    let vSuf := v :: Suf
    have hv_notS : v ∉ Suf := fun hm =>
      Finset.disjoint_left.mp hdisj_DZ (mem_singleton_self v)
        (List.mem_toFinset.mpr (sliceFwd_subset (a := i) (b := H) hi_le (by omega) hm))
    have hvSp : IsSimplePath G vSuf := by
      refine ⟨List.nodup_cons.mpr ⟨hv_notS, hSp.1⟩, ?_⟩
      cases hS : Suf with
      | nil => exact absurd hS hSne
      | cons hd tl =>
        have hhd : hd = Z[i]'(by omega) := by rw [← hShd]; simp [hS]
        subst hhd
        dsimp only [vSuf]; rw [hS]
        exact List.isChain_cons_cons.mpr ⟨(mem_filter.mp hiL).2, hS ▸ hSp.2⟩
    have hvSne : vSuf ≠ [] := by simp [vSuf]
    have hvStl : vSuf.getLast hvSne = b := by simp [vSuf, List.getLast_cons hSne, hStl]
    let Pr := P.reverse
    have hPr_p := Kopylov.isSimplePath_reverse hPp
    have hPr_ne : Pr ≠ [] := by simp [Pr, hPne]
    have hPr_hd : Pr.head hPr_ne = b := by simp [Pr, List.head_reverse, hPtl]
    have hPr_tl : Pr.getLast hPr_ne = x := by simp [Pr, List.getLast_reverse, hPhd]
    have hdisj_vSPr : ∀ w ∈ vSuf, w ∈ Pr.tail → False := by
      intro w hw1 hw2
      have hwP : w ∈ P := List.mem_reverse.mp (List.mem_of_mem_tail hw2)
      have hwXm := mem_sdiff.mp (hPsub w hwP)
      rcases List.mem_cons.mp hw1 with hwv | hwS
      · rw [hwv] at hwXm; exact hwXm.2 (mem_union_left _ (mem_singleton_self v))
      · obtain ⟨k1, hk1, hkeq⟩ := List.mem_iff_getElem.mp hwS
        rw [Kopylov.sliceFwd_length (a := i) (b := H) hi_le (by omega)] at hk1
        rw [Kopylov.sliceFwd_getElem (a := i) (b := H) hi_le (by omega)] at hkeq
        by_cases hlast : i + k1 = H
        · have hwb : w = b := by rw [← hkeq]; dsimp only [b]; congr 1
          rw [hwb] at hw2
          cases hPr : Pr with
          | nil => exact absurd hPr hPr_ne
          | cons hd tl =>
            have : hd = b := by rw [← hPr_hd]; simp [hPr]
            have hPr_p' : IsSimplePath G Pr := hPr_p
            subst this; rw [hPr, List.tail_cons] at hw2; rw [hPr] at hPr_p'
            exact (List.nodup_cons.mp hPr_p'.1).1 hw2
        · apply hwXm.2; refine mem_union_right _ (List.mem_toFinset.mpr ?_)
          rw [List.mem_iff_getElem]
          exact ⟨i + k1, by rw [List.length_dropLast, hZlen]; omega, by rw [List.getElem_dropLast]; exact hkeq⟩
    have hcat := Kopylov.isSimplePath_append_tail hvSp hPr_p hvSne hPr_ne (hvStl.trans hPr_hd.symm) hdisj_vSPr
    let Q := vSuf ++ Pr.tail
    have hQne : Q ≠ [] := by simp [Q, vSuf]
    have hQlen : Q.length = y + 1 := by
      simp only [Q, vSuf, Pr, List.length_append, List.length_cons, List.length_tail, List.length_reverse]
      omega
    have hQtl : Q.getLast hQne = x := by
      by_cases ht : Pr.tail = []
      · have hbx : b = x := by
          have hpos := List.length_pos_iff.mpr hPr_ne
          have := @List.length_tail V Pr; rw [ht] at this; simp at this
          have h1 : Pr.length = 1 := by omega
          have h2 : Pr.head hPr_ne = Pr.getLast hPr_ne := by
            rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1
          exact hPr_hd.symm.trans (h2.trans hPr_tl)
        have hbZ : b ∈ Z := List.getElem_mem (by rw [hZlen]; omega)
        exact absurd (hbx ▸ hbZ) hx_notZ
      · rw [List.getLast_append_of_ne_nil _ ht, getLast_tail_eq Pr hPr_ne ht]; exact hPr_tl
    apply hno_path
    refine ⟨Q, hcat, fun w hw => ?_, hQlen, hQne, by simp [Q, vSuf], hQtl⟩
    rcases List.mem_append.mp hw with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hS
      · exact hvS
      · exact sdiff_subset (hZsubR w (sliceFwd_subset (a := i) (b := H) hi_le (by omega) hS))
    · exact sdiff_subset (hPsub w (List.mem_reverse.mp (List.mem_of_mem_tail h2)))
  · -- `hres_extra` for III (`t = 0`): every `w ∈ X` sees `≤ H / 2 + 1` vertices in `{v} ∪ Z.dropLast`!
    intro w hw
    refine ⟨fun h2 => by omega, fun _ => ?_⟩
    rw [deg_union G hdisj_Ddrop]
    have hwS : w ∈ S := sdiff_subset hw
    -- `deg G Z.dropLast.toFinset w ≤ H / 2` (since `w` only connects to ONE parity of `Z[0..H-1]`, and `H` is even!)
    let idxW := (range H).filter (fun i => ∃ hi : i < Z.length, G.Adj w (Z[i]'hi))
    have hdegZ_eq : deg G Z.dropLast.toFinset w = idxW.card := by
      rw [deg]
      symm
      refine card_bij (fun i hi => Z[i]'(by have := mem_range.mp (mem_filter.mp hi).1; omega)) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hi_r, hi_lt, hadj⟩ := mem_filter.mp hi
        have hi_H := mem_range.mp hi_r
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hadj⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_dropLast, hZlen]; omega, by rw [List.getElem_dropLast]⟩
      · intro i1 h1 i2 h2 heq
        exact (hZp.1.getElem_inj_iff).mp heq
      · intro u hu
        obtain ⟨huZ, hadj⟩ := mem_filter.mp hu
        obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huZ)
        rw [List.length_dropLast, hZlen] at hi
        rw [List.getElem_dropLast] at hieq
        refine ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hieq ▸ hadj⟩, hieq⟩
    have hdegZ_le : idxW.card ≤ H / 2 := by
      have hw_ab := mem_union.mp (hAB_eq.symm ▸ hwS)
      have hv_ab := mem_union.mp (hAB_eq.symm ▸ hvS)
      have hsame_par : (∀ i ∈ idxW, i % 2 = 0) ∨ (∀ i ∈ idxW, i % 2 = 1) := by
        rcases hv_ab with hvA | hvB <;> rcases hw_ab with hwA | hwB
        · left; intro i hi
          obtain ⟨_, hi_lt, hadj⟩ := mem_filter.mp hi
          by_contra hne
          exact hIndA w hwA _ ((hZ_side i hi_lt).2 (by omega) |>.1 hvA) hadj
        · right; intro i hi
          obtain ⟨_, hi_lt, hadj⟩ := mem_filter.mp hi
          by_contra hne
          exact hIndB w hwB _ ((hZ_side i hi_lt).1 (by omega) |>.1 hvA) hadj
        · right; intro i hi
          obtain ⟨_, hi_lt, hadj⟩ := mem_filter.mp hi
          by_contra hne
          exact hIndA w hwA _ ((hZ_side i hi_lt).1 (by omega) |>.2 hvB) hadj
        · left; intro i hi
          obtain ⟨_, hi_lt, hadj⟩ := mem_filter.mp hi
          by_contra hne
          exact hIndB w hwB _ ((hZ_side i hi_lt).2 (by omega) |>.2 hvB) hadj
      rcases hsame_par with hall0 | hall1
      · have hsub : idxW ⊆ (range (H / 2)).image (fun q => 2 * q) := by
          intro i hi; refine mem_image.mpr ⟨i / 2, mem_range.mpr ?_, ?_⟩
          · have := mem_range.mp (mem_filter.mp hi).1; omega
          · have := hall0 i hi; omega
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
      · have hsub : idxW ⊆ (range (H / 2)).image (fun q => 2 * q + 1) := by
          intro i hi; refine mem_image.mpr ⟨i / 2, mem_range.mpr ?_, ?_⟩
          · have := mem_range.mp (mem_filter.mp hi).1; omega
          · have := hall1 i hi; omega
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
    have hdegD_le : deg G D_init w ≤ 1 := by
      have := deg_le G D_init w; simp [D_init] at this; exact this
    omega

end BuildHelpers

end OddTail556
