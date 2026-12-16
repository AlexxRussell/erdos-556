import OddMidBase
import OddMidBridge
import OddMidVossPath
import OddMidVossCycle

/-!
# Voss–Zuluaga (1977) Longest Odd Cycle Theorem

Formalizes and proves in unmodified stock Lean `4.33.1` (zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`):

**Theorem (`voss_zuluaga`):** Every 2-connected non-bipartite graph on `S` with `|S| ≥ 2d + 1`
(`d ≥ 3`) and minimum degree `≥ d` contains an odd cycle of length `ℓ ≥ 2d - 1`.

Exports:
- `OddMidVoss.voss_zuluaga` (induced subgraph `G[S]` version)
- `OddMidVoss.voss_zuluaga_graph` (`SimpleGraph W` on `Fintype W` version)
- `OddMid.voss_zuluaga` (namespace alias in `OddMid`)
-/

open SimpleGraph Finset OddMid OddMid.Kopylov

namespace OddMidVoss
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

/-! ## 1. Subtype Path Lifting and Degree Helpers -/

lemma isSimplePath_map_subtype {V : Type} {G : SimpleGraph V} {B : Finset V}
    {L : List {x : V // x ∈ B}} (hL : IsSimplePath (G.comap Subtype.val) L) :
    IsSimplePath G (L.map Subtype.val) := by
  refine ⟨hL.1.map Subtype.val_injective, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map, List.getElem_map]
  exact (isChain_iff_get L).mp hL.2 i hi

lemma deg_comap_univ_eq {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (x : {v : V // v ∈ B}) :
    deg (G.comap (@Subtype.val V (· ∈ B))) Finset.univ x = deg G B x.val := by
  unfold deg
  refine Finset.card_bij (fun y _ => y.val)
    (fun y hy => Finset.mem_filter.mpr ⟨y.prop, (Finset.mem_filter.mp hy).2⟩)
    (fun y1 _ y2 _ h => Subtype.ext h) ?_
  intro w hw
  obtain ⟨hwB, hadj⟩ := Finset.mem_filter.mp hw
  exact ⟨⟨w, hwB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-! ## 2. Connected Component Extraction & Escape-to-`C` Properties -/

/-- Extract the connected component `H` of `G[S \ V(C)]` containing an edge `a0 ~ b0`,
    together with its degree split, connectedness, `c`-avoiding escape to `C`, and `|N_C(H)| ≥ 2`. -/
lemma extract_component {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (h2c : TwoOn G S) {C : Fin ℓ → V} (hC : Cyc G S C)
    {a0 b0 : V} (ha0 : a0 ∈ S \ verts C) (hb0 : b0 ∈ S \ verts C) (hab : G.Adj a0 b0) :
    ∃ H : Finset V,
      H ⊆ S \ verts C ∧ 2 ≤ H.card ∧
      (∀ v ∈ H, deg G H v + deg G (verts C) v = deg G S v) ∧
      IsConnectedG (G.comap (@Subtype.val V (· ∈ H))) ∧
      (∀ c ∈ H, ∀ u ∈ H, u ≠ c →
        ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ H) ∧ c ∉ L ∧
          ∃ hne : L ≠ [], L.head hne = u ∧ ∃ i : Fin ℓ, G.Adj (L.getLast hne) (C i)) ∧
      (∃ i1 i2 : Fin ℓ, i1 ≠ i2 ∧
        (∃ v1 ∈ H, G.Adj v1 (C i1)) ∧ (∃ v2 ∈ H, G.Adj v2 (C i2))) := by
  classical
  let R := S \ verts C
  let GR : SimpleGraph R := G.comap Subtype.val
  let H : Finset V := R.filter (fun v => ∃ hv : v ∈ R, ∃ L : List R,
    IsSimplePath GR L ∧ ∃ hne : L ≠ [], L.head hne = ⟨a0, ha0⟩ ∧ L.getLast hne = ⟨v, hv⟩)
  have hHR : H ⊆ R := Finset.filter_subset _ R
  have hHS : H ⊆ S := hHR.trans Finset.sdiff_subset
  have hHdisj : Disjoint H (verts C) :=
    Finset.disjoint_of_subset_left hHR Finset.sdiff_disjoint
  have hVsub : verts C ⊆ S := Finset.image_subset_iff.mpr fun i _ => hC.mem i
  have ha0H : a0 ∈ H := Finset.mem_filter.mpr ⟨ha0, ha0, [⟨a0, ha0⟩],
    ⟨List.nodup_singleton _, List.isChain_singleton _⟩, by simp, rfl, rfl⟩
  have hb0H : b0 ∈ H := by
    refine Finset.mem_filter.mpr ⟨hb0, hb0, [⟨a0, ha0⟩, ⟨b0, hb0⟩], ⟨?_, ?_⟩, by simp, rfl, rfl⟩
    · simp [Subtype.ext_iff, hab.ne]
    · simp [GR, hab]
  have hH2 : 2 ≤ H.card := by
    have hsub : ({a0, b0} : Finset V) ⊆ H := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
      · exact ha0H
      · exact (Finset.mem_singleton.mp h) ▸ hb0H
    simpa [Finset.card_pair hab.ne] using Finset.card_le_card hsub
  -- `H` is closed under edges within `R`.
  have hclosed : ∀ u ∈ H, ∀ v ∈ R, G.Adj u v → v ∈ H := by
    intro u huH v hvR huv
    obtain ⟨_, huR, L, hLp, hLne, hLhd, hLtl⟩ := Finset.mem_filter.mp huH
    by_cases hvL : (⟨v, hvR⟩ : R) ∈ L
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hvL
      let Q := sliceFwd L 0 k
      have hQp := sliceFwd_isSimplePath hLp (a := 0) (b := k) (by omega) hk
      have hQne := sliceFwd_ne_nil (P := L) (a := 0) (b := k) (by omega) hk
      refine Finset.mem_filter.mpr ⟨hvR, hvR, Q, hQp, hQne, ?_, ?_⟩
      · rw [sliceFwd_head (by omega) hk, ← List.head_eq_getElem_zero hLne, hLhd]
      · rw [sliceFwd_getLast (by omega) hk, hkeq]
    · have hLv : IsSimplePath GR (L ++ [⟨v, hvR⟩]) :=
        isSimplePath_append_edge hLp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hLne (by simp)
          (by simpa [hLtl, GR] using huv)
          (fun a ha hb => hvL ((List.mem_singleton.mp hb) ▸ ha))
      exact Finset.mem_filter.mpr ⟨hvR, hvR, L ++ [⟨v, hvR⟩], hLv, by simp,
        by rw [List.head_append_of_ne_nil hLne, hLhd], by simp⟩
  -- Degree split for every `v ∈ H`.
  have hdeg_split : ∀ v ∈ H, deg G H v + deg G (verts C) v = deg G S v := by
    intro v hvH
    have heq : (H ∪ verts C).filter (G.Adj v) = S.filter (G.Adj v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hwH | hwC, hadj⟩
        · exact ⟨hHS hwH, hadj⟩
        · exact ⟨hVsub hwC, hadj⟩
      · rintro ⟨hwS, hadj⟩
        by_cases hwC : w ∈ verts C
        · exact ⟨.inr hwC, hadj⟩
        · exact ⟨.inl (hclosed v hvH w (Finset.mem_sdiff.mpr ⟨hwS, hwC⟩) hadj), hadj⟩
    have h1 := deg_union G hHdisj v
    unfold deg at h1 ⊢
    rw [heq] at h1; omega
  -- Helper: any simple path in `G[S]` starting at `u ∈ H` and staying in `R` stays in `H`!
  have hpath_in_H : ∀ L : List V, IsSimplePath G L → (∀ z ∈ L, z ∈ R) →
      ∀ hne : L ≠ [], L.head hne ∈ H → ∀ z ∈ L, z ∈ H := by
    intro L hLp hLR hne hhd z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    clear hz
    induction k with
    | zero => simpa [List.head_eq_getElem_zero] using hhd
    | succ k ih =>
      have hprev := ih (by omega)
      have hadj := (isChain_iff_get L).mp hLp.2 k hk
      exact hclosed _ hprev _ (hLR _ (List.getElem_mem hk)) hadj
  -- `G[H]` is connected!
  have hHconn : IsConnectedG (G.comap (@Subtype.val V (· ∈ H))) := by
    intro u v
    obtain ⟨_, huR, Lu, hLup, hLune, hLuhd, hLutl⟩ := Finset.mem_filter.mp u.prop
    obtain ⟨_, hvR, Lv, hLvp, hLvne, hLvhd, hLvtl⟩ := Finset.mem_filter.mp v.prop
    have hLu_H : ∀ z ∈ Lu.map Subtype.val, z ∈ H :=
      hpath_in_H (Lu.map Subtype.val) (isSimplePath_map_subtype hLup)
        (fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.prop)
        (mt List.map_eq_nil_iff.mp hLune) (by rw [List.head_map, hLuhd]; exact ha0H)
    have hLv_H : ∀ z ∈ Lv.map Subtype.val, z ∈ H :=
      hpath_in_H (Lv.map Subtype.val) (isSimplePath_map_subtype hLvp)
        (fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.prop)
        (mt List.map_eq_nil_iff.mp hLvne) (by rw [List.head_map, hLvhd]; exact ha0H)
    let LuV : List {x : V // x ∈ H} := Lu.pmap (fun w hw => ⟨w.val, hLu_H w.val (List.mem_map_of_mem hw)⟩) (fun _ h => h)
    let LvV : List {x : V // x ∈ H} := Lv.pmap (fun w hw => ⟨w.val, hLv_H w.val (List.mem_map_of_mem hw)⟩) (fun _ h => h)
    have hLuV_ch : LuV.reverse.IsChain (G.comap Subtype.val).Adj := by
      rw [isChain_iff_get]
      intro i hi
      simp only [LuV, List.length_reverse, List.length_pmap] at hi
      simp only [LuV, List.getElem_reverse, List.getElem_pmap, List.length_pmap]
      have hstep := (isChain_iff_get Lu).mp hLup.2 (Lu.length - 1 - (i + 1)) (by omega)
      have h1 : Lu.length - 1 - (i + 1) + 1 = Lu.length - 1 - i := by omega
      simpa [h1, GR] using hstep.symm
    have hLvV_ch : LvV.IsChain (G.comap Subtype.val).Adj := by
      rw [isChain_iff_get]
      intro i hi
      simp only [LvV, List.length_pmap] at hi
      simp only [LvV, List.getElem_pmap]
      exact (isChain_iff_get Lv).mp hLvp.2 i hi
    let raw := LuV.reverse ++ LvV.tail
    have hLuV_ne : LuV ≠ [] := by simp [LuV, hLune]
    have hLuVr_ne : LuV.reverse ≠ [] := by simpa using hLuV_ne
    have hLvV_ne : LvV ≠ [] := by simp [LvV, hLvne]
    have hraw_ne : raw ≠ [] := List.append_ne_nil_of_left_ne_nil hLuVr_ne _
    have hjoin : LuV.reverse.getLast hLuVr_ne = LvV.head hLvV_ne := by
      apply Subtype.ext
      rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      simp only [LuV, LvV, List.getElem_pmap]
      have h1 := congrArg Subtype.val ((List.head_eq_getElem_zero hLune).symm.trans hLuhd)
      have h2 := congrArg Subtype.val ((List.head_eq_getElem_zero hLvne).symm.trans hLvhd)
      exact h1.trans h2.symm
    have hraw_ch : raw.IsChain (G.comap Subtype.val).Adj := by
      rw [isChain_iff_get]
      intro i hi
      rw [List.length_append] at hi
      by_cases h1 : i + 1 < LuV.reverse.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (isChain_iff_get _).mp hLuV_ch i h1
      · by_cases h2 : i + 1 = LuV.reverse.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast : LuV.reverse[i]'(by omega) = LuV.reverse.getLast hLuVr_ne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hlast, hjoin]
          have h0 : i + 1 - LuV.reverse.length = 0 := by omega
          simp only [h0, List.getElem_tail]
          rw [List.head_eq_getElem_zero]
          have hLv2 : 1 < LvV.length := by have := @List.length_tail _ LvV; omega
          exact (isChain_iff_get _).mp hLvV_ch 0 hLv2
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_tail]
          have hstep := (isChain_iff_get _).mp hLvV_ch (i - LuV.reverse.length + 1) (by
            have := @List.length_tail _ LvV; omega)
          convert hstep using 2; omega
    obtain ⟨Q, hQp, _, hQne, hQhd, hQtl⟩ := simplify_chain raw hraw_ne hraw_ch
    refine ⟨Q, hQp, hQne, ?_, ?_⟩
    · apply Subtype.ext
      rw [hQhd, List.head_append_of_ne_nil hLuVr_ne, List.head_reverse, List.getLast_eq_getElem]
      simp only [LuV, List.getElem_pmap, List.length_pmap]
      exact congrArg Subtype.val ((List.getLast_eq_getElem hLune).symm.trans hLutl)
    · apply Subtype.ext
      rw [hQtl]
      by_cases htl0 : LvV.tail = []
      · have hLv1 : Lv.length = 1 := by
          have := congrArg List.length htl0
          simp only [LvV, List.length_tail, List.length_pmap, List.length_nil] at this
          have := List.length_pos_iff.mpr hLvne; omega
        simp only [raw, htl0, List.append_nil]
        rw [hjoin, List.head_eq_getElem_zero]
        simp only [LvV, List.getElem_pmap]
        have heq : Lv[0]'(by omega) = Lv.getLast hLvne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact congrArg Subtype.val (heq.trans hLvtl)
      · rw [List.getLast_append_of_ne_nil _ htl0, List.getLast_tail, List.getLast_eq_getElem]
        simp only [LvV, List.getElem_pmap, List.length_pmap]
        exact congrArg Subtype.val ((List.getLast_eq_getElem hLvne).symm.trans hLvtl)
  -- Helper: given ANY path `Q` in `G[S]` from `u ∈ H` to `z ∈ verts C`, the prefix before the first
  -- hit on `verts C` stays in `H` and its last vertex is adjacent to some `C i` (and equals that hit)!
  have hhit_C : ∀ (u : V) (hu : u ∈ H) (Q : List {x : V // x ∈ S}),
      IsSimplePath (G.comap Subtype.val) Q → ∀ hQne : Q ≠ [],
      (Q.head hQne).val = u → (Q.getLast hQne).val ∈ verts C →
      ∃ (k : ℕ) (hk : 0 < k) (hklt : k < Q.length),
        let P := (sliceFwd Q 0 (k - 1)).map Subtype.val
        IsSimplePath G P ∧ (∀ z ∈ P, z ∈ H) ∧
        (∀ z ∈ P, z ∈ Q.map Subtype.val) ∧
        ∃ hPne : P ≠ [], P.head hPne = u ∧
        ∃ i : Fin ℓ, C i = (Q[k]'hklt).val ∧ G.Adj (P.getLast hPne) (C i) := by
    intro u hu Q hQp hQne hQhd hQtl
    have hex : ∃ k : ℕ, ∃ hk : k < Q.length, (Q[k]'hk).val ∈ verts C :=
      ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) (by omega), by
        rw [← List.getLast_eq_getElem hQne]; exact hQtl⟩
    let k := Nat.find hex
    obtain ⟨hklt, hQkC⟩ := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hQ0 : (Q[k]'hklt).val = u := by
        have h1 : Q[k]'hklt = Q[0]'(by omega) := by congr 1
        rw [h1, ← List.head_eq_getElem_zero hQne, hQhd]
      exact (Finset.mem_sdiff.mp (hHR hu)).2 (hQ0 ▸ hQkC)
    let Psub := sliceFwd Q 0 (k - 1)
    let P := Psub.map Subtype.val
    have hPsub_p := sliceFwd_isSimplePath hQp (a := 0) (b := k - 1) (by omega) (by omega)
    have hPsub_ne := sliceFwd_ne_nil (P := Q) (a := 0) (b := k - 1) (by omega) (by omega)
    have hPp : IsSimplePath G P := isSimplePath_map_subtype hPsub_p
    have hPne : P ≠ [] := mt List.map_eq_nil_iff.mp hPsub_ne
    have hPhd : P.head hPne = u := by
      rw [List.head_map, sliceFwd_head (by omega) (by omega), ← List.head_eq_getElem_zero hQne, hQhd]
    have hPR : ∀ z ∈ P, z ∈ R := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨idx, _, hidx_le, hidx_lt, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hw
      refine Finset.mem_sdiff.mpr ⟨(Q[idx]'hidx_lt).prop, ?_⟩
      intro hmemC
      exact Nat.find_min hex (by omega : idx < k) ⟨hidx_lt, hmemC⟩
    have hPH : ∀ z ∈ P, z ∈ H := hpath_in_H P hPp hPR hPne (hPhd.symm ▸ hu)
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hQkC
    refine ⟨k, hk_pos, hklt, hPp, hPH, ?_, hPne, hPhd, i, hi_eq, ?_⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨idx, _, _, hidx_lt, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hw
      exact List.mem_map_of_mem (List.getElem_mem hidx_lt)
    · rw [List.getLast_map, sliceFwd_getLast (by omega) (by omega), hi_eq]
      have hstep := (isChain_iff_get Q).mp hQp.2 (k - 1) (by omega)
      have h1 : k - 1 + 1 = k := by omega
      simpa [h1] using hstep
  -- Property (E1): `c`-avoiding escape in `H` to a vertex adjacent to `C`.
  have hE1 : ∀ c ∈ H, ∀ u ∈ H, u ≠ c →
      ∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ H) ∧ c ∉ L ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ ∃ i : Fin ℓ, G.Adj (L.getLast hne) (C i) := by
    intro c hc u hu huc
    let i0 : Fin ℓ := ⟨0, by omega⟩
    have hC0_ne : (⟨C i0, hC.mem i0⟩ : {x : V // x ∈ S}) ≠ ⟨c, hHS hc⟩ := by
      intro h
      have h1 : C i0 = c := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp (hHR hc)).2 (h1 ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
    obtain ⟨Q, hQp, hcQ, hQne, hQhd, hQtl⟩ :=
      h2c.2 ⟨c, hHS hc⟩ ⟨u, hHS hu⟩ ⟨C i0, hC.mem i0⟩ (fun h => huc (congrArg Subtype.val h)) hC0_ne
    obtain ⟨k, _, _, hPp, hPH, hPsubQ, hPne, hPhd, i, _, hadj⟩ :=
      hhit_C u hu Q hQp hQne (congrArg Subtype.val hQhd)
        (by rw [congrArg Subtype.val hQtl]; exact Finset.mem_image_of_mem C (Finset.mem_univ _))
    refine ⟨(sliceFwd Q 0 (k - 1)).map Subtype.val, hPp, hPH, ?_, hPne, hPhd, i, hadj⟩
    intro hcP
    obtain ⟨w, hwQ, hwc⟩ := List.mem_map.mp (hPsubQ c hcP)
    exact hcQ ((Subtype.ext hwc : w = ⟨c, hHS hc⟩) ▸ hwQ)
  -- Property (E2): `H` has at least two distinct neighbors on `C`!
  have hE2 : ∃ i1 i2 : Fin ℓ, i1 ≠ i2 ∧
      (∃ v1 ∈ H, G.Adj v1 (C i1)) ∧ (∃ v2 ∈ H, G.Adj v2 (C i2)) := by
    obtain ⟨L1, _, hL1H, _, hL1ne, _, i1, h1adj⟩ := hE1 b0 hb0H a0 ha0H hab.ne
    let i1' := OddMid.step i1
    have hi1_ne : i1' ≠ i1 := by
      intro h; have hv := congrArg Fin.val h
      change (i1.val + 1) % ℓ = i1.val at hv
      have := i1.isLt
      by_cases hlt : i1.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i1.val + 1 = ℓ by omega, Nat.mod_self] at hv; omega
    have ha0_ne : (⟨a0, hHS ha0H⟩ : {x : V // x ∈ S}) ≠ ⟨C i1, hC.mem i1⟩ := by
      intro h
      have h1 : a0 = C i1 := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp ha0).2 (h1.symm ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
    have hCi1'_ne : (⟨C i1', hC.mem i1'⟩ : {x : V // x ∈ S}) ≠ ⟨C i1, hC.mem i1⟩ := fun h =>
      hi1_ne (hC.inj (congrArg Subtype.val h))
    obtain ⟨Q, hQp, hCi1Q, hQne, hQhd, hQtl⟩ :=
      h2c.2 ⟨C i1, hC.mem i1⟩ ⟨a0, hHS ha0H⟩ ⟨C i1', hC.mem i1'⟩ ha0_ne hCi1'_ne
    obtain ⟨k, _, hklt, _, hPH, _, hPne, _, i2, hCi2_eq, h2adj⟩ :=
      hhit_C a0 ha0H Q hQp hQne (congrArg Subtype.val hQhd)
        (by rw [congrArg Subtype.val hQtl]; exact Finset.mem_image_of_mem C (Finset.mem_univ _))
    have hi12 : i1 ≠ i2 := by
      intro hEq; subst hEq
      have hsubEq : Q[k]'hklt = ⟨C i1, hC.mem i1⟩ := Subtype.ext hCi2_eq.symm
      exact hCi1Q (hsubEq ▸ List.getElem_mem hklt)
    exact ⟨i1, i2, hi12, ⟨_, hL1H _ (List.getLast_mem hL1ne), h1adj⟩,
      ⟨_, hPH _ (List.getLast_mem hPne), h2adj⟩⟩
  exact ⟨H, hHR, hH2, hdeg_split, hHconn, hE1, hE2⟩

/-! ## 3. Master Voss–Zuluaga Theorem (`voss_zuluaga`) -/

/-- **Voss–Zuluaga (1977):**
    Every 2-connected non-bipartite induced subgraph `G[S]` with `|S| ≥ 2d + 1` (`d ≥ 3`)
    and minimum degree `≥ d` contains an odd cycle of length `ℓ ≥ 2d - 1`. -/
theorem voss_zuluaga {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hd3 : 3 ≤ d) (hcard : 2 * d + 1 ≤ S.card)
    (h2c : OddMid.TwoOn G S) (hnb : ¬ OddMid.Bip G S)
    (hdeg : ∀ x ∈ S, d ≤ OddMid.deg G S x) :
    ∃ ℓ, 2 * d - 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G S ℓ := by
  classical
  -- Step 1: Extract a longest odd cycle `C` of length `ℓ`.
  obtain ⟨ℓ₀, hℓ₀3, hℓ₀odd, hℓ₀has⟩ := exists_odd_cycle_of_not_bip h2c.1 hnb
  have hcyc_le : ∀ m, HasC G S m → m ≤ S.card := by
    rintro m ⟨f, cf⟩
    have hsub : verts f ⊆ S := Finset.image_subset_iff.mpr fun i _ => cf.mem i
    have hvc : (verts f).card = m := by
      unfold verts; rw [Finset.card_image_of_injective _ cf.inj, Finset.card_univ, Fintype.card_fin]
    exact hvc ▸ Finset.card_le_card hsub
  let validLens : Finset ℕ := (Finset.range (S.card + 1)).filter (fun m =>
    3 ≤ m ∧ m % 2 = 1 ∧ HasC G S m)
  have hℓ₀_mem : ℓ₀ ∈ validLens := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcyc_le ℓ₀ hℓ₀has)), hℓ₀3, hℓ₀odd, hℓ₀has⟩
  let ℓ := validLens.max' ⟨ℓ₀, hℓ₀_mem⟩
  have hℓ_mem : ℓ ∈ validLens := Finset.max'_mem validLens ⟨ℓ₀, hℓ₀_mem⟩
  obtain ⟨_, hℓ3, hℓodd, ⟨C, hC⟩⟩ := Finset.mem_filter.mp hℓ_mem
  have hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ := fun m hm3 hmodd hmhas =>
    Finset.le_max' validLens m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcyc_le m hmhas)), hm3, hmodd, hmhas⟩)
  by_cases hgoal : 2 * d - 1 ≤ ℓ
  · exact ⟨ℓ, hgoal, hℓodd, ⟨C, hC⟩⟩
  exfalso
  have hℓ_le : ℓ ≤ 2 * d - 3 := by omega
  -- Step 2: `S \ verts C` cannot be an independent set.
  have hnot_ind : ¬ Ind G (S \ verts C) := fun hind => by
    have hlonger := independent_complement_kill hd3 hcard hℓ3 hℓ_le hdeg hC hind
    have := hmax (ℓ + 2) (by omega) (by omega) hlonger
    omega
  unfold Ind at hnot_ind
  push Not at hnot_ind
  obtain ⟨a0, ha0, b0, hb0, hab⟩ := hnot_ind
  -- Step 3: Extract connected component `H` of `G[S \ verts C]` containing `a0 ~ b0`.
  obtain ⟨H, hHR, hH2, hdeg_split, hHconn, hE1, hE2⟩ := extract_component hℓ3 h2c hC ha0 hb0 hab
  have hHS : H ⊆ S := hHR.trans Finset.sdiff_subset
  have hH_notC : ∀ z ∈ H, z ∉ verts C := fun z hz => (Finset.mem_sdiff.mp (hHR hz)).2
  let NC (v : V) : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => G.Adj v (C i))
  have hNC_card : ∀ v : V, (NC v).card = deg G (verts C) v := fun v =>
    (deg_image G C hC.inj Finset.univ v).symm
  have hdeg_H_NC : ∀ v ∈ H, d ≤ deg G H v + (NC v).card := fun v hv => by
    rw [hNC_card v, hdeg_split v hv]; exact hdeg v (hHS hv)
  -- Helper: kill whenever `x, y ∈ H` have distinct `C`-neighbors and long or opposite-parity paths in `H`.
  have hkill_xy : ∀ {x y : V} {u v : Fin ℓ}, u ∈ NC x → v ∈ NC y → u ≠ v →
      ((∃ L : List V, IsSimplePath G L ∧ (∀ z ∈ L, z ∈ H) ∧
        ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = y ∧ 2 * d - 5 ≤ L.length - 1) ∨
       (∃ L₁ L₂ : List V, IsSimplePath G L₁ ∧ IsSimplePath G L₂ ∧
        (∀ z ∈ L₁, z ∈ H) ∧ (∀ z ∈ L₂, z ∈ H) ∧
        (∃ h1 : L₁ ≠ [], L₁.head h1 = x ∧ L₁.getLast h1 = y) ∧
        (∃ h2 : L₂ ≠ [], L₂.head h2 = x ∧ L₂.getLast h2 = y) ∧
        (L₁.length - 1) % 2 ≠ (L₂.length - 1) % 2 ∧
        2 * d - 6 ≤ (L₁.length - 1) + (L₂.length - 1))) → False := by
    intro x y u v hu hv huv hdisj
    have hux : G.Adj (C u) x := (Finset.mem_filter.mp hu).2.symm
    have hvy : G.Adj y (C v) := (Finset.mem_filter.mp hv).2
    rcases hdisj with ⟨L, hLp, hLH, hLne, hLhd, hLtl, hLlen⟩ |
      ⟨L₁, L₂, h1p, h2p, h1H, h2H, ⟨h1ne, h1hd, h1tl⟩, ⟨h2ne, h2hd, h2tl⟩, hpar, hsum⟩
    · have hbd := (rule1_bound hℓ3 hℓodd hmax hC hLp
        (fun z hz => hHS (hLH z hz)) (fun z hz => hH_notC z (hLH z hz))
        hLne huv (hLhd.symm ▸ hux) (hLtl.symm ▸ hvy)).1
      omega
    · have hbd := rule2_bound hℓ3 hℓodd hmax hC h1p h2p
        (fun z hz => hHS (h1H z hz)) (fun z hz => hHS (h2H z hz))
        (fun z hz => hH_notC z (h1H z hz)) (fun z hz => hH_notC z (h2H z hz))
        h1ne h2ne huv (h1hd.symm ▸ hux) (h1tl.symm ▸ hvy)
        (h2hd.symm ▸ hux) (h2tl.symm ▸ hvy) hpar
      omega
  -- Pick `x₀ ∈ H` maximizing `(NC v).card`.
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀H, hx₀_max⟩ := Finset.exists_max_image H (fun v => (NC v).card) hHne
  -- **CASE I: `M_C ≤ 1` (every `v ∈ H` has `(NC v).card ≤ 1`)!**
  by_cases hCase1 : (NC x₀).card ≤ 1
  · have hdeg_H_ge : ∀ v ∈ H, d - 1 ≤ deg G H v := fun v hv => by
      have h1 := hdeg_H_NC v hv; have h2 := hx₀_max v hv; omega
    have hH3 : 3 ≤ H.card := by
      have h1 := hdeg_H_ge x₀ hx₀H
      have hle : deg G H x₀ ≤ H.card - 1 := by
        rw [← Finset.card_erase_of_mem hx₀H]
        exact Finset.card_le_card fun z hz =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, (Finset.mem_filter.mp hz).1⟩
      omega
    -- **Subcase Ia: `H` is 2-connected!**
    by_cases hH2c : TwoOn G H
    · obtain ⟨i1, i2, hi12, ⟨x, hxH, hx1⟩, ⟨y, hyH, hy2⟩⟩ := hE2
      have hxy : x ≠ y := by
        rintro rfl
        have hsub : ({i1, i2} : Finset (Fin ℓ)) ⊆ NC x := by
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
          · exact (Finset.mem_singleton.mp h) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hi12] at hle
        have := hx₀_max x hxH; omega
      have hres := dual_parity_xy_path (W := {v : V // v ∈ H}) (H := G.comap Subtype.val)
        (by rw [Fintype.card_coe]; exact hH3) hH2c (x := ⟨x, hxH⟩) (y := ⟨y, hyH⟩)
        (fun h => hxy (congrArg Subtype.val h)) (d := d - 1) (by omega)
        (fun v _ _ => by rw [deg_comap_univ_eq]; exact hdeg_H_ge v.val v.prop)
      refine hkill_xy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩) hi12 ?_
      rcases hres with ⟨L, ⟨hLp, hLne, hLhd, hLtl⟩, hLlen⟩ |
        ⟨L₁, L₂, ⟨h1p, h1ne, h1hd, h1tl⟩, ⟨h2p, h2ne, h2hd, h2tl⟩, hpar, hsum⟩
      · left
        refine ⟨L.map Subtype.val, isSimplePath_map_subtype hLp,
          fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.prop,
          mt List.map_eq_nil_iff.mp hLne, by rw [List.head_map, hLhd], by rw [List.getLast_map, hLtl],
          by simp only [List.length_map]; omega⟩
      · right
        refine ⟨L₁.map Subtype.val, L₂.map Subtype.val,
          isSimplePath_map_subtype h1p, isSimplePath_map_subtype h2p,
          fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.prop,
          fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.prop,
          ⟨mt List.map_eq_nil_iff.mp h1ne, by rw [List.head_map, h1hd], by rw [List.getLast_map, h1tl]⟩,
          ⟨mt List.map_eq_nil_iff.mp h2ne, by rw [List.head_map, h2hd], by rw [List.getLast_map, h2tl]⟩,
          by simp only [List.length_map]; omega, by simp only [List.length_map]; omega⟩
    -- **Subcase Ib: `H` is NOT 2-connected! Extract a minimal end-block `(B₁, c₁)`.**
    · let GoodSub (B : Finset V) : Prop :=
        B ⊆ H ∧ 2 ≤ B.card ∧ B.card < H.card ∧
        ∃ c ∈ B, ∀ a ∈ B.erase c, ∀ b ∈ H \ B, ¬ G.Adj a b
      have hex_good : ∃ B ∈ H.powerset, GoodSub B := by
        obtain ⟨T, z, u, v, huT, huz, hvT, hvz, hsep⟩ :=
          reach_cut (G.comap (@Subtype.val V (· ∈ H))) (by rw [Fintype.card_coe]; exact hH3) hH2c
        let T' := (T.erase z).image Subtype.val
        let B := insert z.val T'
        have hT'H : T' ⊆ H := Finset.image_subset_iff.mpr fun w _ => w.prop
        have hznot : z.val ∉ T' := by
          intro h; obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
          exact (Finset.mem_erase.mp hw).1 (Subtype.ext hweq)
        have hBH : B ⊆ H := Finset.insert_subset z.prop hT'H
        have huB : u.val ∈ T' := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨huz, huT⟩)
        have hvnot : v.val ∉ B := by
          intro h; rcases Finset.mem_insert.mp h with h1 | h2
          · exact hvz (Subtype.ext h1)
          · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h2
            exact hvT ((Subtype.ext hweq : w = v) ▸ (Finset.mem_erase.mp hw).2)
        refine ⟨B, Finset.mem_powerset.mpr hBH, hBH, ?_, ?_, z.val, Finset.mem_insert_self _ _, ?_⟩
        · rw [Finset.card_insert_of_notMem hznot]
          have := Finset.card_pos.mpr ⟨u.val, huB⟩; omega
        · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hBH, fun hEq => hvnot ((Finset.ext_iff.mp hEq v.val).mpr v.prop)⟩)
        · intro a ha b hb hadj
          rw [Finset.erase_insert hznot] at ha
          obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hbH, hbnB⟩ := Finset.mem_sdiff.mp hb
          have hbz : (⟨b, hbH⟩ : {x : V // x ∈ H}) ≠ z := by
            intro h; have h1 : b = z.val := congrArg Subtype.val h
            exact hbnB (h1.symm ▸ Finset.mem_insert_self z.val T')
          have hbT := (hsep w (Finset.mem_of_mem_erase hwT) ⟨b, hbH⟩ hadj).resolve_right hbz
          exact hbnB (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbz, hbT⟩)))
      let goodSet := H.powerset.filter GoodSub
      have hgood_ne : goodSet.Nonempty := by
        obtain ⟨B, hBp, hBg⟩ := hex_good; exact ⟨B, Finset.mem_filter.mpr ⟨hBp, hBg⟩⟩
      obtain ⟨B₁, hB₁_mem, hB₁_min⟩ := Finset.exists_min_image goodSet Finset.card hgood_ne
      obtain ⟨_, hB₁H, hB₁2, hB₁lt, c₁, hc₁B, hB₁cut⟩ := Finset.mem_filter.mp hB₁_mem
      -- Every `a ∈ B₁.erase c₁` has all its `H`-neighbors inside `B₁`, hence `deg G B₁ a ≥ d - 1 ≥ 2`.
      have hdeg_B₁ : ∀ a ∈ B₁.erase c₁, d - 1 ≤ deg G B₁ a := by
        intro a ha
        have haH : a ∈ H := hB₁H (Finset.mem_of_mem_erase ha)
        have hsub : H.filter (G.Adj a) ⊆ B₁.filter (G.Adj a) := by
          intro b hb
          obtain ⟨hbH, hadj⟩ := Finset.mem_filter.mp hb
          refine Finset.mem_filter.mpr ⟨?_, hadj⟩
          by_contra hbn
          exact hB₁cut a ha b (Finset.mem_sdiff.mpr ⟨hbH, hbn⟩) hadj
        have hle := Finset.card_le_card hsub
        have := hdeg_H_ge a haH
        unfold deg at hle this ⊢; omega
      have hB₁3 : 3 ≤ B₁.card := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc₁B]; omega : 0 < (B₁.erase c₁).card)
        have h1 := hdeg_B₁ a ha
        have haB : a ∈ B₁ := Finset.mem_of_mem_erase ha
        have hle : deg G B₁ a ≤ B₁.card - 1 := by
          rw [← Finset.card_erase_of_mem haB]
          exact Finset.card_le_card fun z hz =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, (Finset.mem_filter.mp hz).1⟩
        omega
      -- Minimality forces `B₁` to be 2-connected!
      have hB₁_2c : TwoOn G B₁ := by
        by_contra hnot2
        obtain ⟨T', z', u', v', hu'T, hu'z, hv'T, hv'z, hsep'⟩ :=
          reach_cut (G.comap (@Subtype.val V (· ∈ B₁))) (by rw [Fintype.card_coe]; exact hB₁3) hnot2
        let T'v := (T'.erase z').image Subtype.val
        let A' := insert z'.val T'v
        let D' := B₁ \ T'v
        have hT'v_sub : T'v ⊆ B₁ := Finset.image_subset_iff.mpr fun w _ => w.prop
        have hz'not : z'.val ∉ T'v := by
          intro h; obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
          exact (Finset.mem_erase.mp hw).1 (Subtype.ext hweq)
        have hA'sub : A' ⊆ B₁ := Finset.insert_subset z'.prop hT'v_sub
        have hD'sub : D' ⊆ B₁ := Finset.sdiff_subset
        have hz'D' : z'.val ∈ D' := Finset.mem_sdiff.mpr ⟨z'.prop, hz'not⟩
        have hu'A : u'.val ∈ T'v := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu'z, hu'T⟩)
        have hv'notT : v'.val ∉ T'v := by
          intro h; obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
          exact hv'T ((Subtype.ext hweq : w = v') ▸ (Finset.mem_erase.mp hw).2)
        have hv'D : v'.val ∈ D'.erase z'.val := Finset.mem_erase.mpr
          ⟨fun h => hv'z (Subtype.ext h), Finset.mem_sdiff.mpr ⟨v'.prop, hv'notT⟩⟩
        have hno_AD : ∀ a ∈ T'v, ∀ b ∈ D'.erase z'.val, ¬ G.Adj a b := by
          intro a ha b hb hadj
          obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hbz, hbD⟩ := Finset.mem_erase.mp hb
          obtain ⟨hbB, hbnT⟩ := Finset.mem_sdiff.mp hbD
          have hbz' : (⟨b, hbB⟩ : {x : V // x ∈ B₁}) ≠ z' := fun h => hbz (congrArg Subtype.val h)
          have hbT := (hsep' w (Finset.mem_of_mem_erase hwT) ⟨b, hbB⟩ hadj).resolve_right hbz'
          exact hbnT (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbz', hbT⟩))
        have hA'2 : 2 ≤ A'.card := by
          rw [Finset.card_insert_of_notMem hz'not]
          have := Finset.card_pos.mpr ⟨u'.val, hu'A⟩; omega
        have hD'2 : 2 ≤ D'.card := by
          have := Finset.card_pos.mpr ⟨v'.val, hv'D⟩
          rw [Finset.card_erase_of_mem hz'D'] at this; omega
        have hA'lt : A'.card < B₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hA'sub, fun hEq => by
            have hvA : v'.val ∈ A' := (Finset.ext_iff.mp hEq v'.val).mpr v'.prop
            rcases Finset.mem_insert.mp hvA with h | h
            · exact hv'z (Subtype.ext h)
            · exact hv'notT h⟩)
        have hD'lt : D'.card < B₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hD'sub, fun hEq => (Finset.mem_sdiff.mp ((Finset.ext_iff.mp hEq u'.val).mpr u'.prop)).2 hu'A⟩)
        by_cases hc₁T : c₁ ∈ T'v
        · -- `c₁ ∉ D'`, so `D'` is a strictly smaller `GoodSub`!
          have hD'good : D' ∈ goodSet := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hD'sub.trans hB₁H),
              hD'sub.trans hB₁H, hD'2, by omega, z'.val, hz'D', ?_⟩
            intro a ha b hb hadj
            obtain ⟨hbH, hbnD⟩ := Finset.mem_sdiff.mp hb
            by_cases hbB₁ : b ∈ B₁
            · have hbT : b ∈ T'v := by
                by_contra hnt; exact hbnD (Finset.mem_sdiff.mpr ⟨hbB₁, hnt⟩)
              exact hno_AD b hbT a ha hadj.symm
            · have ha_ne_c₁ : a ≠ c₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).2 (h ▸ hc₁T)
              exact hB₁cut a (Finset.mem_erase.mpr ⟨ha_ne_c₁, hD'sub (Finset.mem_of_mem_erase ha)⟩)
                b (Finset.mem_sdiff.mpr ⟨hbH, hbB₁⟩) hadj
          have := hB₁_min D' hD'good; omega
        · -- `c₁ ∉ A'.erase z' = T'v`, so `A'` is a strictly smaller `GoodSub`!
          have hA'good : A' ∈ goodSet := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hA'sub.trans hB₁H),
              hA'sub.trans hB₁H, hA'2, by omega, z'.val, Finset.mem_insert_self _ _, ?_⟩
            intro a ha b hb hadj
            rw [Finset.erase_insert hz'not] at ha
            obtain ⟨hbH, hbnA⟩ := Finset.mem_sdiff.mp hb
            by_cases hbB₁ : b ∈ B₁
            · have hbz' : b ≠ z'.val := fun h => hbnA (h ▸ Finset.mem_insert_self _ _)
              have hbnT : b ∉ T'v := fun h => hbnA (Finset.mem_insert_of_mem h)
              exact hno_AD a ha b (Finset.mem_erase.mpr ⟨hbz', Finset.mem_sdiff.mpr ⟨hbB₁, hbnT⟩⟩) hadj
            · have ha_ne_c₁ : a ≠ c₁ := fun h => hc₁T (h ▸ ha)
              exact hB₁cut a (Finset.mem_erase.mpr ⟨ha_ne_c₁, hT'v_sub ha⟩)
                b (Finset.mem_sdiff.mpr ⟨hbH, hbB₁⟩) hadj
          have := hB₁_min A' hA'good; omega
      -- Helper: a `c₁`-avoiding path in `H` cannot cross between `B₁.erase c₁` and `H \ B₁`.
      have hstay_in : ∀ L : List V, IsSimplePath G L → (∀ z ∈ L, z ∈ H) → c₁ ∉ L →
          ∀ hne : L ≠ [], L.head hne ∈ B₁.erase c₁ → ∀ z ∈ L, z ∈ B₁.erase c₁ := by
        intro L hLp hLH hc₁L hne hhd z hz
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
        clear hz
        induction k with
        | zero => simpa [List.head_eq_getElem_zero] using hhd
        | succ k ih =>
          have hprev := ih (by omega)
          have hadj := (isChain_iff_get L).mp hLp.2 k hk
          have hne_c : L[k + 1]'hk ≠ c₁ := fun h => hc₁L (h ▸ List.getElem_mem hk)
          have hmemB : L[k + 1]'hk ∈ B₁ := by
            by_contra hbn
            exact hB₁cut _ hprev _ (Finset.mem_sdiff.mpr ⟨hLH _ (List.getElem_mem hk), hbn⟩) hadj
          exact Finset.mem_erase.mpr ⟨hne_c, hmemB⟩
      have hstay_out : ∀ L : List V, IsSimplePath G L → (∀ z ∈ L, z ∈ H) → c₁ ∉ L →
          ∀ hne : L ≠ [], L.head hne ∈ H \ B₁ → ∀ z ∈ L, z ∈ H \ B₁ := by
        intro L hLp hLH hc₁L hne hhd z hz
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
        clear hz
        induction k with
        | zero => simpa [List.head_eq_getElem_zero] using hhd
        | succ k ih =>
          have hprev := ih (by omega)
          have hadj := (isChain_iff_get L).mp hLp.2 k hk
          have hne_c : L[k + 1]'hk ≠ c₁ := fun h => hc₁L (h ▸ List.getElem_mem hk)
          have hnotB : L[k + 1]'hk ∉ B₁ := by
            intro hmemB
            exact hB₁cut _ (Finset.mem_erase.mpr ⟨hne_c, hmemB⟩) _ hprev hadj.symm
          exact Finset.mem_sdiff.mpr ⟨hLH _ (List.getElem_mem hk), hnotB⟩
      -- Pick `x₁ ∈ B₁.erase c₁` with `u₁ ∈ NC x₁`, and `w₂ ∈ H \ B₁` with `v₂ ∈ NC w₂`.
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc₁B]; omega : 0 < (B₁.erase c₁).card)
      obtain ⟨L_in, hLin_p, hLin_H, hc₁_in, hLin_ne, hLin_hd, u₁C, hLin_adj⟩ :=
        hE1 c₁ (hB₁H hc₁B) u₁ (hB₁H (Finset.mem_of_mem_erase hu₁)) (Finset.mem_erase.mp hu₁).1
      let x₁ := L_in.getLast hLin_ne
      have hx₁_in : x₁ ∈ B₁.erase c₁ :=
        hstay_in L_in hLin_p hLin_H hc₁_in hLin_ne (hLin_hd.symm ▸ hu₁) x₁ (List.getLast_mem hLin_ne)
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hB₁H]; omega : 0 < (H \ B₁).card)
      obtain ⟨L_out, hLout_p, hLout_H, hc₁_out, hLout_ne, hLout_hd, v₂C, hLout_adj⟩ :=
        hE1 c₁ (hB₁H hc₁B) u₂ (Finset.mem_sdiff.mp hu₂).1
          (fun h => (Finset.mem_sdiff.mp hu₂).2 (h ▸ hc₁B))
      let w₂ := L_out.getLast hLout_ne
      have hw₂_out : w₂ ∈ H \ B₁ :=
        hstay_out L_out hLout_p hLout_H hc₁_out hLout_ne (hLout_hd.symm ▸ hu₂) w₂ (List.getLast_mem hLout_ne)
      -- Helper 1: kill directly if `x ∈ B₁.erase c₁`, `u ∈ NC x`, `v ∈ NC c₁`, `u ≠ v`.
      have hkill_direct : ∀ {x : V} {u v : Fin ℓ}, x ∈ B₁.erase c₁ → u ∈ NC x → v ∈ NC c₁ → u ≠ v → False := by
        intro x u v hx_in hu hv huv
        have hxB : x ∈ B₁ := Finset.mem_of_mem_erase hx_in
        have hxne : x ≠ c₁ := (Finset.mem_erase.mp hx_in).1
        have hres := dual_parity_xy_path (W := {z : V // z ∈ B₁}) (H := G.comap Subtype.val)
          (by rw [Fintype.card_coe]; exact hB₁3) hB₁_2c (x := ⟨x, hxB⟩) (y := ⟨c₁, hc₁B⟩)
          (fun h => hxne (congrArg Subtype.val h)) (d := d - 1) (by omega)
          (fun z _ hzc => by
            rw [deg_comap_univ_eq]
            exact hdeg_B₁ z.val (Finset.mem_erase.mpr ⟨fun h => hzc (Subtype.ext h), z.prop⟩))
        refine hkill_xy hu hv huv ?_
        rcases hres with ⟨L, ⟨hLp, hLne, hLhd, hLtl⟩, hLlen⟩ |
          ⟨L₁, L₂, ⟨h1p, h1ne, h1hd, h1tl⟩, ⟨h2p, h2ne, h2hd, h2tl⟩, hpar, hsum⟩
        · left
          refine ⟨L.map Subtype.val, isSimplePath_map_subtype hLp,
            fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact hB₁H w.prop,
            mt List.map_eq_nil_iff.mp hLne, by rw [List.head_map, hLhd], by rw [List.getLast_map, hLtl],
            by simp only [List.length_map]; omega⟩
        · right
          refine ⟨L₁.map Subtype.val, L₂.map Subtype.val,
            isSimplePath_map_subtype h1p, isSimplePath_map_subtype h2p,
            fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact hB₁H w.prop,
            fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact hB₁H w.prop,
            ⟨mt List.map_eq_nil_iff.mp h1ne, by rw [List.head_map, h1hd], by rw [List.getLast_map, h1tl]⟩,
            ⟨mt List.map_eq_nil_iff.mp h2ne, by rw [List.head_map, h2hd], by rw [List.getLast_map, h2tl]⟩,
            by simp only [List.length_map]; omega, by simp only [List.length_map]; omega⟩
      -- Helper 2: kill via `B₁` + tail path `Q(c₁ → w)` for any `x ∈ B₁.erase c₁`, `w ∈ H \ B₁`, `u ∈ NC x`, `v ∈ NC w`, `u ≠ v`.
      have hkill_cross : ∀ {x w : V} {u v : Fin ℓ},
          x ∈ B₁.erase c₁ → w ∈ H \ B₁ → u ∈ NC x → v ∈ NC w → u ≠ v → False := by
        intro x w u v hx_in hw_out hu hv huv
        have hxB : x ∈ B₁ := Finset.mem_of_mem_erase hx_in
        have hxne : x ≠ c₁ := (Finset.mem_erase.mp hx_in).1
        obtain ⟨hwH, hwnB⟩ := Finset.mem_sdiff.mp hw_out
        -- Build simple path `Q` in `H` from `c₁` to `w` with `Q.tail ⊆ H \ B₁`.
        obtain ⟨Q0, hQ0p, hQ0ne, hQ0hd, hQ0tl⟩ := hHconn ⟨c₁, hB₁H hc₁B⟩ ⟨w, hwH⟩
        let Q0v := Q0.map Subtype.val
        have hQ0vp : IsSimplePath G Q0v := isSimplePath_map_subtype hQ0p
        have hQ0v_H : ∀ z ∈ Q0v, z ∈ H := fun z hz => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz; exact q.prop
        have hQ0v_ne : Q0v ≠ [] := mt List.map_eq_nil_iff.mp hQ0ne
        let K : Finset ℕ := (Finset.range Q0v.length).filter (fun k =>
          ∃ hk : k < Q0v.length, Q0v[k]'hk ∈ B₁)
        have h0K : 0 ∈ K := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.length_pos_iff.mpr hQ0v_ne),
            List.length_pos_iff.mpr hQ0v_ne, ?_⟩
          rw [← List.head_eq_getElem_zero hQ0v_ne, List.head_map, hQ0hd]; exact hc₁B
        let k := K.max' ⟨0, h0K⟩
        obtain ⟨hk_rng, hk_lt, hk_B⟩ := Finset.mem_filter.mp (Finset.max'_mem K ⟨0, h0K⟩)
        have hk_lt_last : k + 1 < Q0v.length := by
          by_contra hge
          have hklast : k = Q0v.length - 1 := by omega
          have hw_eq : Q0v[k]'hk_lt = w :=
            (show Q0v[k]'hk_lt = Q0v[Q0v.length - 1]'(by omega) by congr 1).trans
              ((List.getLast_eq_getElem hQ0v_ne).symm.trans (by rw [List.getLast_map, hQ0tl]))
          exact hwnB (hw_eq ▸ hk_B)
        have hk_not_B_after : ∀ idx (hidx : idx < Q0v.length), k < idx → Q0v[idx]'hidx ∉ B₁ := by
          intro idx hidx hgt hmemB
          have hmemK : idx ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hidx, hmemB⟩
          have := Finset.le_max' K idx hmemK; omega
        have hk_eq_c₁ : Q0v[k]'hk_lt = c₁ := by
          by_contra hne_c
          have hadj := (isChain_iff_get Q0v).mp hQ0vp.2 k hk_lt_last
          exact hB₁cut (Q0v[k]'hk_lt) (Finset.mem_erase.mpr ⟨hne_c, hk_B⟩)
            (Q0v[k + 1]'hk_lt_last)
            (Finset.mem_sdiff.mpr ⟨hQ0v_H _ (List.getElem_mem hk_lt_last),
              hk_not_B_after (k + 1) hk_lt_last (by omega)⟩) hadj
        let Q := sliceFwd Q0v k (Q0v.length - 1)
        have hQp := sliceFwd_isSimplePath hQ0vp (a := k) (b := Q0v.length - 1) (by omega) (by omega)
        have hQne := sliceFwd_ne_nil (P := Q0v) (a := k) (b := Q0v.length - 1) (by omega) (by omega)
        have hQhd : Q.head hQne = c₁ := by rw [sliceFwd_head (by omega) (by omega), hk_eq_c₁]
        have hQtl : Q.getLast hQne = w := by
          rw [sliceFwd_getLast (by omega) (by omega), ← List.getLast_eq_getElem hQ0v_ne,
              List.getLast_map, hQ0tl]
        have hQlen : 2 ≤ Q.length := by rw [sliceFwd_length (by omega) (by omega)]; omega
        have hQt_ne : Q.tail ≠ [] := by
          intro h; have := congrArg List.length h; rw [List.length_tail, List.length_nil] at this; omega
        have hQt_not_B : ∀ z ∈ Q.tail, z ∉ B₁ := by
          intro z hz
          obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hz
          simp only [List.getElem_tail, List.length_tail] at hq hqeq
          rw [sliceFwd_getElem (by omega) (by omega)] at hqeq
          have hidx_lt : k + (q + 1) < Q0v.length := by
            rw [sliceFwd_length (by omega) (by omega)] at hq; omega
          exact hqeq ▸ hk_not_B_after (k + (q + 1)) hidx_lt (by omega)
        have hQt_H : ∀ z ∈ Q.tail, z ∈ H := fun z hz => by
          obtain ⟨idx, _, _, hidx_lt, rfl⟩ :=
            (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_of_mem_tail hz)
          exact hQ0v_H _ (List.getElem_mem hidx_lt)
        -- Apply `dual_parity_xy_path` on `B₁` and append `Q.tail`!
        have hres := dual_parity_xy_path (W := {z : V // z ∈ B₁}) (H := G.comap Subtype.val)
          (by rw [Fintype.card_coe]; exact hB₁3) hB₁_2c (x := ⟨x, hxB⟩) (y := ⟨c₁, hc₁B⟩)
          (fun h => hxne (congrArg Subtype.val h)) (d := d - 1) (by omega)
          (fun z _ hzc => by
            rw [deg_comap_univ_eq]
            exact hdeg_B₁ z.val (Finset.mem_erase.mpr ⟨fun h => hzc (Subtype.ext h), z.prop⟩))
        have hglue : ∀ L : List {z : V // z ∈ B₁}, XYPath (G.comap Subtype.val) ⟨x, hxB⟩ ⟨c₁, hc₁B⟩ L →
            ∃ L' : List V, IsSimplePath G L' ∧ (∀ z ∈ L', z ∈ H) ∧
              ∃ hne : L' ≠ [], L'.head hne = x ∧ L'.getLast hne = w ∧
              L'.length - 1 = (L.length - 1) + (Q.length - 1) := by
          intro L ⟨hLp, hLne, hLhd, hLtl⟩
          let Lv := L.map Subtype.val
          have hLvp := isSimplePath_map_subtype hLp
          have hLvne : Lv ≠ [] := mt List.map_eq_nil_iff.mp hLne
          have hLvB : ∀ z ∈ Lv, z ∈ B₁ := fun z hz => by
            obtain ⟨z0, _, rfl⟩ := List.mem_map.mp hz; exact z0.prop
          have hL'p : IsSimplePath G (Lv ++ Q.tail) :=
            isSimplePath_append_tail hLvp hQp hLvne hQne
              (by rw [List.getLast_map, hLtl, hQhd]) (fun z hzL hzQ => hQt_not_B z hzQ (hLvB z hzL))
          refine ⟨Lv ++ Q.tail, hL'p, fun z hz => ?_, List.append_ne_nil_of_left_ne_nil hLvne _,
            by rw [List.head_append_of_ne_nil hLvne, List.head_map, hLhd],
            by rw [List.getLast_append_of_ne_nil _ hQt_ne, List.getLast_tail, hQtl], ?_⟩
          · rcases List.mem_append.mp hz with h1 | h2
            · exact hB₁H (hLvB z h1)
            · exact hQt_H z h2
          · have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
            simp only [Lv, List.length_append, List.length_map, List.length_tail]; omega
        refine hkill_xy hu hv huv ?_
        rcases hres with ⟨L, hL, hLlen⟩ | ⟨L₁, L₂, hL₁, hL₂, hpar, hsum⟩
        · obtain ⟨L', hL'p, hL'H, hL'ne, hL'hd, hL'tl, hL'len⟩ := hglue L hL
          exact .inl ⟨L', hL'p, hL'H, hL'ne, hL'hd, hL'tl, by omega⟩
        · obtain ⟨L₁', h1p, h1H, h1ne, h1hd, h1tl, h1len⟩ := hglue L₁ hL₁
          obtain ⟨L₂', h2p, h2H, h2ne, h2hd, h2tl, h2len⟩ := hglue L₂ hL₂
          exact .inr ⟨L₁', L₂', h1p, h2p, h1H, h2H, ⟨h1ne, h1hd, h1tl⟩, ⟨h2ne, h2hd, h2tl⟩,
            by omega, by omega⟩
      -- Choose the pair with distinct `C`-neighbors!
      have hu₁_mem : u₁C ∈ NC x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLin_adj⟩
      have hv₂_mem : v₂C ∈ NC w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLout_adj⟩
      by_cases huv : u₁C ≠ v₂C
      · exact hkill_cross hx₁_in hw₂_out hu₁_mem hv₂_mem huv
      · push Not at huv
        obtain ⟨i1, i2, hi12, ⟨z1, hz1H, hz1⟩, ⟨z2, hz2H, hz2⟩⟩ := hE2
        have hex_diff : ∃ iStar : Fin ℓ, iStar ≠ u₁C ∧ ∃ wStar ∈ H, iStar ∈ NC wStar := by
          by_cases h1 : i1 ≠ u₁C
          · exact ⟨i1, h1, z1, hz1H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩⟩
          · exact ⟨i2, fun h => hi12 (by rw [not_not.mp h1, h]), z2, hz2H,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩⟩
        obtain ⟨iStar, hiStar_ne, wStar, hwStarH, hwStari⟩ := hex_diff
        by_cases hwc : wStar = c₁
        · subst hwc; exact hkill_direct hx₁_in hu₁_mem hwStari hiStar_ne.symm
        · by_cases hwB : wStar ∈ B₁
          · exact hkill_cross (Finset.mem_erase.mpr ⟨hwc, hwB⟩) hw₂_out hwStari hv₂_mem (by rw [← huv]; exact hiStar_ne)
          · exact hkill_cross hx₁_in (Finset.mem_sdiff.mpr ⟨hwStarH, hwB⟩) hu₁_mem hwStari hiStar_ne.symm
  -- **CASE II: `2 ≤ (NC x₀).card`!**
  · have hx₀2 : 2 ≤ (NC x₀).card := by omega
    let GH : SimpleGraph {v : V // v ∈ H} := G.comap Subtype.val
    let x₀s : {v : V // v ∈ H} := ⟨x₀, hx₀H⟩
    -- Pick a longest simple path `P` in `GH` starting at `x₀s`.
    have hlen_le : ∀ L : List {v : V // v ∈ H}, IsSimplePath GH L → L.length ≤ H.card := by
      intro L hL
      calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.1).symm
        _ ≤ Fintype.card {v : V // v ∈ H} := Finset.card_le_univ _
        _ = H.card := Fintype.card_coe H
    let validPL : Finset ℕ := (Finset.range (H.card + 1)).filter (fun m =>
      ∃ P : List {v : V // v ∈ H}, IsSimplePath GH P ∧ ∃ hne : P ≠ [], P.head hne = x₀s ∧ P.length = m)
    have h1_mem : 1 ∈ validPL := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), [x₀s], ⟨List.nodup_singleton _, List.isChain_singleton _⟩,
       by simp, rfl, rfl⟩
    let p1 := validPL.max' ⟨1, h1_mem⟩
    obtain ⟨P, hPp, hPne, hPhd, hPlen_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem validPL ⟨1, h1_mem⟩)).2
    have hPmax : ∀ L : List {v : V // v ∈ H}, IsSimplePath GH L → ∀ hne : L ≠ [],
        L.head hne = x₀s → L.length ≤ P.length := by
      intro L hLp hLne hLhd
      rw [hPlen_eq]
      exact Finset.le_max' validPL L.length (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, hLne, hLhd, rfl⟩)
    have hP2 : 2 ≤ P.length := by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₀H]; omega : 0 < (H.erase x₀).card)
      obtain ⟨hyne, hyH⟩ := Finset.mem_erase.mp hy
      obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := hHconn x₀s ⟨y, hyH⟩
      have hQ2 : 2 ≤ Q.length := by
        by_contra hlt
        have h1 : Q.length = 1 := by have := List.length_pos_iff.mpr hQne; omega
        have heq : Q.head hQne = Q.getLast hQne := by
          rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        exact hyne (congrArg Subtype.val (hQtl.symm.trans (heq.symm.trans hQhd)))
      exact hQ2.trans (hPmax Q hQp hQne hQhd)
    let p := P.length - 1
    have hp_pos : 1 ≤ p := by omega
    have hp_eq : P.length = p + 1 := by omega
    -- Helper: for ANY length-`(p + 1)` path `P'` in `GH` starting at `x₀s`, every `GH`-neighbor of `P'.getLast` lies on `P'`.
    have hN_on_max : ∀ (P' : List {v : V // v ∈ H}), IsSimplePath GH P' → ∀ hne : P' ≠ [],
        P'.head hne = x₀s → P'.length = P.length →
        ∀ z : {v : V // v ∈ H}, GH.Adj (P'.getLast hne) z → z ∈ P' := by
      intro P' hP'p hP'ne hP'hd hP'len z hadj
      by_contra hz
      have hPz : IsSimplePath GH (P' ++ [z]) :=
        isSimplePath_append_edge hP'p ⟨List.nodup_singleton _, List.isChain_singleton _⟩
          hP'ne (by simp) (by simpa using hadj)
          (fun a ha hb => hz ((List.mem_singleton.mp hb) ▸ ha))
      have hle := hPmax (P' ++ [z]) hPz (by simp) (by rw [List.head_append_of_ne_nil hP'ne, hP'hd])
      simp only [List.length_append, List.length_singleton] at hle; omega
    -- Build the 2-connected auxiliary graph `Hstar` on `Option {v // v ∈ H}` (`none` = contracted `C`).
    let Hstar : SimpleGraph (Option {v : V // v ∈ H}) := {
      Adj := fun a b => match a, b with
        | some u, some v => GH.Adj u v
        | some u, none => (NC u.val).Nonempty
        | none, some v => (NC v.val).Nonempty
        | none, none => False
      symm := ⟨fun a b h => by
        cases a with
        | none => cases b with
          | none => exact h
          | some v => exact h
        | some u => cases b with
          | none => exact h
          | some v => exact h.symm⟩
      loopless := ⟨fun a h => by
        cases a with
        | none => exact h
        | some u => exact GH.loopless.irrefl u h⟩
    }
    -- Helper: any path `L` in `Hstar` avoiding `none` lifts to a simple path in `G` inside `H`.
    have hlift_Hstar : ∀ L : List (Option {v : V // v ∈ H}),
        IsSimplePath Hstar L → none ∉ L →
        ∃ Lv : List V, IsSimplePath G Lv ∧ (∀ z ∈ Lv, z ∈ H) ∧ Lv.length = L.length ∧
          ∀ (hne : L ≠ []), ∃ hneV : Lv ≠ [],
            (∀ u : {v : V // v ∈ H}, L.head hne = some u → Lv.head hneV = u.val) ∧
            (∀ u : {v : V // v ∈ H}, L.getLast hne = some u → Lv.getLast hneV = u.val) := by
      intro L hLp hnone
      let Lv : List V := L.pmap (fun o ho => match o, ho with
        | some u, _ => u.val
        | none, h => (hnone h).elim) (fun _ h => h)
      have hLv_len : Lv.length = L.length := List.length_pmap
      have hLv_get : ∀ (i : ℕ) (hi : i < L.length) (u : {v : V // v ∈ H}),
          L[i]'hi = some u → Lv[i]'(by omega) = u.val := by
        intro i hi u hu
        simp only [Lv, List.getElem_pmap]
        generalize_proofs hp
        revert hp; rw [hu]; intro _; rfl
      have hLv_H : ∀ z ∈ Lv, z ∈ H := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hiL : i < L.length := by omega
        cases hu : L[i]'hiL with
        | none => exact (hnone (hu ▸ List.getElem_mem hiL)).elim
        | some u => rw [hLv_get i hiL u hu]; exact u.prop
      have hLvp : IsSimplePath G Lv := by
        refine ⟨List.nodup_iff_injective_get.mpr ?_, ?_⟩
        · intro i j hij
          apply Fin.ext
          have hiL : i.val < L.length := by omega
          have hjL : j.val < L.length := by omega
          cases hui : L[i.val]'hiL with
          | none => exact (hnone (hui ▸ List.getElem_mem hiL)).elim
          | some ui =>
            cases huj : L[j.val]'hjL with
            | none => exact (hnone (huj ▸ List.getElem_mem hjL)).elim
            | some uj =>
              have h1 := hLv_get i.val hiL ui hui
              have h2 := hLv_get j.val hjL uj huj
              change Lv[i.val]'i.isLt = Lv[j.val]'j.isLt at hij
              rw [h1, h2] at hij
              have hEq : L[i.val]'hiL = L[j.val]'hjL := by rw [hui, huj, Subtype.ext hij]
              have hfin : (⟨i.val, hiL⟩ : Fin L.length) = ⟨j.val, hjL⟩ :=
                List.nodup_iff_injective_get.mp hLp.1 hEq
              exact congrArg (Fin.val : Fin L.length → ℕ) hfin
        · rw [isChain_iff_get]
          intro i hi
          have hiL : i + 1 < L.length := by omega
          have hadj := (isChain_iff_get L).mp hLp.2 i hiL
          cases hu1 : L[i]'(by omega) with
          | none => exact (hnone (hu1 ▸ List.getElem_mem (by omega))).elim
          | some u1 =>
            cases hu2 : L[i + 1]'hiL with
            | none => exact (hnone (hu2 ▸ List.getElem_mem hiL)).elim
            | some u2 =>
              rw [hLv_get i (by omega) u1 hu1, hLv_get (i + 1) hiL u2 hu2]
              rw [hu1, hu2] at hadj; exact hadj
      refine ⟨Lv, hLvp, hLv_H, hLv_len, ?_⟩
      intro hne
      have hneV : Lv ≠ [] := by intro h; have := congrArg List.length h; rw [hLv_len, List.length_nil] at this; exact hne (List.eq_nil_of_length_eq_zero this)
      refine ⟨hneV, ?_, ?_⟩
      · intro u hu
        rw [List.head_eq_getElem_zero]
        exact hLv_get 0 (List.length_pos_iff.mpr hne) u ((List.head_eq_getElem_zero hne).symm.trans hu)
      · intro u hu
        rw [List.getLast_eq_getElem]
        have hidx : Lv.length - 1 = L.length - 1 := by omega
        have hget := hLv_get (L.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr hne) (by omega)) u
          ((List.getLast_eq_getElem hne).symm.trans hu)
        simpa [hidx] using hget
    -- Prove `IsTwoConnected Hstar`!
    have hHstar_2c : IsTwoConnected Hstar := by
      have hmap_some : ∀ L : List {v : V // v ∈ H}, IsSimplePath GH L → IsSimplePath Hstar (L.map some) := by
        intro L hLp
        refine ⟨hLp.1.map (Option.some_injective _), ?_⟩
        rw [isChain_iff_get]; intro i hi; rw [List.length_map] at hi
        rw [List.getElem_map, List.getElem_map]; exact (isChain_iff_get L).mp hLp.2 i hi
      have hconn_star : IsConnectedG Hstar := by
        -- Every `a : Option H` has a path in `Hstar` to `some x₀s`!
        have hto_x0 : ∀ a : Option {v : V // v ∈ H}, ∃ L : List (Option {v : V // v ∈ H}),
            IsSimplePath Hstar L ∧ ∃ hne : L ≠ [], L.head hne = a ∧ L.getLast hne = some x₀s := by
          intro a
          cases a with
          | none =>
            exact ⟨[none, some x₀s], ⟨by simp, by
              simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
              change (NC x₀).Nonempty
              exact Finset.card_pos.mp (by omega)⟩, by simp, rfl, rfl⟩
          | some u =>
            obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := hHconn u x₀s
            exact ⟨Q.map some, hmap_some Q hQp, by simp [hQne],
              by rw [List.head_map, hQhd], by rw [List.getLast_map, hQtl]⟩
        intro a b
        obtain ⟨La, hLap, hLane, hLahd, hLatl⟩ := hto_x0 a
        obtain ⟨Lb, hLbp, hLbne, hLbhd, hLbtl⟩ := hto_x0 b
        let raw := La ++ Lb.reverse.tail
        have hLbr_ne : Lb.reverse ≠ [] := by simpa using hLbne
        have hLbr_pos : 0 < Lb.reverse.length := List.length_pos_iff.mpr hLbr_ne
        have hraw_ne : raw ≠ [] := List.append_ne_nil_of_left_ne_nil hLane _
        have hLbr_p : IsSimplePath Hstar Lb.reverse := isSimplePath_reverse hLbp
        have hraw_ch : raw.IsChain Hstar.Adj := by
          rw [isChain_iff_get]; intro i hi; rw [List.length_append] at hi
          by_cases h1 : i + 1 < La.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact (isChain_iff_get La).mp hLap.2 i h1
          · by_cases h2 : i + 1 = La.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hlast : La[i]'(by omega) = Lb.reverse[0]'(by omega) := by
                rw [← List.head_eq_getElem_zero hLbr_ne, List.head_reverse, hLbtl, ← hLatl, List.getLast_eq_getElem]
                congr 1; omega
              rw [hlast]
              have h0 : i + 1 - La.length = 0 := by omega
              simp only [h0, List.getElem_tail]
              have hLb2 : 1 < Lb.reverse.length := by have := @List.length_tail _ Lb.reverse; omega
              exact (isChain_iff_get _).mp hLbr_p.2 0 hLb2
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_tail]
              have hstep := (isChain_iff_get _).mp hLbr_p.2 (i - La.length + 1) (by
                have := @List.length_tail _ Lb.reverse; omega)
              have hidx : i + 1 - La.length + 1 = i - La.length + 1 + 1 := by omega
              simpa [hidx] using hstep
        obtain ⟨Q, hQp, _, hQne, hQhd, hQtl⟩ := simplify_chain raw hraw_ne hraw_ch
        refine ⟨Q, hQp, hQne, by rw [hQhd, List.head_append_of_ne_nil hLane, hLahd], ?_⟩
        rw [hQtl]
        by_cases htl0 : Lb.reverse.tail = []
        · have hLb1 : Lb.length = 1 := by
            have := congrArg List.length htl0
            rw [List.length_tail, List.length_reverse, List.length_nil] at this
            have := List.length_pos_iff.mpr hLbne; omega
          simp only [raw, htl0, List.append_nil, hLatl]
          have heq : Lb.head hLbne = Lb.getLast hLbne := by
            rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
          exact (heq.trans hLbtl).symm.trans hLbhd
        · rw [List.getLast_append_of_ne_nil _ htl0, List.getLast_tail, List.getLast_reverse, hLbhd]
      refine ⟨hconn_star, ?_⟩
      intro cut u v hu hv
      cases cut with
      | none =>
        cases u with
        | none => exact (hu rfl).elim
        | some u0 =>
          cases v with
          | none => exact (hv rfl).elim
          | some v0 =>
            obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := hHconn u0 v0
            refine ⟨Q.map some, hmap_some Q hQp, by simp, by simp [hQne],
              by rw [List.head_map, hQhd], by rw [List.getLast_map, hQtl]⟩
      | some c =>
        -- Every `a ≠ some c` can reach `none` avoiding `some c` (using `hE1`!).
        have hto_none : ∀ a : Option {v : V // v ∈ H}, a ≠ some c →
            ∃ L : List (Option {v : V // v ∈ H}),
              IsSimplePath Hstar L ∧ some c ∉ L ∧ ∃ hne : L ≠ [], L.head hne = a ∧ L.getLast hne = none := by
          intro a ha
          cases a with
          | none => exact ⟨[none], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, by simp, by simp, rfl, rfl⟩
          | some u0 =>
            have huc : u0.val ≠ c.val := fun h => ha (congrArg some (Subtype.ext h))
            obtain ⟨L, hLp, hLH, hcL, hLne, hLhd, i, hadj⟩ := hE1 c.val c.prop u0.val u0.prop huc
            let Ls : List (Option {v : V // v ∈ H}) :=
              L.pmap (fun z hz => some ⟨z, hLH z hz⟩) (fun _ h => h)
            have hLsp : IsSimplePath Hstar Ls := by
              refine ⟨List.nodup_iff_injective_get.mpr ?_, ?_⟩
              · intro i1 i2 hij
                change Ls[i1.val]'i1.isLt = Ls[i2.val]'i2.isLt at hij
                simp only [Ls, List.getElem_pmap] at hij
                have hval : L[i1.val]'(by simpa [Ls] using i1.isLt) = L[i2.val]'(by simpa [Ls] using i2.isLt) :=
                  congrArg Subtype.val (Option.some.inj hij)
                have hfin : (⟨i1.val, by simpa [Ls] using i1.isLt⟩ : Fin L.length) =
                    ⟨i2.val, by simpa [Ls] using i2.isLt⟩ := List.nodup_iff_injective_get.mp hLp.1 hval
                exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
              · rw [isChain_iff_get]; intro k hk
                simp only [Ls, List.length_pmap] at hk
                simp only [Ls, List.getElem_pmap]
                exact (isChain_iff_get L).mp hLp.2 k hk
            have hLsne : Ls ≠ [] := by simp [Ls, hLne]
            have hnone_not_Ls : none ∉ Ls := by
              intro h; obtain ⟨z, _, hz⟩ := List.mem_pmap.mp h; cases hz
            have hsc_not_Ls : some c ∉ Ls := by
              intro h; obtain ⟨z, hzL, hzeq⟩ := List.mem_pmap.mp h
              have hzc : z = c.val := congrArg Subtype.val (Option.some.inj hzeq)
              exact hcL (hzc ▸ hzL)
            have hLs_last : Ls.getLast hLsne = some ⟨L.getLast hLne, hLH _ (List.getLast_mem hLne)⟩ := by
              rw [List.getLast_eq_getElem]; simp only [Ls, List.getElem_pmap, List.length_pmap]
              congr 1; apply Subtype.ext; exact (List.getLast_eq_getElem hLne).symm
            have hLsn_p : IsSimplePath Hstar (Ls ++ [none]) :=
              isSimplePath_append_edge hLsp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hLsne (by simp)
                (by
                  rw [hLs_last, List.head_singleton]
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
                (fun z hz hb => hnone_not_Ls ((List.mem_singleton.mp hb) ▸ hz))
            refine ⟨Ls ++ [none], hLsn_p, by simp [hsc_not_Ls], by simp, ?_, by simp⟩
            rw [List.head_append_of_ne_nil hLsne, List.head_eq_getElem_zero]
            simp only [Ls, List.getElem_pmap]
            congr 1; apply Subtype.ext
            exact ((List.head_eq_getElem_zero hLne).symm.trans hLhd)
        obtain ⟨Lu, hLup, hcu, hLune, hLuhd, hLutl⟩ := hto_none u hu
        obtain ⟨Lv, hLvp, hcv, hLvne, hLvhd, hLvtl⟩ := hto_none v hv
        let raw := Lu ++ Lv.reverse.tail
        have hLvr_ne : Lv.reverse ≠ [] := by simpa using hLvne
        have hLvr_pos : 0 < Lv.reverse.length := List.length_pos_iff.mpr hLvr_ne
        have hraw_ne : raw ≠ [] := List.append_ne_nil_of_left_ne_nil hLune _
        have hLvr_p : IsSimplePath Hstar Lv.reverse := isSimplePath_reverse hLvp
        have hraw_ch : raw.IsChain Hstar.Adj := by
          rw [isChain_iff_get]; intro i hi; rw [List.length_append] at hi
          by_cases h1 : i + 1 < Lu.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact (isChain_iff_get Lu).mp hLup.2 i h1
          · by_cases h2 : i + 1 = Lu.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hlast : Lu[i]'(by omega) = Lv.reverse[0]'(by omega) := by
                rw [← List.head_eq_getElem_zero hLvr_ne, List.head_reverse, hLvtl, ← hLutl, List.getLast_eq_getElem]
                congr 1; omega
              rw [hlast]
              have h0 : i + 1 - Lu.length = 0 := by omega
              simp only [h0, List.getElem_tail]
              have hLv2 : 1 < Lv.reverse.length := by have := @List.length_tail _ Lv.reverse; omega
              exact (isChain_iff_get _).mp hLvr_p.2 0 hLv2
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_tail]
              have hstep := (isChain_iff_get _).mp hLvr_p.2 (i - Lu.length + 1) (by
                have := @List.length_tail _ Lv.reverse; omega)
              have hidx : i + 1 - Lu.length + 1 = i - Lu.length + 1 + 1 := by omega
              simpa [hidx] using hstep
        obtain ⟨Q, hQp, hQsub, hQne, hQhd, hQtl⟩ := simplify_chain raw hraw_ne hraw_ch
        have hcQ : some c ∉ Q := fun h => by
          rcases List.mem_append.mp (hQsub _ h) with h1 | h2
          · exact hcu h1
          · exact hcv (List.mem_reverse.mp (List.mem_of_mem_tail h2))
        refine ⟨Q, hQp, hcQ, hQne, by rw [hQhd, List.head_append_of_ne_nil hLune, hLuhd], ?_⟩
        rw [hQtl]
        by_cases htl0 : Lv.reverse.tail = []
        · have hLv1 : Lv.length = 1 := by
            have := congrArg List.length htl0
            rw [List.length_tail, List.length_reverse, List.length_nil] at this
            have := List.length_pos_iff.mpr hLvne; omega
          simp only [raw, htl0, List.append_nil, hLutl]
          have heq : Lv.head hLvne = Lv.getLast hLvne := by
            rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
          exact (heq.trans hLvtl).symm.trans hLvhd
        · rw [List.getLast_append_of_ne_nil _ htl0, List.getLast_tail, List.getLast_reverse, hLvhd]
    -- **Sub-Claim 5.1:** Every max-length path `P'` in `GH` starting at `x₀s` has `(NC P'.getLast).Nonempty`!
    have hSub51 : ∀ (P' : List {v : V // v ∈ H}), IsSimplePath GH P' → ∀ hne : P' ≠ [],
        P'.head hne = x₀s → P'.length = P.length → (NC (P'.getLast hne).val).Nonempty := by
      intro P' hP'p hP'ne hP'hd hP'len
      by_contra hemp
      have hNC0 : (NC (P'.getLast hP'ne).val).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      have hdeg_end : d ≤ deg GH P'.toFinset (P'.getLast hP'ne) := by
        have h1 : d ≤ deg G H (P'.getLast hP'ne).val := by
          have := hdeg_H_NC (P'.getLast hP'ne).val (P'.getLast hP'ne).prop; omega
        rw [← deg_comap_univ_eq (B := H)] at h1
        apply h1.trans
        refine Finset.card_le_card fun z hz => ?_
        have hadj := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hN_on_max P' hP'p hP'ne hP'hd hP'len z hadj), hadj⟩
      let Pstar := P'.map some
      have hPstar_p : IsSimplePath Hstar Pstar := by
        refine ⟨hP'p.1.map (Option.some_injective _), ?_⟩
        rw [isChain_iff_get]; intro i hi; rw [List.length_map] at hi
        rw [List.getElem_map, List.getElem_map]; exact (isChain_iff_get P').mp hP'p.2 i hi
      have hPstar_ne : Pstar ≠ [] := by simp [Pstar, hP'ne]
      have hPstar_hd : Pstar.head hPstar_ne = some x₀s := by rw [List.head_map, hP'hd]
      have hPstar_last : Pstar.getLast hPstar_ne = some (P'.getLast hP'ne) := List.getLast_map _
      have hny : ¬ Hstar.Adj (Pstar.getLast hPstar_ne) none := by rw [hPstar_last]; exact hemp
      have hdeg_star : d ≤ deg Hstar Pstar.toFinset (Pstar.getLast hPstar_ne) := by
        rw [hPstar_last]
        apply hdeg_end.trans
        refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective _).injOn
        intro z hz
        obtain ⟨hzP, hadj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hzP)), hadj⟩)
      obtain ⟨wstar, hwstar_adj, _, hcore⟩ :=
        dual_parity_xy_path_core hHstar_2c (by omega : 2 ≤ d) hPstar_p (by simp [Pstar])
          hPstar_ne hPstar_hd hny hdeg_star
      cases wstar with
      | none => exact hwstar_adj
      | some w =>
        have hwNC : (NC w.val).Nonempty := hwstar_adj
        obtain ⟨vC, hvC⟩ := hwNC
        obtain ⟨uC, huC_e⟩ := Finset.card_pos.mp (show 0 < ((NC x₀).erase vC).card by
          by_cases hm : vC ∈ NC x₀
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega)
        obtain ⟨huv_ne, huC⟩ := Finset.mem_erase.mp huC_e
        refine hkill_xy huC hvC huv_ne ?_
        rcases hcore with ⟨L, ⟨hLp, hnoneL, hLne, hLhd, hLtl⟩, hLlen⟩ |
          ⟨L₁, L₂, ⟨h1p, h1n, h1ne, h1hd, h1tl⟩, ⟨h2p, h2n, h2ne, h2hd, h2tl⟩, _, _, hpar, hsum⟩
        · obtain ⟨Lv, hLvp, hLvH, hLvlen, hLve⟩ := hlift_Hstar L hLp hnoneL
          obtain ⟨hneV, hhdV, htlV⟩ := hLve hLne
          exact .inl ⟨Lv, hLvp, hLvH, hneV, hhdV x₀s hLhd, htlV w hLtl, by omega⟩
        · obtain ⟨L1v, h1vp, h1vH, h1vlen, h1ve⟩ := hlift_Hstar L₁ h1p h1n
          obtain ⟨h1neV, h1hdV, h1tlV⟩ := h1ve h1ne
          obtain ⟨L2v, h2vp, h2vH, h2vlen, h2ve⟩ := hlift_Hstar L₂ h2p h2n
          obtain ⟨h2neV, h2hdV, h2tlV⟩ := h2ve h2ne
          exact .inr ⟨L1v, L2v, h1vp, h2vp, h1vH, h2vH,
            ⟨h1neV, h1hdV x₀s h1hd, h1tlV w h1tl⟩,
            ⟨h2neV, h2hdV x₀s h2hd, h2tlV w h2tl⟩,
            by omega, by omega⟩
    -- **Sub-Claim 5.2:** Pósa rotation + `Rule 4` + `i ↦ i / 2` + `Rule 3`!
    let xp := P.getLast hPne
    have hxp_eq : xp = P[p]'(by omega) := List.getLast_eq_getElem hPne
    have hx₀_eq : P[0]'(by omega) = x₀s := (List.head_eq_getElem_zero hPne).symm.trans hPhd
    have hxp_NC : (NC xp.val).Nonempty := hSub51 P hPp hPne hPhd rfl
    let I : Finset ℕ := (Finset.range p).filter (fun i =>
      ∃ hi : i < P.length, GH.Adj xp (P[i]'hi))
    have hI_card : I.card = deg G H xp.val := by
      rw [← deg_comap_univ_eq (B := H)]
      unfold deg
      refine Finset.card_bij (fun i hi => P[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega))
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
        (fun i1 hi1 i2 hi2 hEq => by
          have h1 : i1 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1; omega
          have h2 : i2 < P.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1; omega
          exact congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 hEq : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩)) ?_
      intro z hz
      have hadj := (Finset.mem_filter.mp hz).2
      have hzP := hN_on_max P hPp hPne hPhd rfl z hadj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzP
      have hip : i < p := by
        by_contra hge
        have hip' : i = p := by omega
        have heq : P[i]'hi = xp := by rw [hxp_eq]; congr 1
        exact GH.loopless.irrefl _ (heq ▸ hadj)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hip, hi, hadj⟩, rfl⟩
    -- Helper: two consecutive-length paths `(P1, P2)` in `GH` from `x₀s` to `z` of edge-lengths `p, p - 1`
    -- (where `P1` has length `p + 1`) give a contradiction via Sub-Claim 5.1 + Rule 4!
    have hkill_consec : ∀ (P1 P2 : List {v : V // v ∈ H}) (z : {v : V // v ∈ H}),
        2 ≤ p → IsSimplePath GH P1 → IsSimplePath GH P2 →
        ∀ h1ne : P1 ≠ [], ∀ h2ne : P2 ≠ [],
        P1.head h1ne = x₀s → P1.getLast h1ne = z → P1.length = p + 1 →
        P2.head h2ne = x₀s → P2.getLast h2ne = z → P2.length = p → False := by
      intro P1 P2 z hp2 h1p h2p h1ne h2ne h1hd h1tl h1len h2hd h2tl h2len
      have hzNC : (NC z.val).Nonempty := h1tl ▸ hSub51 P1 h1p h1ne h1hd (by omega)
      have hz_degH : deg G H z.val ≤ p := by
        rw [← deg_comap_univ_eq (B := H)]
        have hsub : Finset.univ.filter (GH.Adj z) ⊆ P1.toFinset.erase z := by
          intro w hw
          have hadj := (Finset.mem_filter.mp hw).2
          have hwP1 := hN_on_max P1 h1p h1ne h1hd (by omega) w (h1tl.symm ▸ hadj)
          exact Finset.mem_erase.mpr ⟨hadj.ne.symm, List.mem_toFinset.mpr hwP1⟩
        have hle := Finset.card_le_card hsub
        have hzP1 : z ∈ P1.toFinset := List.mem_toFinset.mpr (h1tl ▸ List.getLast_mem h1ne)
        rw [Finset.card_erase_of_mem hzP1, List.toFinset_card_of_nodup h1p.1] at hle
        dsimp only [GH] at hle
        unfold deg; omega
      have h1d : d ≤ p + (NC z.val).card := by
        have := hdeg_H_NC z.val z.prop; omega
      have h2d : d ≤ p + (NC x₀).card := by
        have := hx₀_max z.val z.prop; omega
      have hrule4 := rule4_bound hℓ3 hℓodd hp2 hmax hC
        (isSimplePath_map_subtype h1p) (isSimplePath_map_subtype h2p)
        (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact hHS q.prop)
        (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact hHS q.prop)
        (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact hH_notC q.val q.prop)
        (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact hH_notC q.val q.prop)
        (mt List.map_eq_nil_iff.mp h1ne) (mt List.map_eq_nil_iff.mp h2ne)
        (by rw [List.head_map, h1hd]) (by rw [List.getLast_map, h1tl])
        (by rw [List.head_map, h2hd]) (by rw [List.getLast_map, h2tl])
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
      -- Match `A` (`G.Adj (C i) x₀`) with `NC x₀` (`G.Adj x₀ (C i)`).
      have hA_eq : Finset.univ.filter (fun i : Fin ℓ => G.Adj (C i) x₀) = NC x₀ := by
        ext i; simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and]; exact G.adj_comm _ _
      have hB_eq : Finset.univ.filter (fun i : Fin ℓ => G.Adj z.val (C i)) = NC z.val := rfl
      rw [hA_eq, hB_eq] at hrule4
      have hU2 : 2 ≤ (NC x₀ ∪ NC z.val).card :=
        hx₀2.trans (Finset.card_le_card Finset.subset_union_left)
      have hbd := hrule4 (Finset.card_pos.mp (by omega)) hzNC hU2
      omega
    -- Show `I` contains NO two consecutive integers `{i, i + 1}`!
    have hno_consec : ∀ i : ℕ, i ∈ I → i + 1 ∉ I := by
      intro i hi hi1
      obtain ⟨hi_rng, hiP, hi_adj⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1_rng, hi1P, hi1_adj⟩ := Finset.mem_filter.mp hi1
      have hi1_lt : i + 1 < p := Finset.mem_range.mp hi1_rng
      have hp2 : 2 ≤ p := by omega
      by_cases hlast : i + 2 = p
      · -- `i = p - 2`: `Q₂ = sliceFwd P 0 i ++ [xp]`!
        let A := sliceFwd P 0 i
        have hAp := sliceFwd_isSimplePath hPp (a := 0) (b := i) (by omega) hiP
        have hAne := sliceFwd_ne_nil (P := P) (a := 0) (b := i) (by omega) hiP
        have hAlen : A.length = i + 1 := sliceFwd_length (by omega) hiP
        have hQ2p : IsSimplePath GH (A ++ [xp]) := by
          apply isSimplePath_append_edge hAp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hAne (by simp)
          · rw [sliceFwd_getLast (by omega) hiP, List.head_singleton]; exact hi_adj.symm
          · intro z hzA hzxp
            rw [List.mem_singleton.mp hzxp] at hzA
            obtain ⟨a, _, hai, haP, hEq⟩ := (mem_sliceFwd_iff (by omega) hiP).mp hzA
            rw [hxp_eq] at hEq
            have hfin : (⟨a, haP⟩ : Fin P.length) = ⟨p, by omega⟩ :=
              List.nodup_iff_injective_get.mp hPp.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
        exact hkill_consec P (A ++ [xp]) xp hp2 hPp hQ2p hPne (by simp) hPhd rfl hp_eq
          (by rw [List.head_append_of_ne_nil hAne, sliceFwd_head (by omega) hiP, hx₀_eq])
          (by simp) (by simp only [List.length_append, List.length_singleton, hAlen]; omega)
      · -- `i + 2 < p`: Pósa rotation!
        have hi2_lt : i + 2 < p := by omega
        let A1 := sliceFwd P 0 (i + 1)
        let A0 := sliceFwd P 0 i
        let B := sliceBwd P (i + 2) p
        have hA1p := sliceFwd_isSimplePath hPp (a := 0) (b := i + 1) (by omega) hi1P
        have hA0p := sliceFwd_isSimplePath hPp (a := 0) (b := i) (by omega) hiP
        have hBp := sliceBwd_isSimplePath hPp (a := i + 2) (b := p) (by omega) (by omega)
        have hA1ne := sliceFwd_ne_nil (P := P) (a := 0) (b := i + 1) (by omega) hi1P
        have hA0ne := sliceFwd_ne_nil (P := P) (a := 0) (b := i) (by omega) hiP
        have hBne := sliceBwd_ne_nil (P := P) (a := i + 2) (b := p) (by omega) (by omega)
        have hA1len : A1.length = i + 2 := sliceFwd_length (by omega) hi1P
        have hA0len : A0.length = i + 1 := sliceFwd_length (by omega) hiP
        have hBlen : B.length = p - (i + 2) + 1 := sliceBwd_length (by omega) (by omega)
        have hP1p : IsSimplePath GH (A1 ++ B) := by
          apply isSimplePath_append_edge hA1p hBp hA1ne hBne
          · rw [sliceFwd_getLast (by omega) hi1P, sliceBwd_head (by omega) (by omega), ← hxp_eq]
            exact hi1_adj.symm
          · intro z hzA hzB
            obtain ⟨a, _, ha1, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) hi1P).mp hzA
            obtain ⟨b, hb2, _, hbP, hEq⟩ := (mem_sliceBwd_iff (by omega) (by omega)).mp hzB
            have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ :=
              List.nodup_iff_injective_get.mp hPp.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
        have hP2p : IsSimplePath GH (A0 ++ B) := by
          apply isSimplePath_append_edge hA0p hBp hA0ne hBne
          · rw [sliceFwd_getLast (by omega) hiP, sliceBwd_head (by omega) (by omega), ← hxp_eq]
            exact hi_adj.symm
          · intro z hzA hzB
            obtain ⟨a, _, ha0, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) hiP).mp hzA
            obtain ⟨b, hb2, _, hbP, hEq⟩ := (mem_sliceBwd_iff (by omega) (by omega)).mp hzB
            have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ :=
              List.nodup_iff_injective_get.mp hPp.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; omega
        exact hkill_consec (A1 ++ B) (A0 ++ B) (P[i + 2]'(by omega)) hp2 hP1p hP2p
          (List.append_ne_nil_of_left_ne_nil hA1ne _) (List.append_ne_nil_of_left_ne_nil hA0ne _)
          (by rw [List.head_append_of_ne_nil hA1ne, sliceFwd_head (by omega) hi1P, hx₀_eq])
          (by rw [List.getLast_append_of_ne_nil _ hBne, sliceBwd_getLast (by omega) (by omega)])
          (by rw [List.length_append, hA1len, hBlen]; omega)
          (by rw [List.head_append_of_ne_nil hA0ne, sliceFwd_head (by omega) hiP, hx₀_eq])
          (by rw [List.getLast_append_of_ne_nil _ hBne, sliceBwd_getLast (by omega) (by omega)])
          (by rw [List.length_append, hA0len, hBlen]; omega)
    -- Since `I ⊆ Finset.range p` has no two consecutive integers, `2 * I.card ≤ p + 1`!
    have hI_le : 2 * I.card ≤ p + 1 := by
      have hcard_le : I.card ≤ (Finset.range ((p + 1) / 2)).card := by
        refine Finset.card_le_card_of_injOn (fun i => i / 2) ?_ ?_
        · intro i hi
          have hip : i < p := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show i / 2 < (p + 1) / 2 by omega))
        · intro i hi j hj hij
          dsimp at hij
          have hiI : i ∈ I := Finset.mem_coe.mp hi
          have hjI : j ∈ I := Finset.mem_coe.mp hj
          by_contra hne
          by_cases hlt : i < j
          · have : j = i + 1 := by omega
            exact hno_consec i hiI (this ▸ hjI)
          · have : i = j + 1 := by omega
            exact hno_consec j hjI (this ▸ hiI)
      rw [Finset.card_range] at hcard_le; omega
    -- Combine with `Rule 3` on `P`!
    have hrule3 := rule3_bound hℓ3 hℓodd hmax hC (isSimplePath_map_subtype hPp)
      (fun z hz => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz; exact hHS q.prop)
      (fun z hz => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz; exact hH_notC q.val q.prop)
      (by rw [List.length_map]; exact hP2)
    have hA_eq : Finset.univ.filter (fun i : Fin ℓ => G.Adj (C i) ((P.map Subtype.val).head (mt List.map_eq_nil_iff.mp hPne))) = NC x₀ := by
      ext i; simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and, List.head_map, hPhd]
      exact G.adj_comm _ _
    have hB_eq : Finset.univ.filter (fun i : Fin ℓ => G.Adj ((P.map Subtype.val).getLast (mt List.map_eq_nil_iff.mp hPne)) (C i)) = NC xp.val := by
      ext i; simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and, List.getLast_map, xp]
    dsimp only at hrule3
    rw [hA_eq, hB_eq, List.length_map] at hrule3
    have hU2 : 2 ≤ (NC x₀ ∪ NC xp.val).card :=
      hx₀2.trans (Finset.card_le_card Finset.subset_union_left)
    have hbd := (hrule3 (Finset.card_pos.mp (by omega)) hxp_NC hU2).1
    have hdeg_xp := hdeg_H_NC xp.val xp.prop
    have hmax_xp := hx₀_max xp.val xp.prop
    omega

/-- `SimpleGraph W` on `Fintype W` corollary of Voss–Zuluaga (1977). -/
theorem voss_zuluaga_graph {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {d : ℕ} (hd3 : 3 ≤ d) (hcard : 2 * d + 1 ≤ Fintype.card W)
    (h2c : OddMid.IsTwoConnected G) (hnb : ¬ OddMid.Bip G Finset.univ)
    (hdeg : ∀ x : W, d ≤ OddMid.deg G Finset.univ x) :
    ∃ ℓ, 2 * d - 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G Finset.univ ℓ := by
  have htwo : OddMid.TwoOn G Finset.univ := by
    refine ⟨?_, ?_⟩
    · intro u v
      obtain ⟨L, hLp, hLne, hLhd, hLtl⟩ := h2c.1 u.val v.val
      let Ls : List {x : W // x ∈ (Finset.univ : Finset W)} := L.map (fun x => ⟨x, Finset.mem_univ x⟩)
      have hinj : Function.Injective (fun x : W => (⟨x, Finset.mem_univ x⟩ : {x : W // x ∈ Finset.univ})) :=
        fun _ _ h => congrArg Subtype.val h
      refine ⟨Ls, ⟨hLp.1.map hinj, ?_⟩, by simp [Ls, hLne],
        by simp [Ls, List.head_map, hLhd], by simp [Ls, List.getLast_map, hLtl]⟩
      rw [isChain_iff_get]; intro i hi; simp only [Ls, List.length_map] at hi
      simp only [Ls, List.getElem_map]; exact (isChain_iff_get L).mp hLp.2 i hi
    · intro x u v hu hv
      obtain ⟨L, hLp, hxL, hLne, hLhd, hLtl⟩ :=
        h2c.2 x.val u.val v.val (fun h => hu (Subtype.ext h)) (fun h => hv (Subtype.ext h))
      let Ls : List {z : W // z ∈ (Finset.univ : Finset W)} := L.map (fun z => ⟨z, Finset.mem_univ z⟩)
      have hinj : Function.Injective (fun z : W => (⟨z, Finset.mem_univ z⟩ : {z : W // z ∈ Finset.univ})) :=
        fun _ _ h => congrArg Subtype.val h
      refine ⟨Ls, ⟨hLp.1.map hinj, ?_⟩, ?_, by simp [Ls, hLne],
        by simp [Ls, List.head_map, hLhd], by simp [Ls, List.getLast_map, hLtl]⟩
      · rw [isChain_iff_get]; intro i hi; simp only [Ls, List.length_map] at hi
        simp only [Ls, List.getElem_map]; exact (isChain_iff_get L).mp hLp.2 i hi
      · intro hmem; obtain ⟨z, hzL, hzeq⟩ := List.mem_map.mp hmem
        exact hxL ((congrArg Subtype.val hzeq) ▸ hzL)
  exact voss_zuluaga hd3 (by simpa using hcard) htwo hnb (fun x _ => hdeg x)

#print axioms voss_zuluaga
#print axioms voss_zuluaga_graph

end OddMidVoss

/-- Namespace alias in `OddMid` matching `OddMid.dirac_bound` / `OddMid.kopylov`. -/
theorem OddMid.voss_zuluaga {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hd3 : 3 ≤ d) (hcard : 2 * d + 1 ≤ S.card)
    (h2c : OddMid.TwoOn G S) (hnb : ¬ OddMid.Bip G S)
    (hdeg : ∀ x ∈ S, d ≤ OddMid.deg G S x) :
    ∃ ℓ, 2 * d - 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G S ℓ :=
  OddMidVoss.voss_zuluaga hd3 hcard h2c hnb hdeg
