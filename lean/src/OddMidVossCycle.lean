import OddMidBase
import OddMidBridge
import OddLocalMath
import OddMidVossPath

/-!
# Odd-Cycle Existence, Cyclic Gap Bounds, and Longest-Odd-Cycle Rules for Voss–Zuluaga (1977)

Exports (all stock Lean 4.33.1, zero `sorry`, zero `native_decide`):
1. `exists_odd_cycle_of_not_bip`: Every connected non-bipartite finite induced subgraph has an odd cycle.
2. `cyclic_disj_gap_bound` & `cyclic_symm_gap_bound`: Cyclic gap bounds on `Fin ℓ` (`ℓ` odd, `3 ≤ ℓ`).
3. `c_path_cycle`, `rule1_odd`, `rule1_even`, `rule2_opp_parity`, `rule3_odd`, `rule3_even`, `rule4_consec`:
   All four longest-odd-cycle rules for a `C`-path (or pair of `C`-paths) outside a longest odd cycle `C`.
4. `independent_complement_kill`: An independent complement `S \ V(C)` with `|S| ≥ 2d + 1`, `ℓ ≤ 2d - 3`,
   and minimum degree `d` yields a strictly longer odd cycle of length `ℓ + 2`.
-/

open SimpleGraph Finset OddMid OddMid.Kopylov
open OddMidLocal (shift shift_zero shift_add shift_mod shift_inj_of_lt
  cyclic_dist_shift cyclic_dist_eq_zero_iff cyclic_dist_symm)

namespace OddMidVoss
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

/-! ## 1. Non-Bipartite Connected Graph Contains an Odd Cycle -/

/-- Convert a `List W` simple cycle in `G.comap Subtype.val` into `HasC G S C.length`. -/
lemma hasC_of_isSimpleCycle_sub {V : Type} {G : SimpleGraph V} {S : Finset V}
    {C : List {x : V // x ∈ S}} (hC : IsSimpleCycle (G.comap Subtype.val) C) :
    HasC G S C.length := by
  obtain ⟨hlen, hnd, hadj⟩ := hC
  refine ⟨fun i => (C.get i).val, ?_, fun i => (C.get i).prop, ?_⟩
  · intro i j hij
    exact List.nodup_iff_injective_get.mp hnd (Subtype.ext hij)
  · intro i
    exact hadj i

/-- Every connected non-bipartite induced subgraph `G[S]` contains a simple odd cycle. -/
theorem exists_odd_cycle_of_not_bip {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}
    (hconn : IsConnectedG (G.comap (@Subtype.val V (· ∈ S))))
    (hnb : ¬ Bip G S) :
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ % 2 = 1 ∧ HasC G S ℓ := by
  classical
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hnb ⟨∅, ∅, Finset.disjoint_empty_left _, by simp,
      fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  let W := {x : V // x ∈ S}
  let H : SimpleGraph W := G.comap Subtype.val
  obtain ⟨x0, hx0⟩ := hSne
  let v₀ : W := ⟨x0, hx0⟩
  have hex_dist : ∀ u : W, ∃ k : ℕ, ∃ L : List W, IsSimplePath H L ∧
      ∃ hne : L ≠ [], L.head hne = v₀ ∧ L.getLast hne = u ∧ L.length = k + 1 := by
    intro u
    obtain ⟨L, hLp, hLne, hLhd, hLtl⟩ := hconn v₀ u
    have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
    exact ⟨L.length - 1, L, hLp, hLne, hLhd, hLtl, by omega⟩
  let dist (u : W) : ℕ := Nat.find (hex_dist u)
  have hdist_spec : ∀ u : W, ∃ L : List W, IsSimplePath H L ∧
      ∃ hne : L ≠ [], L.head hne = v₀ ∧ L.getLast hne = u ∧ L.length = dist u + 1 :=
    fun u => Nat.find_spec (hex_dist u)
  have hdist_min : ∀ (u : W) (L : List W), IsSimplePath H L → ∀ hne : L ≠ [],
      L.head hne = v₀ → L.getLast hne = u → dist u + 1 ≤ L.length := by
    intro u L hLp hLne hLhd hLtl
    have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
    have hle : dist u ≤ L.length - 1 :=
      Nat.find_min' (hex_dist u) ⟨L, hLp, hLne, hLhd, hLtl, by omega⟩
    omega
  -- Triangle inequality: adjacent vertices differ in distance by at most 1.
  have hdist_adj : ∀ u v : W, H.Adj u v → dist v ≤ dist u + 1 := by
    intro u v huv
    obtain ⟨P, hPp, hPne, hPhd, hPtl, hPlen⟩ := hdist_spec u
    by_cases hvP : v ∈ P
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hvP
      let Q := sliceFwd P 0 k
      have hQp := sliceFwd_isSimplePath hPp (a := 0) (b := k) (by omega) hk
      have hQne := sliceFwd_ne_nil (P := P) (a := 0) (b := k) (by omega) hk
      have hQhd : Q.head hQne = v₀ := by
        rw [sliceFwd_head (by omega) hk, ← List.head_eq_getElem_zero hPne, hPhd]
      have hQtl : Q.getLast hQne = v := by
        rw [sliceFwd_getLast (by omega) hk, hkeq]
      have hle := hdist_min v Q hQp hQne hQhd hQtl
      have hQlen : Q.length = k + 1 := sliceFwd_length (by omega) hk
      omega
    · have hPv : IsSimplePath H (P ++ [v]) :=
        isSimplePath_append_edge hPp ⟨List.nodup_singleton _, List.isChain_singleton _⟩
          hPne (by simp) (by simpa [hPtl] using huv)
          (fun a ha hb => hvP ((List.mem_singleton.mp hb) ▸ ha))
      have hle := hdist_min v (P ++ [v]) hPv (by simp)
        (by rw [List.head_append_of_ne_nil hPne, hPhd]) (by simp)
      simp only [List.length_append, List.length_singleton] at hle
      omega
  -- Prefix optimality: on any shortest path `P` from `v₀` to `u`, `dist (P[i]) = i`.
  have hdist_on_short : ∀ (u : W) (P : List W), IsSimplePath H P → ∀ hPne : P ≠ [],
      P.head hPne = v₀ → P.getLast hPne = u → P.length = dist u + 1 →
      ∀ (i : ℕ) (hi : i < P.length), dist (P[i]'hi) = i := by
    intro u P hPp hPne hPhd hPtl hPlen i hi
    have hle : dist (P[i]'hi) ≤ i := by
      let Q := sliceFwd P 0 i
      have hQp := sliceFwd_isSimplePath hPp (a := 0) (b := i) (by omega) hi
      have hQne := sliceFwd_ne_nil (P := P) (a := 0) (b := i) (by omega) hi
      have hQhd : Q.head hQne = v₀ := by
        rw [sliceFwd_head (by omega) hi, ← List.head_eq_getElem_zero hPne, hPhd]
      have hQtl : Q.getLast hQne = P[i]'hi := sliceFwd_getLast (by omega) hi
      have hm := hdist_min (P[i]'hi) Q hQp hQne hQhd hQtl
      have hQlen : Q.length = i + 1 := sliceFwd_length (by omega) hi
      omega
    have hstep_le : ∀ t : ℕ, ∀ ht : i + t < P.length, dist (P[i + t]'ht) ≤ dist (P[i]'hi) + t := by
      intro t
      induction t with
      | zero => intro ht; simp
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hadj := (isChain_iff_get P).mp hPp.2 (i + t) (by omega)
        have htri := hdist_adj _ _ hadj
        have heq : P[i + (t + 1)]'ht = P[i + t + 1]'(by omega) := by congr 1
        rw [heq]; omega
    have hlast := hstep_le (dist u - i) (by omega)
    have hPu : P[i + (dist u - i)]'(by omega) = u :=
      (show P[i + (dist u - i)]'(by omega) = P[P.length - 1]'(by omega) by congr 1; omega).trans
        ((List.getLast_eq_getElem hPne).symm.trans hPtl)
    rw [hPu] at hlast
    omega
  -- Since `¬ Bip G S`, there must be a same-parity edge `H.Adj u v`.
  have hsame_edge : ∃ u v : W, H.Adj u v ∧ dist u % 2 = dist v % 2 := by
    by_contra hall
    push Not at hall
    let A := S.filter (fun x => ∃ hx : x ∈ S, dist ⟨x, hx⟩ % 2 = 0)
    let B := S.filter (fun x => ∃ hx : x ∈ S, dist ⟨x, hx⟩ % 2 = 1)
    apply hnb
    refine ⟨A, B, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hxA hxB
      obtain ⟨_, hx1, h1⟩ := Finset.mem_filter.mp hxA
      obtain ⟨_, hx2, h2⟩ := Finset.mem_filter.mp hxB
      omega
    · ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h0 : dist ⟨x, hx⟩ % 2 = 0
        · exact .inl ⟨hx, hx, h0⟩
        · exact .inr ⟨hx, hx, by omega⟩
    · intro x hxA y hyA hxy
      obtain ⟨_, hxS, hx0⟩ := Finset.mem_filter.mp hxA
      obtain ⟨_, hyS, hy0⟩ := Finset.mem_filter.mp hyA
      exact hall ⟨x, hxS⟩ ⟨y, hyS⟩ hxy (by omega)
    · intro x hxB y hyB hxy
      obtain ⟨_, hxS, hx1⟩ := Finset.mem_filter.mp hxB
      obtain ⟨_, hyS, hy1⟩ := Finset.mem_filter.mp hyB
      exact hall ⟨x, hxS⟩ ⟨y, hyS⟩ hxy (by omega)
  obtain ⟨u, v, huv, hpar⟩ := hsame_edge
  have hdu_eq_dv : dist u = dist v := by
    have h1 := hdist_adj u v huv
    have h2 := hdist_adj v u huv.symm
    omega
  let d0 := dist u
  obtain ⟨Pu, hPup, hPune, hPuhd, hPutl, hPulen⟩ := hdist_spec u
  obtain ⟨Pv, hPvp, hPvne, hPvhd, hPvtl, hPvlen⟩ := hdist_spec v
  have hPulen' : Pu.length = d0 + 1 := hPulen
  have hPvlen' : Pv.length = d0 + 1 := by rw [hPvlen, ← hdu_eq_dv]
  have hdist_Pu : ∀ (i : ℕ) (hi : i < Pu.length), dist (Pu[i]'hi) = i :=
    hdist_on_short u Pu hPup hPune hPuhd hPutl hPulen
  have hdist_Pv : ∀ (i : ℕ) (hi : i < Pv.length), dist (Pv[i]'hi) = i :=
    hdist_on_short v Pv hPvp hPvne hPvhd hPvtl hPvlen
  let K : Finset ℕ := (Finset.range (d0 + 1)).filter (fun k =>
    ∃ hk1 : k < Pu.length, ∃ hk2 : k < Pv.length, Pu[k]'hk1 = Pv[k]'hk2)
  have h0K : 0 ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, ?_⟩
    rw [← List.head_eq_getElem_zero hPune, ← List.head_eq_getElem_zero hPvne, hPuhd, hPvhd]
  let k := K.max' ⟨0, h0K⟩
  have hk_mem : k ∈ K := Finset.max'_mem K ⟨0, h0K⟩
  obtain ⟨hk_rng, hk_u, hk_v, hk_eq⟩ := Finset.mem_filter.mp hk_mem
  have hk_lt_d0 : k < d0 := by
    have hk_le : k ≤ d0 := by have := Finset.mem_range.mp hk_rng; omega
    by_contra hge
    have hkd : k = d0 := by omega
    have hu_eq_v : u = v := by
      have h1 : u = Pu[k]'hk_u := by rw [← hPutl, List.getLast_eq_getElem]; congr 1; omega
      have h2 : v = Pv[k]'hk_v := by rw [← hPvtl, List.getLast_eq_getElem]; congr 1; omega
      rw [h1, h2, hk_eq]
    exact H.loopless.irrefl _ (hu_eq_v ▸ huv)
  -- Build two internally disjoint simple paths from `Pu[k] = Pv[k]` to `v`:
  -- `L1 = sliceFwd Pu k d0 ++ [v]` (length `d0 - k + 2`) and `L2 = sliceFwd Pv k d0` (length `d0 - k + 1`).
  let A := sliceFwd Pu k d0
  have hAp := sliceFwd_isSimplePath hPup (a := k) (b := d0) (by omega) (by omega)
  have hAne := sliceFwd_ne_nil (P := Pu) (a := k) (b := d0) (by omega) (by omega)
  have hAlen : A.length = d0 - k + 1 := sliceFwd_length (by omega) (by omega)
  have hv_not_A : v ∉ A := by
    intro hvA
    obtain ⟨i, hki, hid, hiP, hEq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hvA
    have hid0 : i = d0 := by
      have h1 := hdist_Pu i hiP
      rw [hEq, ← hdu_eq_dv] at h1; exact h1.symm
    have huv_eq : u = v := by
      rw [← hEq, ← hPutl, List.getLast_eq_getElem]; congr 1; omega
    exact H.loopless.irrefl _ (huv_eq ▸ huv)
  let L1 := A ++ [v]
  let L2 := sliceFwd Pv k d0
  have hL1p : IsSimplePath H L1 :=
    isSimplePath_append_edge hAp ⟨List.nodup_singleton _, List.isChain_singleton _⟩ hAne (by simp)
      (by
        rw [sliceFwd_getLast (by omega) (by omega)]
        have hu_eq : Pu[d0]'(by omega) = u :=
          (show Pu[d0]'(by omega) = Pu[Pu.length - 1]'(by omega) by congr 1; omega).trans
            ((List.getLast_eq_getElem hPune).symm.trans hPutl)
        simpa [hu_eq] using huv)
      (fun a ha hb => hv_not_A ((List.mem_singleton.mp hb) ▸ ha))
  have hL2p : IsSimplePath H L2 := sliceFwd_isSimplePath hPvp (by omega) (by omega)
  have hL1len : L1.length = d0 - k + 2 := by simp only [L1, List.length_append, List.length_singleton, hAlen]
  have hL2len : L2.length = d0 - k + 1 := sliceFwd_length (by omega) (by omega)
  have hcyc : IsSimpleCycle H (L1 ++ (L2.reverse.tail.take (L2.length - 2))) := by
    apply isSimpleCycle_of_two_paths hL1p hL2p (by omega) (by omega) (by omega)
    · rw [List.getElem_append_left (by omega)]
      dsimp only [A, L2]
      rw [sliceFwd_getElem (a := k) (b := d0) (by omega) (by omega),
          sliceFwd_getElem (a := k) (b := d0) (by omega) (by omega)]
      simpa using hk_eq
    · rw [List.getElem_append_right (by omega)]
      have h0 : L1.length - 1 - A.length = 0 := by omega
      simp only [h0, List.getElem_singleton]
      rw [sliceFwd_getElem (a := k) (b := d0) (by omega) (by omega)]
      exact (hPvtl.symm.trans (List.getLast_eq_getElem hPvne)).trans (by congr 1; omega)
    · intro x hxL1 q hq1 hq2 hEq
      rw [sliceFwd_getElem (by omega) (by omega)] at hEq
      rcases List.mem_append.mp hxL1 with hxA | hxv
      · obtain ⟨i, hki, hid, hiP, hEqA⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
        have hEqUV : Pu[i]'hiP = Pv[k + q]'(by omega) := hEqA.trans hEq.symm
        have hiq : i = k + q := by
          have h1 := hdist_Pu i hiP; have h2 := hdist_Pv (k + q) (by omega)
          rw [hEqUV] at h1; omega
        have hkq_mem : k + q ∈ K :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, by
            rw [← hEqUV]; congr 1; omega⟩
        have hle := Finset.le_max' K (k + q) hkq_mem
        omega
      · rw [List.mem_singleton.mp hxv] at hEq
        have hEq2 : Pv[k + q]'(by omega) = Pv[d0]'(by omega) :=
          hEq.trans ((hPvtl.symm.trans (List.getLast_eq_getElem hPvne)).trans (by congr 1; omega))
        have hfin : (⟨k + q, by omega⟩ : Fin Pv.length) = ⟨d0, by omega⟩ :=
          List.nodup_iff_injective_get.mp hPvp.1 hEq2
        have := congrArg Fin.val hfin; dsimp at this; omega
  have hClen : (L1 ++ (L2.reverse.tail.take (L2.length - 2))).length = 2 * (d0 - k) + 1 := by
    simp only [List.length_append, List.length_take, List.length_tail, List.length_reverse]; omega
  refine ⟨(L1 ++ (L2.reverse.tail.take (L2.length - 2))).length, by omega, by omega,
    hasC_of_isSimpleCycle_sub hcyc⟩

/-! ## 2. Cyclic Gap Bounds on `Fin ℓ` -/

/-- Forward cyclic distance on `Fin ℓ`. -/
def cdist {ℓ : ℕ} (a b : Fin ℓ) : ℕ :=
  (b.val + ℓ - a.val) % ℓ

lemma cdist_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : Fin ℓ) : cdist a b < ℓ :=
  Nat.mod_lt _ hℓ

lemma cdist_pos_of_ne {ℓ : ℕ} {a b : Fin ℓ} (hne : a ≠ b) : 0 < cdist a b := by
  have h0 : cdist a b ≠ 0 := fun h => hne ((cyclic_dist_eq_zero_iff a b).mp h)
  omega

lemma cdist_symm_eq {ℓ : ℕ} {a b : Fin ℓ} (hne : a ≠ b) : cdist a b + cdist b a = ℓ :=
  cyclic_dist_symm a b hne

lemma cdist_of_lt {ℓ : ℕ} {a b : Fin ℓ} (hlt : a.val < b.val) : cdist a b = b.val - a.val := by
  unfold cdist
  have hb := b.isLt
  have : b.val + ℓ - a.val = (b.val - a.val) + ℓ := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma cdist_of_gt {ℓ : ℕ} {a b : Fin ℓ} (hgt : b.val < a.val) : cdist a b = b.val + ℓ - a.val := by
  unfold cdist
  have ha := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

lemma cdist_shift_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) {d : ℕ} (hd : d < ℓ) :
    cdist a (shift hℓ a d) = d := by
  apply shift_inj_of_lt hℓ a (cdist_lt hℓ a _) hd
  exact cyclic_dist_shift hℓ a (shift hℓ a d)

/-- Master telescoping lemma: for any sorted subset `U ⊆ Fin ℓ` (`|U| ≥ 2`), the cyclic distances
    between consecutive elements of `L = U.sort (· ≤ ·)` sum to `ℓ`. -/
lemma sorted_cyclic_sum {ℓ : ℕ} {U : Finset (Fin ℓ)} (hU2 : 2 ≤ U.card) :
    let L := U.sort (· ≤ ·)
    ∑ i : Fin L.length, cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt) = ℓ := by
  intro L
  have hLlen : L.length = U.card := Finset.length_sort (· ≤ ·)
  have hL2 : 2 ≤ L.length := by omega
  have hnd : L.Nodup := Finset.sort_nodup U (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort U (· ≤ ·)
  have hstrict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      (L[i]'hi).val < (L[j]'hj).val := by
    intro i j hi hj hij
    have hle : L[i]'hi ≤ L[j]'hj := List.pairwise_iff_getElem.mp hpw i j hi hj hij
    have hne : L[i]'hi ≠ L[j]'hj := fun h => by
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := List.nodup_iff_injective_get.mp hnd h
      have := congrArg Fin.val hfin; dsimp at this; omega
    exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  -- Convert `Fin L.length` sum to `Finset.range L.length` and split off the last element `L.length - 1`.
  have hsum_range :
      ∑ i : Fin L.length, cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt) =
      (∑ i ∈ Finset.range (L.length - 1),
        if hi : i + 1 < L.length then (L[i + 1]'hi).val - (L[i]'(by omega)).val else 0) +
      ((L[0]'(by omega)).val + ℓ - (L[L.length - 1]'(by omega)).val) := by
    have hrew : ∑ i : Fin L.length, cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt) =
        ∑ i : Fin L.length, (if hi : i.val < L.length then
          cdist (L[i.val]'hi) (L[(OddMid.step ⟨i.val, hi⟩).val]'(OddMid.step ⟨i.val, hi⟩).isLt)
        else 0) := Finset.sum_congr rfl fun i _ => by simp
    rw [hrew, Fin.sum_univ_eq_sum_range (fun i =>
      if hi : i < L.length then
        cdist (L[i]'hi) (L[(OddMid.step ⟨i, hi⟩).val]'(OddMid.step ⟨i, hi⟩).isLt)
      else 0)]
    have hsplit : Finset.range L.length = Finset.range ((L.length - 1) + 1) := by congr 1; omega
    rw [hsplit, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < L.length - 1 := Finset.mem_range.mp hi
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hst : (OddMid.step (⟨i, by omega⟩ : Fin L.length)).val = i + 1 := by
        change (i + 1) % L.length = i + 1; exact Nat.mod_eq_of_lt (by omega)
      have hget : L[(OddMid.step (⟨i, by omega⟩ : Fin L.length)).val]'(OddMid.step _).isLt =
          L[i + 1]'(by omega) := by congr 1
      rw [hget]
      exact cdist_of_lt (hstrict i (i + 1) (by omega) (by omega) (by omega))
    · rw [dif_pos (by omega)]
      have hst : (OddMid.step (⟨L.length - 1, by omega⟩ : Fin L.length)).val = 0 := by
        change (L.length - 1 + 1) % L.length = 0
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      have hget : L[(OddMid.step (⟨L.length - 1, by omega⟩ : Fin L.length)).val]'(OddMid.step _).isLt =
          L[0]'(by omega) := by congr 1
      rw [hget]
      exact cdist_of_gt (hstrict 0 (L.length - 1) (by omega) (by omega) (by omega))
  -- Telescoping induction for the first `L.length - 1` terms.
  have htele : ∀ (m : ℕ) (hm : m < L.length),
      (∑ i ∈ Finset.range m,
        if hi : i + 1 < L.length then (L[i + 1]'hi).val - (L[i]'(by omega)).val else 0) =
      (L[m]'hm).val - (L[0]'(by omega)).val := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), dif_pos hm]
      have h0m : (L[0]'(by omega)).val ≤ (L[m]'(by omega)).val := by
        by_cases h0 : m = 0
        · subst h0; exact le_rfl
        · exact le_of_lt (hstrict 0 m (by omega) (by omega) (by omega))
      have hm1 : (L[m]'(by omega)).val < (L[m + 1]'hm).val :=
        hstrict m (m + 1) (by omega) hm (by omega)
      omega
  rw [hsum_range, htele (L.length - 1) (by omega)]
  have h0_lt : (L[0]'(by omega)).val < (L[L.length - 1]'(by omega)).val :=
    hstrict 0 (L.length - 1) (by omega) (by omega) (by omega)
  have hlast_lt : (L[L.length - 1]'(by omega)).val < ℓ := (L[L.length - 1]'(by omega)).isLt
  omega

/-- Helper: in any cycle of length `n ≥ 1`, if a subset `P` of `Fin n` is neither empty nor full,
    then there is an index `i` with `P i ∧ ¬ P (step i)` and an index `j` with `¬ P j ∧ P (step j)`. -/
lemma exists_step_transition {n : ℕ} (hn : 0 < n) (P : Fin n → Prop)
    (h1 : ∃ i, P i) (h2 : ∃ j, ¬ P j) :
    (∃ i : Fin n, P i ∧ ¬ P (OddMid.step i)) ∧ (∃ j : Fin n, ¬ P j ∧ P (OddMid.step j)) := by
  have hwalk : ∀ Q : Fin n → Prop, (∃ i, Q i) → (∃ j, ¬ Q j) →
      ∃ i : Fin n, Q i ∧ ¬ Q (OddMid.step i) := by
    intro Q ⟨i0, hi0⟩ ⟨j0, hj0⟩
    by_contra hall
    push Not at hall
    have hind : ∀ t : ℕ, Q (shift hn i0 t) := by
      intro t
      induction t with
      | zero => simpa [shift_zero] using hi0
      | succ t ih =>
        have hst : shift hn i0 (t + 1) = OddMid.step (shift hn i0 t) := by
          apply Fin.ext; change (i0.val + (t + 1)) % n = ((i0.val + t) % n + 1) % n
          rw [Nat.mod_add_mod]; congr 1
        rw [hst]; exact hall _ ih
    have hreach := hind (cdist i0 j0)
    rw [show shift hn i0 (cdist i0 j0) = j0 from cyclic_dist_shift hn i0 j0] at hreach
    exact hj0 hreach
  exact ⟨hwalk P h1 h2, by
    obtain ⟨j, hj1, hj2⟩ := hwalk (fun x => ¬ P x) h2 (by obtain ⟨i, hi⟩ := h1; exact ⟨i, not_not.mpr hi⟩)
    exact ⟨j, hj1, not_not.mp hj2⟩⟩

/-- Disjoint cyclic gap bound (used for Rule 3 odd `r = 2s + 1`). -/
theorem cyclic_disj_gap_bound {ℓ s : ℕ} {X Y : Finset (Fin ℓ)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, s + 1 ≤ cdist x y)
    (hYX : ∀ y ∈ Y, ∀ x ∈ X, s + 2 ≤ cdist y x) :
    X.card + Y.card + (2 * s + 1) ≤ ℓ := by
  classical
  let U := X ∪ Y
  have hUcard : U.card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
  have hU2 : 2 ≤ U.card := by
    have h1 := Finset.card_pos.mpr hX; have h2 := Finset.card_pos.mpr hY; omega
  let L := U.sort (· ≤ ·)
  have hLlen : L.length = U.card := Finset.length_sort (· ≤ ·)
  have hLpos : 0 < L.length := by omega
  have hnd : L.Nodup := Finset.sort_nodup U (· ≤ ·)
  have hmemL : ∀ u, u ∈ L ↔ u ∈ U := fun u => Finset.mem_sort (· ≤ ·)
  have hsum := sorted_cyclic_sum hU2
  dsimp only at hsum
  change ∑ i : Fin L.length, cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt) = ℓ at hsum
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨y0, hy0⟩ := hY
  obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp ((hmemL x0).mpr (Finset.mem_union_left Y hx0))
  obtain ⟨iy, hiy, hiy_eq⟩ := List.mem_iff_getElem.mp ((hmemL y0).mpr (Finset.mem_union_right X hy0))
  have hy_not_X : y0 ∉ X := Finset.disjoint_right.mp hdisj hy0
  obtain ⟨⟨i1, hi1X, hi1nX⟩, ⟨i2, hi2nX, hi2X⟩⟩ :=
    exists_step_transition hLpos (fun i : Fin L.length => L[i.val]'i.isLt ∈ X)
      ⟨⟨ix, hix⟩, hix_eq.symm ▸ hx0⟩ ⟨⟨iy, hiy⟩, hiy_eq.symm ▸ hy_not_X⟩
  have hmemU : ∀ i : Fin L.length, L[i.val]'i.isLt ∈ X ∨ L[i.val]'i.isLt ∈ Y := fun i =>
    Finset.mem_union.mp ((hmemL _).mp (List.getElem_mem i.isLt))
  have hi1Y : L[(OddMid.step i1).val]'(OddMid.step i1).isLt ∈ Y :=
    (hmemU (OddMid.step i1)).resolve_left hi1nX
  have hi2Y : L[i2.val]'i2.isLt ∈ Y := (hmemU i2).resolve_left hi2nX
  have hi1_ne_i2 : i1 ≠ i2 := fun h => hi2nX (h ▸ hi1X)
  have hd1 : s + 1 ≤ cdist (L[i1.val]'i1.isLt) (L[(OddMid.step i1).val]'(OddMid.step i1).isLt) :=
    hXY _ hi1X _ hi1Y
  have hd2 : s + 2 ≤ cdist (L[i2.val]'i2.isLt) (L[(OddMid.step i2).val]'(OddMid.step i2).isLt) :=
    hYX _ hi2Y _ hi2X
  have hd_pos : ∀ i : Fin L.length,
      1 ≤ cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt) := by
    intro i
    apply cdist_pos_of_ne
    intro hEq
    have hfin : i = OddMid.step i := List.nodup_iff_injective_get.mp hnd hEq
    have hv := congrArg Fin.val hfin
    change i.val = (i.val + 1) % L.length at hv
    by_cases hlt : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hv; omega
  let f : Fin L.length → ℕ := fun i =>
    cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt)
  let G : Finset (Fin L.length) := {i1, i2}
  have hsplit : ∑ i : Fin L.length, f i = (∑ i ∈ G, f i) + ∑ i ∈ Finset.univ \ G, f i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hGsum : f i1 + f i2 = ∑ i ∈ G, f i := (Finset.sum_pair hi1_ne_i2).symm
  have hRsum : (L.length - 2) ≤ ∑ i ∈ Finset.univ \ G, f i := by
    calc L.length - 2 = (Finset.univ \ G).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hi1_ne_i2]
      _ = ∑ _ ∈ Finset.univ \ G, 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ \ G, f i := Finset.sum_le_sum fun i _ => hd_pos i
  have hf1 : s + 1 ≤ f i1 := hd1
  have hf2 : s + 2 ≤ f i2 := hd2
  change ∑ i : Fin L.length, f i = ℓ at hsum
  omega

/-- Symmetric cyclic gap bound on `Fin ℓ` (`ℓ` odd, `3 ≤ ℓ`, `M ≥ 1`):
    Used for both Rule 3 (even `r = 2s` via step-2 bijection) and Rule 4 (`M = p` directly). -/
theorem cyclic_symm_gap_bound {ℓ M : ℕ} (_hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1) (hM : 1 ≤ M)
    {X Y : Finset (Fin ℓ)} (hX : X.Nonempty) (hY : Y.Nonempty) (hU2 : 2 ≤ (X ∪ Y).card)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → M + 1 ≤ cdist x y ∧ M + 1 ≤ cdist y x) :
    X.card + Y.card + 2 * M ≤ ℓ + 1 := by
  classical
  let U := X ∪ Y
  let I := X ∩ Y
  have hXY_eq : X.card + Y.card = U.card + I.card := (Finset.card_union_add_card_inter X Y).symm
  let L := U.sort (· ≤ ·)
  have hU2' : 2 ≤ U.card := hU2
  have hLlen : L.length = U.card := Finset.length_sort (· ≤ ·)
  have hL2 : 2 ≤ L.length := by omega
  have hLpos : 0 < L.length := by omega
  have hnd : L.Nodup := Finset.sort_nodup U (· ≤ ·)
  have hmemL : ∀ u, u ∈ L ↔ u ∈ U := fun u => Finset.mem_sort (· ≤ ·)
  have hmemU : ∀ i : Fin L.length, L[i.val]'i.isLt ∈ X ∨ L[i.val]'i.isLt ∈ Y := fun i =>
    Finset.mem_union.mp ((hmemL _).mp (List.getElem_mem i.isLt))
  have hne_step : ∀ i : Fin L.length, L[i.val]'i.isLt ≠ L[(OddMid.step i).val]'(OddMid.step i).isLt := by
    intro i hEq
    have hfin : i = OddMid.step i := List.nodup_iff_injective_get.mp hnd hEq
    have hv := congrArg Fin.val hfin
    change i.val = (i.val + 1) % L.length at hv
    by_cases hlt : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hv; omega
  let f : Fin L.length → ℕ := fun i =>
    cdist (L[i.val]'i.isLt) (L[(OddMid.step i).val]'(OddMid.step i).isLt)
  have hsum : ∑ i : Fin L.length, f i = ℓ := sorted_cyclic_sum hU2
  let G : Finset (Fin L.length) := Finset.univ.filter (fun i =>
    (L[i.val]'i.isLt ∈ X ∧ L[(OddMid.step i).val]'(OddMid.step i).isLt ∈ Y) ∨
    (L[i.val]'i.isLt ∈ Y ∧ L[(OddMid.step i).val]'(OddMid.step i).isLt ∈ X))
  have hmaster : U.card + G.card * M ≤ ℓ := by
    have hsplit : ∑ i : Fin L.length, f i = (∑ i ∈ G, f i) + ∑ i ∈ Finset.univ \ G, f i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hG_lb : G.card * (M + 1) ≤ ∑ i ∈ G, f i := by
      calc G.card * (M + 1) = ∑ _ ∈ G, (M + 1) := by simp
        _ ≤ ∑ i ∈ G, f i := Finset.sum_le_sum fun i hi => by
            rcases (Finset.mem_filter.mp hi).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
            · exact (hgap _ hx _ hy (hne_step i)).1
            · exact (hgap _ hx _ hy (hne_step i).symm).2
    have hR_lb : (L.length - G.card) ≤ ∑ i ∈ Finset.univ \ G, f i := by
      calc L.length - G.card = (Finset.univ \ G).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        _ = ∑ _ ∈ Finset.univ \ G, 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ \ G, f i := Finset.sum_le_sum fun i _ => cdist_pos_of_ne (hne_step i)
    have hGle : G.card ≤ L.length := by
      simpa using Finset.card_le_card (Finset.subset_univ G)
    have hadd : G.card + (L.length - G.card) = L.length := by omega
    have hmul : G.card * (M + 1) = G.card * M + G.card := by ring
    omega
  -- Split on `c = I.card`.
  by_cases hc0 : I.card = 0
  · have hdisj : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc0)
    obtain ⟨x0, hx0⟩ := hX; obtain ⟨y0, hy0⟩ := hY
    obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp ((hmemL x0).mpr (Finset.mem_union_left Y hx0))
    obtain ⟨iy, hiy, hiy_eq⟩ := List.mem_iff_getElem.mp ((hmemL y0).mpr (Finset.mem_union_right X hy0))
    obtain ⟨⟨i1, hi1X, hi1nX⟩, ⟨i2, hi2nX, hi2X⟩⟩ :=
      exists_step_transition hLpos (fun i : Fin L.length => L[i.val]'i.isLt ∈ X)
        ⟨⟨ix, hix⟩, hix_eq.symm ▸ hx0⟩ ⟨⟨iy, hiy⟩, hiy_eq.symm ▸ Finset.disjoint_right.mp hdisj hy0⟩
    have hi1G : i1 ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, .inl ⟨hi1X, (hmemU (OddMid.step i1)).resolve_left hi1nX⟩⟩
    have hi2G : i2 ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, .inr ⟨(hmemU i2).resolve_left hi2nX, hi2X⟩⟩
    have hne12 : i1 ≠ i2 := fun h => hi2nX (h ▸ hi1X)
    have hG2 : 2 ≤ G.card := by
      have hsub : ({i1, i2} : Finset (Fin L.length)) ⊆ G := by
        intro i hi; rcases Finset.mem_insert.mp hi with rfl | h
        · exact hi1G
        · exact (Finset.mem_singleton.mp h) ▸ hi2G
      simpa [Finset.card_pair hne12] using Finset.card_le_card hsub
    have h2M : 2 * M ≤ G.card * M := Nat.mul_le_mul_right M hG2
    omega
  · by_cases hc1 : I.card = 1
    · obtain ⟨z, hzI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hzI
      obtain ⟨iz, hiz, hiz_eq⟩ := List.mem_iff_getElem.mp ((hmemL z).mpr (Finset.mem_union_left Y hzX))
      let i1 : Fin L.length := ⟨iz, hiz⟩
      let i0 : Fin L.length := ⟨(iz + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
      have hstep_i0 : OddMid.step i0 = i1 := by
        apply Fin.ext
        change ((iz + L.length - 1) % L.length + 1) % L.length = iz
        rw [Nat.mod_add_mod, show iz + L.length - 1 + 1 = iz + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hiz]
      have hne01 : i0 ≠ i1 := by
        intro h
        have hst := hstep_i0
        rw [h] at hst
        exact hne_step i1 (congrArg (fun idx : Fin L.length => L[idx.val]'idx.isLt) hst.symm)
      have hi1G : i1 ∈ G := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hmemU (OddMid.step i1) with hX' | hY'
        · exact .inr ⟨hiz_eq.symm ▸ hzY, hX'⟩
        · exact .inl ⟨hiz_eq.symm ▸ hzX, hY'⟩
      have hi0G : i0 ∈ G := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hstep_i0]
        rcases hmemU i0 with hX' | hY'
        · exact .inl ⟨hX', hiz_eq.symm ▸ hzY⟩
        · exact .inr ⟨hY', hiz_eq.symm ▸ hzX⟩
      have hG2 : 2 ≤ G.card := by
        have hsub : ({i0, i1} : Finset (Fin L.length)) ⊆ G := by
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h
          · exact hi0G
          · exact (Finset.mem_singleton.mp h) ▸ hi1G
        simpa [Finset.card_pair hne01] using Finset.card_le_card hsub
      have h2M : 2 * M ≤ G.card * M := Nat.mul_le_mul_right M hG2
      omega
    · -- Now `2 ≤ I.card`!
      have hc2 : 2 ≤ I.card := by omega
      let GI : Finset (Fin L.length) := Finset.univ.filter (fun i => L[i.val]'i.isLt ∈ I)
      have hGI_sub : GI ⊆ G := by
        intro i hi
        obtain ⟨hx, hy⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hmemU (OddMid.step i) with hX' | hY'
        · exact .inr ⟨hy, hX'⟩
        · exact .inl ⟨hx, hY'⟩
      have hGI_card : GI.card = I.card := by
        refine Finset.card_bij (fun i _ => L[i.val]'i.isLt) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i1 _ i2 _ hEq; exact List.nodup_iff_injective_get.mp hnd hEq
        · intro u hu
          have huU : u ∈ U := Finset.mem_union_left Y (Finset.mem_inter.mp hu).1
          obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmemL u).mpr huU)
          exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq.symm ▸ hu⟩, hkeq⟩
      have hI_le_U : I.card ≤ U.card :=
        Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
      by_cases hIU : I.card = U.card
      · have hG_ge : I.card ≤ G.card := hGI_card ▸ Finset.card_le_card hGI_sub
        have hIM : I.card * M ≤ G.card * M := Nat.mul_le_mul_right M hG_ge
        have hmul : I.card * M + I.card ≤ ℓ := by omega
        by_cases hc_eq2 : I.card = 2
        · have h1 : 2 * M + 2 ≤ ℓ := by rw [hc_eq2] at hmul; omega
          have h2 : 2 * M + 3 ≤ ℓ := by omega
          omega
        · by_cases hM1 : M = 1
          · have h1 : 2 * I.card ≤ ℓ := by rw [hM1, mul_one] at hmul; omega
            have h2 : 2 * I.card + 1 ≤ ℓ := by omega
            omega
          · have h1 : 1 ≤ (I.card - 2) * (M - 1) := by
              have ha : 1 ≤ I.card - 2 := by omega
              have hb : 1 ≤ M - 1 := by omega
              exact Nat.mul_le_mul ha hb
            have h2 : (I.card - 2) * (M - 1) + I.card + 2 * M = I.card * M + 2 := by
              have hc : (I.card - 2) + 2 = I.card := by omega
              have hm : (M - 1) + 1 = M := by omega
              have hprod : ((I.card - 2) + 2) * ((M - 1) + 1) =
                  (I.card - 2) * (M - 1) + (I.card - 2) + 2 * (M - 1) + 2 := by ring
              rw [hc, hm] at hprod; omega
            omega
      · -- `I.card < U.card`, so there is a vertex in `U \ I`!
        have hU_diff_ne : (U \ I).Nonempty := Finset.card_pos.mp (by
          have hcd : (U \ I).card = U.card - I.card :=
            Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)
          omega)
        obtain ⟨w, hw⟩ := hU_diff_ne
        obtain ⟨hwU, hwnI⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨z, hzI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
        obtain ⟨iz, hiz, hiz_eq⟩ := List.mem_iff_getElem.mp ((hmemL z).mpr (Finset.mem_union_left Y (Finset.mem_inter.mp hzI).1))
        obtain ⟨iw, hiw, hiw_eq⟩ := List.mem_iff_getElem.mp ((hmemL w).mpr hwU)
        obtain ⟨_, ⟨j0, hj0_notI, hj0_stepI⟩⟩ :=
          exists_step_transition hLpos (fun i : Fin L.length => L[i.val]'i.isLt ∈ I)
            ⟨⟨iz, hiz⟩, hiz_eq.symm ▸ hzI⟩ ⟨⟨iw, hiw⟩, hiw_eq.symm ▸ hwnI⟩
        have hj0_notGI : j0 ∉ GI := fun h => hj0_notI (Finset.mem_filter.mp h).2
        have hj0_G : j0 ∈ G := by
          obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hj0_stepI
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hmemU j0 with hX' | hY'
          · exact .inl ⟨hX', hy⟩
          · exact .inr ⟨hY', hx⟩
        have hG_ge : I.card + 1 ≤ G.card := by
          have hsub : insert j0 GI ⊆ G := Finset.insert_subset hj0_G hGI_sub
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hj0_notGI, hGI_card] at hc
          exact hc
        have h1 : (I.card + 1) * M ≤ G.card * M := Nat.mul_le_mul_right M hG_ge
        have h2 : (I.card + 1) * M = I.card * M + M := by ring
        have h3 : I.card - 1 ≤ (I.card - 1) * M := Nat.le_mul_of_pos_right _ (by omega)
        have h4 : (I.card - 1) * M + M = I.card * M := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega

/-! ## 3. Longest-Odd-Cycle Splicing and Rules 1–4 -/

/-- Splicing a simple path `Q` in `S \ V(C)` between `C u` and `C v` (`u ≠ v`) into `C`
    yields a simple cycle in `G[S]` of length `ℓ - cdist u v + Q.length + 1`. -/
theorem c_path_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {Q : List V} (hQ : IsSimplePath G Q)
    (hQS : ∀ z ∈ Q, z ∈ S) (hQdisj : ∀ z ∈ Q, z ∉ verts C)
    (hQne : Q ≠ [])
    {u v : Fin ℓ} (huv : u ≠ v)
    (hu : G.Adj (C u) (Q.head hQne))
    (hv : G.Adj (Q.getLast hQne) (C v)) :
    HasC G S (ℓ - cdist u v + Q.length + 1) := by
  have hℓ0 : 0 < ℓ := by omega
  let a := cdist u v
  let b := cdist v u
  have hab : a + b = ℓ := cdist_symm_eq huv
  have ha_pos : 0 < a := cdist_pos_of_ne huv
  have hb_pos : 0 < b := cdist_pos_of_ne huv.symm
  have hb_lt : b < ℓ := by omega
  have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
  let L := ℓ - a + Q.length + 1
  have hL_eq : L = (b + 1) + Q.length := by omega
  let f : Fin L → V := fun i =>
    if hi : i.val ≤ b then C (shift hℓ0 v i.val)
    else Q[i.val - (b + 1)]'(by omega)
  refine ⟨f, ?_, ?_, ?_⟩
  · -- Injectivity of `f`
    intro i j hij
    apply Fin.ext
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · exact shift_inj_of_lt hℓ0 v (by omega) (by omega) (hC.inj hij)
    · exfalso; exact hQdisj (Q[j.val - (b + 1)]'(by omega)) (List.getElem_mem _)
        (hij ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
    · exfalso; exact hQdisj (Q[i.val - (b + 1)]'(by omega)) (List.getElem_mem _)
        (hij.symm ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
    · have hfin : (⟨i.val - (b + 1), by omega⟩ : Fin Q.length) = ⟨j.val - (b + 1), by omega⟩ :=
        List.nodup_iff_injective_get.mp hQ.1 hij
      have := congrArg Fin.val hfin; dsimp at this; omega
  · -- Membership in `S`
    intro i; dsimp only [f]
    split_ifs with hi
    · exact hC.mem _
    · exact hQS _ (List.getElem_mem _)
  · -- Adjacency `f i ~ f (step i)`
    intro i
    have hi_lt : i.val < L := i.isLt
    by_cases h1 : i.val < b
    · have hst : (OddMid.step i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, dif_pos (by omega : i.val ≤ b), dif_pos (by omega : (OddMid.step i).val ≤ b), hst]
      have hsh : shift hℓ0 v (i.val + 1) = OddMid.step (shift hℓ0 v i.val) := by
        apply Fin.ext; change (v.val + (i.val + 1)) % ℓ = ((v.val + i.val) % ℓ + 1) % ℓ
        rw [Nat.mod_add_mod]; congr 1
      rw [hsh]; exact hC.adj _
    · by_cases h2 : i.val = b
      · have hst : (OddMid.step i).val = b + 1 := by
          change (i.val + 1) % L = b + 1; rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, dif_pos (by omega : i.val ≤ b), dif_neg (by omega : ¬ (OddMid.step i).val ≤ b),
          h2, hst]
        have hvu : shift hℓ0 v b = u := cyclic_dist_shift hℓ0 v u
        have hq0 : Q[b + 1 - (b + 1)]'(by omega) = Q.head hQne := by
          rw [List.head_eq_getElem_zero]; congr 1; omega
        rw [hvu, hq0]; exact hu
      · by_cases h3 : i.val + 1 < L
        · have hst : (OddMid.step i).val = i.val + 1 := Nat.mod_eq_of_lt h3
          simp only [f, dif_neg (by omega : ¬ i.val ≤ b),
            dif_neg (by omega : ¬ (OddMid.step i).val ≤ b), hst]
          have hstep := (isChain_iff_get Q).mp hQ.2 (i.val - (b + 1)) (by omega)
          have hidx : i.val + 1 - (b + 1) = i.val - (b + 1) + 1 := by omega
          simpa [hidx] using hstep
        · have hst : (OddMid.step i).val = 0 := by
            change (i.val + 1) % L = 0
            rw [show i.val + 1 = L by omega, Nat.mod_self]
          simp only [f, dif_neg (by omega : ¬ i.val ≤ b),
            dif_pos (by omega : (OddMid.step i).val ≤ b), hst, shift_zero]
          have hql : Q[i.val - (b + 1)]'(by omega) = Q.getLast hQne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hql]; exact hv

/-- Parity-matching arc bound for any `C`-path `Q`:
    if `C` is a longest odd cycle of length `ℓ`, then whichever arc (`cdist u v` or `cdist v u`)
    matches `(Q.length + 1) % 2` must be `≥ Q.length + 1`. -/
lemma c_path_arc_bound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1)
    (hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {Q : List V} (hQ : IsSimplePath G Q)
    (hQS : ∀ z ∈ Q, z ∈ S) (hQdisj : ∀ z ∈ Q, z ∉ verts C)
    (hQne : Q ≠ [])
    {u v : Fin ℓ} (huv : u ≠ v)
    (hu : G.Adj (C u) (Q.head hQne))
    (hv : G.Adj (Q.getLast hQne) (C v)) :
    (cdist u v % 2 = (Q.length + 1) % 2 → Q.length + 1 ≤ cdist u v) ∧
    (cdist v u % 2 = (Q.length + 1) % 2 → Q.length + 1 ≤ cdist v u) := by
  have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
  have hfwd : cdist u v % 2 = (Q.length + 1) % 2 → Q.length + 1 ≤ cdist u v := by
    intro hpar
    have hcyc := c_path_cycle hℓ hC hQ hQS hQdisj hQne huv hu hv
    have hlt : cdist u v < ℓ := cdist_lt (by omega) u v
    have hle := hmax _ (by omega) (by omega) hcyc
    omega
  have hbwd : cdist v u % 2 = (Q.length + 1) % 2 → Q.length + 1 ≤ cdist v u := by
    intro hpar
    have hQrev_ne : Q.reverse ≠ [] := by simpa using hQne
    have hcyc := c_path_cycle hℓ hC (isSimplePath_reverse hQ)
      (fun z hz => hQS z (List.mem_reverse.mp hz))
      (fun z hz => hQdisj z (List.mem_reverse.mp hz))
      hQrev_ne huv.symm
      (by rw [List.head_reverse]; exact hv.symm)
      (by rw [List.getLast_reverse]; exact hu.symm)
    rw [List.length_reverse] at hcyc
    have hlt : cdist v u < ℓ := cdist_lt (by omega) v u
    have hle := hmax _ (by omega) (by omega) hcyc
    omega
  exact ⟨hfwd, hbwd⟩

/-- **Rule 1:** Any `C`-path `Q` of edge-length `r = Q.length - 1` between distinct `C u, C v`
    satisfies `r ≤ ℓ - 3` (and `r ≤ ℓ - 4` if `r` is odd). -/
theorem rule1_bound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1)
    (hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {Q : List V} (hQ : IsSimplePath G Q)
    (hQS : ∀ z ∈ Q, z ∈ S) (hQdisj : ∀ z ∈ Q, z ∉ verts C)
    (hQne : Q ≠ [])
    {u v : Fin ℓ} (huv : u ≠ v)
    (hu : G.Adj (C u) (Q.head hQne))
    (hv : G.Adj (Q.getLast hQne) (C v)) :
    Q.length - 1 + 3 ≤ ℓ ∧ ((Q.length - 1) % 2 = 1 → Q.length - 1 + 4 ≤ ℓ) := by
  have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
  obtain ⟨h1, h2⟩ := c_path_arc_bound hℓ hodd hmax hC hQ hQS hQdisj hQne huv hu hv
  have hsum : cdist u v + cdist v u = ℓ := cdist_symm_eq huv
  have hp1 : 0 < cdist u v := cdist_pos_of_ne huv
  have hp2 : 0 < cdist v u := cdist_pos_of_ne huv.symm
  by_cases hp : cdist u v % 2 = (Q.length + 1) % 2
  · have hle := h1 hp
    constructor <;> omega
  · have hp' : cdist v u % 2 = (Q.length + 1) % 2 := by omega
    have hle := h2 hp'
    constructor <;> omega

/-- **Rule 2:** Two opposite-parity `C`-paths `Q₁, Q₂` between distinct `C u, C v`
    satisfy `(Q₁.length - 1) + (Q₂.length - 1) + 4 ≤ ℓ`. -/
theorem rule2_bound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1)
    (hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {Q₁ Q₂ : List V} (hQ₁ : IsSimplePath G Q₁) (hQ₂ : IsSimplePath G Q₂)
    (hQ₁S : ∀ z ∈ Q₁, z ∈ S) (hQ₂S : ∀ z ∈ Q₂, z ∈ S)
    (hQ₁d : ∀ z ∈ Q₁, z ∉ verts C) (hQ₂d : ∀ z ∈ Q₂, z ∉ verts C)
    (hQ₁ne : Q₁ ≠ []) (hQ₂ne : Q₂ ≠ [])
    {u v : Fin ℓ} (huv : u ≠ v)
    (hu₁ : G.Adj (C u) (Q₁.head hQ₁ne)) (hv₁ : G.Adj (Q₁.getLast hQ₁ne) (C v))
    (hu₂ : G.Adj (C u) (Q₂.head hQ₂ne)) (hv₂ : G.Adj (Q₂.getLast hQ₂ne) (C v))
    (hpar : (Q₁.length - 1) % 2 ≠ (Q₂.length - 1) % 2) :
    (Q₁.length - 1) + (Q₂.length - 1) + 4 ≤ ℓ := by
  have h1pos : 0 < Q₁.length := List.length_pos_iff.mpr hQ₁ne
  have h2pos : 0 < Q₂.length := List.length_pos_iff.mpr hQ₂ne
  obtain ⟨ha1, hb1⟩ := c_path_arc_bound hℓ hodd hmax hC hQ₁ hQ₁S hQ₁d hQ₁ne huv hu₁ hv₁
  obtain ⟨ha2, hb2⟩ := c_path_arc_bound hℓ hodd hmax hC hQ₂ hQ₂S hQ₂d hQ₂ne huv hu₂ hv₂
  have hsum : cdist u v + cdist v u = ℓ := cdist_symm_eq huv
  by_cases hp : cdist u v % 2 = (Q₁.length + 1) % 2
  · have h1 := ha1 hp
    have h2 := hb2 (by omega)
    omega
  · have h1 := hb1 (by omega)
    have h2 := ha2 (by omega)
    omega

/-- Step-2 bijection `j ↦ (2 * j) % ℓ` on `Fin ℓ` for odd `ℓ`. -/
lemma dbl_bijective {ℓ : ℕ} (hℓ : 0 < ℓ) (hodd : ℓ % 2 = 1) :
    Function.Bijective (fun j : Fin ℓ => (⟨(2 * j.val) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ)) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp at hv
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  have hmod : ∀ x < ℓ, (2 * x) % ℓ = if 2 * x < ℓ then 2 * x else 2 * x - ℓ := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod a.val ha, hmod b.val hb] at hv
  split_ifs at hv <;> omega

/-- **Rule 3:** For a simple path `Q` in `S \ V(C)` (`Q.length ≥ 2`) between `x = Q.head` and
    `y = Q.getLast` with `A = N_C(x)`, `B = N_C(y)` nonempty and `|A ∪ B| ≥ 2`:
    - If `r = Q.length - 1` is odd: `|A| + |B| + r ≤ ℓ`.
    - If `r = Q.length - 1` is even: `|A| + |B| + r ≤ ℓ + 1`. -/
theorem rule3_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1)
    (hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {Q : List V} (hQ : IsSimplePath G Q)
    (hQS : ∀ z ∈ Q, z ∈ S) (hQdisj : ∀ z ∈ Q, z ∉ verts C)
    (hQ2 : 2 ≤ Q.length) :
    let hQne : Q ≠ [] := by intro h; rw [h] at hQ2; simp at hQ2
    let A := Finset.univ.filter (fun i : Fin ℓ => G.Adj (C i) (Q.head hQne))
    let B := Finset.univ.filter (fun i : Fin ℓ => G.Adj (Q.getLast hQne) (C i))
    A.Nonempty → B.Nonempty → 2 ≤ (A ∪ B).card →
    A.card + B.card + (Q.length - 1) ≤ ℓ + 1 ∧
    ((Q.length - 1) % 2 = 1 → A.card + B.card + (Q.length - 1) ≤ ℓ) := by
  intro hQne A B hA hB hAB2
  have hℓ0 : 0 < ℓ := by omega
  -- First note there exist `u0 ∈ A, v0 ∈ B` with `u0 ≠ v0`, so by Rule 1, `Q.length - 1 + 3 ≤ ℓ`.
  have hpair : ∃ u0 ∈ A, ∃ v0 ∈ B, u0 ≠ v0 := by
    obtain ⟨u0, hu0⟩ := hA; obtain ⟨v0, hv0⟩ := hB
    by_cases hne : u0 ≠ v0
    · exact ⟨u0, hu0, v0, hv0, hne⟩
    · push Not at hne; subst hne
      have hex : ((A ∪ B).erase u0).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_union_left B hu0)]; omega)
      obtain ⟨w, hw⟩ := hex
      obtain ⟨hwne, hwU⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_union.mp hwU with hwA | hwB
      · exact ⟨w, hwA, u0, hv0, hwne⟩
      · exact ⟨u0, hu0, w, hwB, hwne.symm⟩
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := hpair
  have hr_le : Q.length - 1 + 3 ≤ ℓ :=
    (rule1_bound hℓ hodd hmax hC hQ hQS hQdisj hQne huv0
      (Finset.mem_filter.mp hu0).2 (Finset.mem_filter.mp hv0).2).1
  let dbl : Fin ℓ → Fin ℓ := fun j => ⟨(2 * j.val) % ℓ, Nat.mod_lt _ hℓ0⟩
  have hdbl_bij := dbl_bijective hℓ0 hodd
  let r := Q.length - 1
  by_cases hrodd : r % 2 = 1
  · -- Odd `r = 2 * s + 1`!
    let s := r / 2
    have hr_eq : r = 2 * s + 1 := by omega
    let dbl1 : Fin ℓ → Fin ℓ := fun j => OddMid.step (dbl j)
    have hdbl1_bij : Function.Bijective dbl1 := by
      have hst_bij : Function.Bijective (OddMid.step : Fin ℓ → Fin ℓ) := by
        rw [← Finite.injective_iff_bijective]
        intro a b hab
        have h1 : shift hℓ0 a 1 = shift hℓ0 b 1 := hab
        have h2 := congrArg (fun x => shift hℓ0 x (ℓ - 1)) h1
        rw [shift_add, shift_add, show 1 + (ℓ - 1) = ℓ by omega,
            ← shift_mod, Nat.mod_self, shift_zero, ← shift_mod, Nat.mod_self, shift_zero] at h2
        exact h2
      exact hst_bij.comp hdbl_bij
    let X := Finset.univ.filter (fun j : Fin ℓ => dbl j ∈ A)
    let Y := Finset.univ.filter (fun j : Fin ℓ => dbl1 j ∈ B)
    have hXcard : X.card = A.card := by
      refine Finset.card_bij (fun j _ => dbl j)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => hdbl_bij.1 h) ?_
      intro a ha; obtain ⟨j, rfl⟩ := hdbl_bij.2 a
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    have hYcard : Y.card = B.card := by
      refine Finset.card_bij (fun j _ => dbl1 j)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => hdbl1_bij.1 h) ?_
      intro b hb; obtain ⟨j, rfl⟩ := hdbl1_bij.2 b
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    have hXY_gap : ∀ x ∈ X, ∀ y ∈ Y, s + 1 ≤ cdist x y := by
      intro x hx y hy
      by_contra hlt
      let d := cdist x y
      have hd_le : d ≤ s := by omega
      have hy_eq : shift hℓ0 x d = y := cyclic_dist_shift hℓ0 x y
      have hv_eq : shift hℓ0 (dbl x) (2 * d + 1) = dbl1 y := by
        apply Fin.ext
        have hyval : y.val = (x.val + d) % ℓ := congrArg Fin.val hy_eq.symm
        change ((2 * x.val) % ℓ + (2 * d + 1)) % ℓ = ((2 * y.val) % ℓ + 1) % ℓ
        rw [hyval, Nat.mod_add_mod, Nat.mod_add_mod]
        have hmul : (2 * ((x.val + d) % ℓ) + 1) % ℓ = (2 * (x.val + d) + 1) % ℓ := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hmul]; congr 1; omega
      have hcd : cdist (dbl x) (dbl1 y) = 2 * d + 1 := by
        rw [← hv_eq]; exact cdist_shift_eq hℓ0 (dbl x) (by omega)
      have hne_uv : dbl x ≠ dbl1 y := fun h => by
        have := (cyclic_dist_eq_zero_iff (dbl x) (dbl1 y)).mpr h
        change cdist (dbl x) (dbl1 y) = 0 at this; omega
      have hbd := (c_path_arc_bound hℓ hodd hmax hC hQ hQS hQdisj hQne hne_uv
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2).1 (by omega)
      omega
    have hYX_gap : ∀ y ∈ Y, ∀ x ∈ X, s + 2 ≤ cdist y x := by
      intro y hy x hx
      by_contra hlt
      let d := cdist y x
      have hd_pos : 0 < d := by
        by_contra h0
        have hcd0 : cdist y x = 0 := by change d = 0; omega
        have heq : y = x := (cyclic_dist_eq_zero_iff y x).mp hcd0
        subst heq
        have h1 := hXY_gap y hx y hy
        have h2 : cdist y y = 0 := (cyclic_dist_eq_zero_iff y y).mpr rfl
        omega
      have hd_le : d ≤ s + 1 := by omega
      have hx_eq : shift hℓ0 y d = x := cyclic_dist_shift hℓ0 y x
      have hu_eq : shift hℓ0 (dbl1 y) (2 * d - 1) = dbl x := by
        apply Fin.ext
        have hxval : x.val = (y.val + d) % ℓ := congrArg Fin.val hx_eq.symm
        change (((2 * y.val) % ℓ + 1) % ℓ + (2 * d - 1)) % ℓ = (2 * x.val) % ℓ
        rw [hxval, Nat.mod_add_mod, Nat.add_assoc, show 1 + (2 * d - 1) = 2 * d by omega,
            Nat.mod_add_mod]
        have hmul : (2 * ((y.val + d) % ℓ)) % ℓ = (2 * (y.val + d)) % ℓ := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hmul]; congr 1; omega
      have hcd : cdist (dbl1 y) (dbl x) = 2 * d - 1 := by
        rw [← hu_eq]; exact cdist_shift_eq hℓ0 (dbl1 y) (by omega)
      have hne_uv : dbl x ≠ dbl1 y := fun h => by
        have := (cyclic_dist_eq_zero_iff (dbl1 y) (dbl x)).mpr h.symm
        change cdist (dbl1 y) (dbl x) = 0 at this; omega
      have hbd := (c_path_arc_bound hℓ hodd hmax hC hQ hQS hQdisj hQne hne_uv
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2).2 (by omega)
      omega
    have hdisjXY : Disjoint X Y := by
      rw [Finset.disjoint_left]; intro x hx hy
      have h1 := hXY_gap x hx x hy
      have h2 : cdist x x = 0 := (cyclic_dist_eq_zero_iff x x).mpr rfl
      omega
    have hbd := cyclic_disj_gap_bound
      (Finset.card_pos.mp (by rw [hXcard]; exact Finset.card_pos.mpr hA))
      (Finset.card_pos.mp (by rw [hYcard]; exact Finset.card_pos.mpr hB))
      hdisjXY hXY_gap hYX_gap
    rw [hXcard, hYcard] at hbd
    exact ⟨by omega, fun _ => by omega⟩
  · -- Even `r = 2 * s ≥ 2`!
    let s := r / 2
    have hs1 : 1 ≤ s := by omega
    have hr_eq : r = 2 * s := by omega
    let X := Finset.univ.filter (fun j : Fin ℓ => dbl j ∈ A)
    let Y := Finset.univ.filter (fun j : Fin ℓ => dbl j ∈ B)
    have hXcard : X.card = A.card := by
      refine Finset.card_bij (fun j _ => dbl j)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => hdbl_bij.1 h) ?_
      intro a ha; obtain ⟨j, rfl⟩ := hdbl_bij.2 a
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    have hYcard : Y.card = B.card := by
      refine Finset.card_bij (fun j _ => dbl j)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => hdbl_bij.1 h) ?_
      intro b hb; obtain ⟨j, rfl⟩ := hdbl_bij.2 b
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    have hUcard : (X ∪ Y).card = (A ∪ B).card := by
      refine Finset.card_bij (fun j _ => dbl j) ?_ (fun j1 _ j2 _ h => hdbl_bij.1 h) ?_
      · intro j hj
        rcases Finset.mem_union.mp hj with hx | hy
        · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hy).2
      · intro u hu; obtain ⟨j, rfl⟩ := hdbl_bij.2 u
        rcases Finset.mem_union.mp hu with ha | hb
        · exact ⟨j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩), rfl⟩
        · exact ⟨j, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩), rfl⟩
    have hgap : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → s + 1 ≤ cdist x y ∧ s + 1 ≤ cdist y x := by
      intro x hx y hy hxy
      have hne_uv : dbl x ≠ dbl y := fun h => hxy (hdbl_bij.1 h)
      obtain ⟨hbd1, hbd2⟩ := c_path_arc_bound hℓ hodd hmax hC hQ hQS hQdisj hQne hne_uv
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
      have hshift_dbl : ∀ a b : Fin ℓ, a ≠ b → cdist a b ≤ s →
          cdist (dbl a) (dbl b) = 2 * cdist a b := by
        intro a b hab hle
        have hEq : shift hℓ0 (dbl a) (2 * cdist a b) = dbl b := by
          apply Fin.ext
          have hbval : b.val = (a.val + cdist a b) % ℓ :=
            congrArg Fin.val (cyclic_dist_shift hℓ0 a b).symm
          change ((2 * a.val) % ℓ + 2 * cdist a b) % ℓ = (2 * b.val) % ℓ
          rw [hbval, Nat.mod_add_mod]
          have hmul : (2 * ((a.val + cdist a b) % ℓ)) % ℓ = (2 * (a.val + cdist a b)) % ℓ := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [hmul]; congr 1; omega
        rw [← hEq]; exact cdist_shift_eq hℓ0 (dbl a) (by omega)
      constructor
      · by_contra hlt
        have h1 := hshift_dbl x y hxy (by omega)
        have h2 := hbd1 (by omega)
        omega
      · by_contra hlt
        have h1 := hshift_dbl y x hxy.symm (by omega)
        have h2 := hbd2 (by omega)
        omega
    have hbd := cyclic_symm_gap_bound hℓ hodd hs1
      (Finset.card_pos.mp (by rw [hXcard]; exact Finset.card_pos.mpr hA))
      (Finset.card_pos.mp (by rw [hYcard]; exact Finset.card_pos.mpr hB))
      (by rw [hUcard]; exact hAB2) hgap
    rw [hXcard, hYcard] at hbd
    exact ⟨by omega, fun h => (hrodd h).elim⟩

/-- **Rule 4:** If `x, y ∈ S \ V(C)` are joined by two simple paths `Q₁, Q₂` in `S \ V(C)` of
    consecutive edge-lengths `p` and `p - 1` (`p ≥ 2`), and `A = N_C(x), B = N_C(y)` are nonempty
    with `|A ∪ B| ≥ 2`, then `|A| + |B| + 2 * p ≤ ℓ + 1`. -/
theorem rule4_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {ℓ p : ℕ} (hℓ : 3 ≤ ℓ) (hodd : ℓ % 2 = 1) (hp : 2 ≤ p)
    (hmax : ∀ m, 3 ≤ m → m % 2 = 1 → HasC G S m → m ≤ ℓ)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    {x y : V} {Q₁ Q₂ : List V}
    (hQ₁ : IsSimplePath G Q₁) (hQ₂ : IsSimplePath G Q₂)
    (hQ₁S : ∀ z ∈ Q₁, z ∈ S) (hQ₂S : ∀ z ∈ Q₂, z ∈ S)
    (hQ₁d : ∀ z ∈ Q₁, z ∉ verts C) (hQ₂d : ∀ z ∈ Q₂, z ∉ verts C)
    (hQ₁ne : Q₁ ≠ []) (hQ₂ne : Q₂ ≠ [])
    (hQ₁hd : Q₁.head hQ₁ne = x) (hQ₁tl : Q₁.getLast hQ₁ne = y)
    (hQ₂hd : Q₂.head hQ₂ne = x) (hQ₂tl : Q₂.getLast hQ₂ne = y)
    (hL1 : Q₁.length - 1 = p) (hL2 : Q₂.length - 1 = p - 1) :
    let A := Finset.univ.filter (fun i : Fin ℓ => G.Adj (C i) x)
    let B := Finset.univ.filter (fun i : Fin ℓ => G.Adj y (C i))
    A.Nonempty → B.Nonempty → 2 ≤ (A ∪ B).card →
    A.card + B.card + 2 * p ≤ ℓ + 1 := by
  intro A B hA hB hAB2
  apply cyclic_symm_gap_bound hℓ hodd (by omega : 1 ≤ p) hA hB hAB2
  intro u hu v hv huv
  have hux : G.Adj (C u) x := (Finset.mem_filter.mp hu).2
  have hvy : G.Adj y (C v) := (Finset.mem_filter.mp hv).2
  have h1pos : 0 < Q₁.length := List.length_pos_iff.mpr hQ₁ne
  have h2pos : 0 < Q₂.length := List.length_pos_iff.mpr hQ₂ne
  obtain ⟨ha1, hb1⟩ := c_path_arc_bound hℓ hodd hmax hC hQ₁ hQ₁S hQ₁d hQ₁ne huv
    (hQ₁hd.symm ▸ hux) (hQ₁tl.symm ▸ hvy)
  obtain ⟨ha2, hb2⟩ := c_path_arc_bound hℓ hodd hmax hC hQ₂ hQ₂S hQ₂d hQ₂ne huv
    (hQ₂hd.symm ▸ hux) (hQ₂tl.symm ▸ hvy)
  have hsum : cdist u v + cdist v u = ℓ := cdist_symm_eq huv
  by_cases hpar : cdist u v % 2 = (Q₁.length + 1) % 2
  · have h1 := ha1 hpar
    have h2 := hb2 (by omega)
    omega
  · have h1 := hb1 (by omega)
    have h2 := ha2 (by omega)
    omega

/-! ## 4. Independent Complement Kill (`r = 0` Case) -/

/-- If `S \ V(C)` is an independent set, `|S| ≥ 2d + 1`, `ℓ ≤ 2d - 3`, `d ≥ 3`, and every vertex in `S`
    has degree `≥ d` in `S`, then `G[S]` contains an odd cycle of length `ℓ + 2`. -/
theorem independent_complement_kill {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {d ℓ : ℕ}
    (hd3 : 3 ≤ d) (hcard : 2 * d + 1 ≤ S.card)
    (hℓ3 : 3 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * d - 3)
    (hdeg : ∀ x ∈ S, d ≤ deg G S x)
    {C : Fin ℓ → V} (hC : Cyc G S C)
    (hind : Ind G (S \ verts C)) :
    HasC G S (ℓ + 2) := by
  have hℓ0 : 0 < ℓ := by omega
  have hVsub : verts C ⊆ S := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hC.mem i
  have hVcard : (verts C).card = ℓ := by
    unfold verts; rw [Finset.card_image_of_injective _ hC.inj, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : 4 ≤ (S \ verts C).card := by
    rw [Finset.card_sdiff_of_subset hVsub, hVcard]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ verts C).card)
  obtain ⟨y, hy_e⟩ := Finset.card_pos.mp (show 0 < ((S \ verts C).erase x).card by
    rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy_e
  -- For any `z ∈ S \ V(C)`, `E(z) = {i | z ~ C i ∧ z ~ C (step i)}` has size `≥ 3`.
  have hE_ge : ∀ z ∈ S \ verts C,
      3 ≤ (Finset.univ.filter (fun i : Fin ℓ => G.Adj z (C i) ∧ G.Adj z (C (OddMid.step i)))).card := by
    intro z hz
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    let Az := Finset.univ.filter (fun i : Fin ℓ => G.Adj z (C i))
    let Bz := Finset.univ.filter (fun i : Fin ℓ => G.Adj z (C (OddMid.step i)))
    have hAz_ge : d ≤ Az.card := by
      have hd_eq : deg G S z = deg G (verts C) z := by
        have hs := deg_union G (Finset.disjoint_sdiff : Disjoint (verts C) (S \ verts C)) z
        rw [Finset.union_sdiff_of_subset hVsub] at hs
        have h0 : deg G (S \ verts C) z = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun w hw hadj => hind z hz w hw hadj)
        omega
      have hAz_eq : deg G (verts C) z = Az.card := deg_image G C hC.inj Finset.univ z
      have := hdeg z hzS; omega
    have hBz_eq : Bz.card = Az.card := by
      have hst_bij : Function.Bijective (OddMid.step : Fin ℓ → Fin ℓ) := by
        rw [← Finite.injective_iff_bijective]
        intro a b hab
        have h1 : shift hℓ0 a 1 = shift hℓ0 b 1 := hab
        have h2 := congrArg (fun k => shift hℓ0 k (ℓ - 1)) h1
        rw [shift_add, shift_add, show 1 + (ℓ - 1) = ℓ by omega,
            ← shift_mod, Nat.mod_self, shift_zero, ← shift_mod, Nat.mod_self, shift_zero] at h2
        exact h2
      refine Finset.card_bij (fun i _ => OddMid.step i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i1 _ i2 _ h => hst_bij.1 h) ?_
      intro a ha; obtain ⟨i, rfl⟩ := hst_bij.2 a
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
    have hUle : (Az ∪ Bz).card ≤ ℓ := by
      simpa using Finset.card_le_card (Finset.subset_univ (Az ∪ Bz))
    have hIE := Finset.card_union_add_card_inter Az Bz
    have hinter : Az ∩ Bz = Finset.univ.filter (fun i : Fin ℓ =>
        G.Adj z (C i) ∧ G.Adj z (C (OddMid.step i))) := by
      ext i; simp [Az, Bz]
    rw [hinter] at hIE; omega
  let Ex := Finset.univ.filter (fun i : Fin ℓ => G.Adj x (C i) ∧ G.Adj x (C (OddMid.step i)))
  let Ey := Finset.univ.filter (fun i : Fin ℓ => G.Adj y (C i) ∧ G.Adj y (C (OddMid.step i)))
  have hEx3 : 3 ≤ Ex.card := hE_ge x hx
  have hEy3 : 3 ≤ Ey.card := hE_ge y hy
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < Ex.card)
  obtain ⟨j0, hj0_e⟩ := Finset.card_pos.mp (show 0 < (Ey.erase i0).card by
    by_cases hmem : i0 ∈ Ey
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega)
  obtain ⟨hj0_ne, hj0⟩ := Finset.mem_erase.mp hj0_e
  -- Rotate `C` so that `i0` becomes `0`, and `j0` becomes `m = cdist i0 j0` (`1 ≤ m < ℓ`).
  let C1 : Fin ℓ → V := fun k => C (shift hℓ0 i0 k.val)
  have hC1_inj : Function.Injective C1 := fun a b hab =>
    Fin.ext (shift_inj_of_lt hℓ0 i0 a.isLt b.isLt (hC.inj hab))
  have hC1_mem : ∀ k : Fin ℓ, C1 k ∈ S := fun k => hC.mem _
  have hC1_adj : ∀ k : Fin ℓ, G.Adj (C1 k) (C1 (OddMid.step k)) := by
    intro k
    have hsh : shift hℓ0 i0 (OddMid.step k).val = OddMid.step (shift hℓ0 i0 k.val) := by
      apply Fin.ext; change (i0.val + (k.val + 1) % ℓ) % ℓ = ((i0.val + k.val) % ℓ + 1) % ℓ
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    dsimp only [C1]; rw [hsh]; exact hC.adj _
  have hx_not_C1 : ∀ k : Fin ℓ, C1 k ≠ x := fun k h =>
    (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
  have hy_not_C1 : ∀ k : Fin ℓ, C1 k ≠ y := fun k h =>
    (Finset.mem_sdiff.mp hy).2 (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
  let m := cdist i0 j0
  have hm_pos : 1 ≤ m := cdist_pos_of_ne hj0_ne.symm
  have hm_lt : m < ℓ := cdist_lt hℓ0 i0 j0
  have hx0_adj : G.Adj x (C1 ⟨0, hℓ0⟩) := by
    simpa [C1, shift_zero] using (Finset.mem_filter.mp hi0).2.1
  have hx1_adj : G.Adj x (C1 ⟨1, by omega⟩) := by
    change G.Adj x (C (OddMid.step i0))
    exact (Finset.mem_filter.mp hi0).2.2
  have hym_adj : G.Adj y (C1 ⟨m, hm_lt⟩) := by
    have hsh : shift hℓ0 i0 m = j0 := cyclic_dist_shift hℓ0 i0 j0
    simpa [C1, hsh] using (Finset.mem_filter.mp hj0).2.1
  have hym1_adj : G.Adj y (C1 (OddMid.step ⟨m, hm_lt⟩)) := by
    have hsh : shift hℓ0 i0 (OddMid.step ⟨m, hm_lt⟩).val = OddMid.step j0 := by
      have h1 : shift hℓ0 i0 (OddMid.step ⟨m, hm_lt⟩).val = OddMid.step (shift hℓ0 i0 m) := by
        apply Fin.ext; change (i0.val + (m + 1) % ℓ) % ℓ = ((i0.val + m) % ℓ + 1) % ℓ
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [h1]; congr 1; exact cyclic_dist_shift hℓ0 i0 j0
    simpa [C1, hsh] using (Finset.mem_filter.mp hj0).2.2
  -- Insert `x` at index `1` and `y` at index `m + 2` in `Fin (ℓ + 2)`!
  let f : Fin (ℓ + 2) → V := fun t =>
    if h0 : t.val = 0 then C1 ⟨0, hℓ0⟩
    else if h1 : t.val = 1 then x
    else if h2 : t.val ≤ m + 1 then C1 ⟨t.val - 1, by omega⟩
    else if h3 : t.val = m + 2 then y
    else C1 ⟨t.val - 2, by omega⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · -- Injectivity of `f`
    intro a b hab
    apply Fin.ext
    dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3
    all_goals first
      | omega
      | exact (hx_not_C1 _ hab).elim
      | exact (hx_not_C1 _ hab.symm).elim
      | exact (hy_not_C1 _ hab).elim
      | exact (hy_not_C1 _ hab.symm).elim
      | exact (hyx hab.symm).elim
      | exact (hyx hab).elim
      | (have := congrArg Fin.val (hC1_inj hab); dsimp at this; omega)
  · -- Membership in `S`
    intro t; dsimp only [f]
    split_ifs
    · exact hC1_mem _
    · exact (Finset.mem_sdiff.mp hx).1
    · exact hC1_mem _
    · exact (Finset.mem_sdiff.mp hy).1
    · exact hC1_mem _
  · -- Adjacency `f t ~ f (step t)`
    intro t
    have ht_lt : t.val < ℓ + 2 := t.isLt
    by_cases h0 : t.val = 0
    · have hst : (OddMid.step t).val = 1 := by
        change (t.val + 1) % (ℓ + 2) = 1; rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [f, h0, hst, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
      exact hx0_adj.symm
    · by_cases h1 : t.val = 1
      · have hst : (OddMid.step t).val = 2 := by
          change (t.val + 1) % (ℓ + 2) = 2; rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, h1, hst, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≤ m + 1 by omega]
        exact hx1_adj
      · by_cases h2 : t.val < m + 1
        · have hst : (OddMid.step t).val = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [f, dif_neg h0, dif_neg h1, dif_pos (by omega : t.val ≤ m + 1), hst,
            dif_neg (by omega : t.val + 1 ≠ 0), dif_neg (by omega : t.val + 1 ≠ 1),
            dif_pos (by omega : t.val + 1 ≤ m + 1)]
          have hstC : OddMid.step (⟨t.val - 1, by omega⟩ : Fin ℓ) = ⟨t.val + 1 - 1, by omega⟩ := by
            apply Fin.ext; change (t.val - 1 + 1) % ℓ = t.val + 1 - 1
            rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt (by omega)]; omega
          rw [← hstC]; exact hC1_adj _
        · by_cases h3 : t.val = m + 1
          · have hst : (OddMid.step t).val = m + 2 := by
              change (t.val + 1) % (ℓ + 2) = m + 2; rw [h3]; exact Nat.mod_eq_of_lt (by omega)
            simp only [f, h3, hst, dif_neg (by omega : m + 1 ≠ 0), dif_neg (by omega : m + 1 ≠ 1),
              dif_pos (le_refl (m + 1)), dif_neg (by omega : m + 2 ≠ 0), dif_neg (by omega : m + 2 ≠ 1),
              dif_neg (by omega : ¬ m + 2 ≤ m + 1), ↓reduceDIte]
            have hm_eq : (⟨m + 1 - 1, by omega⟩ : Fin ℓ) = ⟨m, hm_lt⟩ := by apply Fin.ext; dsimp
            rw [hm_eq]; exact hym_adj.symm
          · by_cases h4 : t.val = m + 2
            · by_cases hm_last : m + 1 = ℓ
              · have hst : (OddMid.step t).val = 0 := by
                  change (t.val + 1) % (ℓ + 2) = 0
                  rw [show t.val + 1 = ℓ + 2 by omega, Nat.mod_self]
                simp only [f, h4, hst, dif_neg (by omega : m + 2 ≠ 0), dif_neg (by omega : m + 2 ≠ 1),
                  dif_neg (by omega : ¬ m + 2 ≤ m + 1), ↓reduceDIte]
                have hst_m : OddMid.step (⟨m, hm_lt⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := by
                  apply Fin.ext; change (m + 1) % ℓ = 0; rw [hm_last, Nat.mod_self]
                rw [← hst_m]; exact hym1_adj
              · have hst : (OddMid.step t).val = m + 3 := by
                  change (t.val + 1) % (ℓ + 2) = m + 3; rw [h4]; exact Nat.mod_eq_of_lt (by omega)
                simp only [f, h4, hst, dif_neg (by omega : m + 2 ≠ 0), dif_neg (by omega : m + 2 ≠ 1),
                  dif_neg (by omega : ¬ m + 2 ≤ m + 1), ↓reduceDIte,
                  dif_neg (by omega : m + 3 ≠ 0), dif_neg (by omega : m + 3 ≠ 1),
                  dif_neg (by omega : ¬ m + 3 ≤ m + 1), dif_neg (by omega : m + 3 ≠ m + 2)]
                have hst_m : OddMid.step (⟨m, hm_lt⟩ : Fin ℓ) = ⟨m + 3 - 2, by omega⟩ := by
                  apply Fin.ext; change (m + 1) % ℓ = m + 3 - 2
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hst_m]; exact hym1_adj
            · by_cases h5 : t.val + 1 < ℓ + 2
              · have hst : (OddMid.step t).val = t.val + 1 := Nat.mod_eq_of_lt h5
                simp only [f, dif_neg h0, dif_neg h1, dif_neg (by omega : ¬ t.val ≤ m + 1),
                  dif_neg h4, hst, dif_neg (by omega : t.val + 1 ≠ 0),
                  dif_neg (by omega : t.val + 1 ≠ 1),
                  dif_neg (by omega : ¬ t.val + 1 ≤ m + 1),
                  dif_neg (by omega : t.val + 1 ≠ m + 2)]
                have hstC : OddMid.step (⟨t.val - 2, by omega⟩ : Fin ℓ) = ⟨t.val + 1 - 2, by omega⟩ := by
                  apply Fin.ext; change (t.val - 2 + 1) % ℓ = t.val + 1 - 2
                  rw [show t.val - 2 + 1 = t.val - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hstC]; exact hC1_adj _
              · have hst : (OddMid.step t).val = 0 := by
                  change (t.val + 1) % (ℓ + 2) = 0
                  rw [show t.val + 1 = ℓ + 2 by omega, Nat.mod_self]
                simp only [f, dif_neg h0, dif_neg h1, dif_neg (by omega : ¬ t.val ≤ m + 1),
                  dif_neg h4, hst, ↓reduceDIte]
                have hstC : OddMid.step (⟨t.val - 2, by omega⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := by
                  apply Fin.ext; change (t.val - 2 + 1) % ℓ = 0
                  rw [show t.val - 2 + 1 = ℓ by omega, Nat.mod_self]
                rw [← hstC]; exact hC1_adj _

#print axioms exists_odd_cycle_of_not_bip
#print axioms cyclic_disj_gap_bound
#print axioms cyclic_symm_gap_bound
#print axioms rule1_bound
#print axioms rule2_bound
#print axioms rule3_bound
#print axioms rule4_bound
#print axioms independent_complement_kill

end OddMidVoss
