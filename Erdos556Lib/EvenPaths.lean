module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Separation of an induced graph and list operations for paths and cycles. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

lemma reach_cut {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (sz : 3 ≤ Fintype.card W)
    (h : ¬ IsTwoConnected H) :
    ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
      ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
  classical
  have aux (P : W → Prop) (u v z : W) (hu : P u) (uz : u ≠ z) (hz : ∀ w, w ≠ z → P w)
      (hv : v ≠ z) (hn : ¬ ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u) :
      ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
        ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
    let T := univ.filter fun w => ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = w ∧ L.getLast e = u
    refine ⟨T,z,u,v,mem_filter.mpr ⟨mem_univ _,[u],by simp [IsSimplePath,hu]⟩,uz,
      fun h => hn (mem_filter.mp h).2,hv,fun a ha b ab => ?_⟩
    by_cases bz : b = z
    · exact .inr bz
    left
    obtain ⟨L,⟨nd,ad⟩,pm,e,ah,ul⟩ := (mem_filter.mp ha).2
    have tail (l : List W) (ne : l ≠ []) (sub : l <:+ L) (hd : l.head ne = b) : b ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,l,⟨nd.sublist sub.sublist,?_
        ⟩,fun x hx => pm x (sub.subset hx),ne,hd,?_⟩
      · exact ad.suffix sub
      · obtain ⟨w,rfl⟩ := sub
        simpa [List.getLast_append, ne] using ul
    by_cases bl : b ∈ L
    · obtain ⟨l,r,eq⟩ := List.append_of_mem bl
      exact tail (b::r) (by simp) ⟨l,eq.symm⟩ rfl
    refine mem_filter.mpr ⟨mem_univ _,b::L,⟨List.nodup_cons.mpr ⟨bl,nd⟩,?_⟩,?_,
      by simp,rfl,?_⟩
    · cases L with
      | nil => contradiction
      | cons x xs =>
        change x = a at ah
        exact List.isChain_cons_cons.mpr ⟨ah.symm ▸ ab.symm,ad⟩
    · simpa [hz _ bz] using pm
    · simpa [List.getLast_cons e] using ul
  by_cases hc : IsConnectedG H
  · have he : ∃ z v u, v ≠ z ∧ u ≠ z ∧ ¬ ∃ L : List W, IsSimplePath H L ∧ z ∉ L ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u := by
      by_contra! hh; exact h ⟨hc,hh⟩
    obtain ⟨z,v,u,hv,hu,hn⟩ := he
    apply aux (· ≠ z) u v z hu hu (fun _ h => h) hv
    rintro ⟨l,p,m,a⟩; exact hn ⟨l,p,fun hz => m _ hz rfl,a⟩
  · unfold IsConnectedG at hc
    obtain ⟨v,hv⟩ := not_forall.mp hc
    obtain ⟨u,hu⟩ := not_forall.mp hv
    have vu : v ≠ u := by
      rintro rfl; exact hu ⟨[v],by simp [IsSimplePath]⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ \ ({v,u} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair vu]; omega)
    simp at hz
    apply aux (fun _ => True) u v z trivial (Ne.symm hz.2) (fun _ _ => trivial) (Ne.symm hz.1)
    rintro ⟨l,p,_,a⟩; exact hu ⟨l,p,a⟩

variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

abbrev TwoOn (G : SimpleGraph V) (S : Finset V) := IsTwoConnected (G.comap (@Subtype.val V (· ∈ S)))

/-- A separator produces two smaller induced subgraphs overlapping in exactly one
vertex. This includes the disconnected case by the same reachability argument.
The counting argument adapts the cut split of SparseBranchB_Core. -/
theorem separate (hn : 3 ≤ S.card) (nc : ¬ TwoOn G S) :
    ∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card = S.card + 1 ∧ edges G S = edges G A + edges G B := by
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨R,z,u,v,hu,uz,hv,vz,sep⟩ := reach_cut H (by rw [Fintype.card_coe]; omega) nc
  let T := (R.erase z).image Subtype.val
  let A := insert z.val T
  let B := S \ T
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => i.prop
  have za : z.val ∈ S := z.prop
  have zt : z.val ∉ T := by simp [T]
  have zb : z.val ∈ B := mem_sdiff.mpr ⟨za,zt⟩
  have eq : A = insert z.val T := rfl
  have sa : A ⊆ S := eq.symm ▸ insert_subset za ts
  have sb : B ⊆ S := sdiff_subset
  have va : v.val ∉ A := by simp [A,T,Subtype.val_injective.eq_iff,vz,hv]
  have no (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ B.erase z.val) : ¬ G.Adj a b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    let j : S := ⟨b,sb (mem_of_mem_erase hb)⟩
    have jz : j ≠ z := fun e => (mem_erase.mp hb).1 (congrArg Subtype.val e)
    intro ab
    have hj := (sep i (mem_of_mem_erase hi) j ab).resolve_right jz
    exact (mem_sdiff.mp (mem_of_mem_erase hb)).2
      (mem_image_of_mem Subtype.val (mem_erase.mpr ⟨jz,hj⟩))
  have va' : v.val ∈ B.erase z.val := mem_erase.mpr ⟨fun e => vz (Subtype.ext e),
    mem_sdiff.mpr ⟨v.prop,fun ht => va (eq.symm ▸ mem_insert_of_mem ht)⟩⟩
  have ut : u.val ∈ T := mem_image_of_mem _ (mem_erase.mpr ⟨uz,hu⟩)
  have sz : A.card = T.card + 1 := by rw [eq,card_insert_of_notMem zt]
  have sb' : B.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  have ha := card_pos.mpr (show T.Nonempty from ⟨_,ut⟩)
  have hb := card_pos.mpr (show (B.erase z.val).Nonempty from ⟨_,va'⟩)
  rw [card_erase_of_mem zb] at hb
  refine ⟨A,sa,B,sb,by omega,by omega,by omega,by omega,by omega,?_⟩
  have p := split_sub G ts
  change edges G S = edges G T + edges G B + crossEdges G B T at p
  have a := erase_edges G (mem_insert_self z.val T)
  rw [erase_insert zt,show deg G (insert z.val T) z.val = deg G T z.val by simp [deg,filter_insert]] at a
  have l : crossEdges G B T = deg G T z.val := by
    rw [crossEdges_eq_sum_deg,sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne,hb⟩) e.symm)
  rw [eq]; omega

/-- A simple cycle in `H` represented as a `List W` of length `≥ 3`. -/
def IsSimpleCycle {W : Type} (H : SimpleGraph W) (C : List W) : Prop :=
  ∃ hlen : 3 ≤ C.length, C.Nodup ∧
  ∀ i : Fin C.length, H.Adj (C.get i) (C.get ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)

/-- Helper: `IsChain H.Adj` on `List W` is equivalent to consecutive `get` adjacency. -/
lemma isChain_iff_get {W : Type} {H : SimpleGraph W} (L : List W) :
    L.IsChain H.Adj ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj (L[i]) (L[i + 1]) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ j => exact hrest j (by simpa using hi)
      · intro hall
        exact ⟨hall 0 (by simp), fun j hj => hall (j + 1) (by simpa using hj)⟩

/-- Helper: reverse of a simple path is a simple path. -/
lemma isSimplePath_reverse {W : Type} {H : SimpleGraph W} {L : List W} (hL : IsSimplePath H L) :
    IsSimplePath H L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hget := (isChain_iff_get L).mp hL.2 (L.length - 1 - (i + 1)) (by omega)
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [h1] using hget.symm

/-- Helper: slicing a simple path `P` from index `a` to `b` (`a ≤ b < P.length`) gives a simple path. -/
def sliceFwd {W : Type} (P : List W) (a b : ℕ) : List W :=
  (P.drop a).take (b - a + 1)

lemma sliceFwd_length {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).length = b - a + 1 := by
  simp only [sliceFwd, List.length_take, List.length_drop]; omega

lemma sliceFwd_getElem {W : Type} {P : List W} {a b i : ℕ} (hab : a ≤ b) (hb : b < P.length)
    (hi : i < (sliceFwd P a b).length) :
    (sliceFwd P a b)[i] = P[a + i]'(by rw [sliceFwd_length hab hb] at hi; omega) := by
  simp only [sliceFwd, List.getElem_take, List.getElem_drop]

lemma mem_sliceFwd_iff {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
    {x : W} :
    x ∈ sliceFwd P a b ↔ ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < P.length, P[i]'hi = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [sliceFwd_getElem hab hb hj]
    rw [sliceFwd_length hab hb] at hj
    exact ⟨a + j, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, hai, hib, hi, rfl⟩
    refine ⟨i - a, ?_, ?_⟩
    · rw [sliceFwd_length hab hb]; omega
    · rw [sliceFwd_getElem hab hb]
      congr 1; omega

lemma sliceFwd_isSimplePath {W : Type} {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePath H P) {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsSimplePath H (sliceFwd P a b) := by
  refine ⟨hP.1.drop.take, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [sliceFwd_getElem hab hb (by omega), sliceFwd_getElem hab hb hi]
  rw [sliceFwd_length hab hb] at hi
  have h := (isChain_iff_get P).mp hP.2 (a + i) (by omega)
  simpa [Nat.add_assoc] using h

/-- Concatenate two simple paths sharing ONLY their joining endpoint `L1.getLast = L2.head`. -/
lemma isSimplePath_append_tail {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ [])
    (hjoin : L1.getLast hne1 = L2.head hne2)
    (hdisj : ∀ x ∈ L1, x ∈ L2.tail → False) :
    IsSimplePath H (L1 ++ L2.tail) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.1, h2.1.tail, fun x hx1 y hy2 hxy => hdisj x hx1 (hxy ▸ hy2)⟩
  · rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast : L1[i]'(by omega) = L1.getLast hne1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast, hjoin]
        have hlen2 : 1 < L2.length := by
          have := @List.length_tail W L2; omega
        have hidx : i + 1 - L1.length = 0 := by omega
        simp only [hidx, List.getElem_tail]
        have hhd : L2.head hne2 = L2[0]'(by omega) := List.head_eq_getElem_zero hne2
        rw [hhd]
        exact (isChain_iff_get L2).mp h2.2 0 hlen2
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2.2 (i - L1.length + 1) (by
          have := @List.length_tail W L2; omega)
        have hidx1 : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [hidx1] using hstep

/-- Build a simple cycle from two internally-disjoint simple paths `L1, L2` with the same
    start `s` and end `t` (`L1.length + L2.length ≥ 5`). -/
lemma isSimpleCycle_of_two_paths {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (h1len : 2 ≤ L1.length) (h2len : 2 ≤ L2.length)
    (hlen5 : 5 ≤ L1.length + L2.length)
    (hstart : L1[0]'(by omega) = L2[0]'(by omega))
    (hend : L1[L1.length - 1]'(by omega) = L2[L2.length - 1]'(by omega))
    (hint : ∀ x ∈ L1, ∀ (j : ℕ), 0 < j → ∀ (hj2 : j + 1 < L2.length), L2[j]'(by omega) ≠ x) :
    IsSimpleCycle H (L1 ++ (L2.reverse.tail.take (L2.length - 2))) := by
  let M := L2.reverse.tail.take (L2.length - 2)
  have hMlen : M.length = L2.length - 2 := by
    simp only [M, List.length_take, List.length_tail, List.length_reverse]; omega
  have hMget : ∀ (k : ℕ) (hk : k < M.length),
      M[k]'hk = L2[L2.length - 2 - k]'(by omega) := by
    intro k hk
    simp only [M, List.getElem_take, List.getElem_tail, List.getElem_reverse]
    congr 1; omega
  have hMnodup : M.Nodup := (List.nodup_reverse.mpr h2.1).tail.take
  have hMdisj : ∀ x ∈ L1, x ∉ M := by
    intro x hx1 hxM
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxM
    rw [hMget k hk] at hkx
    exact hint x hx1 (L2.length - 2 - k) (by omega) (by omega) hkx
  have hCnodup : (L1 ++ M).Nodup :=
    List.nodup_append.mpr ⟨h1.1, hMnodup, fun x hx1 y hyM hxy => hMdisj x hx1 (hxy ▸ hyM)⟩
  have hClen : (L1 ++ M).length = L1.length + L2.length - 2 := by
    rw [List.length_append, hMlen]; omega
  refine ⟨by change 3 ≤ (L1 ++ M).length; omega, hCnodup, ?_⟩
  rintro ⟨iv, hiv⟩
  have hiv' : iv < (L1 ++ M).length := hiv
  change H.Adj ((L1 ++ M)[iv]'hiv')
    ((L1 ++ M)[(iv + 1) % (L1 ++ M).length]'(Nat.mod_lt _ (by omega)))
  have hlen_app : (L1 ++ M).length = L1.length + M.length := List.length_append
  by_cases hM0 : M.length = 0
  · -- L2.length = 2, so L2 = [s, t] and H.Adj s t directly!
    have hL2_2 : L2.length = 2 := by omega
    have hst : H.Adj (L1[0]'(by omega)) (L1[L1.length - 1]'(by omega)) := by
      rw [hstart, hend]
      have hstep := (isChain_iff_get L2).mp h2.2 0 (by omega)
      have h1' : L2[L2.length - 1]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']; exact hstep
    have hi_lt1 : iv < L1.length := by omega
    by_cases hlast : iv + 1 = L1.length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlen_app, hM0, add_zero, hlast, Nat.mod_self]
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      have hl : L1[iv]'hi_lt1 = L1[L1.length - 1]'(by omega) := by congr 1; omega
      rw [h0, hl]; exact hst.symm
    · have hlt : iv + 1 < L1.length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hlt := by congr 1
      rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hlt
  · -- M.length ≥ 1 (so L2.length ≥ 3)
    have hMpos : 0 < M.length := Nat.pos_of_ne_zero hM0
    by_cases hlast : iv + 1 = (L1 ++ M).length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlast, Nat.mod_self]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      rw [h0, hMget (iv - L1.length) (by omega), hstart]
      have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']
      exact ((isChain_iff_get L2).mp h2.2 0 (by omega)).symm
    · have hlt : iv + 1 < (L1 ++ M).length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt hlt
      by_cases hi1 : iv + 1 < L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hi1 := by congr 1
        rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hi1
      · by_cases hi2 : iv + 1 = L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast1 : L1[iv]'(by omega) = L1[L1.length - 1]'(by omega) := by congr 1; omega
          rw [hlast1, hend, hMget _ (by omega)]
          have hM0' : L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)]'(by omega) =
              L2[L2.length - 2]'(by omega) := by congr 1; omega
          rw [hM0']
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2) (by omega)
          have h2' : L2.length - 2 + 1 = L2.length - 1 := by omega
          simpa [h2'] using hstep.symm
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          rw [hMget (iv - L1.length) (by omega), hMget _ (by omega)]
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)) (by omega)
          have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) =
              L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length) + 1]'(by omega) := by congr 1; omega
          rw [h1']; exact hstep.symm

/-- A path from a prescribed vertex of J to C, with interior off both sets. -/
def Link (G : SimpleGraph V) (S J C : Finset V) (r a : V) (P : List V) : Prop :=
  IsSimplePath G P ∧ (∀ v ∈ P, v ∈ S) ∧ (∀ v ∈ P, v ∈ J → v = r) ∧
  (∀ v ∈ P, v ∈ C → v = a) ∧ ∃ e : P ≠ [], P.head e = r ∧ P.getLast e = a

end Even556
