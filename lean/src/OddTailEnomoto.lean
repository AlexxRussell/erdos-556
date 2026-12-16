import OddTailKopylov

/-!
# OddTailEnomoto — Uniform-`δ` Enomoto (1984) / FKV (2016) Theorem 2.7

Proved completely from first principles with zero custom axioms:
1. `conn_sdiff_side`: deleting a 1-cut side `T` leaves `S \ T` connected.
2. `minimal_side` & `two_disjoint_minimal_sides`: 2-connected leaf blocks in non-2-connected graphs.
3. `two_conn_prescribed_path`: in a 2-connected graph with internal degree `≥ s`, any two distinct
   vertices are joined by a simple path of edge-length `≥ s`.
4. `enomoto_uniform`: in a 3-connected graph `S` (`|S| ≥ 5`, `δ ≥ 3`, `∀ v ∈ S, δ ≤ deg G S v`),
   any two distinct vertices `x ≠ b` are joined by a simple path of length `≥ min (|S| - 1) (2 * δ - 2)`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

section EnomotoHelpers
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `S` is connected as an induced subgraph of `G`. -/
abbrev ConnOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsConnectedG (G.comap (@Subtype.val V (· ∈ S)))

/-- Helper: last element of a nonempty tail equals last element of the list. -/
private lemma getLast_tail_eq {α : Type} (L : List α) (hL : L ≠ []) (ht : L.tail ≠ []) :
    L.tail.getLast ht = L.getLast hL := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t => exact (List.getLast_cons ht).symm

/-- Helper: if `L ≠ []` and `L.tail = []`, then `L.head = L.getLast`. -/
private lemma head_eq_getLast_of_tail_nil {α : Type} (L : List α) (hL : L ≠ []) (ht : L.tail = []) :
    L.head hL = L.getLast hL := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t => simp only [List.tail_cons] at ht; subst ht; rfl

/-- Helper: last element of a cons suffix equals last element of the whole list. -/
private lemma getLast_of_append_cons {α : Type} {Q l r : List α} {y : α}
    (h : Q = l ++ y :: r) (hQ : Q ≠ []) :
    (y :: r).getLast (by simp) = Q.getLast hQ := by
  subst h
  exact (List.getLast_append_of_ne_nil hQ (by simp)).symm

/-- Project a simple path on subtype `S` down to `V`. -/
private lemma proj_sub_path {S : Finset V} {L : List S} (hLp : IsSimplePath (G.comap Subtype.val) L)
    (hne : L ≠ []) :
    let L' := L.map Subtype.val
    IsSimplePath G L' ∧ (∀ x ∈ L', x ∈ S) ∧
    ∃ hne' : L' ≠ [], L'.head hne' = (L.head hne).val ∧ L'.getLast hne' = (L.getLast hne).val ∧
      ∀ y : S, y.val ∈ L' ↔ y ∈ L := by
  have hne' : L.map Subtype.val ≠ [] :=
    List.ne_nil_of_length_pos (by simp [List.length_pos_iff.mpr hne])
  refine ⟨⟨hLp.1.map Subtype.val_injective, ?_⟩, ?_, hne',
    by rw [List.head_map], by rw [List.getLast_map], ?_⟩
  · rw [Kopylov.isChain_iff_get]
    intro i hi; rw [List.length_map] at hi; simp only [List.getElem_map]
    exact (Kopylov.isChain_iff_get L).mp hLp.2 i hi
  · intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.prop
  · intro y
    constructor
    · intro hm; obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm; exact (Subtype.ext hzy) ▸ hz
    · intro hy; exact List.mem_map_of_mem hy

/-- Lift a simple path in `V` lying inside `S` up to subtype `S`. -/
private lemma lift_sub_path {S : Finset V} {L : List V} (hLp : IsSimplePath G L)
    (hLsub : ∀ x ∈ L, x ∈ S) (hne : L ≠ []) :
    ∃ L' : List S, IsSimplePath (G.comap Subtype.val) L' ∧
      ∃ hne' : L' ≠ [], (L'.head hne').val = L.head hne ∧ (L'.getLast hne').val = L.getLast hne ∧
        ∀ y : S, y ∈ L' ↔ y.val ∈ L := by
  let L' : List S := L.attach.map (fun x => ⟨x.val, hLsub x.val x.prop⟩)
  have hlen : L'.length = L.length := by simp [L']
  have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
  have hget : ∀ (i : ℕ) (hi : i < L'.length), (L'[i]'hi).val = L[i]'(by omega) := by
    intro i hi; simp [L']
  have hne' : L' ≠ [] := by intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; exact hne this
  refine ⟨L', ⟨?_, ?_⟩, hne', ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    have hval : L[a.val]'(by have := a.isLt; omega) = L[b.val]'(by have := b.isLt; omega) := by
      rw [← hget a.val a.isLt, ← hget b.val b.isLt]; exact congrArg Subtype.val hab
    have hfin : (⟨a.val, by have := a.isLt; omega⟩ : Fin L.length) =
        ⟨b.val, by have := b.isLt; omega⟩ := List.nodup_iff_injective_get.mp hLp.1 hval
    have hfv := congrArg Fin.val hfin
    exact Fin.ext hfv
  · rw [Kopylov.isChain_iff_get]
    intro i hi
    change G.Adj (L'[i]'(by omega)).val (L'[i + 1]'hi).val
    rw [hget i (by omega), hget (i + 1) hi]
    exact (Kopylov.isChain_iff_get L).mp hLp.2 i (by omega)
  · rw [List.head_eq_getElem_zero, hget 0 (by omega), ← List.head_eq_getElem_zero hne]
  · rw [List.getLast_eq_getElem, hget (L'.length - 1) (by omega)]
    have h1 : L[L'.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
    rw [h1, ← List.getLast_eq_getElem hne]
  · intro y
    constructor
    · intro hy
      obtain ⟨⟨x, hx⟩, _, heq⟩ := List.mem_map.mp hy
      have hxv : x = y.val := congrArg Subtype.val heq
      exact hxv ▸ hx
    · intro hy
      exact List.mem_map.mpr ⟨⟨y.val, hy⟩, List.mem_attach L ⟨y.val, hy⟩, Subtype.ext rfl⟩

/-- A simple path inside `S` lifts to `G.comap Subtype.val` and vice versa. -/
lemma connOn_iff {S : Finset V} :
    ConnOn G S ↔ ∀ u ∈ S, ∀ v ∈ S,
      ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  constructor
  · intro hc u hu v hv
    obtain ⟨L, hLp, hne, hhd, htl⟩ := hc ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨h1, h2, hne', hhd', htl', _⟩ := proj_sub_path hLp hne
    exact ⟨L.map Subtype.val, h1, h2, hne', hhd'.trans (congrArg Subtype.val hhd),
      htl'.trans (congrArg Subtype.val htl)⟩
  · intro hall ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨L, hLp, hLsub, hne, hhd, htl⟩ := hall u hu v hv
    obtain ⟨L', hL'p, hne', hhd', htl', _⟩ := lift_sub_path hLp hLsub hne
    exact ⟨L', hL'p, hne', Subtype.ext (hhd'.trans hhd), Subtype.ext (htl'.trans htl)⟩

/-- `TwoOn G S` characterization in terms of ambient lists in `S`. -/
lemma twoOn_iff {S : Finset V} :
    TwoOn G S ↔ ConnOn G S ∧ ∀ c ∈ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ c → v ≠ c →
      ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ c ∉ L ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  constructor
  · rintro ⟨hc, h2⟩
    refine ⟨hc, fun c hcS u huS v hvS huc hvc => ?_⟩
    obtain ⟨L, hLp, hnc, hne, hhd, htl⟩ :=
      h2 ⟨c, hcS⟩ ⟨u, huS⟩ ⟨v, hvS⟩ (fun e => huc (congrArg Subtype.val e))
        (fun e => hvc (congrArg Subtype.val e))
    obtain ⟨h1, h2', hne', hhd', htl', hmem⟩ := proj_sub_path hLp hne
    exact ⟨L.map Subtype.val, h1, h2', fun hm => hnc ((hmem ⟨c, hcS⟩).mp hm), hne',
      hhd'.trans (congrArg Subtype.val hhd), htl'.trans (congrArg Subtype.val htl)⟩
  · rintro ⟨hc, h2⟩
    refine ⟨hc, fun ⟨c, hcS⟩ ⟨u, huS⟩ ⟨v, hvS⟩ huc hvc => ?_⟩
    obtain ⟨L, hLp, hLsub, hnc, hne, hhd, htl⟩ :=
      h2 c hcS u huS v hvS (fun e => huc (Subtype.ext e)) (fun e => hvc (Subtype.ext e))
    obtain ⟨L', hL'p, hne', hhd', htl', hmem⟩ := lift_sub_path hLp hLsub hne
    exact ⟨L', hL'p, fun hm => hnc ((hmem ⟨c, hcS⟩).mp hm), hne',
      Subtype.ext (hhd'.trans hhd), Subtype.ext (htl'.trans htl)⟩

/-- `ThreeOn G S` characterization in terms of ambient lists in `S`. -/
lemma threeOn_iff {S : Finset V} :
    ThreeOn G S ↔ TwoOn G S ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      u ≠ c₁ → u ≠ c₂ → v ≠ c₁ → v ≠ c₂ →
      ∃ L : List V, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ S) ∧ c₁ ∉ L ∧ c₂ ∉ L ∧
        ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨h2, fun c₁ hc₁ c₂ hc₂ u hu v hv hu1 hu2 hv1 hv2 => ?_⟩
    obtain ⟨L, hLp, hnc1, hnc2, hne, hhd, htl⟩ :=
      h3 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨u, hu⟩ ⟨v, hv⟩
        (fun e => hu1 (congrArg Subtype.val e)) (fun e => hu2 (congrArg Subtype.val e))
        (fun e => hv1 (congrArg Subtype.val e)) (fun e => hv2 (congrArg Subtype.val e))
    obtain ⟨h1, h2', hne', hhd', htl', hmem⟩ := proj_sub_path hLp hne
    exact ⟨L.map Subtype.val, h1, h2', fun hm => hnc1 ((hmem ⟨c₁, hc₁⟩).mp hm),
      fun hm => hnc2 ((hmem ⟨c₂, hc₂⟩).mp hm), hne',
      hhd'.trans (congrArg Subtype.val hhd), htl'.trans (congrArg Subtype.val htl)⟩
  · rintro ⟨h2, h3⟩
    refine ⟨h2, fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨u, hu⟩ ⟨v, hv⟩ hu1 hu2 hv1 hv2 => ?_⟩
    obtain ⟨L, hLp, hLsub, hnc1, hnc2, hne, hhd, htl⟩ :=
      h3 c₁ hc₁ c₂ hc₂ u hu v hv
        (fun e => hu1 (Subtype.ext e)) (fun e => hu2 (Subtype.ext e))
        (fun e => hv1 (Subtype.ext e)) (fun e => hv2 (Subtype.ext e))
    obtain ⟨L', hL'p, hne', hhd', htl', hmem⟩ := lift_sub_path hLp hLsub hne
    exact ⟨L', hL'p, fun hm => hnc1 ((hmem ⟨c₁, hc₁⟩).mp hm), fun hm => hnc2 ((hmem ⟨c₂, hc₂⟩).mp hm),
      hne', Subtype.ext (hhd'.trans hhd), Subtype.ext (htl'.trans htl)⟩

/-- Every simple path in `S` with endpoints in `S \ T` avoids any 1-cut side `T`! -/
lemma simple_path_avoids_side {S T : Finset V} {c : V}
    (hsep : ∀ a ∈ T, ∀ b ∈ S, G.Adj a b → b ∈ T ∨ b = c)
    {L : List V} (hLp : IsSimplePath G L) (hLsub : ∀ x ∈ L, x ∈ S)
    (hne : L ≠ []) (hu : L.head hne ∉ T) (hv : L.getLast hne ∉ T) :
    ∀ x ∈ L, x ∉ T := by
  by_contra h
  push Not at h
  obtain ⟨x, hxL, hxT⟩ := h
  obtain ⟨i0, hi0, hget0⟩ := List.mem_iff_getElem.mp hxL
  let idxT := (range L.length).filter (fun i => ∃ hi : i < L.length, L[i]'hi ∈ T)
  have hneT : idxT.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_range.mpr hi0, hi0, hget0 ▸ hxT⟩⟩
  let imin := idxT.min' hneT
  let imax := idxT.max' hneT
  have hmin_mem := idxT.min'_mem hneT
  have hmax_mem := idxT.max'_mem hneT
  obtain ⟨hmin_lt, hLmin⟩ := (mem_filter.mp hmin_mem).2
  obtain ⟨hmax_lt, hLmax⟩ := (mem_filter.mp hmax_mem).2
  have hmin_le : imin ≤ imax := idxT.min'_le imax hmax_mem
  have hmin_pos : 0 < imin := by
    by_contra h0
    have heq : imin = 0 := by omega
    apply hu
    rw [List.head_eq_getElem_zero]
    have h0eq : L[0]'(List.length_pos_iff.mpr hne) = L[imin]'hmin_lt := by congr 1; omega
    exact h0eq ▸ hLmin
  have hmax_lt1 : imax + 1 < L.length := by
    by_contra hge
    have heq : imax = L.length - 1 := by omega
    apply hv
    rw [List.getLast_eq_getElem]
    have hleq : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) (by omega)) = L[imax]'hmax_lt := by
      congr 1; omega
    exact hleq ▸ hLmax
  have hprev_notT : L[imin - 1]'(by omega) ∉ T := by
    intro hm
    have hmem : imin - 1 ∈ idxT := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hm⟩
    have := idxT.min'_le (imin - 1) hmem
    omega
  have hnext_notT : L[imax + 1]'hmax_lt1 ∉ T := by
    intro hm
    have hmem : imax + 1 ∈ idxT := mem_filter.mpr ⟨mem_range.mpr hmax_lt1, hmax_lt1, hm⟩
    have := idxT.le_max' (imax + 1) hmem
    omega
  have hadj1 : G.Adj (L[imin]'hmin_lt) (L[imin - 1]'(by omega)) := by
    have h := (Kopylov.isChain_iff_get L).mp hLp.2 (imin - 1) (by omega)
    have heq : imin - 1 + 1 = imin := by omega
    simpa [heq] using h.symm
  have hadj2 : G.Adj (L[imax]'hmax_lt) (L[imax + 1]'hmax_lt1) :=
    (Kopylov.isChain_iff_get L).mp hLp.2 imax hmax_lt1
  have hc1 : L[imin - 1]'(by omega) = c :=
    (hsep _ hLmin _ (hLsub _ (List.getElem_mem _)) hadj1).resolve_left hprev_notT
  have hc2 : L[imax + 1]'hmax_lt1 = c :=
    (hsep _ hLmax _ (hLsub _ (List.getElem_mem _)) hadj2).resolve_left hnext_notT
  have hfin : (⟨imin - 1, by omega⟩ : Fin L.length) = ⟨imax + 1, hmax_lt1⟩ :=
    List.nodup_iff_injective_get.mp hLp.1 (hc1.trans hc2.symm)
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

/-- Deleting a 1-cut side `T` from a connected set `S` leaves `S \ T` connected. -/
lemma conn_sdiff_side {S T : Finset V} {c : V}
    (hc : ConnOn G S) (hsep : ∀ a ∈ T, ∀ b ∈ S, G.Adj a b → b ∈ T ∨ b = c) :
    ConnOn G (S \ T) := by
  rw [connOn_iff] at hc ⊢
  intro u hu v hv
  obtain ⟨huS, huT⟩ := mem_sdiff.mp hu
  obtain ⟨hvS, hvT⟩ := mem_sdiff.mp hv
  obtain ⟨L, hLp, hLsub, hne, hhd, htl⟩ := hc u huS v hvS
  have havoid := simple_path_avoids_side hsep hLp hLsub hne (hhd.symm ▸ huT) (htl.symm ▸ hvT)
  exact ⟨L, hLp, fun x hx => mem_sdiff.mpr ⟨hLsub x hx, havoid x hx⟩, hne, hhd, htl⟩

/-- A valid 1-cut side `(T, c)` of `S`. -/
def IsSide (G : SimpleGraph V) (S T : Finset V) (c : V) : Prop :=
  T ⊆ S ∧ c ∈ S ∧ c ∉ T ∧ T.Nonempty ∧ (S \ insert c T).Nonempty ∧
  ∀ a ∈ T, ∀ b ∈ S, G.Adj a b → b ∈ T ∨ b = c

/-- Flipping a side `(T, c)` produces the complementary side `(S \ insert c T, c)`. -/
lemma isSide_flip {S T : Finset V} {c : V} (hs : IsSide G S T c) :
    IsSide G S (S \ insert c T) c := by
  obtain ⟨hTS, hcS, hcT, hTne, hRne, hsep⟩ := hs
  have hsub : S \ insert c T ⊆ S := sdiff_subset
  have hcR : c ∉ S \ insert c T := by simp
  have hflip : S \ insert c (S \ insert c T) = T := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨hxS, hnot⟩
      by_contra hxT
      exact hnot (.inr ⟨hxS, fun h => by rcases h with rfl | h' <;> first | exact hnot (.inl rfl) | exact hxT h'⟩)
    · intro hxT
      refine ⟨hTS hxT, ?_⟩
      rintro (rfl | ⟨_, hnot⟩)
      · exact hcT hxT
      · exact hnot (.inr hxT)
  refine ⟨hsub, hcS, hcR, hRne, by rw [hflip]; exact hTne, ?_⟩
  intro a ha b hbS hab
  obtain ⟨haS, haNot⟩ := mem_sdiff.mp ha
  by_cases hbc : b = c
  · exact .inr hbc
  · left
    refine mem_sdiff.mpr ⟨hbS, ?_⟩
    intro hbin
    rcases mem_insert.mp hbin with h1 | hbT
    · exact hbc h1
    · rcases hsep b hbT a haS hab.symm with haT | haEq
      · exact haNot (mem_insert_of_mem haT)
      · exact haNot (haEq ▸ mem_insert_self c T)

/-- If `S` is connected (`|S| ≥ 3`) and not 2-connected, `S` has a 1-cut side avoiding any vertex `w`. -/
lemma exists_side_avoid {S : Finset V} (hcard : 3 ≤ S.card) (hnot2 : ¬ TwoOn G S) (w : V) :
    ∃ T c, IsSide G S T c ∧ w ∉ T := by
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨R, z, u, v, huR, huz, hvR, hvz, hsep⟩ := reach_cut H (by rw [Fintype.card_coe]; omega) hnot2
  let T0 := (R.erase z).image Subtype.val
  have hT0sub : T0 ⊆ S := image_subset_iff.mpr fun i _ => i.prop
  have hzS : z.val ∈ S := z.prop
  have hzT0 : z.val ∉ T0 := by simp [T0]
  have huT0 : u.val ∈ T0 := mem_image_of_mem _ (mem_erase.mpr ⟨huz, huR⟩)
  have hvR0 : v.val ∈ S \ insert z.val T0 := by
    refine mem_sdiff.mpr ⟨v.prop, ?_⟩
    simp only [mem_insert, T0, mem_image, mem_erase, Subtype.val_injective.eq_iff]
    rintro (h | ⟨i, ⟨_, hiR⟩, rfl⟩)
    · exact hvz h
    · exact hvR hiR
  have hside0 : IsSide G S T0 z.val := by
    refine ⟨hT0sub, hzS, hzT0, ⟨u.val, huT0⟩, ⟨v.val, hvR0⟩, ?_⟩
    intro a ha b hbS hab
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨hiz, hiR⟩ := mem_erase.mp hi
    let j : S := ⟨b, hbS⟩
    rcases hsep i hiR j hab with hjR | hjz
    · by_cases hjz' : j = z
      · exact .inr (congrArg Subtype.val hjz')
      · exact .inl (mem_image_of_mem _ (mem_erase.mpr ⟨hjz', hjR⟩))
    · exact .inr (congrArg Subtype.val hjz)
  by_cases hw : w ∈ T0
  · refine ⟨S \ insert z.val T0, z.val, isSide_flip hside0, ?_⟩
    simp [hw]
  · exact ⟨T0, z.val, hside0, hw⟩

/-- Any minimal side `(T, c)` (among all sides contained in a given allowed set `U ⊆ S` with `∀ x ∈ T, x ∈ U`)
has `insert c T` 2-connected! -/
lemma minimal_side_twoOn {S U : Finset V} (hconn : ConnOn G S)
    {T : Finset V} {c : V} (hs : IsSide G S T c) (hTU : T ⊆ U)
    (hmin : ∀ T' c', IsSide G S T' c' → T' ⊆ U → T.card ≤ T'.card) :
    TwoOn G (insert c T) := by
  obtain ⟨hTS, hcS, hcT, hTne, hRne, hsep⟩ := hs
  let B := insert c T
  have hBsub : B ⊆ S := insert_subset hcS hTS
  have hBcard : B.card = T.card + 1 := card_insert_of_notMem hcT
  -- Case `|T| = 1`: `B = {c, t}` is `K_2`, which is trivially 2-connected!
  by_cases hT1 : T.card = 1
  · obtain ⟨t, rfl⟩ := card_eq_one.mp hT1
    have hct : t ≠ c := fun e => hcT (e ▸ mem_singleton_self t)
    -- `t` must be adjacent to `c` since `S` is connected and `(S \ {c, t})` is nonempty!
    have htc : G.Adj t c := by
      obtain ⟨r, hr⟩ := hRne
      obtain ⟨hrS, hrNot⟩ := mem_sdiff.mp hr
      obtain ⟨L, hLp, hLsub, hne, hhd, htl⟩ := (connOn_iff.mp hconn) t (hTS (mem_singleton_self t)) r hrS
      cases L with
      | nil => contradiction
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at hhd htl
          exact absurd (hhd.symm.trans htl) (fun e => hrNot (e ▸ mem_insert_of_mem (mem_singleton_self t)))
        | cons b tail =>
          change a = t at hhd; subst a
          have hab : G.Adj t b := (List.isChain_cons_cons.mp hLp.2).1
          have hbS : b ∈ S := hLsub b (by simp)
          rcases hsep t (mem_singleton_self t) b hbS hab with hbT | rfl
          · have hbt : b = t := mem_singleton.mp hbT
            exact absurd hbt hab.ne.symm
          · exact hab
    rw [twoOn_iff]
    have hBconn : ConnOn G B := by
      rw [connOn_iff]
      intro u hu v hv
      simp only [B, mem_insert, mem_singleton] at hu hv
      have hcB : c ∈ B := mem_insert_self c {t}
      have htB : t ∈ B := mem_insert_of_mem (mem_singleton_self t)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · rw [hu, hv]; exact ⟨[c], ⟨by simp, by simp⟩, fun x hx => by simp at hx; exact hx ▸ hcB, by simp, rfl, rfl⟩
      · rw [hu, hv]; exact ⟨[c, t], ⟨by simp [hct.symm], by simp [htc.symm]⟩,
          fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, by simp, rfl, rfl⟩
      · rw [hu, hv]; exact ⟨[t, c], ⟨by simp [hct], by simp [htc]⟩,
          fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, by simp, rfl, rfl⟩
      · rw [hu, hv]; exact ⟨[t], ⟨by simp, by simp⟩, fun x hx => by simp at hx; exact hx ▸ htB, by simp, rfl, rfl⟩
    refine ⟨hBconn, fun z hz u hu v hv huz hvz => ?_⟩
    have huB : u ∈ B := hu
    simp only [mem_insert, mem_singleton] at hz hu hv
    have huv : u = v := by rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | contradiction
    subst huv
    exact ⟨[u], ⟨by simp, by simp⟩, fun x hx => by simp at hx; exact hx ▸ huB,
      by simp [huz.symm], by simp, rfl, rfl⟩
  -- Case `|T| ≥ 2` (`|B| ≥ 3`): if `¬ TwoOn G B`, `reach_cut` yields a strictly smaller side inside `T ⊆ U`!
  have hBge3 : 3 ≤ B.card := by have := card_pos.mpr hTne; omega
  by_contra hnot2
  obtain ⟨T', c', hside', hcnot⟩ := exists_side_avoid (G := G) (S := B) hBge3 hnot2 c
  obtain ⟨hT'B, hc'B, hc'T', hT'ne, hB'ne, hsepB⟩ := hside'
  have hT'subT : T' ⊆ T := by
    intro x hx
    have hxB := hT'B hx
    rcases mem_insert.mp hxB with rfl | hxT
    · exact absurd hx hcnot
    · exact hxT
  have hT'lt : T'.card < T.card := by
    by_cases heq : T' = T
    · -- Then `B = insert c T'`, so `c' ∈ B \ T'` forces `c' = c`, and `B \ insert c' T' = ∅`, contradicting `hB'ne`!
      have hc'eq : c' = c := by
        rcases mem_insert.mp hc'B with rfl | hc'T
        · rfl
        · exact absurd (heq ▸ hc'T) hc'T'
      obtain ⟨y, hy⟩ := hB'ne
      obtain ⟨hyB, hyNot⟩ := mem_sdiff.mp hy
      exfalso
      rcases mem_insert.mp hyB with hyc | hyT
      · exact hyNot (by rw [hyc, hc'eq]; exact mem_insert_self c T')
      · exact hyNot (mem_insert_of_mem (heq ▸ hyT))
    · exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'subT, heq⟩)
  have hsideS : IsSide G S T' c' := by
    refine ⟨hT'subT.trans hTS, hBsub hc'B, hc'T', hT'ne, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hRne
      obtain ⟨hrS, hrNot⟩ := mem_sdiff.mp hr
      refine ⟨r, mem_sdiff.mpr ⟨hrS, ?_⟩⟩
      rintro hrin
      rcases mem_insert.mp hrin with rfl | hrT'
      · exact hrNot hc'B
      · exact hrNot (mem_insert_of_mem (hT'subT hrT'))
    · intro a ha b hbS hab
      have haT : a ∈ T := hT'subT ha
      have hbB : b ∈ B := by
        rcases hsep a haT b hbS hab with hbT | hbc
        · exact mem_insert_of_mem hbT
        · rw [hbc]; exact mem_insert_self c T
      exact hsepB a ha b hbB hab
  have := hmin T' c' hsideS (hT'subT.trans hTU)
  omega

/-- Minimal side avoiding a given vertex `w ∈ S`. -/
lemma exists_minimal_side_avoid {S : Finset V} (hcard : 3 ≤ S.card) (hconn : ConnOn G S)
    (hnot2 : ¬ TwoOn G S) (w : V) :
    ∃ T c, IsSide G S T c ∧ w ∉ T ∧ TwoOn G (insert c T) := by
  let U := S.erase w
  let cands := S.powerset.filter (fun T => T ⊆ U ∧ ∃ c, IsSide G S T c)
  have hne : cands.Nonempty := by
    obtain ⟨T0, c0, hs0, hw0⟩ := exists_side_avoid hcard hnot2 w
    refine ⟨T0, mem_filter.mpr ⟨mem_powerset.mpr hs0.1, ?_, c0, hs0⟩⟩
    intro x hx; exact mem_erase.mpr ⟨fun e => hw0 (e ▸ hx), hs0.1 hx⟩
  obtain ⟨T, hTmem, hTmin⟩ := cands.exists_min_image card hne
  obtain ⟨_, hTU, c, hside⟩ := mem_filter.mp hTmem
  refine ⟨T, c, hside, fun hwT => (mem_erase.mp (hTU hwT)).1 rfl, ?_⟩
  apply minimal_side_twoOn hconn hside hTU
  intro T' c' hs' hT'U
  exact hTmin T' (mem_filter.mpr ⟨mem_powerset.mpr hs'.1, hT'U, c', hs'⟩)

/-- Every connected non-2-connected set `S` (`|S| ≥ 3`) has TWO disjoint minimal 2-connected leaf blocks! -/
lemma two_disjoint_minimal_sides {S : Finset V} (hcard : 3 ≤ S.card) (hconn : ConnOn G S)
    (hnot2 : ¬ TwoOn G S) :
    ∃ T₁ c₁ T₂ c₂,
      IsSide G S T₁ c₁ ∧ TwoOn G (insert c₁ T₁) ∧
      IsSide G S T₂ c₂ ∧ TwoOn G (insert c₂ T₂) ∧
      Disjoint T₁ T₂ ∧ c₂ ∉ T₁ ∧ c₁ ∉ T₂ := by
  obtain ⟨w0, _⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨T₁, c₁, hs₁, _, h2₁⟩ := exists_minimal_side_avoid hcard hconn hnot2 w0
  let R := S \ insert c₁ T₁
  let cands := S.powerset.filter (fun T => T ⊆ R ∧ ∃ c, IsSide G S T c)
  have hne : cands.Nonempty := by
    have hflip := isSide_flip hs₁
    exact ⟨R, mem_filter.mpr ⟨mem_powerset.mpr hflip.1, Subset.refl R, c₁, hflip⟩⟩
  obtain ⟨T₂, hT₂mem, hT₂min⟩ := cands.exists_min_image card hne
  obtain ⟨_, hT₂R, c₂, hs₂⟩ := mem_filter.mp hT₂mem
  have h2₂ : TwoOn G (insert c₂ T₂) := by
    apply minimal_side_twoOn hconn hs₂ hT₂R
    intro T' c' hs' hT'R
    exact hT₂min T' (mem_filter.mpr ⟨mem_powerset.mpr hs'.1, hT'R, c', hs'⟩)
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp (hT₂R hx2)).2 (mem_insert_of_mem hx1)
  have hc₁_not : c₁ ∉ T₂ := fun h => (mem_sdiff.mp (hT₂R h)).2 (mem_insert_self c₁ T₁)
  -- Check `c₂ ∉ T₁`: since `S` is connected and `T₂` is nonempty and separated by `c₂`, `T₂` has an edge to `c₂`!
  have hc₂_not : c₂ ∉ T₁ := by
    intro hc₂T₁
    obtain ⟨t2, ht2⟩ := hs₂.2.2.2.1
    obtain ⟨L, hLp, hLsub, hneL, hhd, htl⟩ := (connOn_iff.mp hconn) t2 (hs₂.1 ht2) c₂ hs₂.2.1
    -- Let `i` be the last index of `L` in `T₂`!
    let idx2 := (range L.length).filter (fun i => ∃ hi : i < L.length, L[i]'hi ∈ T₂)
    have h0mem : 0 ∈ idx2 := mem_filter.mpr ⟨mem_range.mpr (List.length_pos_iff.mpr hneL),
      List.length_pos_iff.mpr hneL, by rw [← List.head_eq_getElem_zero hneL, hhd]; exact ht2⟩
    let imax := idx2.max' ⟨0, h0mem⟩
    obtain ⟨hmax_lt, hLmax⟩ := (mem_filter.mp (idx2.max'_mem ⟨0, h0mem⟩)).2
    have hmax_lt1 : imax + 1 < L.length := by
      by_contra hge
      have heq : imax = L.length - 1 := by omega
      have hEqc : L[imax]'hmax_lt = c₂ := by rw [← htl, List.getLast_eq_getElem]; congr 1
      exact hs₂.2.2.1 (hEqc ▸ hLmax)
    have hnext_not : L[imax + 1]'hmax_lt1 ∉ T₂ := by
      intro hm
      have := idx2.le_max' (imax + 1) (mem_filter.mpr ⟨mem_range.mpr hmax_lt1, hmax_lt1, hm⟩)
      omega
    have hadj : G.Adj (L[imax]'hmax_lt) (L[imax + 1]'hmax_lt1) :=
      (Kopylov.isChain_iff_get L).mp hLp.2 imax hmax_lt1
    have hnext_eq : L[imax + 1]'hmax_lt1 = c₂ :=
      (hs₂.2.2.2.2.2 _ hLmax _ (hLsub _ (List.getElem_mem _)) hadj).resolve_left hnext_not
    -- Now `G.Adj c₂ (L[imax])` with `c₂ ∈ T₁` and `L[imax] ∈ T₂ ⊆ R`, impossible by `hs₁`!
    rw [hnext_eq] at hadj
    rcases hs₁.2.2.2.2.2 c₂ hc₂T₁ _ (hs₂.1 hLmax) hadj.symm with h1 | h2
    · exact Finset.disjoint_left.mp hdisj h1 hLmax
    · exact hc₁_not (h2 ▸ hLmax)
  exact ⟨T₁, c₁, T₂, c₂, hs₁, h2₁, hs₂, h2₂, hdisj, hc₂_not, hc₁_not⟩

/-- **2-Connected Prescribed-Endpoints Path Lemma:**
In a 2-connected induced subgraph `S` with `u ≠ w ∈ S`, if every internal vertex `z ∈ S \ {u, w}`
has `deg G S z ≥ s` (and `s ≤ 1 ∨ 3 ≤ S.card`), there is a simple `u, w`-path in `S` of edge-length `≥ s`. -/
theorem two_conn_prescribed_path {S : Finset V} (h2 : TwoOn G S)
    {u w : V} (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) {s : ℕ}
    (hdeg : ∀ z ∈ S, z ≠ u → z ≠ w → s ≤ deg G S z)
    (hsz : s ≤ 1 ∨ 3 ≤ S.card) :
    ∃ ℓ : ℕ, s ≤ ℓ ∧ HasPathIn G S u w ℓ := by
  induction hn : S.card using Nat.strong_induction_on generalizing S u w s with
  | _ n ih =>
    by_cases hs1 : s ≤ 1
    · obtain ⟨L, hLp, hLsub, hne, hhd, htl⟩ := (connOn_iff.mp h2.1) u hu w hw
      have hlen2 : 2 ≤ L.length := by
        by_contra hlt
        have h1 : L.length = 1 := by have := List.length_pos_iff.mpr hne; omega
        have heq : L.head hne = L.getLast hne := by
          rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        exact huw (hhd.symm.trans (heq.trans htl))
      exact ⟨L.length - 1, by omega, L, hLp, hLsub, by omega, hne, hhd, htl⟩
    -- Now `2 ≤ s`, hence `3 ≤ S.card`!
    have hs2 : 2 ≤ s := by omega
    have hS3 : 3 ≤ S.card := hsz.resolve_left hs1
    let S' := S.erase u
    have hS'card : S'.card = S.card - 1 := card_erase_of_mem hu
    have hwS' : w ∈ S' := mem_erase.mpr ⟨huw.symm, hw⟩
    -- `S'` is connected since `S` is 2-connected!
    have hS'conn : ConnOn G S' := by
      rw [connOn_iff]
      intro a ha b hb
      obtain ⟨hau, haS⟩ := mem_erase.mp ha
      obtain ⟨hbu, hbS⟩ := mem_erase.mp hb
      obtain ⟨L, hLp, hLsub, hnu, hne, hhd, htl⟩ := (twoOn_iff.mp h2).2 u hu a haS b hbS hau hbu
      exact ⟨L, hLp, fun x hx => mem_erase.mpr ⟨fun e => hnu (e ▸ hx), hLsub x hx⟩, hne, hhd, htl⟩
    by_cases h2' : TwoOn G S'
    · -- Subcase 1: `S'` is 2-connected! Pick neighbor `u' ∈ S' \ {w}` of `u`!
      have hdu2 : 2 ≤ deg G S u := by
        have hmt := Kopylov.min_twoR (H := G.comap (@Subtype.val V (· ∈ S))) (by rw [Fintype.card_coe]; omega) h2
        have h1 := hmt ⟨u, hu⟩ (mem_univ _)
        rw [deg] at h1 ⊢
        have heq : ((univ : Finset S).filter ((G.comap Subtype.val).Adj ⟨u, hu⟩)).card =
            (S.filter (G.Adj u)).card := by
          refine card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy; exact mem_filter.mpr ⟨y.prop, (mem_filter.mp hy).2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro y hy; obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
            exact ⟨⟨y, hyS⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
        rw [← heq]; exact h1
      have hex_u' : ∃ u' ∈ S', u' ≠ w ∧ G.Adj u u' := by
        have hpos : 0 < ((S.filter (G.Adj u)).erase w).card := by
          have := card_erase_le (a := w) (s := S.filter (G.Adj u))
          by_cases hwm : w ∈ S.filter (G.Adj u)
          · rw [card_erase_of_mem hwm]; change 0 < deg G S u - 1; omega
          · rw [erase_eq_of_notMem hwm]; change 0 < deg G S u; omega
        obtain ⟨u', hu'⟩ := card_pos.mp hpos
        obtain ⟨hu'w, hu'f⟩ := mem_erase.mp hu'
        obtain ⟨hu'S, hadj⟩ := mem_filter.mp hu'f
        exact ⟨u', mem_erase.mpr ⟨hadj.ne.symm, hu'S⟩, hu'w, hadj⟩
      obtain ⟨u', hu'S', hu'w, huu'⟩ := hex_u'
      have hdeg' : ∀ z ∈ S', z ≠ u' → z ≠ w → s - 1 ≤ deg G S' z := by
        intro z hzS' hzu' hzw
        obtain ⟨hzu, hzS⟩ := mem_erase.mp hzS'
        have hz_orig := hdeg z hzS hzu hzw
        have hadd := deg_add G (erase_subset u S) z
        change deg G S z ≤ deg G S' z + (S.card - S'.card) at hadd
        have hdiff : S.card - S'.card = 1 := by rw [hS'card]; omega
        rw [hdiff] at hadd
        omega
      have hsz' : s - 1 ≤ 1 ∨ 3 ≤ S'.card := by
        by_cases h : s - 1 ≤ 1
        · exact .inl h
        · right
          obtain ⟨hu'u, hu'S⟩ := mem_erase.mp hu'S'
          have h1 := hdeg u' hu'S hu'u hu'w
          have h2 := deg_le_pred G hu'S
          omega
      obtain ⟨ℓ', hℓ'ge, Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ :=
        ih S'.card (by omega) h2' hu'S' hwS' hu'w hdeg' hsz' rfl
      have hu_notQ : u ∉ Q := fun hm => (mem_erase.mp (hQsub u hm)).1 rfl
      refine ⟨ℓ' + 1, by omega, u :: Q, ⟨List.nodup_cons.mpr ⟨hu_notQ, hQp.1⟩, ?_⟩, ?_,
        by simp [hQlen], by simp, rfl, ?_⟩
      · cases Q with
        | nil => contradiction
        | cons a t =>
          change a = u' at hQhd; subst a
          exact List.isChain_cons_cons.mpr ⟨huu', hQp.2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxQ
        · exact hu
        · exact (mem_erase.mp (hQsub x hxQ)).2
      · simpa [List.getLast_cons hQne] using hQtl
    · -- Subcase 2: `S'` is NOT 2-connected! (`|S'| ≥ 3` since `|S'| = 2` connected implies `K_2` is 2-connected!)
      have hS'3 : 3 ≤ S'.card := by
        by_contra hlt
        have h2card : S'.card = 2 := by omega
        obtain ⟨a, b, hab, hS'eq⟩ := card_eq_two.mp h2card
        apply h2'
        rw [twoOn_iff]
        refine ⟨hS'conn, fun z hz x hx y hy hxz hyz => ?_⟩
        rw [hS'eq] at hz hx hy
        simp only [mem_insert, mem_singleton] at hz hx hy
        have hxy : x = y := by
          rcases hz with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | rfl | contradiction
        subst hxy
        exact ⟨[x], ⟨by simp, by simp⟩, fun v hv => by simp at hv; subst hv; rw [hS'eq]; simp [hx],
          by simp [hxz.symm], by simp, rfl, rfl⟩
      obtain ⟨T, c, hside, hwT, hB2⟩ := exists_minimal_side_avoid hS'3 hS'conn h2' w
      let B := insert c T
      -- Since `S` is 2-connected, `u` must have a neighbor `u' ∈ T` (else `c` disconnects `T` from `u` in `S`)!
      have hex_u' : ∃ u' ∈ T, G.Adj u u' := by
        by_contra! hno
        obtain ⟨t0, ht0⟩ := hside.2.2.2.1
        have ht0S : t0 ∈ S := (mem_erase.mp (hside.1 ht0)).2
        have hcS : c ∈ S := (mem_erase.mp hside.2.1).2
        have htc : t0 ≠ c := fun e => hside.2.2.1 (e ▸ ht0)
        have huc : u ≠ c := (mem_erase.mp hside.2.1).1.symm
        obtain ⟨L, hLp, hLsub, hnc, hneL, hhd, htl⟩ := (twoOn_iff.mp h2).2 c hcS t0 ht0S u hu htc huc
        -- Take last index of `L` in `T`!
        let idxT := (range L.length).filter (fun i => ∃ hi : i < L.length, L[i]'hi ∈ T)
        have h0mem : 0 ∈ idxT := mem_filter.mpr ⟨mem_range.mpr (List.length_pos_iff.mpr hneL),
          List.length_pos_iff.mpr hneL, by rw [← List.head_eq_getElem_zero hneL, hhd]; exact ht0⟩
        let imax := idxT.max' ⟨0, h0mem⟩
        obtain ⟨hmax_lt, hLmax⟩ := (mem_filter.mp (idxT.max'_mem ⟨0, h0mem⟩)).2
        have hu_notT : u ∉ T := fun hm => (mem_erase.mp (hside.1 hm)).1 rfl
        have hmax_lt1 : imax + 1 < L.length := by
          by_contra hge
          have heq : imax = L.length - 1 := by omega
          have hEqu : L[imax]'hmax_lt = u := by rw [← htl, List.getLast_eq_getElem]; congr 1
          exact hu_notT (hEqu ▸ hLmax)
        have hnext_notT : L[imax + 1]'hmax_lt1 ∉ T := by
          intro hm
          have := idxT.le_max' (imax + 1) (mem_filter.mpr ⟨mem_range.mpr hmax_lt1, hmax_lt1, hm⟩)
          omega
        have hadj := (Kopylov.isChain_iff_get L).mp hLp.2 imax hmax_lt1
        have hnextS : L[imax + 1]'hmax_lt1 ∈ S := hLsub _ (List.getElem_mem _)
        by_cases hnext_u : L[imax + 1]'hmax_lt1 = u
        · exact hno _ hLmax (hnext_u ▸ hadj.symm)
        · have hnextS' : L[imax + 1]'hmax_lt1 ∈ S' := mem_erase.mpr ⟨hnext_u, hnextS⟩
          rcases hside.2.2.2.2.2 _ hLmax _ hnextS' hadj with h1 | h2eq
          · exact hnext_notT h1
          · exact hnc (h2eq ▸ List.getElem_mem _)
      obtain ⟨u', hu'T, huu'⟩ := hex_u'
      have hu'c : u' ≠ c := fun e => hside.2.2.1 (e ▸ hu'T)
      have hu'B : u' ∈ B := mem_insert_of_mem hu'T
      have hcB : c ∈ B := mem_insert_self c T
      have hBsubS' : B ⊆ S' := insert_subset hside.2.1 hside.1
      have hBcard_lt : B.card < S.card := by
        have := card_le_card hBsubS'; omega
      -- Every `z ∈ T` has `deg G B z ≥ s - 1` (its only possible neighbor outside `B` is `u`)!
      have hdegT : ∀ z ∈ T, s - 1 ≤ deg G B z := by
        intro z hzT
        have hzS' : z ∈ S' := hside.1 hzT
        obtain ⟨hzu, hzS⟩ := mem_erase.mp hzS'
        have hzw : z ≠ w := fun e => hwT (e ▸ hzT)
        have hz_orig := hdeg z hzS hzu hzw
        have hsub_nbr : S.filter (G.Adj z) ⊆ insert u (B.filter (G.Adj z)) := by
          intro y hy
          obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
          by_cases hyu : y = u
          · subst hyu; exact mem_insert_self y _
          · refine mem_insert_of_mem (mem_filter.mpr ⟨?_, hadj⟩)
            rcases hside.2.2.2.2.2 z hzT y (mem_erase.mpr ⟨hyu, hyS⟩) hadj with hyT | hyc
            · exact mem_insert_of_mem hyT
            · rw [hyc]; exact mem_insert_self c T
        have hc1 := (card_le_card hsub_nbr).trans (card_insert_le u _)
        change deg G S z ≤ deg G B z + 1 at hc1
        omega
      have hdegB : ∀ z ∈ B, z ≠ u' → z ≠ c → s - 1 ≤ deg G B z := by
        intro z hzB hzu' hzc
        rcases mem_insert.mp hzB with rfl | hzT
        · exact absurd rfl hzc
        · exact hdegT z hzT
      have hszB : s - 1 ≤ 1 ∨ 3 ≤ B.card := by
        by_cases h : s - 1 ≤ 1
        · exact .inl h
        · right
          have h1 := hdegT u' hu'T
          have h2 := deg_le_pred G hu'B
          omega
      -- Apply IH to `(B, u', c, s - 1)`!
      obtain ⟨ℓ₁, hℓ₁ge, Q₁, hQ₁p, hQ₁sub, hQ₁len, hQ₁ne, hQ₁hd, hQ₁tl⟩ :=
        ih B.card (by omega) hB2 hu'B hcB hu'c hdegB hszB rfl
      -- Take a simple `c, w`-path `Q₂` in `S' \ T`!
      have hconn_rest : ConnOn G (S' \ T) := conn_sdiff_side hS'conn hside.2.2.2.2.2
      obtain ⟨Q₂, hQ₂p, hQ₂sub, hQ₂ne, hQ₂hd, hQ₂tl⟩ :=
        (connOn_iff.mp hconn_rest) c (mem_sdiff.mpr ⟨hside.2.1, hside.2.2.1⟩) w
          (mem_sdiff.mpr ⟨hwS', hwT⟩)
      -- Concatenate `Q₁ ++ Q₂.tail`!
      have hdisj12 : ∀ x ∈ Q₁, x ∈ Q₂.tail → False := by
        intro x hx1 hx2
        have hxB : x ∈ B := hQ₁sub x hx1
        have hx2mem : x ∈ Q₂ := List.mem_of_mem_tail hx2
        have hxS'T : x ∈ S' \ T := hQ₂sub x hx2mem
        rcases mem_insert.mp hxB with hxc | hxT
        · -- `c ∈ Q₂.tail`, impossible since `Q₂.Nodup` and `Q₂.head = c`!
          rw [hxc] at hx2
          cases Q₂ with
          | nil => contradiction
          | cons a t =>
            change a = c at hQ₂hd; subst a
            exact (List.nodup_cons.mp hQ₂p.1).1 hx2
        · exact (mem_sdiff.mp hxS'T).2 hxT
      have hcat := Kopylov.isSimplePath_append_tail hQ₁p hQ₂p hQ₁ne hQ₂ne (hQ₁tl.trans hQ₂hd.symm) hdisj12
      let Q := Q₁ ++ Q₂.tail
      have hu_notQ : u ∉ Q := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact (mem_erase.mp (hBsubS' (hQ₁sub u h1))).1 rfl
        · exact (mem_erase.mp (mem_sdiff.mp (hQ₂sub u (List.mem_of_mem_tail h2))).1).1 rfl
      have hQne : Q ≠ [] := by intro h; apply hQ₁ne; exact (List.append_eq_nil_iff.mp h).1
      have hQhd : Q.head hQne = u' := by
        rw [List.head_append_of_ne_nil hQ₁ne]; exact hQ₁hd
      have hQtl : Q.getLast hQne = w := by
        by_cases htail : Q₂.tail = []
        · have hcw : c = w := by
            cases Q₂ with
            | nil => contradiction
            | cons a t =>
              simp only [List.tail_cons] at htail; subst htail
              simp only [List.head_cons, List.getLast_singleton] at hQ₂hd hQ₂tl
              exact hQ₂hd.symm.trans hQ₂tl
          simp only [Q, htail, List.append_nil]; exact hQ₁tl.trans hcw
        · rw [List.getLast_append_of_ne_nil _ htail]
          cases Q₂ with
          | nil => contradiction
          | cons a t =>
            simp only [List.tail_cons] at htail ⊢
            simpa [List.getLast_cons htail] using hQ₂tl
      have hQlen_ge : s ≤ Q.length := by
        simp only [Q, List.length_append]; omega
      refine ⟨Q.length, hQlen_ge, u :: Q, ⟨List.nodup_cons.mpr ⟨hu_notQ, hcat.1⟩, ?_⟩, ?_,
        by simp, by simp, rfl, ?_⟩
      · have hcat' : IsSimplePath G Q := hcat
        have hch : ∀ (M : List V) (hM : M ≠ []), M.head hM = u' → IsSimplePath G M → (u :: M).IsChain G.Adj := by
          intro M hM hMhd hMp
          cases M with
          | nil => exact absurd rfl hM
          | cons a t => change a = u' at hMhd; subst a; exact List.isChain_cons_cons.mpr ⟨huu', hMp.2⟩
        exact hch Q hQne hQhd hcat'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxQ
        · exact hu
        · rcases List.mem_append.mp hxQ with h1 | h2
          · exact (mem_erase.mp (hBsubS' (hQ₁sub x h1))).2
          · exact (mem_erase.mp (mem_sdiff.mp (hQ₂sub x (List.mem_of_mem_tail h2))).1).2
      · simpa [List.getLast_cons hQne] using hQtl

/-- Helper: boundary-gap combinatorics for two sets `I₁, I₂ ⊆ range t` each of size `≥ 2` (`t ≥ 3`).
Either some consecutive pair `(r, r + 1)` crosses between `I₁` and `I₂`, OR there exist two
distinct gaps `r₁ ≠ r₂` where `r₁` crosses `I₁`'s boundary and `r₂` crosses `I₂`'s boundary! -/
private lemma boundary_gaps_two_sets {t : ℕ} (ht : 3 ≤ t) (I₁ I₂ : Finset ℕ)
    (h1sub : I₁ ⊆ range t) (h2sub : I₂ ⊆ range t)
    (h1card : 2 ≤ I₁.card) (h2card : 2 ≤ I₂.card) :
    (∃ r, r + 1 < t ∧ ((r ∈ I₁ ∧ r + 1 ∈ I₂) ∨ (r ∈ I₂ ∧ r + 1 ∈ I₁))) ∨
    (∃ r₁ r₂, r₁ + 1 < t ∧ r₂ + 1 < t ∧ r₁ ≠ r₂ ∧
      ((r₁ ∈ I₁ ∧ r₁ + 1 ∉ I₁) ∨ (r₁ ∉ I₁ ∧ r₁ + 1 ∈ I₁)) ∧
      ((r₂ ∈ I₂ ∧ r₂ + 1 ∉ I₂) ∨ (r₂ ∉ I₂ ∧ r₂ + 1 ∈ I₂))) := by
  by_cases hcross : ∃ r, r + 1 < t ∧ ((r ∈ I₁ ∧ r + 1 ∈ I₂) ∨ (r ∈ I₂ ∧ r + 1 ∈ I₁))
  · exact .inl hcross
  push Not at hcross
  -- Define boundary gaps of a nonempty proper subset `I ⊂ range t`
  have hex_bdry : ∀ I : Finset ℕ, I ⊆ range t → I.Nonempty → I ≠ range t →
      ∃ r, r + 1 < t ∧ ((r ∈ I ∧ r + 1 ∉ I) ∨ (r ∉ I ∧ r + 1 ∈ I)) := by
    intro I hsub hne hneq
    by_contra! hall
    have hstep : ∀ k < t, (k ∈ I ↔ 0 ∈ I) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hp := ih (by omega)
        have hno := hall k hk
        tauto
    by_cases h0 : 0 ∈ I
    · apply hneq; ext k; simp only [mem_range]
      exact ⟨fun hk => mem_range.mp (hsub hk), fun hk => (hstep k hk).mpr h0⟩
    · obtain ⟨x, hx⟩ := hne
      exact h0 ((hstep x (mem_range.mp (hsub hx))).mp hx)
  have h1neq : I₁ ≠ range t := by
    intro heq
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < I₂.card)
    have hx_lt := mem_range.mp (h2sub hx)
    by_cases hx0 : x = 0
    · exact (hcross 0 (by omega)).2 (hx0 ▸ hx) (heq ▸ mem_range.mpr (by omega))
    · exact (hcross (x - 1) (by omega)).1 (heq ▸ mem_range.mpr (by omega)) (by simpa [show x - 1 + 1 = x by omega] using hx)
  have h2neq : I₂ ≠ range t := by
    intro heq
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < I₁.card)
    have hx_lt := mem_range.mp (h1sub hx)
    by_cases hx0 : x = 0
    · exact (hcross 0 (by omega)).1 (hx0 ▸ hx) (heq ▸ mem_range.mpr (by omega))
    · exact (hcross (x - 1) (by omega)).2 (heq ▸ mem_range.mpr (by omega)) (by simpa [show x - 1 + 1 = x by omega] using hx)
  obtain ⟨r₁, hr₁, hbd₁⟩ := hex_bdry I₁ h1sub (card_pos.mp (by omega)) h1neq
  obtain ⟨r₂, hr₂, hbd₂⟩ := hex_bdry I₂ h2sub (card_pos.mp (by omega)) h2neq
  by_cases hne12 : r₁ ≠ r₂
  · exact .inr ⟨r₁, r₂, hr₁, hr₂, hne12, hbd₁, hbd₂⟩
  push Not at hne12; subst r₂
  -- `r₁` is a boundary gap for BOTH `I₁` and `I₂`!
  -- Could `I₁` or `I₂` have a SECOND boundary gap `r' ≠ r₁`?
  by_cases hex1 : ∃ r', r' + 1 < t ∧ r' ≠ r₁ ∧ ((r' ∈ I₁ ∧ r' + 1 ∉ I₁) ∨ (r' ∉ I₁ ∧ r' + 1 ∈ I₁))
  · obtain ⟨r', hr', hne', hbd'⟩ := hex1
    exact .inr ⟨r', r₁, hr', hr₁, hne', hbd', hbd₂⟩
  by_cases hex2 : ∃ r', r' + 1 < t ∧ r' ≠ r₁ ∧ ((r' ∈ I₂ ∧ r' + 1 ∉ I₂) ∨ (r' ∉ I₂ ∧ r' + 1 ∈ I₂))
  · obtain ⟨r', hr', hne', hbd'⟩ := hex2
    exact .inr ⟨r₁, r', hr₁, hr', hne'.symm, hbd₁, hbd'⟩
  -- Otherwise `r₁` is the UNIQUE boundary gap of BOTH `I₁` AND `I₂`!
  push Not at hex1 hex2
  -- So each of `I₁, I₂` is constant on `{0..r₁}` and constant on `{r₁+1..t-1}`!
  have hconst : ∀ I : Finset ℕ, (∀ r', r' + 1 < t → r' ≠ r₁ → ¬ ((r' ∈ I ∧ r' + 1 ∉ I) ∨ (r' ∉ I ∧ r' + 1 ∈ I))) →
      (∀ k ≤ r₁, k ∈ I ↔ r₁ ∈ I) ∧ (∀ k, r₁ + 1 ≤ k → k < t → (k ∈ I ↔ r₁ + 1 ∈ I)) := by
    intro I hno
    constructor
    · intro k hk
      have hdown : ∀ d, d ≤ r₁ → (r₁ - d ∈ I ↔ r₁ ∈ I) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hp := ih (by omega)
          have hstep := hno (r₁ - (d + 1)) (by omega) (by omega)
          have heq : r₁ - (d + 1) + 1 = r₁ - d := by omega
          rw [heq] at hstep; tauto
      simpa [show r₁ - (r₁ - k) = k by omega] using hdown (r₁ - k) (by omega)
    · intro k hk1 hkt
      have hup : ∀ d, r₁ + 1 + d < t → (r₁ + 1 + d ∈ I ↔ r₁ + 1 ∈ I) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hp := ih (by omega)
          have hstep := hno (r₁ + 1 + d) (by omega) (by omega)
          have heq : r₁ + 1 + d + 1 = r₁ + 1 + (d + 1) := by omega
          rw [heq] at hstep; tauto
      simpa [show r₁ + 1 + (k - (r₁ + 1)) = k by omega] using hup (k - (r₁ + 1)) (by omega)
  obtain ⟨h1L, h1R⟩ := hconst I₁ (fun r' hr' hne h => by
    have := hex1 r' hr' hne; tauto)
  obtain ⟨h2L, h2R⟩ := hconst I₂ (fun r' hr' hne h => by
    have := hex2 r' hr' hne; tauto)
  rcases hbd₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hbd₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · -- Both on `{0..r₁}`, and `|I₁| ≥ 2` ⇒ `r₁ ≥ 1`, so `(0, 1)` has `0 ∈ I₁` and `1 ∈ I₂`!
    have hr1pos : 1 ≤ r₁ := by
      have hsub : I₁ ⊆ range (r₁ + 1) := by
        intro x hx; rw [mem_range]
        by_contra hgt
        exact h1b ((h1R x (by omega) (mem_range.mp (h1sub hx))).mp hx)
      have := card_le_card hsub; rw [card_range] at this; omega
    exact False.elim ((hcross 0 (by omega)).1 ((h1L 0 (by omega)).mpr h1a) ((h2L 1 (by omega)).mpr h2a))
  · exact False.elim ((hcross r₁ hr₁).1 h1a h2b)
  · exact False.elim ((hcross r₁ hr₁).2 h2a h1b)
  · -- Both on `{r₁+1..t-1}`, and `|I₁| ≥ 2` ⇒ `r₁ + 2 < t`, so `(r₁+1, r₁+2)` crosses!
    have hr1lt : r₁ + 2 < t := by
      have hsub : I₁ ⊆ Ico (r₁ + 1) t := by
        intro x hx; rw [mem_Ico]
        refine ⟨?_, mem_range.mp (h1sub hx)⟩
        by_contra hlt
        exact h1a ((h1L x (by omega)).mp hx)
      have := card_le_card hsub; rw [Nat.card_Ico] at this; omega
    exact False.elim ((hcross (r₁ + 1) hr1lt).1 h1b ((h2R (r₁ + 2) (by omega) hr1lt).mpr h2b))

/-- **Uniform-`δ` Enomoto (1984) / FKV (2016) Theorem 2.7:**
If `S` is 3-connected of order `≥ 5`, `3 ≤ δ`, `∀ v ∈ S, δ ≤ deg G S v`, and `x ≠ b ∈ S`,
then `G[S]` contains a simple `x, b`-path of edge-length at least `min (S.card - 1) (2 * δ - 2)`. -/
theorem enomoto_uniform {S : Finset V} (hcard : 5 ≤ S.card) (h3 : ThreeOn G S)
    {δ : ℕ} (hδ : 3 ≤ δ) (hdeg : ∀ v ∈ S, δ ≤ deg G S v)
    {x b : V} (hx : x ∈ S) (hb : b ∈ S) (hxb : x ≠ b) :
    ∃ ℓ : ℕ, min (S.card - 1) (2 * δ - 2) ≤ ℓ ∧ HasPathIn G S x b ℓ := by
  -- Pick a longest simple `x, b`-path `P` in `S`!
  let lens := (range (S.card + 1)).filter (fun m => ∃ ℓ, m = ℓ + 1 ∧ HasPathIn G S x b ℓ)
  have hne_lens : lens.Nonempty := by
    obtain ⟨L, hLp, hLsub, hne, hhd, htl⟩ := (connOn_iff.mp h3.1.1) x hx b hb
    have hpos : 1 ≤ L.length := List.length_pos_iff.mpr hne
    have hle : L.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hLp.1]
      exact card_le_card (fun v hv => hLsub v (List.mem_toFinset.mp hv))
    exact ⟨L.length, mem_filter.mpr ⟨mem_range.mpr (by omega), L.length - 1, by omega,
      L, hLp, hLsub, by omega, hne, hhd, htl⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := lens.exists_max_image id hne_lens
  obtain ⟨L, rfl, P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ := (mem_filter.mp hm_mem).2
  have hPmax : ∀ ℓ', HasPathIn G S x b ℓ' → ℓ' ≤ L := by
    intro ℓ' hp'
    rcases hp' with ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩
    have hQle : Q.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hQp.1]
      exact card_le_card (fun v hv => hQsub v (List.mem_toFinset.mp hv))
    have hmem' : ℓ' + 1 ∈ lens := mem_filter.mpr ⟨mem_range.mpr (by omega), ℓ', rfl,
      ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩⟩
    have := hm_max (ℓ' + 1) hmem'
    dsimp only [id] at this; omega
  have hP_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have h1 : P.length = 1 := by omega
    have heq : P.head hPne = P.getLast hPne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    exact hxb (hPhd.symm.trans (heq.trans hPtl))
  -- If `S.card - 1 ≤ L`, already Hamiltonian!
  by_cases hham : S.card - 1 ≤ L
  · exact ⟨L, (min_le_left _ _).trans hham, P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩
  -- Otherwise `S \ P.toFinset` is nonempty!
  have hPcard : P.toFinset.card = L + 1 := by rw [List.toFinset_card_of_nodup hPp.1]; exact hPlen
  have hPsubF : P.toFinset ⊆ S := fun v hv => hPsub v (List.mem_toFinset.mp hv)
  -- First show `2 ≤ L` (`3 ≤ P.length`): if `L = 1`, `x` and `b` have neighbors in connected `S \ {x, b}`!
  have hLge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hPeq : P.toFinset = {x, b} := by
      apply eq_of_subset_of_card_le
      · intro v hv; simp only [mem_insert, mem_singleton]
        have hvL := List.mem_toFinset.mp hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvL
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · left; rw [← hPhd, List.head_eq_getElem_zero]
        · right; rw [← hPtl, List.getLast_eq_getElem]; congr 1; omega
      · rw [card_pair hxb, hPcard]; omega
    have hex_u : ∃ u ∈ S, u ≠ x ∧ u ≠ b ∧ G.Adj x u := by
      have hdx := hdeg x hx
      have hpos : 0 < ((S.filter (G.Adj x)).erase b).card := by
        by_cases hbm : b ∈ S.filter (G.Adj x)
        · rw [card_erase_of_mem hbm]; change 0 < deg G S x - 1; omega
        · rw [erase_eq_of_notMem hbm]; change 0 < deg G S x; omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      obtain ⟨hub, huf⟩ := mem_erase.mp hu
      obtain ⟨huS, hxu⟩ := mem_filter.mp huf
      exact ⟨u, huS, hxu.ne.symm, hub, hxu⟩
    have hex_w : ∃ w ∈ S, w ≠ x ∧ w ≠ b ∧ G.Adj b w := by
      have hdb := hdeg b hb
      have hpos : 0 < ((S.filter (G.Adj b)).erase x).card := by
        by_cases hxm : x ∈ S.filter (G.Adj b)
        · rw [card_erase_of_mem hxm]; change 0 < deg G S b - 1; omega
        · rw [erase_eq_of_notMem hxm]; change 0 < deg G S b; omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      obtain ⟨hwx, hwf⟩ := mem_erase.mp hw
      obtain ⟨hwS, hbw⟩ := mem_filter.mp hwf
      exact ⟨w, hwS, hwx, hbw.ne.symm, hbw⟩
    obtain ⟨u, huS, hux, hub, hxu⟩ := hex_u
    obtain ⟨w, hwS, hwx, hwb, hbw⟩ := hex_w
    obtain ⟨Q, hQp, hQsub, hnx, hnb, hQne, hQhd, hQtl⟩ :=
      (threeOn_iff.mp h3).2 x hx b hb u huS w hwS hux hub hwx hwb
    let Q' := x :: (Q ++ [b])
    have hQ'nd : Q'.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hQp.1, List.nodup_singleton b, fun a ha c hc heq => by
        simp at hc; subst hc; exact hnb (heq ▸ ha)⟩⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact hnx h1
      · simp at h2; exact hxb h2
    have hQ'ch : Q'.IsChain G.Adj := by
      have h1 : (Q ++ [b]).IsChain G.Adj := by
        rw [Kopylov.isChain_iff_get]
        intro i hi; rw [List.length_append, List.length_singleton] at hi
        by_cases hlt' : i + 1 < Q.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']
          exact (Kopylov.isChain_iff_get Q).mp hQp.2 i hlt'
        · have heq : i + 1 = Q.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h0 : i + 1 - Q.length = 0 := by omega
          simp only [h0, List.getElem_singleton]
          have hlast : Q[i]'(by omega) = Q.getLast hQne := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hlast, hQtl]; exact hbw.symm
      cases hQeq : Q with
      | nil => exact absurd hQeq hQne
      | cons a t =>
        have ha : a = u := by rw [← hQhd]; simp [hQeq]
        subst ha
        rw [hQeq] at h1
        simpa [Q', hQeq] using List.isChain_cons_cons.mpr ⟨hxu, h1⟩
    have hQ'path : HasPathIn G S x b (Q.length + 1) := by
      refine ⟨Q', ⟨hQ'nd, hQ'ch⟩, ?_, by simp [Q'], by simp [Q'], rfl, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx
        · rcases List.mem_append.mp hv' with h1 | h2
          · exact hQsub v h1
          · simp at h2; exact h2 ▸ hb
      · simp [Q']
    have := hPmax (Q.length + 1) hQ'path
    have := List.length_pos_iff.mpr hQne
    omega
  -- Pick a connected component `K` of `S \ P.toFinset`!
  let Out := S \ P.toFinset
  have hOut_ne : Out.Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_eq_card hPsubF
    change Out.card + P.toFinset.card = S.card at h1
    omega
  obtain ⟨z0, hz0⟩ := hOut_ne
  let K := Out.filter (fun w => ∃ Q : List V, IsSimplePath G Q ∧ (∀ v ∈ Q, v ∈ Out) ∧
    ∃ hne : Q ≠ [], Q.head hne = w ∧ Q.getLast hne = z0)
  have hz0K : z0 ∈ K := mem_filter.mpr ⟨hz0, [z0], by simp [IsSimplePath, hz0]⟩
  have hKsub : K ⊆ Out := filter_subset _ _
  have hKsubS : K ⊆ S := hKsub.trans sdiff_subset
  have hKdisjP : Disjoint K P.toFinset := disjoint_sdiff_self_left.mono_left hKsub
  -- `K` is closed under edges into `Out`!
  have hKclosed : ∀ a ∈ K, ∀ y ∈ Out, G.Adj a y → y ∈ K := by
    intro a ha y hyOut hadj
    obtain ⟨_, Q, hQp, hQsub, hQne, hQhd, hQtl⟩ := mem_filter.mp ha
    by_cases hyQ : y ∈ Q
    · obtain ⟨l, r, hlr⟩ := List.append_of_mem hyQ
      have hsuf : (y :: r) <:+ Q := ⟨l, hlr.symm⟩
      refine mem_filter.mpr ⟨hyOut, y :: r, ⟨hQp.1.sublist hsuf.sublist, hQp.2.suffix hsuf⟩,
        fun v hv => hQsub v (hsuf.subset hv), by simp, rfl, ?_⟩
      exact (getLast_of_append_cons hlr hQne).trans hQtl
    · refine mem_filter.mpr ⟨hyOut, y :: Q, ⟨List.nodup_cons.mpr ⟨hyQ, hQp.1⟩, ?_⟩, ?_,
        by simp, rfl, by simpa [List.getLast_cons hQne] using hQtl⟩
      · cases Q with
        | nil => contradiction
        | cons a' t =>
          change a' = a at hQhd; subst a'
          exact List.isChain_cons_cons.mpr ⟨hadj.symm, hQp.2⟩
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hvQ
        · exact hyOut
        · exact hQsub v hvQ
  -- `K` is connected!
  have hKconn : ConnOn G K := by
    rw [connOn_iff]
    intro u hu v hv
    obtain ⟨_, Q1, hQ1p, hQ1sub, hQ1ne, hQ1hd, hQ1tl⟩ := mem_filter.mp hu
    obtain ⟨_, Q2, hQ2p, hQ2sub, hQ2ne, hQ2hd, hQ2tl⟩ := mem_filter.mp hv
    have hQ1inK : ∀ w ∈ Q1, w ∈ K := by
      intro w hw
      obtain ⟨l, r, hlr⟩ := List.append_of_mem hw
      have hsuf : (w :: r) <:+ Q1 := ⟨l, hlr.symm⟩
      refine mem_filter.mpr ⟨hQ1sub w hw, w :: r, ⟨hQ1p.1.sublist hsuf.sublist, hQ1p.2.suffix hsuf⟩,
        fun a ha => hQ1sub a (hsuf.subset ha), by simp, rfl, ?_⟩
      exact (getLast_of_append_cons hlr hQ1ne).trans hQ1tl
    have hQ2inK : ∀ w ∈ Q2, w ∈ K := by
      intro w hw
      obtain ⟨l, r, hlr⟩ := List.append_of_mem hw
      have hsuf : (w :: r) <:+ Q2 := ⟨l, hlr.symm⟩
      refine mem_filter.mpr ⟨hQ2sub w hw, w :: r, ⟨hQ2p.1.sublist hsuf.sublist, hQ2p.2.suffix hsuf⟩,
        fun a ha => hQ2sub a (hsuf.subset ha), by simp, rfl, ?_⟩
      exact (getLast_of_append_cons hlr hQ2ne).trans hQ2tl
    let raw := Q1 ++ Q2.reverse.tail
    have hQ2rev := Kopylov.isSimplePath_reverse hQ2p
    have hQ2rev_ne : Q2.reverse ≠ [] := by simp [hQ2ne]
    have hraw_ne : raw ≠ [] := by intro h; exact hQ1ne (List.append_eq_nil_iff.mp h).1
    have hraw_ch : raw.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro i hi; rw [List.length_append] at hi
      by_cases h1 : i + 1 < Q1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (Kopylov.isChain_iff_get Q1).mp hQ1p.2 i h1
      · by_cases h2 : i + 1 = Q1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hl1 : Q1[i]'(by omega) = z0 := by rw [← hQ1tl, List.getLast_eq_getElem]; congr 1; omega
          have h0 : i + 1 - Q1.length = 0 := by omega
          simp only [h0, List.getElem_tail]
          have hr0 : Q2.reverse[0]'(by rw [List.length_reverse]; exact List.length_pos_iff.mpr hQ2ne) = z0 := by
            rw [← List.head_eq_getElem_zero hQ2rev_ne, List.head_reverse]; exact hQ2tl
          rw [hl1, ← hr0]
          exact (Kopylov.isChain_iff_get Q2.reverse).mp hQ2rev.2 0 (by
            have := @List.length_tail V Q2.reverse; omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_tail]
          have hstep := (Kopylov.isChain_iff_get Q2.reverse).mp hQ2rev.2 (i - Q1.length + 1) (by
            have := @List.length_tail V Q2.reverse; omega)
          have hidx : i + 1 - Q1.length + 1 = i - Q1.length + 1 + 1 := by omega
          simpa [hidx] using hstep
    obtain ⟨L', hL'p, hL'sub, hL'ne, hL'hd, hL'tl⟩ := Kopylov.simplify_chain raw hraw_ne hraw_ch
    refine ⟨L', hL'p, ?_, hL'ne, ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp (hL'sub w hw) with h1 | h2
      · exact hQ1inK w h1
      · exact hQ2inK w (List.mem_reverse.mp (List.mem_of_mem_tail h2))
    · rw [hL'hd, List.head_append_of_ne_nil hQ1ne]; exact hQ1hd
    · rw [hL'tl]
      have hQ2r_hd : Q2.reverse.head hQ2rev_ne = z0 := by rw [List.head_reverse]; exact hQ2tl
      have hQ2r_tl : Q2.reverse.getLast hQ2rev_ne = v := by rw [List.getLast_reverse]; exact hQ2hd
      by_cases ht : Q2.reverse.tail = []
      · have hzv : z0 = v := hQ2r_hd.symm.trans ((head_eq_getLast_of_tail_nil Q2.reverse hQ2rev_ne ht).trans hQ2r_tl)
        simp only [raw, ht, List.append_nil]; exact hQ1tl.trans hzv
      · rw [List.getLast_append_of_ne_nil _ ht]
        exact (getLast_tail_eq Q2.reverse hQ2rev_ne ht).trans hQ2r_tl
  -- Attachments of `K` on `P`, indexed by `I_A ⊆ range P.length`!
  let I_A := (range P.length).filter (fun i => ∃ hi : i < P.length, ∃ w ∈ K, G.Adj (P[i]'hi) w)
  let A := P.toFinset.filter (fun v => ∃ w ∈ K, G.Adj v w)
  have hAcard : I_A.card = A.card := by
    refine card_bij (fun i hi => P[i]'(mem_range.mp (mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, hi', w, hwK, hadj⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi'), w, hwK, hadj⟩
    · intro i1 h1 i2 h2 heq
      have h1' := mem_range.mp (mem_filter.mp h1).1
      have h2' := mem_range.mp (mem_filter.mp h2).1
      exact congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
    · intro v hv
      obtain ⟨hvP, w, hwK, hadj⟩ := mem_filter.mp hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hi, w, hwK, hadj⟩, rfl⟩
  -- Every edge from `K` into `S` ends in `K ∪ A`!
  have hK_nbrs : ∀ w ∈ K, ∀ y ∈ S, G.Adj w y → y ∈ K ∨ y ∈ A := by
    intro w hwK y hyS hadj
    by_cases hyP : y ∈ P.toFinset
    · exact .inr (mem_filter.mpr ⟨hyP, w, hwK, hadj.symm⟩)
    · exact .inl (hKclosed w hwK y (mem_sdiff.mpr ⟨hyS, hyP⟩) hadj)
  -- Helper: NO 2-vertex set `{c₁, c₂} ⊆ S` can separate a nonempty subset `X ⊆ S` from a vertex `y ∈ S \ X`!
  have hno2cut : ∀ (X : Finset V) (c₁ c₂ y : V),
      X ⊆ S → X.Nonempty → c₁ ∈ S → c₂ ∈ S → y ∈ S →
      c₁ ∉ X → c₂ ∉ X → y ∉ X → y ≠ c₁ → y ≠ c₂ →
      (∀ a ∈ X, ∀ v ∈ S, G.Adj a v → v ∈ X ∨ v = c₁ ∨ v = c₂) → False := by
    intro X c₁ c₂ y hXS hXne hc1 hc2 hyS hc1X hc2X hyX hyc1 hyc2 hsep
    obtain ⟨u0, hu0X⟩ := hXne
    have hu0c1 : u0 ≠ c₁ := fun e => hc1X (e ▸ hu0X)
    have hu0c2 : u0 ≠ c₂ := fun e => hc2X (e ▸ hu0X)
    obtain ⟨Q, hQp, hQsub, hnc1, hnc2, hQne, hQhd, hQtl⟩ :=
      (threeOn_iff.mp h3).2 c₁ hc1 c₂ hc2 u0 (hXS hu0X) y hyS hu0c1 hu0c2 hyc1 hyc2
    let idxX := (range Q.length).filter (fun i => ∃ hi : i < Q.length, Q[i]'hi ∈ X)
    have h0mem : 0 ∈ idxX := mem_filter.mpr ⟨mem_range.mpr (List.length_pos_iff.mpr hQne),
      List.length_pos_iff.mpr hQne, by rw [← List.head_eq_getElem_zero hQne, hQhd]; exact hu0X⟩
    let imax := idxX.max' ⟨0, h0mem⟩
    obtain ⟨hmax_lt, hQmax⟩ := (mem_filter.mp (idxX.max'_mem ⟨0, h0mem⟩)).2
    have hmax_lt1 : imax + 1 < Q.length := by
      by_contra hge
      have heq : imax = Q.length - 1 := by omega
      have hEqy : Q[imax]'hmax_lt = y := by rw [← hQtl, List.getLast_eq_getElem]; congr 1
      exact hyX (hEqy ▸ hQmax)
    have hnext_not : Q[imax + 1]'hmax_lt1 ∉ X := by
      intro hm
      have := idxX.le_max' (imax + 1) (mem_filter.mpr ⟨mem_range.mpr hmax_lt1, hmax_lt1, hm⟩)
      omega
    have hadj := (Kopylov.isChain_iff_get Q).mp hQp.2 imax hmax_lt1
    rcases hsep _ hQmax _ (hQsub _ (List.getElem_mem _)) hadj with h1 | h2 | h3'
    · exact hnext_not h1
    · exact hnc1 (h2 ▸ List.getElem_mem _)
    · exact hnc2 (h3' ▸ List.getElem_mem _)
  -- Therefore `3 ≤ A.card`!
  set t := I_A.card
  have ht3 : 3 ≤ t := by
    by_contra hlt
    have hAle2 : A.card ≤ 2 := by omega
    have hAsubP : A ⊆ P.toFinset := filter_subset _ _
    have hPdiff : 0 < (P.toFinset \ A).card := by
      have := card_sdiff_add_card_eq_card hAsubP; omega
    obtain ⟨y, hy⟩ := card_pos.mp hPdiff
    obtain ⟨hyP, hyA⟩ := mem_sdiff.mp hy
    have hP2 : 2 ≤ (P.toFinset.erase y).card := by rw [card_erase_of_mem hyP]; omega
    have hAsub_er : A ⊆ P.toFinset.erase y := fun v hv => mem_erase.mpr ⟨fun e => hyA (e ▸ hv), hAsubP hv⟩
    -- Pick `{c₁, c₂} ⊆ P.toFinset.erase y` covering `A`!
    obtain ⟨c₁, c₂, hc1, hc2, hcov⟩ : ∃ c₁ c₂, c₁ ∈ P.toFinset.erase y ∧ c₂ ∈ P.toFinset.erase y ∧
        ∀ v ∈ A, v = c₁ ∨ v = c₂ := by
      have hcard012 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      rcases hcard012 with h0 | h1 | h2
      · obtain ⟨c₁, hc1⟩ := card_pos.mp (by omega : 0 < (P.toFinset.erase y).card)
        exact ⟨c₁, c₁, hc1, hc1, fun v hv => by rw [card_eq_zero.mp h0] at hv; exact absurd hv (notMem_empty v)⟩
      · obtain ⟨c₁, hAeq⟩ := card_eq_one.mp h1
        exact ⟨c₁, c₁, hAsub_er (hAeq ▸ mem_singleton_self c₁), hAsub_er (hAeq ▸ mem_singleton_self c₁),
          fun v hv => .inl (mem_singleton.mp (hAeq ▸ hv))⟩
      · obtain ⟨c₁, c₂, _, hAeq⟩ := card_eq_two.mp h2
        refine ⟨c₁, c₂, hAsub_er (hAeq ▸ mem_insert_self _ _),
          hAsub_er (hAeq ▸ mem_insert_of_mem (mem_singleton_self _)), fun v hv => ?_⟩
        rw [hAeq] at hv; simpa using hv
    apply hno2cut K c₁ c₂ y hKsubS ⟨z0, hz0K⟩
      (hPsubF (mem_of_mem_erase hc1)) (hPsubF (mem_of_mem_erase hc2)) (hPsubF hyP)
      (fun h => Finset.disjoint_left.mp hKdisjP h (mem_of_mem_erase hc1))
      (fun h => Finset.disjoint_left.mp hKdisjP h (mem_of_mem_erase hc2))
      (fun h => Finset.disjoint_left.mp hKdisjP h hyP)
      (mem_erase.mp hc1).1.symm (mem_erase.mp hc2).1.symm
    intro a ha v hvS hav
    rcases hK_nbrs a ha v hvS hav with hvK | hvA
    · exact .inl hvK
    · exact .inr (hcov v hvA)
  -- Order `I_A` as `emb : Fin t ↪o ℕ` (`emb 0 < emb 1 < ... < emb (t - 1) < P.length`)!
  let emb := I_A.orderEmbOfFin rfl
  have hemb_mem : ∀ r : Fin t, emb r ∈ I_A := fun r => orderEmbOfFin_mem I_A rfl r
  have hemb_lt : ∀ r : Fin t, emb r < P.length := fun r => mem_range.mp (mem_filter.mp (hemb_mem r)).1
  have hemb_strict : ∀ r1 r2 : Fin t, r1 < r2 → emb r1 < emb r2 := fun r1 r2 h => emb.strictMono h
  have hemb_surj : ∀ idx ∈ I_A, ∃ j : Fin t, emb j = idx := by
    intro idx hidx
    have hmem : idx ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin I_A rfl]; exact hidx
    exact Set.mem_range.mp hmem
  -- Key splicing lemma: a path of length `ℓ` in `K` between a neighbor of `P[emb r]` and a neighbor of `P[emb (r+1)]`
  -- forces `ℓ + 2 ≤ emb (r + 1) - emb r`!
  have hgap_splice : ∀ (r : ℕ) (hr : r + 1 < t) {u w : V} {ℓ : ℕ},
      G.Adj (P[emb ⟨r, by omega⟩]'(hemb_lt _)) u →
      G.Adj (P[emb ⟨r + 1, hr⟩]'(hemb_lt _)) w →
      HasPathIn G K u w ℓ → ℓ + 2 ≤ emb ⟨r + 1, hr⟩ - emb ⟨r, by omega⟩ := by
    intro r hr u w ℓ hru hrw ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩
    set i1 := emb ⟨r, by omega⟩
    set i2 := emb ⟨r + 1, hr⟩
    have hi12 : i1 < i2 := hemb_strict ⟨r, by omega⟩ ⟨r + 1, hr⟩ (by simp [Fin.lt_def])
    have hi2_lt : i2 < P.length := hemb_lt ⟨r + 1, hr⟩
    let L1 := Kopylov.sliceFwd P 0 i1
    let L2 := Kopylov.sliceFwd P i2 (P.length - 1)
    have hL1p := Kopylov.sliceFwd_isSimplePath hPp (a := 0) (b := i1) (by omega) (by omega)
    have hL2p := Kopylov.sliceFwd_isSimplePath hPp (a := i2) (b := P.length - 1) (by omega) (by omega)
    have hL1len : L1.length = i1 + 1 := Kopylov.sliceFwd_length (by omega) (by omega)
    have hL2len : L2.length = P.length - i2 := by
      rw [Kopylov.sliceFwd_length (by omega) (by omega)]; omega
    let R := L1 ++ Q ++ L2
    have hRlen : R.length = i1 + 1 + (ℓ + 1) + (P.length - i2) := by
      simp only [R, List.length_append, hL1len, hQlen, hL2len]
    have hRsub : ∀ v ∈ R, v ∈ S := by
      intro v hv
      rcases List.mem_append.mp hv with h12 | h3'
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨j, _, _, hj, rfl⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp h1
          exact hPsub _ (List.getElem_mem hj)
        · exact hKsubS (hQsub v h2)
      · obtain ⟨j, _, _, hj, rfl⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp h3'
        exact hPsub _ (List.getElem_mem hj)
    have hdisj1Q : ∀ v ∈ L1, v ∉ Q := by
      intro v hv1 hvQ
      obtain ⟨j, _, _, hj, rfl⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp hv1
      exact Finset.disjoint_left.mp hKdisjP (hQsub _ hvQ) (List.mem_toFinset.mpr (List.getElem_mem hj))
    have hdisjQL2 : ∀ v ∈ Q, v ∉ L2 := by
      intro v hvQ hv2
      obtain ⟨j, _, _, hj, rfl⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp hv2
      exact Finset.disjoint_left.mp hKdisjP (hQsub _ hvQ) (List.mem_toFinset.mpr (List.getElem_mem hj))
    have hdisj12 : ∀ v ∈ L1, v ∉ L2 := by
      intro v hv1 hv2
      obtain ⟨j1, _, hj1le, hj1, rfl⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp hv1
      obtain ⟨j2, hj2ge, _, hj2, heq⟩ := (Kopylov.mem_sliceFwd_iff (by omega) (by omega)).mp hv2
      have hfin := congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
      dsimp only at hfin; omega
    have hRnd : R.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨hL1p.1, hQp.1, fun a ha b hb h => hdisj1Q a ha (h ▸ hb)⟩,
        hL2p.1, fun a ha b hb h => ?_⟩
      rcases List.mem_append.mp ha with h1 | h2
      · exact hdisj12 a h1 (h ▸ hb)
      · exact hdisjQL2 a h2 (h ▸ hb)
    have hRch : R.IsChain G.Adj := by
      rw [Kopylov.isChain_iff_get]
      intro j hj
      have hjR : j + 1 < (L1 ++ Q).length + L2.length := by
        dsimp only [R] at hj; rw [List.length_append] at hj; exact hj
      have h1Qlen : (L1 ++ Q).length = L1.length + Q.length := List.length_append
      by_cases hc1 : j + 1 < L1.length
      · dsimp only [R]
        rw [List.getElem_append_left (by omega : j < (L1 ++ Q).length),
            List.getElem_append_left (by omega : j + 1 < (L1 ++ Q).length),
            List.getElem_append_left (by omega : j < L1.length),
            List.getElem_append_left hc1]
        exact (Kopylov.isChain_iff_get L1).mp hL1p.2 j hc1
      · by_cases hc2 : j + 1 = L1.length
        · dsimp only [R]
          rw [List.getElem_append_left (by omega : j < (L1 ++ Q).length),
              List.getElem_append_left (by omega : j + 1 < (L1 ++ Q).length),
              List.getElem_append_left (by omega : j < L1.length),
              List.getElem_append_right (by omega : L1.length ≤ j + 1)]
          have hj1 : L1[j]'(by omega) = P[i1]'(by omega) := by
            rw [Kopylov.sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
          have hj2 : Q[j + 1 - L1.length]'(by omega) = u := by
            rw [← hQhd, List.head_eq_getElem_zero]; congr 1; omega
          rw [hj1, hj2]; exact hru
        · by_cases hc3 : j + 1 < (L1 ++ Q).length
          · dsimp only [R]
            rw [List.getElem_append_left (by omega : j < (L1 ++ Q).length),
                List.getElem_append_left hc3,
                List.getElem_append_right (by omega : L1.length ≤ j),
                List.getElem_append_right (by omega : L1.length ≤ j + 1)]
            have hstep := (Kopylov.isChain_iff_get Q).mp hQp.2 (j - L1.length) (by omega)
            have hidx : j + 1 - L1.length = j - L1.length + 1 := by omega
            simpa [hidx] using hstep
          · by_cases hc4 : j + 1 = (L1 ++ Q).length
            · dsimp only [R]
              rw [List.getElem_append_left (by omega : j < (L1 ++ Q).length),
                  List.getElem_append_right (by omega : (L1 ++ Q).length ≤ j + 1),
                  List.getElem_append_right (by omega : L1.length ≤ j)]
              have hj1 : Q[j - L1.length]'(by omega) = w := by
                rw [← hQtl, List.getLast_eq_getElem]; congr 1; omega
              have hj2 : L2[j + 1 - (L1 ++ Q).length]'(by omega) = P[i2]'hi2_lt := by
                rw [Kopylov.sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
              rw [hj1, hj2]; exact hrw.symm
            · dsimp only [R]
              rw [List.getElem_append_right (by omega : (L1 ++ Q).length ≤ j),
                  List.getElem_append_right (by omega : (L1 ++ Q).length ≤ j + 1)]
              have hstep := (Kopylov.isChain_iff_get L2).mp hL2p.2 (j - (L1 ++ Q).length) (by omega)
              have hidx : j + 1 - (L1 ++ Q).length = j - (L1 ++ Q).length + 1 := by omega
              convert hstep using 2
    have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hRhd : R.head hRne = x := by
      have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h12ne : L1 ++ Q ≠ [] := by intro h; exact hL1ne (List.append_eq_nil_iff.mp h).1
      rw [List.head_append_of_ne_nil h12ne, List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero,
          Kopylov.sliceFwd_getElem (by omega) (by omega), ← List.head_eq_getElem_zero hPne]
      exact hPhd
    have hRtl : R.getLast hRne = b := by
      have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_eq_getElem,
          Kopylov.sliceFwd_getElem (by omega) (by omega)]
      have hEq : P[i2 + (L2.length - 1)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
      rw [hEq, ← List.getLast_eq_getElem hPne]; exact hPtl
    have hmax := hPmax (R.length - 1) ⟨R, ⟨hRnd, hRch⟩, hRsub, by omega, hRne, hRhd, hRtl⟩
    omega
  -- Every consecutive gap `r < t - 1` satisfies `2 ≤ emb (r + 1) - emb r`!
  have hgap2 : ∀ (r : ℕ) (hr : r + 1 < t), 2 ≤ emb ⟨r + 1, hr⟩ - emb ⟨r, by omega⟩ := by
    intro r hr
    obtain ⟨_, u, huK, hru⟩ := (mem_filter.mp (hemb_mem ⟨r, by omega⟩)).2
    obtain ⟨_, w, hwK, hrw⟩ := (mem_filter.mp (hemb_mem ⟨r + 1, hr⟩)).2
    obtain ⟨Q, hQp, hQsub, hQne, hQhd, hQtl⟩ := (connOn_iff.mp hKconn) u huK w hwK
    have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
    have h1 := hgap_splice r hr hru hrw (ℓ := Q.length - 1) ⟨Q, hQp, hQsub, by omega, hQne, hQhd, hQtl⟩
    omega
  -- Helper: telescoping sum of gaps!
  have htelescope : ∀ (f_extra : ℕ → ℕ),
      (∀ (r : ℕ) (hr : r + 1 < t), 2 + f_extra r ≤ emb ⟨r + 1, hr⟩ - emb ⟨r, by omega⟩) →
      2 * (t - 1) + ∑ r ∈ range (t - 1), f_extra r ≤ L := by
    intro f_extra hbd
    have hsum : ∀ m, (hm : m ≤ t - 1) →
        2 * m + ∑ r ∈ range m, f_extra r ≤ emb ⟨m, by omega⟩ - emb ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hp := ihm (by omega)
        have hstep := hbd m (by omega)
        have hle1 : emb ⟨0, by omega⟩ ≤ emb ⟨m, by omega⟩ :=
          (emb.monotone (by simp [Fin.le_def]))
        have hle2 : emb ⟨m, by omega⟩ ≤ emb ⟨m + 1, by omega⟩ :=
          (emb.monotone (by simp [Fin.le_def]))
        rw [sum_range_succ]; omega
    have htop := hsum (t - 1) le_rfl
    have hlast : emb ⟨t - 1, by omega⟩ ≤ L := by have := hemb_lt ⟨t - 1, by omega⟩; omega
    omega
  -- Now prove `2 * δ - 2 ≤ L`!
  suffices hgoal : 2 * δ - 2 ≤ L by
    exact ⟨L, (min_le_right _ _).trans hgoal, P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩
  by_cases htd : δ ≤ t
  · have h := htelescope (fun _ => 0) (fun r hr => by simpa using hgap2 r hr)
    simp at h; omega
  -- Otherwise `s := δ - t ≥ 1`! Every vertex `w ∈ K` has `s ≤ deg G K w`!
  set s := δ - t
  have hs1 : 1 ≤ s := by omega
  have hdegK : ∀ w ∈ K, s ≤ deg G K w := by
    intro w hwK
    have hdw := hdeg w (hKsubS hwK)
    have hsub_nbr : S.filter (G.Adj w) ⊆ K.filter (G.Adj w) ∪ A := by
      intro y hy
      obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
      rcases hK_nbrs w hwK y hyS hadj with hyK | hyA
      · exact mem_union_left _ (mem_filter.mpr ⟨hyK, hadj⟩)
      · exact mem_union_right _ hyA
    have hc1 := (card_le_card hsub_nbr).trans (card_union_le _ _)
    change deg G S w ≤ deg G K w + A.card at hc1
    omega
  have hKge2 : 2 ≤ K.card := by
    have h1 := hdegK z0 hz0K
    have h2 := deg_le_pred G hz0K
    omega
  -- Helper: given a single gap with `+ 2*s` extra, or two distinct gaps each with `+ s` extra, we are DONE!
  have hdone_one : ∀ (r0 : ℕ) (hr0 : r0 + 1 < t),
      2 + 2 * s ≤ emb ⟨r0 + 1, hr0⟩ - emb ⟨r0, by omega⟩ → 2 * δ - 2 ≤ L := by
    intro r0 hr0 hbig
    have h := htelescope (fun r => if r = r0 then 2 * s else 0) (by
      intro r hr; split_ifs with heq
      · subst heq; exact hbig
      · simpa using hgap2 r hr)
    have hsum : ∑ r ∈ range (t - 1), (if r = r0 then 2 * s else 0) = 2 * s := by
      rw [sum_ite_eq' (range (t - 1)) r0 (fun _ => 2 * s), if_pos (mem_range.mpr (by omega))]
    rw [hsum] at h; omega
  have hdone_two : ∀ (r1 r2 : ℕ) (hr1 : r1 + 1 < t) (hr2 : r2 + 1 < t), r1 ≠ r2 →
      2 + s ≤ emb ⟨r1 + 1, hr1⟩ - emb ⟨r1, by omega⟩ →
      2 + s ≤ emb ⟨r2 + 1, hr2⟩ - emb ⟨r2, by omega⟩ → 2 * δ - 2 ≤ L := by
    intro r1 r2 hr1 hr2 hne hbig1 hbig2
    have h := htelescope (fun r => if r = r1 ∨ r = r2 then s else 0) (by
      intro r hr; split_ifs with heq
      · rcases heq with rfl | rfl <;> assumption
      · simpa using hgap2 r hr)
    have hsum : ∑ r ∈ range (t - 1), (if r = r1 ∨ r = r2 then s else 0) = 2 * s := by
      have h1 : (range (t - 1)).filter (fun r => r = r1 ∨ r = r2) = {r1, r2} := by
        ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl) <;> exact ⟨by omega, by simp⟩
      rw [← sum_filter, h1, sum_pair hne]; omega
    rw [hsum] at h; omega
  -- Split into CASE 1 (`TwoOn G K`) vs CASE 2 (`¬ TwoOn G K`)!
  by_cases hK2 : TwoOn G K
  · -- CASE 1: `K` is 2-connected!
    have hszK : s ≤ 1 ∨ 3 ≤ K.card := by
      by_cases h : s ≤ 1
      · exact .inl h
      · right; have := hdegK z0 hz0K; have := deg_le_pred G hz0K; omega
    have hgap_of_ne : ∀ (r : ℕ) (hr : r + 1 < t),
        (∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧
          G.Adj (P[emb ⟨r, by omega⟩]'(hemb_lt _)) u ∧
          G.Adj (P[emb ⟨r + 1, hr⟩]'(hemb_lt _)) w) →
        2 + s ≤ emb ⟨r + 1, hr⟩ - emb ⟨r, by omega⟩ := by
      rintro r hr ⟨u, huK, w, hwK, huw, hru, hrw⟩
      obtain ⟨ℓ, hℓge, hpath⟩ := two_conn_prescribed_path hK2 huK hwK huw
        (fun z hz _ _ => hdegK z hz) hszK
      have := hgap_splice r hr hru hrw hpath
      omega
    -- Show there exist TWO distinct good gaps `r1 ≠ r2`!
    let Good := (range (t - 1)).filter (fun r => ∃ hr : r + 1 < t,
      ∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧
        G.Adj (P[emb ⟨r, by omega⟩]'(hemb_lt _)) u ∧
        G.Adj (P[emb ⟨r + 1, hr⟩]'(hemb_lt _)) w)
    by_cases hG2 : 2 ≤ Good.card
    · obtain ⟨r1, hr1m, r2, hr2m, hne⟩ := one_lt_card.mp (by omega : 1 < Good.card)
      obtain ⟨hr1, hgood1⟩ := (mem_filter.mp hr1m).2
      obtain ⟨hr2, hgood2⟩ := (mem_filter.mp hr2m).2
      exact hdone_two r1 r2 hr1 hr2 hne (hgap_of_ne r1 hr1 hgood1) (hgap_of_ne r2 hr2 hgood2)
    -- Otherwise `Good.card ≤ 1`! Derive contradiction with 3-connectivity!
    exfalso
    -- For every `r ∉ Good`, `P[emb r]` and `P[emb (r+1)]` share a UNIQUE neighbor in `K`!
    have hbad_eq : ∀ (r : ℕ) (hr : r + 1 < t), r ∉ Good →
        ∃ z ∈ K, (∀ u ∈ K, G.Adj (P[emb ⟨r, by omega⟩]'(hemb_lt _)) u → u = z) ∧
                 (∀ w ∈ K, G.Adj (P[emb ⟨r + 1, hr⟩]'(hemb_lt _)) w → w = z) := by
      intro r hr hnot
      obtain ⟨_, u0, hu0K, hru0⟩ := (mem_filter.mp (hemb_mem ⟨r, by omega⟩)).2
      obtain ⟨_, w0, hw0K, hrw0⟩ := (mem_filter.mp (hemb_mem ⟨r + 1, hr⟩)).2
      have hbad : ∀ u ∈ K, ∀ w ∈ K,
          G.Adj (P[emb ⟨r, by omega⟩]'(hemb_lt _)) u →
          G.Adj (P[emb ⟨r + 1, hr⟩]'(hemb_lt _)) w → u = w := by
        intro u hu w hw h1 h2
        by_contra hne
        exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hr, u, hu, w, hw, hne, h1, h2⟩)
      have huw0 : u0 = w0 := hbad u0 hu0K w0 hw0K hru0 hrw0
      refine ⟨u0, hu0K, fun u hu h1 => (hbad u hu w0 hw0K h1 hrw0).trans huw0.symm,
        fun w hw h2 => (hbad u0 hu0K w hw hru0 h2).symm⟩
    -- Split by whether `Good` is empty or `{r0}`!
    by_cases hG0 : Good.card = 0
    · have hall : ∀ r, 0 ≤ r → r < t - 1 → r ∉ Good := fun r _ _ hm => by
        rw [card_eq_zero.mp hG0] at hm; exact notMem_empty r hm
      -- All `0..t-1` only see ONE vertex `z ∈ K`!
      have hrun_full : ∃ z ∈ K, ∀ (j : ℕ) (hj : j < t), ∀ u ∈ K,
          G.Adj (P[emb ⟨j, hj⟩]'(hemb_lt _)) u → u = z := by
        have hstep : ∀ m, 1 ≤ m → m < t →
            ∃ z ∈ K, ∀ (j : ℕ) (hj : j < t), j ≤ m → ∀ u ∈ K,
              G.Adj (P[emb ⟨j, hj⟩]'(hemb_lt _)) u → u = z := by
          intro m hm1 hmt
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm0 : m = 0
            · subst hm0
              obtain ⟨z, hzK, h1, h2⟩ := hbad_eq 0 hmt (hall 0 le_rfl (by omega))
              refine ⟨z, hzK, fun j hj hle u hu hadj => ?_⟩
              by_cases hj0 : j = 0
              · subst hj0; exact h1 u hu hadj
              · have hj1 : j = 1 := by omega
                subst hj1; exact h2 u hu hadj
            · obtain ⟨z, hzK, hprev⟩ := ihm (by omega) (by omega)
              obtain ⟨z', hz'K, h1, h2⟩ := hbad_eq m hmt (hall m (by omega) (by omega))
              obtain ⟨_, um, humK, hrum⟩ := (mem_filter.mp (hemb_mem ⟨m, by omega⟩)).2
              have heq : z' = z := (h1 um humK hrum).symm.trans (hprev m (by omega) le_rfl um humK hrum)
              subst heq
              refine ⟨z', hz'K, fun j hj hle u hu hadj => ?_⟩
              by_cases hjm : j ≤ m
              · exact hprev j hj hjm u hu hadj
              · have hj1 : j = m + 1 := by omega
                subst hj1; exact h2 u hu hadj
        obtain ⟨z, hzK, hallz⟩ := hstep (t - 1) (by omega) (by omega)
        exact ⟨z, hzK, fun j hj => hallz j hj (by omega)⟩
      obtain ⟨z, hzK, hallz⟩ := hrun_full
      have hKez_ne : (K.erase z).Nonempty := by
        rw [← card_pos, card_erase_of_mem hzK]; omega
      let a0 := P[emb ⟨0, by omega⟩]'(hemb_lt _)
      let a1 := P[emb ⟨1, by omega⟩]'(hemb_lt _)
      have ha01 : a1 ≠ a0 := by
        intro heq
        have hfin := congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
        have hlt := hemb_strict ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
        dsimp only at hfin; omega
      apply hno2cut (K.erase z) z a0 a1 ((erase_subset z K).trans hKsubS) hKez_ne
        (hKsubS hzK) (hPsub _ (List.getElem_mem _)) (hPsub _ (List.getElem_mem _))
        (notMem_erase z K)
        (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
        (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
        (fun h => Finset.disjoint_left.mp hKdisjP hzK (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
        ha01
      intro u hu v hvS huv
      obtain ⟨huz, huK⟩ := mem_erase.mp hu
      rcases hK_nbrs u huK v hvS huv with hvK | hvA
      · by_cases hvz : v = z
        · exact .inr (.inl hvz)
        · exact .inl (mem_erase.mpr ⟨hvz, hvK⟩)
      · -- `v ∈ A`: then `v = P[emb j]` for some `j < t`, forcing `u = z`, contradiction!
        obtain ⟨hvP, _, _, _⟩ := mem_filter.mp hvA
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
        have hidx_mem : idx ∈ I_A := mem_filter.mpr ⟨mem_range.mpr hidx, hidx, u, huK, huv.symm⟩
        obtain ⟨j, hj⟩ := hemb_surj idx hidx_mem
        have hadj' : G.Adj (P[emb j]'(hemb_lt j)) u := by simpa [hj] using huv.symm
        exact absurd (hallz j.val j.isLt u huK hadj') huz
    · -- `Good.card = 1`, say `Good = {r0}`!
      have hG1 : Good.card = 1 := by omega
      obtain ⟨r0, hGeq⟩ := card_eq_one.mp hG1
      have hr0_mem : r0 ∈ Good := hGeq ▸ mem_singleton_self r0
      have hr0_lt : r0 + 1 < t := (mem_filter.mp hr0_mem).2.1
      have hnotG : ∀ r, r + 1 < t → r ≠ r0 → r ∉ Good := by
        intro r _ hne hm; rw [hGeq] at hm; exact hne (mem_singleton.mp hm)
      -- Helper for a run `[a..b]` with `a < b`:
      have hrun_seg : ∀ (a b : ℕ) (hb : b < t), a < b → (∀ r, a ≤ r → r < b → r ≠ r0) →
          ∃ z ∈ K, ∀ (j : ℕ) (hj : j < t), a ≤ j → j ≤ b →
            ∀ u ∈ K, G.Adj (P[emb ⟨j, hj⟩]'(hemb_lt _)) u → u = z := by
        intro a b hb hab hne
        have hstep : ∀ d, a + 1 + d ≤ b →
            ∃ z ∈ K, ∀ (j : ℕ) (hj : j < t), a ≤ j → j ≤ a + 1 + d →
              ∀ u ∈ K, G.Adj (P[emb ⟨j, hj⟩]'(hemb_lt _)) u → u = z := by
          intro d
          induction d with
          | zero =>
            intro hd
            obtain ⟨z, hzK, h1, h2⟩ := hbad_eq a (by omega) (hnotG a (by omega) (hne a le_rfl (by omega)))
            refine ⟨z, hzK, fun j hj hge hle u hu hadj => ?_⟩
            · by_cases hja : j = a
              · subst hja; exact h1 u hu hadj
              · have hj1 : j = a + 1 := by omega
                subst hj1; exact h2 u hu hadj
          | succ d ihd =>
            intro hd
            obtain ⟨z, hzK, hprev⟩ := ihd (by omega)
            obtain ⟨z', hz'K, h1, h2⟩ := hbad_eq (a + 1 + d) (by omega)
              (hnotG (a + 1 + d) (by omega) (hne (a + 1 + d) (by omega) (by omega)))
            obtain ⟨_, um, humK, hrum⟩ := (mem_filter.mp (hemb_mem ⟨a + 1 + d, by omega⟩)).2
            have heq : z' = z := (h1 um humK hrum).symm.trans
              (hprev (a + 1 + d) (by omega) (by omega) le_rfl um humK hrum)
            subst heq
            refine ⟨z', hz'K, fun j hj hge hle u hu hadj => ?_⟩
            by_cases hjm : j ≤ a + 1 + d
            · exact hprev j hj hge hjm u hu hadj
            · have hj1 : j = a + 1 + d + 1 := by omega
              subst hj1; exact h2 u hu hadj
        obtain ⟨z, hzK, hzall⟩ := hstep (b - (a + 1)) (by omega)
        exact ⟨z, hzK, fun j hj hge hle => hzall j hj hge (by omega)⟩
      by_cases hr0_0 : r0 = 0
      · -- `r0 = 0`: `[1..t-1]` all see ONLY `z ∈ K`, so `{z, P[emb 0]}` is a 2-cut!
        obtain ⟨z, hzK, hzall⟩ := hrun_seg 1 (t - 1) (by omega) (by omega) (fun r h1 _ => by omega)
        have hKez_ne : (K.erase z).Nonempty := by rw [← card_pos, card_erase_of_mem hzK]; omega
        let a0 := P[emb ⟨0, by omega⟩]'(hemb_lt _)
        let a1 := P[emb ⟨1, by omega⟩]'(hemb_lt _)
        have ha01 : a1 ≠ a0 := by
          intro heq
          have hfin := congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
          have hlt := hemb_strict ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
          dsimp only at hfin; omega
        apply hno2cut (K.erase z) z a0 a1 ((erase_subset z K).trans hKsubS) hKez_ne
          (hKsubS hzK) (hPsub _ (List.getElem_mem _)) (hPsub _ (List.getElem_mem _))
          (notMem_erase z K)
          (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
          (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
          (fun h => Finset.disjoint_left.mp hKdisjP hzK (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
          ha01
        intro u hu v hvS huv
        obtain ⟨huz, huK⟩ := mem_erase.mp hu
        rcases hK_nbrs u huK v hvS huv with hvK | hvA
        · by_cases hvz : v = z
          · exact .inr (.inl hvz)
          · exact .inl (mem_erase.mpr ⟨hvz, hvK⟩)
        · obtain ⟨hvP, _, _, _⟩ := mem_filter.mp hvA
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
          have hidx_mem : idx ∈ I_A := mem_filter.mpr ⟨mem_range.mpr hidx, hidx, u, huK, huv.symm⟩
          obtain ⟨j, hj⟩ := hemb_surj idx hidx_mem
          by_cases hj0 : j.val = 0
          · right; right; dsimp only [a0]; congr 1; rw [← hj]; congr 1; exact Fin.ext hj0
          · have hadj' : G.Adj (P[emb j]'(hemb_lt j)) u := by simpa [hj] using huv.symm
            exact absurd (hzall j.val j.isLt (by omega) (by omega) u huK hadj') huz
      · by_cases hr0_last : r0 = t - 2
        · -- `r0 = t - 2`: `[0..t-2]` all see ONLY `z ∈ K`, so `{z, P[emb (t-1)]}` is a 2-cut!
          obtain ⟨z, hzK, hzall⟩ := hrun_seg 0 (t - 2) (by omega) (by omega) (fun r _ h2 => by omega)
          have hKez_ne : (K.erase z).Nonempty := by rw [← card_pos, card_erase_of_mem hzK]; omega
          let at1 := P[emb ⟨t - 1, by omega⟩]'(hemb_lt _)
          let a0 := P[emb ⟨0, by omega⟩]'(hemb_lt _)
          have ha0t : a0 ≠ at1 := by
            intro heq
            have hfin := congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
            have hlt := hemb_strict ⟨0, by omega⟩ ⟨t - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
            dsimp only at hfin; omega
          apply hno2cut (K.erase z) z at1 a0 ((erase_subset z K).trans hKsubS) hKez_ne
            (hKsubS hzK) (hPsub _ (List.getElem_mem _)) (hPsub _ (List.getElem_mem _))
            (notMem_erase z K)
            (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
            (fun h => Finset.disjoint_left.mp hKdisjP (mem_of_mem_erase h) (List.mem_toFinset.mpr (List.getElem_mem _)))
            (fun h => Finset.disjoint_left.mp hKdisjP hzK (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
            ha0t
          intro u hu v hvS huv
          obtain ⟨huz, huK⟩ := mem_erase.mp hu
          rcases hK_nbrs u huK v hvS huv with hvK | hvA
          · by_cases hvz : v = z
            · exact .inr (.inl hvz)
            · exact .inl (mem_erase.mpr ⟨hvz, hvK⟩)
          · obtain ⟨hvP, _, _, _⟩ := mem_filter.mp hvA
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
            have hidx_mem : idx ∈ I_A := mem_filter.mpr ⟨mem_range.mpr hidx, hidx, u, huK, huv.symm⟩
            obtain ⟨j, hj⟩ := hemb_surj idx hidx_mem
            by_cases hjl : j.val = t - 1
            · right; right; dsimp only [at1]; congr 1; rw [← hj]; congr 1; exact Fin.ext hjl
            · have hadj' : G.Adj (P[emb j]'(hemb_lt j)) u := by simpa [hj] using huv.symm
              exact absurd (hzall j.val j.isLt (by omega) (by omega) u huK hadj') huz
        · -- `1 ≤ r0 ≤ t - 3`: `[0..r0]` only sees `z₁`, `[r0+1..t-1]` only sees `z₂`!
          obtain ⟨z₁, hz₁K, hz₁all⟩ := hrun_seg 0 r0 (by omega) (by omega) (fun r _ h2 => by omega)
          obtain ⟨z₂, hz₂K, hz₂all⟩ := hrun_seg (r0 + 1) (t - 1) (by omega) (by omega) (fun r h1 _ => by omega)
          by_cases hK3 : 3 ≤ K.card
          · -- `{z₁, z₂}` separates `K \ {z₁, z₂}` from `P[emb 0]`!
            have hKdiff_ne : (K \ ({z₁, z₂} : Finset V)).Nonempty := by
              rw [← card_pos]
              have h1 := card_sdiff_add_card_inter K ({z₁, z₂} : Finset V)
              have h2 : (K ∩ ({z₁, z₂} : Finset V)).card ≤ 2 :=
                (card_le_card inter_subset_right).trans card_le_two
              omega
            let a0 := P[emb ⟨0, by omega⟩]'(hemb_lt _)
            apply hno2cut (K \ {z₁, z₂}) z₁ z₂ a0 (sdiff_subset.trans hKsubS) hKdiff_ne
              (hKsubS hz₁K) (hKsubS hz₂K) (hPsub _ (List.getElem_mem _))
              (by simp) (by simp)
              (fun h => Finset.disjoint_left.mp hKdisjP (mem_sdiff.mp h).1 (List.mem_toFinset.mpr (List.getElem_mem _)))
              (fun h => Finset.disjoint_left.mp hKdisjP hz₁K (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
              (fun h => Finset.disjoint_left.mp hKdisjP hz₂K (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
            intro u hu v hvS huv
            obtain ⟨huK, huNot⟩ := mem_sdiff.mp hu
            simp only [mem_insert, mem_singleton, not_or] at huNot
            rcases hK_nbrs u huK v hvS huv with hvK | hvA
            · by_cases hv1 : v = z₁
              · exact .inr (.inl hv1)
              · by_cases hv2 : v = z₂
                · exact .inr (.inr hv2)
                · exact .inl (mem_sdiff.mpr ⟨hvK, by simp [hv1, hv2]⟩)
            · obtain ⟨hvP, _, _, _⟩ := mem_filter.mp hvA
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
              have hidx_mem : idx ∈ I_A := mem_filter.mpr ⟨mem_range.mpr hidx, hidx, u, huK, huv.symm⟩
              obtain ⟨j, hj⟩ := hemb_surj idx hidx_mem
              have hadj' : G.Adj (P[emb j]'(hemb_lt j)) u := by simpa [hj] using huv.symm
              by_cases hjle : j.val ≤ r0
              · exact absurd (hz₁all j.val j.isLt (by omega) hjle u huK hadj') huNot.1
              · exact absurd (hz₂all j.val j.isLt (by omega) (by omega) u huK hadj') huNot.2
          · -- `K.card = 2`: then `deg G K z₁ ≤ 1`, so `s = 1`, `deg G A z₁ ≥ t`, so `z₁` sees `P[emb (t-1)]` → `z₁ = z₂`, impossible since `r0 ∈ Good`!
            have hdz1 : deg G K z₁ ≤ 1 := by have := deg_le_pred G hz₁K; omega
            have hdz1_S := hdeg z₁ (hKsubS hz₁K)
            have hsub_nbr : S.filter (G.Adj z₁) ⊆ K.filter (G.Adj z₁) ∪ A.filter (G.Adj z₁) := by
              intro y hy
              obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
              rcases hK_nbrs z₁ hz₁K y hyS hadj with hyK | hyA
              · exact mem_union_left _ (mem_filter.mpr ⟨hyK, hadj⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hyA, hadj⟩)
            have hc1 := (card_le_card hsub_nbr).trans (card_union_le _ _)
            change deg G S z₁ ≤ deg G K z₁ + deg G A z₁ at hc1
            have hdegA_eq : deg G A z₁ = A.card := by
              have := deg_le G A z₁; omega
            -- Thus `z₁` is adjacent to EVERY vertex of `A`, including `P[emb (t - 1)]`!
            have hz1_allA : ∀ v ∈ A, G.Adj z₁ v := by
              intro v hvA
              have hEq : A.filter (G.Adj z₁) = A := eq_of_subset_of_card_le (filter_subset _ _) hdegA_eq.ge
              exact (mem_filter.mp (hEq ▸ hvA)).2
            -- In particular `z₁` is adjacent to `P[emb (t - 1)]`, so `z₁ = z₂`!
            have hat_mem : P[emb ⟨t - 1, by omega⟩]'(hemb_lt _) ∈ A := by
              obtain ⟨_, w, hwK, hadj⟩ := (mem_filter.mp (hemb_mem ⟨t - 1, by omega⟩)).2
              exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), w, hwK, hadj⟩
            have hz12 : z₁ = z₂ := hz₂all (t - 1) (by omega) (by omega) le_rfl z₁ hz₁K (hz1_allA _ hat_mem).symm
            -- Now `r0 ∈ Good` gives `u ≠ w` in `K` with `u` adj `P[emb r0]` and `w` adj `P[emb (r0+1)]`, forcing `u = z₁ = z₂ = w`!
            obtain ⟨_, u, huK, w, hwK, huw, hru, hrw⟩ := (mem_filter.mp hr0_mem).2
            have hu1 := hz₁all r0 (by omega) (by omega) le_rfl u huK hru
            have hw2 := hz₂all (r0 + 1) (by omega) le_rfl (by omega) w hwK hrw
            exact huw (hu1.trans (hz12.trans hw2.symm))
  · -- CASE 2: `K` is NOT 2-connected! (`|K| ≥ 3` since `K_2` is 2-connected!)
    have hK3 : 3 ≤ K.card := by
      by_contra hlt
      have hK2c : K.card = 2 := by omega
      obtain ⟨a, b, hab, hKeq⟩ := card_eq_two.mp hK2c
      apply hK2; rw [twoOn_iff]
      refine ⟨hKconn, fun z hz u hu v hv huz hvz => ?_⟩
      rw [hKeq] at hz hu hv
      simp only [mem_insert, mem_singleton] at hz hu hv
      have huv : u = v := by
        rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | rfl | contradiction
      subst huv
      exact ⟨[u], ⟨by simp, by simp⟩, fun w hw => by simp at hw; subst hw; rw [hKeq]; simp [hu],
        by simp [huz.symm], by simp, rfl, rfl⟩
    obtain ⟨T₁, c₁, T₂, c₂, hs₁, h2₁, hs₂, h2₂, hdisj12, hc₂_not1, hc₁_not2⟩ :=
      two_disjoint_minimal_sides hK3 hKconn hK2
    let B₁ := insert c₁ T₁
    let B₂ := insert c₂ T₂
    -- Each `T_j` (`j = 1, 2`) has internal degree `≥ s` inside `B_j` and path `u → c_j` of length `≥ s`!
    have hpath_side : ∀ {T : Finset V} {c : V}, IsSide G K T c → TwoOn G (insert c T) →
        ∀ u ∈ T, ∃ ℓ, s ≤ ℓ ∧ HasPathIn G (insert c T) u c ℓ := by
      intro T c hs h2T u huT
      have hdegT : ∀ z ∈ T, s ≤ deg G (insert c T) z := by
        intro z hzT
        have h1 := hdegK z (hs.1 hzT)
        have hsub : K.filter (G.Adj z) ⊆ (insert c T).filter (G.Adj z) := by
          intro y hy
          obtain ⟨hyK, hadj⟩ := mem_filter.mp hy
          rcases hs.2.2.2.2.2 z hzT y hyK hadj with hyT | hyc
          · exact mem_filter.mpr ⟨mem_insert_of_mem hyT, hadj⟩
          · rw [hyc] at hadj ⊢; exact mem_filter.mpr ⟨mem_insert_self c T, hadj⟩
        exact h1.trans (card_le_card hsub)
      have hszT : s ≤ 1 ∨ 3 ≤ (insert c T).card := by
        by_cases h : s ≤ 1
        · exact .inl h
        · right
          have h1 := hdegT u huT
          have hu_in : u ∈ insert c T := mem_insert_of_mem huT
          have h2 := deg_le_pred G hu_in
          omega
      exact two_conn_prescribed_path h2T (mem_insert_of_mem huT) (mem_insert_self c T)
        (fun e => hs.2.2.1 (e ▸ huT)) (fun z hz _ hzc => hdegT z ((mem_insert.mp hz).resolve_left hzc)) hszT
    -- Define `I₁, I₂ ⊆ range t`: indices of attachments seeing `T₁` and `T₂`!
    let I₁ := (range t).filter (fun r => ∃ hr : r < t, ∃ u ∈ T₁, G.Adj (P[emb ⟨r, hr⟩]'(hemb_lt _)) u)
    let I₂ := (range t).filter (fun r => ∃ hr : r < t, ∃ u ∈ T₂, G.Adj (P[emb ⟨r, hr⟩]'(hemb_lt _)) u)
    -- Show `2 ≤ I₁.card` and `2 ≤ I₂.card` (else `{c_j, a}` is a 2-cut of `S`!)
    have hI_ge2 : ∀ {T : Finset V} {c : V}, IsSide G K T c →
        2 ≤ ((range t).filter (fun r => ∃ hr : r < t, ∃ u ∈ T, G.Adj (P[emb ⟨r, hr⟩]'(hemb_lt _)) u)).card := by
      intro T c hs
      let I := (range t).filter (fun r => ∃ hr : r < t, ∃ u ∈ T, G.Adj (P[emb ⟨r, hr⟩]'(hemb_lt _)) u)
      by_contra hlt
      change ¬ 2 ≤ I.card at hlt
      -- Pick `r_out ∈ range t \ I` (exists since `t ≥ 3` and `I.card ≤ 1`), and `r_in ∈ range t` covering `I`!
      have hex_out : ∃ r_out, r_out < t ∧ r_out ∉ I := by
        have hI_le1 : I.card ≤ 1 := by omega
        have hpos : 0 < (range t \ I).card := by
          have h1 := card_sdiff_add_card_eq_card (filter_subset (s := range t) (p := fun r => ∃ hr : r < t, ∃ u ∈ T, G.Adj (P[emb ⟨r, hr⟩]'(hemb_lt _)) u))
          change (range t \ I).card + I.card = (range t).card at h1
          rw [card_range] at h1; omega
        obtain ⟨r, hr⟩ := card_pos.mp hpos
        exact ⟨r, mem_range.mp (mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2⟩
      obtain ⟨r_out, hr_out, hr_out_not⟩ := hex_out
      obtain ⟨r_in, hr_in, hne_in_out, hcovI⟩ : ∃ r_in, r_in < t ∧ r_in ≠ r_out ∧ ∀ r ∈ I, r = r_in := by
        have hI_le1 : I.card ≤ 1 := by omega
        by_cases hI0 : I.card = 0
        · refine ⟨if r_out = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega,
            fun r hr => by rw [card_eq_zero.mp hI0] at hr; exact absurd hr (notMem_empty r)⟩
        · have hI1 : I.card = 1 := by omega
          obtain ⟨r1, hIeq⟩ := card_eq_one.mp hI1
          have hr1 : r1 ∈ I := hIeq ▸ mem_singleton_self r1
          exact ⟨r1, mem_range.mp (mem_filter.mp hr1).1, fun e => hr_out_not (e ▸ hr1),
            fun r hr => mem_singleton.mp (hIeq ▸ hr)⟩
      let a_in := P[emb ⟨r_in, hr_in⟩]'(hemb_lt _)
      let a_out := P[emb ⟨r_out, hr_out⟩]'(hemb_lt _)
      have ha_ne : a_out ≠ a_in := by
        intro heq
        have hfin := congrArg Fin.val (List.nodup_iff_injective_get.mp hPp.1 heq)
        have : emb ⟨r_out, hr_out⟩ = emb ⟨r_in, hr_in⟩ := hfin
        exact hne_in_out (congrArg Fin.val (emb.injective this)).symm
      apply hno2cut T c a_in a_out (hs.1.trans hKsubS) hs.2.2.2.1
        (hKsubS hs.2.1) (hPsub _ (List.getElem_mem _)) (hPsub _ (List.getElem_mem _))
        hs.2.2.1
        (fun h => Finset.disjoint_left.mp hKdisjP (hs.1 h) (List.mem_toFinset.mpr (List.getElem_mem _)))
        (fun h => Finset.disjoint_left.mp hKdisjP (hs.1 h) (List.mem_toFinset.mpr (List.getElem_mem _)))
        (fun h => Finset.disjoint_left.mp hKdisjP hs.2.1 (h ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
        ha_ne
      intro a haT v hvS hav
      rcases hK_nbrs a (hs.1 haT) v hvS hav with hvK | hvA
      · rcases hs.2.2.2.2.2 a haT v hvK hav with hvT | rfl
        · exact .inl hvT
        · exact .inr (.inl rfl)
      · obtain ⟨hvP, _, _, _⟩ := mem_filter.mp hvA
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvP)
        have hidx_mem : idx ∈ I_A := mem_filter.mpr ⟨mem_range.mpr hidx, hidx, a, hs.1 haT, hav.symm⟩
        obtain ⟨j, hj⟩ := hemb_surj idx hidx_mem
        have hjI : j.val ∈ I := mem_filter.mpr ⟨mem_range.mpr j.isLt, j.isLt, a, haT, by simpa [hj] using hav.symm⟩
        have hjeq := hcovI j.val hjI
        right; right; dsimp only [a_in]; congr 1; rw [← hj]; congr 1; exact Fin.ext hjeq
    have hI₁ge2 := hI_ge2 hs₁
    have hI₂ge2 := hI_ge2 hs₂
    -- Helper: path from `u ∈ T_j` to ANY `w ∈ K \ T_j` has length `≥ s`!
    have hpath_out : ∀ {T : Finset V} {c : V}, IsSide G K T c → TwoOn G (insert c T) →
        ∀ u ∈ T, ∀ w ∈ K \ T, ∃ ℓ, s ≤ ℓ ∧ HasPathIn G K u w ℓ := by
      intro T c hs h2T u huT w hwKT
      obtain ⟨ℓ₁, hℓ₁ge, Q₁, hQ₁p, hQ₁sub, hQ₁len, hQ₁ne, hQ₁hd, hQ₁tl⟩ := hpath_side hs h2T u huT
      have hconn_KT : ConnOn G (K \ T) := conn_sdiff_side hKconn hs.2.2.2.2.2
      obtain ⟨Q₂, hQ₂p, hQ₂sub, hQ₂ne, hQ₂hd, hQ₂tl⟩ :=
        (connOn_iff.mp hconn_KT) c (mem_sdiff.mpr ⟨hs.2.1, hs.2.2.1⟩) w hwKT
      have hdisj : ∀ a ∈ Q₁, a ∈ Q₂.tail → False := by
        intro a ha1 ha2
        have ha2m := List.mem_of_mem_tail ha2
        rcases mem_insert.mp (hQ₁sub a ha1) with hac | haT
        · rw [hac] at ha2
          cases Q₂ with
          | nil => contradiction
          | cons hd tl => change hd = c at hQ₂hd; subst hd; exact (List.nodup_cons.mp hQ₂p.1).1 ha2
        · exact (mem_sdiff.mp (hQ₂sub a ha2m)).2 haT
      have hcat := Kopylov.isSimplePath_append_tail hQ₁p hQ₂p hQ₁ne hQ₂ne (hQ₁tl.trans hQ₂hd.symm) hdisj
      let Q := Q₁ ++ Q₂.tail
      have hQne : Q ≠ [] := by intro h; exact hQ₁ne (List.append_eq_nil_iff.mp h).1
      refine ⟨Q.length - 1, by simp only [Q, List.length_append]; omega, Q, hcat, ?_,
        by simp only [Q, List.length_append]; omega, hQne,
        by rw [List.head_append_of_ne_nil hQ₁ne]; exact hQ₁hd, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact insert_subset hs.2.1 hs.1 (hQ₁sub a h1)
        · exact (mem_sdiff.mp (hQ₂sub a (List.mem_of_mem_tail h2))).1
      · by_cases ht : Q₂.tail = []
        · have hcw : c = w := hQ₂hd.symm.trans ((head_eq_getLast_of_tail_nil Q₂ hQ₂ne ht).trans hQ₂tl)
          simp only [Q, ht, List.append_nil]; exact hQ₁tl.trans hcw
        · rw [List.getLast_append_of_ne_nil _ ht]
          exact (getLast_tail_eq Q₂ hQ₂ne ht).trans hQ₂tl
    -- Helper: path from `u₁ ∈ T₁` to `u₂ ∈ T₂` has length `≥ 2 * s`!
    have hpath_12 : ∀ u₁ ∈ T₁, ∀ u₂ ∈ T₂, ∃ ℓ, 2 * s ≤ ℓ ∧ HasPathIn G K u₁ u₂ ℓ := by
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨ℓ₁, hℓ₁ge, Q₁, hQ₁p, hQ₁sub, hQ₁len, hQ₁ne, hQ₁hd, hQ₁tl⟩ := hpath_side hs₁ h2₁ u₁ hu₁
      obtain ⟨ℓ₂, hℓ₂ge, Q₂, hQ₂p, hQ₂sub, hQ₂len, hQ₂ne, hQ₂hd, hQ₂tl⟩ := hpath_side hs₂ h2₂ u₂ hu₂
      -- `K \ T₁` is connected, and `(T₂, c₂)` is a side of `K \ T₁`, so `(K \ T₁) \ T₂` is connected!
      have hconn1 : ConnOn G (K \ T₁) := conn_sdiff_side hKconn hs₁.2.2.2.2.2
      have hconn12 : ConnOn G ((K \ T₁) \ T₂) :=
        conn_sdiff_side hconn1 (fun a ha b hb hab => hs₂.2.2.2.2.2 a ha b (mem_sdiff.mp hb).1 hab)
      have hc₁_in : c₁ ∈ (K \ T₁) \ T₂ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs₁.2.1, hs₁.2.2.1⟩, hc₁_not2⟩
      have hc₂_in : c₂ ∈ (K \ T₁) \ T₂ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs₂.2.1, hc₂_not1⟩, hs₂.2.2.1⟩
      obtain ⟨Qm, hQmp, hQmsub, hQmne, hQmhd, hQmtl⟩ := (connOn_iff.mp hconn12) c₁ hc₁_in c₂ hc₂_in
      -- Step 1: `Q1m := Q₁ ++ Qm.tail` (from `u₁` to `c₂`, lying in `B₁ ∪ ((K \ T₁) \ T₂)`)!
      have hdisj1m : ∀ a ∈ Q₁, a ∈ Qm.tail → False := by
        intro a ha1 ham
        have hamm := List.mem_of_mem_tail ham
        rcases mem_insert.mp (hQ₁sub a ha1) with hac | haT1
        · rw [hac] at ham
          cases Qm with
          | nil => contradiction
          | cons hd tl => change hd = c₁ at hQmhd; subst hd; exact (List.nodup_cons.mp hQmp.1).1 ham
        · exact (mem_sdiff.mp (mem_sdiff.mp (hQmsub a hamm)).1).2 haT1
      have hcat1m := Kopylov.isSimplePath_append_tail hQ₁p hQmp hQ₁ne hQmne (hQ₁tl.trans hQmhd.symm) hdisj1m
      let Q1m := Q₁ ++ Qm.tail
      have hQ1mne : Q1m ≠ [] := by intro h; exact hQ₁ne (List.append_eq_nil_iff.mp h).1
      have hQ1mhd : Q1m.head hQ1mne = u₁ := by rw [List.head_append_of_ne_nil hQ₁ne]; exact hQ₁hd
      have hQ1mtl : Q1m.getLast hQ1mne = c₂ := by
        by_cases ht : Qm.tail = []
        · have hcc : c₁ = c₂ := hQmhd.symm.trans ((head_eq_getLast_of_tail_nil Qm hQmne ht).trans hQmtl)
          simp only [Q1m, ht, List.append_nil]; exact hQ₁tl.trans hcc
        · rw [List.getLast_append_of_ne_nil _ ht]
          exact (getLast_tail_eq Qm hQmne ht).trans hQmtl
      -- Step 2: concatenate `Q1m ++ Q₂.reverse.tail` (from `u₁` to `u₂`)!
      have hQ2r_p := Kopylov.isSimplePath_reverse hQ₂p
      have hQ2r_ne : Q₂.reverse ≠ [] := by simp [hQ₂ne]
      have hQ2r_hd : Q₂.reverse.head hQ2r_ne = c₂ := by rw [List.head_reverse]; exact hQ₂tl
      have hQ2r_tl : Q₂.reverse.getLast hQ2r_ne = u₂ := by rw [List.getLast_reverse]; exact hQ₂hd
      have hdisj_all : ∀ a ∈ Q1m, a ∈ Q₂.reverse.tail → False := by
        intro a ha1m ha2r
        have ha2_ne_c2 : a ≠ c₂ := by
          intro h; rw [h] at ha2r
          cases hq : Q₂.reverse with
          | nil => exact absurd hq hQ2r_ne
          | cons hd tl =>
            have hhd : hd = c₂ := by rw [← hQ2r_hd]; simp [hq]
            subst hhd
            rw [hq, List.tail_cons] at ha2r
            rw [hq] at hQ2r_p
            exact (List.nodup_cons.mp hQ2r_p.1).1 ha2r
        have ha2m : a ∈ Q₂ := List.mem_reverse.mp (List.mem_of_mem_tail ha2r)
        have haT2 : a ∈ T₂ := (mem_insert.mp (hQ₂sub a ha2m)).resolve_left ha2_ne_c2
        rcases List.mem_append.mp ha1m with h1 | hm
        · rcases mem_insert.mp (hQ₁sub a h1) with rfl | haT1
          · exact hc₁_not2 haT2
          · exact Finset.disjoint_left.mp hdisj12 haT1 haT2
        · exact (mem_sdiff.mp (hQmsub a (List.mem_of_mem_tail hm))).2 haT2
      have hcat_all := Kopylov.isSimplePath_append_tail hcat1m hQ2r_p hQ1mne hQ2r_ne (hQ1mtl.trans hQ2r_hd.symm) hdisj_all
      let Q := Q1m ++ Q₂.reverse.tail
      have hQne : Q ≠ [] := by intro h; exact hQ1mne (List.append_eq_nil_iff.mp h).1
      have hQ2r_tail_ne : Q₂.reverse.tail ≠ [] := by
        intro ht
        have : Q₂.reverse.length ≤ 1 := by have := @List.length_tail V Q₂.reverse; rw [ht] at this; simp at this; omega
        rw [List.length_reverse] at this; omega
      have hQlen : 2 * s + 1 ≤ Q.length := by
        simp only [Q, Q1m, List.length_append, List.length_tail, List.length_reverse]; omega
      refine ⟨Q.length - 1, by omega, Q, hcat_all, ?_, by omega, hQne,
        by rw [List.head_append_of_ne_nil hQ1mne]; exact hQ1mhd, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h1m | h2
        · rcases List.mem_append.mp h1m with h1 | hm
          · exact insert_subset hs₁.2.1 hs₁.1 (hQ₁sub a h1)
          · exact (mem_sdiff.mp (mem_sdiff.mp (hQmsub a (List.mem_of_mem_tail hm))).1).1
        · exact insert_subset hs₂.2.1 hs₂.1 (hQ₂sub a (List.mem_reverse.mp (List.mem_of_mem_tail h2)))
      · rw [List.getLast_append_of_ne_nil _ hQ2r_tail_ne]
        exact (getLast_tail_eq Q₂.reverse hQ2r_ne hQ2r_tail_ne).trans hQ2r_tl
    -- Apply `boundary_gaps_two_sets` to `I₁, I₂`!
    rcases boundary_gaps_two_sets ht3 I₁ I₂ (filter_subset _ _) (filter_subset _ _) hI₁ge2 hI₂ge2 with
      ⟨r, hr, htr⟩ | ⟨r1, r2, hr1, hr2, hne12, hbd1, hbd2⟩
    · -- Single `T₁ ↔ T₂` gap gives `2 * s` extra!
      rcases htr with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · obtain ⟨_, u₁, hu₁, hru1⟩ := (mem_filter.mp h1).2
        obtain ⟨_, u₂, hu₂, hru2⟩ := (mem_filter.mp h2).2
        obtain ⟨ℓ, hℓge, hpath⟩ := hpath_12 u₁ hu₁ u₂ hu₂
        exact hdone_one r hr (by have := hgap_splice r hr hru1 hru2 hpath; omega)
      · obtain ⟨_, u₂, hu₂, hru2⟩ := (mem_filter.mp h2).2
        obtain ⟨_, u₁, hu₁, hru1⟩ := (mem_filter.mp h1).2
        obtain ⟨ℓ, hℓge, hpath⟩ := hpath_12 u₁ hu₁ u₂ hu₂
        obtain ⟨Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hpath
        have hrev : HasPathIn G K u₂ u₁ ℓ :=
          ⟨Q.reverse, Kopylov.isSimplePath_reverse hQp, fun a ha => hQsub a (List.mem_reverse.mp ha),
            by rw [List.length_reverse]; exact hQlen, by simp [hQne],
            by rw [List.head_reverse]; exact hQtl, by rw [List.getLast_reverse]; exact hQhd⟩
        exact hdone_one r hr (by have := hgap_splice r hr hru2 hru1 hrev; omega)
    · -- Two distinct boundary gaps `r1 ≠ r2`, each giving `≥ s` extra!
      have hbd_gap : ∀ {T : Finset V} {c : V} (hs : IsSide G K T c) (h2T : TwoOn G (insert c T))
          (r : ℕ) (hr : r + 1 < t),
          let I := (range t).filter (fun j => ∃ hj : j < t, ∃ u ∈ T, G.Adj (P[emb ⟨j, hj⟩]'(hemb_lt _)) u)
          ((r ∈ I ∧ r + 1 ∉ I) ∨ (r ∉ I ∧ r + 1 ∈ I)) →
          2 + s ≤ emb ⟨r + 1, hr⟩ - emb ⟨r, by omega⟩ := by
        intro T c hs h2T r hr I hbd
        rcases hbd with ⟨hin, hout⟩ | ⟨hout, hin⟩
        · obtain ⟨_, u, huT, hru⟩ := (mem_filter.mp hin).2
          obtain ⟨_, w, hwK, hrw⟩ := (mem_filter.mp (hemb_mem ⟨r + 1, hr⟩)).2
          have hw_notT : w ∉ T := fun hm => hout (mem_filter.mpr ⟨mem_range.mpr hr, hr, w, hm, hrw⟩)
          obtain ⟨ℓ, hℓge, hpath⟩ := hpath_out hs h2T u huT w (mem_sdiff.mpr ⟨hwK, hw_notT⟩)
          have := hgap_splice r hr hru hrw hpath; omega
        · obtain ⟨_, u, huT, hru⟩ := (mem_filter.mp hin).2
          obtain ⟨_, w, hwK, hrw⟩ := (mem_filter.mp (hemb_mem ⟨r, by omega⟩)).2
          have hw_notT : w ∉ T := fun hm => hout (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, w, hm, hrw⟩)
          obtain ⟨ℓ, hℓge, Q, hQp, hQsub, hQlen, hQne, hQhd, hQtl⟩ := hpath_out hs h2T u huT w (mem_sdiff.mpr ⟨hwK, hw_notT⟩)
          have hrev : HasPathIn G K w u ℓ :=
            ⟨Q.reverse, Kopylov.isSimplePath_reverse hQp, fun a ha => hQsub a (List.mem_reverse.mp ha),
              by rw [List.length_reverse]; exact hQlen, by simp [hQne],
              by rw [List.head_reverse]; exact hQtl, by rw [List.getLast_reverse]; exact hQhd⟩
          have := hgap_splice r hr hrw hru hrev; omega
      exact hdone_two r1 r2 hr1 hr2 hne12 (hbd_gap hs₁ h2₁ r1 hr1 hbd1) (hbd_gap hs₂ h2₂ r2 hr2 hbd2)

end EnomotoHelpers

#print axioms two_conn_prescribed_path
#print axioms enomoto_uniform
end OddTail556
