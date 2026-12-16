import Mathlib
import OddLocalMath

/-!
# O(1)-Kernel-Time Cyclic Arc-Jump Witness Checker (`OddArcWitness`)

Certifies odd cycles of length in `[lo, hi]` formed by gluing cyclic arcs along a base cycle
`C_ℓ` (`f : Fin ℓ → V`) via chords (`via = none`) and/or pinned exterior vertices
(`via = some e`, `w : Fin s → V`).

Because pairwise disjointness of forward cyclic intervals `[s₁, s₁ + L₁]` and `[s₂, s₂ + L₂]`
on `Fin ℓ` is equivalent to two `Nat` modular inequalities, every witness check runs in
`O(p^2)` pure `Nat` arithmetic inside Lean's kernel with ZERO `native_decide`.
-/

open SimpleGraph Finset OddMidLocal

namespace OddMidWitness
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

/-- One cyclic arc along `C_ℓ` from `u` to `v` (in direction `fwd`), followed by either
a direct chord (`via = none`) or a 2-edge jump through exterior vertex `e` (`via = some e`)
to the start `u'` of the next segment. -/
structure ArcSeg where
  u : ℕ
  v : ℕ
  fwd : Bool
  via : Option ℕ
  deriving DecidableEq, Repr

@[inline] def ArcSeg.arcStart (seg : ArcSeg) : ℕ :=
  if seg.fwd then seg.u else seg.v

@[inline] def ArcSeg.arcLen (ℓ : ℕ) (seg : ArcSeg) : ℕ :=
  if seg.fwd then (seg.v + ℓ - seg.u) % ℓ else (seg.u + ℓ - seg.v) % ℓ

@[inline] def ArcSeg.segLen (ℓ : ℕ) (seg : ArcSeg) : ℕ :=
  seg.arcLen ℓ + match seg.via with | none => 1 | some _ => 2

@[inline] def intervalsDisjoint (ℓ s₁ L₁ s₂ L₂ : ℕ) : Bool :=
  decide (L₁ < (s₂ + ℓ - s₁) % ℓ) && decide (L₂ < (s₁ + ℓ - s₂) % ℓ)

def allPairsCheck {α : Type*} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => p x y) && allPairsCheck p xs

def segsBoundsOk (ℓ s : ℕ) (segs : List ArcSeg) : Bool :=
  segs.all fun seg =>
    decide (seg.u < ℓ) && decide (seg.v < ℓ) &&
    match seg.via with
    | none => true
    | some e => decide (e < s)

def segsArcsDisjoint (ℓ : ℕ) (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b => intervalsDisjoint ℓ a.arcStart (a.arcLen ℓ) b.arcStart (b.arcLen ℓ)) segs

def segsViasNodup (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b =>
    match a.via, b.via with
    | some e₁, some e₂ => decide (e₁ ≠ e₂)
    | _, _ => true) segs

def jumpOk (edgeOk extOk : ℕ → ℕ → Bool) (seg nextSeg : ArcSeg) : Bool :=
  match seg.via with
  | none => edgeOk seg.v nextSeg.u
  | some e => extOk e seg.v && extOk e nextSeg.u

def allJumpsOkAux (edgeOk extOk : ℕ → ℕ → Bool) (first : ArcSeg) : List ArcSeg → Bool
  | [] => true
  | [last] => jumpOk edgeOk extOk last first
  | a :: b :: rest => jumpOk edgeOk extOk a b && allJumpsOkAux edgeOk extOk first (b :: rest)

def allJumpsOk (edgeOk extOk : ℕ → ℕ → Bool) : List ArcSeg → Bool
  | [] => false
  | first :: rest => allJumpsOkAux edgeOk extOk first (first :: rest)

def totalArcLen (ℓ : ℕ) (segs : List ArcSeg) : ℕ :=
  segs.foldl (fun acc seg => acc + seg.segLen ℓ) 0

/-- Pure-`Bool` kernel verifier for an `ArcSeg` odd-cycle witness. -/
def arcCheck (ℓ s : ℕ) (edgeOk extOk : ℕ → ℕ → Bool) (lo hi : ℕ) (segs : List ArcSeg) : Bool :=
  !segs.isEmpty &&
  segsBoundsOk ℓ s segs &&
  segsArcsDisjoint ℓ segs &&
  segsViasNodup segs &&
  allJumpsOk edgeOk extOk segs &&
  let L := totalArcLen ℓ segs
  decide (lo ≤ L) && decide (L ≤ hi) && decide (L % 2 = 1)

/-! ### Soundness Lemmas -/

private lemma mod_add_sub_cancel {ℓ a b : ℕ} (_hℓ : 0 < ℓ) (ha : a < ℓ) (hb : b < ℓ) :
    (a + (b + ℓ - a) % ℓ) % ℓ = b := by
  rw [Nat.add_mod_mod]
  have : a + (b + ℓ - a) = b + ℓ := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma intervalsDisjoint_sound {ℓ s₁ L₁ s₂ L₂ j₁ j₂ : ℕ}
    (hℓ : 0 < ℓ) (hs₁ : s₁ < ℓ) (hs₂ : s₂ < ℓ)
    (hj₁ : j₁ ≤ L₁) (hj₂ : j₂ ≤ L₂)
    (hdisj : intervalsDisjoint ℓ s₁ L₁ s₂ L₂ = true) :
    (s₁ + j₁) % ℓ ≠ (s₂ + j₂) % ℓ := by
  simp only [intervalsDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hdisj
  obtain ⟨h1, h2⟩ := hdisj
  intro heq
  let d₁₂ := (s₂ + ℓ - s₁) % ℓ
  let d₂₁ := (s₁ + ℓ - s₂) % ℓ
  have hne : s₁ ≠ s₂ := by
    intro h; subst h
    have : (s₁ + ℓ - s₁) % ℓ = 0 := by rw [show s₁ + ℓ - s₁ = ℓ by omega, Nat.mod_self]
    omega
  have hsum : d₁₂ + d₂₁ = ℓ := cyclic_dist_symm ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ (fun h => hne (congrArg Fin.val h))
  have hL₁_lt : L₁ < ℓ := lt_of_lt_of_le h1 (Nat.le_of_lt (Nat.mod_lt _ hℓ))
  have hL₂_lt : L₂ < ℓ := lt_of_lt_of_le h2 (Nat.le_of_lt (Nat.mod_lt _ hℓ))
  -- Express both sides relative to `s₁`: `s₂ ≡ s₁ + d₁₂ (mod ℓ)`.
  have hs₂_eq : (s₁ + d₁₂) % ℓ = s₂ := mod_add_sub_cancel hℓ hs₁ hs₂
  have hrhs : (s₂ + j₂) % ℓ = (s₁ + (d₁₂ + j₂)) % ℓ := by
    rw [← hs₂_eq, Nat.mod_add_mod, Nat.add_assoc]
  rw [hrhs] at heq
  have hsh : shift hℓ ⟨s₁, hs₁⟩ j₁ = shift hℓ ⟨s₁, hs₁⟩ (d₁₂ + j₂) := Fin.ext heq
  have hmod : shift hℓ ⟨s₁, hs₁⟩ j₁ = shift hℓ ⟨s₁, hs₁⟩ ((d₁₂ + j₂) % ℓ) := by
    rw [shift_mod]; exact hsh
  have hval := shift_inj_of_lt hℓ ⟨s₁, hs₁⟩ (by omega : j₁ < ℓ) (Nat.mod_lt _ hℓ) hmod
  -- Since `d₁₂ + j₂ < d₁₂ + d₂₁ = ℓ`, `(d₁₂ + j₂) % ℓ = d₁₂ + j₂`, contradicting `j₁ ≤ L₁ < d₁₂`!
  have hlt : d₁₂ + j₂ < ℓ := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

private lemma allPairsCheck_iff {α : Type*} (p : α → α → Bool) (xs : List α) :
    allPairsCheck p xs = true ↔
      ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → p xs[i] xs[j] = true := by
  induction xs with
  | nil => simp [allPairsCheck]
  | cons x xs ih =>
    simp only [allPairsCheck, Bool.and_eq_true, List.all_eq_true, ih]
    constructor
    · rintro ⟨hx, hxs⟩ i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hj' : j' < xs.length := by simp only [List.length_cons] at hj; omega
          exact hx xs[j'] (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hxs i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
    · intro h
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hy
        have := h 0 (j' + 1) (by simp) (by simp; omega) (by omega)
        simpa using this
      · intro i' j' hi' hj' hij'
        have := h (i' + 1) (j' + 1) (by simp; omega) (by simp; omega) (by omega)
        simpa using this

private lemma totalArcLen_eq_sum (ℓ : ℕ) (segs : List ArcSeg) :
    totalArcLen ℓ segs = (segs.map (fun seg => seg.segLen ℓ)).sum := by
  unfold totalArcLen
  have aux : ∀ (acc : ℕ) (xs : List ArcSeg),
      xs.foldl (fun a seg => a + seg.segLen ℓ) acc = acc + (xs.map (fun seg => seg.segLen ℓ)).sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simpa using aux 0 segs

private def segArcIdx (ℓ : ℕ) (seg : ArcSeg) (t : ℕ) : ℕ :=
  (if seg.fwd then seg.u + t else seg.v + (seg.arcLen ℓ - t)) % ℓ

/-- Expanded vertices of a single segment (in order from `u` to `v`, optionally followed by `w e`). -/
private def segVerts {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hvia : ∀ e, seg.via = some e → e < s) : List V :=
  let L := seg.arcLen ℓ
  let arc := (List.range (L + 1)).map fun t => f ⟨segArcIdx ℓ seg t, Nat.mod_lt _ hℓ⟩
  match h : seg.via with
  | none => arc
  | some e => arc ++ [w ⟨e, hvia e h⟩]

private lemma segVerts_length {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hvia : ∀ e, seg.via = some e → e < s) :
    (segVerts hℓ f w seg hvia).length = seg.segLen ℓ := by
  rcases seg with ⟨u, v, fwd, via⟩
  cases via <;> simp [segVerts, ArcSeg.segLen]

private lemma segVerts_ne_nil {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hvia : ∀ e, seg.via = some e → e < s) :
    segVerts hℓ f w seg hvia ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [segVerts_length] at this
  rcases seg with ⟨u, v, fwd, via⟩
  cases via <;> simp [ArcSeg.segLen] at this

private lemma segVerts_head {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hu : seg.u < ℓ) (hv : seg.v < ℓ) (hvia : ∀ e, seg.via = some e → e < s) :
    (segVerts hℓ f w seg hvia).head (segVerts_ne_nil hℓ f w seg hvia) = f ⟨seg.u, hu⟩ := by
  rcases seg with ⟨u, v, fwd, via⟩
  dsimp only at hu hv
  rw [List.head_eq_getElem_zero]
  cases via with
  | none =>
    simp only [segVerts, List.getElem_map, List.getElem_range]
    congr 1; apply Fin.ext
    cases fwd <;> simp [segArcIdx, ArcSeg.arcLen]
    · rw [show v + (u + ℓ - v) = u + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · exact Nat.mod_eq_of_lt hu
  | some e =>
    let arc := (List.range (ArcSeg.arcLen ℓ ⟨u, v, fwd, some e⟩ + 1)).map fun t =>
      f ⟨segArcIdx ℓ ⟨u, v, fwd, some e⟩ t, Nat.mod_lt _ hℓ⟩
    change (arc ++ [w ⟨e, hvia e rfl⟩])[0] = f ⟨u, hu⟩
    rw [List.getElem_append_left (by simp [arc])]
    simp only [arc, List.getElem_map, List.getElem_range]
    congr 1; apply Fin.ext
    cases fwd <;> simp [segArcIdx, ArcSeg.arcLen]
    · rw [show v + (u + ℓ - v) = u + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · exact Nat.mod_eq_of_lt hu

private lemma segVerts_getLast {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hu : seg.u < ℓ) (hv : seg.v < ℓ) (hvia : ∀ e, seg.via = some e → e < s) :
    (segVerts hℓ f w seg hvia).getLast (segVerts_ne_nil hℓ f w seg hvia) =
      match h : seg.via with
      | none => f ⟨seg.v, hv⟩
      | some e => w ⟨e, hvia e h⟩ := by
  rcases seg with ⟨u, v, fwd, via⟩
  dsimp only at hu hv
  cases via with
  | none =>
    simp only [segVerts]
    rw [List.getLast_eq_getElem]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
    congr 1; apply Fin.ext
    cases fwd <;> simp [segArcIdx, ArcSeg.arcLen]
    · exact Nat.mod_eq_of_lt hv
    · rw [show u + (v + ℓ - u) = v + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  | some e =>
    simp only [segVerts, List.getLast_append_singleton]

private lemma segVerts_mem_spec {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (w : Fin s → V)
    (seg : ArcSeg) (hvia : ∀ e, seg.via = some e → e < s) {x : V}
    (hx : x ∈ segVerts hℓ f w seg hvia) :
    (∃ j ≤ seg.arcLen ℓ, x = f ⟨(seg.arcStart + j) % ℓ, Nat.mod_lt _ hℓ⟩) ∨
    (∃ e, ∃ he : seg.via = some e, x = w ⟨e, hvia e he⟩) := by
  rcases seg with ⟨u, v, fwd, via⟩
  have handle_arc : ∀ y ∈ (List.range (ArcSeg.arcLen ℓ ⟨u, v, fwd, via⟩ + 1)).map (fun t =>
      f ⟨segArcIdx ℓ ⟨u, v, fwd, via⟩ t, Nat.mod_lt _ hℓ⟩),
      ∃ j ≤ ArcSeg.arcLen ℓ ⟨u, v, fwd, via⟩,
        y = f ⟨(ArcSeg.arcStart ⟨u, v, fwd, via⟩ + j) % ℓ, Nat.mod_lt _ hℓ⟩ := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at ht
    cases fwd
    · exact ⟨ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - t, by omega, by simp [segArcIdx, ArcSeg.arcStart]⟩
    · exact ⟨t, by omega, by simp [segArcIdx, ArcSeg.arcStart]⟩
  cases via with
  | none =>
    exact Or.inl (handle_arc x hx)
  | some e =>
    rcases List.mem_append.mp hx with ha | hw
    · exact Or.inl (handle_arc x ha)
    · rw [List.mem_singleton] at hw
      exact Or.inr ⟨e, rfl, hw⟩

private lemma segVerts_nodup {V : Type*} {ℓ s : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → V}
    (hf_inj : Function.Injective f) {w : Fin s → V} (hw_disj : ∀ e i, w e ≠ f i)
    (seg : ArcSeg) (hu : seg.u < ℓ) (hv : seg.v < ℓ) (hvia : ∀ e, seg.via = some e → e < s) :
    (segVerts hℓ f w seg hvia).Nodup := by
  rcases seg with ⟨u, v, fwd, via⟩
  have hL_lt : ArcSeg.arcLen ℓ ⟨u, v, fwd, via⟩ < ℓ := by
    cases fwd <;> exact Nat.mod_lt _ hℓ
  have harc_nd : ((List.range (ArcSeg.arcLen ℓ ⟨u, v, fwd, via⟩ + 1)).map (fun t =>
      f ⟨segArcIdx ℓ ⟨u, v, fwd, via⟩ t, Nat.mod_lt _ hℓ⟩)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    have hfin := hf_inj heq
    have hv' := congrArg Fin.val hfin
    cases fwd <;> simp only [segArcIdx, Bool.false_eq_true, ↓reduceIte] at hv'
    · have hsh : shift hℓ ⟨v, hv⟩ (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - t₁) =
          shift hℓ ⟨v, hv⟩ (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - t₂) := Fin.ext hv'
      have := shift_inj_of_lt hℓ ⟨v, hv⟩ (by omega) (by omega) hsh
      omega
    · have hsh : shift hℓ ⟨u, hu⟩ t₁ = shift hℓ ⟨u, hu⟩ t₂ := Fin.ext hv'
      exact shift_inj_of_lt hℓ ⟨u, hu⟩ (by omega) (by omega) hsh
  cases via with
  | none => exact harc_nd
  | some e =>
    refine List.nodup_append.mpr ⟨harc_nd, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton.mp hy] at hxy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact hw_disj ⟨e, hvia e rfl⟩ _ hxy.symm

private lemma segVerts_isChain {V : Type*} {G : SimpleGraph V} {ℓ s : ℕ} (hℓ : 0 < ℓ)
    {f : Fin ℓ → V} (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w : Fin s → V} {extOk : ℕ → ℕ → Bool}
    (hext : ∀ e a (he : e < s) (ha : a < ℓ), extOk e a = true → G.Adj (w ⟨e, he⟩) (f ⟨a, ha⟩))
    (seg : ArcSeg) (hu : seg.u < ℓ) (hv : seg.v < ℓ) (hvia : ∀ e, seg.via = some e → e < s)
    (hext_v : ∀ e, seg.via = some e → extOk e seg.v = true) :
    (segVerts hℓ f w seg hvia).IsChain G.Adj := by
  rcases seg with ⟨u, v, fwd, via⟩
  dsimp only at hu hv
  let arc := (List.range (ArcSeg.arcLen ℓ ⟨u, v, fwd, via⟩ + 1)).map (fun t =>
    f ⟨segArcIdx ℓ ⟨u, v, fwd, via⟩ t, Nat.mod_lt _ hℓ⟩)
  have harc_chain : arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [arc, List.length_map, List.length_range] at hi
    simp only [arc, List.getElem_map, List.getElem_range]
    cases fwd <;> simp only [segArcIdx, Bool.false_eq_true, ↓reduceIte]
    · have hstep : (⟨(v + (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - i)) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) =
          step ⟨(v + (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - (i + 1))) % ℓ, Nat.mod_lt _ hℓ⟩ := by
        apply Fin.ext
        change (v + (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - i)) % ℓ =
               ((v + (ArcSeg.arcLen ℓ ⟨u, v, false, via⟩ - (i + 1))) % ℓ + 1) % ℓ
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [hstep]
      exact (hf_adj _).symm
    · have hstep : (⟨(u + (i + 1)) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) =
          step ⟨(u + i) % ℓ, Nat.mod_lt _ hℓ⟩ := by
        apply Fin.ext
        change (u + (i + 1)) % ℓ = ((u + i) % ℓ + 1) % ℓ
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hstep]
      exact hf_adj _
  cases via with
  | none => exact harc_chain
  | some e =>
    change (arc ++ [w ⟨e, hvia e rfl⟩]).IsChain G.Adj
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen : arc.length = ArcSeg.arcLen ℓ ⟨u, v, fwd, some e⟩ + 1 := by simp [arc]
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < arc.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (List.isChain_iff_getElem.mp harc_chain) i hlt
    · have hi_eq : i = ArcSeg.arcLen ℓ ⟨u, v, fwd, some e⟩ := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      have hlast : arc[i]'(by omega) = f ⟨v, hv⟩ := by
        simp only [arc, List.getElem_map, List.getElem_range, hi_eq]
        congr 1; apply Fin.ext
        cases fwd <;> simp [segArcIdx, ArcSeg.arcLen]
        · exact Nat.mod_eq_of_lt hv
        · rw [show u + (v + ℓ - u) = v + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rw [hlast]
      exact (hext e v (hvia e rfl) hv (hext_v e rfl)).symm

private lemma allJumpsOkAux_iff (edgeOk extOk : ℕ → ℕ → Bool) (first : ArcSeg) (xs : List ArcSeg)
    (hne : xs ≠ []) :
    allJumpsOkAux edgeOk extOk first xs = true ↔
      (∀ i (hi : i + 1 < xs.length), jumpOk edgeOk extOk xs[i] xs[i + 1] = true) ∧
      jumpOk edgeOk extOk (xs.getLast hne) first = true := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [allJumpsOkAux]
    | cons b rest' =>
      simp only [allJumpsOkAux, Bool.and_eq_true, ih (List.cons_ne_nil b rest')]
      constructor
      · rintro ⟨hab, hrest, hlast⟩
        refine ⟨?_, by simpa using hlast⟩
        intro i hi
        cases i with
        | zero => simpa using hab
        | succ i' =>
          exact hrest i' (by simp only [List.length_cons] at hi ⊢; omega)
      · rintro ⟨hall, hlast⟩
        refine ⟨by simpa using hall 0 (by simp), ?_, by simpa using hlast⟩
        intro i' hi'
        exact hall (i' + 1) (by simp only [List.length_cons] at hi' ⊢; omega)

private lemma allJumpsOk_spec (edgeOk extOk : ℕ → ℕ → Bool) (segs : List ArcSeg)
    (hne : segs ≠ []) (hjumps : allJumpsOk edgeOk extOk segs = true) :
    ∀ i (hi : i < segs.length),
      jumpOk edgeOk extOk segs[i] (segs[(i + 1) % segs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) = true := by
  cases segs with
  | nil => exact (hne rfl).elim
  | cons first rest =>
    have hpair := (allJumpsOkAux_iff edgeOk extOk first (first :: rest) (List.cons_ne_nil _ _)).mp hjumps
    intro i hi
    by_cases hlt : i + 1 < (first :: rest).length
    · have hm : (i + 1) % (first :: rest).length = i + 1 := Nat.mod_eq_of_lt hlt
      simp only [hm]; exact hpair.1 i hlt
    · have hi_last : i + 1 = (first :: rest).length := by omega
      have hm : (i + 1) % (first :: rest).length = 0 := by rw [hi_last, Nat.mod_self]
      have hgl : (first :: rest).getLast (List.cons_ne_nil _ _) = (first :: rest)[i]'hi := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      simp only [hm, List.getElem_cons_zero, ← hgl]; exact hpair.2

/-- **Master Soundness Theorem (`hasCycleIn_of_arcCheck`):**
Any `segs : List ArcSeg` accepted by `arcCheck ℓ s edgeOk extOk lo hi segs = true` certifies
an odd cycle of length `L ∈ [lo, hi]` in `G[S]`. -/
theorem hasCycleIn_of_arcCheck
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {ℓ s lo hi : ℕ} (hℓ : 3 ≤ ℓ) (hlo : 3 ≤ lo)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (step i)))
    {w : Fin s → V} (hw_inj : Function.Injective w) (hw_mem : ∀ e, w e ∈ S)
    (hw_disj : ∀ e i, w e ≠ f i)
    {edgeOk : ℕ → ℕ → Bool}
    (hedge : ∀ a b (ha : a < ℓ) (hb : b < ℓ), edgeOk a b = true → G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩))
    {extOk : ℕ → ℕ → Bool}
    (hext : ∀ e a (he : e < s) (ha : a < ℓ), extOk e a = true → G.Adj (w ⟨e, he⟩) (f ⟨a, ha⟩))
    (segs : List ArcSeg)
    (hok : arcCheck ℓ s edgeOk extOk lo hi segs = true) :
    ∃ L, lo ≤ L ∧ L ≤ hi ∧ L % 2 = 1 ∧ HasCycleIn G S L := by
  have hℓpos : 0 < ℓ := by omega
  unfold arcCheck at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hne, hbounds, hdisj, hvias, hjumps, hloL, hhiL, hoddL⟩ := hok
  have hbounds_all : ∀ i (hi : i < segs.length),
      segs[i].u < ℓ ∧ segs[i].v < ℓ ∧ ∀ e, segs[i].via = some e → e < s := by
    intro i hi
    unfold segsBoundsOk at hbounds
    have hmem := (List.all_eq_true.mp hbounds) segs[i] (List.getElem_mem hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    refine ⟨hmem.1.1, hmem.1.2, ?_⟩
    intro e he; have h2 := hmem.2; rw [he] at h2; simpa using h2
  have hdisj_all := (allPairsCheck_iff _ segs).mp hdisj
  have hvias_all := (allPairsCheck_iff _ segs).mp hvias
  have hjumps_all := allJumpsOk_spec edgeOk extOk segs hne hjumps
  -- Build the list of expanded segment lists
  let segLists : List (List V) :=
    (List.finRange segs.length).map fun idx =>
      segVerts hℓpos f w segs[idx.val] (hbounds_all idx.val idx.isLt).2.2
  let cycList : List V := segLists.flatten
  have hcycLen : cycList.length = totalArcLen ℓ segs := by
    rw [totalArcLen_eq_sum]
    simp only [cycList, List.length_flatten, segLists, List.map_map]
    have hmap : (List.finRange segs.length).map ((List.length ∘ fun idx : Fin segs.length =>
        segVerts hℓpos f w segs[idx.val] (hbounds_all idx.val idx.isLt).2.2)) =
        segs.map (fun seg => seg.segLen ℓ) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hi' : i < segs.length := by simpa using hi₂
        simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
        exact segVerts_length hℓpos f w (segs[i]'hi') (hbounds_all i hi').2.2
    rw [hmap]
  -- Membership in `S`
  have hmemS : ∀ x ∈ cycList, x ∈ S := by
    intro x hx
    obtain ⟨Lseg, hLseg, hxL⟩ := List.mem_flatten.mp hx
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hLseg
    rcases segVerts_mem_spec hℓpos f w segs[idx.val] (hbounds_all idx.val idx.isLt).2.2 hxL with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hf_mem _
    · exact hw_mem _
  -- Pairwise disjointness of distinct segment lists
  have hseg_disj : ∀ (i j : Fin segs.length), i ≠ j →
      List.Disjoint (segVerts hℓpos f w segs[i.val] (hbounds_all i.val i.isLt).2.2)
                    (segVerts hℓpos f w segs[j.val] (hbounds_all j.val j.isLt).2.2) := by
    intro i j hij x hxi hxj
    have hordered : ∀ (a b : Fin segs.length), a.val < b.val →
        x ∈ segVerts hℓpos f w segs[a.val] (hbounds_all a.val a.isLt).2.2 →
        x ∈ segVerts hℓpos f w segs[b.val] (hbounds_all b.val b.isLt).2.2 → False := by
      intro a b hab hxa hxb
      rcases segVerts_mem_spec hℓpos f w segs[a.val] (hbounds_all a.val a.isLt).2.2 hxa with
        ⟨j₁, hj₁, rfl⟩ | ⟨e₁, he₁, rfl⟩
      · rcases segVerts_mem_spec hℓpos f w segs[b.val] (hbounds_all b.val b.isLt).2.2 hxb with
          ⟨j₂, hj₂, heq⟩ | ⟨e₂, _, heq⟩
        · have hdisj_ab := hdisj_all a.val b.val a.isLt b.isLt hab
          have hs₁ : segs[a.val].arcStart < ℓ := by
            unfold ArcSeg.arcStart; split_ifs
            · exact (hbounds_all a.val a.isLt).1
            · exact (hbounds_all a.val a.isLt).2.1
          have hs₂ : segs[b.val].arcStart < ℓ := by
            unfold ArcSeg.arcStart; split_ifs
            · exact (hbounds_all b.val b.isLt).1
            · exact (hbounds_all b.val b.isLt).2.1
          exact intervalsDisjoint_sound hℓpos hs₁ hs₂ hj₁ hj₂ hdisj_ab (congrArg Fin.val (hf_inj heq))
        · exact hw_disj _ _ heq.symm
      · rcases segVerts_mem_spec hℓpos f w segs[b.val] (hbounds_all b.val b.isLt).2.2 hxb with
          ⟨_, _, heq⟩ | ⟨e₂, he₂, heq⟩
        · exact hw_disj _ _ heq
        · have hne_e := hvias_all a.val b.val a.isLt b.isLt hab
          rw [he₁, he₂] at hne_e
          simp only [decide_eq_true_eq] at hne_e
          exact hne_e (congrArg Fin.val (hw_inj heq))
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact hordered i j hlt hxi hxj
    · exact hordered j i hgt hxj hxi
  -- `cycList.Nodup`
  have hcycNodup : cycList.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro Lseg hLseg
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hLseg
      exact segVerts_nodup hℓpos hf_inj hw_disj segs[idx.val]
        (hbounds_all idx.val idx.isLt).1 (hbounds_all idx.val idx.isLt).2.1
        (hbounds_all idx.val idx.isLt).2.2
    · rw [List.pairwise_map]
      refine List.nodup_finRange segs.length |>.imp_of_mem ?_
      intro i j _ _ hij
      exact hseg_disj i j hij
  -- Adjacency between consecutive segments (including wrap-around)
  have hseg_link : ∀ idx : Fin segs.length,
      let nextIdx : Fin segs.length := ⟨(idx.val + 1) % segs.length, Nat.mod_lt _ (List.length_pos_iff.mpr hne)⟩
      G.Adj ((segVerts hℓpos f w segs[idx.val] (hbounds_all idx.val idx.isLt).2.2).getLast
              (segVerts_ne_nil hℓpos f w _ _))
            ((segVerts hℓpos f w segs[nextIdx.val] (hbounds_all nextIdx.val nextIdx.isLt).2.2).head
              (segVerts_ne_nil hℓpos f w _ _)) := by
    intro idx nextIdx
    rw [segVerts_getLast hℓpos f w _ (hbounds_all idx.val idx.isLt).1 (hbounds_all idx.val idx.isLt).2.1,
        segVerts_head hℓpos f w _ (hbounds_all nextIdx.val nextIdx.isLt).1 (hbounds_all nextIdx.val nextIdx.isLt).2.1]
    have hj := hjumps_all idx.val idx.isLt
    unfold jumpOk at hj
    split
    · next h =>
      rw [h] at hj
      exact hedge _ _ (hbounds_all idx.val idx.isLt).2.1 (hbounds_all nextIdx.val nextIdx.isLt).1 hj
    · next e h =>
      rw [h, Bool.and_eq_true] at hj
      exact hext e _ ((hbounds_all idx.val idx.isLt).2.2 e h) (hbounds_all nextIdx.val nextIdx.isLt).1 hj.2
  -- Internal chain of each segment
  have hseg_chain : ∀ idx : Fin segs.length,
      (segVerts hℓpos f w segs[idx.val] (hbounds_all idx.val idx.isLt).2.2).IsChain G.Adj := by
    intro idx
    apply segVerts_isChain hℓpos hf_adj hext _
      (hbounds_all idx.val idx.isLt).1 (hbounds_all idx.val idx.isLt).2.1
      (hbounds_all idx.val idx.isLt).2.2
    intro e he
    have hj := hjumps_all idx.val idx.isLt
    unfold jumpOk at hj
    rw [he] at hj
    exact (Bool.and_eq_true _ _ |>.mp hj).1
  -- Flatten preserves `IsChain` plus cyclic wrap-around!
  have hflatten_chain_and_wrap :
      ∀ (Ls : List (List V)) (hneLs : Ls ≠ [])
        (hneAll : ∀ L ∈ Ls, L ≠ [])
        (_hchAll : ∀ L ∈ Ls, L.IsChain G.Adj)
        (_hlink : ∀ i (hi : i + 1 < Ls.length),
          G.Adj (Ls[i].getLast (hneAll _ (List.getElem_mem _)))
                (Ls[i + 1].head (hneAll _ (List.getElem_mem _)))),
        Ls.flatten.IsChain G.Adj ∧
        ∃ hfl : Ls.flatten ≠ [],
          Ls.flatten.head hfl = (Ls.head hneLs).head (hneAll _ (List.head_mem hneLs)) ∧
          Ls.flatten.getLast hfl = (Ls.getLast hneLs).getLast (hneAll _ (List.getLast_mem hneLs)) := by
    intro Ls
    induction Ls with
    | nil => intro h; exact (h rfl).elim
    | cons A rest ih =>
      intro _ hneAll hchAll hlink
      have hAne : A ≠ [] := hneAll A List.mem_cons_self
      have hAch : A.IsChain G.Adj := hchAll A List.mem_cons_self
      cases rest with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.head_cons, List.getLast_singleton]
        exact ⟨hAch, hAne, trivial, trivial⟩
      | cons B rest' =>
        have hih := ih (List.cons_ne_nil _ _)
          (fun L hL => hneAll L (List.mem_cons_of_mem _ hL))
          (fun L hL => hchAll L (List.mem_cons_of_mem _ hL))
          (fun i hi => hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
        obtain ⟨hRch, hRne, hRhd, hRlast⟩ := hih
        have hAB : G.Adj (A.getLast hAne) ((B :: rest').flatten.head hRne) := by
          rw [hRhd]
          exact hlink 0 (by simp)
        have hfl_ne : (A :: B :: rest').flatten ≠ [] := by
          simp [List.flatten_cons, hAne]
        refine ⟨?_, hfl_ne, ?_, ?_⟩
        · rw [List.flatten_cons, List.isChain_append]
          refine ⟨hAch, hRch, ?_⟩
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hAne] at hx
          rw [List.head?_eq_some_head hRne] at hy
          injection hx with hx; injection hy with hy
          subst hx; subst hy; exact hAB
        · simp only [List.flatten_cons, List.head_append_of_ne_nil hAne, List.head_cons]
        · change (A ++ (B :: rest').flatten).getLast _ = _
          refine (List.getLast_append_of_ne_nil (l := A) _ hRne).trans ?_
          simpa only [List.getLast_cons (List.cons_ne_nil B rest')] using hRlast
  have hsegLists_ne : segLists ≠ [] := by
    simp [segLists, hne]
  have hsegLists_mem_ne : ∀ L ∈ segLists, L ≠ [] := by
    intro L hL
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hL
    exact segVerts_ne_nil hℓpos f w _ _
  have hsegLists_mem_ch : ∀ L ∈ segLists, L.IsChain G.Adj := by
    intro L hL
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hL
    exact hseg_chain idx
  have hsegLists_link : ∀ i (hi : i + 1 < segLists.length),
      G.Adj (segLists[i].getLast (hsegLists_mem_ne _ (List.getElem_mem _)))
            (segLists[i + 1].head (hsegLists_mem_ne _ (List.getElem_mem _))) := by
    intro i hi
    have hi' : i + 1 < segs.length := by simpa [segLists] using hi
    have h1 := hseg_link ⟨i, by omega⟩
    have hm : (i + 1) % segs.length = i + 1 := Nat.mod_eq_of_lt hi'
    simpa [segLists, hm] using h1
  obtain ⟨hcycChain, hcycNe, hcycHead, hcycLast⟩ :=
    hflatten_chain_and_wrap segLists hsegLists_ne hsegLists_mem_ne hsegLists_mem_ch hsegLists_link
  have hwrapAdj : G.Adj (cycList.getLast hcycNe) (cycList.head hcycNe) := by
    rw [hcycLast, hcycHead]
    have hlastIdx : segs.length - 1 < segs.length := by have := List.length_pos_iff.mpr hne; omega
    have h0Idx : 0 < segs.length := List.length_pos_iff.mpr hne
    have h1 := hseg_link ⟨segs.length - 1, hlastIdx⟩
    have hm : (segs.length - 1 + 1) % segs.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hgl : segLists.getLast hsegLists_ne =
        segVerts hℓpos f w segs[segs.length - 1] (hbounds_all (segs.length - 1) hlastIdx).2.2 := by
      rw [List.getLast_eq_getElem]; simp [segLists]
    have hhd : segLists.head hsegLists_ne =
        segVerts hℓpos f w segs[0] (hbounds_all 0 h0Idx).2.2 := by
      rw [List.head_eq_getElem_zero]; simp [segLists]
    simpa [hgl, hhd, hm] using h1
  -- Package `cycList` as `HasCycleIn G S cycList.length`!
  refine ⟨cycList.length, by omega, by omega, by omega,
    fun i => cycList[i.val], List.nodup_iff_injective_get.mp hcycNodup,
    fun i => hmemS _ (List.getElem_mem i.isLt), ?_⟩
  intro i
  by_cases hlast : i.val + 1 = cycList.length
  · have hst : (step i).val = 0 := by
      change (i.val + 1) % cycList.length = 0; rw [hlast, Nat.mod_self]
    have hl : cycList[i.val] = cycList.getLast hcycNe := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hh : cycList[(step i).val] = cycList.head hcycNe := by
      rw [List.head_eq_getElem_zero]; congr 1
    dsimp only
    rw [hl, hh]
    exact hwrapAdj
  · have hlt : i.val + 1 < cycList.length := by have := i.isLt; omega
    have hst : (step i).val = i.val + 1 := by
      change (i.val + 1) % cycList.length = i.val + 1; exact Nat.mod_eq_of_lt hlt
    simpa [hst] using (List.isChain_iff_getElem.mp hcycChain) i.val hlt

/-! ### Cycle Rotation & Reflection Symmetries -/

/-- Rotating `f : Fin ℓ → V` by `+t` preserves cycle validity and shifts chords by `-t`. -/
def rotCycle {V : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → V) (t : ℕ) : Fin ℓ → V :=
  fun i => f (shift hℓ i t)

lemma rotCycle_inj {V : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → V}
    (hf : Function.Injective f) (t : ℕ) : Function.Injective (rotCycle hℓ f t) := by
  intro a b hab
  have hsh := hf hab
  have hv := congrArg Fin.val hsh
  change (a.val + t) % ℓ = (b.val + t) % ℓ at hv
  have h1 : shift hℓ a (t % ℓ) = shift hℓ b (t % ℓ) := by
    rw [shift_mod, shift_mod]; exact hsh
  -- Shift by `ℓ - t % ℓ` to invert!
  have h2 := congrArg (fun x => shift hℓ x (ℓ - t % ℓ)) h1
  simp only [shift_add] at h2
  have hsum : t % ℓ + (ℓ - t % ℓ) = ℓ := by have := Nat.mod_lt t hℓ; omega
  rw [hsum] at h2
  have ha : shift hℓ a ℓ = a := by apply Fin.ext; change (a.val + ℓ) % ℓ = a.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hb : shift hℓ b ℓ = b := by apply Fin.ext; change (b.val + ℓ) % ℓ = b.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  rwa [ha, hb] at h2

lemma rotCycle_adj {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → V}
    (hf : ∀ i, G.Adj (f i) (f (step i))) (t : ℕ) :
    ∀ i, G.Adj (rotCycle hℓ f t i) (rotCycle hℓ f t (step i)) := by
  intro i
  unfold rotCycle
  have hst : shift hℓ (step i) t = step (shift hℓ i t) := by
    rw [step_eq_shift_one hℓ, step_eq_shift_one hℓ, shift_add, shift_add, Nat.add_comm]
  rw [hst]
  exact hf _

/-- Reflecting `f : Fin ℓ → V` (`i ↦ f (ℓ - 1 - i)`) preserves cycle validity and reverses chords. -/
def revCycle {V : Type*} {ℓ : ℕ} (f : Fin ℓ → V) : Fin ℓ → V :=
  fun i => f ⟨ℓ - 1 - i.val, by omega⟩

lemma revCycle_inj {V : Type*} {ℓ : ℕ} {f : Fin ℓ → V} (hf : Function.Injective f) :
    Function.Injective (revCycle f) := by
  intro a b hab
  have := congrArg Fin.val (hf hab)
  dsimp at this
  exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

lemma revCycle_adj {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {f : Fin ℓ → V}
    (hf : ∀ i, G.Adj (f i) (f (step i))) :
    ∀ i, G.Adj (revCycle f i) (revCycle f (step i)) := by
  intro i
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
  unfold revCycle
  have hstep : (⟨ℓ - 1 - i.val, by omega⟩ : Fin ℓ) = step ⟨ℓ - 1 - (step i).val, by omega⟩ := by
    apply Fin.ext
    change ℓ - 1 - i.val = (ℓ - 1 - (i.val + 1) % ℓ + 1) % ℓ
    by_cases hlast : i.val + 1 = ℓ
    · rw [hlast, Nat.mod_self]
      have h1 : ℓ - 1 - 0 + 1 = ℓ := by omega
      rw [h1, Nat.mod_self]; omega
    · have hlt : i.val + 1 < ℓ := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : ℓ - 1 - (i.val + 1) + 1 = ℓ - 1 - i.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  conv_lhs => rw [hstep]
  exact (hf _).symm

#print axioms hasCycleIn_of_arcCheck
#print axioms rotCycle_adj
#print axioms revCycle_adj
end OddMidWitness
