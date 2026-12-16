import OddMidBase
import OddMidKopylov
import OddMidBrandt
import OddLocalMath
import UniformBridgeMain

/-!
# General-`k` Zero-Brandt Sparse Branch B Engine & Ramsey Wiring (`OddMidSparseEngine`)

Unifies ALL of:
1. `O((3k)^2)` pure-kernel Zarankiewicz DP table (`buildZTable`) proved equal to
   `OddMidLocal.zBound`, yielding the bipartite bound for `AlphaBound (3*k) ∧ SeedFree k`.
2. Pure-analytic `OddMid`-native defaults: `spacing_chord_bound_oddMid` and
   `step2_cross_bound_oddMid` (wrapping `OddMidLocal.spacing_chord_bound` and `step2_mask_bound`).
3. Pure-`Bool` Zero-Brandt/Zero-HFS schedule verifier `checkSchedule` and `sparse_block_induction`
   combining plain Bondy (`OddMid.bondy_weakly_pancyclic`) + Kopylov (`OddMid.kopylov`) +
   general Voss–Zuluaga (`hVoss`) + cycle peeling (`hChords`, `hCross`, both `c1` and `c2`).
4. Master Ramsey wiring `ramsey_odd_of_sparse_schedule` and `raw_upper_of_sparse_schedule`
   combining `[CERTIFIED-GOLD]` `UniformBridge.uniform_strong_bridge_iSup`,
   unconditional `OddMid.dense_branchA_bound` (`6 ≤ k ≤ 17`), and `sparse_block_induction`.
-/

open SimpleGraph Finset

namespace OddMidSparse
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

/-! ## 1. `O(m^2)` Kernel-Fast Zarankiewicz DP Table (`buildZTable`) -/

/-- Build row `a ≥ 1` of the Zarankiewicz DP table from row `a - 1` (`prev`). -/
def zNextRowAux (k a : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | b, prevB, prevA :: rest =>
    let cur :=
      if b = 0 then 0
      else
        let base := if a = k + 1 ∧ b = k + 1 then (k + 1) ^ 2 - k else a * b
        let byA := if a = 1 then base else a * prevA / (a - 1)
        let byB := if b = 1 then base else b * prevB / (b - 1)
        min base (min byA byB)
    cur :: zNextRowAux k a (b + 1) cur rest

def zNextRow (k a : ℕ) (prev : List ℕ) : List ℕ :=
  zNextRowAux k a 0 0 prev

def zBuildAux (k : ℕ) : ℕ → List ℕ → ℕ → List (List ℕ)
  | _, prev, 0 => [prev]
  | a, prev, rem + 1 =>
    let next := zNextRow k (a + 1) prev
    prev :: zBuildAux k (a + 1) next rem

/-- Build the `(m + 1) × (m + 1)` Zarankiewicz DP table in `O(m^2)` pure `Nat` operations. -/
def buildZTable (k m : ℕ) : List (List ℕ) :=
  zBuildAux k 0 (List.replicate (m + 1) 0) m

@[inline] def zLookup (tab : List (List ℕ)) (a b : ℕ) : ℕ :=
  (tab.getD a []).getD b 0

private lemma zNextRowAux_length (k a b prevB : ℕ) (prev : List ℕ) :
    (zNextRowAux k a b prevB prev).length = prev.length := by
  induction prev generalizing b prevB with
  | nil => rfl
  | cons x xs ih => simp [zNextRowAux, ih]

private lemma zNextRowAux_getD_eq (k a : ℕ) (ha : 1 ≤ a) :
    ∀ (prev : List ℕ) (b0 prevB : ℕ),
      (b0 = 0 ∨ prevB = OddMidLocal.zBound k a (b0 - 1)) →
      (∀ j < prev.length, prev.getD j 0 = OddMidLocal.zBound k (a - 1) (b0 + j)) →
      ∀ j < prev.length, (zNextRowAux k a b0 prevB prev).getD j 0 = OddMidLocal.zBound k a (b0 + j) := by
  intro prev
  induction prev with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons x xs ih =>
    intro b0 prevB hprevB hprev j hj
    have hx : x = OddMidLocal.zBound k (a - 1) b0 := by
      have h0 := hprev 0 (by simp)
      simpa using h0
    let cur :=
      if b0 = 0 then 0
      else
        let base := if a = k + 1 ∧ b0 = k + 1 then (k + 1) ^ 2 - k else a * b0
        let byA := if a = 1 then base else a * x / (a - 1)
        let byB := if b0 = 1 then base else b0 * prevB / (b0 - 1)
        min base (min byA byB)
    have hcur : cur = OddMidLocal.zBound k a b0 := by
      cases b0 with
      | zero => cases a with | zero => omega | succ a' => simp [cur, OddMidLocal.zBound]
      | succ b' =>
        cases a with
        | zero => omega
        | succ a' =>
          have hpB : prevB = OddMidLocal.zBound k (a' + 1) b' := by
            rcases hprevB with h0 | h1
            · omega
            · simpa using h1
          simp only [cur, Nat.succ_ne_zero, ↓reduceIte, OddMidLocal.zBound, Nat.add_sub_cancel]
          rw [hx, hpB]
          simp only [Nat.add_eq_right]
          by_cases ha0 : a' = 0 <;> by_cases hb0 : b' = 0 <;> simp [ha0, hb0]
    cases j with
    | zero =>
      simp only [zNextRowAux, List.getD_cons_zero, Nat.add_zero]
      exact hcur
    | succ j' =>
      simp only [zNextRowAux, List.getD_cons_succ]
      have hih := ih (b0 + 1) cur (.inr (by simpa using hcur))
        (fun i hi => by
          have := hprev (i + 1) (by simp only [List.length_cons]; omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        j' (by simp only [List.length_cons] at hj; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hih

private lemma zBuildAux_getD_eq (k m : ℕ) :
    ∀ (rem a : ℕ) (prev : List ℕ),
      prev.length = m + 1 →
      (∀ b ≤ m, prev.getD b 0 = OddMidLocal.zBound k a b) →
      ∀ da ≤ rem, ∀ b ≤ m,
        ((zBuildAux k a prev rem).getD da []).getD b 0 = OddMidLocal.zBound k (a + da) b := by
  intro rem
  induction rem with
  | zero =>
    intro a prev _ hprev da hda b hb
    have hda0 : da = 0 := by omega
    subst hda0
    simpa [zBuildAux] using hprev b hb
  | succ rem' ih =>
    intro a prev hlen hprev da hda b hb
    cases da with
    | zero => simpa [zBuildAux] using hprev b hb
    | succ da' =>
      simp only [zBuildAux, List.getD_cons_succ]
      have hnext_len : (zNextRow k (a + 1) prev).length = m + 1 := by
        unfold zNextRow; rw [zNextRowAux_length, hlen]
      have hnext_eq : ∀ b' ≤ m, (zNextRow k (a + 1) prev).getD b' 0 = OddMidLocal.zBound k (a + 1) b' := by
        intro b' hb'
        have := zNextRowAux_getD_eq k (a + 1) (by omega) prev 0 0 (.inl rfl)
          (fun j hj => by simpa using hprev j (by omega)) b' (by omega)
        simpa [zNextRow] using this
      have hres := ih (a + 1) (zNextRow k (a + 1) prev) hnext_len hnext_eq da' (by omega) b hb
      rwa [show a + 1 + da' = a + (da' + 1) by omega] at hres

theorem zLookup_buildZTable_eq_zBound (k m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    zLookup (buildZTable k m) a b = OddMidLocal.zBound k a b := by
  unfold zLookup buildZTable
  have h := zBuildAux_getD_eq k m m 0 (List.replicate (m + 1) 0) (by simp)
    (fun b' hb' => by
      have h0 : (List.replicate (m + 1) 0).getD b' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
      rw [h0]; simp [OddMidLocal.zBound])
    a ha b hb
  simpa using h

/-- Bipartite edge bound for `AlphaBound (3*k) ∧ SeedFree k` via `buildZTable`. -/
lemma bip_edges_le_of_zTable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} {B : ℕ}
    (hbip : OddMid.Bip G S)
    (halpha : OddMid.AlphaBound G S (3 * k))
    (hseed : OddMid.SeedFree k G S)
    (htab : ∀ a ≤ min S.card (3 * k), S.card - a ≤ 3 * k →
      zLookup (buildZTable k (3 * k)) a (S.card - a) ≤ B) :
    OddMid.edges G S ≤ B := by
  obtain ⟨X, Y, hdisj, hunion, hIX, hIY⟩ := hbip
  have hXsub : X ⊆ S := hunion ▸ Finset.subset_union_left
  have hYsub : Y ⊆ S := hunion ▸ Finset.subset_union_right
  have hXa : X.card ≤ 3 * k := halpha X hXsub hIX
  have hYb : Y.card ≤ 3 * k := halpha Y hYsub hIY
  have hsum : X.card + Y.card = S.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have heX : OddMid.edges G X = 0 := by
    unfold OddMid.edges OddMid.orderedEdgesIn
    have : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp => hIX p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [this]; simp
  have heY : OddMid.edges G Y = 0 := by
    unfold OddMid.edges OddMid.orderedEdgesIn
    have : ((Y ×ˢ Y).filter fun p => G.Adj p.1 p.2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp => hIY p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [this]; simp
  have heS : OddMid.edges G S = OddMidLocal.crossEdges G X Y := by
    have hs := OddMid.split_edges G hdisj
    rw [hunion, heX, heY] at hs
    change OddMid.edges G S = OddMid.crossEdges G X Y
    omega
  rw [heS]
  have hseed' : ∀ A' B' : Finset V, Disjoint A' B' → A'.card = k + 1 → B'.card = k + 1 →
      OddMidLocal.Ind G A' → OddMidLocal.Ind G B' →
      A' ⊆ S → B' ⊆ S → OddMidLocal.crossEdges G A' B' ≤ (k + 1) ^ 2 - k := by
    intro A' B' hd hA' hB' hIA' hIB' hAS hBS
    by_contra hgt; push Not at hgt
    exact hseed A' hAS B' hBS ⟨hd, hA', hB', hIA', hIB', hgt⟩
  -- Restrict `G` to `S` or pass the ambient seed-free condition on `X ∪ Y = S`:
  -- Use `zarankiewicz_cross_bound` on `G'` induced on `S` (or directly on `S.subtype`)!
  let G' : SimpleGraph S := G.comap Subtype.val
  let Xs : Finset S := Finset.univ.filter fun x => x.val ∈ X
  let Ys : Finset S := Finset.univ.filter fun x => x.val ∈ Y
  have hXs_card : Xs.card = X.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro v hv; exact ⟨⟨v, hXsub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hYs_card : Ys.card = Y.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro v hv; exact ⟨⟨v, hYsub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hcross_eq : OddMidLocal.crossEdges G X Y = OddMidLocal.crossEdges G' Xs Ys := by
    unfold OddMidLocal.crossEdges
    symm
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩, hp2⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · rintro ⟨u, v⟩ hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp1
      exact ⟨(⟨u, hXsub hu⟩, ⟨v, hYsub hv⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, hp2⟩, rfl⟩
  have hseedG' : ∀ A' B' : Finset S, Disjoint A' B' → A'.card = k + 1 → B'.card = k + 1 →
      OddMidLocal.Ind G' A' → OddMidLocal.Ind G' B' →
      OddMidLocal.crossEdges G' A' B' ≤ (k + 1) ^ 2 - k := by
    intro A' B' hd hA' hB' hIA' hIB'
    let A'' := A'.image Subtype.val
    let B'' := B'.image Subtype.val
    have hdisj'' : Disjoint A'' B'' := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hd ha (Subtype.ext hab ▸ hb)
    have hA''c : A''.card = k + 1 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hA']
    have hB''c : B''.card = k + 1 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hB']
    have hIA'' : OddMidLocal.Ind G A'' := fun u hu v hv => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hIA' a ha b hb
    have hIB'' : OddMidLocal.Ind G B'' := fun u hu v hv => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hIB' a ha b hb
    have hA''s : A'' ⊆ S := Finset.image_subset_iff.mpr fun a _ => a.2
    have hB''s : B'' ⊆ S := Finset.image_subset_iff.mpr fun b _ => b.2
    have hce : OddMidLocal.crossEdges G' A' B' = OddMidLocal.crossEdges G A'' B'' := by
      unfold OddMidLocal.crossEdges
      refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩, hp2⟩
      · intro p₁ _ p₂ _ h
        rw [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      · rintro ⟨u, v⟩ hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp1
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hp2⟩, rfl⟩
    rw [hce]
    exact hseed' A'' B'' hdisj'' hA''c hB''c hIA'' hIB'' hA''s hB''s
  have hdisj' : Disjoint Xs Ys := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hIX' : OddMidLocal.Ind G' Xs := fun u hu v hv =>
    hIX u.val (Finset.mem_filter.mp hu).2 v.val (Finset.mem_filter.mp hv).2
  have hIY' : OddMidLocal.Ind G' Ys := fun u hu v hv =>
    hIY u.val (Finset.mem_filter.mp hu).2 v.val (Finset.mem_filter.mp hv).2
  have hz := OddMidLocal.zarankiewicz_cross_bound (G := G') (k := k) hseedG'
    (Xs.card + Ys.card) Xs Ys rfl hdisj' hIX' hIY'
  rw [← hcross_eq, hXs_card, hYs_card] at hz
  rw [← zLookup_buildZTable_eq_zBound k (3 * k) X.card Y.card hXa hYb] at hz
  have hYeq : Y.card = S.card - X.card := by omega
  rw [hYeq] at hz
  exact hz.trans (htab X.card (by omega) (by omega))

/-! ## 2. Analytic `OddMid`-Native Defaults (`spacingH`, `step2F`) -/

/-- Default analytic chord bound `H_spacing(k, ℓ)`. -/
def spacingH (k ℓ : ℕ) : ℕ :=
  let m := (ℓ - (2 * k + 1)) / 2
  let s := min (k - 1) ((m + 1) / 2)
  2 * s + (k - 1 - s) * (2 * ℓ / (m + 3))

/-- Default analytic exterior-degree bound `f_step2(k, ℓ)`:
largest `i ≤ ℓ` satisfying `i + (m + 1) * ((i + 1) / 2) ≤ ℓ`. -/
def step2F (k ℓ : ℕ) : ℕ :=
  let m := (ℓ - (2 * k + 1)) / 2
  (List.range (ℓ + 1)).foldl
    (fun acc i => if i + (m + 1) * ((i + 1) / 2) ≤ ℓ then max acc i else acc) 0

private lemma le_foldl_max_if (p : ℕ → Prop) [DecidablePred p] (xs : List ℕ) (acc x : ℕ) :
    acc ≤ xs.foldl (fun a i => if p i then max a i else a) acc ∧
    (x ∈ xs → p x → x ≤ xs.foldl (fun a i => if p i then max a i else a) acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep : acc ≤ if p y then max acc y else acc := by split_ifs <;> omega
    have ⟨h1, h2⟩ := ih (if p y then max acc y else acc)
    refine ⟨hstep.trans h1, fun hx hpx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · have : x ≤ if p x then max acc x else acc := by rw [if_pos hpx]; exact le_max_right _ _
      exact this.trans h1
    · exact h2 hmem hpx

theorem spacing_chord_bound_oddMid {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + spacingH k (2 * k + 1 + 2 * m) := by
  have h := OddMidLocal.spacing_chord_bound hk hm hf.inj hf.mem hf.adj
    (fun u hu1 hu2 ⟨g, hi, hm', ha⟩ => hno u hu1 hu2 ⟨g, ⟨hi, hm', ha⟩⟩)
  have hm_eq : (2 * k + 1 + 2 * m - (2 * k + 1)) / 2 = m := by omega
  change OddMidLocal.edges G (Finset.univ.image f) ≤ _
  unfold spacingH
  dsimp only
  rw [hm_eq]
  dsimp only at h
  omega

theorem step2_cross_bound_oddMid {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.crossEdges G (S \ OddMid.verts f) (OddMid.verts f) ≤
      step2F k (2 * k + 1 + 2 * m) * (S.card - (2 * k + 1 + 2 * m)) := by
  let ℓ := 2 * k + 1 + 2 * m
  have hsub : OddMid.verts f ⊆ S := Finset.image_subset_iff.mpr fun i _ => hf.mem i
  have hcardC : (OddMid.verts f).card = ℓ := by
    rw [OddMid.verts, Finset.card_image_of_injective _ hf.inj, Finset.card_univ, Fintype.card_fin]
  have hcardR : (S \ OddMid.verts f).card = S.card - ℓ := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  rw [OddMid.crossEdges_eq_sum_deg, ← hcardR]
  calc ∑ x ∈ S \ OddMid.verts f, OddMid.deg G (OddMid.verts f) x
      ≤ ∑ _x ∈ S \ OddMid.verts f, step2F k ℓ := Finset.sum_le_sum fun x hx => by
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxC : x ∉ Finset.univ.image f := (Finset.mem_sdiff.mp hx).2
        have hdeg_eq : OddMid.deg G (OddMid.verts f) x =
            (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i)).card := by
          rw [OddMid.verts, OddMid.deg_image G f hf.inj]
        have hbound := OddMidLocal.step2_mask_bound hk hm hf.inj hf.mem hf.adj
          (fun u hu1 hu2 ⟨g, hi, hm', ha⟩ => hno u hu1 hu2 ⟨g, ⟨hi, hm', ha⟩⟩) hxS hxC
        rw [hdeg_eq]
        have hle_ell : (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i)).card ≤ ℓ := by
          simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin ℓ => G.Adj x (f i))
        have hm_eq : (ℓ - (2 * k + 1)) / 2 = m := by omega
        unfold step2F
        dsimp only
        rw [hm_eq]
        exact (le_foldl_max_if (fun i => i + (m + 1) * ((i + 1) / 2) ≤ ℓ) (List.range (ℓ + 1)) 0 _).2
          (List.mem_range.mpr (by omega)) hbound
    _ = (S \ OddMid.verts f).card * step2F k ℓ := by simp
    _ = step2F k ℓ * (S \ OddMid.verts f).card := Nat.mul_comm _ _

/-! ## 3. Pure-`Bool` Zero-Brandt Schedule Verifier & `sparse_block_induction` -/

/-- Plain Bondy (`e > t^2 / 4`) + Kopylov (`max kop2 kopk`) step at order `t ≥ 2k + 1`. -/
def bondyKopOk (k : ℕ) (Mget : ℕ → ℕ) (t : ℕ) : Bool :=
  decide (t * t / 4 ≤ Mget t) &&
  decide ((2 * k - 1) * (2 * k - 2) / 2 + 2 * (t - (2 * k - 1)) ≤ Mget t) &&
  decide (k * t - k * (k + 1) / 2 ≤ Mget t)

/-- Voss–Zuluaga (`d = k + 1`) + shortest-long-odd-cycle peeling step with disjunctive `(H, X)` pairs
(supports both single `(H, X)` bounds and conditional case-splits like `k = 12, ℓ = 27`). -/
def vossPeelOkPairs (k : ℕ) (Mget : ℕ → ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ)) (t : ℕ) : Bool :=
  decide (2 * k + 3 ≤ t) &&
  decide (Mget (t - 1) + k ≤ Mget t) &&
  let maxM := (t - (2 * k + 1)) / 2
  (List.range maxM).all fun idx =>
    let m := idx + 1
    let ℓ := 2 * k + 1 + 2 * m
    let u := t - ℓ
    (hxPairs ℓ u).all fun p =>
      decide (ℓ + Mget u + p.1 + p.2 ≤ Mget t) ||
      decide (Mget (t - 1) + 2 + (2 * p.1 + p.2) / ℓ ≤ Mget t)

/-- Pure-`Bool` Zero-Brandt/Zero-HFS sparse schedule verifier with disjunctive `(H, X)` pairs. -/
def checkSchedulePairs (k : ℕ) (M : List ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ)) : Bool :=
  let N := 8 * k + 1
  let Mget : ℕ → ℕ := fun t => M.getD t 0
  let zTab := buildZTable k (3 * k)
  let baseOk := (List.range (2 * k + 1)).all fun t => decide (t * (t - 1) ≤ 2 * Mget t)
  let cutOk := (List.range (N + 1)).all fun a =>
    if a < 2 then true
    else (List.range (N + 1)).all fun b =>
      if b < 2 || N < a + b - 1 then true
      else decide (Mget a + Mget b ≤ Mget (a + b - 1))
  let bipOk := (List.range (N + 1)).all fun t =>
    if t ≤ 2 * k then true
    else (List.range (min t (3 * k) + 1)).all fun a =>
      if 3 * k < t - a then true
      else decide (zLookup zTab a (t - a) ≤ Mget t)
  let stepOk := (List.range (N + 1)).all fun t =>
    if t ≤ 2 * k then true
    else bondyKopOk k Mget t || vossPeelOkPairs k Mget hxPairs t
  let finalOk := decide (6 * Mget N < N * (N - 1))
  decide (M.length = N + 1) && baseOk && cutOk && bipOk && stepOk && finalOk

/-- Single-pair convenience wrapper for `checkSchedulePairs`. -/
def checkSchedule (k : ℕ) (M : List ℕ) (hBound : ℕ → ℕ) (xBound : ℕ → ℕ → ℕ) : Bool :=
  checkSchedulePairs k M (fun ℓ u => [(hBound ℓ, xBound ℓ u)])

/-- Averaging lemma on a cycle `C ⊆ A`: there exists `v ∈ C` with
`deg G A v ≤ 2 + (2 * H + X) / C.card`. -/
private lemma exists_cycle_vertex_low_deg {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A C : Finset V} {H X : ℕ}
    (hsub : C ⊆ A) (hCpos : 0 < C.card)
    (heC : OddMid.edges G C ≤ C.card + H)
    (hcr : OddMid.crossEdges G (A \ C) C ≤ X) :
    ∃ v ∈ C, OddMid.deg G A v ≤ 2 + (2 * H + X) / C.card := by
  have hsum : ∑ v ∈ C, OddMid.deg G A v = 2 * OddMid.edges G C + OddMid.crossEdges G (A \ C) C := by
    have hsplit : ∀ v ∈ C, OddMid.deg G A v = OddMid.deg G C v + OddMid.deg G (A \ C) v := by
      intro v _
      unfold OddMid.deg
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      rw [← Finset.filter_union, Finset.union_sdiff_of_subset hsub]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ C, OddMid.deg G C v = 2 * OddMid.edges G C := by
      rw [OddMid.double G C]
      unfold OddMid.orderedEdgesIn OddMid.deg
      have hbi : (C ×ˢ C).filter (fun p => G.Adj p.1 p.2) =
          C.biUnion fun v => (C.filter (G.Adj v)).map
            ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hu, hw⟩, hadj⟩; exact ⟨u, hu, w, ⟨hw, hadj⟩, rfl⟩
        · rintro ⟨u', hu', w', ⟨hw', hadj⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨hu', hw'⟩, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => (Finset.card_map _).symm
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro _ h1 h2
        obtain ⟨_, _, heq1⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, heq2⟩ := Finset.mem_map.mp h2
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have h2 : ∑ v ∈ C, OddMid.deg G (A \ C) v = OddMid.crossEdges G (A \ C) C := by
      rw [← OddMid.crossEdges_eq_sum_deg, OddMid.crossEdges_comm]
    rw [h1, h2]
  obtain ⟨v, hvC, hvmin⟩ := Finset.exists_min_image C (OddMid.deg G A) (Finset.card_pos.mp hCpos)
  refine ⟨v, hvC, ?_⟩
  have hmul : C.card * OddMid.deg G A v ≤ ∑ w ∈ C, OddMid.deg G A w := by
    calc C.card * OddMid.deg G A v = ∑ _w ∈ C, OddMid.deg G A v := by simp
      _ ≤ ∑ w ∈ C, OddMid.deg G A w := Finset.sum_le_sum hvmin
  have hle : C.card * OddMid.deg G A v ≤ 2 * C.card + (2 * H + X) := by omega
  have hdiv : OddMid.deg G A v ≤ (2 * C.card + (2 * H + X)) / C.card :=
    (Nat.le_div_iff_mul_le hCpos).mpr (by rw [Nat.mul_comm]; exact hle)
  have hdiv_eq : (2 * C.card + (2 * H + X)) / C.card = 2 + (2 * H + X) / C.card := by
    rw [Nat.mul_comm, Nat.mul_add_div hCpos]
  omega

/-- General-`k` Zero-Brandt Sparse Branch B `block_induction` with disjunctive `(H, X)` pairs
(supports conditional case splits such as `k = 12, ℓ = 27` in addition to single `(H, X)` bounds). -/
theorem sparse_block_induction_pairs {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (M : List ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ))
    (hsched : checkSchedulePairs k M hxPairs = true)
    (hVoss : ∀ (A : Finset V), 2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hCycleBound : ∀ (A : Finset V) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → V),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ p ∈ hxPairs (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)),
        OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + p.1 ∧
        OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2)
    {S : Finset V} (hno : ¬ OddMid.HasC G S (2 * k + 1))
    (halpha : OddMid.AlphaBound G S (3 * k))
    (hseed : OddMid.SeedFree k G S)
    (hcard : S.card ≤ 8 * k + 1) :
    OddMid.edges G S ≤ M.getD S.card 0 := by
  let N := 8 * k + 1
  let Mget : ℕ → ℕ := fun t => M.getD t 0
  let zTab := buildZTable k (3 * k)
  simp only [checkSchedulePairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsched
  obtain ⟨⟨⟨⟨⟨_hMlen, hbaseOk⟩, hcutOk⟩, hbipOk⟩, hstepOk⟩, _hfinalOk⟩ := hsched
  let P : Finset V → Prop := fun A =>
    ¬ OddMid.HasC G A (2 * k + 1) ∧ OddMid.AlphaBound G A (3 * k) ∧ OddMid.SeedFree k G A
  have hher : ∀ {A B : Finset V}, P A → B ⊆ A → P B := by
    intro A B ⟨h1, h2, h3⟩ hBA
    exact ⟨fun ⟨f, cf⟩ => h1 ⟨f, ⟨cf.inj, fun i => hBA (cf.mem i), cf.adj⟩⟩,
      fun I hI hInd => h2 I (hI.trans hBA) hInd,
      fun X hX Y hY => h3 X (hX.trans hBA) Y (hY.trans hBA)⟩
  refine OddMid.block_induction (G := G) P Mget (2 * k) N (by omega) hher ?_ ?_ ?_ ⟨hno, halpha, hseed⟩ hcard
  · -- Base `t ≤ 2*k`
    intro t ht
    have h := hbaseOk t (List.mem_range.mpr (by omega))
    simpa [Mget] using h
  · -- Cut superadditivity `2 ≤ a, 2 ≤ b, a + b - 1 ≤ N`
    intro a b ha hb hab
    have h1 := hcutOk a (List.mem_range.mpr (by omega))
    rw [if_neg (by omega)] at h1
    have h2 := (List.all_eq_true.mp h1) b (List.mem_range.mpr (by omega))
    rw [if_neg (by simp [show ¬ b < 2 by omega, show ¬ 8 * k + 1 < a + b - 1 by omega])] at h2
    simpa [Mget] using h2
  · -- 2-connected block `2*k + 1 ≤ A.card ≤ N`
    intro A hAlo hAhi ⟨hAno, hAalpha, hAseed⟩ hAtwo hprev
    by_cases hAbip : OddMid.Bip G A
    · -- Bipartite case: Zarankiewicz DP table
      refine bip_edges_le_of_zTable hAbip hAalpha hAseed fun a ha1 ha2 => ?_
      have h1 := hbipOk A.card (List.mem_range.mpr (by omega))
      rw [if_neg (by omega)] at h1
      have h2 := (List.all_eq_true.mp h1) a (List.mem_range.mpr (by omega))
      rw [if_neg (by omega)] at h2
      simpa [Mget, zTab] using h2
    · -- 2-connected non-bipartite case: either Bondy+Kopylov OR Voss+cycle peeling!
      have hstep := hstepOk A.card (List.mem_range.mpr (by omega))
      rw [if_neg (by omega)] at hstep
      rcases Bool.or_eq_true _ _ |>.mp hstep with hBK | hVP
      · -- Branch 1: Plain Bondy (`e > t^2 / 4`) + Kopylov
        simp only [bondyKopOk, Bool.and_eq_true, decide_eq_true_eq] at hBK
        obtain ⟨⟨hb, hk2⟩, hkk⟩ := hBK
        by_contra hgt; push Not at hgt
        dsimp only [Mget] at hgt
        have hbo : A.card ^ 2 / 4 < OddMid.edges G A := by rw [sq]; omega
        have hshort : ∀ c, 2 * k + 1 ≤ c → ¬ OddMid.HasC G A c := fun c hc hHas =>
          hAno (OddMid.bondy_weakly_pancyclic hbo (by omega) hc hHas)
        have hkop := OddMid.kopylov (k := k) hk hAlo hAtwo hshort
        have : OddMid.edges G A ≤ M.getD A.card 0 := hkop.trans (max_le hk2 hkk)
        omega
      · -- Branch 2: Voss–Zuluaga (`d = k + 1`) + shortest-long-odd-cycle peeling
        simp only [vossPeelOkPairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hVP
        obtain ⟨⟨hA23, hlowStep⟩, hcycSteps⟩ := hVP
        by_cases hlow : ∃ x ∈ A, OddMid.deg G A x ≤ k
        · obtain ⟨x, hxA, hdx⟩ := hlow
          have hsub : A.erase x ⊆ A := Finset.erase_subset x A
          have hlt : (A.erase x).card < A.card := Finset.card_erase_lt_of_mem hxA
          have hpeel := hprev (A.erase x) hsub hlt
          rw [Finset.card_erase_of_mem hxA] at hpeel
          rw [OddMid.erase_edges G hxA]
          dsimp only [Mget] at hpeel ⊢
          omega
        · push Not at hlow
          have hmindeg : ∀ x ∈ A, k + 1 ≤ OddMid.deg G A x := fun x hx => by have := hlow x hx; omega
          obtain ⟨ℓ₀, hℓ₀_ge, hℓ₀_odd, hℓ₀_has⟩ := hVoss A hA23 hAhi hAtwo hAbip hmindeg
          have hex_min : ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ ∧
              ∀ ℓ', 2 * k + 1 ≤ ℓ' → ℓ' % 2 = 1 → ℓ' < ℓ → ¬ OddMid.HasC G A ℓ' := by
            let P_len : ℕ → Prop := fun ℓ => 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ
            classical
            have hne : ∃ ℓ, P_len ℓ := ⟨ℓ₀, hℓ₀_ge, hℓ₀_odd, hℓ₀_has⟩
            refine ⟨Nat.find hne, (Nat.find_spec hne).1, (Nat.find_spec hne).2.1,
              (Nat.find_spec hne).2.2, fun ℓ' h1 h2 hlt h3 => Nat.find_min hne hlt ⟨h1, h2, h3⟩⟩
          obtain ⟨ℓ, hℓ_ge, hℓ_odd, ⟨f, cf⟩, hℓ_min⟩ := hex_min
          have hℓ_ne : ℓ ≠ 2 * k + 1 := fun h => hAno (h ▸ ⟨f, cf⟩)
          have hCsub0 : OddMid.verts f ⊆ A := Finset.image_subset_iff.mpr fun i _ => cf.mem i
          have hCcard0 : (OddMid.verts f).card = ℓ := by
            rw [OddMid.verts, Finset.card_image_of_injective _ cf.inj, Finset.card_univ, Fintype.card_fin]
          have hℓ_le : ℓ ≤ A.card := hCcard0 ▸ Finset.card_le_card hCsub0
          obtain ⟨m, hm1, rfl⟩ : ∃ m, 1 ≤ m ∧ ℓ = 2 * k + 1 + 2 * m := ⟨(ℓ - (2 * k + 1)) / 2, by omega, by omega⟩
          have hno_short : ∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1) :=
            fun u hu1 hu2 => hℓ_min (2 * u + 1) (by omega) (by omega) (by omega)
          obtain ⟨p, hp_mem, hH, hX⟩ := hCycleBound A m f hm1 hAhi cf hno_short hmindeg
          have hidx : m - 1 < (A.card - (2 * k + 1)) / 2 := by omega
          have hstep_m := hcycSteps (m - 1) (List.mem_range.mpr hidx)
          rw [show m - 1 + 1 = m by omega] at hstep_m
          have hp_ok := hstep_m p hp_mem
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hp_ok
          rcases hp_ok with hc1 | hc2
          · have hRcard : (A \ OddMid.verts f).card = A.card - (2 * k + 1 + 2 * m) := by
              have := Finset.card_sdiff_add_card_eq_card hCsub0; omega
            have hRlt : (A \ OddMid.verts f).card < A.card := by omega
            have hRle := hprev (A \ OddMid.verts f) Finset.sdiff_subset hRlt
            rw [hRcard] at hRle
            rw [OddMid.split_sub G hCsub0]
            dsimp only [Mget] at hRle ⊢
            omega
          · have hCpos : 0 < (OddMid.verts f).card := by omega
            obtain ⟨v, hvC, hvdeg⟩ := exists_cycle_vertex_low_deg hCsub0 hCpos
              (by rw [hCcard0]; exact hH) hX
            rw [hCcard0] at hvdeg
            have hvA : v ∈ A := hCsub0 hvC
            have hEr := hprev (A.erase v) (Finset.erase_subset v A) (Finset.card_erase_lt_of_mem hvA)
            rw [Finset.card_erase_of_mem hvA] at hEr
            rw [OddMid.erase_edges G hvA]
            dsimp only [Mget] at hEr ⊢
            omega

/-- Single-pair convenience wrapper for `sparse_block_induction_pairs`. -/
theorem sparse_block_induction {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (M : List ℕ) (hBound : ℕ → ℕ) (xBound : ℕ → ℕ → ℕ)
    (hsched : checkSchedule k M hBound xBound = true)
    (hVoss : ∀ (A : Finset V), 2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hChords : ∀ (A : Finset V) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → V),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + hBound (2 * k + 1 + 2 * m))
    (hCross : ∀ (A : Finset V) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → V),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
        xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)))
    {S : Finset V} (hno : ¬ OddMid.HasC G S (2 * k + 1))
    (halpha : OddMid.AlphaBound G S (3 * k))
    (hseed : OddMid.SeedFree k G S)
    (hcard : S.card ≤ 8 * k + 1) :
    OddMid.edges G S ≤ M.getD S.card 0 :=
  sparse_block_induction_pairs hk M (fun ℓ u => [(hBound ℓ, xBound ℓ u)]) hsched hVoss
    (fun A m f hm hA cf hno' hdeg =>
      ⟨(hBound (2 * k + 1 + 2 * m), xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m))),
       List.mem_singleton_self _, hChords A m f hm hA cf hno', hCross A m f hm hA cf hno' hdeg⟩)
    hno halpha hseed hcard

/-! ## 4. Master Ramsey Wiring (`6 ≤ k ≤ 17`) -/

/-- Master upper bound with disjunctive `(H, X)` pairs (`6 ≤ k ≤ 17`). -/
theorem upper_of_sparse_schedule_pairs {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ))
    (hsched : checkSchedulePairs k M hxPairs = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hCycleBound : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ p ∈ hxPairs (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)),
        OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + p.1 ∧
        OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2) :
    ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      OddMid.IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i := by
  classical
  intro c hc
  by_contra hno
  have hfree : ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c i) := fun i hi => hno ⟨i, hi⟩
  obtain ⟨hcov, _hdisj⟩ := (OddMid.isEdgeColouring_top_iff c).mp hc
  have hbridge := UniformBridge.uniform_strong_bridge_iSup k (by omega) c hc hfree
  obtain ⟨i, hdense⟩ := OddMid.exists_dense_colour (8 * k + 1) c hcov
  rw [Nat.add_sub_cancel] at hdense
  have halpha : OddMid.AlphaBound (c i) Finset.univ (3 * k) :=
    fun I _ hInd => hbridge i I hInd
  have hno_univ : ¬ OddMid.HasC (c i) Finset.univ (2 * k + 1) := by
    rintro ⟨f, cf⟩
    exact hfree i (OddMid.copyCycle (by omega) f cf.inj cf.adj)
  by_cases hseed : ∃ A B : Finset (Fin (8 * k + 1)), OddMid.DenseSeed k (c i) A B
  · have hlt := OddMid.dense_branchA_bound hk6 hk17 (hfree i) halpha hseed
    omega
  · have hsf : OddMid.SeedFree k (c i) Finset.univ := fun A _ B _ hs => hseed ⟨A, B, hs⟩
    have hbound := sparse_block_induction_pairs (G := c i) (by omega : 2 ≤ k) M hxPairs hsched
      (hVoss (c i)) (hCycleBound (c i)) hno_univ halpha hsf (by simp)
    rw [OddMid.edges_univ, Finset.card_univ, Fintype.card_fin] at hbound
    have hfinal : 6 * M.getD (8 * k + 1) 0 < (8 * k + 1) * (8 * k) := by
      simp only [checkSchedulePairs, Bool.and_eq_true, decide_eq_true_eq] at hsched
      have hf := hsched.2
      rwa [Nat.add_sub_cancel] at hf
    omega

theorem ramsey_odd_of_sparse_schedule_pairs {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ))
    (hsched : checkSchedulePairs k M hxPairs = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hCycleBound : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ p ∈ hxPairs (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)),
        OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + p.1 ∧
        OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2) :
    OddMid.multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 :=
  OddMid.ramsey_odd_eq_of_upper k (by omega)
    (upper_of_sparse_schedule_pairs hk6 hk17 M hxPairs hsched hVoss hCycleBound)

theorem raw_upper_of_sparse_schedule_pairs {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hxPairs : ℕ → ℕ → List (ℕ × ℕ))
    (hsched : checkSchedulePairs k M hxPairs = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hCycleBound : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ p ∈ hxPairs (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)),
        OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + p.1 ∧
        OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid.raw_upper_of_upper k (by omega)
    (upper_of_sparse_schedule_pairs hk6 hk17 M hxPairs hsched hVoss hCycleBound) f hsym

/-- Single-pair convenience master upper bound (`6 ≤ k ≤ 17`). -/
theorem upper_of_sparse_schedule {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hBound : ℕ → ℕ) (xBound : ℕ → ℕ → ℕ)
    (hsched : checkSchedule k M hBound xBound = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hChords : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + hBound (2 * k + 1 + 2 * m))
    (hCross : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
        xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m))) :
    ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      OddMid.IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i :=
  upper_of_sparse_schedule_pairs hk6 hk17 M (fun ℓ u => [(hBound ℓ, xBound ℓ u)]) hsched hVoss
    (fun G _ A m f hm hA cf hno hdeg =>
      ⟨(hBound (2 * k + 1 + 2 * m), xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m))),
       List.mem_singleton_self _, hChords G A m f hm hA cf hno, hCross G A m f hm hA cf hno hdeg⟩)

theorem ramsey_odd_of_sparse_schedule {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hBound : ℕ → ℕ) (xBound : ℕ → ℕ → ℕ)
    (hsched : checkSchedule k M hBound xBound = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hChords : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + hBound (2 * k + 1 + 2 * m))
    (hCross : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
        xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m))) :
    OddMid.multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 :=
  OddMid.ramsey_odd_eq_of_upper k (by omega)
    (upper_of_sparse_schedule hk6 hk17 M hBound xBound hsched hVoss hChords hCross)

theorem raw_upper_of_sparse_schedule {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    (M : List ℕ) (hBound : ℕ → ℕ) (xBound : ℕ → ℕ → ℕ)
    (hsched : checkSchedule k M hBound xBound = true)
    (hVoss : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj] (A : Finset (Fin (8 * k + 1))),
      2 * k + 3 ≤ A.card → A.card ≤ 8 * k + 1 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (hChords : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + hBound (2 * k + 1 + 2 * m))
    (hCross : ∀ (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
      (A : Finset (Fin (8 * k + 1))) (m : ℕ) (f : Fin (2 * k + 1 + 2 * m) → Fin (8 * k + 1)),
      1 ≤ m → A.card ≤ 8 * k + 1 → OddMid.Cyc G A f →
      (∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1)) →
      (∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) →
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
        xBound (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)))
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid.raw_upper_of_upper k (by omega)
    (upper_of_sparse_schedule hk6 hk17 M hBound xBound hsched hVoss hChords hCross) f hsym

#print axioms zLookup_buildZTable_eq_zBound
#print axioms spacing_chord_bound_oddMid
#print axioms step2_cross_bound_oddMid
#print axioms sparse_block_induction_pairs
#print axioms sparse_block_induction
#print axioms ramsey_odd_of_sparse_schedule_pairs
#print axioms ramsey_odd_of_sparse_schedule
#print axioms raw_upper_of_sparse_schedule

end OddMidSparse
