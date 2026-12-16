module

public import Mathlib

@[expose] public section

/-!
# Shared Base, Definitions, and Lower Bounds for `R_3(C_5) = 17` and `R_3(C_7) = 25`

Exact `IsEdgeColouring` and `multicolourRamsey` definitions matching `R3EvenAllMain` and
`R3C11Main`, general `8k + 1` odd-cycle lower bound (`4 × K_{2k}`), raw referee lower-bound
witnesses on `Fin 16` and `Fin 24`, and core finite-set edge counting lemmas.
-/

open SimpleGraph Finset

namespace R3OddSmall

def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

theorem isEdgeColouring_top_iff {V ι : Type*} (c : ι → SimpleGraph V) :
    IsEdgeColouring (⊤ : SimpleGraph V) c ↔
      (∀ u v : V, u ≠ v → ∃ i, (c i).Adj u v) ∧
      (∀ i j : ι, i ≠ j → ∀ u v : V, ¬ ((c i).Adj u v ∧ (c j).Adj u v)) := by
  unfold IsEdgeColouring
  apply and_congr
  · constructor
    · intro h u v huv
      rw [← SimpleGraph.iSup_adj, ← h]
      exact huv
    · intro h
      ext u v
      rw [top_adj, SimpleGraph.iSup_adj]
      exact ⟨h u v, fun ⟨_, ha⟩ => ha.ne⟩
  · simp only [SimpleGraph.disjoint_left, not_and]

def colourGraph {V : Type*} (f : V → V → Fin 3) (hsym : ∀ u v, f u v = f v u)
    (i : Fin 3) : SimpleGraph V where
  Adj u v := u ≠ v ∧ f u v = i
  symm := ⟨fun u v h => ⟨h.1.symm, (hsym u v).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem colourGraph_isEdgeColouring {V : Type*} (f : V → V → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    IsEdgeColouring (⊤ : SimpleGraph V) (colourGraph f hsym) := by
  apply (isEdgeColouring_top_iff _).mpr
  exact ⟨fun u v h => ⟨f u v, h, rfl⟩,
    fun _ _ hij _ _ ⟨hi, hj⟩ => hij (hi.2.symm.trans hj.2)⟩

theorem exists_dense_colour (N : ℕ) (c : Fin 3 → SimpleGraph (Fin N))
    [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin N, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) :
    ∃ i : Fin 3, N * (N - 1) ≤ 6 * (c i).edgeFinset.card := by
  let E : Fin 3 → Finset (Fin N × Fin N) :=
    fun i => Finset.univ.filter fun p => (c i).Adj p.1 p.2
  have hsub : (Finset.univ : Finset (Fin N)).offDiag ⊆ Finset.univ.biUnion E := by
    intro ⟨u, v⟩ hp
    obtain ⟨i, hi⟩ := hcov u v (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcount : N * (N - 1) ≤ ∑ i, (E i).card := calc
    N * (N - 1) = (Finset.univ : Finset (Fin N)).offDiag.card := by
      simp [Finset.offDiag_card, Nat.mul_sub]
    _ ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (E i).card := Finset.card_biUnion_le
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => (E i).card) Finset.univ_nonempty
  have hle := hcount.trans (Finset.sum_le_sum hmax)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have he : 2 * (c i).edgeFinset.card = (E i).card := (c i).two_mul_card_edgeFinset
  exact ⟨i, by omega⟩

/-! ## Cycle construction helpers -/

lemma fin_sub_eq_one_imp {L : ℕ} (hL : 3 ≤ L) (a b : Fin L)
    (h : (L - b.val + a.val) % L = 1) :
    a.val = (b.val + 1) % L := by
  have ha := a.isLt; have hb := b.isLt
  by_cases hlt : b.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases hab : a.val < b.val
    · have h1 : L - b.val + a.val < L := by omega
      rw [Nat.mod_eq_of_lt h1] at h; omega
    · have h1 : L - b.val + a.val = L + (a.val - b.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
  · have hb1 : b.val = L - 1 := by omega
    rw [hb1] at h ⊢
    have hmod : (L - 1 + 1) % L = 0 := by
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]
    rw [hmod]
    have h1 : L - (L - 1) + a.val = a.val + 1 := by omega
    rw [h1] at h
    by_cases ha1 : a.val + 1 < L
    · rw [Nat.mod_eq_of_lt ha1] at h; omega
    · have : a.val + 1 = L := by omega
      rw [this, Nat.mod_self] at h; omega

theorem cycleGraph_copy_of_fin {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (v : Fin L → V) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph L ⊑ G := by
  have : NeZero L := ⟨by omega⟩
  refine ⟨⟨⟨v, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj'] at hab
  rcases hab with h1 | h2
  · have hb : a = ⟨(b.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have hval : (a - b).val = 1 := h1
      rw [Fin.val_sub] at hval
      exact fin_sub_eq_one_imp hL a b hval
    rw [hb]
    exact (hadj b).symm
  · have ha : b = ⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have hval : (b - a).val = 1 := h2
      rw [Fin.val_sub] at hval
      exact fin_sub_eq_one_imp hL b a hval
    rw [ha]
    exact hadj a

theorem has_cycle_of_list {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (xs : List V) (hlen : xs.length = L) (hnd : xs.Nodup)
    (hadj : ∀ i : Fin L, G.Adj (xs.get (i.cast hlen.symm))
      (xs.get ((⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L).cast hlen.symm))) :
    cycleGraph L ⊑ G := by
  refine cycleGraph_copy_of_fin hL (fun i => xs.get (i.cast hlen.symm)) ?_ hadj
  intro a b hab
  have hget := List.nodup_iff_injective_get.mp hnd hab
  exact Fin.ext (by simpa using congrArg Fin.val hget)

theorem has_c5_of_nodup {V : Type*} {G : SimpleGraph V} (v0 v1 v2 v3 v4 : V)
    (hnd : [v0, v1, v2, v3, v4].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    cycleGraph 5 ⊑ G := by
  refine has_cycle_of_list (by omega) [v0, v1, v2, v3, v4] rfl hnd fun i => ?_
  fin_cases i <;> simpa using (by first | exact e01 | exact e12 | exact e23 | exact e34 | exact e40)

theorem has_c7_of_nodup {V : Type*} {G : SimpleGraph V} (v0 v1 v2 v3 v4 v5 v6 : V)
    (hnd : [v0, v1, v2, v3, v4, v5, v6].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e60 : G.Adj v6 v0) :
    cycleGraph 7 ⊑ G := by
  refine has_cycle_of_list (by omega) [v0, v1, v2, v3, v4, v5, v6] rfl hnd fun i => ?_
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact e60)

/-! ## General Odd-Cycle Lower Bound `8k + 1 ≤ R_3(C_{2k+1})` (`4 × K_{2k}` construction) -/

def block4 (k : ℕ) (x : ℕ) : Fin 4 :=
  if x < 2 * k then 0
  else if x < 4 * k then 1
  else if x < 6 * k then 2
  else 3

def lowerColor (k : ℕ) (u v : Fin (8 * k)) : Fin 3 :=
  if (u.val < 4 * k) ≠ (v.val < 4 * k) then 0
  else if block4 k u.val ≠ block4 k v.val then 1
  else 2

lemma lowerColor_symm (k : ℕ) (u v : Fin (8 * k)) : lowerColor k u v = lowerColor k v u := by
  unfold lowerColor
  by_cases h1 : (u.val < 4 * k) ≠ (v.val < 4 * k)
  · have h1' : (v.val < 4 * k) ≠ (u.val < 4 * k) := h1.symm
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ (v.val < 4 * k) ≠ (u.val < 4 * k) := fun h => h1 h.symm
    rw [if_neg h1, if_neg h1']
    by_cases h2 : block4 k u.val ≠ block4 k v.val
    · have h2' : block4 k v.val ≠ block4 k u.val := h2.symm
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ block4 k v.val ≠ block4 k u.val := fun h => h2 h.symm
      rw [if_neg h2, if_neg h2']

lemma cycleGraph_step_adj {L : ℕ} (hL : 3 ≤ L) {m : ℕ} (hm : m + 1 < L) :
    (cycleGraph L).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
  have : NeZero L := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  rw [Fin.val_sub]
  dsimp only
  have h1 : L - m + (m + 1) = L + 1 := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma cycleGraph_wrap_adj {L : ℕ} (hL : 3 ≤ L) :
    (cycleGraph L).Adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero L := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  rw [Fin.val_sub]
  dsimp only
  have h1 : L - (L - 1) + 0 = 1 := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

lemma no_odd_cycle_bipartite {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L)
    (b : V → Bool) (hbip : ∀ u v, G.Adj u v → b u ≠ b v) :
    ¬ (cycleGraph L ⊑ G) := by
  have : NeZero L := ⟨by omega⟩
  rintro ⟨φ⟩
  have hstep : ∀ n : ℕ, (hn : n < L) →
      b (φ ⟨n, hn⟩) = (if n % 2 = 0 then b (φ ⟨0, by omega⟩) else !(b (φ ⟨0, by omega⟩))) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hn
      have hm : m < L := by omega
      have hne := hbip _ _ (φ.toHom.map_rel (cycleGraph_step_adj hL hn))
      have ihm := ih hm
      cases h0 : b (φ ⟨0, by omega⟩) <;> cases h1 : b (φ ⟨m + 1, hn⟩) <;>
        by_cases hp : m % 2 = 0 <;> simp_all [Nat.succ_mod_two_eq_zero_iff]
  have hne := hbip _ _ (φ.toHom.map_rel (cycleGraph_wrap_adj hL))
  have hL1 := hstep (L - 1) (by omega)
  obtain ⟨r, rfl⟩ := hodd
  have hev : (2 * r + 1 - 1) % 2 = 0 := by omega
  rw [if_pos hev] at hL1
  exact hne hL1

theorem lowerColor_no_odd_cycle (k : ℕ) (hk : 2 ≤ k) (col : Fin 3) :
    ¬ (cycleGraph (2 * k + 1) ⊑ colourGraph (lowerColor k) (lowerColor_symm k) col) := by
  fin_cases col
  · refine no_odd_cycle_bipartite (by omega) ⟨k, rfl⟩ (fun u => decide (u.val < 4 * k)) ?_
    intro u v ⟨_, hcol⟩
    unfold lowerColor at hcol
    split_ifs at hcol with h1 h2
    · intro heq
      have := congrArg (· = true) heq
      simp only [decide_eq_true_eq] at this
      exact h1 this
    · exact absurd hcol (by decide)
    · exact absurd hcol (by decide)
  · refine no_odd_cycle_bipartite (by omega) ⟨k, rfl⟩
      (fun u => decide (block4 k u.val = 0 ∨ block4 k u.val = 2)) ?_
    intro u v ⟨_, hcol⟩
    unfold lowerColor at hcol
    split_ifs at hcol with h1 h2
    · exact absurd hcol (by decide)
    · push Not at h1
      have hu := u.isLt; have hv := v.isLt
      intro heq
      have := congrArg (· = true) heq
      simp only [decide_eq_true_eq] at this
      unfold block4 at h2 this
      by_cases hu2 : u.val < 2 * k <;> by_cases hu4 : u.val < 4 * k <;>
        by_cases hu6 : u.val < 6 * k <;>
        by_cases hv2 : v.val < 2 * k <;> by_cases hv4 : v.val < 4 * k <;>
        by_cases hv6 : v.val < 6 * k <;> simp_all <;> omega
    · exact absurd hcol (by decide)
  · rintro ⟨φ⟩
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    let q0 := block4 k (φ ⟨0, by omega⟩).val
    have hsame : ∀ n : ℕ, (hn : n < 2 * k + 1) → block4 k (φ ⟨n, hn⟩).val = q0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hn
        have hcol := (φ.toHom.map_rel (cycleGraph_step_adj (by omega) hn)).2
        unfold lowerColor at hcol
        split_ifs at hcol with h1 h2
        · exact absurd hcol (by decide)
        · exact absurd hcol (by decide)
        · push Not at h2
          exact h2.symm.trans (ih (by omega))
    let S : Finset (Fin (8 * k)) := Finset.univ.filter fun u => block4 k u.val = q0
    have hcard_le : 2 * k + 1 ≤ S.card := by
      have hsub : (Finset.univ.image (fun i : Fin (2 * k + 1) => φ i)) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame i.val i.isLt⟩
      have h1 := Finset.card_le_card hsub
      have hφ_inj : Function.Injective (fun i : Fin (2 * k + 1) => φ i) := fun a b h => φ.injective h
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hS_le : S.card ≤ 2 * k := by
      have hbounds : ∀ x : Fin (8 * k), block4 k x.val = q0 →
          q0.val * (2 * k) ≤ x.val ∧ x.val < q0.val * (2 * k) + 2 * k := by
        intro x hq
        have hx := x.isLt
        unfold block4 at hq
        by_cases h2 : x.val < 2 * k
        · rw [if_pos h2] at hq
          have hqv : q0.val = 0 := by rw [← hq]; rfl
          rw [hqv]; omega
        · rw [if_neg h2] at hq
          by_cases h4 : x.val < 4 * k
          · rw [if_pos h4] at hq
            have hqv : q0.val = 1 := by rw [← hq]; rfl
            rw [hqv]; omega
          · rw [if_neg h4] at hq
            by_cases h6 : x.val < 6 * k
            · rw [if_pos h6] at hq
              have hqv : q0.val = 2 := by rw [← hq]; rfl
              rw [hqv]; omega
            · rw [if_neg h6] at hq
              have hqv : q0.val = 3 := by rw [← hq]; rfl
              rw [hqv]; omega
      have hinj : Function.Injective (fun x : {u : Fin (8 * k) // u ∈ S} =>
          (⟨x.1.val - q0.val * (2 * k), by
            have hb := hbounds x.1 (Finset.mem_filter.mp x.2).2
            omega⟩ : Fin (2 * k))) := by
        intro a b hab
        apply Subtype.ext; apply Fin.ext
        have hba := hbounds a.1 (Finset.mem_filter.mp a.2).2
        have hbb := hbounds b.1 (Finset.mem_filter.mp b.2).2
        have hm : a.1.val - q0.val * (2 * k) = b.1.val - q0.val * (2 * k) := congrArg Fin.val hab
        omega
      have hc := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, Fintype.card_fin] at hc
      exact hc
    omega

theorem r3_odd_lower_bound_of_le (k N : ℕ) (hk : 2 ≤ k) (hN : N ≤ 8 * k) :
    ∃ c : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c ∧
      ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c i) := by
  let f : Fin N → Fin N → Fin 3 := fun u v =>
    lowerColor k ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
  have hsym : ∀ u v, f u v = f v u := fun u v => lowerColor_symm k _ _
  refine ⟨colourGraph f hsym, colourGraph_isEdgeColouring f hsym, fun i hcopy => ?_⟩
  rcases hcopy with ⟨φ⟩
  apply lowerColor_no_odd_cycle k hk i
  refine ⟨⟨⟨fun x => ⟨(φ x).val, by omega⟩, ?_⟩, ?_⟩⟩
  · intro a b hab
    have h := φ.toHom.map_rel hab
    refine ⟨fun heq => h.1 (Fin.ext ?_), h.2⟩
    exact congrArg (Fin.val : Fin (8 * k) → ℕ) heq
  · intro a b hab
    have hval : (φ a).val = (φ b).val := congrArg (Fin.val : Fin (8 * k) → ℕ) hab
    exact φ.injective (Fin.ext hval)

theorem r3_odd_lower_bound_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i) :
    8 * k + 1 ≤ multicolourRamsey (cycleGraph (2 * k + 1)) 3 := by
  unfold multicolourRamsey
  set S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, cycleGraph (2 * k + 1) ⊑ c i}
  have hne : S.Nonempty := ⟨8 * k + 1, hUpper⟩
  by_contra hlt
  push Not at hlt
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨c, hcol, hfree⟩ := r3_odd_lower_bound_of_le k (sInf S) hk (by omega)
  obtain ⟨i, hi⟩ := hmem c hcol
  exact hfree i hi

theorem r3_odd_eq_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i) :
    multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 :=
  le_antisymm (Nat.sInf_le hUpper) (r3_odd_lower_bound_of_upper k hk hUpper)

theorem referee_raw_r3_odd_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : Fin (8 * k) → Fin (8 * k) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k)),
        Function.Injective v →
        ∃ i : Fin (2 * k + 1), ¬ (v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) := by
  refine ⟨lowerColor k, lowerColor_symm k, fun col v hinj => ?_⟩
  by_contra hall
  push Not at hall
  apply lowerColor_no_odd_cycle k hk col
  refine cycleGraph_copy_of_fin (by omega) v hinj fun i => ?_
  have hi := hall i
  have hnext : (⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = i + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
  rw [hnext]
  exact hi

theorem referee_raw_r3_odd_upper_of_upper (k : ℕ) (hk : 2 ≤ k)
    (hUpper : ∀ c : Fin 3 → SimpleGraph (Fin (8 * k + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) c →
      ∃ i : Fin 3, cycleGraph (2 * k + 1) ⊑ c i)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  obtain ⟨col, ⟨φ⟩⟩ := hUpper (colourGraph f hsym) (colourGraph_isEdgeColouring f hsym)
  refine ⟨col, fun i => φ i, φ.injective, fun i => ?_⟩
  have step : (cycleGraph (2 * k + 1)).Adj i (i + 1) := by
    rw [cycleGraph_adj']
    exact Or.inr (by rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
  exact φ.toHom.map_rel step

/-! ## Core Finite-Set Edge Counting Helpers -/

def orderedEdgesIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) : ℕ :=
  (S.filter (G.Adj u)).card

lemma crossEdges_eq_sum_deg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, degIn G T u := by
  unfold crossEdges degIn
  have hbi : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      S.biUnion (fun u => (T.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 : u' = x := (Prod.mk.inj heq).1
      have h2 : v' = y := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

lemma orderedEdgesIn_eq_sum_deg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    orderedEdgesIn G S = ∑ u ∈ S, degIn G S u :=
  crossEdges_eq_sum_deg G S S

lemma crossEdges_comm {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma orderedEdgesIn_even {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (orderedEdgesIn G S) := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hcard : orderedEdgesIn G S = 2 * H.edgeFinset.card := by
    rw [H.two_mul_card_edgeFinset]
    unfold orderedEdgesIn
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
      ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      exact ⟨(a.1, b.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.2, b.2⟩, hab⟩, rfl⟩
  exact ⟨H.edgeFinset.card, by omega⟩

def edgeCount {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  orderedEdgesIn G S / 2

lemma two_mul_edgeCount {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S = orderedEdgesIn G S := by
  obtain ⟨m, hm⟩ := orderedEdgesIn_even G S
  unfold edgeCount; omega

lemma edgeCount_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCount G Finset.univ = G.edgeFinset.card := by
  have h1 := two_mul_edgeCount G Finset.univ
  have h2 : 2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, orderedEdgesIn_eq_sum_deg]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← G.card_neighborFinset_eq_degree]
    unfold degIn; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  omega

lemma crossEdges_union_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S1 S2 T : Finset V} (hd : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  simp only [crossEdges_eq_sum_deg, Finset.sum_union hd]

lemma crossEdges_union_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T1 T2 : Finset V} (hd : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hd, crossEdges_comm G T1 S, crossEdges_comm G T2 S]

lemma edgeCount_union_disjoint {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hd : Disjoint S T) :
    edgeCount G (S ∪ T) = edgeCount G S + edgeCount G T + crossEdges G S T := by
  have hord : orderedEdgesIn G (S ∪ T) =
      orderedEdgesIn G S + orderedEdgesIn G T + 2 * crossEdges G S T := by
    change crossEdges G (S ∪ T) (S ∪ T) =
      crossEdges G S S + crossEdges G T T + 2 * crossEdges G S T
    rw [crossEdges_union_left G hd, crossEdges_union_right G hd, crossEdges_union_right G hd,
      crossEdges_comm G T S]
    omega
  have h1 := two_mul_edgeCount G (S ∪ T)
  have h2 := two_mul_edgeCount G S
  have h3 := two_mul_edgeCount G T
  omega

lemma crossEdges_le_mul {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  calc crossEdges G S T
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

lemma degIn_le_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    degIn G S u ≤ S.card := Finset.card_filter_le _ _

lemma degIn_le_card_sub_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    degIn G S u ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj u) ⊆ S.erase u := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_erase.mpr ⟨hv.2.ne', hv.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at hle
  exact hle

lemma edgeCount_le_choose2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S ≤ S.card * (S.card - 1) := by
  rw [two_mul_edgeCount, orderedEdgesIn_eq_sum_deg]
  calc ∑ u ∈ S, degIn G S u
      ≤ ∑ _u ∈ S, (S.card - 1) := Finset.sum_le_sum fun u hu => degIn_le_card_sub_one G hu
    _ = S.card * (S.card - 1) := by simp

lemma edgeCount_mono {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hsub : S ⊆ T) :
    edgeCount G S ≤ edgeCount G T := by
  have h1 := two_mul_edgeCount G S
  have h2 := two_mul_edgeCount G T
  have hord : orderedEdgesIn G S ≤ orderedEdgesIn G T :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hsub hsub))
  omega

lemma edgeCount_indep_eq_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    edgeCount G S = 0 := by
  have hord : orderedEdgesIn G S = 0 := by
    unfold orderedEdgesIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ hp
    rw [Finset.mem_product] at hp
    exact hind u hp.1 v hp.2
  have h := two_mul_edgeCount G S
  omega

lemma crossEdges_eq_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    crossEdges G S T = 0 := by
  unfold crossEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ hp
  rw [Finset.mem_product] at hp
  exact hno u hp.1 v hp.2

lemma edgeCount_insert {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∉ S) :
    edgeCount G (insert u S) = edgeCount G S + degIn G S u := by
  have hdisj : Disjoint ({u} : Finset V) S := Finset.disjoint_singleton_left.mpr hu
  have hun : insert u S = {u} ∪ S := by simp
  rw [hun, edgeCount_union_disjoint G hdisj]
  have h0 : edgeCount G {u} = 0 := edgeCount_indep_eq_zero G (by
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact G.loopless.irrefl u)
  have hc : crossEdges G {u} S = degIn G S u := by
    rw [crossEdges_eq_sum_deg]; simp
  omega

lemma edgeCount_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    edgeCount G S = edgeCount G (S.erase u) + degIn G S u := by
  have h1 := edgeCount_insert G (S := S.erase u) (u := u) (Finset.notMem_erase u S)
  rw [Finset.insert_erase hu] at h1
  have hdeg : degIn G (S.erase u) u = degIn G S u := by
    unfold degIn; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hv⟩, ha⟩ => ⟨hv, ha⟩, fun ⟨hv, ha⟩ => ⟨⟨ha.ne', hv⟩, ha⟩⟩
  omega

end R3OddSmall
