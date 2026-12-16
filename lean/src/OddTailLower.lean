import OddTailBase

/-!
# OddTailLower — Explicit `4 × K_{2k}` Lower Bound (`R_3(C_{2k+1}) ≥ 8k + 1`)

On `8k` vertices partitioned into four classes `0, 1, 2, 3` of size `2k`:
- Color 0 (Red): edges within each class (`4` disjoint cliques `K_{2k}`, max component size `2k`).
- Color 1 (Blue): edges between classes with different high bit (`{0,1}` vs `{2,3}`, bipartite!).
- Color 2 (Green): edges between classes with same high bit and different low bit (`0↔1`, `2↔3`, bipartite!).
None of the three colors contains `C_{2k+1}` (odd cycle of length `2k + 1`).
-/

open SimpleGraph Finset

namespace OddTail556

def lowerCol (k : ℕ) (u v : Fin (8 * k)) : Fin 3 :=
  if u.val / (2 * k) = v.val / (2 * k) then 0
  else if (u.val / (2 * k)) / 2 ≠ (v.val / (2 * k)) / 2 then 1
  else 2

lemma lowerCol_symm (k : ℕ) (u v : Fin (8 * k)) :
    lowerCol k u v = lowerCol k v u := by
  unfold lowerCol
  split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | exact absurd h1.symm ‹_› | omega

private lemma cycleGraph_adj_succ (n : ℕ) (hn : 2 ≤ n) :
    let : NeZero n := ⟨by omega⟩
    ∀ i : Fin n, (cycleGraph n).Adj i (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro _ i
  rw [cycleGraph_adj]
  right; simp

/-- An odd cycle cannot exist in a graph whose edges all cross a Boolean partition. -/
private lemma no_odd_cycle_of_bipartite {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (side : V → Bool)
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v)
    (v : Fin (2 * k + 1) → V)
    (hadj : ∀ i : Fin (2 * k + 1),
      let : NeZero (2 * k + 1) := ⟨by omega⟩
      G.Adj (v i) (v (i + 1))) : False := by
  let : NeZero (2 * k + 1) := ⟨by omega⟩
  have hflip : ∀ t : ℕ, t ≤ 2 * k + 1 →
      side (v ⟨t % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) =
        if t % 2 = 0 then side (v 0) else !(side (v 0)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hprev := ih (by omega)
      let i : Fin (2 * k + 1) := ⟨t % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
      have hsucc : i + 1 = ⟨(t + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        rw [Fin.add_def]
        change (t % (2 * k + 1) + (1 : Fin (2 * k + 1)).val) % (2 * k + 1) = (t + 1) % (2 * k + 1)
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
        exact Nat.mod_add_mod t (2 * k + 1) 1
      have hne := hbip _ _ (hadj i)
      rw [hsucc] at hne
      have hne' : side (v ⟨(t + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) = !(side (v i)) := by
        cases h1 : side (v i) <;> cases h2 : side (v ⟨(t + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) <;>
          simp_all
      rw [hne', hprev]
      by_cases he : t % 2 = 0
      · simp [he, show (t + 1) % 2 ≠ 0 by omega]
      · simp [he, show (t + 1) % 2 = 0 by omega]
  have h2k1 := hflip (2 * k + 1) le_rfl
  simp only [Nat.mod_self, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h2k1
  have hzero : (⟨0, by omega⟩ : Fin (2 * k + 1)) = 0 := rfl
  rw [hzero] at h2k1
  cases hs : side (v 0) <;> simp [hs] at h2k1

/-- Raw lower bound: explicit symmetric 3-coloring of `K_{8k}` avoiding monochromatic `C_{2k+1}`. -/
theorem referee_raw_odd_lower (k : ℕ) (hk : 2 ≤ k) :
    let : NeZero (2 * k + 1) := ⟨by omega⟩
    ∃ f : Fin (8 * k) → Fin (8 * k) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k)),
        Function.Injective v →
        (∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False := by
  let : NeZero (2 * k + 1) := ⟨by omega⟩
  refine ⟨lowerCol k, lowerCol_symm k, ?_⟩
  intro col v hinj hadj
  let G : SimpleGraph (Fin (8 * k)) :=
    { Adj := fun a b => a ≠ b ∧ lowerCol k a b = col
      symm := ⟨fun a b h => ⟨h.1.symm, (lowerCol_symm k a b).symm.trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hadjG : ∀ i : Fin (2 * k + 1), G.Adj (v i) (v (i + 1)) := hadj
  fin_cases col
  · -- Color 0 (Red): all vertices of the cycle lie in one class of size `2k`
    have hsame : ∀ t : ℕ, (ht : t < 2 * k + 1) →
        (v ⟨t, ht⟩).val / (2 * k) = (v 0).val / (2 * k) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let i : Fin (2 * k + 1) := ⟨t, by omega⟩
        have hsucc : i + 1 = ⟨t + 1, ht⟩ := by
          apply Fin.ext
          rw [Fin.add_def]
          change (t + (1 : Fin (2 * k + 1)).val) % (2 * k + 1) = t + 1
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), Nat.mod_eq_of_lt ht]
        have hc : lowerCol k (v i) (v ⟨t + 1, ht⟩) = 0 := by
          simpa [hsucc] using (hadj i).2
        unfold lowerCol at hc
        split_ifs at hc with h1 h2
        · exact h1.symm.trans hprev
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
    let c0 := (v 0).val / (2 * k)
    let B : Finset (Fin (8 * k)) := univ.filter (fun x : Fin (8 * k) => x.val / (2 * k) = c0)
    have hBcard : B.card ≤ 2 * k := by
      have hsub : B.image (fun x : Fin (8 * k) => x.val % (2 * k)) ⊆ range (2 * k) := by
        intro r hr
        obtain ⟨x, _, rfl⟩ := mem_image.mp hr
        exact mem_range.mpr (Nat.mod_lt _ (by omega))
      have hinjMod : Set.InjOn (fun x : Fin (8 * k) => x.val % (2 * k)) (B : Set (Fin (8 * k))) := by
        intro x hx y hy hmod
        have hx' : x.val / (2 * k) = c0 := (mem_filter.mp hx).2
        have hy' : y.val / (2 * k) = c0 := (mem_filter.mp hy).2
        apply Fin.ext
        have dx : 2 * k * (x.val / (2 * k)) + x.val % (2 * k) = x.val := Nat.div_add_mod x.val (2 * k)
        have dy : 2 * k * (y.val / (2 * k)) + y.val % (2 * k) = y.val := Nat.div_add_mod y.val (2 * k)
        dsimp only at hmod
        rw [hx'] at dx; rw [hy'] at dy
        omega
      calc B.card = (B.image (fun x : Fin (8 * k) => x.val % (2 * k))).card :=
              (card_image_of_injOn hinjMod).symm
        _ ≤ (range (2 * k)).card := card_le_card hsub
        _ = 2 * k := card_range (2 * k)
    have himg : (univ : Finset (Fin (2 * k + 1))).image v ⊆ B := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, hsame i.val i.isLt⟩
    have hcard := card_le_card himg
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
    omega
  · -- Color 1 (Blue): bipartite by high bit `(u / 2k) / 2`
    apply no_odd_cycle_of_bipartite (G := G) (by omega : 1 ≤ k)
      (fun u => decide ((u.val / (2 * k)) / 2 = 0)) ?_ v hadjG
    intro u w hG
    have hc : lowerCol k u w = 1 := hG.2
    unfold lowerCol at hc
    split_ifs at hc with h1 h2
    · exact absurd hc (by decide)
    · have hu_lt : u.val / (2 * k) < 4 := Nat.div_lt_of_lt_mul (by have := u.isLt; omega)
      have hw_lt : w.val / (2 * k) < 4 := Nat.div_lt_of_lt_mul (by have := w.isLt; omega)
      generalize hcu : u.val / (2 * k) = cu at h2 hu_lt ⊢
      generalize hcw : w.val / (2 * k) = cw at h2 hw_lt ⊢
      intro heq
      by_cases hzu : cu / 2 = 0
      · have hzw : cw / 2 = 0 := by simpa [hzu] using heq.symm
        exact h2 (hzu.trans hzw.symm)
      · have hzw : cw / 2 ≠ 0 := by simpa [hzu] using heq.symm
        exact h2 (by omega)
    · exact absurd hc (by decide)
  · -- Color 2 (Green): bipartite by low bit `(u / 2k) % 2`
    apply no_odd_cycle_of_bipartite (G := G) (by omega : 1 ≤ k)
      (fun u => decide ((u.val / (2 * k)) % 2 = 0)) ?_ v hadjG
    intro u w hG
    have hc : lowerCol k u w = 2 := hG.2
    unfold lowerCol at hc
    split_ifs at hc with h1 h2
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · push Not at h2
      intro heq
      have hmod : (u.val / (2 * k)) % 2 = (w.val / (2 * k)) % 2 := by
        by_cases hzu : (u.val / (2 * k)) % 2 = 0
        · have hzw : (w.val / (2 * k)) % 2 = 0 := by simpa [hzu] using heq.symm
          omega
        · have hzw : (w.val / (2 * k)) % 2 ≠ 0 := by simpa [hzu] using heq.symm
          omega
      exact h1 (by omega)

/-- Lower bound coloring in `IsEdgeColouring` form. -/
theorem odd_lower_coloring (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Fin 3 → SimpleGraph (Fin (8 * k)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k))) 3 c ∧
      ∀ i : Fin 3, ¬ (cycleGraph (2 * k + 1) ⊑ c i) := by
  let : NeZero (2 * k + 1) := ⟨by omega⟩
  obtain ⟨f, hsym, hno⟩ := referee_raw_odd_lower k hk
  let c : Fin 3 → SimpleGraph (Fin (8 * k)) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun u v h => ⟨h.1.symm, (hsym u v).symm.trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · ext u v
    rw [top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨f u v, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro i j hne
    apply SimpleGraph.disjoint_left.mpr
    intro u v hi hj
    exact hne (hi.2.symm.trans hj.2)
  · intro col ⟨φ⟩
    apply hno col (fun i => φ i) φ.injective
    intro i
    exact φ.toHom.map_rel (cycleGraph_adj_succ (2 * k + 1) (by omega) i)

theorem odd_lower_of_mem {k N : ℕ} (hk : 2 ≤ k)
    (hmem : ∀ c : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) 3 c → ∃ i, cycleGraph (2 * k + 1) ⊑ c i) :
    8 * k + 1 ≤ N := by
  by_contra hlt
  have hle : N ≤ 8 * k := by omega
  obtain ⟨c, hcol, hno⟩ := odd_lower_coloring k hk
  let emb : Fin N ↪ Fin (8 * k) := ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
  let c' : Fin 3 → SimpleGraph (Fin N) := fun i => (c i).comap emb
  have hcol' : IsEdgeColouring (⊤ : SimpleGraph (Fin N)) 3 c' := by
    refine ⟨?_, ?_⟩
    · ext u v
      rw [top_adj, SimpleGraph.iSup_adj]
      constructor
      · intro hne
        have hne' : emb u ≠ emb v := emb.injective.ne hne
        have htop : (⊤ : SimpleGraph (Fin (8 * k))).Adj (emb u) (emb v) := hne'
        rw [hcol.1, SimpleGraph.iSup_adj] at htop
        exact htop
      · rintro ⟨i, hi⟩
        exact fun heq => (c i).ne_of_adj hi (congrArg emb heq)
    · intro i j hne
      apply SimpleGraph.disjoint_left.mpr
      intro u v hi hj
      exact SimpleGraph.disjoint_left.mp (hcol.2 i j hne) (emb u) (emb v) hi hj
  obtain ⟨i, ⟨φ⟩⟩ := hmem c' hcol'
  let embCopy : (c' i).Copy (c i) := ⟨⟨emb, fun {_ _} h => h⟩, emb.injective⟩
  exact hno i ⟨embCopy.comp φ⟩

theorem erdos_556_odd_lower (k : ℕ) (hk : 2 ≤ k)
    (hne : {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) 3 c → ∃ i, cycleGraph (2 * k + 1) ⊑ c i}.Nonempty) :
    8 * k + 1 ≤ multicolourRamsey (cycleGraph (2 * k + 1)) 3 := by
  exact le_csInf hne (fun N hN => odd_lower_of_mem hk hN)

#print axioms referee_raw_odd_lower
#print axioms odd_lower_coloring
#print axioms erdos_556_odd_lower
end OddTail556
