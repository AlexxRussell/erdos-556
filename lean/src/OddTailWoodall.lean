import OddTailKopylov
import UniversalStability3k1

/-!
# OddTailWoodall — Woodall/Brandt Downward Cycle Lemma & Füredi–Gunderson `f_k(n)`

Proved completely from first principles with zero custom axioms:
1. `mantel_triangle`: `|S|² < 4 * e(S) → HasC G S 3`.
2. `woodall_downward`: `|S|² < 4 * e(S) ∧ 4 ≤ ℓ ∧ HasC G S ℓ → HasC G S (ℓ - 1)`.
3. `furedi_gunderson_odd`: for all `k ≥ 2`, `¬ HasC G S (2 * k + 1) → edges G S ≤ fg k S.card`.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

section WoodallHelpers
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Mantel's Theorem:** strictly more than `|S|² / 4` edges force a triangle. -/
theorem mantel_triangle {S : Finset V} (he : S.card * S.card < 4 * edges G S) :
    HasC G S 3 := by
  by_contra hno3
  -- For every edge `u v` in `S`, `N_S(u)` and `N_S(v)` are disjoint, so `deg(u) + deg(v) ≤ |S|`.
  have hedge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → deg G S u + deg G S v ≤ S.card := by
    intro u hu v hv huv
    have hdisj : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      obtain ⟨hw, huw⟩ := mem_filter.mp hwu
      obtain ⟨_, hvw⟩ := mem_filter.mp hwv
      apply hno3
      let f : Fin 3 → V := ![u, v, w]
      have hne1 : u ≠ v := huv.ne
      have hne2 : u ≠ w := huw.ne
      have hne3 : v ≠ w := hvw.ne
      refine ⟨f, ?_, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> first | contradiction | exact absurd hab.symm ‹_›
      · intro i; fin_cases i <;> simp [f, hu, hv, hw]
      · intro i
        fin_cases i
        · simpa [f, step] using huv
        · simpa [f, step] using hvw
        · simpa [f, step] using huw.symm
    have hsub : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hcard
    exact hcard
  -- Sum `deg u + deg v ≤ |S|` over all ordered edges `(u, v)` in `S`:
  let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hsum_le : ∑ p ∈ E, (deg G S p.1 + deg G S p.2) ≤ E.card * S.card := by
    have h1 : ∑ p ∈ E, (deg G S p.1 + deg G S p.2) ≤ ∑ _ ∈ E, S.card := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp', hadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp'
      exact hedge p.1 h1 p.2 h2 hadj
    simpa using h1
  have hEcard : E.card = 2 * edges G S := (double G S).symm
  have hsum_deg_sq : ∑ p ∈ E, deg G S p.1 = ∑ u ∈ S, deg G S u * deg G S u := by
    have hbi : E = S.biUnion (fun u => (S.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [E, mem_filter, mem_product, mem_biUnion, mem_map]
      constructor
      · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
        have h1 : u' = x := (Prod.mk.inj heq).1
        have h2 : v' = y := (Prod.mk.inj heq).2
        subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
    rw [hbi, sum_biUnion]
    · refine sum_congr rfl fun u _ => ?_
      rw [sum_map]
      change ∑ _ ∈ S.filter (G.Adj u), deg G S u = deg G S u * deg G S u
      rw [sum_const, smul_eq_mul]
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [mem_map] at h1 h2
      obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hsum_sym : ∑ p ∈ E, deg G S p.2 = ∑ p ∈ E, deg G S p.1 := by
    refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp; simp only [E, mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by simp [E, hp.1.1, hp.1.2, hp.2.symm], rfl⟩
    · intro p _; rfl
  rw [sum_add_distrib, hsum_sym, hsum_deg_sq, hEcard] at hsum_le
  -- Cauchy–Schwarz: `(∑ deg u)^2 ≤ |S| * ∑ (deg u)^2`
  have hcs : (∑ u ∈ S, deg G S u) * (∑ u ∈ S, deg G S u) ≤
      S.card * ∑ u ∈ S, deg G S u * deg G S u := by
    have hZ : ((∑ u ∈ S, (deg G S u : ℤ)) ^ 2) ≤
        (S.card : ℤ) * ∑ u ∈ S, (deg G S u : ℤ) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (deg G S u : ℤ))
      simpa using hsq
    zify
    have h1 : (∑ x ∈ S, (deg G S x : ℤ)) * (∑ x ∈ S, (deg G S x : ℤ)) =
        (∑ u ∈ S, (deg G S u : ℤ)) ^ 2 := (sq _).symm
    have h2 : ∑ x ∈ S, (deg G S x : ℤ) * (deg G S x : ℤ) = ∑ u ∈ S, (deg G S u : ℤ) ^ 2 :=
      sum_congr rfl fun u _ => (sq _).symm
    rw [h1, h2]; exact hZ
  rw [sum_deg_eq_two_edges G S] at hcs
  have hepos : 0 < edges G S := by omega
  nlinarith

/-- Helper: cyclic shift by `d` on `Fin ℓ`. -/
private def rot {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) (d : ℕ) : Fin ℓ :=
  ⟨(i.val + d) % ℓ, Nat.mod_lt _ hℓ⟩

private lemma rot_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : rot hℓ i 0 = i := by
  apply Fin.ext; simp [rot, Nat.mod_eq_of_lt i.isLt]

private lemma rot_add {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) (a b : ℕ) :
    rot hℓ (rot hℓ i a) b = rot hℓ i (a + b) := by
  apply Fin.ext; simp [rot, Nat.mod_add_mod, Nat.add_assoc]

private lemma rot_step {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) (a : ℕ) :
    step (rot hℓ i a) = rot hℓ i (a + 1) := by
  apply Fin.ext; simp [step, rot, Nat.mod_add_mod, Nat.add_assoc]

private lemma rot_inj {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ)
    (heq : rot hℓ i a = rot hℓ i b) : a = b := by
  have hv := congrArg Fin.val heq
  dsimp only [rot] at hv
  have hi := i.isLt
  by_cases h1 : i.val + a < ℓ <;> by_cases h2 : i.val + b < ℓ
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma rot_adj {S : Finset V} {ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → V} (c : Cyc G S f)
    (i : Fin ℓ) (a : ℕ) : G.Adj (f (rot hℓ i a)) (f (rot hℓ i (a + 1))) := by
  rw [← rot_step hℓ i a]; exact c.adj _

/-- Skipping one vertex via a distance-2 chord produces `C_{ℓ-1}`. -/
private lemma no_dist2_chord {S : Finset V} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {f : Fin ℓ → V}
    (c : Cyc G S f) (hno : ¬ HasC G S (ℓ - 1)) (i : Fin ℓ) :
    ¬ G.Adj (f i) (f (rot (by omega) i 2)) := by
  intro hadj
  apply hno
  let g : Fin (ℓ - 1) → V := fun t =>
    if t.val = 0 then f i else f (rot (by omega) i (t.val + 1))
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · have hEq : rot (by omega) i 0 = rot (by omega) i (b.val + 1) := by
        rw [rot_zero]; exact c.inj hab
      have := rot_inj (by omega) i (by omega) (by omega) hEq; omega
    · have hEq : rot (by omega) i (a.val + 1) = rot (by omega) i 0 := by
        rw [rot_zero]; exact c.inj hab
      have := rot_inj (by omega) i (by omega) (by omega) hEq; omega
    · have := rot_inj (by omega) i (by omega) (by omega) (c.inj hab)
      exact Fin.ext (by omega)
  · intro t; dsimp only [g]; split_ifs <;> exact c.mem _
  · intro t
    by_cases ht0 : t.val = 0
    · have hst : (step t).val = 1 := by simp [step, ht0, Nat.mod_eq_of_lt (by omega : 1 < ℓ - 1)]
      dsimp only [g]
      rw [if_pos ht0, if_neg (by omega), hst]
      exact hadj
    · by_cases htlast : t.val + 1 = ℓ - 1
      · have hst : (step t).val = 0 := by simp [step, htlast]
        dsimp only [g]
        rw [if_neg ht0, if_pos hst]
        have hstep := rot_adj (by omega) c i (ℓ - 1)
        have heq1 : t.val + 1 = ℓ - 1 := htlast
        have heq2 : rot (by omega) i (ℓ - 1 + 1) = i := by
          apply Fin.ext; simp [rot, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_eq_of_lt i.isLt]
        rw [heq2] at hstep
        rw [heq1]; exact hstep
      · have hlt : t.val + 1 < ℓ - 1 := by omega
        have hst : (step t).val = t.val + 1 := by simp [step, Nat.mod_eq_of_lt hlt]
        dsimp only [g]
        rw [if_neg ht0, if_neg (by omega), hst]
        exact rot_adj (by omega) c i (t.val + 1)

/-- **Bondy's Chord Bound:** on `C_ℓ` (`ℓ ≥ 4`) with no `C_{ℓ-1}`, `4 * e(V(C)) ≤ ℓ²`. -/
lemma cycle_chord_bound {S : Finset V} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {f : Fin ℓ → V}
    (c : Cyc G S f) (hno : ¬ HasC G S (ℓ - 1)) :
    4 * edges G (verts f) ≤ ℓ * ℓ := by
  have hℓpos : 0 < ℓ := by omega
  have hforb : ∀ i : Fin ℓ, ∀ d : ℕ, d < ℓ →
      ¬ (G.Adj (f i) (f (rot hℓpos i d)) ∧ G.Adj (f (rot hℓpos i 1)) (f (rot hℓpos i (d + 2)))) := by
    intro i d hd ⟨h1, h2⟩
    by_cases hd0 : d = 0
    · subst hd0; rw [rot_zero] at h1; exact G.ne_of_adj h1 rfl
    by_cases hd1 : d = 1
    · subst hd1
      have h2' : G.Adj (f (rot hℓpos i 1)) (f (rot hℓpos (rot hℓpos i 1) 2)) := by
        simpa [rot_add] using h2
      exact no_dist2_chord hℓ c hno (rot hℓpos i 1) h2'
    by_cases hd2 : d = 2
    · subst hd2; exact no_dist2_chord hℓ c hno i h1
    by_cases hdm1 : d = ℓ - 1
    · subst hdm1
      have heq : rot hℓpos i (ℓ - 1 + 2) = rot hℓpos i 1 := by
        apply Fin.ext; simp [rot, show i.val + (ℓ - 1 + 2) = (i.val + 1) + ℓ by omega]
      rw [heq] at h2; exact G.ne_of_adj h2 rfl
    by_cases hdm2 : d = ℓ - 2
    · subst hdm2
      have h1' : G.Adj (f (rot hℓpos i (ℓ - 2))) (f (rot hℓpos (rot hℓpos i (ℓ - 2)) 2)) := by
        have heq : rot hℓpos (rot hℓpos i (ℓ - 2)) 2 = i := by
          apply Fin.ext; simp [rot, show i.val + (ℓ - 2) + 2 = i.val + ℓ by omega, Nat.mod_eq_of_lt i.isLt]
        rw [heq]; exact h1.symm
      exact no_dist2_chord hℓ c hno (rot hℓpos i (ℓ - 2)) h1'
    -- General case: `3 ≤ d ≤ ℓ - 3`, build `C_{ℓ-1}` skipping ONLY `rot i (d + 1)`!
    apply hno
    let idx : Fin (ℓ - 1) → ℕ := fun t =>
      if t.val = 0 then 0
      else if t.val ≤ d then d + 1 - t.val
      else t.val + 1
    have hidx_lt : ∀ t : Fin (ℓ - 1), idx t < ℓ := by
      intro t; dsimp only [idx]; split_ifs <;> omega
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      dsimp only [idx] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    let g : Fin (ℓ - 1) → V := fun t => f (rot hℓpos i (idx t))
    refine ⟨g, ?_, fun t => c.mem _, ?_⟩
    · intro a b hab
      exact hidx_inj (rot_inj hℓpos i (hidx_lt a) (hidx_lt b) (c.inj hab))
    · intro t
      by_cases ht0 : t.val = 0
      · have hst : (step t).val = 1 := by simp [step, ht0, Nat.mod_eq_of_lt (by omega : 1 < ℓ - 1)]
        have hi0 : idx t = 0 := by simp [idx, ht0]
        have hi1 : idx (step t) = d := by simp [idx, hst, show 1 ≤ d by omega]
        dsimp only [g]; rw [hi0, hi1, rot_zero]; exact h1
      · by_cases htd : t.val < d
        · have hst : (step t).val = t.val + 1 := by simp [step, Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ - 1)]
          have hi0 : idx t = d + 1 - t.val := by simp [idx, ht0, show t.val ≤ d by omega]
          have hi1 : idx (step t) = d - t.val := by
            simp only [idx, hst, show ¬ t.val + 1 = 0 by omega, show t.val + 1 ≤ d by omega, ↓reduceIte]; omega
          dsimp only [g]; rw [hi0, hi1]
          have hstep := rot_adj hℓpos c i (d - t.val)
          have heq : d - t.val + 1 = d + 1 - t.val := by omega
          rw [heq] at hstep; exact hstep.symm
        · by_cases hteqd : t.val = d
          · have hst : (step t).val = d + 1 := by
              simp [step, hteqd, Nat.mod_eq_of_lt (by omega : d + 1 < ℓ - 1)]
            have hi0 : idx t = 1 := by simp [idx, hteqd, hd0]
            have hi1 : idx (step t) = d + 2 := by simp [idx, hst, show ¬ d + 1 ≤ d by omega]
            dsimp only [g]; rw [hi0, hi1]; exact h2
          · by_cases htlast : t.val + 1 = ℓ - 1
            · have hst : (step t).val = 0 := by simp [step, htlast]
              have hi0 : idx t = ℓ - 1 := by simp [idx, ht0, show ¬ t.val ≤ d by omega]; omega
              have hi1 : idx (step t) = 0 := by simp [idx, hst]
              dsimp only [g]; rw [hi0, hi1, rot_zero]
              have hstep := rot_adj hℓpos c i (ℓ - 1)
              have heq : rot hℓpos i (ℓ - 1 + 1) = i := by
                apply Fin.ext; simp [rot, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_eq_of_lt i.isLt]
              rwa [heq] at hstep
            · have hst : (step t).val = t.val + 1 := by
                simp [step, Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ - 1)]
              have hi0 : idx t = t.val + 1 := by simp [idx, ht0, show ¬ t.val ≤ d by omega]
              have hi1 : idx (step t) = t.val + 2 := by
                simp [idx, hst, show ¬ t.val + 1 ≤ d by omega]
              dsimp only [g]; rw [hi0, hi1]
              exact rot_adj hℓpos c i (t.val + 1)
  -- For every `i : Fin ℓ`, `deg(f i) + deg(f (step i)) ≤ ℓ`
  have hpair : ∀ i : Fin ℓ, deg G (verts f) (f i) + deg G (verts f) (f (step i)) ≤ ℓ := by
    intro i
    let A := (range ℓ).filter (fun d => G.Adj (f i) (f (rot hℓpos i d)))
    let B := (range ℓ).filter (fun d => G.Adj (f (rot hℓpos i 1)) (f (rot hℓpos i (d + 2))))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro d hA hB
      exact hforb i d (mem_range.mp (mem_filter.mp hA).1)
        ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
    have hAB : A.card + B.card ≤ ℓ := by
      rw [← card_union_of_disjoint hdisj]
      calc (A ∪ B).card ≤ (range ℓ).card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        _ = ℓ := card_range ℓ
    have hAeq : A.card = deg G (verts f) (f i) := by
      rw [verts, deg_image G f c.inj]
      refine card_bij (fun d _ => rot hℓpos i d) ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩
      · intro d1 h1 d2 h2 heq
        exact rot_inj hℓpos i (mem_range.mp (mem_filter.mp h1).1)
          (mem_range.mp (mem_filter.mp h2).1) heq
      · intro j hj
        refine ⟨(j.val + ℓ - i.val) % ℓ, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hℓpos), ?_⟩, ?_⟩
        · have heq : rot hℓpos i ((j.val + ℓ - i.val) % ℓ) = j := by
            apply Fin.ext; simp only [rot, Nat.add_mod_mod]
            rw [show i.val + (j.val + ℓ - i.val) = j.val + ℓ by have := i.isLt; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [heq]; exact (mem_filter.mp hj).2
        · apply Fin.ext; simp only [rot, Nat.add_mod_mod]
          rw [show i.val + (j.val + ℓ - i.val) = j.val + ℓ by have := i.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hBeq : B.card = deg G (verts f) (f (step i)) := by
      rw [verts, deg_image G f c.inj]
      have hst : step i = rot hℓpos i 1 := by apply Fin.ext; simp [step, rot]
      rw [hst]
      refine card_bij (fun d _ => rot hℓpos i (d + 2)) ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩
      · intro d1 h1 d2 h2 heq
        have h1' := mem_range.mp (mem_filter.mp h1).1
        have h2' := mem_range.mp (mem_filter.mp h2).1
        have hv := congrArg Fin.val heq
        dsimp only [rot] at hv
        have heq' : rot hℓpos (rot hℓpos i 2) d1 = rot hℓpos (rot hℓpos i 2) d2 := by
          apply Fin.ext; dsimp only [rot]; rw [Nat.mod_add_mod, Nat.mod_add_mod]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv
        exact rot_inj hℓpos (rot hℓpos i 2) h1' h2' heq'
      · intro j hj
        let r2 := rot hℓpos i 2
        refine ⟨(j.val + ℓ - r2.val) % ℓ, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hℓpos), ?_⟩, ?_⟩
        · have heq : rot hℓpos i ((j.val + ℓ - r2.val) % ℓ + 2) = j := by
            apply Fin.ext; simp only [rot]
            have h1 : (i.val + ((j.val + ℓ - r2.val) % ℓ + 2)) % ℓ =
                (r2.val + (j.val + ℓ - r2.val) % ℓ) % ℓ := by
              dsimp only [r2, rot]
              rw [Nat.mod_add_mod]
              congr 1; omega
            rw [h1, Nat.add_mod_mod, show r2.val + (j.val + ℓ - r2.val) = j.val + ℓ by
                have := r2.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [heq]; exact (mem_filter.mp hj).2
        · apply Fin.ext; simp only [rot]
          have h1 : (i.val + ((j.val + ℓ - r2.val) % ℓ + 2)) % ℓ =
              (r2.val + (j.val + ℓ - r2.val) % ℓ) % ℓ := by
            dsimp only [r2, rot]; rw [Nat.mod_add_mod]; congr 1; omega
          rw [h1, Nat.add_mod_mod, show r2.val + (j.val + ℓ - r2.val) = j.val + ℓ by
              have := r2.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    omega
  -- Sum over all `i : Fin ℓ`!
  have hsum : ∑ i : Fin ℓ, (deg G (verts f) (f i) + deg G (verts f) (f (step i))) ≤ ℓ * ℓ := by
    calc ∑ i : Fin ℓ, (deg G (verts f) (f i) + deg G (verts f) (f (step i)))
        ≤ ∑ _ : Fin ℓ, ℓ := sum_le_sum fun i _ => hpair i
      _ = ℓ * ℓ := by simp
  have hstep_bij : Function.Bijective (step : Fin ℓ → Fin ℓ) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hv := congrArg Fin.val hab; dsimp only [step] at hv
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext
      by_cases h1 : a.val + 1 < ℓ <;> by_cases h2 : b.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, show b.val + 1 = ℓ by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt h2, show a.val + 1 = ℓ by omega, Nat.mod_self] at hv; omega
      · omega
    · intro b
      refine ⟨⟨(b.val + ℓ - 1) % ℓ, Nat.mod_lt _ hℓpos⟩, ?_⟩
      apply Fin.ext; dsimp only [step]; rw [Nat.mod_add_mod]
      rw [show b.val + ℓ - 1 + 1 = b.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  rw [sum_add_distrib] at hsum
  have hsum2 : ∑ i : Fin ℓ, deg G (verts f) (f (step i)) = ∑ i : Fin ℓ, deg G (verts f) (f i) :=
    Fintype.sum_bijective step hstep_bij _ _ fun _ => rfl
  have hsum1 : ∑ i : Fin ℓ, deg G (verts f) (f i) = 2 * edges G (verts f) := by
    rw [← sum_deg_eq_two_edges G (verts f), verts, sum_image (fun a _ b _ h => c.inj h)]
  omega

/-- Exterior vertex degree on `C_ℓ` (`ℓ ≥ 5`) with no `C_{ℓ-1}` is at most `ℓ / 2`. -/
lemma ext_deg_le_half {S : Finset V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ) {f : Fin ℓ → V}
    (c : Cyc G S f) (hno : ¬ HasC G S (ℓ - 1)) {x : V} (hx : x ∈ S \ verts f) :
    2 * deg G (verts f) x ≤ ℓ := by
  have hℓpos : 0 < ℓ := by omega
  have hxS : x ∈ S := (mem_sdiff.mp hx).1
  have hxnot : ∀ i : Fin ℓ, f i ≠ x := fun i h => (mem_sdiff.mp hx).2 (h ▸ vm f i)
  let D := (univ : Finset (Fin ℓ)).filter (fun i => G.Adj x (f i))
  let sh : Fin ℓ → Fin ℓ := fun i => rot hℓpos i 3
  have hsh_inj : Function.Injective sh := by
    intro a b hab
    have hv := congrArg Fin.val hab; dsimp only [sh, rot] at hv
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val + 3 < ℓ <;> by_cases h2 : b.val + 3 < ℓ
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hdisj : Disjoint D (D.image sh) := by
    rw [Finset.disjoint_left]
    intro j hj hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hxi : G.Adj x (f i) := (mem_filter.mp hi).2
    have hxj : G.Adj x (f (rot hℓpos i 3)) := (mem_filter.mp hj).2
    apply hno
    let g : Fin (ℓ - 1) → V := fun t =>
      if t.val = 0 then x else f (rot hℓpos i (t.val + 2))
    refine ⟨g, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [g] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact absurd hab.symm (hxnot _)
      · exact absurd hab (hxnot _)
      · have hEq : rot hℓpos (rot hℓpos i 3) (a.val - 1) = rot hℓpos (rot hℓpos i 3) (b.val - 1) := by
          rw [rot_add, rot_add, show 3 + (a.val - 1) = a.val + 2 by omega,
              show 3 + (b.val - 1) = b.val + 2 by omega]
          exact c.inj hab
        have := rot_inj hℓpos (rot hℓpos i 3) (by have := a.isLt; omega) (by have := b.isLt; omega) hEq
        exact Fin.ext (by omega)
    · intro t; dsimp only [g]; split_ifs
      · exact hxS
      · exact c.mem _
    · intro t
      by_cases ht0 : t.val = 0
      · have hst : (step t).val = 1 := by simp [step, ht0, Nat.mod_eq_of_lt (by omega : 1 < ℓ - 1)]
        dsimp only [g]; rw [if_pos ht0, if_neg (by omega), hst]; exact hxj
      · by_cases htlast : t.val + 1 = ℓ - 1
        · have hst : (step t).val = 0 := by simp [step, htlast]
          dsimp only [g]; rw [if_neg ht0, if_pos hst]
          have heq : rot hℓpos i (t.val + 2) = i := by
            apply Fin.ext; simp [rot, show t.val + 2 = ℓ by omega, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; exact hxi.symm
        · have hst : (step t).val = t.val + 1 := by
            simp [step, Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ - 1)]
          dsimp only [g]; rw [if_neg ht0, if_neg (by omega), hst]
          exact rot_adj hℓpos c i (t.val + 2)
  have hcard := card_le_univ (D ∪ D.image sh)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hsh_inj, Fintype.card_fin] at hcard
  rw [verts, deg_image G f c.inj]
  change 2 * D.card ≤ ℓ
  omega

/-- A simple `u, v`-path of edge-length `p` (`1 ≤ p`, `p + 3 ≤ ℓ`) in `S \ verts f`
forbids `u` seeing `f i` and `v` seeing `f (i + p + 3)`. -/
lemma ext_path_forbids {S : Finset V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ) {f : Fin ℓ → V}
    (c : Cyc G S f) (hno : ¬ HasC G S (ℓ - 1)) {u v : V} {p : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p + 3 ≤ ℓ)
    (hpath : HasPathIn G (S \ verts f) u v p) (i : Fin ℓ) :
    ¬ (G.Adj u (f i) ∧ G.Adj v (f (rot (by omega) i (p + 3)))) := by
  rintro ⟨hu, hv⟩
  have hℓpos : 0 < ℓ := by omega
  obtain ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ := hpath
  apply hno
  -- Vertices `0..p` are `P[0]..P[p]`, vertices `p+1..ℓ-2` are `f(i + p + 3)..f(i + ℓ) = f(i)`!
  let g : Fin (ℓ - 1) → V := fun t =>
    if ht : t.val < p + 1 then P[t.val]'(by omega)
    else f (rot hℓpos i (t.val + 2))
  have hPnot : ∀ (a : ℕ) (ha : a < P.length) (j : Fin ℓ), P[a]'ha ≠ f j := by
    intro a ha j heq
    have hmem := hPsub (P[a]'ha) (List.getElem_mem ha)
    exact (mem_sdiff.mp hmem).2 (heq ▸ vm f j)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · have hfin : (⟨a.val, by omega⟩ : Fin P.length) = ⟨b.val, by omega⟩ :=
        List.nodup_iff_injective_get.mp hPp.1 hab
      have hval := congrArg Fin.val hfin
      exact Fin.ext hval
    · exact absurd hab (hPnot a.val (by omega) _)
    · exact absurd hab.symm (hPnot b.val (by omega) _)
    · have ha_lt : a.val + 2 < ℓ + 1 := by omega
      have hb_lt : b.val + 2 < ℓ + 1 := by omega
      have ha_r : a.val + 2 - (p + 3) < ℓ := by omega
      have hb_r : b.val + 2 - (p + 3) < ℓ := by omega
      have heq' : rot hℓpos (rot hℓpos i (p + 3)) (a.val + 2 - (p + 3)) =
          rot hℓpos (rot hℓpos i (p + 3)) (b.val + 2 - (p + 3)) := by
        rw [rot_add, rot_add, show p + 3 + (a.val + 2 - (p + 3)) = a.val + 2 by omega,
            show p + 3 + (b.val + 2 - (p + 3)) = b.val + 2 by omega]
        exact c.inj hab
      have := rot_inj hℓpos (rot hℓpos i (p + 3)) ha_r hb_r heq'
      exact Fin.ext (by omega)
  · intro t; dsimp only [g]; split_ifs with ht
    · exact (mem_sdiff.mp (hPsub _ (List.getElem_mem _))).1
    · exact c.mem _
  · intro t
    by_cases ht1 : t.val < p
    · have hst : (step t).val = t.val + 1 := by
        simp [step, Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ - 1)]
      dsimp only [g]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hidx : (step t).val = t.val + 1 := hst
      simpa [hidx] using (Kopylov.isChain_iff_get P).mp hPp.2 t.val (by omega)
    · by_cases ht2 : t.val = p
      · have hst : (step t).val = p + 1 := by
          simp [step, ht2, Nat.mod_eq_of_lt (by omega : p + 1 < ℓ - 1)]
        dsimp only [g]
        rw [dif_pos (by omega), dif_neg (by omega)]
        have hPl : P[t.val]'(by omega) = v := by
          rw [← hPtl, List.getLast_eq_getElem]; congr 1; omega
        rw [hPl, hst]
        exact hv
      · by_cases htlast : t.val + 1 = ℓ - 1
        · have hst : (step t).val = 0 := by simp [step, htlast]
          dsimp only [g]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hP0 : P[(step t).val]'(by omega) = u := by
            rw [← hPhd, List.head_eq_getElem_zero]; congr 1
          have heq : rot hℓpos i (t.val + 2) = i := by
            apply Fin.ext; simp [rot, show t.val + 2 = ℓ by omega, Nat.mod_eq_of_lt i.isLt]
          rw [hP0, heq]; exact hu.symm
        · have hst : (step t).val = t.val + 1 := by
            simp [step, Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ - 1)]
          dsimp only [g]
          rw [dif_neg (by omega), dif_neg (by omega), hst]
          exact rot_adj hℓpos c i (t.val + 2)

/-- Elementary cyclic interval expansion on `Fin ℓ`:
if `A, B ⊆ Fin ℓ` are nonempty and `∀ a ∈ A, ∀ t ≤ D, rot a (4 + t) ∉ B`, then `|A| + |B| + D ≤ ℓ`. -/
lemma cyclic_interval_growth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (A B : Finset (Fin ℓ))
    (hA : A.Nonempty) (hB : B.Nonempty) (D : ℕ)
    (hforb : ∀ a ∈ A, ∀ t : ℕ, t ≤ D → rot (by omega) a (4 + t) ∉ B) :
    A.card + B.card + D ≤ ℓ := by
  have hℓpos : 0 < ℓ := by omega
  let S : ℕ → Finset (Fin ℓ) := fun k =>
    (range (k + 1)).biUnion (fun t => A.image (fun a => rot hℓpos a (4 + t)))
  have hSdisj : ∀ k ≤ D, Disjoint (S k) B := by
    intro k hk
    rw [Finset.disjoint_left]
    intro x hx hxB
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxt
    exact hforb a ha t (by have := mem_range.mp ht; omega) hxB
  have hS0 : (S 0).card = A.card := by
    have heq : S 0 = A.image (fun a => rot hℓpos a 4) := by
      ext x; simp [S]
    rw [heq, card_image_of_injective]
    intro a b hab
    have hv := congrArg Fin.val hab; dsimp only [rot] at hv
    have ha := a.isLt; have hb := b.isLt
    have hmod : (a.val + 4) % ℓ = (b.val + 4) % ℓ := hv
    have heq' : rot hℓpos ⟨4 % ℓ, Nat.mod_lt _ hℓpos⟩ a.val =
        rot hℓpos ⟨4 % ℓ, Nat.mod_lt _ hℓpos⟩ b.val := by
      apply Fin.ext; dsimp only [rot]; rw [Nat.mod_add_mod, Nat.mod_add_mod]
      simpa [Nat.add_comm] using hmod
    exact Fin.ext (rot_inj hℓpos ⟨4 % ℓ, Nat.mod_lt _ hℓpos⟩ ha hb heq')
  have hgrow : ∀ k, k ≤ D → A.card + k ≤ (S k).card := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hsub : S k ⊆ S (k + 1) := by
        intro x hx
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨t, mem_range.mpr (by have := mem_range.mp ht; omega), hxt⟩
      have hne : (S k).Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨rot hℓpos a 4, mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), mem_image_of_mem _ ha⟩⟩
      have hnotuniv : S k ≠ univ := by
        intro heq
        obtain ⟨b, hb⟩ := hB
        exact Finset.disjoint_left.mp (hSdisj k (by omega)) (heq ▸ mem_univ b) hb
      -- Find `x ∈ S k` with `step x ∉ S k`!
      have hex : ∃ x ∈ S k, step x ∉ S k := by
        by_contra! hall
        apply hnotuniv
        ext y
        simp only [mem_univ, iff_true]
        obtain ⟨x0, hx0⟩ := hne
        have hrot_mem : ∀ m : ℕ, rot hℓpos x0 m ∈ S k := by
          intro m
          induction m with
          | zero => rw [rot_zero]; exact hx0
          | succ m ihm => rw [← rot_step]; exact hall _ ihm
        have heq_y : rot hℓpos x0 ((y.val + ℓ - x0.val) % ℓ) = y := by
          apply Fin.ext; dsimp only [rot]; rw [Nat.add_mod_mod]
          rw [show x0.val + (y.val + ℓ - x0.val) = y.val + ℓ by have := x0.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        rw [← heq_y]; exact hrot_mem _
      obtain ⟨x, hx, hstx⟩ := hex
      have hst_in : step x ∈ S (k + 1) := by
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hxt
        rw [rot_step]
        refine mem_biUnion.mpr ⟨t + 1, mem_range.mpr (by have := mem_range.mp ht; omega), ?_⟩
        exact mem_image.mpr ⟨a, ha, by rfl⟩
      have hlt : (S k).card < (S (k + 1)).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hstx (heq ▸ hst_in)⟩)
      omega
  have hSD := hgrow D le_rfl
  have hle := card_le_univ (S D ∪ B)
  rw [card_union_of_disjoint (hSdisj D le_rfl), Fintype.card_fin] at hle
  omega

/-- Common-neighbor insertion from a minimum degree-sum edge `uv` in `U`:
gives simple `u, v`-paths in `U` of EVERY length `1 ≤ p ≤ D + 1`. -/
lemma edge_paths_to_D {U : Finset V} {u v : V} {D : ℕ}
    (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v)
    (hmin : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → U.card + D ≤ deg G U a + deg G U b) :
    ∀ p : ℕ, 1 ≤ p → p ≤ D + 1 → HasPathIn G U u v p := by
  intro p hp1
  induction p with
  | zero => omega
  | succ p ih =>
    intro hle
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨[u, v], ⟨by simp [huv.ne], by simp [huv]⟩, ?_, rfl, by simp, rfl, rfl⟩
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · obtain ⟨P, hPp, hPsub, hPlen, hPne, hPhd, hPtl⟩ := ih (by omega) (by omega)
      cases P with
      | nil => contradiction
      | cons a rest =>
        cases rest with
        | nil => simp at hPlen; omega
        | cons w tail =>
          change a = u at hPhd
          subst a
          have huw : G.Adj u w := (List.isChain_cons_cons.mp hPp.2).1
          have hwU : w ∈ U := hPsub w (by simp)
          have hsum := hmin u hu w hwU huw
          let Nu := U.filter (G.Adj u)
          let Nw := U.filter (G.Adj w)
          have hNuw : D ≤ (Nu ∩ Nw).card := by
            have hu1 := card_union_add_card_inter Nu Nw
            have hu2 : (Nu ∪ Nw).card ≤ U.card :=
              card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            change Nu.card + Nw.card ≥ U.card + D at hsum
            omega
          let Pset := (u :: w :: tail).toFinset
          have hPcard : Pset.card = p + 1 := by
            rw [List.toFinset_card_of_nodup hPp.1]; exact hPlen
          have hno_u : u ∉ Nu ∩ Nw := by simp [Nu]
          have hno_w : w ∉ Nu ∩ Nw := by simp [Nw]
          have hsub_ex : (Nu ∩ Nw) ∩ Pset ⊆ (Pset.erase u).erase w := by
            intro z hz
            obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
            refine mem_erase.mpr ⟨fun e => hno_w (e ▸ hz1), mem_erase.mpr ⟨fun e => hno_u (e ▸ hz1), hz2⟩⟩
          have huP : u ∈ Pset := List.mem_toFinset.mpr (by simp)
          have hwP : w ∈ Pset.erase u := mem_erase.mpr ⟨huw.ne.symm, List.mem_toFinset.mpr (by simp)⟩
          have hex_card : ((Nu ∩ Nw) ∩ Pset).card ≤ p - 1 := by
            have h1 := card_le_card hsub_ex
            rw [card_erase_of_mem hwP, card_erase_of_mem huP, hPcard] at h1
            omega
          have hdiff_pos : 0 < ((Nu ∩ Nw) \ Pset).card := by
            have h1 := card_sdiff_add_card_inter (Nu ∩ Nw) Pset
            omega
          obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
          obtain ⟨hzI, hznotP⟩ := mem_sdiff.mp hz
          obtain ⟨hzu, hzw⟩ := mem_inter.mp hzI
          obtain ⟨hzU, hadj_uz⟩ := mem_filter.mp hzu
          obtain ⟨_, hadj_wz⟩ := mem_filter.mp hzw
          have hznotL : z ∉ u :: w :: tail := fun hm => hznotP (List.mem_toFinset.mpr hm)
          have hnd_new : (u :: z :: w :: tail).Nodup := by
            rw [List.nodup_cons]
            refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => hznotL (List.mem_cons_of_mem u hm), hPp.1.of_cons⟩⟩
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hadj_uz.ne rfl
            · exact (List.nodup_cons.mp hPp.1).1 hm'
          have hch_new : (u :: z :: w :: tail).IsChain G.Adj := by
            rw [List.isChain_cons_cons]
            exact ⟨hadj_uz, List.isChain_cons_cons.mpr ⟨hadj_wz.symm, (List.isChain_cons_cons.mp hPp.2).2⟩⟩
          refine ⟨u :: z :: w :: tail, ⟨hnd_new, hch_new⟩, ?_, by simp at hPlen ⊢; omega,
            by simp, rfl, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hu
            · rcases List.mem_cons.mp hx' with rfl | hm
              · exact hzU
              · exact hPsub x (List.mem_cons_of_mem u hm)
          · simpa [List.getLast_cons] using hPtl

/-- **Woodall (1972) / Brandt (1997) Downward Cycle Theorem:**
if `|S|² < 4 * e(G[S])` and `G[S]` contains `C_ℓ` (`ℓ ≥ 4`), then `G[S]` contains `C_{ℓ-1}`. -/
theorem woodall_downward {S : Finset V} (he : S.card * S.card < 4 * edges G S)
    {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hC : HasC G S ℓ) : HasC G S (ℓ - 1) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S ℓ with
  | _ n ih =>
    by_cases hℓ4 : ℓ = 4
    · subst hℓ4; exact mantel_triangle he
    have hℓ5 : 5 ≤ ℓ := by omega
    by_contra hno
    obtain ⟨f, cf⟩ := hC
    let U := S \ verts f
    have hUcard : U.card + ℓ = S.card := by
      have := card_sdiff_add_card_eq_card cf.sub
      rwa [vc cf.inj] at this
    by_cases hU0 : U.card = 0
    · have hSeq : S = verts f := by
        have h1 : (S \ verts f).card = 0 := hU0
        rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h1
        exact Subset.antisymm h1 cf.sub
      rw [hSeq, vc cf.inj] at he
      have := cycle_chord_bound hℓ cf hno
      omega
    -- Check if any vertex `x ∈ U` has `deg G S x ≤ S.card / 2`!
    by_cases hlow : ∃ x ∈ U, deg G S x ≤ S.card / 2
    · obtain ⟨x, hxU, hdx⟩ := hlow
      have hxS : x ∈ S := (mem_sdiff.mp hxU).1
      have hsub_er : verts f ⊆ S.erase x := by
        intro v hv
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hxU).2 (e ▸ hv), cf.sub hv⟩
      have hCer : HasC G (S.erase x) ℓ :=
        ⟨f, cf.inj, fun i => hsub_er (vm f i), cf.adj⟩
      have hcard_er : (S.erase x).card = S.card - 1 := card_erase_of_mem hxS
      have hed_er := erase_edges G hxS
      have he_er : (S.erase x).card * (S.erase x).card < 4 * edges G (S.erase x) := by
        rw [hcard_er]
        rcases Nat.even_or_odd S.card with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hS2 : S.card = 2 * r := by omega
          have hr1 : 1 ≤ r := by omega
          have h1 : (2 * r - 1) * (2 * r - 1) + 4 * r = (2 * r) * (2 * r) + 1 := by
            zify [show 1 ≤ 2 * r by omega]; ring
          have h2 : 4 * edges G S ≥ (2 * r) * (2 * r) + 4 := by
            have : (2 * r) * (2 * r) = 4 * (r * r) := by ring
            rw [hS2] at he; omega
          rw [hS2] at hdx ⊢; omega
        · have hS2 : S.card = 2 * r + 1 := by omega
          have h1 : (2 * r) * (2 * r) + 4 * r + 1 = (2 * r + 1) * (2 * r + 1) := by ring
          have h2 : 4 * edges G S ≥ (2 * r + 1) * (2 * r + 1) + 3 := by
            have : (2 * r + 1) * (2 * r + 1) = 4 * (r * r + r) + 1 := by ring
            rw [hS2] at he; omega
          rw [hS2] at hdx ⊢; rw [Nat.add_sub_cancel]; omega
      have hgot := ih (S.erase x).card (by omega) he_er hℓ hCer rfl
      exact hno (hgot.mono (erase_subset x S))
    -- Otherwise EVERY `x ∈ U` has `S.card / 2 + 1 ≤ deg G S x`!
    push Not at hlow
    have hdegU : ∀ x ∈ U, U.card / 2 + 1 ≤ deg G U x := by
      intro x hx
      have hdx := hlow x hx
      have hdc := ext_deg_le_half hℓ5 cf hno hx
      have hspl : deg G S x = deg G U x + deg G (verts f) x := by
        have hd := deg_union G (disjoint_sdiff : Disjoint (verts f) (S \ verts f)) x
        rw [union_sdiff_of_subset cf.sub] at hd
        change deg G S x = deg G (verts f) x + deg G U x at hd
        omega
      omega
    have hUge3 : 3 ≤ U.card := by
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hU0)
      have h1 := hdegU x hx
      have h2 := deg_le_pred G hx
      omega
    -- Case `U.card ≥ ℓ - 1`: Dirac on `G[U]` + IH on `U`!
    by_cases hbig : ℓ - 1 ≤ U.card
    · let H : SimpleGraph U := G.comap Subtype.val
      have hdegH : ∀ x : U, U.card ≤ 2 * H.degree x := by
        intro x
        have h1 := hdegU x.val x.prop
        have h2 : H.degree x = deg G U x.val := by
          rw [← H.card_neighborFinset_eq_degree, deg]
          refine card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            exact mem_filter.mpr ⟨y.prop, hy⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro w hw
            obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
            exact ⟨⟨w, hwU⟩, by simpa [SimpleGraph.mem_neighborFinset, H] using hadj, rfl⟩
        omega
      have hdirac : cycleGraph U.card ⊑ H :=
        C11Stability.FLS.dirac_cycle H (by omega) (Fintype.card_coe U) hdegH
      -- Convert `cycleGraph U.card ⊑ H` to `HasC G U U.card`!
      have hCU : HasC G U U.card := by
        obtain ⟨m, hm⟩ : ∃ m, U.card = m + 2 := ⟨U.card - 2, by omega⟩
        obtain ⟨φ⟩ := hdirac
        refine ⟨fun i => (φ i).val, Subtype.val_injective.comp φ.injective,
          fun i => (φ i).prop, fun i => ?_⟩
        apply φ.toHom.map_rel
        have hst : step i = ⟨(i.val + 1) % U.card, Nat.mod_lt _ (by omega)⟩ := rfl
        have : ∀ (k : ℕ) (hk : 2 ≤ k) (j : Fin k), (cycleGraph k).Adj j (step j) := by
          intro k hk j
          obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
          rw [step_eq_add_one (by omega) j, cycleGraph_adj]
          right; simp
        exact this U.card (by omega) i
      -- `U.card² < 4 * edges G U`
      have heU : U.card * U.card < 4 * edges G U := by
        have hsum : ∑ x ∈ U, (U.card / 2 + 1) ≤ ∑ x ∈ U, deg G U x := sum_le_sum hdegU
        rw [sum_deg_eq_two_edges G U, sum_const, smul_eq_mul] at hsum
        have : U.card < 2 * (U.card / 2 + 1) := by omega
        nlinarith
      -- Step down from `U.card` to `ℓ - 1` using `ih` on `U`!
      have hstep_down : ∀ d : ℕ, ℓ - 1 ≤ U.card - d → HasC G U (U.card - d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hCU
        | succ d ihd =>
          intro hge
          have hprev := ihd (by omega)
          have hgot := ih U.card (by omega) heU (by omega : 4 ≤ U.card - d) hprev rfl
          simpa [Nat.sub_sub] using hgot
      have hgot := hstep_down (U.card - (ℓ - 1)) (by omega)
      have heq : U.card - (U.card - (ℓ - 1)) = ℓ - 1 := by omega
      rw [heq] at hgot
      exact hno (hgot.mono sdiff_subset)
    -- Final case: `3 ≤ U.card ≤ ℓ - 2`!
    -- Pick an edge `(u, v)` in `U` minimizing `deg G U u + deg G U v`!
    let EU := (U ×ˢ U).filter (fun p => G.Adj p.1 p.2)
    have hEU_ne : EU.Nonempty := by
      have hpos : 0 < EU.card := by
        change 0 < orderedEdgesIn G U
        rw [← double G U]
        have hsum : ∑ x ∈ U, (U.card / 2 + 1) ≤ ∑ x ∈ U, deg G U x := sum_le_sum hdegU
        rw [sum_deg_eq_two_edges G U, sum_const, smul_eq_mul] at hsum
        have hpos1 : 1 ≤ U.card / 2 + 1 := by omega
        nlinarith
      exact card_pos.mp hpos
    obtain ⟨⟨u, v⟩, huv_mem, hmin_raw⟩ := EU.exists_min_image (fun p => deg G U p.1 + deg G U p.2) hEU_ne
    obtain ⟨huv_prod, huv_adj⟩ := mem_filter.mp huv_mem
    obtain ⟨huU, hvU⟩ := mem_product.mp huv_prod
    dsimp only at huU hvU huv_adj
    have hdu := hdegU u huU
    have hdv := hdegU v hvU
    let D := deg G U u + deg G U v - U.card
    have hD1 : 1 ≤ D := by omega
    have hD_hi : D + 1 ≤ U.card - 1 := by
      have := deg_le_pred G huU
      have := deg_le_pred G hvU
      omega
    have hmin : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → U.card + D ≤ deg G U a + deg G U b := by
      intro a ha b hb hab
      have hle := hmin_raw (a, b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩)
      dsimp only at hle; omega
    -- Paths of all lengths `1 .. D + 1` in `U`!
    have hpaths := edge_paths_to_D huU hvU huv_adj hmin
    -- Apply `cyclic_interval_growth` to `A = N_C(u)` and `B = N_C(v)`!
    let A := (univ : Finset (Fin ℓ)).filter (fun i => G.Adj u (f i))
    let B := (univ : Finset (Fin ℓ)).filter (fun i => G.Adj v (f i))
    have hAcard : A.card = deg G (verts f) u := by rw [verts, deg_image G f cf.inj]
    have hBcard : B.card = deg G (verts f) v := by rw [verts, deg_image G f cf.inj]
    have hdu_spl : deg G S u = deg G U u + deg G (verts f) u := by
      have hd := deg_union G (disjoint_sdiff : Disjoint (verts f) (S \ verts f)) u
      rw [union_sdiff_of_subset cf.sub] at hd
      change deg G S u = deg G (verts f) u + deg G U u at hd; omega
    have hdv_spl : deg G S v = deg G U v + deg G (verts f) v := by
      have hd := deg_union G (disjoint_sdiff : Disjoint (verts f) (S \ verts f)) v
      rw [union_sdiff_of_subset cf.sub] at hd
      change deg G S v = deg G (verts f) v + deg G U v at hd; omega
    have hAne : A.Nonempty := by
      rw [← card_pos, hAcard]
      have := hlow u huU; have := deg_le_pred G huU; omega
    have hBne : B.Nonempty := by
      rw [← card_pos, hBcard]
      have := hlow v hvU; have := deg_le_pred G hvU; omega
    have hforb : ∀ a ∈ A, ∀ t : ℕ, t ≤ D → rot (by omega) a (4 + t) ∉ B := by
      intro a ha t ht hmemB
      have hpa := hpaths (t + 1) (by omega) (by omega)
      have heq : 4 + t = (t + 1) + 3 := by omega
      rw [heq] at hmemB
      exact ext_path_forbids hℓ5 cf hno (by omega) (by omega) hpa a
        ⟨(mem_filter.mp ha).2, (mem_filter.mp hmemB).2⟩
    have hgrow := cyclic_interval_growth (by omega : 1 ≤ ℓ) A B hAne hBne D hforb
    rw [hAcard, hBcard] at hgrow
    have hlow_u := hlow u huU
    have hlow_v := hlow v hvU
    omega

/-- **Füredi–Gunderson (2015) Extremal Number of Odd Cycles:**
for every `k ≥ 2`, any `C_{2k+1}`-free graph on `S` satisfies `edges G S ≤ fg k S.card`. -/
theorem furedi_gunderson_odd {k : ℕ} (hk : 2 ≤ k) {S : Finset V}
    (hno : ¬ HasC G S (2 * k + 1)) :
    edges G S ≤ fg k S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← hn]
    by_cases hsmall : S.card ≤ 2 * k
    · have hcb := complete_bound G S
      have hfg : fg k S.card = S.card * (S.card - 1) / 2 := by unfold fg; simp [hsmall]
      rw [hfg]
      omega
    · by_cases h2c : TwoOn G S
      · by_contra! hgt
        have hturan := fg_ge_turan (k := k) (n := S.card) hk
        have hsq : S.card * S.card < 4 * edges G S := by omega
        -- By Kopylov, since `edges G S > fg k S.card`, `G[S]` has a cycle of length `m ≥ 2k + 1`!
        let H : SimpleGraph S := G.comap Subtype.val
        have hnotShort : ¬ Kopylov.ShortR H (2 * k + 1) := by
          intro hs
          have hkop := Kopylov.kopylov_2conn_le_fg hk (by rw [Fintype.card_coe]; omega) h2c hs
          rw [on_all, Fintype.card_coe, ← on_image G Subtype.val Subtype.val_injective, image_val] at hkop
          omega
        unfold Kopylov.ShortR at hnotShort
        push Not at hnotShort
        obtain ⟨m, hm, f, fi, fa, _⟩ := hnotShort
        have hCm : HasC G S m := ⟨Subtype.val ∘ f, Subtype.val_injective.comp fi,
          fun i => (f i).prop, fa⟩
        -- Step down via `woodall_downward` from `m` to `2 * k + 1`!
        have hdown : ∀ d : ℕ, 2 * k + 1 ≤ m - d → HasC G S (m - d) := by
          intro d
          induction d with
          | zero => intro _; simpa using hCm
          | succ d ihd =>
            intro hge
            have hprev := ihd (by omega)
            have hgot := woodall_downward hsq (by omega : 4 ≤ m - d) hprev
            simpa [Nat.sub_sub] using hgot
        have hgot := hdown (m - (2 * k + 1)) (by omega)
        have heq : m - (m - (2 * k + 1)) = 2 * k + 1 := by omega
        rw [heq] at hgot
        exact hno hgot
      · obtain ⟨A, hAS, B, hBS, hA2, hB2, hAlt, hBlt, hsum, hedges⟩ := separate (by omega) h2c
        have hA := ih A.card (by omega) (fun hc => hno (hc.mono hAS)) rfl
        have hB := ih B.card (by omega) (fun hc => hno (hc.mono hBS)) rfl
        have hsup := fg_superadd hk hA2 hB2
        rw [hsum] at hsup
        omega

end WoodallHelpers

#print axioms mantel_triangle
#print axioms woodall_downward
#print axioms furedi_gunderson_odd
end OddTail556
