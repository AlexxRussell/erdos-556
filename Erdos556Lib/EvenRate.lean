module

public import Erdos556Lib.EvenRateDefs

@[expose] public section

/-! Lemma 10. We count excess contacts above one, charging only exterior
vertices with at least two contacts. All comparisons use natural numbers. -/
namespace Even556
open Finset

private def charge (D w : ℕ) : ℕ := if 2 ≤ w then w * (D - w) else 0

private lemma excess_rate {D w c : ℕ} (hw : w ≤ c) :
    (w - 1) * (c * (D - c)) ≤ charge D w * (c - 1) := by
  by_cases h : 2 ≤ w
  · have h₁ : (w - 1) * c ≤ w * (c - 1) := by
      have hc : 1 ≤ c := by omega
      have hw₀ : 1 ≤ w := by omega
      zify [hc, hw₀]
      nlinarith
    rw [charge, if_pos h, ← mul_assoc]
    exact (Nat.mul_le_mul h₁ (Nat.sub_le_sub_left hw D)).trans_eq (by ring)
  · rw [show w - 1 = 0 by omega, zero_mul]
    exact Nat.zero_le _

/-- Extra charge, measured in units with denominator `c * (D-c)`. -/
private def correction (D c w : ℕ) := (w - c) * (D - c + w * (c - 1))

private lemma correction_eq {D c w : ℕ} (hc : 1 ≤ c) (h : c ≤ w) (hD : w ≤ D) :
    (w - 1) * (c * (D - c)) = w * (D - w) * (c - 1) + correction D c w := by
  have hw : 1 ≤ w := hc.trans h
  have hD' : c ≤ D := h.trans hD
  unfold correction
  zify [hc, hw, h, hD, hD']
  ring

private lemma correction_mono {D c w b : ℕ} (h : w ≤ b) :
    correction D c w ≤ correction D c b := by
  exact Nat.mul_le_mul (Nat.sub_le_sub_right h c)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private lemma packed_rate {U : Finset V} {w : V → ℕ} {D c b P p : ℕ}
    (hbudget : (∑ x ∈ U, charge D (w x)) ≤ P)
    (hb : ∀ x ∈ U, w x ≤ b)
    (hc : 2 ≤ c) (hcb : c < b) (hD : b < D)
    (hpack : (U.filter (fun x => c < w x)).card ≤ p) :
    (∑ x ∈ U, (w x - 1)) * (c * (D - c)) + p * (b * (D - b)) * (c - 1) ≤
      p * (b - 1) * (c * (D - c)) + P * (c - 1) := by
  let δ := correction D c b
  have aux : ∀ x ∈ U, (w x - 1) * (c * (D - c)) ≤
      charge D (w x) * (c - 1) + if c < w x then δ else 0 := by
    intro x hx
    by_cases h : c < w x
    · have h' : 2 ≤ w x := hc.trans h.le
      rw [if_pos h, charge, if_pos h',
        correction_eq (by omega : 1 ≤ c) h.le ((hb x hx).trans hD.le)]
      exact Nat.add_le_add_left (correction_mono (hb x hx)) _
    · rw [if_neg h, add_zero]
      exact excess_rate (le_of_not_gt h)
  have H := sum_le_sum aux
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, smul_eq_mul] at H
  have h1 := H.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hbudget)
    (Nat.mul_le_mul_right δ hpack))
  have h2 := congrArg (fun x => p * x) (correction_eq (by omega : 1 ≤ c) hcb.le hD.le)
  change p * _ = p * (_ + δ) at h2
  rw [mul_assoc p (b - 1), h2, mul_add p, ← mul_assoc p (b * (D - b))]
  omega

/-- Count disjoint neighbourhoods among the large masks, reserving at least
`D - w x` vertices for the maximum. -/
private lemma pack_card {U : Finset V} {w : V → ℕ} {N : V → Finset V} {x : V}
    {D b c : ℕ} (hx : x ∈ U) (hc : c < b) (hb : b ≤ w x)
    (hrest : ∀ y ∈ U.erase x, w y ≤ b) (hD : b < D)
    (hsub : ∀ z ∈ U, N z ⊆ U)
    (hdeg : ∀ z ∈ U, D - w z ≤ (N z).card)
    (hdisj : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → c < w y → c < w z → Disjoint (N y) (N z)) :
    ((U.erase x).filter (fun z => c < w z)).card ≤
      (U.card - (D - w x)) / (D - b) := by
  let A := (U.erase x).filter (fun z => c < w z)
  have has : ∀ z ∈ insert x A, z ∈ U ∧ c < w z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hx, hc.trans_le hb⟩
    · obtain ⟨hz', hz''⟩ := mem_filter.mp hz
      exact ⟨(mem_erase.mp hz').2, hz''⟩
  have hbi : (insert x A).biUnion N ⊆ U :=
    biUnion_subset.mpr fun z hz => hsub _ (has z hz).1
  have hdis : (↑(insert x A) : Set V).PairwiseDisjoint N := by
    intro y hy z hz hyz
    exact hdisj _ (has y hy).1 _ (has z hz).1 hyz (has y hy).2 (has z hz).2
  have h1 := card_le_card hbi
  have hn : x ∉ A := by simp [A]
  rw [card_biUnion hdis, sum_insert hn] at h1
  have h2 : (∑ _ ∈ A, (D - b)) ≤ ∑ z ∈ A, (N z).card := by
    refine sum_le_sum fun z hz => ?_
    have hz' := (mem_filter.mp hz).1
    exact (Nat.sub_le_sub_left (hrest _ hz') D).trans (hdeg _ (mem_erase.mp hz').2)
  rw [sum_const, smul_eq_mul] at h2
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hD)).mpr
  exact Nat.le_sub_of_add_le' ((Nat.add_le_add (hdeg x hx) h2).trans h1)

omit [DecidableEq V] in
private lemma rate_combine {A : Finset V} {w : V → ℕ} {L u D M F a b loss : ℕ}
    (h4 : 4 ≤ L) (hA : A.card = u - 1) (hD : b < D)
    (hb : ∀ x ∈ A, w x ≤ b)
    (hbudget : (∑ x ∈ A, charge D (w x)) ≤ u * L - a * (D - a))
    (hM : M + loss ≤ F + a + (u - 1) + ∑ x ∈ A, (w x - 1))
    (hpack : packThreshold L - 1 < b →
      (A.filter (fun x => packThreshold L - 1 < w x)).card ≤ (u - (D - a)) / (D - b)) :
    rateOK L u D M F a b loss := by
  let c := packThreshold L - 1
  refine ⟨?_, ?_, fun hcb => ?_⟩
  · have hmax : (∑ x ∈ A, (w x - 1)) ≤ ∑ _ ∈ A, (b - 1) :=
      sum_le_sum fun x hx => Nat.sub_le_sub_right (hb x hx) 1
    rw [sum_const, smul_eq_mul, hA] at hmax
    exact hM.trans (Nat.add_le_add_left hmax _)
  · have h := sum_le_sum (fun x hx => excess_rate (D := D) (hb x hx))
    rw [← sum_mul, ← sum_mul] at h
    have h' := Nat.mul_le_mul_right (b * (D - b)) hM
    rw [add_mul (F + a + (u - 1))] at h'
    exact h'.trans (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ hbudget)) _)
  · have hc : 2 ≤ c := by unfold c packThreshold; split_ifs <;> omega
    have h := packed_rate hbudget hb hc hcb hD (hpack hcb)
    have h' := Nat.mul_le_mul_right (c * (D - c)) hM
    rw [add_mul (F + a + (u - 1))] at h'
    rw [add_mul (F + a + (u - 1))]
    dsimp only [c] at h h'
    omega

omit [DecidableEq V] in
private lemma sum_le_excess (U : Finset V) (w : V → ℕ) :
    ∑ x ∈ U, w x ≤ U.card + ∑ x ∈ U, (w x - 1) := by
  have h : ∀ x ∈ U, w x ≤ 1 + (w x - 1) := by intros; omega
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using sum_le_sum h

/-- Reduce arbitrary exterior weights to the largest two. The contact budget
`hM` has already credited the exterior edges and all possible internal pairs.
The obstruction `hloss` applies to distinct vertices, allowing equal masks. -/
theorem rate_cases {U : Finset V} {w : V → ℕ} {N : V → Finset V}
    {L D M F q : ℕ} (hL : Even L) (h4 : 4 ≤ L) (hD : L / 2 < D)
    (hM : M + q ≤ F + ∑ x ∈ U, w x)
    (hw : ∀ x ∈ U, w x ≤ L)
    (hsub : ∀ x ∈ U, N x ⊆ U.erase x)
    (hdeg : ∀ x ∈ U, D - w x ≤ (N x).card)
    (hheavy : (∑ x ∈ U with 2 ≤ w x, w x * (D - w x)) ≤ U.card * L)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → w x + w y ≤ L + 1)
    (hpack : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → packThreshold L ≤ w x →
      packThreshold L ≤ w y → Disjoint (N x) (N y))
    (hloss : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → w y ≤ w x → 2 ≤ w y →
      ∃ i, 2 ≤ i ∧ i ≤ L / 2 ∧ lossAt L (w x) (w y) i ≤ q) :
    rateResult L U.card D M F := by
  by_cases hn : U.Nonempty
  · obtain ⟨x,hx,hxmax⟩ := U.exists_max_image w hn
    have hLx := hw x hx
    have hx' := sum_erase_add U w hx
    have hA := card_erase_of_mem hx
    by_cases hl : ∀ y ∈ U.erase x, w y ≤ 1
    · left
      have h := sum_le_sum hl
      rw [sum_const, smul_eq_mul, mul_one] at h
      omega
    · push Not at hl
      obtain ⟨z,hz,hz'⟩ := hl
      obtain ⟨y,hy,hymax⟩ := (U.erase x).exists_max_image w ⟨z,hz⟩
      have hy₂ : 2 ≤ w y := hz'.trans_le (hymax _ hz)
      obtain ⟨hyx,hyU⟩ := mem_erase.mp hy
      have hxy := hxmax y hyU
      have hxy' := hpair _ hx _ hyU hyx.symm
      have hbound : w y ≤ min (w x) (min (L / 2) (L + 1 - w x)) := by
        obtain ⟨_,h⟩ := hL
        omega
      have hDy : w y < D := by omega
      have hx₂ : 2 ≤ w x := hy₂.trans hxy
      have hneigh := (hdeg _ hx).trans (card_le_card (hsub _ hx))
      have hpos := card_pos.mpr hn
      have hd : D - w x < U.card := by omega
      rw [sum_filter] at hheavy
      change (∑ z ∈ U, charge D (w z)) ≤ U.card * L at hheavy
      rw [← sum_erase_add _ _ hx, show charge D (w x) = w x * (D - w x) by
        simp [charge, hx₂]] at hheavy
      obtain ⟨i,hi₂,hi,hl⟩ := hloss _ hx _ hyU hyx.symm hxy hy₂
      right
      refine ⟨w x, w y, hx₂, hLx, hy₂, hbound, hd, by omega, i, hi₂, hi, ?_⟩
      refine rate_combine (w := w) h4 hA hDy hymax (by omega) ?_ ?_
      · have hs := sum_le_excess (U.erase x) w
        omega
      · intro hcb
        refine pack_card (N := N) hx hcb hxy hymax hDy
          (fun z hz => (hsub _ hz).trans (erase_subset _ _)) hdeg ?_
        intro u hu v hv huv hu' hv'
        exact hpack _ hu _ hv huv (by omega) (by omega)
  · left
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hM
    omega

/-- Apply the numerical tests to a concrete cycle. `F` is the inductive edge
bound on its exterior. Only the four cycle-specific estimates remain as inputs. -/
theorem rate_graph {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {L D M F : ℕ} {f : Fin L → V}
    (hf : Cyc G S f) (hL : Even L) (h4 : 4 ≤ L) (hD : L / 2 < D)
    (hM : M ≤ edges G S) (hdeg : ∀ x ∈ S, D ≤ deg G S x)
    (hF : edges G (S \ verts f) ≤ F)
    (hheavy : (∑ x ∈ S \ verts f with 2 ≤ deg G (verts f) x,
      deg G (verts f) x * (D - deg G (verts f) x)) ≤ (S \ verts f).card * L)
    (hpair : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      deg G (verts f) x + deg G (verts f) y ≤ L + 1)
    (hpack : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      packThreshold L ≤ deg G (verts f) x → packThreshold L ≤ deg G (verts f) y →
      Disjoint ((S \ verts f).filter (G.Adj x)) ((S \ verts f).filter (G.Adj y)))
    (hloss : ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      deg G (verts f) y ≤ deg G (verts f) x → 2 ≤ deg G (verts f) y →
      ∃ i, 2 ≤ i ∧ i ≤ L / 2 ∧
        lossAt L (deg G (verts f) x) (deg G (verts f) y) i ≤ L.choose 2 - edges G (verts f)) :
    rateResult L (S \ verts f).card D M (F + L.choose 2) := by
  refine rate_cases (w := deg G (verts f)) (N := fun x => (S \ verts f).filter (G.Adj x))
    hL h4 hD ?_ ?_ ?_ ?_ hheavy hpair hpack hloss
  · have hb := complete_bound G (verts f)
    rw [vc hf.inj] at hb
    have he : edges G (verts f) ≤ L.choose 2 := by rw [Nat.choose_two_right]; omega
    have hsplit := split_sub G hf.sub
    rw [crossEdges_eq_sum_deg] at hsplit
    unfold deg
    omega
  · intro x _
    exact (deg_le G _ _).trans_eq (vc hf.inj)
  · intro x _ y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
  · intro x hx
    have hu := deg_union G (disjoint_sdiff : Disjoint (verts f) (S \ verts f)) x
    rw [union_sdiff_of_subset hf.sub] at hu
    have hd := hdeg x (mem_sdiff.mp hx).1
    change D - deg G (verts f) x ≤ deg G (S \ verts f) x
    omega

end Even556
