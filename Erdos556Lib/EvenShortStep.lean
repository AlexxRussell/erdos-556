module

public import Erdos556Lib.EvenWeighted
public import Erdos556Lib.EvenMasks
public import Erdos556Lib.EvenWindows
public import Erdos556Lib.EvenMarks

@[expose] public section

/-! Attachment budgets and the short cycle deletion step. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1200000

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {L D : ℕ} {f : Fin L → V}

/-- A bound on all weighted exterior degrees, with no minimum degree assumption. -/
theorem exterior_budget (c : Cyc G S f) (hL : 2 ≤ L) (hc : ¬ HasC G S (L+2)) :
    (∑ x ∈ S \ verts f, deg G (verts f) x * deg G (S \ verts f) x) ≤
      (S \ verts f).card * (S.card - 1) := by
  let : NeZero L := ⟨by omega⟩
  rw [Nat.mul_comm]
  apply weighted_path
  intro l hp hs
  have h := block_window (L := L) (by omega)
    (fun _ => mask_window c hL hc) l hp hs
  have hsub : l.toFinset ⊆ S \ verts f :=
    fun v hv => hs v (List.mem_toFinset.mp hv)
  have hl := card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.1, card_sdiff_of_subset c.sub, vc c.inj] at hl
  have := c.le
  omega

/-- The stronger budget uses the graph retaining all edges at a heavy vertex.
The subtraction from D is natural subtraction, including when w exceeds D. -/
theorem heavy_budget (c : Cyc G S f) (hL : 2 ≤ L) (he : Even L)
    (hc : ¬ HasC G S (L+2)) (hd : ∀ x ∈ S, D ≤ deg G S x) :
    (∑ x ∈ (S \ verts f).filter (fun x => 2 ≤ deg G (verts f) x),
      deg G (verts f) x * (D - deg G (verts f) x)) ≤ (S \ verts f).card * L := by
  let : NeZero L := ⟨by omega⟩
  let w := deg G (verts f)
  let U := S \ verts f
  have hb := weighted_path (retained G w) U w L
    (retained_window he (fun _ => mask_window c hL hc))
  rw [Nat.mul_comm] at hb
  refine le_trans ?_ hb
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun x => 2 ≤ w x) U))
  refine sum_le_sum fun x hx => Nat.mul_le_mul_left _ ?_
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  rw [retained_deg x hh]
  have d := deg_union G (disjoint_sdiff : Disjoint (verts f) (S \ verts f)) x
  rw [union_sdiff_of_subset c.sub] at d
  have := hd x (mem_sdiff.mp hx).1
  unfold U
  omega

/-- After the largest mask is removed, the excess per vertex has a uniform
rate. The two factors use w ≤ L/2 separately. -/
theorem mask_rate {w : ℕ} (hw : w ≤ L/2) :
    (w-1)*(D-L/2)*L ≤ w*(D-w)*(L-2) := by
  have h1 : (w-1)*L ≤ w*(L-2) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub]
    omega
  calc
    _ = (w-1)*L*(D-L/2) := by ring
    _ ≤ w*(L-2)*(D-w) := Nat.mul_le_mul h1 (by omega)
    _ = _ := by ring

/-- The integer rate estimate is independent of how the budget was obtained. -/
theorem rate_ceiling (U : Finset V) (w : V → ℕ) (hL : 2 ≤ L) (hD : L/2 < D)
    (hw : ∀ x ∈ U, w x ≤ L)
    (hu : ∀ x ∈ U, ∀ y ∈ U, L/2 < w x → L/2 < w y → x = y)
    (hb : (∑ x ∈ U.filter (fun x => 2 ≤ w x), w x * (D - w x)) ≤ U.card * L) :
    (∑ x ∈ U, w x) ≤ U.card + L - 1 + U.card * (L-2) / (D-L/2) := by
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨a,ha,hmax⟩ := U.exists_max_image w hn
  let T := (U.erase a).filter (fun x => 2 ≤ w x)
  have hsmall (x : V) (hx : x ∈ U.erase a) : w x ≤ L/2 := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    by_contra! h
    exact hne (hu x hx a ha h (h.trans_le (hmax x hx)))
  have hcost : (∑ x ∈ T, w x * (D - w x)) ≤ U.card * L :=
    le_trans (sum_le_sum_of_subset (filter_subset_filter _ (erase_subset _ _))) hb
  have hex : (∑ x ∈ T, (w x-1)) ≤ U.card * (L-2) / (D-L/2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D-L/2)).mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    calc
      _ = ∑ x ∈ T, (w x-1)*(D-L/2)*L := by rw [sum_mul, sum_mul]
      _ ≤ ∑ x ∈ T, w x*(D-w x)*(L-2) :=
        sum_le_sum fun x hx => mask_rate (hsmall x (mem_filter.mp hx).1)
      _ = (∑ x ∈ T, w x*(D-w x))*(L-2) := (sum_mul ..).symm
      _ ≤ U.card*L*(L-2) := Nat.mul_le_mul_right _ hcost
      _ = _ := by ring
  have hs : (∑ x ∈ U.erase a, w x) ≤ (U.erase a).card + ∑ x ∈ T, (w x-1) := by
    unfold T
    rw [sum_filter]
    have hsum := sum_le_sum (s := U.erase a) (f := w)
        (g := fun x => 1 + if 2 ≤ w x then w x-1 else 0)
        (fun x _ => by split <;> omega)
    simpa [sum_add_distrib] using hsum
  rw [← sum_erase_add U w ha]
  have := hw a ha
  have := card_erase_add_one ha
  omega

/-- Uniform attachment bound for any cycle with no two-vertex extension. -/
theorem attachment_bound (c : Cyc G S f) (hL : 2 ≤ L) (he : Even L)
    (hc : ¬ HasC G S (L+2)) (hD : L/2 < D) (hd : ∀ x ∈ S, D ≤ deg G S x) :
    crossEdges G (S \ verts f) (verts f) ≤
      S.card - 1 + (S.card-L)*(L-2)/(D-L/2) := by
  let : NeZero L := ⟨by omega⟩
  have hb := rate_ceiling (S \ verts f) (deg G (verts f)) hL hD
    (fun x _ => (deg_le G _ x).trans (vc c.inj).le)
    (fun _ hx _ hy => large_mask_unique c hL he hc hx hy)
    (heavy_budget c hL he hc hd)
  rw [card_sdiff_of_subset c.sub, vc c.inj, Nat.sub_add_cancel c.le] at hb
  rw [crossEdges_eq_sum_deg]
  exact hb

theorem attachment_step (c : Cyc G S f) (hL : 2 ≤ L) (he : Even L)
    (hc : ¬ HasC G S (L+2)) (hD : L/2 < D) (hd : ∀ x ∈ S, D ≤ deg G S x) :
    edges G S ≤ edges G (S \ verts f) + L.choose 2 + (S.card-1) +
      (S.card-L)*(L-2)/(D-L/2) := by
  have h := attachment_bound c hL he hc hD hd
  have ht := complete_bound G (verts f)
  rw [vc c.inj] at ht
  rw [split_sub G c.sub, Nat.choose_two_right]
  omega

/-- Keep the cycle itself and the incidence test at every spacing-L mark
count that fits on the dense path. This form can be used at finite orders. -/
theorem short_step_marked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k D : ℕ)
    (hk : 7 ≤ k) (hn : 2*k ≤ S.card) (hD : k ≤ D) (he : (k-1)*S.card < edges G S)
    (hd : ∀ x ∈ S, D ≤ deg G S x) (hb : S.card + 2*k - 1 < 7*D)
    (hc : ¬ HasC G S (2*k)) :
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧
      (∀ r, Even r → L < r → r ≤ 2*k → ¬ HasC G S r) ∧
      (∀ s, 2 ≤ s → (s-1)*L ≤ 2*k-2 → s*D ≤ S.card + (s-1)*L - 1) ∧
      ∃ f : Fin L → V, Cyc G S f ∧ 2 ≤ (S \ verts f).card ∧
        edges G S ≤ edges G (S \ verts f) + L.choose 2 + (S.card-1) +
          (S.card-L)*(L-2)/(D-L/2) := by
  obtain ⟨l,hp,hs,hl⟩ := dense_path G S k (by omega) he
  obtain ⟨L,hL,hev,hkL,hLk,⟨f,c⟩,hmax⟩ := seven_marks_max G S k D hk hd hb hc l hp hs hl
  refine ⟨L,hL,hev,hkL,hLk,hmax,?_,f,c,?_,?_⟩
  · intro s h2 hfit
    apply marked_path G S s L D h2 (by omega) hd l hp hs (by omega)
    intro j hj hj'
    have hjL : L ≤ j*L := by simpa using Nat.mul_le_mul_right L hj
    have hjL' : j*L ≤ (s-1)*L := Nat.mul_le_mul_right _ (by omega)
    exact hmax _ ((Nat.even_mul.mpr (.inr hev)).add (by decide : Even (2 : ℕ)))
      (by omega) (by omega)
  · rw [card_sdiff_of_subset c.sub, vc c.inj]
    omega
  · have hno := hmax (L+2) (hev.add (by decide)) (by omega) (by omega)
    exact attachment_step c (by omega) hev hno (by omega) hd

/-- Short cycle deletion with a floored allowance for exterior edges. -/
theorem short_step (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k D : ℕ)
    (hk : 7 ≤ k) (hn : 2*k ≤ S.card) (hD : k ≤ D) (he : (k-1)*S.card < edges G S)
    (hd : ∀ x ∈ S, D ≤ deg G S x) (hb : S.card + 2*k - 1 < 7*D)
    (hc : ¬ HasC G S (2*k)) :
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧
      ∃ U ⊆ S, U.card = S.card-L ∧ edges G S ≤ edges G U + L.choose 2 + (S.card-1) +
        (S.card-L)*(L-2)/(D-L/2) := by
  obtain ⟨L,hL,hev,hkL,hLk,_,_,f,c,_,h⟩ := short_step_marked G S k D hk hn hD he hd hb hc
  refine ⟨L,hL,hev,hkL,hLk,S \ verts f,sdiff_subset,?_,h⟩
  rw [card_sdiff_of_subset c.sub, vc c.inj]

end Even556
