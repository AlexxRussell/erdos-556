module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! The degree-square obstruction for a graph with no `L+2` cycle. -/
open Finset
namespace Even556

abbrev LongPathBound (V : Type) [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (l : ℕ),
    l * S.card < 2 * edges G S →
      ∃ P : List V, IsSimplePath G P ∧ (∀ x ∈ P, x ∈ S) ∧ l + 1 < P.length

namespace RateSquare
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {L : ℕ} {x : V}

private lemma close_segment {P : List V} (hp : IsSimplePath G P)
    (hsub : ∀ y ∈ P, y ∈ S.erase x) (hx : x ∈ S) (o : ℕ)
    (ho : o + L < P.length)
    (h₀ : G.Adj x (P[o]'(by omega))) (h₁ : G.Adj x P[o + L]) :
    HasC G S (L + 2) := by
  let f : Fin (L + 2) → V := fun i =>
    if i.val = 0 then x else P[o + (i.val - 1)]'(by omega)
  have hall (i : ℕ) (hi : i < P.length) : P[i] ∈ S.erase x :=
    hsub _ (List.getElem_mem hi)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j he
    unfold f at he
    split at he <;> split at he
    · omega
    · exact ((mem_erase.mp (hall _ _)).1 he.symm).elim
    · exact ((mem_erase.mp (hall _ _)).1 he).elim
    · have := hp.1.getElem_inj_iff.mp he
      omega
  · intro i
    unfold f
    split
    · exact hx
    · exact (mem_erase.mp (hall _ _)).2
  · intro i
    by_cases h : i.val + 1 < L + 2
    · have hs : (step i).val = i.val + 1 := Nat.mod_eq_of_lt h
      by_cases hi : i.val = 0
      · simp only [f,hs,hi]
        simpa using h₀
      · have hh := List.isChain_iff_getElem.mp hp.2 (o + (i.val - 1)) (by omega)
        have he : o + (i.val - 1) + 1 = o + i.val := by omega
        simp only [f,hs,if_neg hi]
        simpa [he] using hh
    · have hs : (step i).val = 0 := by
        change (i.val + 1) % (L + 2) = 0
        rw [show i.val + 1 = L + 2 by omega, Nat.mod_self]
      simp only [f,hs,show i.val = L + 1 by omega]
      simpa using h₁.symm

private def cut (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
private lemma alternate {A : Finset V} {P : List V} (hp : IsSimplePath (cut G A) P)
    (hL : Even L) (hlen : L + 1 < P.length) :
    ∃ o : ℕ, ∃ ho : o + L < P.length, P[o]'(by omega) ∈ A ∧ P[o + L] ∈ A := by
  have step := List.isChain_iff_getElem.mp hp.2
  obtain ⟨o,ho,hstart⟩ : ∃ o : ℕ, ∃ ho : o + L < P.length, P[o]'(by omega) ∈ A := by
    rcases (step 0 (by omega)).2 with h|h
    · exact ⟨0,by omega,h.1⟩
    · exact ⟨1,by omega,h.1⟩
  refine ⟨o,ho,hstart,?_⟩
  have h : ∀ j : ℕ, ∀ hj : o + (j+j) < P.length, P[o + (j+j)] ∈ A := by
    intro j
    induction j with
    | zero => intro; simpa using hstart
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have h₀ := (step (o+(j+j)) (by omega)).2
      have h₁ := (step (o+(j+j)+1) (by omega)).2
      simp only [show o + (j.succ + j.succ) = o+(j+j)+1+1 by omega]
      tauto
  obtain ⟨j,rfl⟩ := hL
  exact h _ ho

variable [DecidableRel G.Adj]

private lemma cut_bound (heg : LongPathBound V) (hL : Even L)
    (hn : ¬ HasC G S (L + 2)) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    2 * crossEdges G A (S.erase x \ A) ≤ L * (S.erase x).card := by
  classical
  let A := S.filter (G.Adj x)
  let B := S.erase x \ A
  have hsub : A ⊆ S.erase x := fun _ h =>
    mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm, (mem_filter.mp h).1⟩
  have hc : crossEdges G A B = crossEdges (cut G A) A B := by
    unfold crossEdges
    congr 1
    ext p
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨fun h => ⟨h, Or.inl ⟨ha,(mem_sdiff.mp hb).2⟩⟩, fun h => h.1⟩
  have hle : crossEdges G A B ≤ edges (cut G A) (S.erase x) := by
    have hs := split_edges (cut G A) (disjoint_sdiff : Disjoint A B)
    rw [show A ∪ B = S.erase x from union_sdiff_of_subset hsub, ← hc] at hs
    omega
  refine le_trans (Nat.mul_le_mul_left 2 hle) ?_
  by_contra! he
  obtain ⟨P,hp,hS,hpL⟩ := heg (cut G A) (S.erase x) L he
  obtain ⟨o,ho,h₀,h₁⟩ := alternate hp hL hpL
  have hp' : IsSimplePath G P := ⟨hp.1, hp.2.imp fun _ _ h => h.1⟩
  exact hn (close_segment hp' hS hx o ho (mem_filter.mp h₀).2 (mem_filter.mp h₁).2)

private lemma inner_bound (heg : LongPathBound V) (h4 : 4 ≤ L)
    (hn : ¬ HasC G S (L + 2)) (hx : x ∈ S) :
    2 * edges G (S.filter (G.Adj x)) ≤ (L - 1) * deg G S x := by
  by_contra! he
  obtain ⟨P,hp,hS,hpL⟩ := heg G (S.filter (G.Adj x)) (L-1) he
  have hsub : ∀ y ∈ P, y ∈ S.erase x := fun y hy =>
    mem_erase.mpr ⟨(mem_filter.mp (hS y hy)).2.ne.symm, (mem_filter.mp (hS y hy)).1⟩
  apply hn
  apply close_segment hp hsub hx 0 (by omega)
  · exact (mem_filter.mp (hS _ (List.getElem_mem _))).2
  · exact (mem_filter.mp (hS _ (List.getElem_mem _))).2

/-- The edge back to `x` contributes one additional incidence at each
neighbour, raising the coefficient of its degree from `L-1` to `L`. -/
private lemma neighbour_sum (heg : LongPathBound V) (hL : Even L) (h4 : 4 ≤ L)
    (hn : ¬ HasC G S (L + 2)) (hx : x ∈ S) :
    (∑ y ∈ S.filter (G.Adj x), deg G S y) ≤ L * deg G S x + (L / 2) * (S.card - 1) := by
  let A := S.filter (G.Adj x)
  let B := S.erase x \ A
  have hsub : A ⊆ S.erase x := fun _ h =>
    mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm, (mem_filter.mp h).1⟩
  have h₀ := inner_bound heg h4 hn hx
  have h₁ : 2 * crossEdges G A B ≤ L * (S.erase x).card := cut_bound heg hL hn hx
  have h₂ := crossEdges_le_card_mul_card G A {x}
  rw [card_singleton, mul_one] at h₂
  have h₃ := crossEdges_union_right G (S := A) (disjoint_sdiff : Disjoint A B)
  rw [show A ∪ B = S.erase x from union_sdiff_of_subset hsub,
    show crossEdges G A A = 2 * edges G A from (double G A).symm] at h₃
  have h₄ := crossEdges_union_right G (S := A)
    (disjoint_singleton_left.mpr (notMem_erase x S))
  rw [singleton_union, insert_erase hx] at h₄
  have he : L * (S.card - 1) = 2 * ((L / 2) * (S.card - 1)) := by
    rw [← mul_assoc, show 2 * (L/2) = L by obtain ⟨_,h⟩ := hL; omega]
  rw [card_erase_of_mem hx, he] at h₁
  have hm := congrArg (fun z => z * A.card) (Nat.sub_add_cancel (by omega : 1 ≤ L))
  rw [add_mul, one_mul] at hm
  change 2 * edges G A ≤ (L - 1) * A.card at h₀
  change (∑ y ∈ A, (S.filter (G.Adj y)).card) ≤ L * A.card + _
  rw [← crossEdges_eq_sum_deg]
  change crossEdges G A (S.erase x) = 2 * edges G A + crossEdges G A B at h₃
  omega

omit [DecidableEq V] in
private lemma degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), deg G S y) =
      ∑ x ∈ S, (deg G S x)^2 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [G.adj_comm _ y, ← sum_filter, sum_const, smul_eq_mul, sq]

end RateSquare

open RateSquare in
theorem rate_square {V : Type} [DecidableEq V] (heg : LongPathBound V)
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {L M : ℕ}
    (hL : Even L) (h4 : 4 ≤ L) (hn : ¬ HasC G S (L + 2))
    (he : M ≤ edges G S) (hm : L * S.card ≤ 2 * M) :
    4*M*M ≤ L*2*M*S.card + (L/2)*(S.card-1)*S.card*S.card := by
  have hd : ∑ x ∈ S, deg G S x = 2 * edges G S :=
    ((double G S).trans (crossEdges_eq_sum_deg G S S)).symm
  have hs := sum_le_sum (fun x hx => neighbour_sum heg hL h4 hn (x := x) hx)
  rw [degree_sum, sum_add_distrib, ← mul_sum, hd, sum_const, smul_eq_mul] at hs
  have hcs := sum_mul_sq_le_sq_mul_sq S (deg G S) (fun _ => 1)
  simp only [mul_one,one_pow,hd,sum_const,smul_eq_mul] at hcs
  have hbound := hcs.trans (Nat.mul_le_mul_right S.card hs)
  have hdiff : L * S.card ≤ 2 * (edges G S + M) := by omega
  zify at hdiff he hbound ⊢
  nlinarith only [hbound,mul_nonneg (sub_nonneg.mpr hdiff) (sub_nonneg.mpr he)]

end Even556
