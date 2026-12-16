import Mathlib

namespace C11StrongBridge

open SimpleGraph
open scoped Classical

/-- Simple path of `k` edges (`k + 1` distinct vertices) inside `S : Finset V` from `u` to `v`. -/
def HasSimplePathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : Fin (k + 1) → V,
    Function.Injective f ∧
    (∀ i : Fin (k + 1), f i ∈ S) ∧
    f 0 = u ∧
    f ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ i : Fin k, G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- A 2-coloring `(B, G)` of `K_W` (partition of all distinct pairs into `B` and `G`). -/
def IsTwoEdgeColoring {W : Type} (B G : SimpleGraph W) : Prop :=
  (∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v) ∧
  (∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))

/-- `S` is an independent set in `F`. -/
def IsIndep {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v

/-- `S` is a clique in `F`. -/
def IsCliqueSet {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v

/-- All `G`-edges between `P` and `Q` form a star centered at some `s ∈ P ∪ Q`. -/
def CrossEdgesFormStar {V : Type} (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∃ s : V, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s

open Finset

section Paths
variable {V : Type} {R : SimpleGraph V} {S A U : Finset V} {u v : V}

lemma mkCopyCycle11 (f : Fin 11 → V) (hi : Function.Injective f)
    (he : ∀ i : Fin 11, R.Adj (f i) (f (i + 1))) : cycleGraph 11 ⊑ R := by
  refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
  intro a b hab
  rcases cycleGraph_adj.mp hab with h | h
  · rw [sub_eq_iff_eq_add.mp h, add_comm]
    exact (he b).symm
  · rw [sub_eq_iff_eq_add.mp h, add_comm]
    exact he a

lemma cycle11_of_edge_path10 (e : R.Adj u v) (p : HasSimplePathIn R S 10 u v) :
    cycleGraph 11 ⊑ R := by
  obtain ⟨f, hi, _, rfl, rfl, h⟩ := p
  apply mkCopyCycle11 f hi
  intro i
  fin_cases i
  exact h 0
  exact h 1
  exact h 2
  exact h 3
  exact h 4
  exact h 5
  exact h 6
  exact h 7
  exact h 8
  exact h 9
  exact e.symm

lemma pickOutside {T F : Finset V} (h : F.card < T.card) :
    ∃ x ∈ T, x ∉ F := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ F).card by
    have := le_card_sdiff F T
    omega)
  exact ⟨x, mem_sdiff.mp hx⟩

lemma pickOne {T : Finset V} (h : 2 ≤ T.card) (a : V) :
    ∃ b ∈ T, b ≠ a := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a}) (by rw [card_singleton]; omega)
  exact ⟨x,hx, by simpa using hxa⟩

lemma pickTwo {T : Finset V} (h : 3 ≤ T.card) (a b : V) :
    ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a,b}) (by
    have := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at this
    omega)
  exact ⟨x,hx, by simpa using hxa⟩

lemma exists_two_distinct {C D : Finset V} (h : 2 ≤ C.card) (k : 2 ≤ D.card) :
    ∃ a ∈ C, ∃ b ∈ D, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb,hba⟩ := pickOne k a
  exact ⟨a,ha,b,hb,hba.symm⟩

lemma exists_three_distinct {C D E : Finset V}
    (h : 2 ≤ C.card) (k : 3 ≤ D.card) (l : 2 ≤ E.card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, [a,b,c].Nodup := by
  obtain ⟨a,ha,c,hc,hac⟩ := exists_two_distinct h l
  obtain ⟨b,hb,hba,hbc⟩ := pickTwo k a c
  exact ⟨a,ha,b,hb,c,hc,by simp [hac,hba.symm,hbc]⟩

lemma exists_four_distinct {C D E F : Finset V}
    (h : 2 ≤ C.card) (k : 3 ≤ D.card) (l : 3 ≤ E.card) (m : 2 ≤ F.card)
    (r : 4 ≤ (D ∪ E).card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, ∃ d ∈ F, [a,b,c,d].Nodup := by
  obtain ⟨a,ha,d,hd,had⟩ := exists_two_distinct h m
  obtain ⟨b,hb,hba,hbd⟩ := pickTwo k a d
  obtain ⟨c,hc,hca,hcd⟩ := pickTwo l a d
  by_cases hbc : b = c
  · subst c
    obtain ⟨x,hx,hx'⟩ := pickOutside (T := D ∪ E) (F := {a,b,d}) (by
      have := card_insert_le a ({b,d} : Finset V)
      have := card_insert_le b ({d} : Finset V)
      rw [card_singleton] at this
      omega)
    simp at hx'
    rcases mem_union.mp hx with hx | hx
    · exact ⟨a,ha,x,hx,b,hc,d,hd, by simp [had,hba.symm,hbd,Ne.symm hx'.1,hx'.2.1,hx'.2.2]⟩
    · exact ⟨a,ha,b,hb,x,hx,d,hd, by simp [had,hba.symm,hbd,Ne.symm hx'.1,Ne.symm hx'.2.1,hx'.2.2]⟩
  exact ⟨a,ha,b,hb,c,hc,d,hd,by simp [had,hba.symm,hca.symm,hbd,hcd,hbc]⟩


/-- Common neighbors inside the specified anchor. -/
noncomputable def common (R : SimpleGraph V) (A : Finset V) (x y : V) :=
  (A.filter (R.Adj x)) ∩ (A.filter (R.Adj y))

/-- The extra choice of two exclusions allows two paths to be joined even if
their sets of possible intermediate vertices overlap. -/
structure Robust (R : SimpleGraph V) (A U : Finset V) : Prop where
  indep : IsIndep R U
  four : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 4 u v
  six : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 6 u v
  eight : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 8 u v
  avoid : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ f g : V,
    ∃ w ∈ U, w ≠ u ∧ w ≠ v ∧ w ≠ f ∧ w ≠ g ∧
      ∃ a ∈ common R A u w, ∃ b ∈ common R A w v, a ≠ b
  ten : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) 10 u v
end Paths


section Extension
variable {V : Type} {R : SimpleGraph V} {A U Q Y : Finset V} {m d : ℕ}

def AlphaBound (R : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ I : Finset V, IsIndep R I → I.card ≤ m

lemma IsIndep.mono (h : IsIndep R U) (sub : Y ⊆ U) : IsIndep R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma IsCliqueSet.mono (h : IsCliqueSet R U) (sub : Y ⊆ U) : IsCliqueSet R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma indep_union (hu : IsIndep R U) (hy : IsIndep R Y)
    (cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y) : IsIndep R (U ∪ Y) := by
  intro x hx y hy' e
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy' with h | h
  · exact hu x hx y h e
  · exact cross x hx y h e
  · exact cross y h x hx e.symm
  · exact hy x hx y h e

lemma apart {x y : V} (ds : Disjoint U Q) (hx : x ∈ U) (hy : y ∈ Q) : x ≠ y :=
  fun e => disjoint_left.mp ds hx (e.symm ▸ hy)

lemma diff_disjoint (U Y : Finset V) : Disjoint (U \ Y) Y :=
  disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2

end Extension
#print axioms mkCopyCycle11
#print axioms cycle11_of_edge_path10
end C11StrongBridge
