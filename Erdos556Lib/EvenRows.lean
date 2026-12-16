module

public import Erdos556Lib.EvenInduction

@[expose] public section

/-! Incidence counting for local skeletons. The selected vertices E and rim F
are disjoint. The contact tests need no hypothesis on the size of the
remaining set, and several selected vertices may have the same mask. -/

open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

structure Cut where
  size : ℕ
  inside : ℕ
  c : ℕ
  z : ℕ
  cost : ℕ
  deriving DecidableEq

structure Row where
  h : ℕ
  count : ℕ
  a : ℕ
  r : ℕ
  extra : Option (ℕ × ℕ)
  tests : List Cut
  deriving DecidableEq

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S F E R : Finset V} {k M D m n : ℕ} {v : ℕ → ℕ} {b : Row}

/-- A test set and two upper bounds on its incidences. -/
def Represents (G : SimpleGraph V) [DecidableRel G.Adj] (S F E : Finset V) (t : Cut) : Prop :=
  ∃ R ⊆ F ∪ E, R.card = t.size ∧ crossEdges G R (F ∪ E) ≤ t.inside ∧
    ∀ x ∈ S \ (F ∪ E), t.c * deg G F x + t.z * deg G R x ≤ t.cost

structure Fits (G : SimpleGraph V) [DecidableRel G.Adj] (S F E : Finset V) (b : Row) : Prop where
  sub : F ∪ E ⊆ S
  disjoint : Disjoint F E
  count : E.card = b.count
  cycle : edges G F ≤ F.card + b.h
  selected : crossEdges G E F ≤ b.a
  other : ∀ x ∈ S \ (F ∪ E), deg G F x ≤ b.r
  extra : ∀ p, b.extra = some p → edges G E ≤ p.1 ∧
    ∀ x ∈ S \ (F ∪ E), deg G (F ∪ E) x ≤ p.2
  tests : ∀ t ∈ b.tests, Represents G S F E t

def failCut (M D t base : ℕ) (p : Cut) : Bool :=
  decide (p.c * base + p.z * p.inside + t * p.cost < p.c * M + p.z * (D * p.size))

def failRow (v : ℕ → ℕ) (n m M D : ℕ) (b : Row) : Bool :=
  let u := n-m
  let t := u-b.count
  let base := v u + (m+b.h) + b.a
  decide (u < b.count) || decide (base + t*b.r < M) ||
    decide (2*(m+b.h) + b.a + t*b.r < D*m) ||
    (match b.extra with
     | none => false
     | some p => decide (v t + (m+b.h) + b.a + p.1 + t*p.2 < M)) ||
    b.tests.any (failCut M D t base)

theorem low_incidence (tr : Trial G S k v M D) (rs : R ⊆ S) :
    D * R.card ≤ crossEdges G R S := by
  rw [crossEdges_eq_sum_deg, Nat.mul_comm]
  simpa using (sum_le_sum (fun x hx => tr.degree x (rs hx)) :
    ∑ _x ∈ R, D ≤ ∑ x ∈ R, deg G S x)

theorem cut_contacts {c z y : ℕ} {U : Finset V}
    (h : ∀ x ∈ U, c * deg G F x + z * deg G R x ≤ y) :
    c * crossEdges G U F + z * crossEdges G U R ≤ U.card * y := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, mul_sum, mul_sum, ← sum_add_distrib]
  simpa using (sum_le_sum h :
    ∑ x ∈ U, (c * deg G F x + z * deg G R x) ≤ ∑ _ ∈ U, y)

theorem failRow_sound (tr : Trial G S k v M D) (fit : Fits G S F E b)
    (pos : 0 < F.card) (ok : failRow v S.card F.card M D b = true) : False := by
  let Q := F ∪ E
  let W := S \ Q
  let u := S.card - F.card
  let t := u - b.count
  let base := v u + (F.card + b.h) + b.a
  have fs : F ⊆ S := subset_trans subset_union_left fit.sub
  have fsle := card_le_card fs
  have szQ : Q.card = F.card + b.count := by
    rw [show Q = F ∪ E from rfl,card_union_of_disjoint fit.disjoint,fit.count]
  have szW : W.card = t := by
    rw [show W = S \ Q from rfl, card_sdiff_of_subset fit.sub, szQ, Nat.sub_add_eq]
  have szU : (S \ F).card = u := card_sdiff_of_subset fs
  have le : b.count ≤ u := by
    have : Q.card ≤ S.card := card_le_card fit.sub
    unfold u
    omega
  have prev := tr.prev _ sdiff_subset (show (S \ F).card < S.card by
    rw [szU]; unfold u; omega)
  rw [szU] at prev
  have join : S \ F = E ∪ W := by
    ext x
    simp only [W,Q,mem_sdiff,mem_union]
    have es : E ⊆ S := subset_trans subset_union_right fit.sub
    exact ⟨fun h => or_iff_not_imp_left.mpr fun he => ⟨h.1, not_or.mpr ⟨h.2,he⟩⟩,
      fun h => h.elim (fun he => ⟨es he,fun hf => disjoint_left.mp fit.disjoint hf he⟩)
        (fun hw => ⟨hw.1,fun hf => hw.2 (.inl hf)⟩)⟩
  have ew : Disjoint E W := disjoint_left.mpr fun _ he hw =>
    (mem_sdiff.mp hw).2 (mem_union_right F he)
  have xe : crossEdges G (S \ F) F = crossEdges G E F + crossEdges G W F := by
    rw [join, crossEdges_union_left G ew]
  have agg : M ≤ base + crossEdges G W F := by
    have := split_sub G fs
    unfold base
    have := fit.cycle
    have := fit.selected
    have := tr.large
    omega
  have rem : crossEdges G W F ≤ t * b.r := by
    rw [← szW]
    exact cut_bound G fit.other
  have inc : D * F.card ≤ 2*(F.card+b.h) + b.a + t*b.r := by
    have h := low_incidence tr fs
    have hs := crossEdges_union_right G (S := F) (disjoint_sdiff : Disjoint F (S \ F))
    rw [union_sdiff_of_subset fs, crossEdges_comm G F (S \ F)] at hs
    have he : 2 * edges G F = crossEdges G F F := double G F
    have := fit.cycle
    have := fit.selected
    omega
  simp only [failRow, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  rcases ok with (((a|a)|a)|a)|⟨p,hp,bad⟩
  · exact le.not_gt a
  · exact a.not_ge (agg.trans (Nat.add_le_add_left rem _))
  · exact a.not_ge inc
  · cases eq : b.extra with
    | none => simp [eq] at a
    | some p =>
      simp only [eq,decide_eq_true_eq] at a
      obtain ⟨hed,hmax⟩ := fit.extra p eq
      have he := tr.prev W sdiff_subset (by rw [szW]; unfold t u; omega)
      rw [szW] at he
      have hc : crossEdges G W Q ≤ t * p.2 := by
        rw [← szW]
        exact cut_bound G hmax
      have hs : edges G Q = edges G F + edges G E + crossEdges G E F := by
        rw [show Q = F ∪ E from rfl,split_edges G fit.disjoint,crossEdges_comm]
      have hh : edges G S = edges G Q + edges G W + crossEdges G W Q := split_sub G fit.sub
      change v t + (F.card+b.h) + b.a + p.1 + t*p.2 < M at a
      have := fit.cycle
      have := fit.selected
      have := tr.large
      omega
  · obtain ⟨R,rs,sz,hi,wt⟩ := fit.tests p hp
    have hx : D * p.size ≤ p.inside + crossEdges G W R := by
      have h := low_incidence tr (subset_trans rs fit.sub)
      have hs := crossEdges_union_right G (S := R) (disjoint_sdiff : Disjoint Q W)
      rw [show Q ∪ W = S from union_sdiff_of_subset fit.sub, crossEdges_comm G R W] at hs
      rw [hs,sz] at h
      exact h.trans (Nat.add_le_add_right hi _)
    have ht : p.c * crossEdges G W F + p.z * crossEdges G W R ≤ t*p.cost := by
      rw [← szW]
      exact cut_contacts wt
    have hc := Nat.mul_le_mul_left p.c agg
    have hz := Nat.mul_le_mul_left p.z hx
    rw [Nat.mul_add] at hc hz
    have bad' : p.c * base + p.z * p.inside + t*p.cost < p.c * M + p.z * (D*p.size) :=
      of_decide_eq_true bad
    omega

end Even556.Small
