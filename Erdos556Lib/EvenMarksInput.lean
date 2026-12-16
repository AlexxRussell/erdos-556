module

public import Erdos556Lib.EvenNumeric

@[expose] public section

/-! The three short-cycle inputs shared with the large-order proof. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1400000

def MaxCycle : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k D : ℕ), 7 ≤ k → (∀ x ∈ S, D ≤ deg G S x) → S.card + 2*k - 1 < 7*D →
    ¬ HasC G S (2*k) → ∀ l, IsSimplePath G l → (∀ x ∈ l, x ∈ S) → 2*k-1 ≤ l.length →
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧ HasC G S L ∧
      (∀ r, Even r → L < r → r ≤ 2*k → ¬ HasC G S r)

def MarkedPath : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (s b D : ℕ), 2 ≤ s → 0 < b → (∀ x ∈ S, D ≤ deg G S x) →
    ∀ l, IsSimplePath G l → (∀ x ∈ l, x ∈ S) → (s-1)*b < l.length →
    (∀ j : ℕ, 1 ≤ j → j < s → ¬ HasC G S (j*b+2)) →
    s*D ≤ S.card + (s-1)*b - 1

def HeavyBudget : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {L D : ℕ} {f : Fin L → V}, Cyc G S f → 2 ≤ L → Even L → ¬ HasC G S (L+2) →
    (∀ x ∈ S, D ≤ deg G S x) →
    (∑ x ∈ S \ verts f with 2 ≤ deg G (verts f) x,
      deg G (verts f) x * (D - deg G (verts f) x)) ≤ (S \ verts f).card * L

structure ShortInputs : Prop where
  cycle : MaxCycle
  marked : MarkedPath
  heavy : HeavyBudget

variable {k M D L : ℕ} {v : ℕ → ℕ} {test : Test}
  {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

theorem get_marks (marked : MarkedPath) (tr : Trial G S k v M D)
    (l : List V) (path : IsSimplePath G l) (sub : ∀ x ∈ l, x ∈ S) (len : 2*k-1 ≤ l.length)
    (lo : 4 ≤ L) (ev : Even L) (hi : L ≤ 2*k-2)
    (maximal : ∀ r, Even r → L < r → r ≤ 2*k → ¬ HasC G S r) :
    marks k L * D ≤ S.card+(marks k L-1)*L-1 := by
  let s := marks k L
  have two : 2 ≤ s := Nat.succ_le_succ ((Nat.div_pos hi (by omega)))
  have fits : (s-1)*L ≤ 2*k-2 := by
    simp only [s,marks,Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  refine marked G S s L D two (by omega) tr.degree l path sub (by omega) ?_
  intro j lj hj
  have a := Nat.mul_le_mul_right L lj
  have b := Nat.mul_le_mul_right L (show j ≤ s-1 by omega)
  rw [one_mul] at a
  exact maximal _ ((ev.mul_left j).add (show Even 2 from ⟨1,rfl⟩)) (by omega) (by omega)

def gate (k : ℕ) (n M D : ℕ) : Bool :=
  decide (n + 2*k - 1 < 7*D) && decide ((k-1)*n < M)

def withGate (k : ℕ) (test : Test) : Test := fun n M D => gate k n M D && test n M D

def gates (k : ℕ) (v : ℕ → ℕ) : Bool :=
  every (fun n => decide (n < 2*k) || gate k n (lower v n) (delta v n)) (8*k-3+1)

theorem add_gate (hg : gates k v = true) (ok : valid k v test = true) :
    valid k v (withGate k test) = true := by
  have aux (i : ℕ) (h : i ≤ 8*k-3+1) (prev : every (line k v test) i = true) :
      every (line k v (withGate k test)) i = true := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [every,Bool.and_eq_true] at prev ⊢
      refine ⟨?_,ih (by omega) prev.2⟩
      have g := every_at hg (show i < 8*k-3+1 by omega)
      have a := prev.1
      by_cases hi : i < 2*k
      · simpa [line,hi] using a
      · simp [hi] at g
        simpa only [line,if_neg hi,withGate,g,Bool.true_and] using a
  rw [valid,Bool.and_eq_true] at ok ⊢
  exact ⟨aux _ le_rfl ok.1,ok.2⟩

end Even556.Small
