import EvenBase

open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

/-- Entries have 13 bits. The bound itself is proved for the decoded function. -/
def entry (data i : ℕ) : ℕ := (data >>> (13*i)) &&& 8191

def pairs (t : ℕ) : ℕ := t * (t-1) / 2

lemma pairs_eq (n : ℕ) : pairs n = n.choose 2 := by
  rw [Nat.choose_two_right]
  rfl

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && every p i

theorem every_at {p : ℕ → Bool} {i n : ℕ} (h : every p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

def lower (v : ℕ → ℕ) (n : ℕ) := v n + 1
def delta (v : ℕ → ℕ) (n : ℕ) := lower v n - v (n-1)

abbrev Test := ℕ → ℕ → ℕ → Bool

def line (k : ℕ) (v : ℕ → ℕ) (test : Test) (n : ℕ) : Bool :=
  if n < 2*k then decide (pairs n ≤ v n)
  else decide ((k-1)*n ≤ v n) && decide (k ≤ delta v n) && test n (lower v n) (delta v n)

def valid (k : ℕ) (v : ℕ → ℕ) (test : Test) : Bool :=
  every (line k v test) (8*k-3+1) && decide (6 * v (8*k-3) < (8*k-3)*(8*k-4))

private lemma andParts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {k m n M D : ℕ} {v : ℕ → ℕ} {test : Test}

theorem toCopy (h : HasC G S m) (hm : 2 ≤ m) : cycleGraph m ⊑ G := by
  obtain ⟨l,rfl⟩ : ∃ l, m = l + 2 := ⟨m-2,by omega⟩
  obtain ⟨f,c⟩ := h
  have adj (i : Fin (l+2)) : G.Adj (f i) (f (i+1)) := by
    have he : step i = i+1 := by
      apply Fin.ext
      simp [step, Fin.add_def]
    rw [← he]
    exact c.adj i
  refine ⟨⟨⟨f, ?_⟩,c.inj⟩⟩
  intro a b hab
  rcases cycleGraph_adj.mp hab with h | h
  · rw [sub_eq_iff_eq_add'] at h
    rw [h]
    exact (adj _).symm
  · rw [sub_eq_iff_eq_add'] at h
    rw [h]
    exact adj _

/-- A violation at the first failing order. The trial edge count M need not
equal the actual number of edges. -/
structure Trial (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k : ℕ) (v : ℕ → ℕ) (M D : ℕ) : Prop where
  size : 2*k ≤ S.card
  no : ¬ HasC G S (2*k)
  excess : (k-1)*S.card < edges G S
  large : M ≤ edges G S
  kd : k ≤ D
  degree : ∀ x ∈ S, D ≤ deg G S x
  prev : ∀ T ⊆ S, T.card < S.card → edges G T ≤ v T.card

def Sound (k : ℕ) (v : ℕ → ℕ) (test : Test) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {M D : ℕ}, Trial G S k v M D → test S.card M D = true → False

theorem induction_bound (ok : valid k v test = true) (sound : Sound k v test)
    (hn : S.card ≤ 8*k-3) (no : ¬ HasC G S (2*k)) : edges G S ≤ v S.card := by
  induction eqn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← eqn]
    have row := every_at (andParts ok).1 (Nat.lt_succ_of_le hn)
    unfold line at row
    split at row
    · have h := of_decide_eq_true row
      have := complete_bound G S
      unfold pairs at h
      omega
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row
      have prev (T : Finset V) (ts : T ⊆ S) (lt : T.card < S.card) : edges G T ≤ v T.card :=
        ih _ (by omega) (by omega) (fun ⟨f,c⟩ => no ⟨f,c.mono ts⟩) rfl
      by_contra! big
      refine sound (G := G) (S := S) ⟨Nat.le_of_not_lt h,no,lt_of_le_of_lt row.1.1 big,big,row.1.2,?_,prev⟩ row.2
      intro x hx
      have he := card_erase_of_mem hx
      have pe := prev _ (erase_subset x S) (card_erase_lt_of_mem hx)
      rw [he] at pe
      have := erase_edges G hx
      unfold delta lower
      omega

theorem finish (hk : 2 ≤ k) (ok : valid k v test = true) (sound : Sound k v test) : Bound k := by
  intro G inst h
  have sz : (univ : Finset (Fin (8*k-3))).card = 8*k-3 := by simp
  have bound := induction_bound (G := G) ok sound sz.le (fun c => h (toCopy c (by omega)))
  rw [on_all, sz] at bound
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 bound) (of_decide_eq_true (andParts ok).2)

def ShortStep : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k D : ℕ),
    7 ≤ k → 2*k ≤ S.card → k ≤ D → (k-1)*S.card < edges G S →
    (∀ x ∈ S, D ≤ deg G S x) → S.card + 2*k - 1 < 7*D → ¬ HasC G S (2*k) →
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧ ∃ U ⊆ S, U.card = S.card-L ∧
      edges G S ≤ edges G U + L.choose 2 + (S.card-1) + (S.card-L)*(L-2)/(D-L/2)

def seven (k : ℕ) (v : ℕ → ℕ) (n M D : ℕ) : Bool :=
  decide (n + 2*k - 1 < 7*D) &&
  every (fun j => let L := 2*j
                  decide (L < 4) || decide (3*L < k) ||
                  decide (v (n-L) + pairs L + (n-1) + (n-L)*(L-2)/(D-L/2) < M)) k

theorem seven_sound (step : ShortStep) (hk : 7 ≤ k) : Sound k v (seven k v) := by
  intro V _ G _ S M D tr ok
  obtain ⟨hm,all⟩ := andParts ok
  obtain ⟨L,lo,ev,ml,hi,U,sub,sz,he⟩ := step G S k D hk tr.size tr.kd tr.excess tr.degree
    (of_decide_eq_true hm) tr.no
  have h := tr.prev U sub (by have := tr.size; omega)
  rw [sz] at h
  obtain ⟨j,rfl⟩ := ev
  have chk := every_at all (show j < k by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq,pairs_eq,two_mul j] at chk
  have := tr.large
  omega

#print axioms toCopy
#print axioms induction_bound
#print axioms finish
#print axioms seven_sound
end Even556.Small
