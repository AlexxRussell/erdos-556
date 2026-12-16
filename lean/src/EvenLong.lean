import EvenRows

/-! The long-cycle pass uses only the cut alternative, the shortcut bounds
and, for the exceptional lengths, a cover by local skeletons. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

def LongStep : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ),
    3 ≤ k → 2*k ≤ S.card → (k-1)*S.card < edges G S →
    (∀ x ∈ S, k ≤ deg G S x) → ¬ HasC G S (2*k) →
    (∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card = S.card + 1 ∧ edges G S = edges G A + edges G B) ∨
    (∃ m, ∃ f : Fin m → V, 2*k+2 ≤ m ∧ Even m ∧ Cyc G S f ∧
      ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j)

def distTerm (k m d : ℕ) : ℕ :=
  if d < 2 then 0 else
  if d % 2 = 1 ∧ d ≤ m - 2*k + 1 then 0 else
  (if d = 2 then 2 else 2 * (m/4)) / (if 2*d = m then 2 else 1)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def distanceCap (k m : ℕ) : ℕ :=
  let h := total (distTerm k m) (m/2 + 1)
  if 4*k-2 ≤ m then min h ((k-1)*m/2) else h

def outsideCap (k m : ℕ) := if 4*k-4 ≤ m then 4 else m/2
def plain (k m : ℕ) : Row := ⟨distanceCap k m,0,0,outsideCap k m,none,[]⟩

def Caps : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k m : ℕ) (f : Fin m → V), 3 ≤ k → 2*k+2 ≤ m → Even m → Cyc G S f →
    (∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j) →
    edges G (verts f) ≤ m + distanceCap k m ∧
    ∀ x ∈ S \ verts f, deg G (verts f) x ≤ outsideCap k m

abbrev Catalogue := ℕ → List Row

/-- This obligation mentions no order table, trial degree or edge threshold.
The equality of the rim vertex sets permits changing the cyclic origin. -/
def Cover (k : ℕ) (rows : Catalogue) : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (m : ℕ) (f : Fin m → V), 2*k+2 ≤ m → Even m → Cyc G S f →
    (∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j) →
    rows m ≠ [] → ∃ b ∈ rows m, ∃ E, Fits G S (verts f) E b

def emptyRows : Catalogue := fun _ => []

theorem emptyCover (k : ℕ) : Cover k emptyRows := by
  intro _ _ _ _ _ _ _ _ _ _ _ h
  exact False.elim (h rfl)

def longTest (k : ℕ) (v : ℕ → ℕ) (rows : Catalogue) (n M D : ℕ) : Bool :=
  every (fun i => decide (i < 2) || decide (v i + v (n+1-i) < M)) n &&
  every (fun j => let m := 2*j
                  decide (m < 2*k+2) || failRow v n m M D (plain k m) ||
                    (!((rows m).isEmpty) && (rows m).all (failRow v n m M D))) (n/2+1)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S F : Finset V} {k M D m : ℕ} {v : ℕ → ℕ} {rows : Catalogue}

theorem bare_fits {f : Fin m → V} (c : Cyc G S f)
    (he : edges G (verts f) ≤ m + distanceCap k m)
    (hx : ∀ x ∈ S \ verts f, deg G (verts f) x ≤ outsideCap k m) :
    Fits G S (verts f) ∅ (plain k m) := by
  constructor
  · simpa using c.sub
  · simp
  · rfl
  · simpa only [plain,vc c.inj] using he
  · simp [crossEdges,plain]
  · simpa [plain] using hx
  · simp [plain]
  · simp [plain]

theorem long_sound (step : LongStep) (cap : Caps) (hk : 3 ≤ k) (cov : Cover k rows) :
    Sound k v (longTest k v rows) := by
  intro V _ G _ S M D tr ok
  rw [longTest,Bool.and_eq_true] at ok
  rcases step G S k hk tr.size tr.excess (fun x hx => tr.kd.trans (tr.degree x hx)) tr.no with
    ⟨A,sa,B,sb,la,_,ha,hb,sz,eq⟩ | ⟨m,f,lo,ev,c,no⟩
  · have test := every_at ok.1 ha
    simp only [Bool.or_eq_true,decide_eq_true_eq,show S.card+1-A.card = B.card by omega] at test
    have := tr.prev A sa ha
    have := tr.prev B sb hb
    have := tr.large
    omega
  · have lm := c.le
    have ⟨j,hj⟩ := ev
    have test := every_at ok.2 (show j < S.card/2+1 by omega)
    have he : 2*j = m := by omega
    simp only [he, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at test
    have sz := vc c.inj
    have pos : 0 < (verts f).card := by omega
    rcases test with (h|h)|⟨hne,all⟩
    · omega
    · obtain ⟨a,b⟩ := cap G S k m f hk lo ev c no
      apply failRow_sound tr (bare_fits c a b) pos
      rwa [sz]
    · obtain ⟨b,mem,E,fit⟩ := cov G S m f lo ev c no hne
      apply failRow_sound tr fit pos
      rw [sz]
      exact List.all_eq_true.mp all _ mem

def eitherTest (s t : Test) : Test := fun n M D => s n M D || t n M D

theorem either_sound {s t : Test} (hs : Sound k v s) (ht : Sound k v t) :
    Sound k v (eitherTest s t) := by
  intro V _ G _ S M D tr h
  rw [eitherTest, Bool.or_eq_true] at h
  exact h.elim (hs tr) (ht tr)

#print axioms total_eq
#print axioms long_sound
#print axioms either_sound
end Even556.Small
