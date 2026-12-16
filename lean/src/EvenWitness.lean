import EvenBase

/-!
Finite witnesses for the short-cut tests in Lemma 5. Positions below m are the
rim. The next positions stand for distinct selected vertices in order of
selection. The same integer mask may occur more than once. No edge between
selected vertices is presumed. The list checker follows the C11 cycle checker.
-/

open SimpleGraph Finset
namespace Even556.Witness

set_option maxHeartbeats 1200000

def rim (m i j : ℕ) : Bool := (i+1)%m == j || (j+1)%m == i

def fixed (m : ℕ) (T : List ℕ) (i j : ℕ) : Bool :=
  if i < m then
    if j < m then rim m i j else (T[j-m]?.getD 0).testBit i
  else
    if j < m then (T[i-m]?.getD 0).testBit j else false

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m k : ℕ} {T : List ℕ}
  {f : ℕ → V} {x : V}

structure Realizes (G : SimpleGraph V) (S : Finset V) (m : ℕ) (T : List ℕ)
    (f : ℕ → V) : Prop where
  inj : ∀ i < m + T.length, ∀ j < m + T.length, f i = f j → i = j
  mem : ∀ i < m + T.length, f i ∈ S
  adj : ∀ i < m + T.length, ∀ j < m + T.length, fixed m T i j = true → G.Adj (f i) (f j)

def Fresh (S : Finset V) (N : ℕ) (f : ℕ → V) (x : V) : Prop :=
  x ∈ S ∧ ∀ i < N, x ≠ f i

def NoShorter (G : SimpleGraph V) (S : Finset V) (k m : ℕ) : Prop :=
  ∀ l, 2*k ≤ l → l < m → Even l → ¬ HasC G S l

def start (g : Fin m → V) (hm : 0 < m) (i : ℕ) : V := g ⟨i%m, Nat.mod_lt _ hm⟩

@[simp] theorem start_lt (g : Fin m → V) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    start g hm i = g ⟨i,hi⟩ := by simp [start, Nat.mod_eq_of_lt hi]

theorem bare {g : Fin m → V} (c : Cyc G S g) (hm : 0 < m) :
    Realizes G S m [] (start g hm) := by
  constructor
  · intro i hi j hj h
    simp only [List.length_nil, Nat.add_zero] at hi hj
    rw [start_lt _ _ hi, start_lt _ _ hj] at h
    exact congrArg Fin.val (c.inj h)
  · exact fun _ _ => c.mem _
  · intro i hi j hj h
    simp only [List.length_nil, Nat.add_zero] at hi hj
    rw [start_lt _ _ hi, start_lt _ _ hj]
    simp only [fixed, if_pos hi, if_pos hj, rim, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have he : step (⟨i,hi⟩ : Fin m) = ⟨j,hj⟩ := Fin.ext h
      rw [← he]
      exact c.adj _
    · have he : step (⟨j,hj⟩ : Fin m) = ⟨i,hi⟩ := Fin.ext h
      rw [← he]
      exact (c.adj _).symm

def push (N : ℕ) (f : ℕ → V) (x : V) (i : ℕ) : V := if i < N then f i else x

theorem Realizes.snoc (r : Realizes G S m T f) (hx : Fresh S (m + T.length) f x)
    (A : ℕ) (ha : ∀ i < m, A.testBit i = true → G.Adj x (f i)) :
    Realizes G S m (T ++ [A]) (push (m + T.length) f x) := by
  have link (i j : ℕ) (hi : i < m) (hj : m ≤ j) (hj' : j < m + (T ++ [A]).length)
      (h : ((T ++ [A])[j-m]?.getD 0).testBit i = true) :
      G.Adj (push (m + T.length) f x j) (push (m + T.length) f x i) := by
    have hmi : i < m + T.length := by omega
    unfold push
    rw [if_pos hmi]
    split
    next hj0 =>
      rw [List.getElem?_append_left (by omega)] at h
      apply r.adj _ hj0 _ hmi
      simpa [fixed, Nat.not_lt.mpr hj, hi] using h
    next hj0 =>
      simp only [List.length_append, List.length_singleton] at hj'
      have he : j - m = T.length := by omega
      simp [he] at h
      exact ha _ hi h
  constructor
  · intro i hi j hj h
    simp only [List.length_append, List.length_singleton] at hi hj
    unfold push at h
    split at h <;> split at h
    · exact r.inj _ ‹_› _ ‹_› h
    · exact (hx.2 _ ‹_› h.symm).elim
    · exact (hx.2 _ ‹_› h).elim
    · omega
  · intro i hi
    unfold push
    split
    · exact r.mem _ ‹_›
    · exact hx.1
  · intro i hi j hj h
    by_cases a : i < m
    · by_cases b : j < m
      · have ai : i < m + T.length := by omega
        have bj : j < m + T.length := by omega
        simp only [push, if_pos ai, if_pos bj]
        apply r.adj _ ai _ bj
        simpa [fixed,a,b] using h
      · exact (link i j a (le_of_not_gt b) hj (by simpa [fixed,a,b] using h)).symm
    · by_cases b : j < m
      · exact link j i b (le_of_not_gt a) hi (by simpa [fixed,a,b] using h)
      · simp [fixed,a,b] at h

/-- Check each vertex exactly once and also check the closing edge. -/
def links (N : ℕ) (adj : ℕ → ℕ → Bool) (a : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | v :: vs, seen => v < N && !(seen.testBit v) &&
    match vs with
    | [] => adj v a
    | w :: _ => adj v w && links N adj a vs (seen ||| (1 <<< v))

private theorem links_spec {N : ℕ} {adj : ℕ → ℕ → Bool} {a : ℕ} (L : List ℕ) (seen : ℕ)
    (h : links N adj a L seen = true) :
    L.Nodup ∧ (∀ v ∈ L, v < N ∧ seen.testBit v = false) ∧
      ∀ i, ∀ hi : i < L.length, adj L[i] (L[i + 1]?.getD a) = true := by
  induction L generalizing seen with
  | nil => simp [links] at h
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp [links] at h
      exact ⟨by simp, by simpa using h.1, by simpa using h.2⟩
    | cons w ws =>
      rw [links] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have hs := ih (seen ||| (1 <<< v)) h.2.2
      refine ⟨List.nodup_cons.mpr ⟨?_,hs.1⟩, ?_, ?_⟩
      · intro hv
        have ht := (hs.2.1 _ hv).2
        simp [Nat.testBit_or, Nat.testBit_shiftLeft] at ht
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        have ht := hs.2.1 _ hu
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at ht
        exact ⟨ht.1, ht.2.1⟩
      · intro i hi
        cases i with
        | zero => exact h.2.1
        | succ j => simpa only [List.getElem_cons_succ, List.getElem?_cons_succ]
            using hs.2.2 j (by simpa using hi)

abbrev Edge := ℕ × ℕ

def matchesEdge (e : Edge) (i j : ℕ) : Bool :=
  (i == e.1 && j == e.2) || (i == e.2 && j == e.1)

def check (k m : ℕ) (T : List ℕ) (extra : List Edge) (L : List ℕ) : Bool :=
  2*k ≤ L.length && L.length < m && L.length % 2 == 0 &&
  links (m + T.length) (fun i j => fixed m T i j || extra.any (fun e => matchesEdge e i j))
    L.head! L 0

theorem check_sound {extra : List Edge} {L : List ℕ} (r : Realizes G S m T f)
    (no : NoShorter G S k m) (he : ∀ e ∈ extra, G.Adj (f e.1) (f e.2))
    (ok : check k m T extra L = true) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  have hs := links_spec L 0 ok.2
  have lb (i : Fin L.length) : L[i.val] < m + T.length := (hs.2.1 _ (List.getElem_mem _)).1
  apply no L.length ok.1.1.1 ok.1.1.2 (Nat.even_iff.mpr ok.1.2)
  refine ⟨fun i => f L[i.val], ?_, fun i => r.mem _ (lb i), ?_⟩
  · intro i j h
    exact List.nodup_iff_injective_get.mp hs.1 (r.inj _ (lb i) _ (lb j) h)
  · intro i
    have hv : L[(step i).val] = L[i.val + 1]?.getD L.head! := by
      by_cases h : i.val + 1 < L.length
      · simp [step, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]
      · have heq : i.val + 1 = L.length := by omega
        have hL : L ≠ [] := by intro hc; simp [hc,links] at ok
        simp [step, heq]
        cases L with
        | nil => contradiction
        | cons => rfl
    have ha := hs.2.2 i i.isLt
    rw [← hv] at ha
    rw [Bool.or_eq_true] at ha
    rcases ha with hf | hx
    · exact r.adj _ (lb i) _ (lb (step i)) hf
    obtain ⟨e,hm,hm'⟩ := List.any_eq_true.mp hx
    simp only [matchesEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm'
    rcases hm' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
      exact he _ hm
    · rw [h₁,h₂]
      exact (he _ hm).symm

def blockEdge (k m : ℕ) (T : List ℕ) (e : Edge) (p : List ℕ) : Bool :=
  check k m T [e] p

def conflict (k m : ℕ) (T : List ℕ) (e d : Edge) (p : List ℕ) : Bool :=
  check k m T [e,d] p

def blockPair (k m : ℕ) (T : List ℕ) (e : Edge) (p : List ℕ) : Bool :=
  let N := m + T.length
  e.1 < N && e.2 < N &&
  check k m (T ++ [0]) [(N,e.1), (N,e.2)] (N :: p)

variable {e d : Edge} {p : List ℕ}

theorem blockEdge_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    (ok : blockEdge k m T e p = true) : ¬ G.Adj (f e.1) (f e.2) := by
  intro h
  exact check_sound r no (by simpa using h) (show check k m T [e] p = true from ok)

theorem conflict_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    (ok : conflict k m T e d p = true) :
    G.Adj (f e.1) (f e.2) → ¬ G.Adj (f d.1) (f d.2) := by
  intro h h'
  exact check_sound r no (by simpa using And.intro h h')
    (show check k m T [e,d] p = true from ok)

theorem blockPair_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    (ok : blockPair k m T e p = true) (hx : Fresh S (m + T.length) f x) :
    G.Adj x (f e.1) → ¬ G.Adj x (f e.2) := by
  intro h h'
  simp only [blockPair, Bool.and_eq_true, decide_eq_true_eq] at ok
  have rz := r.snoc hx 0 (by simp)
  exact check_sound rz no (by simp [push, ok.1.1, ok.1.2, h, h']) ok.2

#print axioms bare
#print axioms Realizes.snoc
#print axioms blockEdge_sound
#print axioms conflict_sound
#print axioms blockPair_sound
end Even556.Witness
