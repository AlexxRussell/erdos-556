import EvenWitness

/-! A row contains a path for each blocked pair with the given first position.
It is safe to omit any paths, as that only enlarges the enumeration. -/

open SimpleGraph Finset
namespace Even556.Witness
set_option maxHeartbeats 1400000

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m k N : ℕ} {T : List ℕ}
  {f : ℕ → V} {x : V}

def mask (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (N : ℕ) (x : V) : Finset ℕ :=
  (range N).filter (fun i => G.Adj x (f i))

def encode : List ℕ → ℕ
  | [] => 0
  | i :: L => (1 <<< i) ||| encode L

@[simp] theorem encode_spec (i : ℕ) (L : List ℕ) : (encode L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [encode]
  | cons j L ih =>
    have ht : (1 <<< j : ℕ).testBit i = true ↔ i = j := by
      constructor
      · intro h
        rw [Nat.testBit_shiftLeft] at h
        simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        omega
      · rintro rfl
        simp [Nat.testBit_shiftLeft]
    rw [encode, Nat.testBit_or, Bool.or_eq_true, ht, ih, List.mem_cons]

abbrev Row := List (ℕ × List ℕ)

def pairs (k m : ℕ) (T : List ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | i, row :: rows =>
    row.all (fun a => blockPair k m T (i,a.1) a.2) && pairs k m T (i+1) rows

def bars (rows : List Row) : List ℕ := rows.map (fun row => encode (row.map Prod.fst))

theorem pairs_sound {rows : List Row} (r : Realizes G S m T f) (no : NoShorter G S k m)
    (hx : Fresh S (m + T.length) f x) {a : ℕ} (ok : pairs k m T a rows = true) {i j : ℕ}
    (hi : G.Adj x (f (a+i))) (hj : G.Adj x (f j)) :
    ((bars rows)[i]?.getD 0).testBit j = false := by
  induction rows generalizing a i with
  | nil => simp [bars]
  | cons row rows ih =>
    rw [pairs, Bool.and_eq_true] at ok
    cases i with
    | succ i =>
      exact ih ok.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hi)
    | zero =>
      apply Bool.eq_false_iff.mpr
      intro hh
      change (encode (row.map Prod.fst)).testBit j = true at hh
      obtain ⟨⟨b,p⟩,hp,hb⟩ := List.mem_map.mp ((encode_spec _ _).mp hh)
      change b = j at hb
      subst b
      exact blockPair_sound r no (List.all_eq_true.mp ok.1 _ hp) hx hi hj

/-- The skip branch is unconditional. The take branch is needed precisely when
the new position is compatible with all positions retained so far. -/
def explore (B : List ℕ) (P : List ℕ → Bool) (L : List ℕ) (blocked : ℕ) : List ℕ → Bool
  | [] => P L
  | i :: xs =>
    explore B P L blocked xs &&
    (blocked.testBit i || explore B P (i :: L) (blocked ||| B[i]?.getD 0) xs)

theorem explore_sound {B : List ℕ} {P : List ℕ → Bool} {A : Finset ℕ}
    (pairsOK : ∀ i ∈ A, ∀ j ∈ A, (B[i]?.getD 0).testBit j = false)
    {L xs : List ℕ} {blocked : ℕ} (hl : L.Nodup) (hx : xs.Nodup)
    (hd : ∀ i ∈ L, i ∉ xs) (hs : ∀ i ∈ L, i ∈ A)
    (hc : ∀ i ∈ A, i ∈ L ∨ i ∈ xs) (hb : ∀ i ∈ A, blocked.testBit i = false)
    (ok : explore B P L blocked xs = true) :
    ∃ U : List ℕ, U.Nodup ∧ U.toFinset = A ∧ P U = true := by
  induction xs generalizing L blocked with
  | nil =>
    refine ⟨L,hl,?_,ok⟩
    ext i
    exact List.mem_toFinset.trans ⟨hs i, fun h => (hc i h).resolve_right (by simp)⟩
  | cons i xs ih =>
    rw [explore, Bool.and_eq_true, Bool.or_eq_true] at ok
    rw [List.nodup_cons] at hx
    have ht : ∀ j ∈ L, j ∉ xs := fun j hj h => hd j hj (List.mem_cons_of_mem _ h)
    by_cases h : i ∈ A
    · have hn : i ∉ L := fun hi => hd _ hi (by simp)
      refine ih (List.nodup_cons.mpr ⟨hn,hl⟩) hx.2 ?_ ?_ ?_ ?_ (ok.2.resolve_left (by simp [hb _ h]))
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hx.1
        · exact ht _ hj
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h
        · exact hs _ hj
      · intro j hj
        rcases hc j hj with hl' | hx'
        · exact .inl (List.mem_cons_of_mem _ hl')
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact .inl (by simp)
        · exact .inr hx'
      · intro j hj
        simp [Nat.testBit_or,hb _ hj,pairsOK _ h _ hj]
    · refine ih hl hx.2 ht hs ?_ hb ok.1
      intro j hj
      rcases hc j hj with hl' | hx'
      · exact .inl hl'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · contradiction
      · exact .inr hx'

def masks (k m : ℕ) (T : List ℕ) (N : ℕ) (rows : List Row) (P : List ℕ → Bool) : Bool :=
  pairs k m T 0 rows && explore (bars rows) P [] 0 (List.range N)

variable [DecidableRel G.Adj]

theorem masks_sound {rows : List Row} {P : List ℕ → Bool}
    (r : Realizes G S m T f) (no : NoShorter G S k m)
    (ok : masks k m T N rows P = true) (hx : Fresh S (m + T.length) f x) :
    ∃ L : List ℕ, L.Nodup ∧ L.toFinset = mask G f N x ∧ P L = true := by
  rw [masks, Bool.and_eq_true] at ok
  apply explore_sound _ (by simp) List.nodup_range (by simp) (by simp) _ (by simp) ok.2
  · intro i hi j hj
    exact pairs_sound r no hx ok.1 (by simpa using (mem_filter.mp hi).2) (mem_filter.mp hj).2
  · intro i hi
    exact .inr (List.mem_range.mpr (mem_range.mp (mem_filter.mp hi).1))

theorem Realizes.snoc_mask (r : Realizes G S m T f) (hx : Fresh S (m + T.length) f x)
    {L : List ℕ} (hl : L.toFinset = mask G f m x) :
    Realizes G S m (T ++ [encode L]) (push (m + T.length) f x) := by
  apply r.snoc hx
  intro i _ hi
  have hh : i ∈ L.toFinset := List.mem_toFinset.mpr ((encode_spec i L).mp hi)
  rw [hl] at hh
  exact (mem_filter.mp hh).2

#print axioms masks_sound
#print axioms Realizes.snoc_mask
end Even556.Witness
