module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Cyclic shifts and explicit shortened cycles. -/
open SimpleGraph Finset
namespace Even556
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {m n d t : ℕ} {f : Fin m → V}

/-- Move a specified number of clockwise steps along the cyclic enumeration. -/
def shiftIndex (i : Fin m) (d : ℕ) : Fin m :=
  ⟨(i.val + d) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

namespace Shortcut

@[simp] theorem shift_zero (i : Fin m) : shiftIndex i 0 = i := by
  apply Fin.ext
  simp [shiftIndex, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem shift_full (i : Fin m) : shiftIndex i m = i := by
  apply Fin.ext
  simp [shiftIndex, Nat.mod_eq_of_lt i.isLt]

theorem shift_add (i : Fin m) (a b : ℕ) :
    shiftIndex (shiftIndex i a) b = shiftIndex i (a+b) := by
  apply Fin.ext
  dsimp [shiftIndex]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shift_back (i : Fin m) (hd : d ≤ m) :
    shiftIndex (shiftIndex i d) (m-d) = i := by
  rw [shift_add, Nat.add_sub_of_le hd, shift_full]

theorem shift_inj (hd : d ≤ m) : Function.Injective (fun i : Fin m => shiftIndex i d) := by
  intro i j e
  simpa only [shift_back _ hd] using congrArg (fun p => shiftIndex p (m-d)) e

theorem shift_val (i : Fin m) (hd : d < m) :
    (shiftIndex i d).val = if i.val+d < m then i.val+d else i.val+d-m := by
  dsimp [shiftIndex]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem shift_unique (i : Fin m) (hd : d < m) (ht : t < m)
    (e : shiftIndex i d = shiftIndex i t) : d = t := by
  have e' := congrArg Fin.val e
  rw [shift_val _ hd, shift_val _ ht] at e'
  split_ifs at e' <;> omega

theorem shift_exists (i j : Fin m) : ∃ a < m, shiftIndex i a = j := by
  by_cases h : i.val ≤ j.val
  · refine ⟨j.val-i.val, by omega, Fin.ext ?_⟩
    rw [shift_val _ (by omega)]
    split <;> omega
  · refine ⟨m-i.val+j.val, by omega, Fin.ext ?_⟩
    rw [shift_val _ (by omega)]
    split <;> omega

theorem shift_adj (c : Cyc G S f) (i : Fin m) (a : ℕ) :
    G.Adj (f (shiftIndex i a)) (f (shiftIndex i (a+1))) := by
  rw [← shift_add]
  exact c.adj _

private theorem seq_cycle (g : ℕ → V)
    (inj : ∀ a b : ℕ, a < n → b < n → g a = g b → a = b)
    (mem : ∀ a, a < n → g a ∈ S)
    (adj : ∀ a, a+1 < n → G.Adj (g a) (g (a+1)))
    (close : G.Adj (g (n-1)) (g 0)) : HasC G S n := by
  refine ⟨fun i => g i.val, fun i j e => Fin.ext (inj _ _ i.isLt j.isLt e),
    fun i => mem _ i.isLt, ?_⟩
  intro i
  change G.Adj (g i.val) (g ((i.val+1)%n))
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    exact adj _ h
  · rw [show i.val+1=n by omega, Nat.mod_self, show i.val=n-1 by omega]
    exact close

/-- A chord closes the complementary arc in the reverse direction. -/
theorem chord_cycle (c : Cyc G S f) (i : Fin m) (hd : 0 < d) (hu : d ≤ m)
    (e : G.Adj (f i) (f (shiftIndex i d))) : HasC G S (m-d+1) := by
  let j := shiftIndex i d
  refine seq_cycle (fun a => f (shiftIndex j a))
    (fun a b ha hb h => shift_unique j (by omega : a < m) (by omega : b < m) (c.inj h))
    (fun _ _ => c.mem _) (fun a _ => shift_adj c j a) ?_
  dsimp only [j]
  rw [Nat.add_sub_cancel, shift_back _ hu, shift_zero]
  exact e

/-- Close a consecutive arc through any vertex outside the arc itself. -/
theorem via_vertex (c : Cyc G S f) (i : Fin m) (hd : d < m)
    {x : V} (hx : x ∈ S) (hoff : ∀ a ≤ d, x ≠ f (shiftIndex i a))
    (e : G.Adj x (f i)) (e' : G.Adj x (f (shiftIndex i d))) :
    HasC G S (d+2) := by
  let g := fun a : ℕ => if a ≤ d then f (shiftIndex i a) else x
  apply seq_cycle g
  · intro a b ha hb h
    dsimp only [g] at h
    split_ifs at h with p q q
    · exact shift_unique i (by omega : a < m) (by omega : b < m) (c.inj h)
    · exact (hoff a p h.symm).elim
    · exact (hoff b q h).elim
    · omega
  · intro a _
    unfold g
    split
    · exact c.mem _
    · exact hx
  · intro a ha
    dsimp only [g]
    rw [if_pos (show a ≤ d by omega)]
    split
    · exact shift_adj c i a
    · rw [show a=d by omega]
      exact e'.symm
  · simpa [g] using e

/-- The order may finish exactly at the original start, even if the final jump
is itself a chord. -/
private theorem reordered (c : Cyc G S f) (i : Fin m) (hn : 0 < n) (g : ℕ → ℕ)
    (zero : g 0 = 0) (last : g n = m) (bound : ∀ a, a < n → g a < m)
    (inj : ∀ a b, a < n → b < n → g a = g b → a = b)
    (adj : ∀ a, a < n → G.Adj (f (shiftIndex i (g a))) (f (shiftIndex i (g (a+1))))) :
    HasC G S n := by
  refine seq_cycle (fun a => f (shiftIndex i (g a)))
    (fun a b ha hb h => inj a b ha hb (shift_unique i (bound a ha) (bound b hb) (c.inj h)))
    (fun _ _ => c.mem _) (fun a ha => adj a (by omega)) ?_
  have h := adj (n-1) (by omega)
  rw [Nat.sub_add_cancel hn, last, shift_full] at h
  rw [zero, shift_zero]
  exact h

/-- Delete the two interior vertices of disjoint two-edge arcs. The shared-end
cases are exactly t = 2 and t = m - 2, both included in the ordering. -/
theorem double_two (c : Cyc G S f) (i : Fin m) (hl : 2 ≤ t) (hu : t+2 ≤ m)
    (e : G.Adj (f i) (f (shiftIndex i 2)))
    (e' : G.Adj (f (shiftIndex i t)) (f (shiftIndex (shiftIndex i t) 2))) :
    HasC G S (m-2) := by
  let g := fun a : ℕ => if a = 0 then 0 else if a < t then a+1 else a+2
  apply reordered c i (by omega) g (by simp [g])
  · unfold g
    split_ifs <;> omega
  · intro a ha
    unfold g
    split_ifs <;> omega
  · intro a b ha hb h
    unfold g at h
    split_ifs at h <;> omega
  · intro a ha
    by_cases hz : a = 0
    · rw [hz, show g 0 = 0 by simp [g], show g (0+1) = 2 by simp [g, show 1 < t by omega],
        shift_zero]
      exact e
    by_cases ht : a+1 = t
    · rw [show g a = t by unfold g; split_ifs <;> omega,
        show g (a+1) = t+2 by unfold g; split_ifs <;> omega, ← shift_add]
      exact e'
    rw [show g (a+1) = g a+1 by unfold g; split_ifs <;> omega]
    exact shift_adj c i _

/-- Cross the two chords, walking backwards along the intermediate arc. -/
theorem crossed (c : Cyc G S f) (i : Fin m) (hl : 4 ≤ d) (hu : d+2 ≤ m)
    (e : G.Adj (f i) (f (shiftIndex i d)))
    (e' : G.Adj (f (shiftIndex i 2)) (f (shiftIndex (shiftIndex i 2) d))) :
    HasC G S (m-2) := by
  let g := fun a : ℕ => if a = 0 then 0 else if a < d then d+1-a else a+2
  apply reordered c i (by omega) g (by simp [g])
  · unfold g
    split_ifs <;> omega
  · intro a ha
    unfold g
    split_ifs <;> omega
  · intro a b ha hb h
    unfold g at h
    split_ifs at h <;> omega
  · intro a ha
    by_cases hz : a = 0
    · rw [hz, show g 0 = 0 by simp [g], show g (0+1) = d by simp [g, show 1 < d by omega],
        shift_zero]
      exact e
    by_cases hd : a+1 = d
    · rw [show g a = 2 by unfold g; split_ifs <;> omega,
        show g (a+1) = 2+d by rw [hd]; simp [g, show d ≠ 0 by omega, add_comm], ← shift_add]
      exact e'
    by_cases hv : a+1 < d
    · rw [show g a = g (a+1)+1 by
          simp only [g, if_neg hz, if_neg (Nat.succ_ne_zero a),
            if_pos (show a < d by omega), if_pos hv]
          omega]
      exact (shift_adj c i _).symm
    rw [show g (a+1) = g a+1 by unfold g; split_ifs <;> omega]
    exact shift_adj c i _

end Shortcut
end Even556
