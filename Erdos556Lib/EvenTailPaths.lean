module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Segment concatenation for the two cycle surgeries. The segment length counts
vertices. The concatenation and prepend arguments follow UniversalStability3k1. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1200000

theorem HasC.tailCopy {W : Type} {G : SimpleGraph W} {S : Finset W} {n : ℕ}
    (h : HasC G S n) (hn : 2 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  obtain ⟨f,c⟩ := h
  have he (i : Fin (m+2)) : G.Adj (f i) (f (i+1)) := by
    have : i+1 = step i := by
      apply Fin.ext
      rw [Fin.val_add, show (1 : Fin (m+2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m+2 by omega)]
      rfl
    rw [this]
    exact c.adj i
  refine ⟨⟨⟨f, ?_⟩, c.inj⟩⟩
  intro a b hab
  rcases cycleGraph_adj.mp hab with e|e
  · rw [sub_eq_iff_eq_add'.mp e]
    exact (he b).symm
  · rw [sub_eq_iff_eq_add'.mp e]
    exact he a

namespace Splice
open scoped Fin.CommRing
variable {W : Type} [DecidableEq W] {G : SimpleGraph W}
  {A D : Finset W} {m n : ℕ} {x y u v : W}

def Segment (G : SimpleGraph W) (A : Finset W) (n : ℕ) (x y : W) : Prop :=
  0 < n ∧ ∃ f : ℕ → W,
    f 0 = x ∧ f (n - 1) = y ∧
    (∀ i, i < n → f i ∈ A) ∧
    (∀ i j, i < n → j < n → f i = f j → i = j) ∧
    (∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

omit [DecidableEq W] in
theorem Segment.mono (p : Segment G A n x y) (h : A ⊆ D) : Segment G D n x y := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  exact ⟨hn, f, hx, hy, fun i hh => h (hf i hh), hi, he⟩

theorem Segment.prepend (p : Segment G A n x y) (hu : u ∉ A) (e : G.Adj u x) :
    Segment G (insert u A) (n + 1) u y := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  let g : ℕ → W
    | 0 => u
    | i+1 => f i
  refine ⟨by omega, g, rfl, ?_, ?_, ?_, ?_⟩
  · rw [show n + 1 - 1 = n - 1 + 1 by omega]
    exact hy
  · rintro (_|i) hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hf i (by omega))
  · rintro (_|i) (_|j) ti tj eq
    · rfl
    · exact (hu ((show u = f j from eq).symm ▸ hf j (by omega))).elim
    · exact (hu ((show f i = u from eq) ▸ hf i (by omega))).elim
    · exact congrArg Nat.succ (hi i j (by omega) (by omega) eq)
  · rintro (_|i) hh
    · change G.Adj u (f 0)
      rwa [hx]
    · exact he i (by omega)

theorem Segment.append (p : Segment G A m x y) (q : Segment G D n u v)
    (hd : Disjoint A D) (e : G.Adj y u) : Segment G (A ∪ D) (m + n) x v := by
  obtain ⟨hm, f, hx, hy, hf, hfi, hfe⟩ := p
  obtain ⟨hn, g, hu, hv, hg, hgi, hge⟩ := q
  let w := fun i => if i < m then f i else g (i - m)
  have ne : ∀ i j, i < m → j < n → f i ≠ g j := by
    intro i j a b eq
    exact Finset.disjoint_left.mp hd (hf i a) (eq.symm ▸ hg j b)
  refine ⟨by omega, w, by simpa [w, hm] using hx, ?_, ?_, ?_, ?_⟩
  · simp only [w, if_neg (show ¬m+n-1 < m by omega), show m+n-1-m = n-1 by omega, hv]
  · intro i a
    dsimp [w]
    split
    · exact Finset.mem_union_left _ (hf _ (by omega))
    · exact Finset.mem_union_right _ (hg _ (by omega))
  · intro i j a b eq
    dsimp [w] at eq
    split at eq <;> split at eq
    · exact hfi _ _ (by omega) (by omega) eq
    · exact (ne _ _ (by omega) (by omega) eq).elim
    · exact (ne _ _ (by omega) (by omega) eq.symm).elim
    · have := hgi _ _ (by omega) (by omega) eq
      omega
  · intro i a
    dsimp [w]
    split <;> split
    · exact hfe i (by omega)
    · rw [show i = m-1 by omega, show m-1+1-m = 0 by omega, hy, hu]
      exact e
    · omega
    · rw [show i+1-m = i-m+1 by omega]
      exact hge _ (by omega)

omit [DecidableEq W] in
theorem Segment.close (p : Segment G A n x y) (e : G.Adj y x) :
    HasC G A n := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  refine ⟨fun i => f i.val, fun i j eq => Fin.ext (hi _ _ i.isLt j.isLt eq),
    fun i => hf _ i.isLt, ?_⟩
  intro i
  change G.Adj (f i.val) (f ((i.val+1)%n))
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
    exact he _ h
  · rw [show i.val+1 = n by omega, Nat.mod_self, show i.val = n-1 by omega, hx, hy]
    exact e

omit [DecidableEq W] in
theorem Segment.rev (p : Segment G A n x y) : Segment G A n y x := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  refine ⟨hn, fun i => f (n-1-i), by simpa using hy, by simpa using hx,
    fun i _ => hf _ (by omega), ?_, ?_⟩
  · intro i j a b eq
    have := hi (n-1-i) (n-1-j) (by omega) (by omega) eq
    omega
  · intro i a
    have t := he (n-1-(i+1)) (by omega)
    rw [show n-1-(i+1)+1 = n-1-i by omega] at t
    exact t.symm

omit [DecidableEq W] in
theorem segment_list {l : List W} (hp : IsSimplePath G l)
    (hs : ∀ z ∈ l, z ∈ A) {i j : ℕ} (h : i ≤ j) (hj : j < l.length) :
    Segment G A (j-i+1) (l[i]'(by omega)) l[j] := by
  let g (t : ℕ) := if ht : i+t < l.length then l[i+t] else l[j]
  have get (t : ℕ) (ht : t ≤ j-i) : g t = l[i+t]'(by omega) :=
    dif_pos (by omega)
  refine ⟨by omega, g, get 0 (by omega), ?_, ?_, ?_, ?_⟩
  · rw [get _ (by omega)]
    congr 1
    omega
  · intro t ht
    rw [get _ (by omega)]
    exact hs _ (List.getElem_mem _)
  · intro a b ha hb eq
    rw [get _ (by omega), get _ (by omega), hp.1.getElem_inj_iff] at eq
    omega
  · intro a ha
    rw [get _ (by omega), get _ (by omega)]
    exact hp.2.getElem (i+a) (by omega)

variable {L : ℕ} [NeZero L] {f : Fin L → W}

theorem shift_inj (i : Fin L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (h : i + (a : Fin L) = i + (b : Fin L)) : a = b := by
  have hv := congrArg Fin.val (add_left_cancel h)
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

omit [DecidableEq W] in
theorem arc {S : Finset W} (c : Cyc G S f) (hL : 2 ≤ L)
    (i : Fin L) (hn : 0 < n) (h : n ≤ L)
    (ha : ∀ t : ℕ, t < n → f (i + (t : Fin L)) ∈ A) :
    Segment G A n (f i) (f (i + (↑(n-1) : Fin L))) := by
  refine ⟨hn, fun t => f (i + (t : Fin L)), by simp, rfl, ha,
    fun a b t s eq => shift_inj i (t.trans_le h) (s.trans_le h) (c.inj eq), ?_⟩
  intro t ht
  have he : i + (↑(t+1) : Fin L) = step (i + (t : Fin L)) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin L).val = 1 from Nat.mod_eq_of_lt (show 1 < L by omega)]
    rfl
  dsimp only
  rw [he]
  exact c.adj _

end Splice
end Even556
