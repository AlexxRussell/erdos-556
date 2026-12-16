import EvenPack

/-! Two-vertex extensions of a cycle. The positions after the first cut
are numbered 1 through L, so the first cut itself is at position L. -/
open Finset SimpleGraph
namespace Even556
namespace Packing

set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {L : ℕ} {f : Fin L → V} {x y z : V}

private def turn (i : Fin L) (a : ℕ) : Fin L :=
  ⟨(i.val + a) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem turn_last (i : Fin L) : turn i L = i := by
  ext
  simp [turn, Nat.mod_eq_of_lt i.isLt]

private theorem turn_step (i : Fin L) (a : ℕ) : turn i (a+1) = step (turn i a) := by
  ext
  simp [turn, step, Nat.mod_add_mod, Nat.add_assoc]

private theorem turn_inj (i : Fin L) {a b : ℕ} (ha : 0 < a) (ha' : a ≤ L)
    (hb : 0 < b) (hb' : b ≤ L) (he : turn i a = turn i b) : a = b := by
  have h : Nat.ModEq L (i.val + a) (i.val + b) := congrArg Fin.val he
  have h' := Nat.ModEq.add_left_cancel' _ h
  have e : Nat.ModEq L (a-1+1) (b-1+1) := by
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    exact h'
  have := (Nat.ModEq.add_right_cancel' 1 e).eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem turn_reaches (i j : Fin L) (h : i ≠ j) :
    ∃ k, 0 < k ∧ k < L ∧ turn i k = j := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  by_cases hij : i.val < j.val
  · refine ⟨j.val - i.val, by omega, by omega, Fin.ext ?_⟩
    simp [turn, Nat.add_sub_of_le hij.le, Nat.mod_eq_of_lt j.isLt]
  · refine ⟨L + j.val - i.val, by omega, by omega, Fin.ext ?_⟩
    simp [turn, Nat.add_sub_of_le (by omega : i.val ≤ L + j.val), Nat.mod_eq_of_lt j.isLt]

omit [DecidableEq V] in
private theorem cycle_of_seq (p : ℕ → V)
    (hm : ∀ a, a < L+2 → p a ∈ S)
    (hinj : ∀ a b, a < L+2 → b < L+2 → p a = p b → a = b)
    (ha : ∀ a, a < L+1 → G.Adj (p a) (p (a+1)))
    (hl : G.Adj (p (L+1)) (p 0)) : HasC G S (L+2) := by
  refine ⟨fun i => p i.val, fun i j h => Fin.ext (hinj i j i.isLt j.isLt h),
    fun i => hm i i.isLt, ?_⟩
  intro i
  by_cases h : i.val < L+1
  · simpa [step, Nat.mod_eq_of_lt (by omega : i.val + 1 < L+2)] using ha i h
  · simpa [step, show i.val = L+1 by omega] using hl

/-- Cut after positions i and j. The first arc is traversed in reverse
for the unit-shift test, and forward for the two insertions. -/
theorem two_cuts (hf : Cyc G S f) (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f)
    (hne : x ≠ y) (i j : Fin L) (hij : i ≠ j) (rev : Bool)
    (hxi : G.Adj x (f i)) (hyj : G.Adj y (f (step j)))
    (hxa : G.Adj x (f (if rev then j else step i)))
    (hya : G.Adj y (f (if rev then step i else j))) : HasC G S (L+2) := by
  obtain ⟨k,hk,hk',rfl⟩ := turn_reaches i j hij
  let r (a : ℕ) := if a ≤ k then (if rev then k+1-a else a) else a-1
  let g (a : ℕ) := f (turn i (r a))
  let p (a : ℕ) := if a = 0 then x else if a = k+1 then y else g a
  have hxg (a : ℕ) : x ≠ g a := fun e => (mem_sdiff.mp hx).2 (e ▸ vm f _)
  have hyg (a : ℕ) : y ≠ g a := fun e => (mem_sdiff.mp hy).2 (e ▸ vm f _)
  have hr (a : ℕ) (ha : a ≠ 0) (hb : a ≠ k+1) (hc : a < L+2) :
      0 < r a ∧ r a ≤ L := by unfold r; split_ifs <;> omega
  have hg (a b : ℕ) (ha : a < L+2) (hb : b < L+2)
      (ha₁ : a ≠ 0) (ha₂ : a ≠ k+1) (hb₁ : b ≠ 0) (hb₂ : b ≠ k+1)
      (he : g a = g b) : a = b := by
    have ra := hr a ha₁ ha₂ ha
    have rb := hr b hb₁ hb₂ hb
    have hrab := turn_inj i ra.1 ra.2 rb.1 rb.2 (hf.inj he)
    unfold r at hrab
    split_ifs at hrab <;> omega
  have hlast : p (L+1) = f i := by
    simp [p, g, r, show L ≠ k by omega, show ¬ L+1 ≤ k by omega, turn_last]
  have hzero : p 0 = x := by simp [p]
  have hmid : p (k+1) = y := by simp [p]
  apply cycle_of_seq p
  · intro a _
    unfold p
    split_ifs
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hy).1
    · exact hf.mem _
  · intro a b ha hb he
    unfold p at he
    split_ifs at he <;> first
      | omega
      | exact (hne he).elim | exact (hne he.symm).elim
      | exact (hxg _ he).elim | exact (hxg _ he.symm).elim
      | exact (hyg _ he).elim | exact (hyg _ he.symm).elim
      | exact hg a b ha hb ‹_› ‹_› ‹_› ‹_› he
  · intro a ha
    by_cases ha₀ : a = 0
    · subst a
      rw [hzero]
      cases rev <;> simpa [p, g, r, show 1 ≤ k from hk, show 0 ≠ k by omega, show k ≠ 0 by omega,
        show turn i 1 = step i by rfl] using hxa
    rcases lt_trichotomy a k with h | h | h
    · have h1 : p a = g a := by simp [p, ha₀, show a ≠ k+1 by omega]
      have h2 : p (a+1) = g (a+1) := by simp [p, show a ≠ k by omega]
      rw [h1,h2]
      cases rev
      · simp only [g, r, if_pos h.le, if_pos (show a+1 ≤ k from h), Bool.false_eq_true, if_false]
        rw [turn_step]
        exact hf.adj _
      · have he : r a = r (a+1) + 1 := by
          simp only [r, if_pos h.le, if_pos (show a+1 ≤ k from h), if_true]
          omega
        unfold g
        rw [he, turn_step]
        exact (hf.adj _).symm
    · subst a
      rw [hmid]
      cases rev <;> simpa [p, g, r, ha₀, show turn i 1 = step i by rfl] using hya.symm
    · by_cases he : a = k+1
      · subst a
        rw [hmid]
        have hp : p (k+1+1) = f (step (turn i k)) := by simp [p, g, r, turn_step]
        rw [hp]
        exact hyj
      · have h1 : p a = f (turn i (a-1)) := by simp [p, ha₀, he, g, r, not_le.mpr h]
        have h2 : p (a+1) = f (step (turn i (a-1))) := by
          rw [← turn_step, Nat.sub_add_cancel (by omega : 1 ≤ a)]
          simp [p, g, r, show a ≠ k by omega, show ¬ a+1 ≤ k by omega]
        rw [h1,h2]
        exact hf.adj _
  · rw [hlast,hzero]
    exact hxi.symm

/-- An exterior path x,z,y replaces the two-step arc after i. -/
theorem two_step (hf : Cyc G S f) (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f)
    (hne : x ≠ y) (hz : z ∈ S \ verts f) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (i : Fin L) (hi : G.Adj x (f i)) (hj : G.Adj y (f (step (step i)))) :
    HasC G S (L+2) := by
  have hL : 2 ≤ L := by
    have hne' : i ≠ step i := fun h => (hf.adj i).ne (congrArg f h)
    omega
  let g (a : ℕ) := f (turn i (a-1))
  let p (a : ℕ) := if a = 0 then x else if a = 1 then z else if a = 2 then y else g a
  have hxg (a : ℕ) : x ≠ g a := fun e => (mem_sdiff.mp hx).2 (e ▸ vm f _)
  have hyg (a : ℕ) : y ≠ g a := fun e => (mem_sdiff.mp hy).2 (e ▸ vm f _)
  have hzg (a : ℕ) : z ≠ g a := fun e => (mem_sdiff.mp hz).2 (e ▸ vm f _)
  apply cycle_of_seq p
  · intro a _
    unfold p
    split_ifs
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hz).1
    · exact (mem_sdiff.mp hy).1
    · exact hf.mem _
  · intro a b ha hb he
    unfold p at he
    split_ifs at he <;> first
      | omega
      | exact (hne he).elim | exact (hne he.symm).elim
      | exact (hxz.ne he).elim | exact (hxz.ne he.symm).elim
      | exact (hyz.ne he).elim | exact (hyz.ne he.symm).elim
      | exact (hxg _ he).elim | exact (hxg _ he.symm).elim
      | exact (hyg _ he).elim | exact (hyg _ he.symm).elim
      | exact (hzg _ he).elim | exact (hzg _ he.symm).elim
      | skip
    have h := turn_inj i (a := a-1) (b := b-1) (by omega) (by omega)
      (by omega) (by omega) (hf.inj he)
    omega
  · intro a ha
    by_cases h : a < 3
    · interval_cases a
      · exact hxz
      · exact hyz.symm
      · have he : turn i 2 = step (step i) := turn_step i 1
        change G.Adj y (f (turn i 2))
        rwa [he]
    · have hp (b : ℕ) (hb : 3 ≤ b) : p b = f (turn i (b-1)) := by
        unfold p g
        split_ifs <;> first | rfl | omega
      rw [hp a (by omega), hp (a+1) (by omega), Nat.add_sub_cancel,
        show turn i a = step (turn i (a-1)) by rw [← turn_step, Nat.sub_add_cancel (by omega)]]
      exact hf.adj _
  · have hp : p (L+1) = f i := by
      simp [p, g, show L ≠ 0 by omega, show L ≠ 1 by omega, turn_last]
    rw [hp]
    exact hi.symm

theorem unit_unique (hf : Cyc G S f) (hn : ¬ HasC G S (L+2))
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hne : x ≠ y) (i j : Fin L)
    (hxi : G.Adj x (f i)) (hyi : G.Adj y (f (step i))) (hxj : G.Adj x (f j))
    (hyj : G.Adj y (f (step j))) : i = j := by
  by_contra h
  exact hn (two_cuts hf hx hy hne i j h true hxi hyj hxj hyi)

end Packing

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : ℕ} {f : Fin L → V}

theorem pack_graph_of_no (hf : Cyc G S f) (hn : ¬ HasC G S (L+2)) :
    ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      packThreshold L ≤ deg G (verts f) x → packThreshold L ≤ deg G (verts f) y →
      Disjoint ((S \ verts f).filter (G.Adj x)) ((S \ verts f).filter (G.Adj y)) := by
  apply pack_graph hf
  · exact fun _ hx _ hy hne => Packing.unit_unique hf hn hx hy hne
  · intro x hx y hy hne i j hxi hxi' hyj hyj'
    by_contra h
    exact hn (Packing.two_cuts hf hx hy hne i j h false hxi hyj' hxi' hyj)
  · intro x hx y hy hne z hz hxz hyz i hi hj
    exact hn (Packing.two_step hf hx hy hne hz hxz hyz i hi hj)

/-- The unit shift preserves the second contact count. Its intersection
with the first contact set has at most one position. -/
theorem pair_graph_of_no (hf : Cyc G S f) (hn : ¬ HasC G S (L+2)) :
    ∀ x ∈ S \ verts f, ∀ y ∈ S \ verts f, x ≠ y →
      deg G (verts f) x + deg G (verts f) y ≤ L + 1 := by
  intro x hx y hy hne
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (step i))
  have hs : Function.Injective (@step L) := by
    intro i j h
    have he : Nat.ModEq L (i.val + 1) (j.val + 1) := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.add_right_cancel' 1 he).eq_of_lt_of_lt i.isLt j.isLt)
  have hA : A.card = deg G (verts f) x := (deg_image G f hf.inj univ x).symm
  have hB : B.card = deg G (verts f) y := by
    rw [verts, deg_image G f hf.inj]
    refine card_bij (fun i _ => step i) ?_ (fun _ _ _ _ he => hs he) ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro j hj
      obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hs j
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
  have hc : (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ia,ib⟩ := mem_inter.mp hi
    obtain ⟨ja,jb⟩ := mem_inter.mp hj
    exact Packing.unit_unique hf hn hx hy hne i j (mem_filter.mp ia).2 (mem_filter.mp ib).2
      (mem_filter.mp ja).2 (mem_filter.mp jb).2
  have hu : (A ∪ B).card ≤ L := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [← hA, ← hB, ← card_union_add_card_inter]
  exact Nat.add_le_add hu hc

#print axioms pack_graph_of_no
#print axioms pair_graph_of_no
end Even556
