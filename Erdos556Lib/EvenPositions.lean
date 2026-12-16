module

public import Erdos556Lib.EvenCycle

@[expose] public section

/-! Neighbour counts on the longest cycle, in coordinates based at one vertex. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n k : ℕ} {f : Fin n → V}

lemma edge_ear {C : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (adj : G.Adj x y) :
    OnEar G S C x y 1 := by
  refine ⟨[x,y], by simp [IsSimplePath,adj.ne,adj], by simp [hx,hy],
    by simp,rfl,rfl,rfl,?_⟩
  intro t ht ht'
  simp only [List.length_cons,List.length_nil] at ht'
  omega

lemma detour_ear {x : V} (hx : x ∈ S) (ho : x ∉ verts f) (c : Cyc G S f)
    {i j : Fin n} (ne : i ≠ j) (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    OnEar G S (verts f) (f i) (f j) 2 := by
  have ne' : f i ≠ f j := fun e => ne (c.inj e)
  refine ⟨[f i,x,f j], by simp [IsSimplePath,hi.ne.symm,ne',hj.ne,hi.symm,hj],
    by simp [hx,c.mem],by simp,rfl,rfl,rfl,?_⟩
  intro t ht ht'
  simp only [List.length_cons,List.length_nil] at ht'
  have : t = 1 := by omega
  subst t
  exact ho

namespace Peak
variable [DecidableRel G.Adj] (h : Peak G S k f)
include h

/-- On a spanning odd cycle the odd arc of each incident edge has one of
k-1 lengths. Record its direction by choosing between two disjoint ranges. -/
theorem spanning_deg (hn : 2*k ≤ n) (x : V) (hx : x ∈ verts f) :
    deg G (verts f) x ≤ 2 * (k-1) := by
  have hn' := h.odd hn
  have hk := h.base
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g,hg,rfl,e⟩ := h.rotate x hx
  rw [← e, verts, deg_image G g hg.inj]
  let A := univ.filter fun i => G.Adj (g 0) (g i)
  let code (i : Fin n) := if i.val % 2 = 1 then i.val / 2 else (k-1) + (n-i.val)/2
  have spec (i : Fin n) (hi : i ∈ A) :
      (i.val % 2 = 1 ∧ i.val ≤ 2*k-3) ∨
      (i.val % 2 = 0 ∧ (n-i.val) % 2 = 1 ∧ n-i.val ≤ 2*k-3) := by
    have adj := (mem_filter.mp hi).2
    have ne : i ≠ 0 := fun eq => adj.ne (congrArg g eq.symm)
    have pos : 0 < i.val := by have : (0 : Fin n).val = 0 := rfl; omega
    have ear := edge_ear (C := verts g) (hg.mem 0) (hg.mem i) adj
    obtain ⟨_,_,u,v⟩ := hg.bounds ear (.inl pos) (.inl (by simp)) pos
    omega
  rw [← card_range (2 * (k-1))]
  apply card_le_card_of_injOn code
  · intro i hi
    have := spec i hi
    rw [mem_coe,mem_range]
    unfold code
    split <;> omega
  intro i hi j hj eq
  have := spec i hi
  have := spec j hj
  unfold code at eq
  split_ifs at eq <;> exact Fin.ext (by omega)

theorem not_spanning (hn : 2*k ≤ S.card) (he : (k-1)*S.card < edges G S) :
    verts f ≠ S := by
  intro e
  have en : n = S.card := (vc h.inj).symm.trans (congrArg Finset.card e)
  have u := cut_bound G (A := verts f) (B := verts f) (h.spanning_deg (by omega))
  rw [e] at u
  change orderedEdgesIn G S ≤ _ at u
  rw [← double, show S.card * (2 * (k-1)) = 2 * ((k-1)*S.card) by ring] at u
  omega

/-- Count positions other than the start vertex at which the exterior path
can return. In the odd case, reflect the counterclockwise indices in the
interval of possible clockwise indices. -/
theorem positions [NeZero n] {x : V} {l : ℕ} (hx : x ∈ S) (ho : x ∉ verts f)
    (ear : ∀ i : Fin n, i ≠ 0 → G.Adj x (f i) →
      OnEar G S (verts f) (f 0) (f i) l) :
    (univ.filter fun i : Fin n => i ≠ 0 ∧ G.Adj x (f i)).card ≤ k-l := by
  let A := univ.filter fun i : Fin n => i ≠ 0 ∧ G.Adj x (f i)
  have spec (i : Fin n) (hi : i ∈ A) :
      l ≤ i.val ∧ l ≤ n-i.val ∧ ((l+i.val)%2 = 0 → l+i.val < 2*k) ∧
      ((l+(n-i.val))%2 = 0 → l+(n-i.val) < 2*k) := by
    obtain ⟨hne,adj⟩ := (mem_filter.mp hi).2
    have pos : 0 < i.val := by have : (0 : Fin n).val = 0 := rfl; omega
    exact h.bounds (ear i hne adj) (.inl pos) (.inl (by simp)) pos
  have gap (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A) (lt : i.val < j.val) :
      2 ≤ j.val-i.val ∧ ((2+(n-(j.val-i.val)))%2 = 0 → 2+(n-(j.val-i.val)) < 2*k) := by
    have e := detour_ear hx ho h.toCyc (by omega : i ≠ j)
      (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
    have hs := h.bounds e (.inl lt) (.inl rfl) (by omega)
    exact ⟨hs.1,hs.2.2.2⟩
  have injCount (code : Fin n → ℕ) (hr : ∀ i ∈ A, code i < k-l)
      (hne : ∀ i ∈ A, ∀ j ∈ A, i.val < j.val → code i ≠ code j) :
      A.card ≤ k-l := by
    rw [← card_range (k-l)]
    apply card_le_card_of_injOn code
    · exact fun i hi => mem_range.mpr (hr i hi)
    intro i hi j hj eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq'|gt
    · exact (hne i hi j hj lt eq).elim
    · exact eq'
    exact (hne j hj i hi gt eq.symm).elim
  by_cases hn : n < 2*k
  · apply injCount (fun i => (i.val-l)/2)
    · intro i hi
      have := spec i hi
      omega
    intro i hi j hj lt
    have := spec i hi
    have := gap i j hi hj lt
    omega
  have hn' := h.odd (by omega)
  let code (i : Fin n) := if (l+i.val)%2 = 0 then (i.val-l)/2
    else (2*k-2-l-(n-i.val))/2
  have code_spec (i : Fin n) (hi : i ∈ A) :
      code i < k-l ∧
        (l + 2 * code i = i.val ∨ l + 2 * code i + (n-i.val) = 2*k-2) := by
    have := spec i hi
    unfold code
    split <;> omega
  apply injCount code fun i hi => (code_spec i hi).1
  intro i hi j hj lt eq
  have u := (code_spec i hi).2
  have v := (code_spec j hj).2
  have g := gap i j hi hj lt
  have := h.base
  omega

end Peak
end Even556
