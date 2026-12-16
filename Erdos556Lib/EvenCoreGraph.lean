module

public import Erdos556Lib.EvenPositions
public import Erdos556Lib.EvenExterior
public import Erdos556Lib.EvenSuffix

@[expose] public section

/-! Reduction to a split at a single vertex or a shortest long even cycle. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k n : ℕ} {P : List V} {f : Fin n → V}

/-- One edge suffices to seed the maximum. A length-two cyclic enumeration
is used only here, never as a graph copy or a long cycle. -/
private lemma seed (hk : 3 ≤ k) (hn : 2*k ≤ S.card) (hd : ∀ x ∈ S, k ≤ deg G S x) :
    HasC G S 2 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter (G.Adj x)).card from
    lt_of_lt_of_le (by omega) (hd x hx))
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  let g (i : Fin 2) := if i.val = 0 then x else y
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all only [g,Fin.zero_eta,Fin.isValue,
      Fin.val_zero, ite_true, one_ne_zero, ite_false, e.ne,e.ne.symm]
  · intro i
    unfold g
    split <;> assumption
  · intro i
    fin_cases i
    · exact e
    · exact e.symm

private theorem find_peak (hk : 3 ≤ k) (hn : 2*k ≤ S.card)
    (hd : ∀ x ∈ S, k ≤ deg G S x)
    (absent : ∀ t, 2*k ≤ t → Even t → ¬ HasC G S t) :
    ∃ n, ∃ f : Fin n → V, Peak G S k f := by
  classical
  let A := (range (S.card + 1)).filter (HasC G S)
  have memA (m : ℕ) (c : HasC G S m) : m ∈ A := by
    obtain ⟨g,hg⟩ := c
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hg.le),g,hg⟩
  have ha := memA 2 (seed hk hn hd)
  have ne : A.Nonempty := ⟨2,ha⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp (A.max'_mem ne)).2
  exact ⟨_, f, hf, A.le_max' _ ha, hk, fun m h => A.le_max' m (memA m h), absent⟩

/-- Following P to its last vertex and taking one more edge to the cycle. -/
private theorem return_ear [NeZero n] (h : Peak G S k f) (hp : Leaves G S (verts f) P)
    (ne : P ≠ []) (ha : P.head ne = f 0)
    (i : Fin n) (hi : i ≠ 0) (adj : G.Adj (P.getLast ne) (f i)) :
    OnEar G S (verts f) (f 0) (f i) P.length := by
  have len := hp.len
  rw [List.head_eq_getElem_zero] at ha
  have off : f i ∉ P := fun hm => hi (h.inj ((hp.outside _ hm (vm f i)).trans ha))
  refine ⟨P ++ [f i], hp.path.snoc ne adj off,?_,by simp; omega,by simp,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hp.mem x hx
    rw [List.mem_singleton.mp hx]
    exact h.mem i
  · rw [List.getElem_append_left (by omega)]
    exact ha
  · rw [← List.getLast_eq_getElem (by simp)]
    simp
  intro t ht ht' hm
  simp only [List.length_append, List.length_singleton] at ht'
  rw [List.getElem_append_left (by omega)] at hm
  have eq := hp.outside P[t] (List.getElem_mem _) hm
  have := hp.path.1.getElem_inj_iff.mp eq
  omega

/-- If x has a cycle neighbour other than the start, the whole path is
short and the reflected count puts its degree strictly below k. -/
private theorem terminal_neighbours [NeZero n] (h : Peak G S k f)
    (hp : Leaves G S (verts f) P) (ne : P ≠ []) (ha : P.head ne = f 0)
    (hd : k ≤ deg G S (P.getLast ne))
    (sat : ∀ v ∈ S, G.Adj (P.getLast ne) v → v ∈ P ∨ v ∈ verts f) :
    ∀ v ∈ S, G.Adj (P.getLast ne) v → v ∈ P := by
  let x := P.getLast ne
  have xm : x ∈ P := List.getLast_mem ne
  have len := hp.len
  have ho : x ∉ verts f := by
    intro hx
    have eq := hp.outside x xm hx
    unfold x at eq
    rw [List.getLast_eq_getElem] at eq
    have := hp.path.1.getElem_inj_iff.mp eq
    omega
  have ear := return_ear h hp ne ha
  intro v hv adj
  by_contra off
  obtain ⟨i,_,rfl⟩ := mem_image.mp ((sat _ hv adj).resolve_left off)
  have hi : i ≠ 0 := by
    rintro rfl
    exact off (ha ▸ List.head_mem ne)
  have short := h.short (vm f 0) (vm f i) (ear i hi adj)
  let A := univ.filter fun j : Fin n => j ≠ 0 ∧ G.Adj x (f j)
  have bound : A.card ≤ k-P.length := h.positions (hp.mem _ xm) ho ear
  have sub : S.filter (G.Adj x) ⊆ P.toFinset.erase x ∪ A.image f := by
    intro y hy
    obtain ⟨ys,xy⟩ := mem_filter.mp hy
    by_cases yp : y ∈ P
    · exact mem_union_left _ (mem_erase.mpr ⟨xy.ne.symm,List.mem_toFinset.mpr yp⟩)
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((sat _ ys xy).resolve_left yp)
    have hj : j ≠ 0 := by
      rintro rfl
      exact yp (ha ▸ List.head_mem ne)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj,xy⟩))
  have low := (hd.trans (card_le_card sub)).trans (card_union_le _ _)
  rw [card_erase_of_mem (List.mem_toFinset.mpr xm),List.toFinset_card_of_nodup hp.path.1,
    card_image_of_injective _ h.inj] at low
  omega

theorem long_even (hc : TwoOn G S) (hk : 3 ≤ k) (hn : 2*k ≤ S.card)
    (he : (k-1)*S.card < edges G S) (hd : ∀ x ∈ S, k ≤ deg G S x) :
    ∃ m, 2*k ≤ m ∧ Even m ∧ HasC G S m := by
  by_contra! absent
  obtain ⟨n,f,h⟩ := find_peak hk hn hd absent
  have size := h.size
  let : NeZero n := ⟨by omega⟩
  obtain ⟨P,hp,ne,sat⟩ := longest_leaving hc h.sub ⟨_,vm f 0⟩ (h.not_spanning hn he)
  have head : P.head ne ∈ verts f := by rw [List.head_eq_getElem_zero]; exact hp.start
  obtain ⟨g,hg,eg,vg⟩ := h.rotate _ head
  rw [← vg] at hp sat head
  have dx := hd (P.getLast ne) (hp.mem _ (List.getLast_mem ne))
  have onPath := terminal_neighbours hg hp ne eg.symm dx sat
  have sz : 2 ≤ (verts g).card := by rw [vc hg.inj]; exact size
  have out (v : V) (hv : v ∈ P) (hv' : v ∈ verts g) : v = P.head ne :=
    (hp.outside v hv hv').trans (List.head_eq_getElem_zero ne).symm
  obtain ⟨L,p,s,l,a,b,inside⟩ := suffix_ear
    hc hg.sub sz hk hp.path hp.mem head out ne rfl rfl dx onPath
  have e : OnEar G S (verts g) L[0] L[L.length-1] (L.length-1) :=
    ⟨L,p,s,by omega,by omega,rfl,rfl,inside⟩
  have := hg.short a b e
  omega

/-- The two structural branches used by the induction on the order. -/
theorem long_step (hk : 3 ≤ k) (hn : 2*k ≤ S.card)
    (he : (k-1)*S.card < edges G S) (hd : ∀ x ∈ S, k ≤ deg G S x)
    (no : ¬ HasC G S (2*k)) :
    (∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card+B.card = S.card+1 ∧ edges G S = edges G A + edges G B) ∨
    (∃ m, ∃ f : Fin m → V, 2*k+2 ≤ m ∧ Even m ∧ Cyc G S f ∧
      ∀ j, 2*k ≤ j → j < m → Even j → ¬ HasC G S j) := by
  classical
  by_cases hc : TwoOn G S
  · right
    have ex := long_even hc hk hn he hd
    obtain ⟨le,ev,f,c⟩ := Nat.find_spec ex
    have ne : Nat.find ex ≠ 2*k := fun eq => no (eq ▸ (show HasC G S (Nat.find ex) from ⟨f,c⟩))
    refine ⟨_,f,?_,ev,c,fun j hj lt ej cj => Nat.find_min ex lt ⟨hj,ej,cj⟩⟩
    rw [Nat.even_iff] at ev
    omega
  exact .inl (separate (by omega) hc)

end Even556
