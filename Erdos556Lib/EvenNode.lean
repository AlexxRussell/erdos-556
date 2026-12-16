module

public import Erdos556Lib.EvenBridge
public import Erdos556Lib.EvenIncidence

@[expose] public section

open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

abbrev Lab := List ℕ
abbrev Masks := List Lab
def traffic (T : Masks) : ℕ := (T.map List.length).sum
def hits (R A : Lab) := (A.filter R.contains).length
def hitSum (R : Lab) (T : Masks) := (T.map (hits R)).sum

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S E : Finset V} {k m : ℕ} {g : Fin m → V} {hm : 0 < m} {T : Masks}
  {f : ℕ → V} {x : V}

lemma hits_eq {A : Lab} (R : Lab) (nd : A.Nodup) :
    hits R A = (A.toFinset ∩ R.toFinset).card := by
  have e : (A.filter R.contains).toFinset = A.toFinset ∩ R.toFinset := by ext; simp
  rw [← e,List.toFinset_card_of_nodup (nd.filter _)]
  rfl

/-- Invariant for appending any number of exterior vertices. T remembers the
actual masks, not just lower bounds on the fixed edges in the witness. -/
structure Node (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (g : Fin m → V) (hm : 0 < m) (E : Finset V) (T : Masks) (f : ℕ → V) : Prop where
  cyc : Cyc G S g
  re : Witness.Realizes G S m (T.map Witness.encode) f
  same : ∀ i < m, f i = Witness.start g hm i
  sub : verts g ∪ E ⊆ S
  disj : Disjoint (verts g) E
  count : E.card = T.length
  full : (range (m+T.length)).image f = verts g ∪ E
  value : crossEdges G E (verts g) = traffic T
  contact : ∀ R : Lab, crossEdges G E (R.toFinset.image (Witness.start g hm)) ≤ hitSum R T
    ∨ ¬ R.toFinset ⊆ range m

theorem rootNode (c : Cyc G S g) (hm : 0 < m) :
    Node G S g hm ∅ [] (Witness.start g hm) where
  cyc := c
  re := Witness.bare c hm
  same := fun _ _ => rfl
  sub := by simpa using c.sub
  disj := by simp
  count := rfl
  full := by simp [Witness.start_image]
  value := by simp [crossEdges,traffic]
  contact := by simp [crossEdges,hitSum]

theorem Node.fresh (h : Node G S g hm E T f) (hx : x ∈ S \ (verts g ∪ E)) :
    Witness.Fresh S (m+(T.map Witness.encode).length) f x := by
  refine ⟨(mem_sdiff.mp hx).1,?_⟩
  intro i hi e
  rw [List.length_map] at hi
  apply (mem_sdiff.mp hx).2
  rw [← h.full,e]
  exact mem_image_of_mem _ (mem_range.mpr hi)

theorem Node.chords (h : Node G S g hm E T f) :
    Witness.chords G f m = Witness.chords G (Witness.start g hm) m := by
  ext e
  simp only [Witness.chords,mem_filter,mem_product,mem_range]
  exact and_congr_right fun hi => by rw [h.same _ hi.1,h.same _ hi.2]

theorem Node.mask (h : Node G S g hm E T f) (x : V) :
    Witness.mask G f m x = Witness.mask G (Witness.start g hm) m x := by
  ext i
  simp only [Witness.mask,mem_filter,mem_range]
  exact and_congr_right fun hi => by rw [h.same _ hi]

theorem Node.grow (h : Node G S g hm E T f) (hx : x ∈ S \ (verts g ∪ E))
    {A : Lab} (nd : A.Nodup) (ha : A.toFinset = Witness.mask G f m x) :
    Node G S g hm (insert x E) (T ++ [A]) (Witness.push (m+T.length) f x) := by
  obtain ⟨xs,nf⟩ := mem_sdiff.mp hx
  obtain ⟨xf,xe⟩ := not_or.mp (fun h' => nf (mem_union.mpr h'))
  have he := ha.trans (h.mask x)
  have one (B : Finset V) : crossEdges G (insert x E) B = crossEdges G E B + deg G B x := by
    rw [crossEdges_eq_sum_deg,sum_insert xe,crossEdges_eq_sum_deg,add_comm]
  constructor
  · exact h.cyc
  · simpa only [List.map_append,List.map_cons,List.map_nil,List.length_map] using
      h.re.snoc_mask (h.fresh hx) ha
  · intro i hi
    rw [Witness.push,if_pos (show i < m+T.length by omega),h.same _ hi]
  · rw [union_insert]
    exact insert_subset xs h.sub
  · exact disjoint_insert_right.mpr ⟨xf,h.disj⟩
  · rw [card_insert_of_notMem xe,h.count,List.length_append,List.length_singleton]
  · rw [List.length_append,List.length_singleton,← Nat.add_assoc,range_add_one,image_insert]
    have old : (range (m+T.length)).image (Witness.push (m+T.length) f x) =
        (range (m+T.length)).image f :=
      image_congr fun i hi => if_pos (mem_range.mp hi)
    rw [old,h.full,union_insert]
    simp [Witness.push]
  · rw [one,h.value,← Witness.mask_card h.cyc hm,← he,List.toFinset_card_of_nodup nd]
    simp [traffic]
  · intro R
    by_cases hr : R.toFinset ⊆ range m
    · left
      have prior := (h.contact R).resolve_right (not_not.mpr hr)
      have eq : deg G (R.toFinset.image (Witness.start g hm)) x = hits R A := by
        rw [hits_eq R nd,he]
        unfold deg
        rw [filter_image,card_image_of_injOn]
        · congr 1
          ext i
          simp only [mem_filter,Witness.mask,mem_inter]
          exact ⟨fun a => ⟨⟨hr a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
        · intro i hi j hj e
          rw [Witness.start_lt _ _ (mem_range.mp (hr (mem_filter.mp hi).1)),Witness.start_lt _ _ (mem_range.mp (hr (mem_filter.mp hj).1))] at e
          exact congrArg Fin.val (h.cyc.inj e)
      rw [one,eq]
      simpa [hitSum] using Nat.add_le_add_right prior (hits R A)
    · exact .inr hr

end Even556.Small
