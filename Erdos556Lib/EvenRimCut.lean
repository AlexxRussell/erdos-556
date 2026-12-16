module

public import Erdos556Lib.EvenIncidence
public import Erdos556Lib.EvenBridge

@[expose] public section

/-! Convert weighted tests on selected cycle positions into graph cuts. -/
open SimpleGraph Finset
namespace Even556.Small

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S E : Finset V} {m : ℕ} {g : Fin m → V}

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma rim_inj (c : Cyc G S g) (hm : 0 < m) {R : Finset ℕ} (hR : R ⊆ range m) :
    Set.InjOn (Witness.start g hm) R := by
  intro i hi j hj he
  exact (Witness.bare c hm).inj i (mem_range.mp (hR hi)) j (mem_range.mp (hR hj)) he

theorem rim_degree (c : Cyc G S g) (hm : 0 < m) {R : Finset ℕ} (hR : R ⊆ range m) (x : V) :
    deg G (R.image (Witness.start g hm)) x =
      ((Witness.mask G (Witness.start g hm) m x) ∩ R).card := by
  rw [deg, filter_image, card_image_of_injOn
    ((rim_inj c hm hR).mono (Finset.coe_subset.mpr (filter_subset _ _)))]
  congr 1
  ext i
  simp only [Witness.mask, mem_filter, mem_inter]
  exact ⟨fun h => ⟨⟨hR h.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

/-- Use the selected rim positions as the test set. The internal bound
counts the rim, chords touching the set, chords wholly inside it, and
incidences with selected exterior vertices. -/
theorem rimCut (c : Cyc G S g) (hm : 0 < m) {R : Finset ℕ} (hR : R ⊆ range m)
    {p : Cut} {touch inner sel : ℕ} (sz : R.card = p.size)
    (hi : 2 * R.card + touch + inner + sel ≤ p.inside)
    (ht : ((Witness.chords G (Witness.start g hm) m).filter
      (fun e => e.1 ∈ R ∨ e.2 ∈ R)).card ≤ touch)
    (hi' : ((Witness.chords G (Witness.start g hm) m).filter
      (fun e => e.1 ∈ R ∧ e.2 ∈ R)).card ≤ inner)
    (hs : crossEdges G E (R.image (Witness.start g hm)) ≤ sel)
    (hd : Disjoint (verts g) E)
    (cost : ∀ x ∈ S \ (verts g ∪ E), p.c * deg G (verts g) x +
      p.z * ((Witness.mask G (Witness.start g hm) m x) ∩ R).card ≤ p.cost) :
    Represents G S (verts g) E p := by
  refine ⟨R.image (Witness.start g hm), ?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i _ => mem_union_left _ (vm g _)
  · rw [card_image_of_injOn (rim_inj c hm hR), sz]
  · rw [crossEdges_union_right G hd, crossEdges_comm G _ E]
    have hc := Witness.chord_incidence c hm hR
    exact (Nat.add_le_add (hc.trans (Nat.add_le_add (Nat.add_le_add_left ht _) hi')) hs).trans hi
  · intro x hx
    rw [rim_degree c hm hR]
    exact cost x hx

end Even556.Small
