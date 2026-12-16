module

public import Erdos556Lib.EvenWitnessChords
public import Erdos556Lib.EvenWitnessMasks

@[expose] public section

/-! The one-selected-vertex certificate. The triples are (first degree, chord
bound, remaining degree bound). The witness for the degree bound may be used
for any number of unused vertices, including another copy of the same mask. -/

open SimpleGraph Finset
namespace Even556.Witness

def One (k m q : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {g : Fin m → V} {x : V} (hm : 0 < m),
    Cyc G S g → NoShorter G S k m → x ∈ S \ verts g → q < deg G (verts g) x →
    ∃ (g' : Fin m → V) (h r : ℕ), Cyc G S g' ∧ verts g' = verts g ∧
      (deg G (verts g) x,h,r) ∈ rows ∧ (chords G (start g' hm) m).card ≤ h ∧
      ∀ y ∈ S \ verts g, y ≠ x → deg G (verts g) y ≤ deg G (verts g) x → deg G (verts g) y ≤ r

def Selected (k m A a h r : ℕ) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {f : ℕ → V},
    Realizes G S m [A] f → NoShorter G S k m →
    (chords G f m).card ≤ h ∧
      ∀ x, Fresh S (m+1) f x → (mask G f m x).card ≤ a → (mask G f m x).card ≤ r

theorem selected_of_checks {k m A a h r : ℕ} {b : Blocks} {tr : Tree} {paths : List Row}
    (hc : chordCheck k m [A] h (fun _ => true) b tr = true)
    (hp : masks k m [A] m paths (fun L => decide (L.length ≤ a → L.length ≤ r)) = true) :
    Selected k m A a h r := by
  intro V G _ S f re no
  refine ⟨chord_bound re no hc, ?_⟩
  intro x hx
  obtain ⟨L,nd,hm,ok⟩ := masks_sound re no hp hx
  rw [← hm,List.toFinset_card_of_nodup nd]
  exact of_decide_eq_true ok

end Even556.Witness
