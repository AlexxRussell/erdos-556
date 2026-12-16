module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C7Base
public import Erdos556Lib.C7NoC8AndKopylov
public import Erdos556Lib.C7C8Bridge

@[expose] public section

open Finset SimpleGraph

namespace R3OddSmall

/-- The sparse branch, by deleting a low-degree vertex before choosing a cycle. -/
theorem c7_no44_le_M14 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hcard : S.card ≤ 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (hno44 : ¬ HasK44Minus2e G S)
    (halpha : ∀ I : Finset V, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    edgeCount G S ≤ M14 S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst n
    by_cases h8 : cycleGraph 8 ⊑ G.induce (S : Set V)
    · have size : 8 ≤ S.card := by
        obtain ⟨f⟩ := h8
        simpa using Fintype.card_le_of_injective _ f.injective
      have sub : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card := by
        intro T ts lt
        refine ih _ lt T (by omega) ?_ ?_ (fun I it => halpha I (it.trans ts)) rfl
        · rintro ⟨f⟩
          refine h7 ⟨⟨⟨fun i => ⟨(f i).1, ts (f i).2⟩, fun h => f.toHom.map_rel h⟩, ?_⟩⟩
          intro i j e
          exact f.injective (Subtype.ext (congrArg (fun x : (S : Set V) => x.1) e))
        · rintro ⟨A,B,at',bt,d,a,b,e⟩
          exact hno44 ⟨A,B,at'.trans ts,bt.trans ts,d,a,b,e⟩
      by_cases low : ∃ u ∈ S, degIn G S u ≤ M14 S.card - M14 (S.card-1)
      · obtain ⟨u,hu,du⟩ := low
        have h := sub (S.erase u) (erase_subset ..) (card_erase_lt_of_mem hu)
        rw [card_erase_of_mem hu] at h
        have mono : M14 (S.card-1) ≤ M14 S.card := by
          set n := S.card
          interval_cases n <;> decide
        rw [edgeCount_erase G hu]
        omega
      exact c7_has_c8_le_M14 G S size hcard h7 hno44 halpha sub
        (fun x hx => Nat.lt_of_not_ge fun he => low ⟨x,hx,he⟩) h8
    exact c7_c8_free_le_M14 G S hcard h7 h8


end R3OddSmall
