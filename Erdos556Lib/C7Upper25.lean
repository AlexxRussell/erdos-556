module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.C7StrongBridge
public import Erdos556Lib.C7NoC8AndKopylov
public import Erdos556Lib.C7Base
public import Erdos556Lib.C7DenseAnd44
public import Erdos556Lib.C7SparseM14

@[expose] public section

open SimpleGraph Finset

namespace R3OddSmall

theorem c7_free_edge_le_99 (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (h7 : ¬ (cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    edgeCount G univ ≤ 99 := by
  classical
  have free (T : Finset (Fin 25)) : ¬ (cycleGraph 7 ⊑ G.induce (T : Set (Fin 25))) := by
    rintro ⟨f⟩
    exact h7 ⟨(SimpleGraph.Embedding.induce _).toCopy.comp f⟩
  have hex (T : Finset (Fin 25)) := ex_c7_of_kopylov G (kopylov_c6 G) T (free T)
  have sp (T : Finset (Fin 25)) (no : ¬ HasK44Minus2e G T) : edgeCount G T ≤ M14 T.card :=
    c7_no44_le_M14 G T (by simpa using T.card_le_univ) (free T) no (fun I _ => halpha I)
  by_cases h55 : HasK55Minus3e G univ
  · exact c7_dense_55_le_99 G univ (by simp) h7 (fun I _ => halpha I) (fun T _ => hex T) h55
  by_cases h44 : HasK44Minus2e G univ
  · exact c7_44_seed_le_99 G univ (by simp) h7 (fun I _ => halpha I) h55
      (fun T _ => hex T) (fun T _ _ => sp T) h44
  have h := sp univ h44
  rw [card_univ, Fintype.card_fin] at h
  exact h

theorem r3_c7_upper_bound_25 :
    ∀ c : Fin 3 → SimpleGraph (Fin 25),
      IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c →
      ∃ i : Fin 3, cycleGraph 7 ⊑ c i := by
  classical
  intro c hcol
  by_contra no
  have free : ∀ i, ¬ (cycleGraph 7 ⊑ c i) := fun i hi => no ⟨i,hi⟩
  obtain ⟨i, hi⟩ := exists_dense_colour 25 c ((isEdgeColouring_top_iff c).mp hcol).1
  have h := c7_free_edge_le_99 (c i) (free i) (c7_strong_bridge_alpha_le_9 c hcol free i)
  rw [edgeCount_univ] at h
  omega

theorem r3_c7_eq_25 : multicolourRamsey (cycleGraph 7) 3 = 25 :=
  r3_odd_eq_of_upper 3 (by decide) r3_c7_upper_bound_25

theorem referee_raw_r3_c7_upper
    (f : Fin 25 → Fin 25 → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 7 → Fin 25),
      Function.Injective v ∧
      ∀ i : Fin 7, f (v i) (v (i + 1)) = col := by
  obtain ⟨col,v,inj,step⟩ :=
    referee_raw_r3_odd_upper_of_upper 3 (by decide) r3_c7_upper_bound_25 f hsym
  exact ⟨col,v,inj,fun i => (step i).2⟩

theorem referee_raw_r3_c7_lower :
    ∃ f : Fin 24 → Fin 24 → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin 7 → Fin 24),
        Function.Injective v →
        ∃ i : Fin 7, f (v i) (v (i + 1)) ≠ col := by
  obtain ⟨f,sym,free⟩ := referee_raw_r3_odd_lower 3 (by decide)
  refine ⟨f,sym,fun col v inj => ?_⟩
  obtain ⟨i,h⟩ := free col v inj
  have ne : ∀ j : Fin 7, j ≠ j+1 := by decide
  exact ⟨i,fun e => h ⟨fun eq => ne i (inj eq),e⟩⟩


end R3OddSmall
