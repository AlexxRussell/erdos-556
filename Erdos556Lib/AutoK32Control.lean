module

public import Mathlib

@[expose] public section

open SimpleGraph

namespace AutoR3C9

def N : ℕ := 32

def colRows : Array (Array (Fin 3)) := #[
  #[0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0]
]

def witnessCol (u v : Fin N) : Fin 3 :=
  (colRows.getD u.val #[]).getD v.val 0

lemma witnessCol_symm : ∀ u v : Fin N, witnessCol u v = witnessCol v u := by decide

def witnessGraph (i : Fin 3) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ witnessCol u v = i
  symm := ⟨fun u v h => ⟨h.1.symm, (witnessCol_symm u v).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cycleGraph9_adj_step (a b : Fin 9)
    (h : (a - b : Fin 9) = 1 ∨ (b - a : Fin 9) = 1) : (cycleGraph 9).Adj a b := by
  simpa [cycleGraph_adj] using h

theorem not_copy_c9_of_bipartite {G : SimpleGraph (Fin N)}
    (f : Fin N → Bool) (hbip : ∀ u v : Fin N, G.Adj u v → f u ≠ f v) :
    ¬ (cycleGraph 9 ⊑ G) := by
  rintro ⟨φ⟩
  have hstep : ∀ (a b : Fin 9), (b - a : Fin 9) = 1 → f (φ a) ≠ f (φ b) :=
    fun a b h => hbip _ _ (φ.toHom.map_rel (cycleGraph9_adj_step a b (Or.inr h)))
  have hne2 : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  have h02 := hne2 _ _ _ (hstep 0 1 (by decide)) (hstep 1 2 (by decide))
  have h24 := hne2 _ _ _ (hstep 2 3 (by decide)) (hstep 3 4 (by decide))
  have h46 := hne2 _ _ _ (hstep 4 5 (by decide)) (hstep 5 6 (by decide))
  have h68 := hne2 _ _ _ (hstep 6 7 (by decide)) (hstep 7 8 (by decide))
  exact hstep 8 0 (by decide) (h02.trans (h24.trans (h46.trans h68))).symm

theorem not_copy_c9_of_small_components {G : SimpleGraph (Fin N)} {K : ℕ}
    (comp : Fin N → Fin K) (hcomp : ∀ u v : Fin N, G.Adj u v → comp u = comp v)
    (hsize : ∀ k : Fin K, (Finset.univ.filter (fun v : Fin N => comp v = k)).card < 9) :
    ¬ (cycleGraph 9 ⊑ G) := by
  rintro ⟨φ⟩
  have hstep : ∀ (a b : Fin 9), (b - a : Fin 9) = 1 → comp (φ a) = comp (φ b) :=
    fun a b h => hcomp _ _ (φ.toHom.map_rel (cycleGraph9_adj_step a b (Or.inr h)))
  have h01 := hstep 0 1 (by decide); have h12 := hstep 1 2 (by decide)
  have h23 := hstep 2 3 (by decide); have h34 := hstep 3 4 (by decide)
  have h45 := hstep 4 5 (by decide); have h56 := hstep 5 6 (by decide)
  have h67 := hstep 6 7 (by decide); have h78 := hstep 7 8 (by decide)
  have hall : ∀ i : Fin 9, comp (φ i) = comp (φ 0) := by intro i; fin_cases i <;> simp_all
  have hsub : (Finset.univ.image (fun i : Fin 9 => φ.toHom i)) ⊆
      Finset.univ.filter (fun v : Fin N => comp v = comp (φ 0)) := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩
  have hcard : (Finset.univ.image (fun i : Fin 9 => φ.toHom i)).card = 9 := by
    rw [Finset.card_image_of_injective _ φ.injective]; simp
  have hle := Finset.card_le_card hsub; have hlt := hsize (comp (φ 0)); omega

def bipCert0 : Array Bool := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
lemma c9_free_0 : ¬ (cycleGraph 9 ⊑ witnessGraph 0) := by
  apply not_copy_c9_of_bipartite (fun u => bipCert0.getD u.val false)
  dsimp [witnessGraph]; decide

def bipCert1 : Array Bool := #[false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true]
lemma c9_free_1 : ¬ (cycleGraph 9 ⊑ witnessGraph 1) := by
  apply not_copy_c9_of_bipartite (fun u => bipCert1.getD u.val false)
  dsimp [witnessGraph]; decide

def compCert2 : Array (Fin 4) := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]
lemma c9_free_2 : ¬ (cycleGraph 9 ⊑ witnessGraph 2) := by
  apply not_copy_c9_of_small_components (K := 4) (fun u => compCert2.getD u.val 0)
  · dsimp [witnessGraph]; decide
  · decide

theorem witness_c9_free :
    (∀ u v : Fin N, u ≠ v → ∃ i : Fin 3, (witnessGraph i).Adj u v) ∧
    (∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ witnessGraph i)) := by
  refine ⟨fun u v hne => ⟨witnessCol u v, hne, rfl⟩, fun i => ?_⟩
  fin_cases i
  · exact c9_free_0
  · exact c9_free_1
  · exact c9_free_2


end AutoR3C9
