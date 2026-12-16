import ErdosGallaiC9
import AstraThm2
import AstraThm3

/-!
# Piece 1 (100% Unconditional): `ex(33, {C_9, C_{10}}) ≤ 175`, Mono-`C_{10}`, and `C_{10}` Dichotomy

Links `R3C9ErdosGallai.erdos_gallai_c9` into `R3C9Thm2` so all Piece 1 theorems are
100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
-/

namespace R3C9Piece1

open SimpleGraph

theorem ex_33_c9_c10_le_175_uncond
    (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno10 : ¬ (cycleGraph 10 ⊑ G)) :
    G.edgeFinset.card ≤ 175 :=
  R3C9Thm2.ex_33_c9_c10_le_175 R3C9ErdosGallai.erdos_gallai_c9 G hno9 hno10

theorem exists_mono_c10_in_k33_uncond
    (c : Fin 3 → SimpleGraph (Fin 33)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i)) :
    ∃ i : Fin 3, 176 ≤ (c i).edgeFinset.card ∧ cycleGraph 10 ⊑ c i :=
  R3C9Thm2.exists_mono_c10_in_k33 R3C9ErdosGallai.erdos_gallai_c9 c hcov hno9

theorem density_boost_uncond
    (c : Fin 3 → SimpleGraph (Fin 33)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) :
    ((∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 2)) →
      200 ≤ (c 0).edgeFinset.card ∨ 200 ≤ (c 1).edgeFinset.card) ∧
    ((∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 1)) → (∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 2)) →
      272 ≤ (c 0).edgeFinset.card) :=
  R3C9Thm2.density_boost_of_small_circumference R3C9ErdosGallai.erdos_gallai_c9 c hcov

#print axioms ex_33_c9_c10_le_175_uncond
#print axioms exists_mono_c10_in_k33_uncond
#print axioms density_boost_uncond

end R3C9Piece1
