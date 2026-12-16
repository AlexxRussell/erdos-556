module

public import Erdos556Lib.R3EvenAllAssembly
public import Erdos556Lib.R3EvenSmall
public import Erdos556Lib.R3EvenTail

@[expose] public section

open SimpleGraph

namespace R3EvenAllMain

theorem erdos_556_all_even_upper (k : ℕ) (hk : 2 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k - 3)))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k - 3))) c) :
    ∃ i : Fin 3, cycleGraph (2 * k) ⊑ c i :=
  erdos_556_all_even_upper_of_bounds Even556.small_bound Even556.tail_bound k hk c hcol

theorem erdos_556_all_even (k : ℕ) (hk : 2 ≤ k) :
    multicolourRamsey (cycleGraph (2 * k)) 3 ≤ 8 * k - 3 :=
  erdos_556_all_even_of_bounds Even556.small_bound Even556.tail_bound k hk

theorem erdos_556_all_even_n (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 :=
  erdos_556_all_even_n_of_bounds Even556.small_bound Even556.tail_bound n hn he

theorem referee_raw_erdos_556_all_even (k : ℕ) (hk : 2 ≤ k)
    (f : Fin (8 * k - 3) → Fin (8 * k - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin (2 * k) → Fin (8 * k - 3)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_erdos_556_all_even_of_upper k hk (erdos_556_all_even_upper k hk) f hsym


end R3EvenAllMain
