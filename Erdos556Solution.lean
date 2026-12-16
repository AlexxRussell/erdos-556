module

public import Erdos556Lib.Erdos556Main

@[expose] public section

namespace Erdos556Palomar

open SimpleGraph

theorem erdos_556 (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 :=
  Erdos556.erdos_556 n hn

theorem erdos_556_odd_eq (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 :=
  Erdos556Main.erdos_556_odd_eq n hn hodd

private theorem raw_upper_aux (n : ℕ) [NeZero n] (hn : 4 ≤ n)
    (f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)),
      Function.Injective v ∧
      ∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  let c : Fin 3 → SimpleGraph (Fin (4 * n - 3)) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun u v h => ⟨h.1.symm, (hsym v u).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have cover : (⊤ : SimpleGraph (Fin (4 * n - 3))) = ⨆ i, c i := by
    ext u v
    rw [top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨f u v, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  have disj : ∀ i j, i ≠ j → Disjoint (c i) (c j) := by
    intro i j hij
    exact SimpleGraph.disjoint_left.mpr fun _ _ hi hj => hij (hi.2.symm.trans hj.2)
  obtain ⟨col, ⟨φ⟩⟩ := Erdos556Main.erdos_556_upper_coloring n hn c ⟨cover, disj⟩
  refine ⟨col, fun i => φ i, φ.injective, ?_⟩
  intro i
  have step : (cycleGraph n).Adj i (i + 1) := by
    rw [cycleGraph_adj']
    exact Or.inr (by rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
  exact φ.toHom.map_rel step

theorem raw_upper_closed (n : ℕ) (hn : 4 ≤ n)
    (f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)),
      Function.Injective v ∧
      (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) ∧
      v ⟨n - 1, by omega⟩ ≠ v 0 ∧ f (v ⟨n - 1, by omega⟩) (v 0) = col := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨col, v, hinj, edges⟩ := raw_upper_aux n hn f hsym
  refine ⟨col, v, hinj, edges, ?_⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have wrap : last + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    change (n - 1 + 1) % n = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  simpa only [wrap] using edges last

theorem raw_odd_lower (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ f : Fin (4 * n - 4) → Fin (4 * n - 4) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin n → Fin (4 * n - 4)),
        Function.Injective v →
        (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False := by
  obtain ⟨k, rfl⟩ := hodd
  rw [show 4 * (2 * k + 1) - 4 = 8 * k by omega]
  exact OddTail556.referee_raw_odd_lower k (by omega)

end Erdos556Palomar
