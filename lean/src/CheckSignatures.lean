import AuditErdos556

/- Independent type ascriptions for lean --stdin. None of the statements
   below are obtained by copying a type out of the built environment. -/
open SimpleGraph

example {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) :
    Erdos556Main.IsEdgeColouring H c = H.IsEdgeColouring c := rfl

example {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Erdos556Main.multicolourRamsey G k = SimpleGraph.multicolourRamsey G k := rfl

example (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 :=
  Erdos556.erdos_556 n hn

example : (type_of% @Erdos556.erdos_556) =
    (∀ n : ℕ, 4 ≤ n → SimpleGraph.multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3) := rfl

example : ∀ n : ℕ, 4 ≤ n → SimpleGraph.multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 :=
  Erdos556Main.erdos_556

example : ∀ n : ℕ, 5 ≤ n → Odd n → SimpleGraph.multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 :=
  Erdos556Main.erdos_556_odd_eq

example : ∀ n : ℕ, 4 ≤ n → ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
    (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i :=
  Erdos556Main.erdos_556_upper_coloring

example : ∀ (n : ℕ) (hn : 4 ≤ n),
    ∀ f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ u v, f u v = f v u) →
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)), Function.Injective v ∧
      ∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  AuditErdos556.referee_raw_erdos_556_upper

example : ∀ (n : ℕ) (hn : 4 ≤ n),
    ∀ f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ u v, f u v = f v u) →
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)), Function.Injective v ∧
      (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) ∧
      v ⟨n - 1, by omega⟩ ≠ v 0 ∧ f (v ⟨n - 1, by omega⟩) (v 0) = col :=
  AuditErdos556.referee_raw_erdos_556_upper_closed

example : ∀ (n : ℕ) (hn : 5 ≤ n), Odd n →
    letI : NeZero n := ⟨by omega⟩
    ∃ f : Fin (4 * n - 4) → Fin (4 * n - 4) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin n → Fin (4 * n - 4)), Function.Injective v →
        (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False :=
  AuditErdos556.referee_raw_erdos_556_odd_lower

example : ∀ n : ℕ, 4 ≤ n →
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i, Nonempty (SimpleGraph.Copy (cycleGraph n) (c i))} ≤ 4 * n - 3 :=
  AuditErdos556.ramsey_expanded_all_le

example : ∀ n : ℕ, 5 ≤ n → Odd n →
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i, Nonempty (SimpleGraph.Copy (cycleGraph n) (c i))} = 4 * n - 3 :=
  AuditErdos556.ramsey_expanded_odd_eq
