import Erdos556Main

/-! Statements for checking the cycle witnesses and the two infima directly. -/

open SimpleGraph

namespace AuditErdos556

theorem referee_raw_erdos_556_upper (n : ℕ) (hn : 4 ≤ n)
    (f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)),
      Function.Injective v ∧
      ∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  let : NeZero n := ⟨by omega⟩
  -- Ignore the diagonal. Each distinct pair lies in exactly its own colour graph.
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

theorem referee_raw_erdos_556_upper_closed (n : ℕ) (hn : 4 ≤ n)
    (f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3)
    (hsym : ∀ u v, f u v = f v u) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (col : Fin 3) (v : Fin n → Fin (4 * n - 3)),
      Function.Injective v ∧
      (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) ∧
      v ⟨n - 1, by omega⟩ ≠ v 0 ∧ f (v ⟨n - 1, by omega⟩) (v 0) = col := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨col, v, hinj, edges⟩ := referee_raw_erdos_556_upper n hn f hsym
  refine ⟨col, v, hinj, edges, ?_⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have wrap : last + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    change (n - 1 + 1) % n = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  simpa only [wrap] using edges last

theorem referee_raw_erdos_556_odd_lower (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ f : Fin (4 * n - 4) → Fin (4 * n - 4) → Fin 3,
      (∀ u v, f u v = f v u) ∧
      ∀ (col : Fin 3) (v : Fin n → Fin (4 * n - 4)),
        Function.Injective v →
        (∀ i : Fin n, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col) → False := by
  obtain ⟨k, rfl⟩ := hodd
  rw [show 4 * (2 * k + 1) - 4 = 8 * k by omega]
  exact OddTail556.referee_raw_odd_lower k (by omega)

theorem ramsey_expanded_all_le (n : ℕ) (hn : 4 ≤ n) :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph n ⊑ c i} ≤ 4 * n - 3 :=
  Erdos556.erdos_556 n hn

theorem ramsey_expanded_odd_eq (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph n ⊑ c i} = 4 * n - 3 :=
  Erdos556Main.erdos_556_odd_eq n hn hodd

-- Check the converse type conversion in the form used by the reduction.
example : type_of% @Erdos556.erdos_556 := ramsey_expanded_all_le

/-! Concrete bounds, with equality at each odd length. -/

theorem check_c4 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 4 ⊑ c i} ≤ 13 :=
  ramsey_expanded_all_le 4 (by decide)

theorem check_c5 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 5 ⊑ c i} = 17 :=
  ramsey_expanded_odd_eq 5 (by decide) ⟨2, rfl⟩

theorem check_c6 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 6 ⊑ c i} ≤ 21 :=
  ramsey_expanded_all_le 6 (by decide)

theorem check_c7 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 7 ⊑ c i} = 25 :=
  ramsey_expanded_odd_eq 7 (by decide) ⟨3, rfl⟩

theorem check_c8 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 8 ⊑ c i} ≤ 29 :=
  ramsey_expanded_all_le 8 (by decide)

theorem check_c9 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 9 ⊑ c i} = 33 :=
  ramsey_expanded_odd_eq 9 (by decide) ⟨4, rfl⟩

theorem check_c10 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 10 ⊑ c i} ≤ 37 :=
  ramsey_expanded_all_le 10 (by decide)

theorem check_c11 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 11 ⊑ c i} = 41 :=
  ramsey_expanded_odd_eq 11 (by decide) ⟨5, rfl⟩

theorem check_c13 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 13 ⊑ c i} = 49 :=
  ramsey_expanded_odd_eq 13 (by decide) ⟨6, rfl⟩

theorem check_c15 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 15 ⊑ c i} = 57 :=
  ramsey_expanded_odd_eq 15 (by decide) ⟨7, rfl⟩

theorem check_c17 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 17 ⊑ c i} = 65 :=
  ramsey_expanded_odd_eq 17 (by decide) ⟨8, rfl⟩

theorem check_c19 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 19 ⊑ c i} = 73 :=
  ramsey_expanded_odd_eq 19 (by decide) ⟨9, rfl⟩

theorem check_c21 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 21 ⊑ c i} = 81 :=
  ramsey_expanded_odd_eq 21 (by decide) ⟨10, rfl⟩

theorem check_c23 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 23 ⊑ c i} = 89 :=
  ramsey_expanded_odd_eq 23 (by decide) ⟨11, rfl⟩

theorem check_c25 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 25 ⊑ c i} = 97 :=
  ramsey_expanded_odd_eq 25 (by decide) ⟨12, rfl⟩

theorem check_c27 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 27 ⊑ c i} = 105 :=
  ramsey_expanded_odd_eq 27 (by decide) ⟨13, rfl⟩

theorem check_c29 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 29 ⊑ c i} = 113 :=
  ramsey_expanded_odd_eq 29 (by decide) ⟨14, rfl⟩

theorem check_c31 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 31 ⊑ c i} = 121 :=
  ramsey_expanded_odd_eq 31 (by decide) ⟨15, rfl⟩

theorem check_c100 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 100 ⊑ c i} ≤ 397 :=
  ramsey_expanded_all_le 100 (by decide)

theorem check_c161 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 161 ⊑ c i} = 641 :=
  ramsey_expanded_odd_eq 161 (by decide) ⟨80, rfl⟩

theorem check_c201 :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      ∃ i : Fin 3, cycleGraph 201 ⊑ c i} = 801 :=
  ramsey_expanded_odd_eq 201 (by decide) ⟨100, rfl⟩

end AuditErdos556

#print axioms AuditErdos556.referee_raw_erdos_556_upper
#print axioms AuditErdos556.referee_raw_erdos_556_upper_closed
#print axioms AuditErdos556.referee_raw_erdos_556_odd_lower
#print axioms AuditErdos556.ramsey_expanded_all_le
#print axioms AuditErdos556.ramsey_expanded_odd_eq
#print axioms AuditErdos556.check_c4
#print axioms AuditErdos556.check_c5
#print axioms AuditErdos556.check_c6
#print axioms AuditErdos556.check_c7
#print axioms AuditErdos556.check_c8
#print axioms AuditErdos556.check_c9
#print axioms AuditErdos556.check_c10
#print axioms AuditErdos556.check_c11
#print axioms AuditErdos556.check_c13
#print axioms AuditErdos556.check_c15
#print axioms AuditErdos556.check_c17
#print axioms AuditErdos556.check_c19
#print axioms AuditErdos556.check_c21
#print axioms AuditErdos556.check_c23
#print axioms AuditErdos556.check_c25
#print axioms AuditErdos556.check_c27
#print axioms AuditErdos556.check_c29
#print axioms AuditErdos556.check_c31
#print axioms AuditErdos556.check_c100
#print axioms AuditErdos556.check_c161
#print axioms AuditErdos556.check_c201
