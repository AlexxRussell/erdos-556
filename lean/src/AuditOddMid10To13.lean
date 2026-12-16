import OddMid10To13Main

/-! Direct statements about symmetric functions on finite vertex sets. -/
namespace AuditOddMid10To13

theorem r3_c21_upper_raw (f : Fin 81 → Fin 81 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 21 → Fin 81),
      Function.Injective v ∧ ∀ i : Fin 21, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c21_upper_raw f hsym

theorem r3_c21_lower_raw :
    ∃ f : Fin 80 → Fin 80 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 21 → Fin 80),
        Function.Injective v ∧ ∀ i : Fin 21, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c21_lower_raw

theorem r3_c23_upper_raw (f : Fin 89 → Fin 89 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 23 → Fin 89),
      Function.Injective v ∧ ∀ i : Fin 23, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c23_upper_raw f hsym

theorem r3_c23_lower_raw :
    ∃ f : Fin 88 → Fin 88 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 23 → Fin 88),
        Function.Injective v ∧ ∀ i : Fin 23, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c23_lower_raw

theorem r3_c25_upper_raw (f : Fin 97 → Fin 97 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 25 → Fin 97),
      Function.Injective v ∧ ∀ i : Fin 25, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c25_upper_raw f hsym

theorem r3_c25_lower_raw :
    ∃ f : Fin 96 → Fin 96 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 25 → Fin 96),
        Function.Injective v ∧ ∀ i : Fin 25, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c25_lower_raw

theorem r3_c27_upper_raw (f : Fin 105 → Fin 105 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 27 → Fin 105),
      Function.Injective v ∧ ∀ i : Fin 27, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c27_upper_raw f hsym

theorem r3_c27_lower_raw :
    ∃ f : Fin 104 → Fin 104 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 27 → Fin 104),
        Function.Injective v ∧ ∀ i : Fin 27, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMid10To13.r3_c27_lower_raw

theorem upper_raw (k : ℕ) (hlo : 10 ≤ k) (hhi : k ≤ 13)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧ ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  interval_cases k
  · exact r3_c21_upper_raw f hsym
  · exact r3_c23_upper_raw f hsym
  · exact r3_c25_upper_raw f hsym
  · exact r3_c27_upper_raw f hsym

theorem lower_raw (k : ℕ) (hlo : 10 ≤ k) (hhi : k ≤ 13) :
    ∃ f : Fin (8 * k) → Fin (8 * k) → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k)),
        Function.Injective v ∧ ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  interval_cases k
  · exact r3_c21_lower_raw
  · exact r3_c23_lower_raw
  · exact r3_c25_lower_raw
  · exact r3_c27_lower_raw

#print axioms r3_c21_upper_raw
#print axioms r3_c21_lower_raw
#print axioms r3_c23_upper_raw
#print axioms r3_c23_lower_raw
#print axioms r3_c25_upper_raw
#print axioms r3_c25_lower_raw
#print axioms r3_c27_upper_raw
#print axioms r3_c27_lower_raw
#print axioms upper_raw
#print axioms lower_raw

end AuditOddMid10To13
