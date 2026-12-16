module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [15 .. 18]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_15 : PwlCert :=
  ⟨15, 0, 2410, 2231, [30, 59, 60, 70, 80, 90, 100, 110, 121], [
    ⟨70, 61, 20, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨80, 71, 22, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨90, 81, 29, 4, 1, 7, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨100, 91, 25, 0, 2, 10, 10, 5, 5, 0, 0, 0, false⟩,
    ⟨110, 101, 26, 0, 2, 10, 10, 5, 5, 0, 0, 0, false⟩,
    ⟨121, 111, 27, 0, 2, 11, 10, 5, 7, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_15_ok : checkPwlCert pwlCert_15 = true := by decide +kernel

theorem odd_tail_k_15
    {c : Fin 3 → SimpleGraph (Fin (8 * 15 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 15 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 15 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 15)) :
    False :=
  odd_tail_of_pwlCert pwlCert_15 pwlCert_15_ok hc hnoC halpha

def pwlCert_16 : PwlCert :=
  ⟨16, 0, 2746, 2518, [32, 63, 64, 80, 96, 112, 129], [
    ⟨80, 65, 22, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨96, 81, 26, 6, 1, 7, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨112, 97, 28, 0, 2, 11, 10, 6, 5, 0, 0, 0, false⟩,
    ⟨129, 113, 29, 0, 2, 11, 11, 6, 6, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_16_ok : checkPwlCert pwlCert_16 = true := by decide +kernel

theorem odd_tail_k_16
    {c : Fin 3 → SimpleGraph (Fin (8 * 16 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 16 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 16 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 16)) :
    False :=
  odd_tail_of_pwlCert pwlCert_16 pwlCert_16_ok hc hnoC halpha

def pwlCert_17 : PwlCert :=
  ⟨17, 0, 3104, 2858, [34, 67, 68, 85, 102, 119, 137], [
    ⟨85, 69, 25, 4, 1, 7, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨102, 86, 25, 6, 1, 7, 0, 4, 4, 0, 0, 0, false⟩,
    ⟨119, 103, 31, 0, 1, 10, 0, 6, 6, 0, 0, 0, false⟩,
    ⟨137, 120, 31, 0, 2, 12, 12, 6, 6, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_17_ok : checkPwlCert pwlCert_17 = true := by decide +kernel

theorem odd_tail_k_17
    {c : Fin 3 → SimpleGraph (Fin (8 * 17 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 17 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 17 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 17)) :
    False :=
  odd_tail_of_pwlCert pwlCert_17 pwlCert_17_ok hc hnoC halpha

def pwlCert_18 : PwlCert :=
  ⟨18, 0, 3484, 3181, [36, 71, 72, 96, 120, 145], [
    ⟨96, 73, 25, 4, 1, 7, 0, 4, 4, 0, 0, 0, false⟩,
    ⟨120, 97, 29, 4, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨145, 121, 33, 0, 2, 13, 12, 7, 7, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_18_ok : checkPwlCert pwlCert_18 = true := by decide +kernel

theorem odd_tail_k_18
    {c : Fin 3 → SimpleGraph (Fin (8 * 18 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 18 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 18 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 18)) :
    False :=
  odd_tail_of_pwlCert pwlCert_18 pwlCert_18_ok hc hnoC halpha

end OddTail556
