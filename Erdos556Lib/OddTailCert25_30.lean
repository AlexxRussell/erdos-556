module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [25 .. 30]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_25 : PwlCert :=
  ⟨25, 25, 6760, 6034, [50, 99, 100, 150, 201], [
    ⟨150, 102, 33, 6, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨201, 151, 44, 0, 1, 10, 0, 5, 5, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_25_ok : checkPwlCert pwlCert_25 = true := by decide +kernel

theorem odd_tail_k_25
    {c : Fin 3 → SimpleGraph (Fin (8 * 25 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 25 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 25 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 25)) :
    False :=
  odd_tail_of_pwlCert pwlCert_25 pwlCert_25_ok hc hnoC halpha

def pwlCert_26 : PwlCert :=
  ⟨26, 26, 7316, 6554, [52, 103, 104, 143, 209], [
    ⟨143, 106, 33, 4, 1, 8, 0, 4, 4, 0, 0, 0, true⟩,
    ⟨209, 144, 45, 6, 1, 9, 0, 6, 6, 5, 0, 0, false⟩
  ]⟩

theorem pwlCert_26_ok : checkPwlCert pwlCert_26 = true := by decide +kernel

theorem odd_tail_k_26
    {c : Fin 3 → SimpleGraph (Fin (8 * 26 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 26 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 26 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 26)) :
    False :=
  odd_tail_of_pwlCert pwlCert_26 pwlCert_26_ok hc hnoC halpha

def pwlCert_27 : PwlCert :=
  ⟨27, 27, 7894, 7039, [54, 107, 108, 148, 217], [
    ⟨148, 110, 34, 4, 1, 9, 0, 4, 4, 0, 0, 0, true⟩,
    ⟨217, 149, 46, 6, 1, 9, 0, 6, 6, 6, 0, 0, false⟩
  ]⟩

theorem pwlCert_27_ok : checkPwlCert pwlCert_27 = true := by decide +kernel

theorem odd_tail_k_27
    {c : Fin 3 → SimpleGraph (Fin (8 * 27 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 27 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 27 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 27)) :
    False :=
  odd_tail_of_pwlCert pwlCert_27 pwlCert_27_ok hc hnoC halpha

def pwlCert_28 : PwlCert :=
  ⟨28, 28, 8494, 7542, [56, 111, 112, 154, 225], [
    ⟨154, 114, 35, 4, 1, 9, 0, 4, 4, 0, 0, 0, true⟩,
    ⟨225, 155, 49, 6, 1, 9, 0, 5, 6, 6, 0, 0, false⟩
  ]⟩

theorem pwlCert_28_ok : checkPwlCert pwlCert_28 = true := by decide +kernel

theorem odd_tail_k_28
    {c : Fin 3 → SimpleGraph (Fin (8 * 28 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 28 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 28 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 28)) :
    False :=
  odd_tail_of_pwlCert pwlCert_28 pwlCert_28_ok hc hnoC halpha

def pwlCert_29 : PwlCert :=
  ⟨29, 29, 9116, 8122, [58, 115, 116, 174, 233], [
    ⟨174, 118, 38, 6, 1, 10, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨233, 175, 45, 0, 1, 11, 0, 7, 7, 7, 0, 0, false⟩
  ]⟩

theorem pwlCert_29_ok : checkPwlCert pwlCert_29 = true := by decide +kernel

theorem odd_tail_k_29
    {c : Fin 3 → SimpleGraph (Fin (8 * 29 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 29 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 29 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 29)) :
    False :=
  odd_tail_of_pwlCert pwlCert_29 pwlCert_29_ok hc hnoC halpha

def pwlCert_30 : PwlCert :=
  ⟨30, 30, 9760, 8661, [60, 119, 120, 180, 241], [
    ⟨180, 122, 39, 6, 1, 8, 0, 5, 5, 5, 0, 0, false⟩,
    ⟨241, 181, 45, 0, 1, 12, 0, 7, 7, 7, 0, 0, false⟩
  ]⟩

theorem pwlCert_30_ok : checkPwlCert pwlCert_30 = true := by decide +kernel

theorem odd_tail_k_30
    {c : Fin 3 → SimpleGraph (Fin (8 * 30 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 30 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 30 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 30)) :
    False :=
  odd_tail_of_pwlCert pwlCert_30 pwlCert_30_ok hc hnoC halpha

end OddTail556
