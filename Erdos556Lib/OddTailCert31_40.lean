module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [31 .. 40]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_31 : PwlCert :=
  ⟨31, 48, 10426, 9218, [62, 123, 124, 249], [
    ⟨249, 127, 45, 12, 1, 12, 0, 12, 12, 12, 0, 0, false⟩
  ]⟩

theorem pwlCert_31_ok : checkPwlCert pwlCert_31 = true := by decide +kernel

theorem odd_tail_k_31
    {c : Fin 3 → SimpleGraph (Fin (8 * 31 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 31 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 31 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 31)) :
    False :=
  odd_tail_of_pwlCert pwlCert_31 pwlCert_31_ok hc hnoC halpha

def pwlCert_32 : PwlCert :=
  ⟨32, 51, 11114, 9858, [64, 127, 128, 257], [
    ⟨257, 131, 46, 12, 1, 12, 0, 12, 12, 12, 0, 0, false⟩
  ]⟩

theorem pwlCert_32_ok : checkPwlCert pwlCert_32 = true := by decide +kernel

theorem odd_tail_k_32
    {c : Fin 3 → SimpleGraph (Fin (8 * 32 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 32 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 32 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 32)) :
    False :=
  odd_tail_of_pwlCert pwlCert_32 pwlCert_32_ok hc hnoC halpha

def pwlCert_33 : PwlCert :=
  ⟨33, 54, 11824, 10451, [66, 131, 132, 265], [
    ⟨265, 135, 47, 12, 1, 12, 0, 12, 12, 12, 12, 0, false⟩
  ]⟩

theorem pwlCert_33_ok : checkPwlCert pwlCert_33 = true := by decide +kernel

theorem odd_tail_k_33
    {c : Fin 3 → SimpleGraph (Fin (8 * 33 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 33 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 33 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 33)) :
    False :=
  odd_tail_of_pwlCert pwlCert_33 pwlCert_33_ok hc hnoC halpha

def pwlCert_34 : PwlCert :=
  ⟨34, 57, 12556, 11062, [68, 135, 136, 273], [
    ⟨273, 139, 49, 12, 1, 12, 0, 12, 12, 12, 0, 0, false⟩
  ]⟩

theorem pwlCert_34_ok : checkPwlCert pwlCert_34 = true := by decide +kernel

theorem odd_tail_k_34
    {c : Fin 3 → SimpleGraph (Fin (8 * 34 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 34 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 34 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 34)) :
    False :=
  odd_tail_of_pwlCert pwlCert_34 pwlCert_34_ok hc hnoC halpha

def pwlCert_35 : PwlCert :=
  ⟨35, 61, 13310, 11762, [70, 139, 140, 281], [
    ⟨281, 144, 51, 14, 1, 14, 0, 14, 14, 14, 0, 0, false⟩
  ]⟩

theorem pwlCert_35_ok : checkPwlCert pwlCert_35 = true := by decide +kernel

theorem odd_tail_k_35
    {c : Fin 3 → SimpleGraph (Fin (8 * 35 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 35 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 35 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 35)) :
    False :=
  odd_tail_of_pwlCert pwlCert_35 pwlCert_35_ok hc hnoC halpha

def pwlCert_36 : PwlCert :=
  ⟨36, 64, 14086, 12409, [72, 143, 144, 289], [
    ⟨289, 148, 52, 14, 1, 14, 0, 14, 14, 14, 0, 0, false⟩
  ]⟩

theorem pwlCert_36_ok : checkPwlCert pwlCert_36 = true := by decide +kernel

theorem odd_tail_k_36
    {c : Fin 3 → SimpleGraph (Fin (8 * 36 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 36 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 36 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 36)) :
    False :=
  odd_tail_of_pwlCert pwlCert_36 pwlCert_36_ok hc hnoC halpha

def pwlCert_37 : PwlCert :=
  ⟨37, 68, 14884, 13074, [74, 147, 148, 297], [
    ⟨297, 152, 52, 14, 1, 14, 0, 14, 14, 14, 14, 0, false⟩
  ]⟩

theorem pwlCert_37_ok : checkPwlCert pwlCert_37 = true := by decide +kernel

theorem odd_tail_k_37
    {c : Fin 3 → SimpleGraph (Fin (8 * 37 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 37 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 37 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 37)) :
    False :=
  odd_tail_of_pwlCert pwlCert_37 pwlCert_37_ok hc hnoC halpha

def pwlCert_38 : PwlCert :=
  ⟨38, 72, 15704, 13834, [76, 151, 152, 305], [
    ⟨305, 156, 56, 12, 1, 12, 0, 12, 12, 12, 0, 0, false⟩
  ]⟩

theorem pwlCert_38_ok : checkPwlCert pwlCert_38 = true := by decide +kernel

theorem odd_tail_k_38
    {c : Fin 3 → SimpleGraph (Fin (8 * 38 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 38 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 38 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 38)) :
    False :=
  odd_tail_of_pwlCert pwlCert_38 pwlCert_38_ok hc hnoC halpha

def pwlCert_39 : PwlCert :=
  ⟨39, 76, 16546, 14535, [78, 155, 156, 313], [
    ⟨313, 160, 58, 16, 1, 16, 0, 16, 16, 16, 0, 0, true⟩
  ]⟩

theorem pwlCert_39_ok : checkPwlCert pwlCert_39 = true := by decide +kernel

theorem odd_tail_k_39
    {c : Fin 3 → SimpleGraph (Fin (8 * 39 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 39 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 39 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 39)) :
    False :=
  odd_tail_of_pwlCert pwlCert_39 pwlCert_39_ok hc hnoC halpha

def pwlCert_40 : PwlCert :=
  ⟨40, 80, 17410, 15254, [80, 159, 160, 321], [
    ⟨321, 164, 58, 16, 1, 16, 0, 16, 16, 16, 0, 0, true⟩
  ]⟩

theorem pwlCert_40_ok : checkPwlCert pwlCert_40 = true := by decide +kernel

theorem odd_tail_k_40
    {c : Fin 3 → SimpleGraph (Fin (8 * 40 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 40 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 40 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 40)) :
    False :=
  odd_tail_of_pwlCert pwlCert_40 pwlCert_40_ok hc hnoC halpha

end OddTail556
