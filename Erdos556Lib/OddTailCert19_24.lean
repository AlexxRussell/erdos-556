module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [19 .. 24]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_19 : PwlCert :=
  ⟨19, 19, 3886, 3522, [38, 75, 76, 114, 153], [
    ⟨114, 78, 27, 6, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨153, 115, 34, 0, 1, 9, 0, 5, 5, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_19_ok : checkPwlCert pwlCert_19 = true := by decide +kernel

theorem odd_tail_k_19
    {c : Fin 3 → SimpleGraph (Fin (8 * 19 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 19 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 19 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 19)) :
    False :=
  odd_tail_of_pwlCert pwlCert_19 pwlCert_19_ok hc hnoC halpha

def pwlCert_20 : PwlCert :=
  ⟨20, 20, 4310, 3922, [40, 79, 80, 120, 161], [
    ⟨120, 82, 28, 6, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨161, 121, 34, 0, 1, 10, 0, 5, 5, 6, 0, 0, false⟩
  ]⟩

theorem pwlCert_20_ok : checkPwlCert pwlCert_20 = true := by decide +kernel

theorem odd_tail_k_20
    {c : Fin 3 → SimpleGraph (Fin (8 * 20 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 20 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 20 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 20)) :
    False :=
  odd_tail_of_pwlCert pwlCert_20 pwlCert_20_ok hc hnoC halpha

def pwlCert_21 : PwlCert :=
  ⟨21, 21, 4756, 4299, [42, 83, 84, 126, 169], [
    ⟨126, 86, 29, 6, 1, 9, 0, 6, 5, 0, 0, 0, false⟩,
    ⟨169, 127, 35, 0, 1, 10, 0, 6, 6, 5, 0, 0, false⟩
  ]⟩

theorem pwlCert_21_ok : checkPwlCert pwlCert_21 = true := by decide +kernel

theorem odd_tail_k_21
    {c : Fin 3 → SimpleGraph (Fin (8 * 21 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 21 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 21 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 21)) :
    False :=
  odd_tail_of_pwlCert pwlCert_21 pwlCert_21_ok hc hnoC halpha

def pwlCert_22 : PwlCert :=
  ⟨22, 22, 5224, 4694, [44, 87, 88, 132, 177], [
    ⟨132, 90, 31, 6, 1, 8, 0, 4, 4, 0, 0, 0, false⟩,
    ⟨177, 133, 35, 0, 1, 10, 0, 6, 6, 6, 0, 0, false⟩
  ]⟩

theorem pwlCert_22_ok : checkPwlCert pwlCert_22 = true := by decide +kernel

theorem odd_tail_k_22
    {c : Fin 3 → SimpleGraph (Fin (8 * 22 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 22 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 22 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 22)) :
    False :=
  odd_tail_of_pwlCert pwlCert_22 pwlCert_22_ok hc hnoC halpha

def pwlCert_23 : PwlCert :=
  ⟨23, 23, 5714, 5154, [46, 91, 92, 138, 185], [
    ⟨138, 94, 31, 6, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨185, 139, 41, 0, 1, 10, 0, 5, 6, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_23_ok : checkPwlCert pwlCert_23 = true := by decide +kernel

theorem odd_tail_k_23
    {c : Fin 3 → SimpleGraph (Fin (8 * 23 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 23 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 23 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 23)) :
    False :=
  odd_tail_of_pwlCert pwlCert_23 pwlCert_23_ok hc hnoC halpha

def pwlCert_24 : PwlCert :=
  ⟨24, 24, 6226, 5585, [48, 95, 96, 144, 193], [
    ⟨144, 98, 32, 6, 1, 8, 0, 5, 5, 0, 0, 0, false⟩,
    ⟨193, 145, 44, 0, 1, 9, 0, 5, 5, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_24_ok : checkPwlCert pwlCert_24 = true := by decide +kernel

theorem odd_tail_k_24
    {c : Fin 3 → SimpleGraph (Fin (8 * 24 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 24 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 24 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 24)) :
    False :=
  odd_tail_of_pwlCert pwlCert_24 pwlCert_24_ok hc hnoC halpha

end OddTail556
