module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [41 .. 55]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_41 : PwlCert :=
  ⟨41, 84, 18296, 16074, [82, 163, 164, 329], [
    ⟨329, 168, 59, 16, 1, 16, 0, 16, 16, 16, 0, 0, true⟩
  ]⟩

theorem pwlCert_41_ok : checkPwlCert pwlCert_41 = true := by decide +kernel

theorem odd_tail_k_41
    {c : Fin 3 → SimpleGraph (Fin (8 * 41 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 41 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 41 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 41)) :
    False :=
  odd_tail_of_pwlCert pwlCert_41 pwlCert_41_ok hc hnoC halpha

def pwlCert_42 : PwlCert :=
  ⟨42, 88, 19204, 16829, [84, 167, 168, 337], [
    ⟨337, 172, 60, 16, 1, 16, 0, 16, 16, 16, 16, 0, true⟩
  ]⟩

theorem pwlCert_42_ok : checkPwlCert pwlCert_42 = true := by decide +kernel

theorem odd_tail_k_42
    {c : Fin 3 → SimpleGraph (Fin (8 * 42 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 42 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 42 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 42)) :
    False :=
  odd_tail_of_pwlCert pwlCert_42 pwlCert_42_ok hc hnoC halpha

def pwlCert_43 : PwlCert :=
  ⟨43, 92, 20134, 17602, [86, 171, 172, 345], [
    ⟨345, 176, 63, 18, 1, 18, 0, 18, 18, 18, 0, 0, true⟩
  ]⟩

theorem pwlCert_43_ok : checkPwlCert pwlCert_43 = true := by decide +kernel

theorem odd_tail_k_43
    {c : Fin 3 → SimpleGraph (Fin (8 * 43 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 43 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 43 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 43)) :
    False :=
  odd_tail_of_pwlCert pwlCert_43 pwlCert_43_ok hc hnoC halpha

def pwlCert_44 : PwlCert :=
  ⟨44, 96, 21086, 18482, [88, 175, 176, 353], [
    ⟨353, 180, 64, 18, 1, 18, 0, 18, 18, 18, 0, 0, true⟩
  ]⟩

theorem pwlCert_44_ok : checkPwlCert pwlCert_44 = true := by decide +kernel

theorem odd_tail_k_44
    {c : Fin 3 → SimpleGraph (Fin (8 * 44 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 44 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 44 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 44)) :
    False :=
  odd_tail_of_pwlCert pwlCert_44 pwlCert_44_ok hc hnoC halpha

def pwlCert_45 : PwlCert :=
  ⟨45, 101, 22060, 19291, [90, 179, 180, 361], [
    ⟨361, 185, 67, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_45_ok : checkPwlCert pwlCert_45 = true := by decide +kernel

theorem odd_tail_k_45
    {c : Fin 3 → SimpleGraph (Fin (8 * 45 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 45 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 45 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 45)) :
    False :=
  odd_tail_of_pwlCert pwlCert_45 pwlCert_45_ok hc hnoC halpha

def pwlCert_46 : PwlCert :=
  ⟨46, 105, 23056, 20118, [92, 183, 184, 369], [
    ⟨369, 189, 67, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_46_ok : checkPwlCert pwlCert_46 = true := by decide +kernel

theorem odd_tail_k_46
    {c : Fin 3 → SimpleGraph (Fin (8 * 46 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 46 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 46 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 46)) :
    False :=
  odd_tail_of_pwlCert pwlCert_46 pwlCert_46_ok hc hnoC halpha

def pwlCert_47 : PwlCert :=
  ⟨47, 110, 24074, 21058, [94, 187, 188, 377], [
    ⟨377, 192, 67, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_47_ok : checkPwlCert pwlCert_47 = true := by decide +kernel

theorem odd_tail_k_47
    {c : Fin 3 → SimpleGraph (Fin (8 * 47 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 47 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 47 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 47)) :
    False :=
  odd_tail_of_pwlCert pwlCert_47 pwlCert_47_ok hc hnoC halpha

def pwlCert_48 : PwlCert :=
  ⟨48, 115, 25114, 21921, [96, 191, 192, 385], [
    ⟨385, 196, 68, 16, 1, 16, 0, 16, 16, 16, 16, 0, true⟩
  ]⟩

theorem pwlCert_48_ok : checkPwlCert pwlCert_48 = true := by decide +kernel

theorem odd_tail_k_48
    {c : Fin 3 → SimpleGraph (Fin (8 * 48 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 48 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 48 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 48)) :
    False :=
  odd_tail_of_pwlCert pwlCert_48 pwlCert_48_ok hc hnoC halpha

def pwlCert_49 : PwlCert :=
  ⟨49, 120, 26176, 22802, [98, 195, 196, 393], [
    ⟨393, 200, 68, 16, 1, 16, 0, 16, 16, 16, 16, 0, true⟩
  ]⟩

theorem pwlCert_49_ok : checkPwlCert pwlCert_49 = true := by decide +kernel

theorem odd_tail_k_49
    {c : Fin 3 → SimpleGraph (Fin (8 * 49 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 49 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 49 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 49)) :
    False :=
  odd_tail_of_pwlCert pwlCert_49 pwlCert_49_ok hc hnoC halpha

def pwlCert_50 : PwlCert :=
  ⟨50, 125, 27260, 23802, [100, 199, 200, 401], [
    ⟨401, 204, 69, 16, 1, 16, 0, 16, 16, 16, 16, 0, true⟩
  ]⟩

theorem pwlCert_50_ok : checkPwlCert pwlCert_50 = true := by decide +kernel

theorem odd_tail_k_50
    {c : Fin 3 → SimpleGraph (Fin (8 * 50 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 50 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 50 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 50)) :
    False :=
  odd_tail_of_pwlCert pwlCert_50 pwlCert_50_ok hc hnoC halpha

def pwlCert_51 : PwlCert :=
  ⟨51, 130, 28366, 24719, [102, 203, 204, 409], [
    ⟨409, 208, 69, 16, 1, 16, 0, 16, 16, 16, 16, 0, true⟩
  ]⟩

theorem pwlCert_51_ok : checkPwlCert pwlCert_51 = true := by decide +kernel

theorem odd_tail_k_51
    {c : Fin 3 → SimpleGraph (Fin (8 * 51 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 51 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 51 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 51)) :
    False :=
  odd_tail_of_pwlCert pwlCert_51 pwlCert_51_ok hc hnoC halpha

def pwlCert_52 : PwlCert :=
  ⟨52, 135, 29494, 25654, [104, 207, 208, 417], [
    ⟨417, 213, 77, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_52_ok : checkPwlCert pwlCert_52 = true := by decide +kernel

theorem odd_tail_k_52
    {c : Fin 3 → SimpleGraph (Fin (8 * 52 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 52 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 52 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 52)) :
    False :=
  odd_tail_of_pwlCert pwlCert_52 pwlCert_52_ok hc hnoC halpha

def pwlCert_53 : PwlCert :=
  ⟨53, 140, 30644, 26714, [106, 211, 212, 425], [
    ⟨425, 217, 77, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_53_ok : checkPwlCert pwlCert_53 = true := by decide +kernel

theorem odd_tail_k_53
    {c : Fin 3 → SimpleGraph (Fin (8 * 53 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 53 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 53 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 53)) :
    False :=
  odd_tail_of_pwlCert pwlCert_53 pwlCert_53_ok hc hnoC halpha

def pwlCert_54 : PwlCert :=
  ⟨54, 145, 31816, 27685, [108, 215, 216, 433], [
    ⟨433, 221, 77, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_54_ok : checkPwlCert pwlCert_54 = true := by decide +kernel

theorem odd_tail_k_54
    {c : Fin 3 → SimpleGraph (Fin (8 * 54 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 54 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 54 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 54)) :
    False :=
  odd_tail_of_pwlCert pwlCert_54 pwlCert_54_ok hc hnoC halpha

def pwlCert_55 : PwlCert :=
  ⟨55, 151, 33010, 28674, [110, 219, 220, 441], [
    ⟨441, 225, 78, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_55_ok : checkPwlCert pwlCert_55 = true := by decide +kernel

theorem odd_tail_k_55
    {c : Fin 3 → SimpleGraph (Fin (8 * 55 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 55 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 55 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 55)) :
    False :=
  odd_tail_of_pwlCert pwlCert_55 pwlCert_55_ok hc hnoC halpha

end OddTail556
