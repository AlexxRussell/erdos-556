module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [56 .. 67]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_56 : PwlCert :=
  ⟨56, 0, 34226, 29794, [112, 223, 224, 449], [
    ⟨449, 225, 78, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_56_ok : checkPwlCert pwlCert_56 = true := by decide +kernel

theorem odd_tail_k_56
    {c : Fin 3 → SimpleGraph (Fin (8 * 56 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 56 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 56 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 56)) :
    False :=
  odd_tail_of_pwlCert pwlCert_56 pwlCert_56_ok hc hnoC halpha

def pwlCert_57 : PwlCert :=
  ⟨57, 0, 35464, 30819, [114, 227, 228, 457], [
    ⟨457, 229, 80, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_57_ok : checkPwlCert pwlCert_57 = true := by decide +kernel

theorem odd_tail_k_57
    {c : Fin 3 → SimpleGraph (Fin (8 * 57 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 57 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 57 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 57)) :
    False :=
  odd_tail_of_pwlCert pwlCert_57 pwlCert_57_ok hc hnoC halpha

def pwlCert_58 : PwlCert :=
  ⟨58, 0, 36724, 31862, [116, 231, 232, 465], [
    ⟨465, 233, 87, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_58_ok : checkPwlCert pwlCert_58 = true := by decide +kernel

theorem odd_tail_k_58
    {c : Fin 3 → SimpleGraph (Fin (8 * 58 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 58 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 58 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 58)) :
    False :=
  odd_tail_of_pwlCert pwlCert_58 pwlCert_58_ok hc hnoC halpha

def pwlCert_59 : PwlCert :=
  ⟨59, 0, 38006, 33042, [118, 235, 236, 473], [
    ⟨473, 237, 87, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_59_ok : checkPwlCert pwlCert_59 = true := by decide +kernel

theorem odd_tail_k_59
    {c : Fin 3 → SimpleGraph (Fin (8 * 59 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 59 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 59 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 59)) :
    False :=
  odd_tail_of_pwlCert pwlCert_59 pwlCert_59_ok hc hnoC halpha

def pwlCert_60 : PwlCert :=
  ⟨60, 0, 39310, 34121, [120, 239, 240, 481], [
    ⟨481, 241, 87, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_60_ok : checkPwlCert pwlCert_60 = true := by decide +kernel

theorem odd_tail_k_60
    {c : Fin 3 → SimpleGraph (Fin (8 * 60 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 60 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 60 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 60)) :
    False :=
  odd_tail_of_pwlCert pwlCert_60 pwlCert_60_ok hc hnoC halpha

def pwlCert_61 : PwlCert :=
  ⟨61, 0, 40636, 35218, [122, 243, 244, 489], [
    ⟨489, 245, 88, 14, 1, 14, 0, 14, 14, 14, 0, 0, true⟩
  ]⟩

theorem pwlCert_61_ok : checkPwlCert pwlCert_61 = true := by decide +kernel

theorem odd_tail_k_61
    {c : Fin 3 → SimpleGraph (Fin (8 * 61 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 61 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 61 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 61)) :
    False :=
  odd_tail_of_pwlCert pwlCert_61 pwlCert_61_ok hc hnoC halpha

def pwlCert_62 : PwlCert :=
  ⟨62, 0, 41984, 36458, [124, 247, 248, 497], [
    ⟨497, 249, 88, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_62_ok : checkPwlCert pwlCert_62 = true := by decide +kernel

theorem odd_tail_k_62
    {c : Fin 3 → SimpleGraph (Fin (8 * 62 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 62 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 62 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 62)) :
    False :=
  odd_tail_of_pwlCert pwlCert_62 pwlCert_62_ok hc hnoC halpha

def pwlCert_63 : PwlCert :=
  ⟨63, 0, 43354, 37591, [126, 251, 252, 505], [
    ⟨505, 253, 88, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_63_ok : checkPwlCert pwlCert_63 = true := by decide +kernel

theorem odd_tail_k_63
    {c : Fin 3 → SimpleGraph (Fin (8 * 63 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 63 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 63 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 63)) :
    False :=
  odd_tail_of_pwlCert pwlCert_63 pwlCert_63_ok hc hnoC halpha

def pwlCert_64 : PwlCert :=
  ⟨64, 0, 44746, 38742, [128, 255, 256, 513], [
    ⟨513, 257, 88, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_64_ok : checkPwlCert pwlCert_64 = true := by decide +kernel

theorem odd_tail_k_64
    {c : Fin 3 → SimpleGraph (Fin (8 * 64 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 64 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 64 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 64)) :
    False :=
  odd_tail_of_pwlCert pwlCert_64 pwlCert_64_ok hc hnoC halpha

def pwlCert_65 : PwlCert :=
  ⟨65, 0, 46160, 40042, [130, 259, 260, 521], [
    ⟨521, 261, 97, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_65_ok : checkPwlCert pwlCert_65 = true := by decide +kernel

theorem odd_tail_k_65
    {c : Fin 3 → SimpleGraph (Fin (8 * 65 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 65 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 65 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 65)) :
    False :=
  odd_tail_of_pwlCert pwlCert_65 pwlCert_65_ok hc hnoC halpha

def pwlCert_66 : PwlCert :=
  ⟨66, 0, 47596, 41229, [132, 263, 264, 529], [
    ⟨529, 265, 97, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_66_ok : checkPwlCert pwlCert_66 = true := by decide +kernel

theorem odd_tail_k_66
    {c : Fin 3 → SimpleGraph (Fin (8 * 66 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 66 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 66 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 66)) :
    False :=
  odd_tail_of_pwlCert pwlCert_66 pwlCert_66_ok hc hnoC halpha

def pwlCert_67 : PwlCert :=
  ⟨67, 0, 49054, 42434, [134, 267, 268, 537], [
    ⟨537, 269, 98, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_67_ok : checkPwlCert pwlCert_67 = true := by decide +kernel

theorem odd_tail_k_67
    {c : Fin 3 → SimpleGraph (Fin (8 * 67 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 67 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 67 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 67)) :
    False :=
  odd_tail_of_pwlCert pwlCert_67 pwlCert_67_ok hc hnoC halpha

end OddTail556
