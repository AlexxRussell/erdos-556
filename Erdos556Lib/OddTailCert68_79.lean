module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [68 .. 79]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_68 : PwlCert :=
  ⟨68, 0, 50534, 43794, [136, 271, 272, 545], [
    ⟨545, 273, 100, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_68_ok : checkPwlCert pwlCert_68 = true := by decide +kernel

theorem odd_tail_k_68
    {c : Fin 3 → SimpleGraph (Fin (8 * 68 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 68 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 68 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 68)) :
    False :=
  odd_tail_of_pwlCert pwlCert_68 pwlCert_68_ok hc hnoC halpha

def pwlCert_69 : PwlCert :=
  ⟨69, 0, 52036, 45035, [138, 275, 276, 553], [
    ⟨553, 277, 98, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_69_ok : checkPwlCert pwlCert_69 = true := by decide +kernel

theorem odd_tail_k_69
    {c : Fin 3 → SimpleGraph (Fin (8 * 69 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 69 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 69 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 69)) :
    False :=
  odd_tail_of_pwlCert pwlCert_69 pwlCert_69_ok hc hnoC halpha

def pwlCert_70 : PwlCert :=
  ⟨70, 0, 53560, 46294, [140, 279, 280, 561], [
    ⟨561, 281, 98, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_70_ok : checkPwlCert pwlCert_70 = true := by decide +kernel

theorem odd_tail_k_70
    {c : Fin 3 → SimpleGraph (Fin (8 * 70 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 70 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 70 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 70)) :
    False :=
  odd_tail_of_pwlCert pwlCert_70 pwlCert_70_ok hc hnoC halpha

def pwlCert_71 : PwlCert :=
  ⟨71, 0, 55106, 47714, [142, 283, 284, 569], [
    ⟨569, 285, 99, 14, 1, 14, 0, 14, 14, 14, 14, 0, true⟩
  ]⟩

theorem pwlCert_71_ok : checkPwlCert pwlCert_71 = true := by decide +kernel

theorem odd_tail_k_71
    {c : Fin 3 → SimpleGraph (Fin (8 * 71 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 71 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 71 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 71)) :
    False :=
  odd_tail_of_pwlCert pwlCert_71 pwlCert_71_ok hc hnoC halpha

def pwlCert_72 : PwlCert :=
  ⟨72, 0, 56674, 49009, [144, 287, 288, 577], [
    ⟨577, 289, 107, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_72_ok : checkPwlCert pwlCert_72 = true := by decide +kernel

theorem odd_tail_k_72
    {c : Fin 3 → SimpleGraph (Fin (8 * 72 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 72 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 72 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 72)) :
    False :=
  odd_tail_of_pwlCert pwlCert_72 pwlCert_72_ok hc hnoC halpha

def pwlCert_73 : PwlCert :=
  ⟨73, 0, 58264, 50322, [146, 291, 292, 585], [
    ⟨585, 293, 108, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_73_ok : checkPwlCert pwlCert_73 = true := by decide +kernel

theorem odd_tail_k_73
    {c : Fin 3 → SimpleGraph (Fin (8 * 73 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 73 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 73 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 73)) :
    False :=
  odd_tail_of_pwlCert pwlCert_73 pwlCert_73_ok hc hnoC halpha

def pwlCert_74 : PwlCert :=
  ⟨74, 0, 59876, 51802, [148, 295, 296, 593], [
    ⟨593, 297, 108, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_74_ok : checkPwlCert pwlCert_74 = true := by decide +kernel

theorem odd_tail_k_74
    {c : Fin 3 → SimpleGraph (Fin (8 * 74 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 74 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 74 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 74)) :
    False :=
  odd_tail_of_pwlCert pwlCert_74 pwlCert_74_ok hc hnoC halpha

def pwlCert_75 : PwlCert :=
  ⟨75, 0, 61510, 53151, [150, 299, 300, 601], [
    ⟨601, 301, 108, 12, 1, 12, 0, 12, 12, 12, 12, 0, true⟩
  ]⟩

theorem pwlCert_75_ok : checkPwlCert pwlCert_75 = true := by decide +kernel

theorem odd_tail_k_75
    {c : Fin 3 → SimpleGraph (Fin (8 * 75 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 75 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 75 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 75)) :
    False :=
  odd_tail_of_pwlCert pwlCert_75 pwlCert_75_ok hc hnoC halpha

def pwlCert_76 : PwlCert :=
  ⟨76, 0, 63166, 54518, [152, 303, 304, 609], [
    ⟨609, 305, 109, 12, 1, 12, 0, 12, 12, 12, 12, 0, true⟩
  ]⟩

theorem pwlCert_76_ok : checkPwlCert pwlCert_76 = true := by decide +kernel

theorem odd_tail_k_76
    {c : Fin 3 → SimpleGraph (Fin (8 * 76 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 76 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 76 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 76)) :
    False :=
  odd_tail_of_pwlCert pwlCert_76 pwlCert_76_ok hc hnoC halpha

def pwlCert_77 : PwlCert :=
  ⟨77, 0, 64844, 56058, [154, 307, 308, 617], [
    ⟨617, 309, 114, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_77_ok : checkPwlCert pwlCert_77 = true := by decide +kernel

theorem odd_tail_k_77
    {c : Fin 3 → SimpleGraph (Fin (8 * 77 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 77 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 77 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 77)) :
    False :=
  odd_tail_of_pwlCert pwlCert_77 pwlCert_77_ok hc hnoC halpha

def pwlCert_78 : PwlCert :=
  ⟨78, 0, 66544, 57461, [156, 311, 312, 625], [
    ⟨625, 313, 117, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_78_ok : checkPwlCert pwlCert_78 = true := by decide +kernel

theorem odd_tail_k_78
    {c : Fin 3 → SimpleGraph (Fin (8 * 78 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 78 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 78 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 78)) :
    False :=
  odd_tail_of_pwlCert pwlCert_78 pwlCert_78_ok hc hnoC halpha

def pwlCert_79 : PwlCert :=
  ⟨79, 0, 68266, 58882, [158, 315, 316, 633], [
    ⟨633, 317, 117, 12, 1, 12, 0, 12, 12, 12, 0, 0, true⟩
  ]⟩

theorem pwlCert_79_ok : checkPwlCert pwlCert_79 = true := by decide +kernel

theorem odd_tail_k_79
    {c : Fin 3 → SimpleGraph (Fin (8 * 79 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 79 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 79 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 79)) :
    False :=
  odd_tail_of_pwlCert pwlCert_79 pwlCert_79_ok hc hnoC halpha

end OddTail556
