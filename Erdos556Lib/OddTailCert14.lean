module

public import Erdos556Lib.OddTailPwlEngine

@[expose] public section

/-! Pure-kernel PWL certificates for `k ∈ [14 .. 14]` (verified via `decide +kernel`). -/

namespace OddTail556

open Finset SimpleGraph

def pwlCert_14 : PwlCert :=
  ⟨14, 0, 2096, 1962, [28, 55, 56, 57, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 95, 104, 106, 108, 113], [
    ⟨57, 57, 27, 4, 1, 6, 0, 0, 0, 0, 0, 0, false⟩,
    ⟨69, 58, 19, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨73, 70, 20, 4, 1, 5, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨74, 74, 21, 4, 1, 5, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨75, 75, 22, 4, 1, 5, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨76, 76, 22, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨77, 77, 22, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨78, 78, 25, 4, 1, 6, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨79, 79, 25, 4, 1, 7, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨80, 80, 26, 4, 1, 8, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨81, 81, 26, 4, 1, 8, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨82, 82, 26, 4, 1, 9, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨83, 83, 24, 4, 1, 9, 0, 4, 0, 0, 0, 0, false⟩,
    ⟨87, 84, 22, 4, 2, 9, 9, 5, 4, 0, 0, 0, false⟩,
    ⟨95, 88, 23, 0, 2, 9, 9, 5, 4, 0, 0, 0, false⟩,
    ⟨104, 96, 25, 0, 2, 10, 9, 5, 5, 0, 0, 0, false⟩,
    ⟨106, 105, 25, 0, 2, 10, 9, 5, 7, 0, 0, 0, false⟩,
    ⟨108, 107, 26, 0, 2, 10, 10, 9, 8, 0, 0, 0, false⟩,
    ⟨113, 109, 29, 0, 1, 10, 0, 9, 8, 0, 0, 0, false⟩
  ]⟩

theorem pwlCert_14_ok : checkPwlCert pwlCert_14 = true := by decide +kernel

theorem odd_tail_k_14
    {c : Fin 3 → SimpleGraph (Fin (8 * 14 + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * 14 + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * 14 + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * 14)) :
    False :=
  odd_tail_of_pwlCert pwlCert_14 pwlCert_14_ok hc hnoC halpha

end OddTail556
