module

public import Erdos556Lib.OddTailCert14
public import Erdos556Lib.OddTailCert15_18
public import Erdos556Lib.OddTailCert19_24
public import Erdos556Lib.OddTailCert25_30
public import Erdos556Lib.OddTailCert31_40
public import Erdos556Lib.OddTailCert41_55
public import Erdos556Lib.OddTailCert56_67
public import Erdos556Lib.OddTailCert68_79

@[expose] public section

/-! Unified dispatcher for all finite odd tail orders `14 ≤ k ≤ 79`. -/

namespace OddTail556

open Finset SimpleGraph

private def OddTailProp (k : ℕ) : Prop :=
  ∀ {c : Fin 3 → SimpleGraph (Fin (8 * k + 1))},
    IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c →
    (∀ i : Fin 3, ¬ HasC (c i) univ (2 * k + 1)) →
    (∀ i : Fin 3, AlphaLe (c i) univ (3 * k)) → False

-- Transport the entire proposition once at the lower endpoint. Each shard
-- then uses its literal indices without rewriting the dependent graph types.
private def CoversFrom (lo : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k ≤ 79 → OddTailProp k

private theorem coverStep (lo : ℕ) (first : OddTailProp lo) (rest : CoversFrom (lo + 1)) :
    CoversFrom lo := by
  intro k hlo hhi
  rcases hlo.eq_or_lt with h | h
  · subst k; exact @first
  · exact rest k h hhi

private theorem from80 : CoversFrom 80 := by
  intro k hlo hhi
  omega

private theorem from68 : CoversFrom 68 :=
  coverStep 68 @odd_tail_k_68 <|
  coverStep 69 @odd_tail_k_69 <|
  coverStep 70 @odd_tail_k_70 <|
  coverStep 71 @odd_tail_k_71 <|
  coverStep 72 @odd_tail_k_72 <|
  coverStep 73 @odd_tail_k_73 <|
  coverStep 74 @odd_tail_k_74 <|
  coverStep 75 @odd_tail_k_75 <|
  coverStep 76 @odd_tail_k_76 <|
  coverStep 77 @odd_tail_k_77 <|
  coverStep 78 @odd_tail_k_78 <|
  coverStep 79 @odd_tail_k_79 <|
  from80

private theorem from56 : CoversFrom 56 :=
  coverStep 56 @odd_tail_k_56 <|
  coverStep 57 @odd_tail_k_57 <|
  coverStep 58 @odd_tail_k_58 <|
  coverStep 59 @odd_tail_k_59 <|
  coverStep 60 @odd_tail_k_60 <|
  coverStep 61 @odd_tail_k_61 <|
  coverStep 62 @odd_tail_k_62 <|
  coverStep 63 @odd_tail_k_63 <|
  coverStep 64 @odd_tail_k_64 <|
  coverStep 65 @odd_tail_k_65 <|
  coverStep 66 @odd_tail_k_66 <|
  coverStep 67 @odd_tail_k_67 <|
  from68

private theorem from41 : CoversFrom 41 :=
  coverStep 41 @odd_tail_k_41 <|
  coverStep 42 @odd_tail_k_42 <|
  coverStep 43 @odd_tail_k_43 <|
  coverStep 44 @odd_tail_k_44 <|
  coverStep 45 @odd_tail_k_45 <|
  coverStep 46 @odd_tail_k_46 <|
  coverStep 47 @odd_tail_k_47 <|
  coverStep 48 @odd_tail_k_48 <|
  coverStep 49 @odd_tail_k_49 <|
  coverStep 50 @odd_tail_k_50 <|
  coverStep 51 @odd_tail_k_51 <|
  coverStep 52 @odd_tail_k_52 <|
  coverStep 53 @odd_tail_k_53 <|
  coverStep 54 @odd_tail_k_54 <|
  coverStep 55 @odd_tail_k_55 <|
  from56

private theorem from31 : CoversFrom 31 :=
  coverStep 31 @odd_tail_k_31 <|
  coverStep 32 @odd_tail_k_32 <|
  coverStep 33 @odd_tail_k_33 <|
  coverStep 34 @odd_tail_k_34 <|
  coverStep 35 @odd_tail_k_35 <|
  coverStep 36 @odd_tail_k_36 <|
  coverStep 37 @odd_tail_k_37 <|
  coverStep 38 @odd_tail_k_38 <|
  coverStep 39 @odd_tail_k_39 <|
  coverStep 40 @odd_tail_k_40 <|
  from41

private theorem from25 : CoversFrom 25 :=
  coverStep 25 @odd_tail_k_25 <|
  coverStep 26 @odd_tail_k_26 <|
  coverStep 27 @odd_tail_k_27 <|
  coverStep 28 @odd_tail_k_28 <|
  coverStep 29 @odd_tail_k_29 <|
  coverStep 30 @odd_tail_k_30 <|
  from31

private theorem from19 : CoversFrom 19 :=
  coverStep 19 @odd_tail_k_19 <|
  coverStep 20 @odd_tail_k_20 <|
  coverStep 21 @odd_tail_k_21 <|
  coverStep 22 @odd_tail_k_22 <|
  coverStep 23 @odd_tail_k_23 <|
  coverStep 24 @odd_tail_k_24 <|
  from25

private theorem from15 : CoversFrom 15 :=
  coverStep 15 @odd_tail_k_15 <|
  coverStep 16 @odd_tail_k_16 <|
  coverStep 17 @odd_tail_k_17 <|
  coverStep 18 @odd_tail_k_18 <|
  from19

private theorem from14 : CoversFrom 14 :=
  coverStep 14 @odd_tail_k_14 <|
  from15

theorem odd_tail_14_79 {k : ℕ} (hk1 : 14 ≤ k) (hk2 : k ≤ 79)
    {c : Fin 3 → SimpleGraph (Fin (8 * k + 1))}
    (hc : IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * k + 1))) 3 c)
    (hnoC : ∀ i : Fin 3, ¬ HasC (c i) univ (2 * k + 1))
    (halpha : ∀ i : Fin 3, AlphaLe (c i) univ (3 * k)) :
    False :=
  from14 k hk1 hk2 hc hnoC halpha

end OddTail556
