module

public import Erdos556Lib.OddMidBase
public import Erdos556Lib.OddMidBrandt
public import Erdos556Lib.OddMidVoss
public import Erdos556Lib.OddMidK6
public import Erdos556Lib.OddMidK7
public import Erdos556Lib.OddMidK8
public import Erdos556Lib.OddMidK9

@[expose] public section

/-!
# Module O-Mid-A Master Theorems: `R_3(C_{13}) = 49`, `R_3(C_{15}) = 57`, `R_3(C_{17}) = 65`, `R_3(C_{19}) = 73`

Lean checks the proofs using only `[propext, Classical.choice, Quot.sound]`.

Unifies:
1. Unconditional Uniform Dense Branch A (`OddMid.dense_branchA_bound`) for ALL `6 ≤ k ≤ 17`.
2. Zero-Brandt / Zero-HFS Sparse Branch B (`OddMidSparseEngine`) + `UniformBridge` +
   general Voss–Zuluaga (`OddMid.voss_zuluaga`) + shift-cached pure-kernel chord certs
   (`OddMidChordFast`) + weighted-attachment pure-kernel certs (`OddAttachCert`).
3. Exact Ramsey equalities `R_3(C_{2k+1}) = 8k + 1` AND definition-free raw 3-coloring
   statements for `k = 6, 7, 8, 9` (`C_{13}, C_{15}, C_{17}, C_{19}`).
-/

open SimpleGraph Finset

namespace OddMid6To9

/-- Exact Ramsey number `R_3(C_{13}) = 49` (`k = 6`). -/
theorem r3_c13_eq_49 : OddMid.multicolourRamsey (cycleGraph 13) 3 = 49 :=
  OddMidK6.r3_c13_eq_49_of_voss fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 7) (by omega) hlo h2c hnb hdeg

/-- Exact Ramsey number `R_3(C_{15}) = 57` (`k = 7`). -/
theorem r3_c15_eq_57 : OddMid.multicolourRamsey (cycleGraph 15) 3 = 57 :=
  OddMidK7.r3_c15_eq_57_of_voss fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 8) (by omega) hlo h2c hnb hdeg

/-- Exact Ramsey number `R_3(C_{17}) = 65` (`k = 8`). -/
theorem r3_c17_eq_65 : OddMid.multicolourRamsey (cycleGraph 17) 3 = 65 :=
  OddMidK8.r3_c17_eq_65_of_voss fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 9) (by omega) hlo h2c hnb hdeg

/-- Exact Ramsey number `R_3(C_{19}) = 73` (`k = 9`). -/
theorem r3_c19_eq_73 : OddMid.multicolourRamsey (cycleGraph 19) 3 = 73 :=
  OddMidK9.r3_c19_eq_73_of_voss fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 10) (by omega) hlo h2c hnb hdeg

/-- Combined exact Ramsey theorem for all `6 ≤ k ≤ 9`. -/
theorem r3_odd_6_to_9 (k : ℕ) (hk6 : 6 ≤ k) (hk9 : k ≤ 9) :
    OddMid.multicolourRamsey (cycleGraph (2 * k + 1)) 3 = 8 * k + 1 := by
  interval_cases k
  · exact r3_c13_eq_49
  · exact r3_c15_eq_57
  · exact r3_c17_eq_65
  · exact r3_c19_eq_73

/-- Definition-free raw 3-coloring upper bound for `C_{13}` on `Fin 49`. -/
theorem r3_c13_upper_raw (f : Fin 49 → Fin 49 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 13 → Fin 49),
      Function.Injective v ∧ ∀ i : Fin 13, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMidK6.r3_c13_upper_raw_of_voss (fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 7) (by omega) hlo h2c hnb hdeg) f hsym

/-- Definition-free raw 3-coloring upper bound for `C_{15}` on `Fin 57`. -/
theorem r3_c15_upper_raw (f : Fin 57 → Fin 57 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 15 → Fin 57),
      Function.Injective v ∧ ∀ i : Fin 15, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMidK7.r3_c15_upper_raw_of_voss (fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 8) (by omega) hlo h2c hnb hdeg) f hsym

/-- Definition-free raw 3-coloring upper bound for `C_{17}` on `Fin 65`. -/
theorem r3_c17_upper_raw (f : Fin 65 → Fin 65 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 17 → Fin 65),
      Function.Injective v ∧ ∀ i : Fin 17, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMidK8.r3_c17_upper_raw_of_voss (fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 9) (by omega) hlo h2c hnb hdeg) f hsym

/-- Definition-free raw 3-coloring upper bound for `C_{19}` on `Fin 73`. -/
theorem r3_c19_upper_raw (f : Fin 73 → Fin 73 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 19 → Fin 73),
      Function.Injective v ∧ ∀ i : Fin 19, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  OddMidK9.r3_c19_upper_raw_of_voss (fun G _ A hlo _ h2c hnb hdeg =>
    OddMid.voss_zuluaga (G := G) (S := A) (d := 10) (by omega) hlo h2c hnb hdeg) f hsym

/-- Combined definition-free raw 3-coloring upper bound for all `6 ≤ k ≤ 9`. -/
theorem r3_odd_6_to_9_upper_raw (k : ℕ) (hk6 : 6 ≤ k) (hk9 : k ≤ 9)
    (f : Fin (8 * k + 1) → Fin (8 * k + 1) → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin (2 * k + 1) → Fin (8 * k + 1)),
      Function.Injective v ∧
      ∀ i : Fin (2 * k + 1), v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col := by
  interval_cases k
  · exact r3_c13_upper_raw f hsym
  · exact r3_c15_upper_raw f hsym
  · exact r3_c17_upper_raw f hsym
  · exact r3_c19_upper_raw f hsym

/-- Unconditional uniform Dense Branch A exported for ALL `6 ≤ k ≤ 17` (used by O-Mid-A & O-Mid-B). -/
theorem dense_branchA_6_to_17 {k : ℕ} (hk6 : 6 ≤ k) (hk17 : k ≤ 17)
    {G : SimpleGraph (Fin (8 * k + 1))} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (halpha : OddMid.AlphaBound G Finset.univ (3 * k))
    (hseed : ∃ A B : Finset (Fin (8 * k + 1)), OddMid.DenseSeed k G A B) :
    6 * G.edgeFinset.card < (8 * k + 1) * (8 * k) :=
  OddMid.dense_branchA_bound hk6 hk17 hno halpha hseed

end OddMid6To9
