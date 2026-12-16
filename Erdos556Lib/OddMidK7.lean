module

public import Erdos556Lib.OddMidSparseEngine
public import Erdos556Lib.CertChordK7L17
public import Erdos556Lib.CertChordK7L19
public import Erdos556Lib.CertChordK7L21
public import Erdos556Lib.CertAttachK7L17
public import Erdos556Lib.CertAttachK7L19
public import Erdos556Lib.CertAttachK7L21

@[expose] public section

/-!
# Complete Stock Lean 4.33.1 Proof Module for `R_3(C_{15}) = 57` (`k = 7`)

The kernel checks the proof without Brandt or HFS.
-/

open SimpleGraph Finset OddMidSparse OddMidChord OddMidCerts

namespace OddMidK7
set_option maxHeartbeats 2000000

def M_k7 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 92, 94, 97, 101, 106, 112, 119, 127,
   136, 146, 157, 169, 182, 189, 196, 203, 210, 217, 224, 233, 246, 260, 274, 289, 304, 320, 332,
   348, 355, 362, 369, 376, 383, 390, 401, 412, 425, 438, 452, 466, 480, 494, 509]

def hBound_k7 (ℓ : ℕ) : ℕ :=
  if ℓ = 17 then 23
  else if ℓ = 19 then 18
  else if ℓ = 21 then 16
  else spacingH 7 ℓ

def xBound_k7 (ℓ u : ℕ) : ℕ :=
  let base := step2F 7 ℓ * u
  if ℓ = 17 then (if 10 ≤ u then min base (4 * u + 16) else base)
  else if ℓ = 19 ∨ ℓ = 21 then (if 10 ≤ u then min base (5 * u + 0) else base)
  else base

theorem schedule_k7_ok : checkSchedule 7 M_k7 hBound_k7 xBound_k7 = true := by rfl

private lemma card_sdiff_verts {V : Type} [DecidableEq V] {A : Finset V} {ℓ : ℕ}
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ A) :
    (A \ Finset.univ.image f).card = A.card - ℓ := by
  have hsub : Finset.univ.image f ⊆ A := Finset.image_subset_iff.mpr fun i _ => hf_mem i
  have hcard : (Finset.univ.image f).card = ℓ := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

private lemma cross_of_attach {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {k m p b mn : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V} (cf : OddMid.Cyc G A f)
    (hno : ∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hatt : mn ≤ (A \ Finset.univ.image f).card →
      OddMidLocal.crossEdges G (A \ Finset.univ.image f) (Finset.univ.image f) ≤
        p * (A \ Finset.univ.image f).card + b) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      if mn ≤ A.card - (2 * k + 1 + 2 * m) then
        min (step2F k (2 * k + 1 + 2 * m) * (A.card - (2 * k + 1 + 2 * m)))
            (p * (A.card - (2 * k + 1 + 2 * m)) + b)
      else step2F k (2 * k + 1 + 2 * m) * (A.card - (2 * k + 1 + 2 * m)) := by
  have hbase := step2_cross_bound_oddMid hk hm cf hno
  split_ifs with hmn
  · refine le_min hbase ?_
    have hU := card_sdiff_verts cf.inj cf.mem
    rw [OddMid.verts, ← localCrossEdges_eq_crossEdges]
    have hc := hatt (by omega)
    rwa [hU] at hc
  · exact hbase

private lemma hChords_k7 (G : SimpleGraph (Fin 57)) [DecidableRel G.Adj]
    (A : Finset (Fin 57)) (m : ℕ) (f : Fin (2 * 7 + 1 + 2 * m) → Fin 57)
    (hm : 1 ≤ m) (_hA : A.card ≤ 57) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 7 ≤ u → u < 7 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * 7 + 1 + 2 * m) + hBound_k7 (2 * 7 + 1 + 2 * m) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => exact chordK7L17_bound cf hno
    | succ m2 =>
      cases m2 with
      | zero => exact chordK7L19_bound cf hno
      | succ m3 =>
        cases m3 with
        | zero => exact chordK7L21_bound cf hno
        | succ m4 =>
          unfold hBound_k7
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact spacing_chord_bound_oddMid (k := 7) (by omega) hm cf hno

private lemma hCross_k7 (G : SimpleGraph (Fin 57)) [DecidableRel G.Adj]
    (A : Finset (Fin 57)) (m : ℕ) (f : Fin (2 * 7 + 1 + 2 * m) → Fin 57)
    (hm : 1 ≤ m) (hA : A.card ≤ 57) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 7 ≤ u → u < 7 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hdeg : ∀ x ∈ A, 8 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      xBound_k7 (2 * 7 + 1 + 2 * m) (A.card - (2 * 7 + 1 + 2 * m)) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero =>
      unfold xBound_k7; rw [if_pos (by omega)]
      refine cross_of_attach (k := 7) (m := 1) (p := 4) (b := 16) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
      have hU := card_sdiff_verts cf.inj cf.mem
      exact CertAttachK7L17.cross_bound cf.inj cf.mem (fun i => cf.adj i)
        (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
        (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
    | succ m2 =>
      cases m2 with
      | zero =>
        unfold xBound_k7; rw [if_neg (by omega), if_pos (by omega)]
        refine cross_of_attach (k := 7) (m := 2) (p := 5) (b := 0) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
        have hU := card_sdiff_verts cf.inj cf.mem
        exact CertAttachK7L19.cross_bound cf.inj cf.mem (fun i => cf.adj i)
          (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
          (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
      | succ m3 =>
        cases m3 with
        | zero =>
          unfold xBound_k7; rw [if_neg (by omega), if_pos (by omega)]
          refine cross_of_attach (k := 7) (m := 3) (p := 5) (b := 0) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
          have hU := card_sdiff_verts cf.inj cf.mem
          exact CertAttachK7L21.cross_bound cf.inj cf.mem (fun i => cf.adj i)
            (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
            (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
        | succ m4 =>
          unfold xBound_k7; rw [if_neg (by omega), if_neg (by omega)]
          exact step2_cross_bound_oddMid (k := 7) (by omega) hm cf hno

theorem r3_c15_eq_57_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 57)) [DecidableRel G.Adj] (A : Finset (Fin 57)),
      17 ≤ A.card → A.card ≤ 57 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 8 ≤ OddMid.deg G A x) →
      ∃ ℓ, 15 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ) :
    OddMid.multicolourRamsey (cycleGraph 15) 3 = 57 :=
  ramsey_odd_of_sparse_schedule (k := 7) (by omega) (by omega)
    M_k7 hBound_k7 xBound_k7 schedule_k7_ok hVoss hChords_k7 hCross_k7

theorem r3_c15_upper_raw_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 57)) [DecidableRel G.Adj] (A : Finset (Fin 57)),
      17 ≤ A.card → A.card ≤ 57 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 8 ≤ OddMid.deg G A x) →
      ∃ ℓ, 15 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (f : Fin 57 → Fin 57 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 15 → Fin 57),
      Function.Injective v ∧ ∀ i : Fin 15, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 7) (by omega) (by omega)
    M_k7 hBound_k7 xBound_k7 schedule_k7_ok hVoss hChords_k7 hCross_k7 f hsym

end OddMidK7
