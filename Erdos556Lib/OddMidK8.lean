module

public import Erdos556Lib.OddMidSparseEngine
public import Erdos556Lib.CertChordK8L19
public import Erdos556Lib.CertChordK8L21
public import Erdos556Lib.CertAttachK8L19
public import Erdos556Lib.CertAttachK8L21
public import Erdos556Lib.CertAttachK8L23

@[expose] public section

/-!
# Complete Stock Lean 4.33.1 Proof Module for `R_3(C_{17}) = 65` (`k = 8`)

The kernel checks the proof without Brandt or HFS.
-/

open SimpleGraph Finset OddMidSparse OddMidChord OddMidCerts

namespace OddMidK8
set_option maxHeartbeats 2000000

def M_k8 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 121, 123, 126, 130, 135, 141,
   148, 156, 165, 175, 186, 198, 211, 225, 240, 248, 260, 268, 276, 284, 292, 300, 313, 329, 345,
   362, 379, 397, 411, 429, 447, 466, 474, 482, 490, 498, 506, 515, 528, 541, 555, 571, 587, 603,
   620, 637, 654, 671, 689]

def hBound_k8 (ℓ : ℕ) : ℕ :=
  if ℓ = 19 ∨ ℓ = 21 then 32
  else spacingH 8 ℓ

def xBound_k8 (ℓ u : ℕ) : ℕ :=
  let base := step2F 8 ℓ * u
  if ℓ = 19 then (if 15 ≤ u then min base (5 * u + 13) else base)
  else if ℓ = 21 then (if 12 ≤ u then min base (6 * u + 2) else base)
  else if ℓ = 23 then (if 15 ≤ u then min base (6 * u + 0) else base)
  else base

set_option maxRecDepth 4096 in
theorem schedule_k8_ok : checkSchedule 8 M_k8 hBound_k8 xBound_k8 = true := by rfl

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

private lemma hChords_k8 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (A : Finset (Fin 65)) (m : ℕ) (f : Fin (2 * 8 + 1 + 2 * m) → Fin 65)
    (hm : 1 ≤ m) (_hA : A.card ≤ 65) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 8 ≤ u → u < 8 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * 8 + 1 + 2 * m) + hBound_k8 (2 * 8 + 1 + 2 * m) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => exact chordK8L19_bound cf hno
    | succ m2 =>
      cases m2 with
      | zero => exact chordK8L21_bound cf hno
      | succ m3 =>
        unfold hBound_k8
        rw [if_neg (by omega)]
        exact spacing_chord_bound_oddMid (k := 8) (by omega) hm cf hno

private lemma hCross_k8 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (A : Finset (Fin 65)) (m : ℕ) (f : Fin (2 * 8 + 1 + 2 * m) → Fin 65)
    (hm : 1 ≤ m) (hA : A.card ≤ 65) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 8 ≤ u → u < 8 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hdeg : ∀ x ∈ A, 9 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      xBound_k8 (2 * 8 + 1 + 2 * m) (A.card - (2 * 8 + 1 + 2 * m)) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero =>
      unfold xBound_k8; rw [if_pos (by omega)]
      refine cross_of_attach (k := 8) (m := 1) (p := 5) (b := 13) (mn := 15) (by omega) (by omega) cf hno fun hlo => ?_
      have hU := card_sdiff_verts cf.inj cf.mem
      exact CertAttachK8L19.cross_bound cf.inj cf.mem (fun i => cf.adj i)
        (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
        (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
    | succ m2 =>
      cases m2 with
      | zero =>
        unfold xBound_k8; rw [if_neg (by omega), if_pos (by omega)]
        refine cross_of_attach (k := 8) (m := 2) (p := 6) (b := 2) (mn := 12) (by omega) (by omega) cf hno fun hlo => ?_
        have hU := card_sdiff_verts cf.inj cf.mem
        exact CertAttachK8L21.cross_bound cf.inj cf.mem (fun i => cf.adj i)
          (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
          (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
      | succ m3 =>
        cases m3 with
        | zero =>
          unfold xBound_k8; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          refine cross_of_attach (k := 8) (m := 3) (p := 6) (b := 0) (mn := 15) (by omega) (by omega) cf hno fun hlo => ?_
          have hU := card_sdiff_verts cf.inj cf.mem
          exact CertAttachK8L23.cross_bound cf.inj cf.mem (fun i => cf.adj i)
            (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
            (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
        | succ m4 =>
          unfold xBound_k8; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact step2_cross_bound_oddMid (k := 8) (by omega) hm cf hno

theorem r3_c17_eq_65_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj] (A : Finset (Fin 65)),
      19 ≤ A.card → A.card ≤ 65 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 9 ≤ OddMid.deg G A x) →
      ∃ ℓ, 17 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ) :
    OddMid.multicolourRamsey (cycleGraph 17) 3 = 65 :=
  ramsey_odd_of_sparse_schedule (k := 8) (by omega) (by omega)
    M_k8 hBound_k8 xBound_k8 schedule_k8_ok hVoss hChords_k8 hCross_k8

theorem r3_c17_upper_raw_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj] (A : Finset (Fin 65)),
      19 ≤ A.card → A.card ≤ 65 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 9 ≤ OddMid.deg G A x) →
      ∃ ℓ, 17 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (f : Fin 65 → Fin 65 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 17 → Fin 65),
      Function.Injective v ∧ ∀ i : Fin 17, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 8) (by omega) (by omega)
    M_k8 hBound_k8 xBound_k8 schedule_k8_ok hVoss hChords_k8 hCross_k8 f hsym

end OddMidK8
