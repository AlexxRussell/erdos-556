module

public import Erdos556Lib.OddMidSparseEngine
public import Erdos556Lib.CertChordK6L15
public import Erdos556Lib.CertChordK6L17
public import Erdos556Lib.CertAttachK6L15
public import Erdos556Lib.CertAttachK6L17
public import Erdos556Lib.CertAttachK6L19
public import Erdos556Lib.CertAttachK6L21

@[expose] public section

/-!
# Complete Stock Lean 4.33.1 Proof Module for `R_3(C_{13}) = 49` (`k = 6`)

The kernel checks the proof without Brandt or HFS.
Combines `UniformBridge`, unconditional `OddMidBrandt.dense_branchA_bound`,
`OddMidSparseEngine`, shift-cached chord certs (`ℓ = 15, 17`), and weighted-attachment
certs (`ℓ = 15, 17, 19, 21`).
-/

open SimpleGraph Finset OddMidSparse OddMidChord OddMidCerts

namespace OddMidK6
set_option maxHeartbeats 2000000

def M_k6 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 67, 69, 72, 76, 81, 87, 94, 102, 111, 121, 132,
   138, 144, 150, 156, 162, 168, 180, 188, 200, 212, 225, 238, 252, 258, 264, 270, 280, 290, 300,
   310, 320, 332, 344, 357, 370, 383]

def hBound_k6 (ℓ : ℕ) : ℕ :=
  if ℓ = 15 then 19
  else if ℓ = 17 then 16
  else spacingH 6 ℓ

def xBound_k6 (ℓ u : ℕ) : ℕ :=
  let base := step2F 6 ℓ * u
  if ℓ = 15 ∨ ℓ = 17 ∨ ℓ = 19 ∨ ℓ = 21 then
    if 10 ≤ u then min base (4 * u + 2) else base
  else base

theorem schedule_k6_ok : checkSchedule 6 M_k6 hBound_k6 xBound_k6 = true := by rfl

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

private lemma hChords_k6 (G : SimpleGraph (Fin 49)) [DecidableRel G.Adj]
    (A : Finset (Fin 49)) (m : ℕ) (f : Fin (2 * 6 + 1 + 2 * m) → Fin 49)
    (hm : 1 ≤ m) (_hA : A.card ≤ 49) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 6 ≤ u → u < 6 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * 6 + 1 + 2 * m) + hBound_k6 (2 * 6 + 1 + 2 * m) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => exact chordK6L15_bound cf hno
    | succ m2 =>
      cases m2 with
      | zero => exact chordK6L17_bound cf hno
      | succ m3 =>
        unfold hBound_k6
        rw [if_neg (by omega), if_neg (by omega)]
        exact spacing_chord_bound_oddMid (k := 6) (by omega) hm cf hno

private lemma hCross_k6 (G : SimpleGraph (Fin 49)) [DecidableRel G.Adj]
    (A : Finset (Fin 49)) (m : ℕ) (f : Fin (2 * 6 + 1 + 2 * m) → Fin 49)
    (hm : 1 ≤ m) (hA : A.card ≤ 49) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 6 ≤ u → u < 6 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hdeg : ∀ x ∈ A, 7 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      xBound_k6 (2 * 6 + 1 + 2 * m) (A.card - (2 * 6 + 1 + 2 * m)) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero =>
      unfold xBound_k6; rw [if_pos (by omega)]
      refine cross_of_attach (k := 6) (m := 1) (p := 4) (b := 2) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
      have hU := card_sdiff_verts cf.inj cf.mem
      exact CertAttachK6L15.cross_bound cf.inj cf.mem (fun i => cf.adj i)
        (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
        (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
    | succ m2 =>
      cases m2 with
      | zero =>
        unfold xBound_k6; rw [if_pos (by omega)]
        refine cross_of_attach (k := 6) (m := 2) (p := 4) (b := 2) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
        have hU := card_sdiff_verts cf.inj cf.mem
        exact CertAttachK6L17.cross_bound cf.inj cf.mem (fun i => cf.adj i)
          (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
          (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
      | succ m3 =>
        cases m3 with
        | zero =>
          unfold xBound_k6; rw [if_pos (by omega)]
          refine cross_of_attach (k := 6) (m := 3) (p := 4) (b := 2) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
          have hU := card_sdiff_verts cf.inj cf.mem
          exact CertAttachK6L19.cross_bound cf.inj cf.mem (fun i => cf.adj i)
            (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
            (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
        | succ m4 =>
          cases m4 with
          | zero =>
            unfold xBound_k6; rw [if_pos (by omega)]
            refine cross_of_attach (k := 6) (m := 4) (p := 4) (b := 2) (mn := 10) (by omega) (by omega) cf hno fun hlo => ?_
            have hU := card_sdiff_verts cf.inj cf.mem
            exact CertAttachK6L21.cross_bound cf.inj cf.mem (fun i => cf.adj i)
              (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
              (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
          | succ m5 =>
            unfold xBound_k6; rw [if_neg (by omega)]
            exact step2_cross_bound_oddMid (k := 6) (by omega) hm cf hno

theorem r3_c13_eq_49_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 49)) [DecidableRel G.Adj] (A : Finset (Fin 49)),
      15 ≤ A.card → A.card ≤ 49 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 7 ≤ OddMid.deg G A x) →
      ∃ ℓ, 13 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ) :
    OddMid.multicolourRamsey (cycleGraph 13) 3 = 49 :=
  ramsey_odd_of_sparse_schedule (k := 6) (by omega) (by omega)
    M_k6 hBound_k6 xBound_k6 schedule_k6_ok hVoss hChords_k6 hCross_k6

theorem r3_c13_upper_raw_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 49)) [DecidableRel G.Adj] (A : Finset (Fin 49)),
      15 ≤ A.card → A.card ≤ 49 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 7 ≤ OddMid.deg G A x) →
      ∃ ℓ, 13 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (f : Fin 49 → Fin 49 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 13 → Fin 49),
      Function.Injective v ∧ ∀ i : Fin 13, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 6) (by omega) (by omega)
    M_k6 hBound_k6 xBound_k6 schedule_k6_ok hVoss hChords_k6 hCross_k6 f hsym

end OddMidK6
