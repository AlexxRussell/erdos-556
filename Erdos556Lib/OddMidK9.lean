module

public import Erdos556Lib.OddMidSparseEngine
public import Erdos556Lib.CertChordK9L21
public import Erdos556Lib.CertChordK9L23
public import Erdos556Lib.CertAttachK9L21
public import Erdos556Lib.CertAttachK9L23
public import Erdos556Lib.CertAttachK9L25

@[expose] public section

/-!
# Complete Stock Lean 4.33.1 Proof Module for `R_3(C_{19}) = 73` (`k = 9`)

The kernel checks the proof without Brandt or HFS.
-/

open SimpleGraph Finset OddMidSparse OddMidChord OddMidCerts

namespace OddMidK9
set_option maxHeartbeats 2000000

def M_k9 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 154, 156, 159, 163,
   168, 174, 181, 189, 198, 208, 219, 231, 244, 258, 273, 289, 306, 315, 324, 333, 342, 351, 360,
   370, 387, 405, 423, 442, 461, 481, 497, 517, 537, 558, 579, 601, 610, 619, 628, 637, 646, 655,
   664, 673, 685, 703, 721, 739, 758, 777, 796, 815, 835, 855, 875]

def hBound_k9 (ℓ : ℕ) : ℕ :=
  if ℓ = 21 ∨ ℓ = 23 then 40
  else spacingH 9 ℓ

def xBound_k9 (ℓ u : ℕ) : ℕ :=
  let base := step2F 9 ℓ * u
  if ℓ = 21 then (if 15 ≤ u then min base (6 * u + 2) else base)
  else if ℓ = 23 then (if 15 ≤ u then min base (6 * u + 5) else base)
  else if ℓ = 25 then (if 15 ≤ u then min base (7 * u + 2) else base)
  else base

set_option maxRecDepth 4096 in
theorem schedule_k9_ok : checkSchedule 9 M_k9 hBound_k9 xBound_k9 = true := by rfl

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

private lemma hChords_k9 (G : SimpleGraph (Fin 73)) [DecidableRel G.Adj]
    (A : Finset (Fin 73)) (m : ℕ) (f : Fin (2 * 9 + 1 + 2 * m) → Fin 73)
    (hm : 1 ≤ m) (_hA : A.card ≤ 73) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 9 ≤ u → u < 9 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * 9 + 1 + 2 * m) + hBound_k9 (2 * 9 + 1 + 2 * m) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => exact chordK9L21_bound cf hno
    | succ m2 =>
      cases m2 with
      | zero => exact chordK9L23_bound cf hno
      | succ m3 =>
        unfold hBound_k9
        rw [if_neg (by omega)]
        exact spacing_chord_bound_oddMid (k := 9) (by omega) hm cf hno

private lemma hCross_k9 (G : SimpleGraph (Fin 73)) [DecidableRel G.Adj]
    (A : Finset (Fin 73)) (m : ℕ) (f : Fin (2 * 9 + 1 + 2 * m) → Fin 73)
    (hm : 1 ≤ m) (hA : A.card ≤ 73) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 9 ≤ u → u < 9 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hdeg : ∀ x ∈ A, 10 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      xBound_k9 (2 * 9 + 1 + 2 * m) (A.card - (2 * 9 + 1 + 2 * m)) := by
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero =>
      unfold xBound_k9; rw [if_pos (by omega)]
      refine cross_of_attach (k := 9) (m := 1) (p := 6) (b := 2) (mn := 15) (by omega) (by omega) cf hno fun hlo => ?_
      have hU := card_sdiff_verts cf.inj cf.mem
      exact CertAttachK9L21.cross_bound cf.inj cf.mem (fun i => cf.adj i)
        (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
        (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
    | succ m2 =>
      cases m2 with
      | zero =>
        unfold xBound_k9; rw [if_neg (by omega), if_pos (by omega)]
        refine cross_of_attach (k := 9) (m := 2) (p := 6) (b := 5) (mn := 15) (by omega) (by omega) cf hno fun hlo => ?_
        have hU := card_sdiff_verts cf.inj cf.mem
        exact CertAttachK9L23.cross_bound cf.inj cf.mem (fun i => cf.adj i)
          (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
          (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
      | succ m3 =>
        cases m3 with
        | zero =>
          unfold xBound_k9; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          refine cross_of_attach (k := 9) (m := 3) (p := 7) (b := 2) (mn := 15) (by omega) (by omega) cf hno fun hlo => ?_
          have hU := card_sdiff_verts cf.inj cf.mem
          exact CertAttachK9L25.cross_bound cf.inj cf.mem (fun i => cf.adj i)
            (fun u h1 h2 hc => hno u h1 h2 (hasCycleIn_iff_hasC.mp hc))
            (fun i => by rw [localDeg_eq_deg]; exact hdeg (f i) (cf.mem i)) hlo (by omega)
        | succ m4 =>
          unfold xBound_k9; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact step2_cross_bound_oddMid (k := 9) (by omega) hm cf hno

theorem r3_c19_eq_73_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 73)) [DecidableRel G.Adj] (A : Finset (Fin 73)),
      21 ≤ A.card → A.card ≤ 73 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 10 ≤ OddMid.deg G A x) →
      ∃ ℓ, 19 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ) :
    OddMid.multicolourRamsey (cycleGraph 19) 3 = 73 :=
  ramsey_odd_of_sparse_schedule (k := 9) (by omega) (by omega)
    M_k9 hBound_k9 xBound_k9 schedule_k9_ok hVoss hChords_k9 hCross_k9

theorem r3_c19_upper_raw_of_voss
    (hVoss : ∀ (G : SimpleGraph (Fin 73)) [DecidableRel G.Adj] (A : Finset (Fin 73)),
      21 ≤ A.card → A.card ≤ 73 →
      OddMid.TwoOn G A → ¬ OddMid.Bip G A → (∀ x ∈ A, 10 ≤ OddMid.deg G A x) →
      ∃ ℓ, 19 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ)
    (f : Fin 73 → Fin 73 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 19 → Fin 73),
      Function.Injective v ∧ ∀ i : Fin 19, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 9) (by omega) (by omega)
    M_k9 hBound_k9 xBound_k9 schedule_k9_ok hVoss hChords_k9 hCross_k9 f hsym

end OddMidK9
