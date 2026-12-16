module

public import Erdos556Lib.OddMidSparseEngine
public import Erdos556Lib.OddMidVoss
public import Erdos556Lib.OddLowerAll
public import Erdos556Lib.CertChordK10L23
public import Erdos556Lib.CertAttachK10L23
public import Erdos556Lib.CertChordK10L25
public import Erdos556Lib.CertAttachK10L25
public import Erdos556Lib.CertAttachK10L27
public import Erdos556Lib.CertChordK11L25
public import Erdos556Lib.CertAttachK11L25
public import Erdos556Lib.CertChordK11L27
public import Erdos556Lib.CertAttachK11L27
public import Erdos556Lib.CertAttachK11L29
public import Erdos556Lib.CertChordK12L27
public import Erdos556Lib.CertAttachK12L27
public import Erdos556Lib.CertCond7K12L27
public import Erdos556Lib.CertChordK12L29
public import Erdos556Lib.CertAttachK12L29
public import Erdos556Lib.CertAttachK12L31
public import Erdos556Lib.CertChordK13L29
public import Erdos556Lib.CertAttachK13L29
public import Erdos556Lib.CertCond7K13L29
public import Erdos556Lib.CertChordK13L31
public import Erdos556Lib.CertAttachK13L31
public import Erdos556Lib.CertAttachK13L33

@[expose] public section

/-!
The sparse schedules bound the edge count at each order. For the two
larger orders the first cycle length uses a pair of alternatives, so the
smaller chord bound is used only in the presence of a degree-seven witness.
-/
open SimpleGraph Finset OddMidSparse OddMidChord

namespace OddMid10To13
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option Elab.async false

private def capped (k ℓ u p b : ℕ) : ℕ :=
  let base := step2F k ℓ * u
  if 15 ≤ u then min base (p * u + b) else base

private def firstPairs (k ℓ u H H' b : ℕ) : List (ℕ × ℕ) :=
  if 15 ≤ u then [(H, 6 * u), (H', min (step2F k ℓ * u) (7 * u + b))]
  else [(H, step2F k ℓ * u)]

private def M10 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 191,
   193, 196, 200, 205, 211, 218, 226, 235, 245, 256, 268, 281, 295, 310, 326, 343, 361, 380,
   390, 400, 410, 420, 430, 440, 452, 471, 491, 511, 532, 553, 575, 593, 615, 637, 660, 683,
   707, 731, 756, 766, 776, 786, 796, 806, 816, 826, 836, 846, 856, 870, 890, 910, 930, 950,
   971, 992, 1013, 1035, 1057, 1079]

private def H10 (ℓ : ℕ) : ℕ :=
  if ℓ = 23 then 56 else if ℓ = 25 then 56 else spacingH 10 ℓ

private def X10 (ℓ u : ℕ) : ℕ :=
  if ℓ = 23 then capped 10 23 u 6 12
  else if ℓ = 25 then capped 10 25 u 7 12
  else if ℓ = 27 then capped 10 27 u 7 14
  else step2F 10 ℓ * u

private theorem schedule10 : checkSchedule 10 M10 H10 X10 = true := by decide +kernel

private def M11 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210,
   231, 232, 234, 237, 241, 246, 252, 259, 267, 276, 286, 297, 309, 322, 336, 351, 367, 384,
   402, 421, 441, 462, 473, 484, 495, 506, 517, 528, 540, 561, 583, 605, 628, 651, 675, 694,
   718, 742, 767, 792, 818, 844, 871, 898, 926, 937, 948, 959, 970, 981, 992, 1003, 1014, 1025,
   1036, 1047, 1058, 1077, 1099, 1121, 1143, 1165, 1188, 1211, 1234, 1257, 1281, 1305]

private def H11 (ℓ : ℕ) : ℕ :=
  if ℓ = 25 then 74 else if ℓ = 27 then 80 else spacingH 11 ℓ

private def X11 (ℓ u : ℕ) : ℕ :=
  if ℓ = 25 then capped 11 25 u 6 26
  else if ℓ = 27 then capped 11 27 u 7 12
  else if ℓ = 29 then capped 11 29 u 8 8
  else step2F 11 ℓ * u

private theorem schedule11 : checkSchedule 11 M11 H11 X11 = true := by decide +kernel

private def M12 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210,
   231, 253, 276, 277, 279, 282, 286, 291, 297, 304, 312, 321, 331, 342, 354, 367, 381, 396,
   412, 429, 447, 466, 486, 507, 529, 552, 564, 576, 588, 600, 612, 624, 637, 660, 684, 708,
   733, 758, 784, 810, 837, 858, 885, 912, 940, 968, 997, 1026, 1056, 1086, 1117, 1129, 1141,
   1153, 1165, 1177, 1189, 1201, 1213, 1225, 1237, 1249, 1261, 1273, 1285, 1308, 1331, 1354,
   1378, 1402, 1426, 1450, 1475, 1500, 1525, 1551]

private def pairs12 (ℓ u : ℕ) : List (ℕ × ℕ) :=
  if ℓ = 27 then firstPairs 12 27 u 110 74 10
  else if ℓ = 29 then [(100, capped 12 29 u 7 12)]
  else if ℓ = 31 then [(spacingH 12 31, capped 12 31 u 8 8)]
  else [(spacingH 12 ℓ, step2F 12 ℓ * u)]

private theorem schedule12 : checkSchedulePairs 12 M12 pairs12 = true := by decide +kernel

private def M13 : List ℕ :=
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210,
   231, 253, 276, 300, 325, 326, 328, 331, 335, 340, 346, 353, 361, 370, 380, 391, 403, 416,
   430, 445, 461, 478, 496, 515, 535, 556, 578, 601, 625, 650, 663, 676, 689, 702, 715, 728,
   741, 766, 792, 818, 845, 872, 900, 928, 957, 980, 1009, 1038, 1068, 1098, 1129, 1160, 1192,
   1224, 1257, 1284, 1317, 1330, 1343, 1356, 1369, 1382, 1395, 1408, 1421, 1434, 1447, 1460,
   1473, 1486, 1499, 1512, 1529, 1554, 1579, 1604, 1629, 1655, 1681, 1707, 1734, 1761, 1788,
   1815]

private def pairs13 (ℓ u : ℕ) : List (ℕ × ℕ) :=
  if ℓ = 29 then firstPairs 13 29 u 145 95 22
  else if ℓ = 31 then [(97, capped 13 31 u 8 12)]
  else if ℓ = 33 then [(spacingH 13 33, capped 13 33 u 8 14)]
  else [(spacingH 13 ℓ, step2F 13 ℓ * u)]

private theorem schedule13 : checkSchedulePairs 13 M13 pairs13 = true := by decide +kernel

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

omit [DecidableRel G.Adj] in
private lemma outside_card {ℓ : ℕ} {f : Fin ℓ → V} (cf : OddMid.Cyc G A f) :
    (A \ OddMid.verts f).card = A.card - ℓ := by
  have sub : OddMid.verts f ⊆ A := Finset.image_subset_iff.mpr fun i _ => cf.mem i
  rw [Finset.card_sdiff_of_subset sub, OddMid.verts, Finset.card_image_of_injective _ cf.inj,
      Finset.card_univ, Fintype.card_fin]

private lemma attach {k m p b : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V} (cf : OddMid.Cyc G A f)
    (hno : ∀ u, k ≤ u → u < k + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hA : A.card ≤ 8 * k + 1)
    (bound : 15 ≤ (A \ OddMid.verts f).card →
      (A \ OddMid.verts f).card ≤ 8 * k + 1 - (2 * k + 1 + 2 * m) →
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
        p * (A \ OddMid.verts f).card + b) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      capped k (2 * k + 1 + 2 * m) (A.card - (2 * k + 1 + 2 * m)) p b := by
  have hb := step2_cross_bound_oddMid hk hm cf hno
  unfold capped
  split_ifs with hu
  · rw [outside_card cf] at bound
    exact le_min hb (bound hu (Nat.sub_le_sub_right hA _))
  · exact hb

private lemma conditional {k ℓ H H' b : ℕ} {f : Fin ℓ → V} (cf : OddMid.Cyc G A f)
    (chord : OddMid.edges G (OddMid.verts f) ≤ ℓ + H)
    (strong : ∀ x ∈ A, x ∉ OddMid.verts f → 7 ≤ OddMid.deg G (OddMid.verts f) x →
      OddMid.edges G (OddMid.verts f) ≤ ℓ + H')
    (cross : OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      capped k ℓ (A.card - ℓ) 7 b) :
    ∃ p ∈ firstPairs k ℓ (A.card - ℓ) H H' b,
      OddMid.edges G (OddMid.verts f) ≤ ℓ + p.1 ∧
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2 := by
  by_cases hu : 15 ≤ A.card - ℓ
  · simp only [firstPairs, capped, if_pos hu] at cross ⊢
    by_cases h7 : ∃ x ∈ A \ OddMid.verts f, 7 ≤ OddMid.deg G (OddMid.verts f) x
    · obtain ⟨x, hx, hd⟩ := h7
      obtain ⟨hxA, hxC⟩ := Finset.mem_sdiff.mp hx
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, strong x hxA hxC hd, cross⟩
    · refine ⟨_, List.mem_cons_self, chord, ?_⟩
      have h6 : ∀ x ∈ A \ OddMid.verts f, OddMid.deg G (OddMid.verts f) x ≤ 6 :=
        fun x hx => Nat.le_of_lt_succ (lt_of_not_ge fun hd => h7 ⟨x, hx, hd⟩)
      have h := OddMid.cut_bound G h6
      rw [outside_card cf, Nat.mul_comm] at h
      exact h
  · simp only [firstPairs, capped, if_neg hu] at cross ⊢
    exact ⟨_, List.mem_cons_self, chord, cross⟩

end

private lemma voss {k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin (8 * k + 1))) [DecidableRel G.Adj]
    (A : Finset (Fin (8 * k + 1))) (hlo : 2 * k + 3 ≤ A.card) (_ : A.card ≤ 8 * k + 1)
    (ht : OddMid.TwoOn G A) (hn : ¬ OddMid.Bip G A)
    (hd : ∀ x ∈ A, k + 1 ≤ OddMid.deg G A x) :
    ∃ ℓ, 2 * k + 1 ≤ ℓ ∧ ℓ % 2 = 1 ∧ OddMid.HasC G A ℓ := by
  rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega]
  exact OddMid.voss_zuluaga (by omega) (by omega) ht hn hd

private lemma chords10 (G : SimpleGraph (Fin 81)) [DecidableRel G.Adj]
    (A : Finset (Fin 81)) (m : ℕ) (f : Fin (21 + 2 * m) → Fin 81)
    (hm : 1 ≤ m) (_ : A.card ≤ 81) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 10 ≤ u → u < 10 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (21 + 2 * m) + H10 (21 + 2 * m) := by
  match m with
  | 0 => omega
  | 1 => exact OddMidCerts.k10_l23_bound cf hno
  | 2 => exact OddMidCerts.k10_l25_bound cf hno
  | m + 3 =>
    unfold H10
    rw [if_neg (by omega), if_neg (by omega)]
    exact spacing_chord_bound_oddMid (k := 10) (by decide) hm cf hno

private lemma cross10 (G : SimpleGraph (Fin 81)) [DecidableRel G.Adj]
    (A : Finset (Fin 81)) (m : ℕ) (f : Fin (21 + 2 * m) → Fin 81)
    (hm : 1 ≤ m) (hA : A.card ≤ 81) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 10 ≤ u → u < 10 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hd : ∀ x ∈ A, 11 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      X10 (21 + 2 * m) (A.card - (21 + 2 * m)) := by
  match m with
  | 0 => omega
  | 1 =>
    exact attach (k := 10) (m := 1) (p := 6) (b := 12) (by decide) (by decide) cf hno hA
        (CertAttachK10L23.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 2 =>
    exact attach (k := 10) (m := 2) (p := 7) (b := 12) (by decide) (by decide) cf hno hA
        (CertAttachK10L25.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 3 =>
    exact attach (k := 10) (m := 3) (p := 7) (b := 14) (by decide) (by decide) cf hno hA
        (CertAttachK10L27.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | m + 4 =>
    unfold X10
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact step2_cross_bound_oddMid (k := 10) (by decide) hm cf hno

private lemma chords11 (G : SimpleGraph (Fin 89)) [DecidableRel G.Adj]
    (A : Finset (Fin 89)) (m : ℕ) (f : Fin (23 + 2 * m) → Fin 89)
    (hm : 1 ≤ m) (_ : A.card ≤ 89) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 11 ≤ u → u < 11 + m → ¬ OddMid.HasC G A (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (23 + 2 * m) + H11 (23 + 2 * m) := by
  match m with
  | 0 => omega
  | 1 => exact OddMidCerts.k11_l25_bound cf hno
  | 2 => exact OddMidCerts.k11_l27_bound cf hno
  | m + 3 =>
    unfold H11
    rw [if_neg (by omega), if_neg (by omega)]
    exact spacing_chord_bound_oddMid (k := 11) (by decide) hm cf hno

private lemma cross11 (G : SimpleGraph (Fin 89)) [DecidableRel G.Adj]
    (A : Finset (Fin 89)) (m : ℕ) (f : Fin (23 + 2 * m) → Fin 89)
    (hm : 1 ≤ m) (hA : A.card ≤ 89) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 11 ≤ u → u < 11 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hd : ∀ x ∈ A, 12 ≤ OddMid.deg G A x) :
    OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤
      X11 (23 + 2 * m) (A.card - (23 + 2 * m)) := by
  match m with
  | 0 => omega
  | 1 =>
    exact attach (k := 11) (m := 1) (p := 6) (b := 26) (by decide) (by decide) cf hno hA
        (CertAttachK11L25.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 2 =>
    exact attach (k := 11) (m := 2) (p := 7) (b := 12) (by decide) (by decide) cf hno hA
        (CertAttachK11L27.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 3 =>
    exact attach (k := 11) (m := 3) (p := 8) (b := 8) (by decide) (by decide) cf hno hA
        (CertAttachK11L29.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | m + 4 =>
    unfold X11
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact step2_cross_bound_oddMid (k := 11) (by decide) hm cf hno

private lemma cycleBounds12 (G : SimpleGraph (Fin 97)) [DecidableRel G.Adj]
    (A : Finset (Fin 97)) (m : ℕ) (f : Fin (25 + 2 * m) → Fin 97)
    (hm : 1 ≤ m) (hA : A.card ≤ 97) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 12 ≤ u → u < 12 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hd : ∀ x ∈ A, 13 ≤ OddMid.deg G A x) :
    ∃ p ∈ pairs12 (25 + 2 * m) (A.card - (25 + 2 * m)),
      OddMid.edges G (OddMid.verts f) ≤ (25 + 2 * m) + p.1 ∧
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2 := by
  match m with
  | 0 => omega
  | 1 =>
    unfold pairs12
    rw [if_pos rfl]
    refine conditional cf (OddMidCerts.k12_l27_bound cf hno) ?_ ?_
    · intro x hx hx' hd7
      exact CertCond7K12L27.cond7_bound cf (hno 12 le_rfl (by decide)) hx hx' hd7
    · exact attach (k := 12) (m := 1) (p := 7) (b := 10) (by decide) (by decide) cf hno hA
        (CertAttachK12L27.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 2 =>
    unfold pairs12
    rw [if_neg (by decide), if_pos rfl]
    refine ⟨_, List.mem_cons_self, OddMidCerts.k12_l29_bound cf hno, ?_⟩
    exact attach (k := 12) (m := 2) (p := 7) (b := 12) (by decide) (by decide) cf hno hA
        (CertAttachK12L29.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 3 =>
    unfold pairs12
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    refine ⟨_, List.mem_cons_self, spacing_chord_bound_oddMid (k := 12) (by decide) hm cf hno, ?_⟩
    exact attach (k := 12) (m := 3) (p := 8) (b := 8) (by decide) (by decide) cf hno hA
        (CertAttachK12L31.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | m + 4 =>
    unfold pairs12
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨_, List.mem_cons_self, spacing_chord_bound_oddMid (k := 12) (by decide) hm cf hno,
      step2_cross_bound_oddMid (k := 12) (by decide) hm cf hno⟩

private lemma cycleBounds13 (G : SimpleGraph (Fin 105)) [DecidableRel G.Adj]
    (A : Finset (Fin 105)) (m : ℕ) (f : Fin (27 + 2 * m) → Fin 105)
    (hm : 1 ≤ m) (hA : A.card ≤ 105) (cf : OddMid.Cyc G A f)
    (hno : ∀ u, 13 ≤ u → u < 13 + m → ¬ OddMid.HasC G A (2 * u + 1))
    (hd : ∀ x ∈ A, 14 ≤ OddMid.deg G A x) :
    ∃ p ∈ pairs13 (27 + 2 * m) (A.card - (27 + 2 * m)),
      OddMid.edges G (OddMid.verts f) ≤ (27 + 2 * m) + p.1 ∧
      OddMid.crossEdges G (A \ OddMid.verts f) (OddMid.verts f) ≤ p.2 := by
  match m with
  | 0 => omega
  | 1 =>
    unfold pairs13
    rw [if_pos rfl]
    refine conditional cf (OddMidCerts.k13_l29_bound cf hno) ?_ ?_
    · intro x hx hx' hd7
      exact CertCond7K13L29.cond7_bound cf (hno 13 le_rfl (by decide)) hx hx' hd7
    · exact attach (k := 13) (m := 1) (p := 7) (b := 22) (by decide) (by decide) cf hno hA
        (CertAttachK13L29.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 2 =>
    unfold pairs13
    rw [if_neg (by decide), if_pos rfl]
    refine ⟨_, List.mem_cons_self, OddMidCerts.k13_l31_bound cf hno, ?_⟩
    exact attach (k := 13) (m := 2) (p := 8) (b := 12) (by decide) (by decide) cf hno hA
        (CertAttachK13L31.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | 3 =>
    unfold pairs13
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    refine ⟨_, List.mem_cons_self, spacing_chord_bound_oddMid (k := 13) (by decide) hm cf hno, ?_⟩
    exact attach (k := 13) (m := 3) (p := 8) (b := 14) (by decide) (by decide) cf hno hA
        (CertAttachK13L33.cross_bound cf.inj cf.mem cf.adj
          (fun u hu hv hc => hno u hu hv (hasCycleIn_iff_hasC.mp hc))
          (fun i => hd _ (cf.mem i)))
  | m + 4 =>
    unfold pairs13
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨_, List.mem_cons_self, spacing_chord_bound_oddMid (k := 13) (by decide) hm cf hno,
      step2_cross_bound_oddMid (k := 13) (by decide) hm cf hno⟩

theorem r3_c21_eq_81 : OddMid.multicolourRamsey (cycleGraph 21) 3 = 81 :=
  ramsey_odd_of_sparse_schedule (k := 10) (by decide) (by decide)
    M10 H10 X10 schedule10 (voss (k := 10) (by decide)) chords10 cross10

theorem r3_c21_upper_raw (f : Fin 81 → Fin 81 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 21 → Fin 81),
      Function.Injective v ∧ ∀ i : Fin 21, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 10) (by decide) (by decide)
    M10 H10 X10 schedule10 (voss (k := 10) (by decide)) chords10 cross10 f hsym

theorem r3_c21_lower_raw :
    ∃ f : Fin 80 → Fin 80 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 21 → Fin 80),
        Function.Injective v ∧ ∀ i : Fin 21, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_odd_lower 10 (by decide)

theorem r3_c23_eq_89 : OddMid.multicolourRamsey (cycleGraph 23) 3 = 89 :=
  ramsey_odd_of_sparse_schedule (k := 11) (by decide) (by decide)
    M11 H11 X11 schedule11 (voss (k := 11) (by decide)) chords11 cross11

theorem r3_c23_upper_raw (f : Fin 89 → Fin 89 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 23 → Fin 89),
      Function.Injective v ∧ ∀ i : Fin 23, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule (k := 11) (by decide) (by decide)
    M11 H11 X11 schedule11 (voss (k := 11) (by decide)) chords11 cross11 f hsym

theorem r3_c23_lower_raw :
    ∃ f : Fin 88 → Fin 88 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 23 → Fin 88),
        Function.Injective v ∧ ∀ i : Fin 23, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_odd_lower 11 (by decide)

theorem r3_c25_eq_97 : OddMid.multicolourRamsey (cycleGraph 25) 3 = 97 :=
  ramsey_odd_of_sparse_schedule_pairs (k := 12) (by decide) (by decide)
    M12 pairs12 schedule12 (voss (k := 12) (by decide)) cycleBounds12

theorem r3_c25_upper_raw (f : Fin 97 → Fin 97 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 25 → Fin 97),
      Function.Injective v ∧ ∀ i : Fin 25, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule_pairs (k := 12) (by decide) (by decide)
    M12 pairs12 schedule12 (voss (k := 12) (by decide)) cycleBounds12 f hsym

theorem r3_c25_lower_raw :
    ∃ f : Fin 96 → Fin 96 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 25 → Fin 96),
        Function.Injective v ∧ ∀ i : Fin 25, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_odd_lower 12 (by decide)

theorem r3_c27_eq_105 : OddMid.multicolourRamsey (cycleGraph 27) 3 = 105 :=
  ramsey_odd_of_sparse_schedule_pairs (k := 13) (by decide) (by decide)
    M13 pairs13 schedule13 (voss (k := 13) (by decide)) cycleBounds13

theorem r3_c27_upper_raw (f : Fin 105 → Fin 105 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    ∃ (col : Fin 3) (v : Fin 27 → Fin 105),
      Function.Injective v ∧ ∀ i : Fin 27, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  raw_upper_of_sparse_schedule_pairs (k := 13) (by decide) (by decide)
    M13 pairs13 schedule13 (voss (k := 13) (by decide)) cycleBounds13 f hsym

theorem r3_c27_lower_raw :
    ∃ f : Fin 104 → Fin 104 → Fin 3, (∀ u v, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 27 → Fin 104),
        Function.Injective v ∧ ∀ i : Fin 27, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_odd_lower 13 (by decide)


end OddMid10To13
