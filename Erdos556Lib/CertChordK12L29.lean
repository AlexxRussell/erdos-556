module

public import Erdos556Lib.OddMidChordV2
public import Erdos556Lib.CertChordK12L29_T2
public import Erdos556Lib.CertChordK12L29_T3
public import Erdos556Lib.CertChordK12L29_T4
public import Erdos556Lib.CertChordK12L29_T5
public import Erdos556Lib.CertChordK12L29_T6
public import Erdos556Lib.CertChordK12L29_T7
public import Erdos556Lib.CertChordK12L29_T8
public import Erdos556Lib.CertChordK12L29_T9
public import Erdos556Lib.CertChordK12L29_T10
public import Erdos556Lib.CertChordK12L29_T11

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast OddMidChordV2
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def k12_l29_certs : List FastClassCert := [
  k12_l29_c2, k12_l29_c3, k12_l29_c4, k12_l29_c5, k12_l29_c6, k12_l29_c7, k12_l29_c8, k12_l29_c9, k12_l29_c10, k12_l29_c11
]

theorem k12_l29_ok :
    checkAll 12 2 100 10 false k12_l29_certs = true := by
  refine checkAll_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact k12_l29_c2_ok
  | 1 => exact k12_l29_c3_ok
  | 2 => exact k12_l29_c4_ok
  | 3 => exact k12_l29_c5_ok
  | 4 => exact k12_l29_c6_ok
  | 5 => exact k12_l29_c7_ok
  | 6 => exact k12_l29_c8_ok
  | 7 => exact k12_l29_c9_ok
  | 8 => exact k12_l29_c10_ok
  | 9 => exact k12_l29_c11_ok
  | n + 10 => simp [k12_l29_certs] at hi

theorem k12_l29_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 29 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 12 ≤ u → u < 14 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 29 + 100 :=
  OddMidChordV2.chord_bound (k := 12) (m := 2) (H := 100) (q := 10) (omitFour := false)
    (by decide) (by decide) k12_l29_ok hf hno

end OddMidCerts
