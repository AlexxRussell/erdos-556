module

public import Erdos556Lib.OddMidChordV2
public import Erdos556Lib.CertChordK10L25_T2
public import Erdos556Lib.CertChordK10L25_T3
public import Erdos556Lib.CertChordK10L25_T4
public import Erdos556Lib.CertChordK10L25_T5
public import Erdos556Lib.CertChordK10L25_T6
public import Erdos556Lib.CertChordK10L25_T7
public import Erdos556Lib.CertChordK10L25_T8
public import Erdos556Lib.CertChordK10L25_T9

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast OddMidChordV2
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def k10_l25_certs : List FastClassCert := [
  k10_l25_c2, k10_l25_c3, k10_l25_c4, k10_l25_c5, k10_l25_c6, k10_l25_c7, k10_l25_c8, k10_l25_c9
]

theorem k10_l25_ok :
    checkAll 10 2 56 7 false k10_l25_certs = true := by
  refine checkAll_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact k10_l25_c2_ok
  | 1 => exact k10_l25_c3_ok
  | 2 => exact k10_l25_c4_ok
  | 3 => exact k10_l25_c5_ok
  | 4 => exact k10_l25_c6_ok
  | 5 => exact k10_l25_c7_ok
  | 6 => exact k10_l25_c8_ok
  | 7 => exact k10_l25_c9_ok
  | n + 8 => simp [k10_l25_certs] at hi

theorem k10_l25_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 25 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 10 ≤ u → u < 12 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 25 + 56 :=
  OddMidChordV2.chord_bound (k := 10) (m := 2) (H := 56) (q := 7) (omitFour := false)
    (by decide) (by decide) k10_l25_ok hf hno

end OddMidCerts
