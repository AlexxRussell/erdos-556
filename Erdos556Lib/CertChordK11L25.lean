module

public import Erdos556Lib.OddMidChordV2
public import Erdos556Lib.CertChordK11L25_T2
public import Erdos556Lib.CertChordK11L25_T3
public import Erdos556Lib.CertChordK11L25_T4
public import Erdos556Lib.CertChordK11L25_T5
public import Erdos556Lib.CertChordK11L25_T6
public import Erdos556Lib.CertChordK11L25_T7
public import Erdos556Lib.CertChordK11L25_T8
public import Erdos556Lib.CertChordK11L25_T9
public import Erdos556Lib.CertChordK11L25_T10

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast OddMidChordV2
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def k11_l25_certs : List FastClassCert := [
  k11_l25_c2, k11_l25_c3, k11_l25_c4, k11_l25_c5, k11_l25_c6, k11_l25_c7, k11_l25_c8, k11_l25_c9, k11_l25_c10
]

theorem k11_l25_ok :
    checkAll 11 1 74 9 false k11_l25_certs = true := by
  refine checkAll_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact k11_l25_c2_ok
  | 1 => exact k11_l25_c3_ok
  | 2 => exact k11_l25_c4_ok
  | 3 => exact k11_l25_c5_ok
  | 4 => exact k11_l25_c6_ok
  | 5 => exact k11_l25_c7_ok
  | 6 => exact k11_l25_c8_ok
  | 7 => exact k11_l25_c9_ok
  | 8 => exact k11_l25_c10_ok
  | n + 9 => simp [k11_l25_certs] at hi

theorem k11_l25_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 25 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 11 ≤ u → u < 12 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 25 + 74 :=
  OddMidChordV2.chord_bound (k := 11) (m := 1) (H := 74) (q := 9) (omitFour := false)
    (by decide) (by decide) k11_l25_ok hf hno

end OddMidCerts
