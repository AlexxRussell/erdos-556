module

public import Erdos556Lib.OddMidChordV2
public import Erdos556Lib.CertChordK13L31_T2
public import Erdos556Lib.CertChordK13L31_T3
public import Erdos556Lib.CertChordK13L31_T4
public import Erdos556Lib.CertChordK13L31_T5
public import Erdos556Lib.CertChordK13L31_T6
public import Erdos556Lib.CertChordK13L31_T7
public import Erdos556Lib.CertChordK13L31_T8
public import Erdos556Lib.CertChordK13L31_T9
public import Erdos556Lib.CertChordK13L31_T10
public import Erdos556Lib.CertChordK13L31_T11
public import Erdos556Lib.CertChordK13L31_T12

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast OddMidChordV2
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def k13_l31_certs : List FastClassCert := [
  k13_l31_c2, k13_l31_c3, k13_l31_c4, k13_l31_c5, k13_l31_c6, k13_l31_c7, k13_l31_c8, k13_l31_c9, k13_l31_c10, k13_l31_c11, k13_l31_c12
]

theorem k13_l31_ok :
    checkAll 13 2 97 9 false k13_l31_certs = true := by
  refine checkAll_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact k13_l31_c2_ok
  | 1 => exact k13_l31_c3_ok
  | 2 => exact k13_l31_c4_ok
  | 3 => exact k13_l31_c5_ok
  | 4 => exact k13_l31_c6_ok
  | 5 => exact k13_l31_c7_ok
  | 6 => exact k13_l31_c8_ok
  | 7 => exact k13_l31_c9_ok
  | 8 => exact k13_l31_c10_ok
  | 9 => exact k13_l31_c11_ok
  | 10 => exact k13_l31_c12_ok
  | n + 11 => simp [k13_l31_certs] at hi

theorem k13_l31_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 31 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 13 ≤ u → u < 15 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 31 + 97 :=
  OddMidChordV2.chord_bound (k := 13) (m := 2) (H := 97) (q := 9) (omitFour := false)
    (by decide) (by decide) k13_l31_ok hf hno

end OddMidCerts
