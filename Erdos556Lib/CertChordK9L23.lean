module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK9L23_T2
public import Erdos556Lib.CertChordK9L23_T3
public import Erdos556Lib.CertChordK9L23_T4
public import Erdos556Lib.CertChordK9L23_T5
public import Erdos556Lib.CertChordK9L23_T6
public import Erdos556Lib.CertChordK9L23_T7
public import Erdos556Lib.CertChordK9L23_T8

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast
set_option maxHeartbeats 24000000
set_option maxRecDepth 2000000

noncomputable def chordK9L23_certs : List FastClassCert := [
  chordK9L23_c2, chordK9L23_c3, chordK9L23_c4, chordK9L23_c5, chordK9L23_c6, chordK9L23_c7, chordK9L23_c8
]

theorem chordK9L23_ok :
    checkFastThresholdCert 9 2 40 6 false chordK9L23_certs = true := by
  refine checkFastThresholdCert_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact chordK9L23_c2_ok
  | 1 => exact chordK9L23_c3_ok
  | 2 => exact chordK9L23_c4_ok
  | 3 => exact chordK9L23_c5_ok
  | 4 => exact chordK9L23_c6_ok
  | 5 => exact chordK9L23_c7_ok
  | 6 => exact chordK9L23_c8_ok
  | n + 7 => simp [chordK9L23_certs] at hi

theorem chordK9L23_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 23 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 9 ≤ u → u < 11 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 23 + 40 :=
  chord_bound_of_fastThresholdCert (k := 9) (m := 2) (H := 40) (q := 6) (omitFour := false)
    (by decide) (by decide) chordK9L23_ok hf hno

end OddMidCerts
