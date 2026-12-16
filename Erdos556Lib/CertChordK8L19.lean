module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK8L19_T2
public import Erdos556Lib.CertChordK8L19_T3
public import Erdos556Lib.CertChordK8L19_T4
public import Erdos556Lib.CertChordK8L19_T5
public import Erdos556Lib.CertChordK8L19_T6
public import Erdos556Lib.CertChordK8L19_T7

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast
set_option maxHeartbeats 24000000
set_option maxRecDepth 2000000

noncomputable def chordK8L19_certs : List FastClassCert := [
  chordK8L19_c2, chordK8L19_c3, chordK8L19_c4, chordK8L19_c5, chordK8L19_c6, chordK8L19_c7
]

theorem chordK8L19_ok :
    checkFastThresholdCert 8 1 32 6 false chordK8L19_certs = true := by
  refine checkFastThresholdCert_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact chordK8L19_c2_ok
  | 1 => exact chordK8L19_c3_ok
  | 2 => exact chordK8L19_c4_ok
  | 3 => exact chordK8L19_c5_ok
  | 4 => exact chordK8L19_c6_ok
  | 5 => exact chordK8L19_c7_ok
  | n + 6 => simp [chordK8L19_certs] at hi

theorem chordK8L19_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 19 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 8 ≤ u → u < 9 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 19 + 32 :=
  chord_bound_of_fastThresholdCert (k := 8) (m := 1) (H := 32) (q := 6) (omitFour := false)
    (by decide) (by decide) chordK8L19_ok hf hno

end OddMidCerts
