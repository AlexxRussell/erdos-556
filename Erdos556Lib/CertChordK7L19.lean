module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK7L19_T2
public import Erdos556Lib.CertChordK7L19_T3
public import Erdos556Lib.CertChordK7L19_T4
public import Erdos556Lib.CertChordK7L19_T5
public import Erdos556Lib.CertChordK7L19_T6

@[expose] public section

namespace OddMidCerts
open OddMidChord OddMidChordFast
set_option maxHeartbeats 24000000
set_option maxRecDepth 2000000

noncomputable def chordK7L19_certs : List FastClassCert := [
  chordK7L19_c2, chordK7L19_c3, chordK7L19_c4, chordK7L19_c5, chordK7L19_c6
]

theorem chordK7L19_ok :
    checkFastThresholdCert 7 2 18 4 false chordK7L19_certs = true := by
  refine checkFastThresholdCert_of_all (by rfl) fun i hi => ?_
  match i with
  | 0 => exact chordK7L19_c2_ok
  | 1 => exact chordK7L19_c3_ok
  | 2 => exact chordK7L19_c4_ok
  | 3 => exact chordK7L19_c5_ok
  | 4 => exact chordK7L19_c6_ok
  | n + 5 => simp [chordK7L19_certs] at hi

theorem chordK7L19_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 19 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 7 ≤ u → u < 9 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 19 + 18 :=
  chord_bound_of_fastThresholdCert (k := 7) (m := 2) (H := 18) (q := 4) (omitFour := false)
    (by decide) (by decide) chordK7L19_ok hf hno

end OddMidCerts
