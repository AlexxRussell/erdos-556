module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK7L17_Data

public section

namespace OddMidCerts
open OddMidChord OddMidChordFast

theorem chordK7L17_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 17 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 7 ≤ u → u < 8 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 17 + 23 :=
  chord_bound_of_fastThresholdCert (k := 7) (m := 1) (H := 23) (q := 5) (omitFour := false)
    (by decide) (by decide) chordK7L17_ok hf hno

end OddMidCerts
