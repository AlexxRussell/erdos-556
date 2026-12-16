module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK8L21_Data

public section

namespace OddMidCerts
open OddMidChord OddMidChordFast

theorem chordK8L21_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 21 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 8 ≤ u → u < 10 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 21 + 32 :=
  chord_bound_of_fastThresholdCert (k := 8) (m := 2) (H := 32) (q := 6) (omitFour := false)
    (by decide) (by decide) chordK8L21_ok hf hno

end OddMidCerts
