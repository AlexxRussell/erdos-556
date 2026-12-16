module

public import Erdos556Lib.OddMidChordFast
public import Erdos556Lib.CertChordK7L21_Data

public section

namespace OddMidCerts
open OddMidChord OddMidChordFast

theorem chordK7L21_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 21 → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, 7 ≤ u → u < 10 → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ 21 + 16 :=
  chord_bound_of_fastThresholdCert (k := 7) (m := 3) (H := 16) (q := 3) (omitFour := false)
    (by decide) (by decide) chordK7L21_ok hf hno

end OddMidCerts
