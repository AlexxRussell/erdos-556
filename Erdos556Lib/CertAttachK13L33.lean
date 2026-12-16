module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK13L33_Data

public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK13L33

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 33 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 13 ≤ u → u < 16 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 14 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 72) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      8 * (S \ Finset.univ.image f).card + 14 :=
  attach_cert_sound (k := 13) (m := 3) (p := 8) (b := 14) (mn := 15) (mx := 72)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK13L33
