module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK11L27_Data

public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK11L27

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 27 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 11 ≤ u → u < 13 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 12 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 62) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      7 * (S \ Finset.univ.image f).card + 12 :=
  attach_cert_sound (k := 11) (m := 2) (p := 7) (b := 12) (mn := 15) (mx := 62)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK11L27
