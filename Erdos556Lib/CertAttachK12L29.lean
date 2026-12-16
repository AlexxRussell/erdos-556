module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK12L29_Data

public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK12L29

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 29 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 12 ≤ u → u < 14 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 13 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 68) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      7 * (S \ Finset.univ.image f).card + 12 :=
  attach_cert_sound (k := 12) (m := 2) (p := 7) (b := 12) (mn := 15) (mx := 68)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK12L29
