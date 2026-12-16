module

public import Erdos556Lib.OddAttachCert
public import Erdos556Lib.CertAttachK6L21_Data

@[expose] public section

open OddMidAttach OddMidLocal

namespace CertAttachK6L21

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 21 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 6 ≤ u → u < 10 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 7 ≤ deg G S (f i))
    (hU_lo : 10 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 28) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      4 * (S \ Finset.univ.image f).card + 2 :=
  attach_cert_sound (k := 6) (m := 4) (p := 4) (b := 2) (mn := 10) (mx := 28)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK6L21
