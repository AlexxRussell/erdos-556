module

public import Erdos556Lib.OddAttachCert
public import Erdos556Lib.CertAttachK9L23_Data

@[expose] public section

open OddMidAttach OddMidLocal

namespace CertAttachK9L23

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 23 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 9 ≤ u → u < 11 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 10 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 50) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      6 * (S \ Finset.univ.image f).card + 5 :=
  attach_cert_sound (k := 9) (m := 2) (p := 6) (b := 5) (mn := 15) (mx := 50)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK9L23
