module

public import Erdos556Lib.OddAttachCertFast
public import Erdos556Lib.CertAttachK8L19_C0
public import Erdos556Lib.CertAttachK8L19_C1
public import Erdos556Lib.CertAttachK8L19_C2
public import Erdos556Lib.CertAttachK8L19_C3
public import Erdos556Lib.CertAttachK8L19_C4
public import Erdos556Lib.CertAttachK8L19_C5
public import Erdos556Lib.CertAttachK8L19_C6
public import Erdos556Lib.CertAttachK8L19_C7
public import Erdos556Lib.CertAttachK8L19_C8
public import Erdos556Lib.CertAttachK8L19_C9

@[expose] public section

open OddMidAttachFast OddMidLocal

namespace CertAttachK8L19

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet (buildForb0 19 1) v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 19) && avail.testBit v) = true := by decide +kernel) :
    checkAttachEnum 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 chosen cpop avail (.split v yes no) = true := by
  unfold checkAttachEnum
  dsimp only
  rw [show 2 * 8 + 1 + 2 * 1 = 19 by rfl]
  simp only [hv, Bool.and_true, hno, hyes, ite_self]

noncomputable def topEnum : AttachEnum :=
  (.split 18 (.skipNonCanon false 4) (.split 17 sub_0 (.split 16 sub_1 (.split 15 (.skipNonCanon false 18) (.split 14 sub_2 (.split 13 sub_3 (.split 12 (.split 11 sub_6 sub_7) (.split 11 (.split 10 (.split 9 sub_8 sub_9) sub_5) sub_4))))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

theorem topEnum_ok : checkAttachEnum 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 0 0 524287 topEnum = true := by
  unfold topEnum
  apply split_ok_helper (hno := by
    apply split_ok_helper (hno := by
      apply split_ok_helper (hno := by
        apply split_ok_helper (hno := by
          apply split_ok_helper (hno := by
            apply split_ok_helper (hno := by
              apply split_ok_helper (hno := by
                apply split_ok_helper (hno := by
                  exact sub_4_ok
                ) (hyes := by
                  apply split_ok_helper (hno := by
                    exact sub_5_ok
                  ) (hyes := by
                    apply split_ok_helper (hno := by
                      exact sub_9_ok
                    ) (hyes := by
                      exact sub_8_ok
                    )
                  )
                )
              ) (hyes := by
                apply split_ok_helper (hno := by
                  exact sub_7_ok
                ) (hyes := by
                  exact sub_6_ok
                )
              )
            ) (hyes := by
              exact sub_3_ok
            )
          ) (hyes := by
            exact sub_2_ok
          )
        ) (hyes := by
          rfl
        )
      ) (hyes := by
        exact sub_1_ok
      )
    ) (hyes := by
      exact sub_0_ok
    )
  ) (hyes := by
    rfl
  )

theorem cert_ok : checkAttachNode 8 1 5 13 15 46 (buildForb0 19 1) [] 0 19 cert = true := by
  rw [cert, checkAttachNode.eq_def]
  dsimp only [checkPairWits, matchForb]
  rw [show 2 * 8 + 1 + 2 * 1 = 19 by rfl, show (1 <<< 19) - 1 = 524287 by rfl, topEnum_ok]
  rfl

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 19 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 8 ≤ u → u < 9 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 9 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 46) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      5 * (S \ Finset.univ.image f).card + 13 :=
  attach_cert_sound (k := 8) (m := 1) (p := 5) (b := 13) (mn := 15) (mx := 46)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK8L19
