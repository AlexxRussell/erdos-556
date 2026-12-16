module

public import Erdos556Lib.OddAttachCertFast
public import Erdos556Lib.CertAttachK7L17_C0
public import Erdos556Lib.CertAttachK7L17_C1
public import Erdos556Lib.CertAttachK7L17_C2
public import Erdos556Lib.CertAttachK7L17_C3
public import Erdos556Lib.CertAttachK7L17_C4
public import Erdos556Lib.CertAttachK7L17_C5
public import Erdos556Lib.CertAttachK7L17_C6
public import Erdos556Lib.CertAttachK7L17_C7
public import Erdos556Lib.CertAttachK7L17_C8
public import Erdos556Lib.CertAttachK7L17_C9
public import Erdos556Lib.CertAttachK7L17_C10
public import Erdos556Lib.CertAttachK7L17_C11
public import Erdos556Lib.CertAttachK7L17_C12

@[expose] public section

open OddMidAttachFast OddMidLocal

namespace CertAttachK7L17

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet (buildForb0 17 1) v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 17) && avail.testBit v) = true := by decide +kernel) :
    checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 chosen cpop avail (.split v yes no) = true := by
  unfold checkAttachEnum
  dsimp only
  rw [show 2 * 7 + 1 + 2 * 1 = 17 by rfl]
  simp only [hv, Bool.and_true, hno, hyes, ite_self]

noncomputable def topEnum : AttachEnum :=
  (.split 16 (.skipNonCanon false 4) (.split 15 sub_0 (.split 14 sub_1 (.split 13 (.skipNonCanon false 16) (.split 12 sub_2 (.split 11 (.split 10 sub_4 (.split 9 sub_6 sub_7)) (.split 10 (.split 9 (.split 8 sub_5 (.split 7 sub_10 (.split 4 (.skipNonCanon false 16) (.split 3 sub_11 sub_12)))) (.split 8 sub_8 sub_9)) sub_3)))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

theorem topEnum_ok : checkAttachEnum 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 0 0 131071 topEnum = true := by
  unfold topEnum
  apply split_ok_helper (hno := by
    apply split_ok_helper (hno := by
      apply split_ok_helper (hno := by
        apply split_ok_helper (hno := by
          apply split_ok_helper (hno := by
            apply split_ok_helper (hno := by
              apply split_ok_helper (hno := by
                exact sub_3_ok
              ) (hyes := by
                apply split_ok_helper (hno := by
                  apply split_ok_helper (hno := by
                    exact sub_9_ok
                  ) (hyes := by
                    exact sub_8_ok
                  )
                ) (hyes := by
                  apply split_ok_helper (hno := by
                    apply split_ok_helper (hno := by
                      apply split_ok_helper (hno := by
                        apply split_ok_helper (hno := by
                          exact sub_12_ok
                        ) (hyes := by
                          exact sub_11_ok
                        )
                      ) (hyes := by
                        rfl
                      )
                    ) (hyes := by
                      exact sub_10_ok
                    )
                  ) (hyes := by
                    exact sub_5_ok
                  )
                )
              )
            ) (hyes := by
              apply split_ok_helper (hno := by
                apply split_ok_helper (hno := by
                  exact sub_7_ok
                ) (hyes := by
                  exact sub_6_ok
                )
              ) (hyes := by
                exact sub_4_ok
              )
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

theorem cert_ok : checkAttachNode 7 1 4 16 10 40 (buildForb0 17 1) [] 0 17 cert = true := by
  rw [cert, checkAttachNode.eq_def]
  dsimp only [checkPairWits, matchForb]
  rw [show 2 * 7 + 1 + 2 * 1 = 17 by rfl,
      show (1 <<< 17) - 1 = 131071 by rfl, topEnum_ok]
  rfl

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 17 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 7 ≤ u → u < 8 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 8 ≤ deg G S (f i))
    (hU_lo : 10 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 40) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      4 * (S \ Finset.univ.image f).card + 16 :=
  attach_cert_sound (k := 7) (m := 1) (p := 4) (b := 16) (mn := 10) (mx := 40)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK7L17
