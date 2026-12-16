module

public import Erdos556Lib.OddAttachCertFast
public import Erdos556Lib.CertAttachK9L21_C0
public import Erdos556Lib.CertAttachK9L21_C1
public import Erdos556Lib.CertAttachK9L21_C2
public import Erdos556Lib.CertAttachK9L21_C3
public import Erdos556Lib.CertAttachK9L21_C4
public import Erdos556Lib.CertAttachK9L21_C5
public import Erdos556Lib.CertAttachK9L21_C6
public import Erdos556Lib.CertAttachK9L21_C7
public import Erdos556Lib.CertAttachK9L21_C8
public import Erdos556Lib.CertAttachK9L21_C9
public import Erdos556Lib.CertAttachK9L21_C10
public import Erdos556Lib.CertAttachK9L21_C11
public import Erdos556Lib.CertAttachK9L21_C12

@[expose] public section

open OddMidAttachFast OddMidLocal

namespace CertAttachK9L21

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet (buildForb0 21 1) v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 21) && avail.testBit v) = true := by decide +kernel) :
    checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 chosen cpop avail (.split v yes no) = true := by
  unfold checkAttachEnum
  dsimp only
  rw [show 2 * 9 + 1 + 2 * 1 = 21 by rfl]
  simp only [hv, Bool.and_true, hno, hyes, ite_self]

noncomputable def topEnum : AttachEnum :=
  (.split 20 (.skipNonCanon false 4) (.split 19 sub_0 (.split 18 sub_1 (.split 17 (.skipNonCanon false 20) (.split 16 (.split 15 sub_3 (.split 14 sub_6 (.split 13 sub_9 sub_10))) (.split 15 (.split 14 sub_2 (.split 13 sub_7 sub_8)) (.split 14 (.split 13 sub_11 sub_12) (.split 13 sub_4 sub_5))))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

theorem topEnum_ok : checkAttachEnum 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 0 0 2097151 topEnum = true := by
  unfold topEnum
  apply split_ok_helper (hno := by
    apply split_ok_helper (hno := by
      apply split_ok_helper (hno := by
        apply split_ok_helper (hno := by
          apply split_ok_helper (hno := by
            apply split_ok_helper (hno := by
              apply split_ok_helper (hno := by
                apply split_ok_helper (hno := by
                  exact sub_5_ok
                ) (hyes := by
                  exact sub_4_ok
                )
              ) (hyes := by
                apply split_ok_helper (hno := by
                  exact sub_12_ok
                ) (hyes := by
                  exact sub_11_ok
                )
              )
            ) (hyes := by
              apply split_ok_helper (hno := by
                apply split_ok_helper (hno := by
                  exact sub_8_ok
                ) (hyes := by
                  exact sub_7_ok
                )
              ) (hyes := by
                exact sub_2_ok
              )
            )
          ) (hyes := by
            apply split_ok_helper (hno := by
              apply split_ok_helper (hno := by
                apply split_ok_helper (hno := by
                  exact sub_10_ok
                ) (hyes := by
                  exact sub_9_ok
                )
              ) (hyes := by
                exact sub_6_ok
              )
            ) (hyes := by
              exact sub_3_ok
            )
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

theorem cert_ok : checkAttachNode 9 1 6 2 15 52 (buildForb0 21 1) [] 0 21 cert = true := by
  rw [cert, checkAttachNode.eq_def]
  dsimp only [checkPairWits, matchForb]
  rw [show 2 * 9 + 1 + 2 * 1 = 21 by rfl, show (1 <<< 21) - 1 = 2097151 by rfl, topEnum_ok]
  rfl

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 21 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 9 ≤ u → u < 10 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 10 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 52) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      6 * (S \ Finset.univ.image f).card + 2 :=
  attach_cert_sound (k := 9) (m := 1) (p := 6) (b := 2) (mn := 15) (mx := 52)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK9L21
