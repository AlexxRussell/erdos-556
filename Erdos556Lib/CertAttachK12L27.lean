module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK12L27_C0
public import Erdos556Lib.CertAttachK12L27_C1
public import Erdos556Lib.CertAttachK12L27_C2
public import Erdos556Lib.CertAttachK12L27_C3
public import Erdos556Lib.CertAttachK12L27_C4
public import Erdos556Lib.CertAttachK12L27_C5
public import Erdos556Lib.CertAttachK12L27_C6
public import Erdos556Lib.CertAttachK12L27_C7
public import Erdos556Lib.CertAttachK12L27_C8
public import Erdos556Lib.CertAttachK12L27_C9
public import Erdos556Lib.CertAttachK12L27_C10
public import Erdos556Lib.CertAttachK12L27_C11
public import Erdos556Lib.CertAttachK12L27_C12
public import Erdos556Lib.CertAttachK12L27_C13
public import Erdos556Lib.CertAttachK12L27_C14
public import Erdos556Lib.CertAttachK12L27_C15
public import Erdos556Lib.CertAttachK12L27_C16
public import Erdos556Lib.CertAttachK12L27_C17
public import Erdos556Lib.CertAttachK12L27_C18
public import Erdos556Lib.CertAttachK12L27_C19
public import Erdos556Lib.CertAttachK12L27_C20

@[expose] public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK12L27
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 8388624) (.leaf 16777248)) (.node (.leaf 33554496) (.leaf 67108992))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 8421376))) (.node (.node (.leaf 16842752) (.leaf 33685504)) (.node (.leaf 67371008) (.leaf 524289)))) (.node (.node (.node (.leaf 1048578) (.leaf 2097156)) (.node (.leaf 4194312) (.leaf 0))) z2))) z5)

private theorem forb0Lit_eq : buildForb0 27 1 = forb0Lit := by rfl

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb0Lit v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 chosen cpop avail (.split v yes no) = true := by
  rw [← forb0Lit_eq] at hyes
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

noncomputable def topEnum : AttachEnum :=
  (.split 26 (.skipNonCanon false 4) (.split 25 sub_0 (.split 24 sub_1 (.split 23 (.skipNonCanon false 26) (.split 22 sub_2 (.split 21 sub_3 (.split 20 (.split 19 sub_5 (.split 18 (.split 17 sub_13 sub_14) sub_10)) (.split 19 (.split 18 (.split 17 sub_4 (.split 16 sub_6 (.split 13 sub_7 (.split 12 sub_8 (.split 11 sub_15 sub_16))))) (.split 17 (.split 16 sub_17 sub_18) sub_11)) (.split 18 (.split 17 (.split 16 sub_19 sub_20) sub_12) sub_9)))))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

-- Keep the mask at each split in numeral form to bound reduction depth.
theorem topEnum_ok : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 0 0 134217727 topEnum = true := by
  unfold topEnum
  exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 134217727) (by
    exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 67108863) (by
      exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 33554431) (by
        exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 16777215) (by
          exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 8388607) (by
            exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 4194303) (by
              exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 2097151) (by
                exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 1048575) (by
                  exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 524287) (by
                    exact sub_9_ok
                  ) (by
                    exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 245759) (by
                      exact sub_12_ok
                    ) (by
                      exact split_ok_helper (chosen := 393216) (cpop := 2) (avail := 106495) (by
                        exact sub_20_ok
                      ) (by
                        exact sub_19_ok
                      ) (by rfl)
                    ) (by rfl)
                  ) (by rfl)
                ) (by
                  exact split_ok_helper (chosen := 524288) (cpop := 1) (avail := 491519) (by
                    exact split_ok_helper (chosen := 524288) (cpop := 1) (avail := 229375) (by
                      exact sub_11_ok
                    ) (by
                      exact split_ok_helper (chosen := 655360) (cpop := 2) (avail := 90111) (by
                        exact sub_18_ok
                      ) (by
                        exact sub_17_ok
                      ) (by rfl)
                    ) (by rfl)
                  ) (by
                    exact split_ok_helper (chosen := 786432) (cpop := 2) (avail := 212991) (by
                      exact split_ok_helper (chosen := 786432) (cpop := 2) (avail := 81919) (by
                        exact split_ok_helper (chosen := 786432) (cpop := 2) (avail := 16383) (by
                          exact split_ok_helper (chosen := 786432) (cpop := 2) (avail := 8191) (by
                            exact split_ok_helper (chosen := 786432) (cpop := 2) (avail := 4095) (by
                              exact sub_16_ok
                            ) (by
                              exact sub_15_ok
                            ) (by rfl)
                          ) (by
                            exact sub_8_ok
                          ) (by rfl)
                        ) (by
                          exact sub_7_ok
                        ) (by rfl)
                      ) (by
                        exact sub_6_ok
                      ) (by rfl)
                    ) (by
                      exact sub_4_ok
                    ) (by rfl)
                  ) (by rfl)
                ) (by rfl)
              ) (by
                exact split_ok_helper (chosen := 1048576) (cpop := 1) (avail := 983039) (by
                  exact split_ok_helper (chosen := 1048576) (cpop := 1) (avail := 458751) (by
                    exact sub_10_ok
                  ) (by
                    exact split_ok_helper (chosen := 1310720) (cpop := 2) (avail := 180223) (by
                      exact sub_14_ok
                    ) (by
                      exact sub_13_ok
                    ) (by rfl)
                  ) (by rfl)
                ) (by
                  exact sub_5_ok
                ) (by rfl)
              ) (by rfl)
            ) (by
              exact sub_3_ok
            ) (by rfl)
          ) (by
            exact sub_2_ok
          ) (by rfl)
        ) (by
          rfl
        ) (by rfl)
      ) (by
        exact sub_1_ok
      ) (by rfl)
    ) (by
      exact sub_0_ok
    ) (by rfl)
  ) (by
    rfl
  ) (by rfl)

private lemma branch_ok (e : AttachEnum)
    (h : checkAttachEnum 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 0 0 134217727 e = true) :
    checkAttachNode 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 (.branch none [] e) = true := by
  rw [checkAttachNode.eq_def]
  exact h

theorem cert_ok : checkAttachNode 12 1 7 10 15 70 (buildForb0 27 1) [] 0 27 cert = true :=
  branch_ok topEnum topEnum_ok

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 27 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 12 ≤ u → u < 13 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 13 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 70) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      7 * (S \ Finset.univ.image f).card + 10 :=
  attach_cert_sound (k := 12) (m := 1) (p := 7) (b := 10) (mn := 15) (mx := 70)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK12L27
