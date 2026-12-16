module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK11L25_C0
public import Erdos556Lib.CertAttachK11L25_C1
public import Erdos556Lib.CertAttachK11L25_C2
public import Erdos556Lib.CertAttachK11L25_C3
public import Erdos556Lib.CertAttachK11L25_C4
public import Erdos556Lib.CertAttachK11L25_C5
public import Erdos556Lib.CertAttachK11L25_C6
public import Erdos556Lib.CertAttachK11L25_C7
public import Erdos556Lib.CertAttachK11L25_C8
public import Erdos556Lib.CertAttachK11L25_C9
public import Erdos556Lib.CertAttachK11L25_C10
public import Erdos556Lib.CertAttachK11L25_C11
public import Erdos556Lib.CertAttachK11L25_C12
public import Erdos556Lib.CertAttachK11L25_C13
public import Erdos556Lib.CertAttachK11L25_C14
public import Erdos556Lib.CertAttachK11L25_C15
public import Erdos556Lib.CertAttachK11L25_C16
public import Erdos556Lib.CertAttachK11L25_C17
public import Erdos556Lib.CertAttachK11L25_C18
public import Erdos556Lib.CertAttachK11L25_C19
public import Erdos556Lib.CertAttachK11L25_C20
public import Erdos556Lib.CertAttachK11L25_C21
public import Erdos556Lib.CertAttachK11L25_C22
public import Erdos556Lib.CertAttachK11L25_C23
public import Erdos556Lib.CertAttachK11L25_C24
public import Erdos556Lib.CertAttachK11L25_C25
public import Erdos556Lib.CertAttachK11L25_C26
public import Erdos556Lib.CertAttachK11L25_C27
public import Erdos556Lib.CertAttachK11L25_C28
public import Erdos556Lib.CertAttachK11L25_C29
public import Erdos556Lib.CertAttachK11L25_C30
public import Erdos556Lib.CertAttachK11L25_C31
public import Erdos556Lib.CertAttachK11L25_C32

@[expose] public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK11L25
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 2097168) (.leaf 4194336)) (.node (.leaf 8388672) (.leaf 16777344))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 8421376))) (.node (.node (.leaf 16842752) (.leaf 131073)) (.node (.leaf 262146) (.leaf 524292)))) (.node (.node (.node (.leaf 1048584) (.leaf 0)) z1) z2))) z5)

private theorem forb0Lit_eq : buildForb0 25 1 = forb0Lit := by rfl

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb0Lit v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 25) && avail.testBit v) = true) :
    checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 chosen cpop avail (.split v yes no) = true := by
  rw [← forb0Lit_eq] at hyes
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

noncomputable def topEnum : AttachEnum :=
  (.split 24 (.skipNonCanon false 4) (.split 23 sub_0 (.split 22 sub_1 (.split 21 (.skipNonCanon false 24) (.split 20 sub_2 (.split 19 sub_3 (.split 18 (.split 17 (.split 16 sub_5 (.split 15 sub_6 (.split 12 sub_7 (.split 11 (.split 10 sub_24 sub_25) sub_8)))) (.split 16 (.split 15 sub_10 (.split 13 sub_16 (.split 11 sub_17 (.split 10 (.split 9 (.split 8 sub_31 sub_32) sub_23) sub_19)))) (.split 15 sub_22 (.split 13 sub_26 (.split 12 sub_27 sub_28))))) (.split 17 (.split 16 (.split 15 sub_11 (.split 14 sub_15 (.split 11 sub_18 (.split 10 sub_20 sub_21)))) (.split 15 sub_9 (.split 14 sub_12 (.split 12 sub_13 (.split 11 (.split 10 sub_29 sub_30) sub_14))))) sub_4))))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

-- Keep the mask at each split in numeral form to bound reduction depth.
theorem topEnum_ok : checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 0 0 33554431 topEnum = true := by
  unfold topEnum
  exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 33554431) (by
    exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 16777215) (by
      exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 8388607) (by
        exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 4194303) (by
          exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 2097151) (by
            exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 1048575) (by
              exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 524287) (by
                exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 262143) (by
                  exact sub_4_ok
                ) (by
                  exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 122879) (by
                    exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 57343) (by
                      exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 24575) (by
                        exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 8191) (by
                          exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 4095) (by
                            exact sub_14_ok
                          ) (by
                            exact split_ok_helper (chosen := 133120) (cpop := 2) (avail := 1919) (by
                              exact sub_30_ok
                            ) (by
                              exact sub_29_ok
                            ) (by rfl)
                          ) (by rfl)
                        ) (by
                          exact sub_13_ok
                        ) (by rfl)
                      ) (by
                        exact sub_12_ok
                      ) (by rfl)
                    ) (by
                      exact sub_9_ok
                    ) (by rfl)
                  ) (by
                    exact split_ok_helper (chosen := 196608) (cpop := 2) (avail := 53247) (by
                      exact split_ok_helper (chosen := 196608) (cpop := 2) (avail := 20479) (by
                        exact split_ok_helper (chosen := 196608) (cpop := 2) (avail := 4095) (by
                          exact split_ok_helper (chosen := 196608) (cpop := 2) (avail := 2047) (by
                            exact sub_21_ok
                          ) (by
                            exact sub_20_ok
                          ) (by rfl)
                        ) (by
                          exact sub_18_ok
                        ) (by rfl)
                      ) (by
                        exact sub_15_ok
                      ) (by rfl)
                    ) (by
                      exact sub_11_ok
                    ) (by rfl)
                  ) (by rfl)
                ) (by rfl)
              ) (by
                exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 245759) (by
                  exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 114687) (by
                    exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 49151) (by
                      exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 16383) (by
                        exact split_ok_helper (chosen := 262144) (cpop := 1) (avail := 8191) (by
                          exact sub_28_ok
                        ) (by
                          exact sub_27_ok
                        ) (by rfl)
                      ) (by
                        exact sub_26_ok
                      ) (by rfl)
                    ) (by
                      exact sub_22_ok
                    ) (by rfl)
                  ) (by
                    exact split_ok_helper (chosen := 327680) (cpop := 2) (avail := 45055) (by
                      exact split_ok_helper (chosen := 327680) (cpop := 2) (avail := 12287) (by
                        exact split_ok_helper (chosen := 327680) (cpop := 2) (avail := 4095) (by
                          exact split_ok_helper (chosen := 327680) (cpop := 2) (avail := 2047) (by
                            exact sub_19_ok
                          ) (by
                            exact split_ok_helper (chosen := 328704) (cpop := 3) (avail := 959) (by
                              exact sub_23_ok
                            ) (by
                              exact split_ok_helper (chosen := 329216) (cpop := 4) (avail := 415) (by
                                exact sub_32_ok
                              ) (by
                                exact sub_31_ok
                              ) (by rfl)
                            ) (by rfl)
                          ) (by rfl)
                        ) (by
                          exact sub_17_ok
                        ) (by rfl)
                      ) (by
                        exact sub_16_ok
                      ) (by rfl)
                    ) (by
                      exact sub_10_ok
                    ) (by rfl)
                  ) (by rfl)
                ) (by
                  exact split_ok_helper (chosen := 393216) (cpop := 2) (avail := 106495) (by
                    exact split_ok_helper (chosen := 393216) (cpop := 2) (avail := 40959) (by
                      exact split_ok_helper (chosen := 393216) (cpop := 2) (avail := 8191) (by
                        exact split_ok_helper (chosen := 393216) (cpop := 2) (avail := 4095) (by
                          exact sub_8_ok
                        ) (by
                          exact split_ok_helper (chosen := 395264) (cpop := 3) (avail := 1919) (by
                            exact sub_25_ok
                          ) (by
                            exact sub_24_ok
                          ) (by rfl)
                        ) (by rfl)
                      ) (by
                        exact sub_7_ok
                      ) (by rfl)
                    ) (by
                      exact sub_6_ok
                    ) (by rfl)
                  ) (by
                    exact sub_5_ok
                  ) (by rfl)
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
    (h : checkAttachEnum 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 0 0 33554431 e = true) :
    checkAttachNode 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 (.branch none [] e) = true := by
  rw [checkAttachNode.eq_def]
  exact h

theorem cert_ok : checkAttachNode 11 1 6 26 15 64 (buildForb0 25 1) [] 0 25 cert = true :=
  branch_ok topEnum topEnum_ok

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 25 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 11 ≤ u → u < 12 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 12 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 64) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      6 * (S \ Finset.univ.image f).card + 26 :=
  attach_cert_sound (k := 11) (m := 1) (p := 6) (b := 26) (mn := 15) (mx := 64)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK11L25
