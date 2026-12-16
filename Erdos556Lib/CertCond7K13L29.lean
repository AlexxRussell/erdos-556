module

public import Erdos556Lib.OddCond7Cert
public import Erdos556Lib.CertCond7K13L29_Trie
public import Erdos556Lib.CertCond7K13L29_Cache
public import Erdos556Lib.CertCond7K13L29_D1
public import Erdos556Lib.CertCond7K13L29_D2
public import Erdos556Lib.CertCond7K13L29_D3
public import Erdos556Lib.CertCond7K13L29_D5
public import Erdos556Lib.CertCond7K13L29_D6
public import Erdos556Lib.CertCond7K13L29_D7
public import Erdos556Lib.CertCond7K13L29_D8
public import Erdos556Lib.CertCond7K13L29_D9
public import Erdos556Lib.CertCond7K13L29_D10
public import Erdos556Lib.CertCond7K13L29_D11
public import Erdos556Lib.CertCond7K13L29_D12
public import Erdos556Lib.CertCond7K13L29_D13
public import Erdos556Lib.CertCond7K13L29_D14
public import Erdos556Lib.CertCond7K13L29_M0
public import Erdos556Lib.CertCond7K13L29_M1
public import Erdos556Lib.CertCond7K13L29_M2
public import Erdos556Lib.CertCond7K13L29_M3
public import Erdos556Lib.CertCond7K13L29_M4
public import Erdos556Lib.CertCond7K13L29_M5
public import Erdos556Lib.CertCond7K13L29_M6
public import Erdos556Lib.CertCond7K13L29_M7
public import Erdos556Lib.CertCond7K13L29_M8
public import Erdos556Lib.CertCond7K13L29_M9
public import Erdos556Lib.CertCond7K13L29_M10
public import Erdos556Lib.CertCond7K13L29_M11
public import Erdos556Lib.CertCond7K13L29_M12
public import Erdos556Lib.CertCond7K13L29_M13
public import Erdos556Lib.CertCond7K13L29_M14
public import Erdos556Lib.CertCond7K13L29_M15
public import Erdos556Lib.CertCond7K13L29_M16
public import Erdos556Lib.CertCond7K13L29_M17
public import Erdos556Lib.CertCond7K13L29_M18
public import Erdos556Lib.CertCond7K13L29_M19
public import Erdos556Lib.CertCond7K13L29_M20
public import Erdos556Lib.CertCond7K13L29_M21
public import Erdos556Lib.CertCond7K13L29_M22
public import Erdos556Lib.CertCond7K13L29_M23
public import Erdos556Lib.CertCond7K13L29_M24
public import Erdos556Lib.CertCond7K13L29_M25
public import Erdos556Lib.CertCond7K13L29_M26
public import Erdos556Lib.CertCond7K13L29_M27
public import Erdos556Lib.CertCond7K13L29_M28

@[expose] public section

open OddMidCond7

namespace CertCond7K13L29
set_option maxHeartbeats 4000000

theorem fExt_d1_sound : FExtOneSound 13 1 fExt_d1 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d1_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d2_sound : FExtOneSound 13 2 fExt_d2 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d2_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d3_sound : FExtOneSound 13 3 fExt_d3 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d3_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d5_sound : FExtOneSound 13 5 fExt_d5 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d5_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d6_sound : FExtOneSound 13 6 fExt_d6 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d6_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d7_sound : FExtOneSound 13 7 fExt_d7 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d7_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d8_sound : FExtOneSound 13 8 fExt_d8 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d8_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d9_sound : FExtOneSound 13 9 fExt_d9 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d9_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d10_sound : FExtOneSound 13 10 fExt_d10 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d10_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d11_sound : FExtOneSound 13 11 fExt_d11 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d11_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d12_sound : FExtOneSound 13 12 fExt_d12 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d12_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d13_sound : FExtOneSound 13 13 fExt_d13 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d13_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d14_sound : FExtOneSound 13 14 fExt_d14 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d14_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem sExt_sound : SExtSound 13 sExtMasks := by
  obtain ⟨_, hlen, hcheck, hmask⟩ := sExt_ok
  exact sExtSound_of_list (by decide) hlen hcheck hmask

theorem fPure_sound : FPureSound 13 fPureMasks := by
  obtain ⟨_, hlen, hcheck, hmask⟩ := fPure_ok
  exact fPureSound_of_list (by decide) hlen hcheck hmask

theorem fExt_sound : FExtSound 13 fExtTries := by
  intro d
  match d with
  | 0 => exact @fExtOneSound_empty 13 0
  | 1 => exact @fExt_d1_sound
  | 2 => exact @fExt_d2_sound
  | 3 => exact @fExt_d3_sound
  | 4 => exact @fExtOneSound_empty 13 4
  | 5 => exact @fExt_d5_sound
  | 6 => exact @fExt_d6_sound
  | 7 => exact @fExt_d7_sound
  | 8 => exact @fExt_d8_sound
  | 9 => exact @fExt_d9_sound
  | 10 => exact @fExt_d10_sound
  | 11 => exact @fExt_d11_sound
  | 12 => exact @fExt_d12_sound
  | 13 => exact @fExt_d13_sound
  | 14 => exact @fExt_d14_sound
  | n + 15 => exact @fExtOneSound_empty 13 (n + 15)

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : CondEnum}
    (hno : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (gap4Forb 29 v)) yes = true)
    (hv : (decide (v < 29) && avail.testBit v) = true) :
    checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkCondEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

noncomputable def topEnum : CondEnum :=
  (.split 28 (.skipNonCanon false 4) (.split 27 sub_0 (.split 26 sub_1 (.split 25 (.skipNonCanon false 28) (.split 24 sub_2 (.split 23 sub_3 (.split 22 (.split 21 sub_9 (.split 20 sub_10 (.split 19 sub_11 (.split 17 sub_18 sub_19)))) (.split 21 (.split 20 sub_4 (.split 19 sub_5 (.split 18 sub_8 (.split 16 sub_16 (.split 15 sub_27 sub_28))))) (.split 20 (.split 19 sub_6 (.split 18 sub_7 (.split 17 sub_13 (.split 15 sub_23 sub_24)))) (.split 19 (.split 18 sub_12 (.split 17 sub_17 (.split 16 sub_21 sub_22))) (.split 18 (.split 17 sub_20 (.split 16 sub_25 sub_26)) (.split 17 sub_14 sub_15))))))))))))

theorem topEnum_ok : checkCondEnum 13 95 7 sExtMasks fPureMasks fExtTries 0 0 536870911 topEnum = true := by
  unfold topEnum
  exact split_ok_helper (by
    exact split_ok_helper (by
      exact split_ok_helper (by
        exact split_ok_helper (by
          exact split_ok_helper (by
            exact split_ok_helper (by
              exact split_ok_helper (by
                exact split_ok_helper (by
                  exact split_ok_helper (by
                    exact split_ok_helper (by
                      exact split_ok_helper (by
                        exact split_ok_helper (by
                          exact sub_15_ok
                        ) (by
                          exact sub_14_ok
                        ) (by rfl)
                      ) (by
                        exact split_ok_helper (by
                          exact split_ok_helper (by
                            exact sub_26_ok
                          ) (by
                            exact sub_25_ok
                          ) (by rfl)
                        ) (by
                          exact sub_20_ok
                        ) (by rfl)
                      ) (by rfl)
                    ) (by
                      exact split_ok_helper (by
                        exact split_ok_helper (by
                          exact split_ok_helper (by
                            exact sub_22_ok
                          ) (by
                            exact sub_21_ok
                          ) (by rfl)
                        ) (by
                          exact sub_17_ok
                        ) (by rfl)
                      ) (by
                        exact sub_12_ok
                      ) (by rfl)
                    ) (by rfl)
                  ) (by
                    exact split_ok_helper (by
                      exact split_ok_helper (by
                        exact split_ok_helper (by
                          exact split_ok_helper (by
                            exact sub_24_ok
                          ) (by
                            exact sub_23_ok
                          ) (by rfl)
                        ) (by
                          exact sub_13_ok
                        ) (by rfl)
                      ) (by
                        exact sub_7_ok
                      ) (by rfl)
                    ) (by
                      exact sub_6_ok
                    ) (by rfl)
                  ) (by rfl)
                ) (by
                  exact split_ok_helper (by
                    exact split_ok_helper (by
                      exact split_ok_helper (by
                        exact split_ok_helper (by
                          exact split_ok_helper (by
                            exact sub_28_ok
                          ) (by
                            exact sub_27_ok
                          ) (by rfl)
                        ) (by
                          exact sub_16_ok
                        ) (by rfl)
                      ) (by
                        exact sub_8_ok
                      ) (by rfl)
                    ) (by
                      exact sub_5_ok
                    ) (by rfl)
                  ) (by
                    exact sub_4_ok
                  ) (by rfl)
                ) (by rfl)
              ) (by
                exact split_ok_helper (by
                  exact split_ok_helper (by
                    exact split_ok_helper (by
                      exact split_ok_helper (by
                        exact sub_19_ok
                      ) (by
                        exact sub_18_ok
                      ) (by rfl)
                    ) (by
                      exact sub_11_ok
                    ) (by rfl)
                  ) (by
                    exact sub_10_ok
                  ) (by rfl)
                ) (by
                  exact sub_9_ok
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

theorem cond7_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 29 → V}
    (hf : OddMid.Cyc G S f) (hno : ¬ OddMid.HasC G S 27)
    {x : V} (hxS : x ∈ S) (hx_notC : x ∉ OddMid.verts f)
    (hxdeg : 7 ≤ OddMid.deg G (OddMid.verts f) x) :
    OddMid.edges G (OddMid.verts f) ≤ 29 + 95 :=
  cond7_bound_of_cert (k := 13) (H := 95) (r := 7) (by omega)
    sExt_sound fPure_sound fExt_sound topEnum_ok hf hno hxS hx_notC hxdeg

end CertCond7K13L29
