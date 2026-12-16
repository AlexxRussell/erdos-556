module

public import Erdos556Lib.OddCond7Cert
public import Erdos556Lib.CertCond7K12L27_Trie
public import Erdos556Lib.CertCond7K12L27_Cache
public import Erdos556Lib.CertCond7K12L27_D1
public import Erdos556Lib.CertCond7K12L27_D2
public import Erdos556Lib.CertCond7K12L27_D3
public import Erdos556Lib.CertCond7K12L27_D5
public import Erdos556Lib.CertCond7K12L27_D6
public import Erdos556Lib.CertCond7K12L27_D7
public import Erdos556Lib.CertCond7K12L27_D8
public import Erdos556Lib.CertCond7K12L27_D9
public import Erdos556Lib.CertCond7K12L27_D10
public import Erdos556Lib.CertCond7K12L27_D11
public import Erdos556Lib.CertCond7K12L27_D12
public import Erdos556Lib.CertCond7K12L27_D13
public import Erdos556Lib.CertCond7K12L27_M0
public import Erdos556Lib.CertCond7K12L27_M1
public import Erdos556Lib.CertCond7K12L27_M2
public import Erdos556Lib.CertCond7K12L27_M3
public import Erdos556Lib.CertCond7K12L27_M4
public import Erdos556Lib.CertCond7K12L27_M5
public import Erdos556Lib.CertCond7K12L27_M6
public import Erdos556Lib.CertCond7K12L27_M7
public import Erdos556Lib.CertCond7K12L27_M8
public import Erdos556Lib.CertCond7K12L27_M9
public import Erdos556Lib.CertCond7K12L27_M10
public import Erdos556Lib.CertCond7K12L27_M11
public import Erdos556Lib.CertCond7K12L27_M12
public import Erdos556Lib.CertCond7K12L27_M13

@[expose] public section

open OddMidCond7

namespace CertCond7K12L27
set_option maxHeartbeats 4000000

theorem fExt_d1_sound : FExtOneSound 12 1 fExt_d1 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d1_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d2_sound : FExtOneSound 12 2 fExt_d2 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d2_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d3_sound : FExtOneSound 12 3 fExt_d3 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d3_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d5_sound : FExtOneSound 12 5 fExt_d5 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d5_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d6_sound : FExtOneSound 12 6 fExt_d6 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d6_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d7_sound : FExtOneSound 12 7 fExt_d7 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d7_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d8_sound : FExtOneSound 12 8 fExt_d8 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d8_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d9_sound : FExtOneSound 12 9 fExt_d9 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d9_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d10_sound : FExtOneSound 12 10 fExt_d10 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d10_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d11_sound : FExtOneSound 12 11 fExt_d11 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d11_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d12_sound : FExtOneSound 12 12 fExt_d12 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d12_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem fExt_d13_sound : FExtOneSound 12 13 fExt_d13 := by
  obtain ⟨_, hcheck, htrie⟩ := fExt_d13_ok
  exact fExtOneSound_of_check (by decide) hcheck htrie

theorem sExt_sound : SExtSound 12 sExtMasks := by
  obtain ⟨_, hlen, hcheck, hmask⟩ := sExt_ok
  exact sExtSound_of_list (by decide) hlen hcheck hmask

theorem fPure_sound : FPureSound 12 fPureMasks := by
  obtain ⟨_, hlen, hcheck, hmask⟩ := fPure_ok
  exact fPureSound_of_list (by decide) hlen hcheck hmask

theorem fExt_sound : FExtSound 12 fExtTries := by
  intro d
  match d with
  | 0 => exact @fExtOneSound_empty 12 0
  | 1 => exact @fExt_d1_sound
  | 2 => exact @fExt_d2_sound
  | 3 => exact @fExt_d3_sound
  | 4 => exact @fExtOneSound_empty 12 4
  | 5 => exact @fExt_d5_sound
  | 6 => exact @fExt_d6_sound
  | 7 => exact @fExt_d7_sound
  | 8 => exact @fExt_d8_sound
  | 9 => exact @fExt_d9_sound
  | 10 => exact @fExt_d10_sound
  | 11 => exact @fExt_d11_sound
  | 12 => exact @fExt_d12_sound
  | 13 => exact @fExt_d13_sound
  | n + 14 => exact @fExtOneSound_empty 12 (n + 14)

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : CondEnum}
    (hno : checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (gap4Forb 27 v)) yes = true)
    (hv : (decide (v < 27) && avail.testBit v) = true) :
    checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries chosen cpop avail (.split v yes no) = true := by
  rw [Bool.and_eq_true] at hv
  simp only [checkCondEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

noncomputable def topEnum : CondEnum :=
  (.split 26 (.skipNonCanon false 4) (.split 25 sub_0 (.split 24 sub_1 (.split 23 (.skipNonCanon false 26) (.split 22 sub_2 (.split 21 sub_3 (.split 20 (.split 19 sub_8 (.split 18 sub_9 (.split 17 sub_12 sub_13))) (.split 19 (.split 18 sub_7 (.split 17 sub_10 sub_11)) (.split 18 sub_4 (.split 17 sub_5 sub_6))))))))))

theorem topEnum_ok : checkCondEnum 12 74 7 sExtMasks fPureMasks fExtTries 0 0 134217727 topEnum = true := by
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
                      exact sub_6_ok
                    ) (by
                      exact sub_5_ok
                    ) (by rfl)
                  ) (by
                    exact sub_4_ok
                  ) (by rfl)
                ) (by
                  exact split_ok_helper (by
                    exact split_ok_helper (by
                      exact sub_11_ok
                    ) (by
                      exact sub_10_ok
                    ) (by rfl)
                  ) (by
                    exact sub_7_ok
                  ) (by rfl)
                ) (by rfl)
              ) (by
                exact split_ok_helper (by
                  exact split_ok_helper (by
                    exact split_ok_helper (by
                      exact sub_13_ok
                    ) (by
                      exact sub_12_ok
                    ) (by rfl)
                  ) (by
                    exact sub_9_ok
                  ) (by rfl)
                ) (by
                  exact sub_8_ok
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
    {S : Finset V} {f : Fin 27 → V}
    (hf : OddMid.Cyc G S f) (hno : ¬ OddMid.HasC G S 25)
    {x : V} (hxS : x ∈ S) (hx_notC : x ∉ OddMid.verts f)
    (hxdeg : 7 ≤ OddMid.deg G (OddMid.verts f) x) :
    OddMid.edges G (OddMid.verts f) ≤ 27 + 74 :=
  cond7_bound_of_cert (k := 12) (H := 74) (r := 7) (by omega)
    sExt_sound fPure_sound fExt_sound topEnum_ok hf hno hxS hx_notC hxdeg

end CertCond7K12L27
