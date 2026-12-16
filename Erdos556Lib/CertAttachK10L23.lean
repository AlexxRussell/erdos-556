module

public import Erdos556Lib.OddAttachCertV3
public import Erdos556Lib.CertAttachK10L23_C0
public import Erdos556Lib.CertAttachK10L23_C1
public import Erdos556Lib.CertAttachK10L23_C2
public import Erdos556Lib.CertAttachK10L23_C3
public import Erdos556Lib.CertAttachK10L23_C4
public import Erdos556Lib.CertAttachK10L23_C5
public import Erdos556Lib.CertAttachK10L23_C6
public import Erdos556Lib.CertAttachK10L23_C7
public import Erdos556Lib.CertAttachK10L23_C8
public import Erdos556Lib.CertAttachK10L23_C9

@[expose] public section

open OddMidAttachV3 OddMidLocal

namespace CertAttachK10L23
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 524304) (.leaf 1048608)) (.node (.leaf 2097216) (.leaf 4194432))) (.node (.node (.leaf 257) (.leaf 514)) (.node (.leaf 1028) (.leaf 2056)))) (.node (.node (.node (.leaf 4112) (.leaf 8224)) (.node (.leaf 16448) (.leaf 32896))) (.node (.node (.leaf 65792) (.leaf 131584)) (.node (.leaf 263168) (.leaf 526336))))) (.node (.node (.node (.node (.leaf 1052672) (.leaf 2105344)) (.node (.leaf 4210688) (.leaf 32769))) (.node (.node (.leaf 65538) (.leaf 131076)) (.node (.leaf 262152) (.leaf 0)))) z3)) z5)

private theorem forb0Lit_eq : buildForb0 23 1 = forb0Lit := by rfl

private lemma split_ok_helper {v chosen cpop avail : ℕ} {yes no : AttachEnum}
    (hno : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 chosen cpop (avail - (1 <<< v)) no = true)
    (hyes : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 (chosen ||| (1 <<< v)) (cpop + 1) (bitDiff avail (forbGet forb0Lit v ||| (1 <<< v))) yes = true)
    (hv : (decide (v < 23) && avail.testBit v) = true) :
    checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 chosen cpop avail (.split v yes no) = true := by
  rw [← forb0Lit_eq] at hyes
  rw [Bool.and_eq_true] at hv
  simp only [checkAttachEnum, Bool.and_eq_true]
  refine ⟨⟨hv, hno⟩, ?_⟩
  split
  · rfl
  · exact hyes

noncomputable def topEnum : AttachEnum :=
  (.split 22 (.skipNonCanon false 4) (.split 21 sub_0 (.split 20 sub_1 (.split 19 (.skipNonCanon false 22) (.split 18 sub_2 (.split 17 (.split 16 sub_5 (.split 15 sub_8 sub_9)) (.split 16 (.split 15 sub_3 sub_4) (.split 15 sub_6 sub_7))))))))

noncomputable def cert : AttachNode := .branch none [] topEnum

-- Keep the mask at each split in numeral form to bound reduction depth.
theorem topEnum_ok : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 0 0 8388607 topEnum = true := by
  unfold topEnum
  exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 8388607) (by
    exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 4194303) (by
      exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 2097151) (by
        exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 1048575) (by
          exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 524287) (by
            exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 262143) (by
              exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 131071) (by
                exact split_ok_helper (chosen := 0) (cpop := 0) (avail := 65535) (by
                  exact sub_7_ok
                ) (by
                  exact sub_6_ok
                ) (by rfl)
              ) (by
                exact split_ok_helper (chosen := 65536) (cpop := 1) (avail := 61439) (by
                  exact sub_4_ok
                ) (by
                  exact sub_3_ok
                ) (by rfl)
              ) (by rfl)
            ) (by
              exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 122879) (by
                exact split_ok_helper (chosen := 131072) (cpop := 1) (avail := 57343) (by
                  exact sub_9_ok
                ) (by
                  exact sub_8_ok
                ) (by rfl)
              ) (by
                exact sub_5_ok
              ) (by rfl)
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
    (h : checkAttachEnum 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 0 0 8388607 e = true) :
    checkAttachNode 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 (.branch none [] e) = true := by
  rw [checkAttachNode.eq_def]
  exact h

theorem cert_ok : checkAttachNode 10 1 6 12 15 58 (buildForb0 23 1) [] 0 23 cert = true :=
  branch_ok topEnum topEnum_ok

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 23 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 10 ≤ u → u < 11 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 11 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 58) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      6 * (S \ Finset.univ.image f).card + 12 :=
  attach_cert_sound (k := 10) (m := 1) (p := 6) (b := 12) (mn := 15) (mx := 58)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

end CertAttachK10L23
