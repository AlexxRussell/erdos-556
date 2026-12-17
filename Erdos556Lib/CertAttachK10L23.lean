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

private def forb0Lit : Trie := ⟨1856893817507186358486979048587852735281393008005230914049073948608922050345633684093937137750229132534196330470016857581677347034602329243040806959550372542893695436493295185650173463970519777112773310723249642749313521353857561536614809928977451670923651670529724583746719211425329586973693318262685391400221632073421810285257015002762537420901448509673181106379300797453932939376746248121179257658188923551358655078657174274064⟩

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
