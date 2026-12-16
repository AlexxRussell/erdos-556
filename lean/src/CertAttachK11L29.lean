import OddAttachCertV3

open OddMidAttachV3 OddMidLocal

namespace CertAttachK11L29
set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

private abbrev z1 : Trie := .node (.leaf 0) (.leaf 0)
private abbrev z2 : Trie := .node z1 z1
private abbrev z3 : Trie := .node z2 z2
private abbrev z4 : Trie := .node z3 z3
private abbrev z5 : Trie := .node z4 z4
private abbrev z6 : Trie := .node z5 z5

private def forb0Lit : Trie := (.node (.node (.node (.node (.node (.node (.leaf 44040528) (.leaf 88081056)) (.node (.leaf 176162112) (.leaf 352324224))) (.node (.node (.leaf 167777537) (.leaf 335555074)) (.node (.leaf 134239237) (.leaf 268478474)))) (.node (.node (.node (.leaf 86037) (.leaf 172074)) (.node (.leaf 344148) (.leaf 688296))) (.node (.node (.leaf 1376592) (.leaf 2753184)) (.node (.leaf 5506368) (.leaf 11012736))))) (.node (.node (.node (.node (.leaf 22025472) (.leaf 44050944)) (.node (.leaf 88101888) (.leaf 176203776))) (.node (.node (.leaf 352407552) (.leaf 167944193)) (.node (.leaf 335888386) (.leaf 134905861)))) (.node (.node (.node (.leaf 269811722) (.leaf 2752533)) (.node (.leaf 5505066) (.leaf 11010132))) (.node (.node (.leaf 22020264) (.leaf 0)) z1)))) z5)

private theorem forb0Lit_eq : buildForb0 29 3 = forb0Lit := by rfl

noncomputable def cert : AttachNode :=
  (.branch none [] (.split 28 (.skipNonCanon false 4) (.split 27 (.split 26 (.skipNonCanon false 5) (.split 25 (.skipNonCanon false 26) (.skipNonCanon false 2))) (.split 26 (.split 25 (.skipNonCanon false 6) (.split 24 (.split 23 (.skipNonCanon false 8) (.split 21 (.skipNonCanon false 5) (.skipNonCanon false 5))) (.split 23 (.skipNonCanon false 8) (.skipNonCanon false 3)))) (.split 25 (.skipNonCanon false 28) (.split 24 (.split 23 (.skipNonCanon false 8) (.split 22 (.split 21 (.skipNonCanon false 10) (.split 19 (.split 17 (.split 12 (.split 10 (.skipNonCanon false 12) (.skipNonCanon false 12)) (.skipNonCanon false 12)) (.skipNonCanon false 10)) (.done 8 (.cover [(1,273),(1,1092),(1,8736),(1,34944),(1,4096),(1,131072)])))) (.split 21 (.skipNonCanon false 27) (.split 19 (.split 17 (.split 14 (.split 12 (.split 7 (.split 5 (.split 2 (.split 0 (.pin (.leafUnw 8 (some (.node (.node (.node (.node (.node (.node (.leaf 44040528) (.leaf 88081056)) (.node (.leaf 176162112) (.leaf 352356992))) (.node (.node (.leaf 167777537) (.leaf 335555074)) (.node (.leaf 134239237) (.leaf 268478474)))) (.node (.node (.node (.leaf 86037) (.leaf 172074)) (.node (.leaf 344148) (.leaf 688296))) (.node (.node (.leaf 18153808) (.leaf 69862048)) (.node (.leaf 139724096) (.leaf 11012744))))) (.node (.node (.node (.node (.leaf 22025472) (.leaf 111159808)) (.node (.leaf 222319616) (.leaf 444639232))) (.node (.node (.leaf 352407552) (.leaf 235053057)) (.node (.leaf 470106114) (.leaf 436895749)))) (.node (.node (.node (.leaf 269815818) (.leaf 279576597)) (.node (.leaf 7741482) (.leaf 15482964))) (.node (.node (.leaf 64487592) (.leaf 0)) z1)))) z5)) [(3,15,11244479002),(12,24,11551703138),(13,26,11617240170),(14,27,11652369010),(17,26,11622482058),(18,27,11656036498),(19,28,11689590938),(21,26,11622482090),(22,27,11656037554),(23,25,11588930234),(23,28,9529526970),(25,28,9529526986)] (.cover [(1,273),(1,546),(1,34952),(1,1092),(1,310902784),(1,17895424),(1,69345280),(1,138690560)]))) (.skipNonCanon false 27)) (.skipNonCanon false 24)) (.skipNonCanon false 17)) (.skipNonCanon false 17)) (.skipNonCanon false 15)) (.done 8 (.cover [(1,32),(1,128),(1,273),(1,1092),(1,4096)]))) (.done 8 (.cover [(1,128),(1,544),(1,273),(1,1092),(1,4096),(1,16384)]))) (.skipNonCanon false 5))))) (.done 8 (.cover [(1,2184),(1,1118208),(1,546),(1,1092),(1,273),(1,4472832),(1,8945664),(1,2236416)]))))))))

private theorem cert_ok_lit : checkAttachNode 11 3 8 8 15 60 forb0Lit [] 0 29 cert = true := by decide +kernel

theorem cert_ok : checkAttachNode 11 3 8 8 15 60 (buildForb0 29 3) [] 0 29 cert = true := by rw [forb0Lit_eq]; exact cert_ok_lit

theorem cross_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {f : Fin 29 → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, 11 ≤ u → u < 14 → ¬ HasCycleIn G S (2 * u + 1))
    (hdeg : ∀ i, 12 ≤ deg G S (f i))
    (hU_lo : 15 ≤ (S \ Finset.univ.image f).card)
    (hU_hi : (S \ Finset.univ.image f).card ≤ 60) :
    crossEdges G (S \ Finset.univ.image f) (Finset.univ.image f) ≤
      8 * (S \ Finset.univ.image f).card + 8 :=
  attach_cert_sound (k := 11) (m := 3) (p := 8) (b := 8) (mn := 15) (mx := 60)
    (by omega) (by omega) (by omega) (by omega)
    hf_inj hf_mem hf_adj hno hdeg hU_lo hU_hi cert cert_ok

#check cross_bound
#print axioms cross_bound
end CertAttachK11L29
