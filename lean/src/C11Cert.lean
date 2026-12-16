import C11CertExterior
import C11CertRotate
import C11CertData13
import C11CertData15
import C11CertData17
import C11CertData19
import C11CertData21
import C11CertData23
import C11CertData25
import C11CertData27
import C11CertData29
import C11CertData31
import C11CertData33
import C11CertData35
import C11CertData37
import C11CertData39
import C11CertData41

/-! Local chord and exterior degree bounds on shortest long odd cycles. -/
open SimpleGraph Finset
namespace C11Extremal
open Cert

theorem all_covered (n : ℕ) (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1) :
    ∀ d ∈ [2,4,6,8], Covered n d := by
  obtain ⟨k,hk,he⟩ : ∃ k, k ≤ 14 ∧ n = 2 * k + 13 := ⟨(n-13)/2,by omega,by omega⟩
  subst n
  interval_cases k
  · exact covered13
  · exact covered15
  · exact covered17
  · exact covered19
  · exact covered21
  · exact covered23
  · exact covered25
  · exact covered27
  · exact covered29
  · exact covered31
  · exact covered33
  · exact covered35
  · exact covered37
  · exact covered39
  · exact covered41

theorem chord_bound (G : Graph) [DecidableRel G.Adj] : ChordBound G :=
  chord_bound_of_covered all_covered G

theorem shortOdd_edges {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}
    (c : Cyc G S f) (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k) :
    edges G (verts f) ≤ n + chordCap n :=
  chord_bound G c lo hi odd no

#print axioms all_covered
#print axioms chord_bound
#print axioms shortOdd_edges
#print axioms exterior_bound
#print axioms shortOdd_deg
end C11Extremal
