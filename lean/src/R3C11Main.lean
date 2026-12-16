import R3C11Assembly
import UniversalStability3k1
import C11StrongBridge
import C11SparseBranchB
import C11DenseBranchA

/-!
# The three-colour Ramsey number of the eleven-cycle

Coverage forces a colour with at least 274 edges. In a colouring avoiding
the cycle, the Strong Bridge bounds every independence number by 15, so
each colour has at most 273 edges. The lower bounds on all smaller orders
and the symmetric function on forty vertices come from C11Lower40.
-/

open SimpleGraph

namespace R3C11Main

theorem r3_c11_upper_bound_41 :
    ∀ c : Fin 3 → SimpleGraph (Fin 41), IsEdgeColouring (⊤ : SimpleGraph (Fin 41)) c →
      ∃ i : Fin 3, cycleGraph 11 ⊑ c i :=
  r3_c11_upper_bound_41_of_bounds C11StrongBridge.strong_bridge_alpha_le_15
    C11Extremal.edge_le_273

theorem r3_c11_eq_41 : multicolourRamsey (cycleGraph 11) 3 = 41 :=
  r3_c11_eq_41_of_bounds C11StrongBridge.strong_bridge_alpha_le_15 C11Extremal.edge_le_273

theorem referee_raw_r3_c11_upper_bound :
    ∀ f : Fin 41 → Fin 41 → Fin 3, (∀ u v, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 11 → Fin 41), Function.Injective v ∧
        ∀ i : Fin 11, v i ≠ v (i + 1) ∧ f (v i) (v (i + 1)) = col :=
  referee_raw_r3_c11_upper_bound_of_upper r3_c11_upper_bound_41

#print axioms r3_c11_lower_bound_of_le_40
#print axioms r3_c11_lower_bound_40
#print axioms r3_c11_upper_bound_41
#print axioms r3_c11_eq_41
#print axioms referee_raw_r3_c11_upper_bound
#print axioms referee_raw_r3_c11_lower_bound

end R3C11Main
