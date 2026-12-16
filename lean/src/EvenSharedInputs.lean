import EvenMarksInput
import EvenCoreGraph
import EvenShortcuts
import EvenShortStep

/-! Adapters to the shared structural theorems. These are independent of the
certificate data. The two distance conventions differ only at the diameter. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1200000

theorem suppliedLong : LongStep := by
  intro V _ G _ S k hk hn he hd no
  exact long_step hk hn he hd no

theorem total_eq_shortcutSum (k m : ℕ) (hm : 4 ≤ m) (ev : Even m) :
    total (distTerm k m) (m/2+1) = shortcutSum k m := by
  have lo : 2 ≤ m/2 := by omega
  have hi : 2*(m/2) = m := by obtain ⟨j,hj⟩ := ev; omega
  have diam : distTerm k m (m/2) = shortcutCap k m (m/2)/2 := by
    rw [distTerm,if_neg (by omega),shortcutCap,if_pos hi]
    split <;> rfl
  rw [total,diam,total_eq,← sum_range_add_sum_Ico (distTerm k m) lo,shortcutSum]
  have init : ∑ i ∈ range 2, distTerm k m i = 0 := by
    apply sum_eq_zero
    intro i hi'
    exact if_pos (mem_range.mp hi')
  rw [init,zero_add]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  have ne : 2*d ≠ m := by omega
  simp [distTerm,shortcutCap,not_lt_of_ge h1,ne]

theorem suppliedCaps : Caps := by
  intro V _ G _ S k m f hk hm he c no
  constructor
  · have h := shortcut_edges_le hk hm he c no
    rw [← total_eq_shortcutSum k m (by omega) he] at h
    unfold distanceCap
    split
    next large =>
      have hg := shortcut_edges_large hk hm he c no large
      have eq : m*(k+1) = 2*m+(k-1)*m := by
        rw [show k+1 = 2+(k-1) by omega,mul_add,mul_comm m 2,mul_comm m]
      rw [eq] at hg
      change edges G (verts f) ≤ m + min (total (distTerm k m) (m/2+1)) ((k-1)*m/2)
      have h2 : edges G (verts f) ≤ m + (k-1)*m/2 := by omega
      omega
    · exact h
  · intro x hx
    unfold outsideCap
    split
    next large => exact shortcut_deg_four hk hm he c no large hx
    · exact shortcut_deg_half hk hm he c no hx

theorem suppliedShort : ShortStep := by
  intro V _ G _ S k D
  exact short_step G S k D

theorem suppliedDetails : ShortInputs := by
  constructor
  · intro V _ G _ S k D
    exact seven_marks_max G S k D
  · intro V _ G _ S s b D
    exact marked_path G S s b D
  · intro V _ G _ S L D f
    exact heavy_budget

#print axioms suppliedLong
#print axioms suppliedCaps
#print axioms suppliedShort
#print axioms suppliedDetails
end Even556.Small
