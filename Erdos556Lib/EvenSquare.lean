module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! The square case, by counting walks of length two and oriented triangles. -/
open SimpleGraph Finset

namespace Even556
namespace Square

variable {V : Type} {G : SimpleGraph V}

/-- Reading the two common neighbours alternately with the two endpoints
gives an injective graph homomorphism from the square. -/
theorem contains_four {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b)
    (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y) :
    cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V := ![x, a, y, b]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (hxy h).elim | exact (hab h).elim
      | exact (hax.ne h).elim | exact (hay.ne h).elim
      | exact (hbx.ne h).elim | exact (hby.ne h).elim
      | exact (hxy h.symm).elim | exact (hab h.symm).elim
      | exact (hax.ne h.symm).elim | exact (hay.ne h.symm).elim
      | exact (hbx.ne h.symm).elim | exact (hby.ne h.symm).elim
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hax | exact hay | exact hbx | exact hby
    | exact hax.symm | exact hay.symm | exact hbx.symm | exact hby.symm
    | exact False.elim (by revert hij; decide)

variable (G) [DecidableRel G.Adj]

private def A (x y : V) : ℕ := if G.Adj x y then 1 else 0

private lemma A_symm (x y : V) : A G x y = A G y x := by
  simp only [A, G.adj_comm x y]

variable [Fintype V]

private lemma row (x : V) : ∑ y, A G x y = G.degree x := by
  simp only [A, sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

private def walks (x y : V) := ∑ z, A G z x * A G z y

private lemma walks_diag (x : V) : walks G x x = G.degree x := by
  rw [walks, ← row]
  apply sum_congr rfl
  intro z _
  rw [A_symm G z x]
  unfold A
  split <;> simp

private lemma walks_le_one (h : ¬cycleGraph 4 ⊑ G) {x y : V} (hne : x ≠ y) :
    walks G x y ≤ 1 := by
  have hw : walks G x y = (univ.filter (fun z => G.Adj z x ∧ G.Adj z y)).card := by
    rw [walks, ← Nat.cast_id ((univ.filter (fun z => G.Adj z x ∧ G.Adj z y)).card),
      natCast_card_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp [A, hx, hy]
  rw [hw, card_le_one]
  intro a ha b hb
  by_contra hab
  exact h (contains_four hne hab (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
    (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2)

private lemma walks_sum :
    ∑ x, ∑ y, walks G x y = ∑ z, G.degree z * G.degree z := by
  unfold walks
  simp_rw [show ∀ x, (∑ y, ∑ z, A G z x * A G z y) =
    ∑ z, ∑ y, A G z x * A G z y from fun _ => sum_comm]
  rw [sum_comm]
  simp_rw [← mul_sum, row, ← sum_mul, row]

private def cap [DecidableEq V] (x y : V) := if x = y then G.degree x else 1

private lemma cap_sum [DecidableEq V] (hn : Fintype.card V = 13) :
    ∑ x, ∑ y, cap G x y = (∑ x, G.degree x) + 156 := by
  have hc (x : V) : ∑ y, cap G x y = G.degree x + 12 := by
    rw [← sum_erase_add _ _ (mem_univ x)]
    have h1 : ∑ y ∈ univ.erase x, cap G x y = ∑ _y ∈ univ.erase x, 1 := by
      exact sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy).symm
    rw [h1, sum_const, card_erase_of_mem (mem_univ x), card_univ, hn]
    simp [cap, add_comm]
  simp_rw [hc, sum_add_distrib]
  simp [hn]

/-- The tangent inequality at degree four forces saturation of all the
off-diagonal bounds, as well as a total degree of exactly 52. -/
private lemma saturation [DecidableEq V] (hn : Fintype.card V = 13)
    (h : ¬cycleGraph 4 ⊑ G) (hd : 52 ≤ ∑ x, G.degree x) :
    (∑ x, G.degree x) = 52 ∧ ∀ x y, x ≠ y → walks G x y = 1 := by
  have hcap (x : V) (_ : x ∈ univ) (y : V) (_ : y ∈ univ) :
      walks G x y ≤ cap G x y := by
    by_cases he : x = y
    · subst y
      simp [cap, walks_diag]
    · rw [cap, if_neg he]
      exact walks_le_one G h he
  have hr (x : V) (hx : x ∈ univ) := sum_le_sum (hcap x hx)
  have hu := sum_le_sum hr
  have hl : 8 * (∑ x, G.degree x) ≤ (∑ x, ∑ y, walks G x y) + 208 := by
    rw [walks_sum]
    have hh (x : V) (_ : x ∈ univ) : 8 * G.degree x ≤ G.degree x * G.degree x + 16 := by
      nlinarith [sq_nonneg ((G.degree x : ℤ) - 4)]
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_univ, hn]
      using sum_le_sum hh
  have ht := cap_sum G hn
  refine ⟨by omega, ?_⟩
  have hs := (sum_eq_sum_iff_of_le hr).mp (by omega)
  intro x y hxy
  have he := (sum_eq_sum_iff_of_le (hcap x (mem_univ _))).mp
    (hs x (mem_univ _)) y (mem_univ _)
  simpa [cap, hxy] using he

private def tri (x y z : V) := A G x y * (A G z x * A G z y)

omit [Fintype V] in
private lemma tri_rot (x y z : V) : tri G y z x = tri G x y z := by
  unfold tri
  rw [A_symm G y z, A_symm G x z]
  ac_rfl

private lemma sum_rot (f : V → V → V → ℕ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [LinearOrder V]

/-- Select the rotation whose first vertex has the least label. -/
private def rooted (x y z : V) :=
  if x < y ∧ x < z then tri G x y z else 0

omit [Fintype V] in
private lemma split_tri (x y z : V) :
    tri G x y z = rooted G x y z + rooted G y z x + rooted G z x y := by
  unfold rooted
  rw [tri_rot G y z x, tri_rot G x y z]
  by_cases hxy : x = y
  · subst y
    simp [tri, A]
  by_cases hyz : y = z
  · subst z
    simp [tri, A]
  by_cases hxz : x = z
  · subst z
    simp [tri, A]
  have hmin : (x < y ∧ x < z) ∨ (y < z ∧ y < x) ∨ (z < x ∧ z < y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rcases lt_or_gt_of_ne hxz with g | g
      · exact .inl ⟨h, g⟩
      · exact .inr (.inr ⟨g, g.trans h⟩)
    · rcases lt_or_gt_of_ne hyz with g | g
      · exact .inr (.inl ⟨g, h⟩)
      · exact .inr (.inr ⟨g.trans h, g⟩)
  rcases hmin with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ <;> simp [h, g, h.not_gt, g.not_gt]

private lemma three_dvd (h : ∀ x y, x ≠ y → walks G x y = 1) :
    3 ∣ ∑ x, G.degree x := by
  have htri (x y : V) : (∑ z, tri G x y z) = A G x y := by
    unfold tri
    rw [← mul_sum, ← walks]
    by_cases hxy : x = y
    · subst y
      simp [A]
    · rw [h x y hxy, mul_one]
  have hs : (∑ x, ∑ y, ∑ z, tri G x y z) = ∑ x, G.degree x := by
    simp_rw [htri, row]
  refine ⟨∑ x, ∑ y, ∑ z, rooted G x y z, ?_⟩
  rw [← hs]
  simp_rw [split_tri, sum_add_distrib]
  rw [sum_rot (fun x y z => rooted G y z x), sum_rot (rooted G)]
  omega

theorem card_lt (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (h : ¬cycleGraph 4 ⊑ G) : G.edgeFinset.card < 26 := by
  by_contra! he
  have hd : 52 ≤ ∑ x, G.degree x := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  obtain ⟨hd', hw⟩ := saturation G (Fintype.card_fin 13) h hd
  have hdiv := three_dvd G hw
  rw [hd'] at hdiv
  omega

end Square

theorem square_bound : Bound 2 := by
  intro G inst h
  have he := Square.card_lt G h
  change 6 * G.edgeFinset.card < 13 * 12
  omega

end Even556
