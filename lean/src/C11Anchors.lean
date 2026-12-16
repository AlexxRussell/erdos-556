import C11Good
import C11Paths
import C11Insert

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U W Y S : Finset V} {m : ℕ}

lemma filter_bound (F : SimpleGraph V) (x : V) (ap : A ⊆ P) :
    (A.filter (F.Adj x)).card ≤ (P.filter (F.Adj x)).card :=
  card_le_card (filter_subset_filter _ ap)

lemma complementary_filter {x : V} {E : Finset V} (sub : S ⊆ P \ E)
    (eq : P.filter (G.Adj x) = E) : (S.filter (G.Adj x)).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy',e⟩ := mem_filter.mp hy
  obtain ⟨hp,hn⟩ := mem_sdiff.mp (sub hy')
  exact hn (by rw [← eq]; exact mem_filter.mpr ⟨hp,e⟩)

lemma Colors.denseTen (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 10) (cp : IsCliqueSet G P) (ap : A ⊆ P) :
    ∀ x ∈ J \ heavy B A J, A.card ≤ (A.filter (R.Adj x)).card + 2 := by
  intro x hx
  have xp := disjoint_left.mp ds.symm (mem_sdiff.mp hx).1
  have := c.count (show x ∉ A from fun h => xp (ap h))
  have := light hx
  have := clique10 c.noG cp np xp
  have := filter_bound G x ap
  omega

lemma Colors.robustTen (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 10) (cp : IsCliqueSet G P) (ap : A ⊆ P)
    (na : 9 ≤ A.card) (nu : 6 ≤ (J \ heavy B A J).card) :
    Robust R A (J \ heavy B A J) :=
  anchorDense c.noR (ds.mono ap sdiff_subset) nu na (c.denseTen ds np cp ap)

/-- Insert in the whole nine-clique, even if the anchor omits its star center.
The fixed subset can be any |A|-2 vertices left after removing the common pair. -/
lemma Colors.robustNine (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 9) (cp : IsCliqueSet G P) (ap : A ⊆ P)
    (na : A.card = 8 ∨ A.card = 9) (nu : 12 ≤ (J \ heavy B A J).card) :
    ∃ W ⊆ J \ heavy B A J, (J \ heavy B A J).card ≤ W.card + 1 ∧ Robust R A W := by
  obtain ⟨W,sub,loss,E,_,ne,types⟩ := trim c.noG cp
    (ds.mono_right (show J \ heavy B A J ⊆ J from sdiff_subset)) (r := 2)
    (by decide) (by decide) (by omega)
  have := le_card_sdiff E A
  obtain ⟨T,ta,nt⟩ := exists_subset_card_eq (show A.card - 2 ≤ (A \ E).card by omega)
  have tp : T ⊆ P \ E := ta.trans (sdiff_subset_sdiff ap Subset.rfl)
  have tA : T ⊆ A := ta.trans sdiff_subset
  have dw := ds.mono_right (sub.trans sdiff_subset)
  refine ⟨W,sub,loss,anchorPair c.noR (dw.mono_left ap) (by omega) na tA (by omega) ?_⟩
  intro x hx
  have xp := disjoint_left.mp dw.symm hx
  have := light (sub hx)
  rcases types x hx with h | h
  · left
    have := c.count (show x ∉ A from fun k => xp (ap k))
    have := filter_bound G x ap
    omega
  · right
    have := c.count (show x ∉ T from fun k => xp (ap (tA k)))
    have := filter_bound B x tA
    have := complementary_filter tp h
    omega

/-- At most two discards from the light vertices leave eleven designated
helpers. All surviving endpoints, including undesignated ones, meet the five-set. -/
lemma Colors.robustEight (c : Colors R B G m) (ds : Disjoint P J)
    (np : P.card = 8) (cp : IsCliqueSet G P) (many : 13 ≤ (goodSet B G P J).card) :
    ∃ W ⊆ J \ heavy B P J, (J \ heavy B P J).card ≤ W.card + 2 ∧
      11 ≤ (goodSet B G P J ∩ W).card ∧ Robust R P W := by
  let U := J \ heavy B P J
  have gu : goodSet B G P J ⊆ U := by
    intro x hx
    obtain ⟨hj,hg⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hj,fun h => by
      have := Good.light hg
      have := (mem_filter.mp h).2
      omega⟩
  obtain ⟨W,wu,loss,E,ep,ne,types⟩ := trim c.noG cp
    (ds.mono_right (show U ⊆ J from sdiff_subset)) (r := 3)
    (by decide) (by decide) (by omega)
  have nd : 11 ≤ (goodSet B G P J ∩ W).card := by
    have := card_le_card (union_subset gu wu)
    have := card_union_add_card_inter (goodSet B G P J) W
    omega
  let T := P \ E
  have nt : T.card = 5 := by unfold T; rw [card_sdiff_of_subset ep]; omega
  have tp : T ⊆ P := sdiff_subset
  have dw := ds.mono_right (wu.trans sdiff_subset)
  refine ⟨W,wu,loss,nd,anchorDesignated c.noR dw inter_subset_right nd np tp nt ?_ ?_⟩
  · intro x hx
    have xp := disjoint_left.mp dw.symm hx
    have := c.count xp
    have := c.count (show x ∉ T from fun k => xp (tp k))
    have := light (wu hx)
    have := filter_bound B x tp
    have := filter_bound G x tp
    rcases types x hx with h | h
    · omega
    · have := complementary_filter (Subset.rfl : T ⊆ P \ E) h
      have := congrArg Finset.card h
      omega
  · intro x hx
    obtain ⟨hg,hw⟩ := mem_inter.mp hx
    have := c.count (disjoint_left.mp dw.symm hw)
    rcases (mem_filter.mp hg).2 with z | ⟨b,g⟩
    · rcases types x hw with low | eq
      · left; omega
      · right
        intro a ha
        obtain ⟨ap,an⟩ := mem_sdiff.mp ha
        refine mem_filter.mpr ⟨ap,c.red (apart dw.symm hw ap) ?_ ?_⟩
        · intro b
          have := card_pos.mpr (show (P.filter (B.Adj x)).Nonempty from
            ⟨a,mem_filter.mpr ⟨ap,b⟩⟩)
          omega
        · intro g
          exact an (by rw [← eq]; exact mem_filter.mpr ⟨ap,g⟩)
    · left; omega

#print axioms Colors.robustTen
#print axioms Colors.robustNine
#print axioms Colors.robustEight
end C11StrongBridge
