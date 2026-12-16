import Mathlib
import C11SingleAnchor
import UniversalStability3k1

/-!
# The Strong Bridge on 41 vertices

From the two-color partition and star conclusion at order 16 or more,
every color of an eleven-cycle-free three-coloring has independence
number at most 15. The final theorem uses the proved two-color
stability theorem at k = 5.
-/

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

section Balanced
variable {V : Type} {R B G : SimpleGraph V} {P Q J : Finset V} {m : ℕ}

/-- A center in Q with no blue neighbor moves into P, giving (9,7).
Applying this to the flipped frame covers the other center orientation. -/
lemma Frame.eightLive (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8)
    {s : V} (core : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (hs : s ∈ Q) : ∃ p ∈ P, B.Adj p s := by
  by_contra none
  exact case_9_7 (f.move hs core none)
    (by rw [card_insert_of_notMem (disjoint_left.mp f.pq.symm hs),np])
    (by rw [card_erase_of_mem hs,nq])

/-- Choose the anchor after counting good vertices. Insertion loses at
most two, so the order-25 exterior leaves at least eleven designated helpers. -/
lemma Frame.balanced (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8)
    {s : V} (l : Live B P Q s) (many : 13 ≤ (goodSet B G P J).card) : False := by
  have ind := f.heavy_indep Subset.rfl (by omega) (by omega) l
  have yj := heavy_sub B P J
  have ny := f.bound yj ind
  obtain ⟨W,wu,loss,designated,r⟩ := f.c.robustEight f.pj np f.lay.cp many
  have b := f.block Subset.rfl yj wu r ind
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  have nw : 15 ≤ W.card := by omega
  have d : m - W.card ≤ 1 := by omega
  exact b.insertion 3 (by decide) (by decide) (by omega) (by omega) (by omega)

lemma case_8_8 (f : Frame R B G m P Q J) (np : P.card = 8) (nq : Q.card = 8) : False := by
  obtain ⟨s,_,core⟩ := f.clean
  have l : Live B P Q s := by
    refine ⟨core,?_,f.eightLive np nq core⟩
    intro hs
    obtain ⟨q,hq,e⟩ := f.flip.eightLive nq np
      (fun q hq p hp a b => (core p hp q hq b a).symm) hs
    exact ⟨q,hq,e.symm⟩
  rcases f.good_side np nq l with h | h
  · exact f.balanced np nq l h
  · exact f.flip.balanced nq np l.flip h

lemma eliminate_frame (f : Frame R B G m P Q J)
    (lo : 16 ≤ m) (le : Q.card ≤ P.card) (hi : P.card ≤ 10) : False := by
  have := f.size
  have upper : m ≤ 20 := by omega
  have cases : P.card = 10 ∨ P.card = 9 ∨ P.card = 8 := by omega
  rcases cases with h | h | h
  · have k : Q.card = 10 ∨ Q.card = 9 ∨ Q.card = 8 ∨ Q.card = 7 ∨ Q.card = 6 := by omega
    rcases k with k | k | k | k | k
    · exact case_10_10 f h k
    · exact case_10_9 f h k
    · exact case_10_8 f h k
    · exact case_10_7 f h k
    · exact case_10_6 f h k
  · have k : Q.card = 9 ∨ Q.card = 8 ∨ Q.card = 7 := by omega
    rcases k with k | k | k
    · exact case_9_9 f h k
    · exact case_9_8 f h k
    · exact case_9_7 f h k
  · exact case_8_8 f h (by omega)

end Balanced

lemma Colors.small {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) (n : Fintype.card V = 41)
    (I : Finset V) (red : IsIndep R I) (size : I.card = m) : m ≤ 15 := by
  by_contra! big
  have ge : 16 ≤ I.card := by omega
  obtain ⟨P,Q,pq,eq,le,hi,lay⟩ := stability_on c.stab ge c.noB c.noG
    (fun x hx y hy ne => (c.cover x y ne).resolve_left (red x hx y hy)) c.bg
  let J := Iᶜ
  have dj : Disjoint (P ∪ Q) J := by
    rw [eq]
    exact disjoint_left.mpr fun _ h k => (mem_compl.mp k) h
  obtain ⟨pj,qj⟩ := disjoint_union_left.mp dj
  have np : P.card + Q.card = m := by rw [← card_union_of_disjoint pq,eq,size]
  have tot : m + J.card = 41 := by
    have h := card_le_univ I
    unfold J
    rw [card_compl]
    omega
  have r : IsIndep R (P ∪ Q) := by rwa [eq]
  rcases lay with l | l
  · exact eliminate_frame (R := R) (B := B) (G := G) (J := J)
      ⟨c,pq,pj,qj,np,tot,r,l⟩ big le hi
  · exact eliminate_frame (R := R) (B := G) (G := B) (J := J)
      ⟨c.swap,pq,pj,qj,np,tot,r,l⟩ big le hi

private lemma other_colors (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

/-- Maximize over all colors and independent sets at once. -/
theorem strong_bridge_alpha_le_15_of_stability
    (hst : Stability11)
    (c : Fin 3 → SimpleGraph (Fin 41))
    (hcov : ∀ u v : Fin 41, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 41, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno11 : ∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin 41),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 15 := by
  intro i I hi
  let candidates := (univ : Finset (Fin 3 × Finset (Fin 41))).filter
    (fun p => IsIndep (c p.1) p.2)
  have mem (j : Fin 3) (S : Finset (Fin 41)) (h : IsIndep (c j) S) :
      (j,S) ∈ candidates := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨r,T⟩,hr,maximal⟩ := exists_max_image candidates (fun p => p.2.card) ⟨(i,I),mem i I hi⟩
  have red : IsIndep (c r) T := (mem_filter.mp hr).2
  have bound (j : Fin 3) : AlphaBound (c j) T.card :=
    fun S h => maximal (j,S) (mem j S h)
  obtain ⟨b,g,rb,rg,bg,all'⟩ := other_colors r
  have cov (x y : Fin 41) (ne : x ≠ y) :
      (c r).Adj x y ∨ (c b).Adj x y ∨ (c g).Adj x y := by
    obtain ⟨l,e⟩ := hcov x y ne
    rcases all' l with h | h | h
    · exact .inl (h ▸ e)
    · exact .inr (.inl (h ▸ e))
    · exact .inr (.inr (h ▸ e))
  have colors : Colors (c r) (c b) (c g) T.card :=
    ⟨hst,hno11 r,hno11 b,hno11 g,bound r,bound b,bound g,cov,
     hdisj r b rb,hdisj r g rg,hdisj b g bg⟩
  exact (bound i I hi).trans (colors.small (Fintype.card_fin 41) T red rfl)

/-- In every such coloring each independent set has at most fifteen vertices. -/
theorem strong_bridge_alpha_le_15
    (c : Fin 3 → SimpleGraph (Fin 41))
    (hcov : ∀ u v : Fin 41, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 41, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno11 : ∀ i : Fin 3, ¬ (cycleGraph 11 ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin 41),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 15 :=
  strong_bridge_alpha_le_15_of_stability C11Stability.stability11 c hcov hdisj hno11

#print axioms Frame.eightLive
#print axioms Frame.balanced
#print axioms case_8_8
#print axioms eliminate_frame
#print axioms Colors.small
#print axioms strong_bridge_alpha_le_15_of_stability
#print axioms strong_bridge_alpha_le_15
#check strong_bridge_alpha_le_15_of_stability

end C11StrongBridge
