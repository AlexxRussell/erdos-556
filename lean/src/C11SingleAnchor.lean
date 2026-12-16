import C11TwoAnchors
import C11Block

open SimpleGraph Finset
open scoped Classical
namespace C11StrongBridge

variable {V : Type} {R B G : SimpleGraph V} {P Q A J : Finset V} {m : ℕ}

/-- Remove the center in P. The surviving nine-set is completely blue
to Q and insertion in the original ten-clique bounds green degrees. -/
lemma Frame.tenBlock (f : Frame R B G m P Q J) (np : P.card = 10)
    (lo : 6 ≤ Q.card) (hi : Q.card ≤ 8) :
    ∃ A Y : Finset V, Y ⊆ J ∧ Y.card ≤ 10 ∧ Block R B G m A (J \ Y) Q Y := by
  obtain ⟨A,ap,na,full⟩ := f.cut np
  obtain ⟨s,live⟩ := Live.complete (by omega : 6 ≤ A.card) lo full
  have ind := f.heavy_indep ap (by omega) lo live
  have sub := heavy_sub B A J
  have ny := f.bound sub ind
  have := card_sdiff_add_card_eq_card sub
  have := f.size
  have := f.total
  have r := f.c.robustTen f.pj np f.lay.cp ap (by omega) (by omega)
  exact ⟨A,heavy B A J,sub,by omega,f.block ap sub Subset.rfl r ind⟩

lemma case_10_8 (f : Frame R B G m P Q J) (np : P.card = 10) (nq : Q.card = 8) : False := by
  obtain ⟨A,Y,yj,ny,b⟩ := f.tenBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  by_cases big : 16 ≤ Q.card + Y.card
  · exact b.large (by omega) big (by omega) (by omega)
  exact b.insertion 3 (by decide) (by decide) (by omega) (by omega) (by omega)

lemma case_10_7 (f : Frame R B G m P Q J) (np : P.card = 10) (nq : Q.card = 7) : False := by
  obtain ⟨A,Y,yj,ny,b⟩ := f.tenBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  by_cases big : 16 ≤ Q.card + Y.card
  · exact b.large (by omega) big (by omega) (by omega)
  exact b.insertion 4 (by decide) (by decide) (by omega) (by omega) (by omega)

/-- At y = 9, the light vertices form a maximum red-independent set.
The sixth clique vertex and Y form the red ten-clique of Block.six. -/
lemma case_10_6 (f : Frame R B G m P Q J) (np : P.card = 10) (nq : Q.card = 6) : False := by
  obtain ⟨A,Y,yj,ny,b⟩ := f.tenBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  by_cases big : 16 ≤ Q.card + Y.card
  · exact b.large (by omega) big (by omega) (by omega)
  exact b.six nq (by omega) (by omega)

/-- For a center in Q, either retain a blue neighbor explicitly or move
the center into P and apply the corresponding ten-clique case. A center
in P is removed regardless of its degree. -/
lemma Frame.nineLive (f : Frame R B G m P Q J) (np : P.card = 9)
    (lo : 7 ≤ Q.card) (hi : Q.card ≤ 9) :
    ∃ A ⊆ P, A.card = 8 ∧ ∃ s, Live B A Q s := by
  obtain ⟨s,hs,core⟩ := f.clean
  rcases mem_union.mp hs with hp | hq
  · have size : (P.erase s).card = 8 := by rw [card_erase_of_mem hp,np]
    refine ⟨P.erase s,erase_subset _ _,size,Live.complete (by omega) (by omega) ?_⟩
    intro p h q k
    exact core p (mem_erase.mp h).2 q k (mem_erase.mp h).1 (apart f.pq.symm k hp)
  have sp := disjoint_left.mp f.pq.symm hq
  by_cases pos : ∃ p ∈ P, B.Adj p s
  · obtain ⟨p,hp,e⟩ := pos
    obtain ⟨z,hz,zp⟩ := pickOne (T := P) (by omega) p
    refine ⟨P.erase z,erase_subset _ _,by rw [card_erase_of_mem hz,np],s,?_,?_,?_⟩
    · exact fun a ha q hq => core a (mem_erase.mp ha).2 q hq
    · exact fun h => (sp (mem_erase.mp h).2).elim
    · exact fun _ => ⟨p,mem_erase.mpr ⟨zp.symm,hp⟩,e⟩
  exfalso
  have moved := f.move hq core pos
  have ten : (insert s P).card = 10 := by rw [card_insert_of_notMem sp,np]
  have := card_erase_of_mem hq
  have sizes : (Q.erase s).card = 8 ∨ (Q.erase s).card = 7 ∨ (Q.erase s).card = 6 := by omega
  rcases sizes with h | h | h
  · exact case_10_8 moved ten h
  · exact case_10_7 moved ten h
  · exact case_10_6 moved ten h

lemma Frame.nineBlock (f : Frame R B G m P Q J) (np : P.card = 9)
    (lo : 7 ≤ Q.card) (hi : Q.card ≤ 9) :
    ∃ A Y W : Finset V, Y ⊆ J ∧ Y.card ≤ 9 ∧ (J \ Y).card ≤ W.card + 1 ∧
      Block R B G m A W Q Y := by
  obtain ⟨A,ap,na,s,live⟩ := f.nineLive np lo hi
  have ind := f.heavy_indep ap (by omega) (by omega) live
  have sub := heavy_sub B A J
  have ny := f.bound sub ind
  have := card_sdiff_add_card_eq_card sub
  have := f.size
  have := f.total
  obtain ⟨W,wu,loss,r⟩ := f.c.robustNine f.pj np f.lay.cp ap (.inl na) (by omega)
  exact ⟨A,heavy B A J,W,sub,by omega,loss,f.block ap sub wu r ind⟩

lemma case_9_9 (f : Frame R B G m P Q J) (np : P.card = 9) (nq : Q.card = 9) : False := by
  obtain ⟨A,Y,W,yj,ny,loss,b⟩ := f.nineBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  exact b.insertion 2 (by decide) (by decide) (by omega) (by omega) (by omega)

lemma case_9_8 (f : Frame R B G m P Q J) (np : P.card = 9) (nq : Q.card = 8) : False := by
  obtain ⟨A,Y,W,yj,ny,loss,b⟩ := f.nineBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  exact b.insertion 3 (by decide) (by decide) (by omega) (by omega) (by omega)

lemma case_9_7 (f : Frame R B G m P Q J) (np : P.card = 9) (nq : Q.card = 7) : False := by
  obtain ⟨A,Y,W,yj,ny,loss,b⟩ := f.nineBlock np (by omega) (by omega)
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card yj
  have := f.c.maxR _ b.paths.indep
  exact b.insertion 4 (by decide) (by decide) (by omega) (by omega) (by omega)

#print axioms Frame.tenBlock
#print axioms case_10_8
#print axioms case_10_7
#print axioms case_10_6
#print axioms Frame.nineLive
#print axioms Frame.nineBlock
#print axioms case_9_9
#print axioms case_9_8
#print axioms case_9_7
end C11StrongBridge
