module

public import Erdos556Lib.EvenPaths

@[expose] public section

/-! A longest path that leaves a proper subset and never returns. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S C : Finset V}

theorem TwoOn.leaving (hc : TwoOn G S) (cs : C ⊆ S) (ce : C.Nonempty) (ne : C ≠ S) :
    ∃ a ∈ C, ∃ b ∈ S, b ∉ C ∧ G.Adj a b := by
  classical
  obtain ⟨v,hv⟩ := ce
  obtain ⟨w,hw,wn⟩ := not_subset.mp (show ¬ S ⊆ C from fun sc => ne (Subset.antisymm cs sc))
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨Q,hQp,hQne,hQhd,hQtl⟩ := hc.1 ⟨w,hw⟩ ⟨v,cs hv⟩
  have hex : ∃ i : ℕ, ∃ hi : i < Q.length, Q[i].val ∈ C :=
    ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) (by omega), by
      rw [← List.getLast_eq_getElem hQne, hQtl]; exact hv⟩
  let i := Nat.find hex
  obtain ⟨hi,hc'⟩ := Nat.find_spec hex
  have pos : 0 < i := by
    by_contra h0
    have e : Q[i]'hi = Q.head hQne := by rw [List.head_eq_getElem_zero]; congr 1; omega
    change (Q[i]'hi).val ∈ C at hc'
    rw [e,hQhd] at hc'
    exact wn hc'
  have hb : i-1 < Q.length := by omega
  refine ⟨_,hc', Q[i-1].val, (Q[i-1]).prop,fun h =>
    Nat.find_min hex (by omega : i-1 < i) ⟨hb,h⟩,?_⟩
  have hstep := (isChain_iff_get Q).mp hQp.2 (i-1) (by omega)
  have h1 : i-1+1 = i := by omega
  change H.Adj (Q[i]'hi) Q[i-1]
  simpa only [h1] using hstep.symm

lemma IsSimplePath.snoc {P : List V} {b : V} (hp : IsSimplePath G P)
    (ne : P ≠ []) (adj : G.Adj (P.getLast ne) b) (nb : b ∉ P) :
    IsSimplePath G (P ++ [b]) := by
  refine ⟨List.nodup_append.mpr ⟨hp.1,List.nodup_singleton _,?_⟩,
    hp.2.append (List.isChain_singleton _) ?_⟩
  · rintro x hx y hy rfl
    exact nb ((List.mem_singleton.mp hy) ▸ hx)
  · simpa [List.getLast?_eq_some_getLast ne] using adj

structure Leaves (G : SimpleGraph V) (S C : Finset V) (P : List V) : Prop where
  path : IsSimplePath G P
  mem : ∀ v ∈ P, v ∈ S
  len : 2 ≤ P.length
  start : P[0]'(by omega) ∈ C
  outside : ∀ v ∈ P, v ∈ C → v = P[0]'(by omega)

theorem longest_leaving (hc : TwoOn G S) (cs : C ⊆ S) (ce : C.Nonempty) (ne : C ≠ S) :
    ∃ P : List V, Leaves G S C P ∧ ∃ hn : P ≠ [],
      ∀ v ∈ S, G.Adj (P.getLast hn) v → v ∈ P ∨ v ∈ C := by
  classical
  obtain ⟨a,ha,b,hb,bo,ab⟩ := hc.leaving cs ce ne
  let A := (range (S.card + 1)).filter fun m => ∃ P, Leaves G S C P ∧ P.length = m
  have memA (P : List V) (hp : Leaves G S C P) : P.length ∈ A := by
    have sub : P.toFinset ⊆ S := fun x hx => hp.mem x (List.mem_toFinset.mp hx)
    have le := card_le_card sub
    rw [List.toFinset_card_of_nodup hp.path.1] at le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),P,hp,rfl⟩
  have first : Leaves G S C [a,b] :=
    ⟨by simp [IsSimplePath,ab.ne,ab],by simp [cs ha,hb],by simp,ha,by simp [bo]⟩
  have ane : A.Nonempty := ⟨_,memA _ first⟩
  obtain ⟨P,hp,hmax⟩ := (mem_filter.mp (A.max'_mem ane)).2
  have hn : P ≠ [] := List.length_pos_iff.mp (lt_of_lt_of_le (by decide) hp.len)
  refine ⟨P,hp,hn,fun v hv adj => ?_⟩
  by_contra! no
  have hh : (P ++ [v])[0]'(by simp) = P[0]'(by have := hp.len; omega) :=
    List.getElem_append_left (by have := hp.len; omega)
  have next : Leaves G S C (P ++ [v]) := by
    refine ⟨hp.path.snoc hn adj no.1,?_,by simp; have := hp.len; omega,hh.symm ▸ hp.start,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h|h
      · exact hp.mem w h
      rwa [List.mem_singleton.mp h]
    intro w hw hwc
    rw [hh]
    rcases List.mem_append.mp hw with h|h
    · exact hp.outside _ h hwc
    exact (no.2 (List.mem_singleton.mp h ▸ hwc)).elim
  have := A.le_max' _ (memA _ next)
  simp only [List.length_append,List.length_singleton] at this
  omega

end Even556
