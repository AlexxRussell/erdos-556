import C11Base

/-!
# Alternating paths and their anchor representatives

An exterior list and an anchor list are separately injective.  Disjointness
of the two sides makes the interleaved list injective.
-/

namespace C11StrongBridge
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {R : SimpleGraph V} {A U : Finset V} {u v : V}

private lemma unpack {x y a : V} (h : a ∈ common R A x y) :
    a ∈ A ∧ R.Adj x a ∧ R.Adj a y := by
  simp only [common, mem_inter, mem_filter] at h
  exact ⟨h.1.1,h.1.2,h.2.2.symm⟩

lemma alt4 {w a b : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hv : v ∈ U) (hn : [u,w,v].Nodup)
    (ha : a ∈ common R A u w) (hb : b ∈ common R A w v) (h : a ≠ b) :
    HasSimplePathIn R (A ∪ U) 4 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,v].Nodup := by
    simp at hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hv,ha,hb]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4

lemma alt6 {w x a b c : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hx : x ∈ U) (hv : v ∈ U) (hn : [u,w,x,v].Nodup)
    (ha : a ∈ common R A u w) (hb : b ∈ common R A w x)
    (hc : c ∈ common R A x v) (h : [a,b,c].Nodup) :
    HasSimplePathIn R (A ∪ U) 6 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  obtain ⟨hc,e5,e6⟩ := unpack hc
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,x,c,v].Nodup := by
    simp at h hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,x,c,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hx,hv,ha,hb,hc]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4
    exact e5
    exact e6

lemma alt8 {w x y a b c d : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hv : v ∈ U)
    (hn : [u,w,x,y,v].Nodup) (ha : a ∈ common R A u w) (hb : b ∈ common R A w x)
    (hc : c ∈ common R A x y) (hd : d ∈ common R A y v) (h : [a,b,c,d].Nodup) :
    HasSimplePathIn R (A ∪ U) 8 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  obtain ⟨hc,e5,e6⟩ := unpack hc
  obtain ⟨hd,e7,e8⟩ := unpack hd
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,x,c,y,d,v].Nodup := by
    simp at h hn ⊢
    grind (splits := 50)
  refine ⟨[u,a,w,b,x,c,y,d,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hx,hy,hv,ha,hb,hc,hd]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4
    exact e5
    exact e6
    exact e7
    exact e8

lemma alt10 {w x y z a b c d e : V} (ds : Disjoint A U)
    (hu : u ∈ U) (hw : w ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hv : v ∈ U)
    (hn : [u,w,x,y,z,v].Nodup) (ha : a ∈ common R A u w) (hb : b ∈ common R A w x)
    (hc : c ∈ common R A x y) (hd : d ∈ common R A y z) (he : e ∈ common R A z v)
    (h : [a,b,c,d,e].Nodup) :
    HasSimplePathIn R (A ∪ U) 10 u v := by
  obtain ⟨ha,e1,e2⟩ := unpack ha
  obtain ⟨hb,e3,e4⟩ := unpack hb
  obtain ⟨hc,e5,e6⟩ := unpack hc
  obtain ⟨hd,e7,e8⟩ := unpack hd
  obtain ⟨he,e9,e10⟩ := unpack he
  have hdis := disjoint_left.mp ds
  have nd : [u,a,w,b,x,c,y,d,z,e,v].Nodup := by
    simp at h hn ⊢
    grind (splits := 80)
  refine ⟨[u,a,w,b,x,c,y,d,z,e,v].get, List.nodup_iff_injective_get.mp nd, ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [hu,hw,hx,hy,hz,hv,ha,hb,hc,hd,he]
  · intro i
    fin_cases i
    exact e1
    exact e2
    exact e3
    exact e4
    exact e5
    exact e6
    exact e7
    exact e8
    exact e9
    exact e10

lemma pickOutsideThree {T : Finset V} (h : 4 ≤ T.card) (a b c : V) :
    ∃ d ∈ T, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨d,hd,h'⟩ := pickOutside (T := T) (F := {a,b,c}) (by
    have := card_insert_le a ({b,c} : Finset V)
    have := card_insert_le b ({c} : Finset V)
    rw [card_singleton] at this
    omega)
  exact ⟨d,hd,by simpa using h'⟩

/-- Hall's condition for the weakest profile used here. The first two middle
sets have at least five choices together. A collision between their initial
representatives can therefore be resolved while fixing the other three. -/
lemma exists_five_distinct {C D E F G : Finset V} (h : 2 ≤ C.card) (i : 4 ≤ D.card)
    (j : 4 ≤ E.card) (k : 4 ≤ F.card) (l : 2 ≤ G.card) (m : 5 ≤ (D ∪ E).card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, ∃ d ∈ F, ∃ e ∈ G, [a,b,c,d,e].Nodup := by
  obtain ⟨a,ha,e,he,ae⟩ := exists_two_distinct h l
  obtain ⟨d,hd,da,de⟩ := pickTwo (T := F) (by omega) a e
  obtain ⟨b,hb,ba,bd,be⟩ := pickOutsideThree i a d e
  obtain ⟨c,hc,ca,cd,ce⟩ := pickOutsideThree j a d e
  by_cases bc : b = c
  · subst c
    obtain ⟨x,hx,out⟩ := pickOutside (T := D ∪ E) (F := {a,b,d,e}) (by
      have := card_insert_le a ({b,d,e} : Finset V)
      have := card_insert_le b ({d,e} : Finset V)
      have := card_insert_le d ({e} : Finset V)
      rw [card_singleton] at this
      omega)
    simp at out
    obtain ⟨xa,xb,xd,xe⟩ := out
    rcases mem_union.mp hx with hx | hx
    · exact ⟨a,ha,x,hx,b,hc,d,hd,e,he,by simp [ae,da.symm,de,ba.symm,bd,be,Ne.symm xa,xb,xd,xe]⟩
    · exact ⟨a,ha,b,hb,x,hx,d,hd,e,he,by simp [ae,da.symm,de,ba.symm,bd,be,Ne.symm xa,Ne.symm xb,xd,xe]⟩
  exact ⟨a,ha,b,hb,c,hc,d,hd,e,he,by simp [ae,da.symm,de,ba.symm,bd,be,ca.symm,cd,ce,bc]⟩

#print axioms alt4
#print axioms alt6
#print axioms alt8
#print axioms alt10
#print axioms exists_five_distinct
end C11StrongBridge
