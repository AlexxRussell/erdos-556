import EvenLong
import EvenWitnessRotate

/-! Convert labelled chord witnesses and single-mask bounds into actual
induced-subgraph rows. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {k m q : ℕ} {g : Fin m → V}

def canon (a b : ℕ) := (min a b,max a b)

lemma cycle_edges (c : Cyc G S g) (hm : 0 < m) :
    edges G (verts g) ≤ m + (Witness.chords G (Witness.start g hm) m).card := by
  let R := univ.image fun i : Fin m => canon i.val (step i).val
  let H := Witness.chords G (Witness.start g hm) m
  let A := (univ ×ˢ univ).filter fun p : Fin m × Fin m => G.Adj (g p.1) (g p.2)
  have small : R.card ≤ m := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_image_le (s := univ) (f := fun i : Fin m => canon i.val (step i).val))
  have aux (i j : Fin m) (hij : i < j) (h : G.Adj (g i) (g j)) :
      canon i.val j.val ∈ R ∪ H := by
    by_cases e : Witness.rim m i j = true
    · apply mem_union_left
      simp only [Witness.rim,Bool.or_eq_true,beq_iff_eq] at e
      rcases e with e | e
      · exact mem_image.mpr ⟨i,mem_univ _,by rw [show step i = j from Fin.ext e]⟩
      · exact mem_image.mpr ⟨j,mem_univ _,by
          rw [show step j = i from Fin.ext e]; simp [canon,min_comm,max_comm]⟩
    · apply mem_union_right
      have lt : i.val < j.val := hij
      rw [canon,min_eq_left lt.le,max_eq_right lt.le]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr i.isLt,mem_range.mpr j.isLt⟩,
        lt,by simpa using e,by simpa only [Witness.start_lt _ _ i.isLt,Witness.start_lt _ _ j.isLt] using h⟩
  have ord : A.card ≤ ((R ∪ H) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn
      (fun p : Fin m × Fin m => (canon p.1.val p.2.val,decide (p.1 < p.2))) ?_ ?_
    · rintro ⟨i,j⟩ h
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      have adj : G.Adj (g i) (g j) := (mem_filter.mp h).2
      rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact adj.ne rfl) with lt|gt
      · exact aux i j lt adj
      · simpa only [canon,min_comm,max_comm] using aux j i gt adj.symm
    · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
      simp only [canon,Prod.mk.injEq,decide_eq_decide] at h
      rw [Prod.mk.injEq]
      constructor <;> omega
  rw [card_product,card_univ,Fintype.card_bool] at ord
  have e := double G (verts g)
  rw [verts,image_edges G g c.inj] at e
  change 2*edges G (verts g) = A.card at e
  have := card_union_le R H
  change edges G (verts g) ≤ m + H.card
  omega

abbrev Triple := ℕ × ℕ × ℕ

def single (a : Triple) : Row := ⟨a.2.1,1,a.1,a.2.2,none,[]⟩
def low (k m q : ℕ) : Row := ⟨distanceCap k m,0,0,q,none,[]⟩
def singles (k m q : ℕ) (data : List Triple) := low k m q :: data.map single

def AtLength (k m : ℕ) (B : List Row) : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (f : Fin m → V), 2*k+2 ≤ m → Even m → Cyc G S f → Witness.NoShorter G S k m →
    ∃ b ∈ B, ∃ E, Fits G S (verts f) E b

theorem low_fits (c : Cyc G S g) (he : edges G (verts g) ≤ m + distanceCap k m)
    (h : ∀ x ∈ S \ verts g, deg G (verts g) x ≤ q) :
    Fits G S (verts g) ∅ (low k m q) := by
  constructor
  · simpa using c.sub
  · simp
  · rfl
  · simpa only [low,vc c.inj] using he
  · simp [crossEdges,low]
  · simpa [low] using h
  · simp [low]
  · simp [low]

theorem single_cover (cap : Caps) (hk : 3 ≤ k) {data : List Triple}
    (one : Witness.One k m q data) : AtLength k m (singles k m q data) := by
  intro V _ G _ S f lo ev c no
  have hm : 0 < m := by omega
  by_cases small : ∀ x ∈ S \ verts f, deg G (verts f) x ≤ q
  · exact ⟨_,List.mem_cons_self,∅,low_fits c (cap G S k m f hk lo ev c no).1 small⟩
  push Not at small
  obtain ⟨w,hw,hw'⟩ := small
  obtain ⟨x,hx,mx⟩ := (S \ verts f).exists_max_image (deg G (verts f)) ⟨w,hw⟩
  obtain ⟨f',h,r,c',he,mem,ch,rem⟩ := one hm c no hx (hw'.trans_le (mx _ hw))
  let a := (deg G (verts f) x,h,r)
  refine ⟨single a,List.mem_cons_of_mem _ (List.mem_map_of_mem (f := single) mem),{x},?_⟩
  constructor
  · exact union_subset c.sub (singleton_subset_iff.mpr (mem_sdiff.mp hx).1)
  · exact disjoint_singleton_right.mpr (mem_sdiff.mp hx).2
  · simp [single]
  · have h' := (cycle_edges c' hm).trans (Nat.add_le_add_left ch _)
    rw [he] at h'
    rw [vc c.inj]
    exact h'
  · rw [crossEdges_eq_sum_deg,sum_singleton]
    exact le_rfl
  · intro y hy
    simp only [mem_sdiff,mem_union,mem_singleton,not_or] at hy
    have hy' := mem_sdiff.mpr ⟨hy.1,hy.2.1⟩
    exact rem y hy' hy.2.2 (mx _ hy')
  · simp [single]
  · simp [single]

theorem bare_cover (cap : Caps) (hk : 3 ≤ k) {paths : List Witness.Row}
    (ok : Witness.masks k m [] m paths (fun L => L.length ≤ q) = true) :
    AtLength k m [low k m q] := by
  intro V _ G _ S f lo ev c no
  exact ⟨_,List.mem_cons_self,∅,low_fits c (cap G S k m f hk lo ev c no).1
    (fun _ hx => Witness.bare_bound ok c (by omega) no hx)⟩

#print axioms cycle_edges
#print axioms single_cover
#print axioms bare_cover
end Even556.Small
