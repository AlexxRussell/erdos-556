import EvenWitnessOne

/-! Canonical rotation applies only to the first selected vertex. Later masks
use the same choice of origin, so repeated occurrences are not identified. -/

open SimpleGraph Finset
namespace Even556.Witness

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m k q : ℕ}
  {g : Fin m → V} {x : V}

def rotate (g : Fin m → V) (z i : Fin m) : V := g (z + i)

theorem rotated_cycle (c : Cyc G S g) (z : Fin m) : Cyc G S (rotate g z) := by
  refine ⟨fun _ _ h => add_left_cancel (c.inj h), fun _ => c.mem _, ?_⟩
  intro i
  have he : z + step i = step (z+i) := by
    apply Fin.ext
    simp [step, Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  unfold rotate
  rw [he]
  exact c.adj _

theorem rotated_verts (c : Cyc G S g) (z : Fin m) : verts (rotate g z) = verts g := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun i _ => vm _ _
  · rw [vc c.inj, vc (rotated_cycle c z).inj]

theorem bare_fresh (hm : 0 < m) (hx : x ∈ S \ verts g) :
    Fresh S m (start g hm) x := by
  obtain ⟨hm',hn⟩ := mem_sdiff.mp hx
  exact ⟨hm',fun i hi h => hn (h ▸ vm g ⟨i%m,Nat.mod_lt _ hm⟩)⟩

variable [DecidableRel G.Adj]

theorem mask_card (c : Cyc G S g) (hm : 0 < m) (x : V) :
    (mask G (start g hm) m x).card = deg G (verts g) x := by
  rw [verts,deg_image G _ c.inj]
  apply card_bij (fun i hi => (⟨i,mem_range.mp (mem_filter.mp hi).1⟩ : Fin m))
  · intro i hi
    obtain ⟨hm',ha⟩ := mem_filter.mp hi
    rw [start_lt _ _ (mem_range.mp hm')] at ha
    exact mem_filter.mpr ⟨mem_univ _,ha⟩
  · intro i _ j _ he
    exact congrArg Fin.val he
  · intro i hi
    refine ⟨i.val,mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩,rfl⟩
    rw [start_lt _ _ i.isLt]
    exact (mem_filter.mp hi).2

noncomputable def code (G : SimpleGraph V) [DecidableRel G.Adj] (g : Fin m → V) (hm : 0 < m) (x : V) :=
  encode (mask G (start g hm) m x).toList

theorem code_spec (hm : 0 < m) (i : ℕ) :
    (code G g hm x).testBit i = true ↔ i < m ∧ G.Adj x (start g hm i) := by
  simp [code,mask]

def shift (m z A : ℕ) := ((A >>> z) ||| (A <<< (m-z))) % 2^m

def canonical (m A : ℕ) : Bool := (List.range m).all fun z => A ≤ shift m z A

theorem shifted (hm : 0 < m) (z : Fin m) :
    shift m z (code G g hm x) = code G (rotate g z) hm x := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [shift,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,code_spec]
  by_cases hi : i < m
  · have eq : start (rotate g z) hm i = start g hm (z.val + i) := by
      rw [start_lt _ _ hi]
      rfl
    rw [eq]
    by_cases h : z.val + i < m
    · simp [h,hi,show ¬ i ≥ m-z.val by omega]
    · have he : start g hm (i-(m-z.val)) = start g hm (z.val+i) := by
        unfold start
        congr 1
        apply Fin.ext
        change (i-(m-z.val))%m = (z.val+i)%m
        rw [show i-(m-z.val) = z.val+i-m by omega, ← Nat.mod_eq_sub_mod (by omega)]
      rw [he]
      simp [h,hi,show i ≥ m-z.val by omega,show i-(m-z.val) < m by omega]
  · simp [hi]

theorem canonical_origin (G : SimpleGraph V) [DecidableRel G.Adj] (g : Fin m → V)
    (hm : 0 < m) (x : V) : ∃ z, canonical m (code G (rotate g z) hm x) = true := by
  obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset (Fin m))
    (fun z => code G (rotate g z) hm x) ⟨⟨0,hm⟩,mem_univ _⟩
  refine ⟨z,List.all_eq_true.mpr ?_⟩
  intro i hi
  let t : Fin m := ⟨i,List.mem_range.mp hi⟩
  have eq : rotate (rotate g z) t = rotate g (z+t) := by
    funext j
    simp [rotate,add_assoc]
  apply decide_eq_true
  change code G (rotate g z) hm x ≤ shift m t.val _
  rw [shifted hm t,eq]
  exact hz _ (mem_univ _)

/-- A list of pairs (first mask, first degree), checked against all compatible
masks. A small first mask is handled by the unselected case. -/
def covers (k m q : ℕ) (paths : List Row) (choices : List (ℕ × ℕ)) : Bool :=
  masks k m [] m paths (fun L =>
    L.length ≤ q || !canonical m (encode L) || choices.contains (encode L,L.length))

theorem covers_sound {paths : List Row} {choices : List (ℕ × ℕ)}
    {rows : List (ℕ × ℕ × ℕ)} (cover : covers k m q paths choices = true)
    (cases : ∀ b ∈ choices, ∃ h r, (b.2,h,r) ∈ rows ∧ Selected k m b.1 b.2 h r) :
    One k m q rows := by
  intro V _ G _ S g x hm c no hx big
  obtain ⟨z,can⟩ := canonical_origin G g hm x
  let g' := rotate g z
  have c' : Cyc G S g' := rotated_cycle c z
  have hv : verts g' = verts g := rotated_verts c z
  have fx := bare_fresh (g := g') hm (x := x) (S := S) (by rwa [hv])
  obtain ⟨L,nd,he,test⟩ := masks_sound (bare c' hm) no cover fx
  have hl : L.length = deg G (verts g) x := by
    rw [← List.toFinset_card_of_nodup nd,he,mask_card c',hv]
  have ec : encode L = code G g' hm x := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [code,encode_spec,Finset.mem_toList,← he,List.mem_toFinset]
  have can' : canonical m (encode L) = true := ec.symm ▸ can
  have hc : (encode L,deg G (verts g) x) ∈ choices := by
    simpa [hl,can',Nat.not_le.mpr big] using test
  obtain ⟨h,r,row,cert⟩ := cases _ hc
  have rr := (bare c' hm).snoc_mask fx he
  obtain ⟨hch,hrem⟩ := cert rr no
  have same (i : ℕ) (hi : i < m) :
      push m (start g' hm) x i = start g' hm i := if_pos hi
  have ch : chords G (push m (start g' hm) x) m = chords G (start g' hm) m := by
    ext e
    simp only [chords,mem_filter,mem_product,mem_range]
    refine and_congr_right fun h => ?_
    rw [same _ h.1,same _ h.2]
  change (chords G (push m (start g' hm) x) m).card ≤ h at hch
  rw [ch] at hch
  refine ⟨g',h,r,c',hv,row,hch,?_⟩
  intro y hy hne le
  have fy := bare_fresh (g := g') hm (x := y) (S := S) (by rwa [hv])
  have fy' : Fresh S (m+1) (push m (start g' hm) x) y := by
    refine ⟨fy.1,?_⟩
    intro i hi
    by_cases h : i < m
    · rw [same _ h]
      exact fy.2 i h
    · simpa [push,h] using hne
  have me : mask G (push m (start g' hm) x) m y = mask G (start g' hm) m y := by
    ext i
    simp only [mask,mem_filter,mem_range]
    exact and_congr_right fun h => by rw [same _ h]
  have bound := hrem y fy'
  change (mask G (push m (start g' hm) x) m y).card ≤ deg G (verts g) x →
    (mask G (push m (start g' hm) x) m y).card ≤ r at bound
  rw [me,mask_card c',hv] at bound
  exact bound le

theorem bare_bound {paths : List Row} {r : ℕ}
    (ok : masks k m [] m paths (fun L => L.length ≤ r) = true)
    (c : Cyc G S g) (hm : 0 < m) (no : NoShorter G S k m) (hx : x ∈ S \ verts g) :
    deg G (verts g) x ≤ r := by
  obtain ⟨L,nd,he,test⟩ := masks_sound (bare c hm) no ok (bare_fresh hm hx)
  rw [← mask_card c hm, ← he, List.toFinset_card_of_nodup nd]
  exact of_decide_eq_true test

#print axioms bare_bound
#print axioms shifted
#print axioms canonical_origin
#print axioms covers_sound
end Even556.Witness
