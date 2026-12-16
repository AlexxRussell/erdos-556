module

public import Erdos556Lib.EvenNode

@[expose] public section

/-! Coverage by maximum-mask selection. The first maximum can be chosen before
rotation. Each subsequent maximum breaks ties by the encoding of the mask.
A non-strict comparison keeps repeated masks. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

def Allowed (bound key size code : ℕ) : Prop :=
  size ≤ bound ∧ (size = bound → code ≤ key)

def Subtree (k m : ℕ) (B : List Row) (T : Masks) (bound key : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {g : Fin m → V} {hm : 0 < m} {E : Finset V} {f : ℕ → V},
    Node G S g hm E T f → Witness.NoShorter G S k m →
    (∀ x ∈ S \ (verts g ∪ E),
      Allowed bound key (deg G (verts g) x) (Witness.code G g hm x)) →
    ∃ b ∈ B, ∃ E', Fits G S (verts g) E' b

def EndRow (k m : ℕ) (B : List Row) (T : Masks) (r : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {g : Fin m → V} {hm : 0 < m} {E : Finset V} {f : ℕ → V},
    Node G S g hm E T f → Witness.NoShorter G S k m →
    (∀ x ∈ S \ (verts g ∪ E), deg G (verts g) x ≤ r) →
    ∃ b ∈ B, Fits G S (verts g) E b

def branchOK (k m : ℕ) (T : Masks) (bound key r : ℕ)
    (paths : List Witness.Row) (branches : Masks) : Bool :=
  Witness.masks k m (T.map Witness.encode) m paths (fun L =>
    decide (L.length ≤ bound → (L.length = bound → Witness.encode L ≤ key) →
      r < L.length → L ∈ branches))

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S E : Finset V} {k m r bound key : ℕ} {g : Fin m → V} {hm : 0 < m}
  {T branches : Masks} {f : ℕ → V} {B : List Row} {paths : List Witness.Row}

theorem encoded {x : V} {L : Lab}
    (he : L.toFinset = Witness.mask G (Witness.start g hm) m x) :
    Witness.encode L = Witness.code G g hm x := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Witness.code,Witness.encode_spec,mem_toList,← he,List.mem_toFinset]

theorem branch (ok : branchOK k m T bound key r paths branches = true)
    (stop : EndRow k m B T r)
    (kids : ∀ L ∈ branches, Subtree k m B (T++[L]) L.length (Witness.encode L)) :
    Subtree k m B T bound key := by
  intro V _ G _ S g hm E f node no lim
  let U := S \ (verts g ∪ E)
  by_cases h : ∀ x ∈ U, deg G (verts g) x ≤ r
  · obtain ⟨b,hb,fit⟩ := stop node no h
    exact ⟨_,hb,E,fit⟩
  push Not at h
  obtain ⟨y,hy,ybig⟩ := h
  obtain ⟨u,hu,hu'⟩ := U.exists_max_image (deg G (verts g)) ⟨y,hy⟩
  let W := U.filter (fun v => deg G (verts g) v = deg G (verts g) u)
  obtain ⟨x,hx,hx'⟩ := W.exists_max_image (Witness.code G g hm)
    ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨xu,xe⟩ := mem_filter.mp hx
  obtain ⟨L,nd,he,test⟩ := Witness.masks_sound node.re no ok (node.fresh xu)
  have he' := he.trans (node.mask x)
  have hl : L.length = deg G (verts g) x := by
    rw [← List.toFinset_card_of_nodup nd,he',Witness.mask_card node.cyc]
  have ec := encoded he'
  have al := lim x xu
  have mem : L ∈ branches := (of_decide_eq_true test)
    (hl.trans_le al.1) (fun a => ec.trans_le (al.2 (hl.symm.trans a)))
    (by have := hu' y hy; omega)
  apply kids L mem (node.grow xu nd he) no
  intro z hz
  have zu : z ∈ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,
    fun h => (mem_sdiff.mp hz).2 (union_subset_union (Subset.refl _) (subset_insert _ _) h)⟩
  rw [hl,xe,ec]
  exact ⟨hu' _ zu,fun h => hx' _ (mem_filter.mpr ⟨zu,h⟩)⟩

def firstOK (k m r : ℕ) (paths : List Witness.Row) (branches : Masks) : Bool :=
  Witness.masks k m [] m paths (fun L =>
    decide (r < L.length → Witness.canonical m (Witness.encode L) = true → L ∈ branches))

theorem first_branch (ok : firstOK k m r paths branches = true)
    (stop : EndRow k m B [] r)
    (kids : ∀ L ∈ branches, Subtree k m B [L] L.length (2^m)) : AtLength k m B := by
  intro V _ G _ S g lo _ c no
  have hm : 0 < m := by omega
  by_cases h : ∀ x ∈ S \ (verts g ∪ ∅), deg G (verts g) x ≤ r
  · obtain ⟨b,hb,fit⟩ := stop (rootNode c hm) no h
    exact ⟨_,hb,∅,fit⟩
  simp only [union_empty] at h
  push Not at h
  obtain ⟨y,hy,ybig⟩ := h
  obtain ⟨x,hx,mx⟩ := (S \ verts g).exists_max_image (deg G (verts g)) ⟨y,hy⟩
  obtain ⟨z,can⟩ := Witness.canonical_origin G g hm x
  let g' := Witness.rotate g z
  have c' : Cyc G S g' := Witness.rotated_cycle c z
  have hv : verts g' = verts g := Witness.rotated_verts c z
  have xu : x ∈ S \ (verts g' ∪ ∅) := by rwa [union_empty,hv]
  have root := rootNode c' hm
  obtain ⟨L,nd,he,test⟩ := Witness.masks_sound root.re no ok (root.fresh xu)
  have hl : L.length = deg G (verts g) x := by
    rw [← List.toFinset_card_of_nodup nd,he,Witness.mask_card c',hv]
  have ec := encoded he
  have mem : L ∈ branches := (of_decide_eq_true test) (by have := mx _ hy; omega)
    (by rw [ec]; exact can)
  rw [← hv]
  apply kids L mem (root.grow xu nd he) no
  intro w hw
  rw [hl,hv]
  refine ⟨mx w (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,?_⟩),fun _ => ?_⟩
  · rw [← hv]
    exact fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
  · have eq := Witness.shifted (G := G) (x := w) (g := g) hm z
    rw [show g' = Witness.rotate g z from rfl,← eq]
    exact (Nat.mod_lt _ (by positivity : 0 < 2^m)).le

end Even556.Small
