module

public import Erdos556Lib.EvenBranch
public import Erdos556Lib.EvenExtra
public import Erdos556Lib.EvenRimCut

@[expose] public section

/-! The terminal certificate of a prefix tree. Each incidence test has its
own set of positions and two chord proofs. The degree test covers all fresh
vertices, whether or not any will be chosen by a later branch. -/
open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

structure ChordProof where
  h : ℕ
  blocks : Witness.Blocks
  tree : Witness.Tree

structure CutProof where
  p : Cut
  R : Lab
  touching : ChordProof
  inner : ChordProof

structure ExtraProof where
  edges : ℕ
  degree : ℕ
  blocks : Witness.Blocks
  paths : List Witness.Row

structure Seal where
  chord : ChordProof
  extra : Option ExtraProof
  paths : List Witness.Row
  tests : List CutProof

def Seal.row (s : Seal) (T : Masks) (r : ℕ) : Row :=
  ⟨s.chord.h,T.length,traffic T,r,s.extra.map (fun e => (e.edges,e.degree)),s.tests.map CutProof.p⟩

def chordOK (k m : ℕ) (T : Masks) (keep : Witness.Edge → Bool) (p : ChordProof) :=
  Witness.chordCheck k m (T.map Witness.encode) p.h keep p.blocks p.tree

def extraOK (k m : ℕ) (T : Masks) (r : ℕ) (e : ExtraProof) : Bool :=
  Witness.extraCheck k m (T.map Witness.encode) e.edges e.blocks &&
  Witness.masks k m (T.map Witness.encode) (m+(T.map Witness.encode).length) e.paths
    (fun L => decide ((L.filter (· < m)).length ≤ r → L.length ≤ e.degree))

def cutOK (k m : ℕ) (T : Masks) (p : CutProof) : Bool :=
  decide p.R.Nodup && p.R.all (fun i => i < m) &&
  decide (p.R.length = p.p.size) &&
  decide (2*p.R.length + p.touching.h + p.inner.h + hitSum p.R T ≤ p.p.inside) &&
  chordOK k m T (fun e => p.R.contains e.1 || p.R.contains e.2) p.touching &&
  chordOK k m T (fun e => p.R.contains e.1 && p.R.contains e.2) p.inner

def sealOK (k m : ℕ) (T : Masks) (r : ℕ) (s : Seal) : Bool :=
  chordOK k m T (fun _ => true) s.chord &&
  (match s.extra with | none => true | some e => extraOK k m T r e) &&
  s.tests.all (cutOK k m T) &&
  (s.tests.isEmpty || Witness.masks k m (T.map Witness.encode) m s.paths (fun L =>
    !(decide (L.length ≤ r)) || s.tests.all (fun p =>
      p.p.c*L.length + p.p.z*hits p.R L ≤ p.p.cost)))

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S E : Finset V} {k m r : ℕ} {g : Fin m → V} {hm : 0 < m}
  {T : Masks} {f : ℕ → V} {B : List Row} {s : Seal}

theorem apply_extra (node : Node G S g hm E T f) (no : Witness.NoShorter G S k m)
    (bound : ∀ x ∈ S \ (verts g ∪ E), deg G (verts g) x ≤ r)
    {e : ExtraProof} (ok : extraOK k m T r e = true) :
    edges G E ≤ e.edges ∧ ∀ x ∈ S \ (verts g ∪ E), deg G (verts g ∪ E) x ≤ e.degree := by
  rw [extraOK,Bool.and_eq_true] at ok
  have hr : (range m).image f = verts g := by
    rw [← Witness.start_image g hm]
    exact image_congr fun i hi => node.same i (mem_range.mp hi)
  constructor
  · have h := Witness.extra_edges node.re no ok.1
    rw [Witness.extra_image node.re,List.length_map,node.full,hr] at h
    have e' : (verts g ∪ E) \ verts g = E := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨Or.inr a,fun b => disjoint_left.mp node.disj b a⟩⟩
    rwa [e'] at h
  · intro x hx
    have h := Witness.extra_degree node.re no (node.fresh hx)
      (show (Witness.mask G f m x).card ≤ r by
        rw [node.mask,Witness.mask_card node.cyc]
        exact bound x hx) ok.2
    rwa [List.length_map,node.full] at h

theorem seal_sound (ok : sealOK k m T r s = true) (mem : s.row T r ∈ B) :
    EndRow k m B T r := by
  intro V _ G _ S g hm E f node no bound
  simp only [sealOK, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨ch,ex⟩,cs⟩,fresh⟩ := ok
  refine ⟨_,mem,node.sub,node.disj,node.count,?_,node.value.le,bound,?_,?_⟩
  · have hc := Witness.chord_bound node.re no ch
    rw [node.chords] at hc
    rw [vc node.cyc.inj]
    exact (cycle_edges node.cyc hm).trans (Nat.add_le_add_left hc _)
  · intro p hp
    cases eq : s.extra with
    | none => simp [Seal.row,eq] at hp
    | some e =>
      have he : (e.edges,e.degree) = p := by simpa [Seal.row,eq] using hp
      rw [← he]
      rw [eq] at ex
      exact apply_extra node no bound ex
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    have chk := List.all_eq_true.mp cs w hw
    simp only [cutOK,Bool.and_eq_true,decide_eq_true_eq] at chk
    obtain ⟨⟨⟨⟨⟨nd,sub⟩,sz⟩,total⟩,ht⟩,hi⟩ := chk
    have rs : w.R.toFinset ⊆ range m := fun i h => mem_range.mpr
      (of_decide_eq_true (List.all_eq_true.mp sub i (List.mem_toFinset.mp h)))
    have a := Witness.chordCheck_sound node.re no ht
    have b := Witness.chordCheck_sound node.re no hi
    rw [node.chords] at a b
    refine rimCut node.cyc hm rs (by rwa [List.toFinset_card_of_nodup nd])
      (touch := w.touching.h) (inner := w.inner.h) (sel := hitSum w.R T)
      (by rwa [List.toFinset_card_of_nodup nd]) (by simpa using a) (by simpa using b)
      ((node.contact _).resolve_right (not_not.mpr rs)) node.disj ?_
    intro x hx
    rcases fresh with emp | mask
    · simp [List.isEmpty_iff.mp emp] at hw
    obtain ⟨L,nd',eq,test⟩ := Witness.masks_sound node.re no mask (node.fresh hx)
    rw [node.mask] at eq
    have len : L.length = deg G (verts g) x := by
      rw [← List.toFinset_card_of_nodup nd',eq,Witness.mask_card node.cyc]
    have le := len.trans_le (bound x hx)
    simp only [le,decide_true,Bool.not_true,Bool.false_or] at test
    have fin := of_decide_eq_true (List.all_eq_true.mp test w hw)
    rwa [len,hits_eq w.R nd',eq] at fin

end Even556.Small
