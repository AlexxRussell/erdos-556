import EvenWitness

/-! For chord caps, exclude edges with certified paths before branching. A positive
branch can discard any number of conflicting candidates. A whole clique of
conflicts can be removed in one step at a cost of at most one edge. -/

open SimpleGraph Finset
namespace Even556.Witness
set_option maxHeartbeats 1400000

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m k : ℕ} {T : List ℕ}
  {f : ℕ → V}

def chords (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (m : ℕ) : Finset Edge :=
  ((range m) ×ˢ (range m)).filter fun e =>
    e.1 < e.2 ∧ rim m e.1 e.2 = false ∧ G.Adj (f e.1) (f e.2)

def candidates (m : ℕ) (keep : Edge → Bool) : List Edge :=
  (List.range m).flatMap fun i =>
    (List.range m).filterMap fun j =>
      if i < j && !rim m i j && keep (i,j) then some (i,j) else none

abbrev Blocks := List (Edge × List ℕ)
abbrev Group := List (Edge × Blocks)

def conflicts (k m : ℕ) (T : List ℕ) (e : Edge) (B : Blocks) : Bool :=
  B.all fun b => conflict k m T e b.1 b.2

def isGroup (k m : ℕ) (T : List ℕ) : Group → Bool
  | [] => true
  | (e,b) :: rest =>
    conflicts k m T e b && rest.all (fun d => (b.map Prod.fst).contains d.1) &&
      isGroup k m T rest

inductive Tree where
  | leaf
  | group (part : Group) (rest : Tree)
  | fork (e : Edge) (blocked : Blocks) (yes no : Tree)

def remove (xs : List Edge) (es : List Edge) := xs.filter (fun e => !es.contains e)

def replay (k m : ℕ) (T : List ℕ) (h : ℕ) (xs : List Edge) : Tree → Bool
  | .leaf => xs.length ≤ h
  | .group p rest =>
    0 < h && isGroup k m T p && replay k m T (h-1) (remove xs (p.map Prod.fst)) rest
  | .fork e b y n =>
    0 < h && conflicts k m T e b &&
      replay k m T (h-1) (remove xs (e :: b.map Prod.fst)) y &&
      replay k m T h (remove xs [e]) n

theorem conflicts_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    {e d : Edge} {b : Blocks} (ok : conflicts k m T e b = true)
    (hd : d ∈ b.map Prod.fst) : G.Adj (f e.1) (f e.2) → ¬ G.Adj (f d.1) (f d.2) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  exact conflict_sound r no (List.all_eq_true.mp ok _ ha)

theorem isGroup_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    {p : Group} (ok : isGroup k m T p = true) {e d : Edge}
    (he : e ∈ p.map Prod.fst) (hd : d ∈ p.map Prod.fst)
    (ae : G.Adj (f e.1) (f e.2)) (ad : G.Adj (f d.1) (f d.2)) : e = d := by
  induction p with
  | nil => simp at he
  | cons a rest ih =>
    obtain ⟨u,b⟩ := a
    rw [isGroup, Bool.and_eq_true, Bool.and_eq_true] at ok
    have bad {v : Edge} (hv : v ∈ rest.map Prod.fst)
        (av : G.Adj (f v.1) (f v.2)) (au : G.Adj (f u.1) (f u.2)) : False := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      apply conflicts_sound r no ok.1.1 _ au av
      exact List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.2 _ hw)
    simp only [List.map_cons, List.mem_cons] at he hd
    rcases he with rfl | h
    · rcases hd with rfl | h'
      · rfl
      · exact (bad h' ad ae).elim
    · rcases hd with rfl | h'
      · exact (bad h ae ad).elim
      · exact ih ok.2 h h'

private theorem mem_remove {e : Edge} {xs es : List Edge} (he : e ∈ xs) (hn : e ∉ es) :
    e ∈ remove xs es := List.mem_filter.mpr ⟨he,by simp [hn]⟩

theorem replay_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    {tr : Tree} {h : ℕ} {xs : List Edge} {A : Finset Edge}
    (ha : ∀ e ∈ A, G.Adj (f e.1) (f e.2)) (hc : ∀ e ∈ A, e ∈ xs)
    (ok : replay k m T h xs tr = true) : A.card ≤ h := by
  induction tr generalizing A h xs with
  | leaf =>
    have sub : A ⊆ xs.toFinset := fun e he => List.mem_toFinset.mpr (hc e he)
    exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (of_decide_eq_true ok))
  | group p rest ih =>
    rw [replay, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases hp : ∃ e ∈ A, e ∈ p.map Prod.fst
    · obtain ⟨e,he,hep⟩ := hp
      have lr : (A.erase e).card ≤ h-1 := by
        refine ih (fun d hd => ha _ (mem_of_mem_erase hd)) ?_ ok.2
        intro d hd
        obtain ⟨hne,hd⟩ := mem_erase.mp hd
        exact mem_remove (hc _ hd) (fun hd' => hne
          (isGroup_sound r no ok.1.2 hd' hep (ha _ hd) (ha _ he)))
      rw [card_erase_of_mem he] at lr
      omega
    · have lr := ih ha (fun d hd => mem_remove (hc _ hd) (fun hd' => hp ⟨d,hd,hd'⟩)) ok.2
      omega
  | fork e b y n ihy ihn =>
    rw [replay, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases he : e ∈ A
    · have lr : (A.erase e).card ≤ h-1 := by
        refine ihy (fun d hd => ha _ (mem_of_mem_erase hd)) ?_ ok.1.2
        intro d hd
        obtain ⟨hne,hd⟩ := mem_erase.mp hd
        refine mem_remove (hc _ hd) ?_
        intro hm
        exact conflicts_sound r no ok.1.1.2 ((List.mem_cons.mp hm).resolve_left hne)
          (ha _ he) (ha _ hd)
      rw [card_erase_of_mem he] at lr
      omega
    · refine ihn ha ?_ ok.2
      intro d hd
      exact mem_remove (hc _ hd) (by simpa using show d ≠ e from fun hh => he (hh ▸ hd))

def chordCheck (k m : ℕ) (T : List ℕ) (h : ℕ) (keep : Edge → Bool)
    (b : Blocks) (tr : Tree) : Bool :=
  b.all (fun a => blockEdge k m T a.1 a.2) &&
    replay k m T h (remove (candidates m keep) (b.map Prod.fst)) tr

variable [DecidableRel G.Adj]

theorem chordCheck_sound (r : Realizes G S m T f) (no : NoShorter G S k m)
    {keep : Edge → Bool} {b : Blocks} {tr : Tree} {h : ℕ}
    (ok : chordCheck k m T h keep b tr = true) :
    ((chords G f m).filter fun e => keep e = true).card ≤ h := by
  rw [chordCheck, Bool.and_eq_true] at ok
  refine replay_sound r no (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.2.2) ?_ ok.2
  rintro ⟨i,j⟩ he
  obtain ⟨hc,hk⟩ := mem_filter.mp he
  obtain ⟨hm,hl,hr,ha⟩ := mem_filter.mp hc
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  apply mem_remove
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),
      List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (mem_range.mp hj),
        if_pos (by simp_all only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_self])⟩⟩
  · intro hm
    obtain ⟨a,ha',eq⟩ := List.mem_map.mp hm
    have hbad := blockEdge_sound r no (List.all_eq_true.mp ok.1 _ ha')
    rw [eq] at hbad
    exact hbad ha

theorem chord_bound (r : Realizes G S m T f) (no : NoShorter G S k m)
    {b : Blocks} {tr : Tree} {h : ℕ}
    (ok : chordCheck k m T h (fun _ => true) b tr = true) :
    (chords G f m).card ≤ h := by
  simpa using chordCheck_sound r no ok

#print axioms replay_sound
#print axioms chordCheck_sound
#print axioms chord_bound
end Even556.Witness
