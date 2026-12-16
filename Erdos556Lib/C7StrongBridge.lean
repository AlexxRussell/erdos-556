module

public import Erdos556Lib.OddSmallBase
public import Erdos556Lib.UniversalStability3k1

@[expose] public section

/-!
# Strong Bridge `α(c) ≤ 9` for `C_7`-Free 3-Colorings of `K_{25}`

Proves:
- `R3OddSmall.r_c7_c7_le_13`: `R(C_7, C_7) ≤ 13` directly from `C11Stability.universal_stability 3`.
- `R3OddSmall.c7_strong_bridge_alpha_le_9`: every monochromatic independent set in a
  `C_7`-free 3-edge-coloring of `K_{25}` has size at most `9`.
-/

open SimpleGraph Finset
open scoped Classical

namespace R3OddSmall

/-! ## Section 1: Two-color bound `R(C_7, C_7) ≤ 13` and core abstractions -/

theorem r_c7_c7_le_13 (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (hn : 13 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 7 ⊑ B)) (hG : ¬ (cycleGraph 7 ⊑ G)) : False := by
  obtain ⟨P, Q, hd, hu, ho, hp, _⟩ :=
    C11Stability.universal_stability 3 (by omega) W B G (by omega) hcov hdisj hB hG
  have h := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at h
  omega

namespace C7Bridge

open C11Stability.CorePath C11Stability.Exterior

def IsIndep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def IsCliqueSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def AlphaBound {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ S : Finset V, IsIndep G S → S.card ≤ m

lemma IsIndep.mono {V : Type} {G : SimpleGraph V} {S T : Finset V}
    (h : IsIndep G T) (sub : S ⊆ T) : IsIndep G S :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma IsCliqueSet.mono {V : Type} {G : SimpleGraph V} {S T : Finset V}
    (h : IsCliqueSet G T) (sub : S ⊆ T) : IsCliqueSet G S :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma indep_union {V : Type} {G : SimpleGraph V} {A B : Finset V}
    (ha : IsIndep G A) (hb : IsIndep G B) (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    IsIndep G (A ∪ B) := by
  intro u hu v hv e
  rcases mem_union.mp hu with hua | hub <;> rcases mem_union.mp hv with hva | hvb
  · exact ha u hua v hva e
  · exact hcross u hua v hvb e
  · exact hcross v hva u hub e.symm
  · exact hb u hub v hvb e

lemma apart {V : Type} {A B : Finset V} (hd : Disjoint A B) {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp hd hx (e ▸ hy)

lemma pickOne {V : Type} {T : Finset V} (h : 2 ≤ T.card) (a : V) :
    ∃ x ∈ T, x ≠ a := by
  have hp : 0 < (T.erase a).card := by
    have := pred_card_le_card_erase (s := T) (a := a)
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hp
  exact ⟨x, (mem_erase.mp hx).2, (mem_erase.mp hx).1⟩

lemma pickTwo {V : Type} {T : Finset V} (h : 3 ≤ T.card) (a b : V) :
    ∃ x ∈ T, x ≠ a ∧ x ≠ b := by
  have h1 := pred_card_le_card_erase (s := T) (a := a)
  have h2 := pred_card_le_card_erase (s := T.erase a) (a := b)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((T.erase a).erase b).card by omega)
  obtain ⟨xb, hxa⟩ := mem_erase.mp hx
  obtain ⟨xa, xt⟩ := mem_erase.mp hxa
  exact ⟨x, xt, xa, xb⟩

lemma exists_two_distinct {V : Type} {S T : Finset V}
    (hs : 1 ≤ S.card) (ht : 2 ≤ T.card) :
    ∃ x ∈ S, ∃ y ∈ T, x ≠ y := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y, hy, yx⟩ := pickOne ht x
  exact ⟨x, hx, y, hy, yx.symm⟩

lemma exists_three_distinct {V : Type} {A B C : Finset V}
    (ha : 1 ≤ A.card) (hb : 3 ≤ B.card) (hc : 2 ≤ C.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a, ha'⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨c, hc', ca⟩ := pickOne hc a
  obtain ⟨b, hb', ba, bc⟩ := pickTwo hb a c
  exact ⟨a, ha', b, hb', c, hc', ba.symm, bc, ca.symm⟩

lemma inter_card_ge {V : Type} {A X Y : Finset V}
    (hx : X ⊆ A) (hy : Y ⊆ A) :
    X.card + Y.card ≤ A.card + (X ∩ Y).card := by
  have h1 := card_le_card (union_subset hx hy)
  have h2 := card_union_add_card_inter X Y
  omega

/-- A 3-coloring on `V` avoiding monochromatic `C_7` with global independence bound `m`. -/
structure Colors {V : Type} (R B G : SimpleGraph V) (m : ℕ) : Prop where
  cover : ∀ x y : V, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y
  rb : ∀ x y : V, ¬ (R.Adj x y ∧ B.Adj x y)
  rg : ∀ x y : V, ¬ (R.Adj x y ∧ G.Adj x y)
  bg : ∀ x y : V, ¬ (B.Adj x y ∧ G.Adj x y)
  noR : ¬ (cycleGraph 7 ⊑ R)
  noB : ¬ (cycleGraph 7 ⊑ B)
  noG : ¬ (cycleGraph 7 ⊑ G)
  maxR : AlphaBound R m
  maxB : AlphaBound B m
  maxG : AlphaBound G m

lemma Colors.swapBG {V : Type} {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) : Colors R G B m where
  cover x y h := (c.cover x y h).imp_right Or.symm
  rb := c.rg
  rg := c.rb
  bg x y h := c.bg x y h.symm
  noR := c.noR
  noB := c.noG
  noG := c.noB
  maxR := c.maxR
  maxB := c.maxG
  maxG := c.maxB

lemma Colors.red {V : Type} {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) {x y : V} (ne : x ≠ y) (nb : ¬ B.Adj x y) (ng : ¬ G.Adj x y) :
    R.Adj x y :=
  (c.cover x y ne).resolve_right (fun h => h.elim nb ng)

lemma Colors.count {V : Type} {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) {A : Finset V} {x : V} (hx : x ∉ A) :
    (A.filter (R.Adj x)).card + (A.filter (B.Adj x)).card + (A.filter (G.Adj x)).card = A.card := by
  have dRB : Disjoint (A.filter (R.Adj x)) (A.filter (B.Adj x)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact c.rb x z ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have dRG : Disjoint (A.filter (R.Adj x)) (A.filter (G.Adj x)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact c.rg x z ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have dBG : Disjoint (A.filter (B.Adj x)) (A.filter (G.Adj x)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact c.bg x z ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hun : A.filter (R.Adj x) ∪ A.filter (B.Adj x) ∪ A.filter (G.Adj x) = A := by
    ext z
    simp only [mem_union, mem_filter]
    constructor
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have ne : x ≠ z := fun e => hx (e ▸ hz)
      rcases c.cover x z ne with h | h | h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inl (Or.inr ⟨hz, h⟩)
      · exact Or.inr ⟨hz, h⟩
  have hc := congrArg Finset.card hun
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dRG, dBG⟩),
    card_union_of_disjoint dRB] at hc
  exact hc

lemma Colors.count_two {V : Type} {R B G : SimpleGraph V} {m : ℕ}
    (c : Colors R B G m) {Q Y : Finset V} (qy : Disjoint Q Y)
    (blue : IsIndep B (Q ∪ Y)) {x : V} (hx : x ∈ Y) :
    (Q.filter (R.Adj x)).card + (Q.filter (G.Adj x)).card = Q.card := by
  have h := c.count (disjoint_right.mp qy hx)
  have hB : (Q.filter (B.Adj x)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq e
    exact blue x (mem_union_right _ hx) q (mem_union_left _ hq) e
  omega

/-- Lift `C11Stability.universal_stability 3` to a subset `S ⊆ V` of size `≥ 10`. -/
lemma stability_on {V : Type} {B G : SimpleGraph V} {S : Finset V}
    (hn : 10 ≤ S.card)
    (hB : ¬ (cycleGraph 7 ⊑ B)) (hG : ¬ (cycleGraph 7 ⊑ G))
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B.Adj x y ∨ G.Adj x y)
    (hdisj : ∀ x y : V, ¬ (B.Adj x y ∧ G.Adj x y)) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = S ∧ Q.card ≤ P.card ∧ P.card ≤ 6 ∧
      ((IsIndep B P ∧ IsIndep B Q ∧ IsCliqueSet G P ∧ IsCliqueSet G Q ∧
        ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s) ∨
       (IsIndep G P ∧ IsIndep G Q ∧ IsCliqueSet B P ∧ IsCliqueSet B Q ∧
        ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, B.Adj p q → p = s ∨ q = s)) := by
  let W := {x : V // x ∈ S}
  let Bi : SimpleGraph W := B.induce (S : Set V)
  let Gi : SimpleGraph W := G.induce (S : Set V)
  have hcard : 3 * 3 + 1 ≤ Fintype.card W := by simp [W]; omega
  have hBi : ¬ (cycleGraph 7 ⊑ Bi) := fun ⟨φ⟩ =>
    hB ⟨⟨⟨fun i => (φ i).1, fun h => φ.toHom.map_rel h⟩,
      fun a b h => φ.injective (Subtype.ext h)⟩⟩
  have hGi : ¬ (cycleGraph 7 ⊑ Gi) := fun ⟨φ⟩ =>
    hG ⟨⟨⟨fun i => (φ i).1, fun h => φ.toHom.map_rel h⟩,
      fun a b h => φ.injective (Subtype.ext h)⟩⟩
  obtain ⟨P', Q', hd', hu', hle', hp', hside⟩ :=
    C11Stability.universal_stability 3 (by omega) W Bi Gi hcard
      (fun u v ne => hcov u.1 u.2 v.1 v.2 (fun e => ne (Subtype.ext e)))
      (fun u v h => hdisj u.1 v.1 h) hBi hGi
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let P := P'.map emb
  let Q := Q'.map emb
  have hd : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hxP
    obtain ⟨b, hb, hab⟩ := mem_map.mp hxQ
    exact Finset.disjoint_left.mp hd' ha (Subtype.ext hab.symm ▸ hb)
  have hu : P ∪ Q = S := by
    ext x
    simp only [P, Q, mem_union, mem_map, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩) <;> exact hy
    · intro hx
      have hm : (⟨x, hx⟩ : W) ∈ P' ∪ Q' := by rw [hu']; exact mem_univ _
      rcases mem_union.mp hm with h | h
      · exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, h, rfl⟩
  have hp : P.card = P'.card := card_map _
  have hq : Q.card = Q'.card := card_map _
  have liftSide : ∀ {X Y : SimpleGraph V},
      C11Stability.Side (X.induce (S : Set V)) (Y.induce (S : Set V)) P' Q' →
      IsIndep X P ∧ IsIndep X Q ∧ IsCliqueSet Y P ∧ IsCliqueSet Y Q ∧
      ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, Y.Adj p q → p = s ∨ q = s := by
    intro X Y ⟨iP, iQ, cP, cQ, s, hs, hstar⟩
    refine ⟨?_, ?_, ?_, ?_, s.1, ?_, ?_⟩
    · intro u hu v hv e
      obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      exact iP u' hu' v' hv' e
    · intro u hu v hv e
      obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      exact iQ u' hu' v' hv' e
    · intro u hu v hv ne
      obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      exact cP u' hu' v' hv' (fun h => ne (congrArg Subtype.val h))
    · intro u hu v hv ne
      obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      exact cQ u' hu' v' hv' (fun h => ne (congrArg Subtype.val h))
    · rcases mem_union.mp hs with h | h
      · exact mem_union_left _ (mem_map.mpr ⟨s, h, rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨s, h, rfl⟩)
    · intro p hp' q hq' e
      obtain ⟨p', hp'', rfl⟩ := mem_map.mp hp'
      obtain ⟨q', hq'', rfl⟩ := mem_map.mp hq'
      rcases hstar p' hp'' q' hq'' e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨P, Q, hd, hu, by omega, by omega, ?_⟩
  rcases hside with h | h
  · exact Or.inl (liftSide h)
  · exact Or.inr (liftSide h)

/-- Stability frame on `K_{25}` around a maximum `R`-independent set `I = P ⊔ Q`. -/
structure Frame {V : Type} [Fintype V] (R B G : SimpleGraph V) (m : ℕ)
    (P Q J : Finset V) : Prop where
  c : Colors R B G m
  pq : Disjoint P Q
  pj : Disjoint P J
  qj : Disjoint Q J
  size : P.card + Q.card = m
  total : m + J.card = 25
  redI : IsIndep R (P ∪ Q)
  ip : IsIndep B P
  iq : IsIndep B Q
  cp : IsCliqueSet G P
  cq : IsCliqueSet G Q
  star : ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s

lemma Frame.redP {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) : IsIndep R P := f.redI.mono subset_union_left

lemma Frame.redQ {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) : IsIndep R Q := f.redI.mono subset_union_right

lemma Frame.cross {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) {p q : V} (hp : p ∈ P) (hq : q ∈ Q) :
    B.Adj p q ∨ G.Adj p q :=
  (f.c.cover p q (apart f.pq hp hq)).resolve_left
    (f.redI p (mem_union_left _ hp) q (mem_union_right _ hq))

lemma Frame.clean {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) :
    ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := by
  obtain ⟨s, hs, hstar⟩ := f.star
  refine ⟨s, hs, fun p hp q hq ps qs => (f.cross hp hq).resolve_right fun e => ?_⟩
  exact (hstar p hp q hq e).elim ps qs

lemma Frame.flip {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) : Frame R B G m Q P J where
  c := f.c
  pq := f.pq.symm
  pj := f.qj
  qj := f.pj
  size := by rw [add_comm]; exact f.size
  total := f.total
  redI := by rw [union_comm]; exact f.redI
  ip := f.iq
  iq := f.ip
  cp := f.cq
  cq := f.cp
  star := by
    obtain ⟨s, hs, hstar⟩ := f.star
    exact ⟨s, by rwa [union_comm], fun q hq p hp e => (hstar p hp q hq e.symm).symm⟩

lemma Frame.move {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ} {P Q J : Finset V}
    (f : Frame R B G m P Q J) {s : V} (hs : s ∈ P)
    (hstar : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s)
    (none : ∀ q ∈ Q, ¬ B.Adj s q) :
    Frame R B G m (insert s Q) (P.erase s) J where
  c := f.c
  pq := disjoint_insert_left.mpr ⟨notMem_erase s P, f.pq.symm.mono_right (erase_subset s P)⟩
  pj := disjoint_insert_left.mpr ⟨disjoint_left.mp f.pj hs, f.qj⟩
  qj := f.pj.mono_left (erase_subset s P)
  size := by
    rw [card_insert_of_notMem (disjoint_left.mp f.pq hs), card_erase_of_mem hs]
    have : 1 ≤ P.card := card_pos.mpr ⟨s, hs⟩
    have := f.size
    omega
  total := f.total
  redI := by
    have heq : insert s Q ∪ P.erase s = P ∪ Q := by
      ext x; simp only [mem_union, mem_insert, mem_erase]
      constructor
      · rintro ((rfl | hq) | ⟨_, hp⟩)
        · exact Or.inl hs
        · exact Or.inr hq
        · exact Or.inl hp
      · rintro (hp | hq)
        · by_cases hx : x = s
          · exact Or.inl (Or.inl hx)
          · exact Or.inr ⟨hx, hp⟩
        · exact Or.inl (Or.inr hq)
    rw [heq]; exact f.redI
  ip := by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact e.ne rfl
    · exact none v hv' e
    · exact none u hu' e.symm
    · exact f.iq u hu' v hv' e
  iq := f.ip.mono (erase_subset s P)
  cp := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact (ne rfl).elim
    · exact (f.cross hs hv').resolve_left (none v hv')
    · exact ((f.cross hs hu').resolve_left (none u hu')).symm
    · exact f.cq u hu' v hv' ne
  cq := f.cp.mono (erase_subset s P)
  star := by
    refine ⟨s, mem_union_left _ (mem_insert_self s Q), fun a ha b hb e => ?_⟩
    rcases mem_insert.mp ha with rfl | ha'
    · exact Or.inl rfl
    · obtain ⟨bs, bp⟩ := mem_erase.mp hb
      rcases hstar b bp a ha' e.symm with h | h
      · exact (bs h).elim
      · exact (apart f.pq hs ha' h.symm).elim

/-! ## Section 2: `G`-clique local lemmas (`K_6`, `K_5`, `K_4`) -/

/-- A vertex outside a `G`-clique of size 6 has at most 1 `G`-neighbor in it. -/
lemma clique6_ext_deg_le_1 {V : Type} {G : SimpleGraph V} {K : Finset V} {x : V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G K) (nk : K.card = 6) (hx : x ∉ K) :
    (K.filter (G.Adj x)).card ≤ 1 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp h
  obtain ⟨haK, xa⟩ := mem_filter.mp ha
  obtain ⟨hbK, xb⟩ := mem_filter.mp hb
  have seg := C11Stability.CorePath.clique_segment (n := 6) (by omega) (by omega) cl haK hbK ab
  exact noG ((seg.prepend hx xa).close (by omega) xb.symm)

/-- Two distinct vertices outside a `G`-`K_5` that are `G`-adjacent cannot attach to distinct
vertices of `K`. -/
lemma clique5_adj_no_distinct {V : Type} {G : SimpleGraph V} {K : Finset V} {x y a b : V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G K) (nk : K.card = 5)
    (hx : x ∉ K) (hy : y ∉ K) (xy : G.Adj x y)
    (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b) (xa : G.Adj x a) (yb : G.Adj y b) : False := by
  have seg := C11Stability.CorePath.clique_segment (n := 5) (by omega) (by omega) cl ha hb ab
  have hy' : y ∉ insert x K := by simp [xy.ne.symm, hy]
  exact noG (((seg.prepend hx xa).prepend hy' xy.symm).close (by omega) yb.symm)

/-- Helper: two distinct vertices outside a `G`-`K_5` cannot have two `G`-neighbors `a1, a5` for
`x` and a `G`-neighbor `a2 ∉ {a1, a5}` for `y` while `deg_G(y, K) ≥ 2`. -/
private lemma clique5_two_high_aux {V : Type} {G : SimpleGraph V} {K : Finset V} {x y a1 a5 a2 : V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G K) (nk : K.card = 5)
    (hx : x ∉ K) (hy : y ∉ K) (xy : x ≠ y)
    (ha1 : a1 ∈ K) (ha5 : a5 ∈ K) (h15 : a1 ≠ a5) (xa1 : G.Adj x a1) (xa5 : G.Adj x a5)
    (ha2 : a2 ∈ K) (h21 : a2 ≠ a1) (h25 : a2 ≠ a5) (ya2 : G.Adj y a2)
    (hy2 : 2 ≤ (K.filter (G.Adj y)).card) : False := by
  obtain ⟨b, hb, ba2⟩ := pickOne hy2 a2
  obtain ⟨hbK, yb⟩ := mem_filter.mp hb
  have neK : ∀ z ∈ K, x ≠ z ∧ y ≠ z := fun z hz =>
    ⟨fun e => hx (e ▸ hz), fun e => hy (e ▸ hz)⟩
  by_cases hb15 : b = a1 ∨ b = a5
  · have step : ∀ u v : V, u ∈ K → v ∈ K → u ≠ v → a2 ≠ u → a2 ≠ v →
        G.Adj x u → G.Adj x v → G.Adj y v → False := by
      intro u v hu hv huv h2u h2v xu xv yv
      let R := K \ {u, v, a2}
      have hsub : ({u, v, a2} : Finset V) ⊆ K := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, a2} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [h2v.symm]
        · simp [huv, h2u.symm]
      have hRcard : R.card = 2 := by rw [card_sdiff_of_subset hsub, nk, hcard3]
      obtain ⟨a3, ha3, a4, ha4, h34⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      obtain ⟨ha3K, ha3n⟩ := mem_sdiff.mp ha3
      obtain ⟨ha4K, ha4n⟩ := mem_sdiff.mp ha4
      simp only [mem_insert, mem_singleton, not_or] at ha3n ha4n
      have ha3u : u ≠ a3 := Ne.symm ha3n.1
      have ha4u : u ≠ a4 := Ne.symm ha4n.1
      have ha3v : a3 ≠ v := ha3n.2.1
      have ha32 : a3 ≠ a2 := ha3n.2.2
      have ha4v : a4 ≠ v := ha4n.2.1
      have ha42 : a4 ≠ a2 := ha4n.2.2
      have hnd : [x, u, a3, a4, a2, y, v].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(neK u hu).1, (neK a3 ha3K).1, (neK a4 ha4K).1, (neK a2 ha2).1, xy, (neK v hv).1⟩,
          ⟨ha3u, ha4u, h2u.symm, (neK u hu).2.symm, huv⟩,
          ⟨h34, ha32, (neK a3 ha3K).2.symm, ha3v⟩,
          ⟨ha42, (neK a4 ha4K).2.symm, ha4v⟩,
          ⟨(neK a2 ha2).2.symm, h2v⟩,
          (neK v hv).2⟩
      exact noG (has_c7_of_nodup x u a3 a4 a2 y v hnd
        xu (cl u hu a3 ha3K ha3u) (cl a3 ha3K a4 ha4K h34)
        (cl a4 ha4K a2 ha2 ha42) ya2.symm yv xv.symm)
    rcases hb15 with h1 | h5
    · exact step a5 a1 ha5 ha1 h15.symm h25 h21 xa5 xa1 (h1 ▸ yb)
    · exact step a1 a5 ha1 ha5 h15 h21 h25 xa1 xa5 (h5 ▸ yb)
  · push Not at hb15
    obtain ⟨hb1, hb5⟩ := hb15
    let R := K \ {a1, a5, a2, b}
    have hsub : ({a1, a5, a2, b} : Finset V) ⊆ K := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({a1, a5, a2, b} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [ba2.symm]
      · simp [h25.symm, hb5.symm]
      · simp [h15, h21.symm, hb1.symm]
    have hRcard : R.card = 1 := by rw [card_sdiff_of_subset hsub, nk, hcard4]
    obtain ⟨a4, ha4⟩ := card_pos.mp (by omega : 0 < R.card)
    obtain ⟨ha4K, ha4n⟩ := mem_sdiff.mp ha4
    simp only [mem_insert, mem_singleton, not_or] at ha4n
    have ha14 : a1 ≠ a4 := Ne.symm ha4n.1
    have ha45 : a4 ≠ a5 := ha4n.2.1
    have ha24 : a2 ≠ a4 := Ne.symm ha4n.2.2.1
    have hb4 : b ≠ a4 := Ne.symm ha4n.2.2.2
    have hnd : [x, a1, a2, y, b, a4, a5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(neK a1 ha1).1, (neK a2 ha2).1, xy, (neK b hbK).1, (neK a4 ha4K).1, (neK a5 ha5).1⟩,
        ⟨h21.symm, (neK a1 ha1).2.symm, hb1.symm, ha14, h15⟩,
        ⟨(neK a2 ha2).2.symm, ba2.symm, ha24, h25⟩,
        ⟨(neK b hbK).2, (neK a4 ha4K).2, (neK a5 ha5).2⟩,
        ⟨hb4, hb5⟩,
        ha45⟩
    exact noG (has_c7_of_nodup x a1 a2 y b a4 a5 hnd
      xa1 (cl a1 ha1 a2 ha2 h21.symm) ya2.symm yb
      (cl b hbK a4 ha4K hb4) (cl a4 ha4K a5 ha5 ha45) xa5.symm)

/-- On a `G`-`K_5`, any two distinct exterior vertices of `G`-degree `≥ 2` must have the exact
same 2-element `G`-neighborhood in `K`. -/
lemma clique5_two_high {V : Type} {G : SimpleGraph V} {K : Finset V} {x y : V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G K) (nk : K.card = 5)
    (hx : x ∉ K) (hy : y ∉ K) (xy : x ≠ y)
    (hx2 : 2 ≤ (K.filter (G.Adj x)).card) (hy2 : 2 ≤ (K.filter (G.Adj y)).card) :
    K.filter (G.Adj x) = K.filter (G.Adj y) ∧ (K.filter (G.Adj x)).card = 2 := by
  let Nx := K.filter (G.Adj x)
  let Ny := K.filter (G.Adj y)
  change 2 ≤ Nx.card at hx2
  change 2 ≤ Ny.card at hy2
  obtain ⟨a1, ha1, a5, ha5, h15⟩ := Finset.one_lt_card.mp (by omega : 1 < Nx.card)
  by_cases hsub : Ny ⊆ {a1, a5}
  · have hcard2 : ({a1, a5} : Finset V).card = 2 := by
      rw [card_insert_of_notMem (by simp [h15]), card_singleton]
    have hNy_eq : Ny = {a1, a5} := eq_of_subset_of_card_le hsub (by omega)
    have hNx_sub : Nx ⊆ {a1, a5} := by
      by_contra hnot
      obtain ⟨a2, ha2Nx, ha2n⟩ := not_subset.mp hnot
      simp only [mem_insert, mem_singleton, not_or] at ha2n
      have ha1Ny : a1 ∈ Ny := hNy_eq ▸ mem_insert_self a1 {a5}
      have ha5Ny : a5 ∈ Ny := hNy_eq ▸ mem_insert_of_mem (mem_singleton_self a5)
      exact clique5_two_high_aux noG cl nk hy hx xy.symm
        (mem_filter.mp ha1Ny).1 (mem_filter.mp ha5Ny).1 h15
        (mem_filter.mp ha1Ny).2 (mem_filter.mp ha5Ny).2
        (mem_filter.mp ha2Nx).1 ha2n.1 ha2n.2 (mem_filter.mp ha2Nx).2 hx2
    have hNx_eq : Nx = {a1, a5} := eq_of_subset_of_card_le hNx_sub (by omega)
    exact ⟨hNx_eq.trans hNy_eq.symm, by change Nx.card = 2; rw [hNx_eq, hcard2]⟩
  · obtain ⟨a2, ha2Ny, ha2n⟩ := not_subset.mp hsub
    simp only [mem_insert, mem_singleton, not_or] at ha2n
    exfalso
    exact clique5_two_high_aux noG cl nk hx hy xy
      (mem_filter.mp ha1).1 (mem_filter.mp ha5).1 h15
      (mem_filter.mp ha1).2 (mem_filter.mp ha5).2
      (mem_filter.mp ha2Ny).1 ha2n.1 ha2n.2 (mem_filter.mp ha2Ny).2 hy2

/-- On a `G`-`K_5`, at most one exterior vertex can have `G`-degree `≥ 3`. -/
lemma clique5_few_ge3 {V : Type} {G : SimpleGraph V} {K Y : Finset V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G K) (nk : K.card = 5) (ds : Disjoint K Y) :
    (Y.filter (fun x => 3 ≤ (K.filter (G.Adj x)).card)).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  by_contra xy
  obtain ⟨hxY, hx3⟩ := mem_filter.mp hx
  obtain ⟨hyY, hy3⟩ := mem_filter.mp hy
  have h := (clique5_two_high noG cl nk (disjoint_right.mp ds hxY) (disjoint_right.mp ds hyY)
    xy (by omega) (by omega)).2
  omega

/-- Helper: on a `G`-`K_4`, three exterior vertices of `G`-degree `≥ 3` cannot have two with
different 3-element subsets contained in their neighborhoods. -/
private lemma clique4_three_diff {V : Type} {G : SimpleGraph V} {Q : Finset V}
    {x y z a b c d : V} (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G Q) (nq : Q.card = 4)
    (hx : x ∉ Q) (hy : y ∉ Q) (hz : z ∉ Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hndQ : [a, b, c, d].Nodup)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ya : G.Adj y a) (yb : G.Adj y b) (yd : G.Adj y d)
    (hz3 : 3 ≤ (Q.filter (G.Adj z)).card) : False := by
  have neQ : ∀ w ∈ Q, x ≠ w ∧ y ≠ w ∧ z ≠ w := fun w hw =>
    ⟨fun e => hx (e ▸ hw), fun e => hy (e ▸ hw), fun e => hz (e ▸ hw)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hndQ
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hndQ
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hda : d ≠ a := Ne.symm had
  have hcb : c ≠ b := Ne.symm hbc
  have hdb : d ≠ b := Ne.symm hbd
  have hdc : d ≠ c := Ne.symm hcd
  have hQeq : Q = {a, b, c, d} := by
    have hsub : ({a, b, c, d} : Finset V) ⊆ Q := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({a, b, c, d} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  -- Among {a, b, c, d}, z is G-adjacent to at least 3 of them.
  have hmiss : (G.Adj z a ∧ G.Adj z b) ∨ (G.Adj z b ∧ G.Adj z c) ∨ (G.Adj z a ∧ G.Adj z c) := by
    by_cases za : G.Adj z a <;> by_cases zb : G.Adj z b <;> by_cases zc : G.Adj z c
    · exact Or.inl ⟨za, zb⟩
    · exact Or.inl ⟨za, zb⟩
    · exact Or.inr (Or.inr ⟨za, zc⟩)
    · exfalso
      have hsub : Q.filter (G.Adj z) ⊆ {a, d} := by
        intro w hw; obtain ⟨hwQ, zw⟩ := mem_filter.mp hw
        rw [hQeq] at hwQ; simp only [mem_insert, mem_singleton] at hwQ ⊢
        rcases hwQ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (zb zw).elim
        · exact (zc zw).elim
        · exact Or.inr rfl
      have hle := (card_le_card hsub).trans (card_insert_le a {d})
      rw [card_singleton] at hle; omega
    · exact Or.inr (Or.inl ⟨zb, zc⟩)
    · exfalso
      have hsub : Q.filter (G.Adj z) ⊆ {b, d} := by
        intro w hw; obtain ⟨hwQ, zw⟩ := mem_filter.mp hw
        rw [hQeq] at hwQ; simp only [mem_insert, mem_singleton] at hwQ ⊢
        rcases hwQ with rfl | rfl | rfl | rfl
        · exact (za zw).elim
        · exact Or.inl rfl
        · exact (zc zw).elim
        · exact Or.inr rfl
      have hle := (card_le_card hsub).trans (card_insert_le b {d})
      rw [card_singleton] at hle; omega
    · exfalso
      have hsub : Q.filter (G.Adj z) ⊆ {c, d} := by
        intro w hw; obtain ⟨hwQ, zw⟩ := mem_filter.mp hw
        rw [hQeq] at hwQ; simp only [mem_insert, mem_singleton] at hwQ ⊢
        rcases hwQ with rfl | rfl | rfl | rfl
        · exact (za zw).elim
        · exact (zb zw).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle := (card_le_card hsub).trans (card_insert_le c {d})
      rw [card_singleton] at hle; omega
    · exfalso
      have hsub : Q.filter (G.Adj z) ⊆ {d} := by
        intro w hw; obtain ⟨hwQ, zw⟩ := mem_filter.mp hw
        rw [hQeq] at hwQ; simp only [mem_insert, mem_singleton] at hwQ ⊢
        rcases hwQ with rfl | rfl | rfl | rfl
        · exact (za zw).elim
        · exact (zb zw).elim
        · exact (zc zw).elim
        · rfl
      have hle := card_le_card hsub
      rw [card_singleton] at hle; omega
  rcases hmiss with ⟨za, zb⟩ | ⟨zb, zc⟩ | ⟨za, zc⟩
  · have hnd : [x, c, d, y, b, z, a].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(neQ c hc).1, (neQ d hd).1, hxy, (neQ b hb).1, hxz, (neQ a ha).1⟩,
        ⟨hcd, (neQ c hc).2.1.symm, hcb, (neQ c hc).2.2.symm, hca⟩,
        ⟨(neQ d hd).2.1.symm, hdb, (neQ d hd).2.2.symm, hda⟩,
        ⟨(neQ b hb).2.1, hyz, (neQ a ha).2.1⟩,
        ⟨(neQ b hb).2.2.symm, hba⟩,
        (neQ a ha).2.2⟩
    exact noG (has_c7_of_nodup x c d y b z a hnd
      xc (cl c hc d hd hcd) yd.symm yb zb.symm za xa.symm)
  · have hnd : [x, a, d, y, b, z, c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(neQ a ha).1, (neQ d hd).1, hxy, (neQ b hb).1, hxz, (neQ c hc).1⟩,
        ⟨had, (neQ a ha).2.1.symm, hab, (neQ a ha).2.2.symm, hac⟩,
        ⟨(neQ d hd).2.1.symm, hdb, (neQ d hd).2.2.symm, hdc⟩,
        ⟨(neQ b hb).2.1, hyz, (neQ c hc).2.1⟩,
        ⟨(neQ b hb).2.2.symm, hbc⟩,
        (neQ c hc).2.2⟩
    exact noG (has_c7_of_nodup x a d y b z c hnd
      xa (cl a ha d hd had) yd.symm yb zb.symm zc xc.symm)
  · have hnd : [x, b, d, y, a, z, c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(neQ b hb).1, (neQ d hd).1, hxy, (neQ a ha).1, hxz, (neQ c hc).1⟩,
        ⟨hbd, (neQ b hb).2.1.symm, hba, (neQ b hb).2.2.symm, hbc⟩,
        ⟨(neQ d hd).2.1.symm, hda, (neQ d hd).2.2.symm, hdc⟩,
        ⟨(neQ a ha).2.1, hyz, (neQ c hc).2.1⟩,
        ⟨(neQ a ha).2.2.symm, hac⟩,
        (neQ c hc).2.2⟩
    exact noG (has_c7_of_nodup x b d y a z c hnd
      xb (cl b hb d hd hbd) yd.symm ya za.symm zc xc.symm)

/-- On a `G`-`K_4`, if `|Y| ≥ 3` and every `y ∈ Y` has `deg_G(y, Q) ≥ 3`, then all `y ∈ Y` have
the exact same 3-element `G`-neighborhood in `Q`. -/
lemma clique4_common_nbhd {V : Type} {G : SimpleGraph V} {Q Y : Finset V}
    (noG : ¬ (cycleGraph 7 ⊑ G)) (cl : IsCliqueSet G Q) (nq : Q.card = 4)
    (ds : Disjoint Q Y) (ny : 3 ≤ Y.card)
    (deg : ∀ y ∈ Y, 3 ≤ (Q.filter (G.Adj y)).card) :
    ∃ S ⊆ Q, S.card = 3 ∧ ∀ y ∈ Y, Q.filter (G.Adj y) = S := by
  -- First, show no two distinct x, y ∈ Y can have subsets of size 3 in Nx, Ny that differ.
  have hno_diff : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ Sx Sy : Finset V,
      Sx ⊆ Q.filter (G.Adj x) → Sy ⊆ Q.filter (G.Adj y) →
      Sx.card = 3 → Sy.card = 3 → Sx = Sy := by
    intro x hx y hy hxy Sx Sy hSx hSy cSx cSy
    by_contra hne
    have hSxQ : Sx ⊆ Q := hSx.trans (filter_subset _ _)
    have hSyQ : Sy ⊆ Q := hSy.trans (filter_subset _ _)
    have hnd : ¬ (Sx ⊆ Sy) := fun h => hne (eq_of_subset_of_card_le h (by omega))
    obtain ⟨c, hcSx, hcSy⟩ := not_subset.mp hnd
    have hnd2 : ¬ (Sy ⊆ Sx) := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨d, hdSy, hdSx⟩ := not_subset.mp hnd2
    have hcd : c ≠ d := fun e => hcSy (e ▸ hdSy)
    have hI : 2 ≤ (Sx ∩ Sy).card := by
      have := inter_card_ge hSxQ hSyQ; omega
    obtain ⟨a, haI, b, hbI, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Sx ∩ Sy).card)
    obtain ⟨haSx, haSy⟩ := mem_inter.mp haI
    obtain ⟨hbSx, hbSy⟩ := mem_inter.mp hbI
    have hac : a ≠ c := fun e => hcSy (e ▸ haSy)
    have had : a ≠ d := fun e => hdSx (e ▸ haSx)
    have hbc : b ≠ c := fun e => hcSy (e ▸ hbSy)
    have hbd : b ≠ d := fun e => hdSx (e ▸ hbSx)
    obtain ⟨z, hz, hzx, hzy⟩ := pickTwo ny x y
    have hndQ : [a, b, c, d].Nodup := by
      simp [hab, hac, had, hbc, hbd, hcd]
    exact clique4_three_diff noG cl nq
      (disjoint_right.mp ds hx) (disjoint_right.mp ds hy) (disjoint_right.mp ds hz)
      hxy hzx.symm hzy.symm
      (hSxQ haSx) (hSxQ hbSx) (hSxQ hcSx) (hSyQ hdSy) hndQ
      (mem_filter.mp (hSx haSx)).2 (mem_filter.mp (hSx hbSx)).2 (mem_filter.mp (hSx hcSx)).2
      (mem_filter.mp (hSy haSy)).2 (mem_filter.mp (hSy hbSy)).2 (mem_filter.mp (hSy hdSy)).2
      (deg z hz)
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (deg x0 hx0)
  refine ⟨S, hSsub.trans (filter_subset _ _), hScard, fun y hy => ?_⟩
  have hcard3 : ∀ w ∈ Y, (Q.filter (G.Adj w)).card = 3 := by
    intro w hw
    by_contra hne3
    have h4 : (Q.filter (G.Adj w)).card = 4 := by
      have := card_filter_le Q (G.Adj w); have := deg w hw; omega
    obtain ⟨u, hu, huw⟩ := pickOne (by omega : 2 ≤ Y.card) w
    obtain ⟨Su, hSusub, hSucard⟩ := exists_subset_card_eq (deg u hu)
    -- Q has two distinct 3-element subsets, both inside Q.filter (G.Adj w) = Q
    have hQw : Q.filter (G.Adj w) = Q := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    obtain ⟨q, hqQ, hqSu⟩ := not_subset.mp (show ¬ Q ⊆ Su by
      intro h; have := card_le_card h; omega)
    obtain ⟨p, hpSu⟩ := card_pos.mp (by omega : 0 < Su.card)
    let Sw := insert q (Su.erase p)
    have hSw_sub : Sw ⊆ Q.filter (G.Adj w) := by
      rw [hQw]
      exact insert_subset hqQ ((erase_subset p Su).trans (hSusub.trans (filter_subset _ _)))
    have hSw_card : Sw.card = 3 := by
      rw [card_insert_of_notMem (fun h => hqSu (mem_of_mem_erase h)), card_erase_of_mem hpSu]
      omega
    have heq := hno_diff w hw u hu huw.symm Sw Su hSw_sub hSusub hSw_card hSucard
    exact hqSu (heq ▸ mem_insert_self q _)
  by_cases hyx : y = x0
  · subst hyx
    exact (eq_of_subset_of_card_le hSsub (by rw [hcard3 y hy, hScard])).symm
  · exact (hno_diff x0 hx0 y hy (Ne.symm hyx) S (Q.filter (G.Adj y))
      hSsub Subset.rfl hScard (hcard3 y hy)).symm

/-! ## Section 3: `B`-bipartite `Live`, `Good`, and second-stability `stability_rows` -/

noncomputable def heavy {V : Type} (B : SimpleGraph V) (A J : Finset V) : Finset V :=
  J.filter (fun x => 2 ≤ (A.filter (B.Adj x)).card)

lemma heavy_sub {V : Type} (B : SimpleGraph V) (A J : Finset V) : heavy B A J ⊆ J :=
  filter_subset _ _

def Good {V : Type} (B G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  (A.filter (B.Adj x)).card = 0 ∨
  ((A.filter (B.Adj x)).card ≤ 1 ∧ (A.filter (G.Adj x)).card = 0)

noncomputable def goodSet {V : Type} (B G : SimpleGraph V) (A J : Finset V) : Finset V :=
  J.filter (Good B G A)

lemma goodSet_sub_sdiff_heavy {V : Type} (B G : SimpleGraph V) (A J : Finset V) :
    goodSet B G A J ⊆ J \ heavy B A J := by
  intro x hx
  obtain ⟨hxJ, hgood⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hxJ, fun hbad => ?_⟩
  have h2 : 2 ≤ (A.filter (B.Adj x)).card := (mem_filter.mp hbad).2
  rcases hgood with h0 | ⟨h1, _⟩ <;> omega

structure Live {V : Type} (B : SimpleGraph V) (P Q : Finset V) (s : V) : Prop where
  core : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q
  left : s ∈ P → ∃ q ∈ Q, B.Adj s q
  right : s ∈ Q → ∃ p ∈ P, B.Adj p s

lemma Live.flip {V : Type} {B : SimpleGraph V} {P Q : Finset V} {s : V}
    (l : Live B P Q s) : Live B Q P s :=
  ⟨fun q hq p hp a b => (l.core p hp q hq b a).symm,
   fun h => by obtain ⟨p, hp, e⟩ := l.right h; exact ⟨p, hp, e.symm⟩,
   fun h => by obtain ⟨q, hq, e⟩ := l.left h; exact ⟨q, hq, e.symm⟩⟩

lemma Live.complete {V : Type} {B : SimpleGraph V} {A Q : Finset V}
    (na : 0 < A.card) (nq : 0 < Q.card) (full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q) :
    ∃ s, Live B A Q s := by
  obtain ⟨a, ha⟩ := card_pos.mp na
  obtain ⟨q, hq⟩ := card_pos.mp nq
  exact ⟨a, fun p hp r hr _ _ => full p hp r hr,
    fun _ => ⟨q, hq, full a ha q hq⟩, fun h => ⟨a, ha, full a ha a h⟩⟩

private lemma Live.full {V : Type} {B : SimpleGraph V} {A Q : Finset V} {s : V}
    (l : Live B A Q s) :
    ∀ a ∈ A.erase s, ∀ q ∈ Q.erase s, B.Adj a q :=
  fun a ha q hq => l.core a (mem_erase.mp ha).2 q (mem_erase.mp hq).2
    (mem_erase.mp ha).1 (mem_erase.mp hq).1

private lemma core_size3 {V : Type} {A : Finset V} (h : 4 ≤ A.card) (s : V) :
    3 ≤ (A.erase s).card :=
  le_trans (by omega : 3 ≤ A.card - 1) pred_card_le_card_erase

private lemma heavy_attachment {V : Type} {B : SimpleGraph V} {A J : Finset V} {x : V}
    (hx : x ∈ heavy B A J) (s : V) : ∃ a ∈ A.erase s, B.Adj x a := by
  obtain ⟨a, ha, ne⟩ := pickOne (mem_filter.mp hx).2 s
  exact ⟨a, mem_erase.mpr ⟨ne, (mem_filter.mp ha).1⟩, (mem_filter.mp ha).2⟩

private lemma Live.avoids_core {V : Type} {B : SimpleGraph V} {A Q J : Finset V} {s : V}
    (l : Live B A Q s) (no : ¬ (cycleGraph 7 ⊑ B))
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : 4 ≤ A.card) (nq : 4 ≤ Q.card)
    {x q : V} (hx : x ∈ heavy B A J) (hq : q ∈ Q.erase s) : ¬ B.Adj x q := by
  intro e
  obtain ⟨a, ha, xa⟩ := heavy_attachment hx s
  have path := alternate (m := 3) (by omega) (ds.mono (erase_subset s A) (erase_subset s Q))
    (core_size3 na s) (core_size3 nq s) l.full ha hq
  have hj := heavy_sub B A J hx
  have out : x ∉ A.erase s ∪ Q.erase s := by
    simp [disjoint_left.mp da.symm hj, disjoint_left.mp dq.symm hj]
  exact no ((path.prepend out xa).close (by omega) e.symm)

lemma Live.separate {V : Type} {B : SimpleGraph V} {A Q J : Finset V} {s : V}
    (l : Live B A Q s) (no : ¬ (cycleGraph 7 ⊑ B))
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : 4 ≤ A.card) (nq : 4 ≤ Q.card) :
    Disjoint (heavy B Q J) (heavy B A J) := by
  refine disjoint_left.mpr fun x hq ha => ?_
  obtain ⟨q, hq', xq⟩ := heavy_attachment hq s
  exact l.avoids_core no ds da dq na nq ha hq' xq

lemma Live.anchor_path {V : Type} {B : SimpleGraph V} {A Q : Finset V} {s : V}
    (l : Live B A Q s) (ds : Disjoint A Q) (na : 4 ≤ A.card) (nq : 4 ≤ Q.card)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A.erase s) (ab : a ≠ b) :
    Segment B (A ∪ Q.erase s) 5 a b := by
  have d := ds.mono (erase_subset s A) (erase_subset s Q)
  have np := core_size3 na s
  have nd := core_size3 nq s
  have sub := union_subset_union (erase_subset s A) (Subset.rfl : Q.erase s ⊆ Q.erase s)
  by_cases h : a = s
  · subst a
    obtain ⟨q, hq, sq⟩ := l.left ha
    have qd : q ∈ Q.erase s := mem_erase.mpr ⟨(apart ds ha hq).symm, hq⟩
    have path := alternate (m := 2) (by omega) d.symm (by omega) (by omega)
      l.flip.full qd hb
    have out : s ∉ Q.erase s ∪ A.erase s := by simp
    apply (path.prepend out sq).mono
    rw [union_comm (Q.erase s)]
    exact insert_subset (mem_union_left _ ha) sub
  · exact (alternate_same (m := 2) (by omega) d (by omega) (by omega)
      l.full (mem_erase.mpr ⟨h, ha⟩) hb ab).mono sub

/-- Two distinct vertices outside `A ∪ Q` cannot be `B`-adjacent if they attach to distinct
vertices of `A` in a live `(A, Q)` crossing. -/
lemma Live.no_blue_bridge {V : Type} {B : SimpleGraph V} {A Q : Finset V} {s : V}
    (l : Live B A Q s) (no : ¬ (cycleGraph 7 ⊑ B))
    (ds : Disjoint A Q) (na : 4 ≤ A.card) (nq : 4 ≤ Q.card)
    {x y a b : V} (hx : x ∉ A ∪ Q) (hy : y ∉ A ∪ Q) (xy : B.Adj x y)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) (xa : B.Adj x a) (yb : B.Adj y b) : False := by
  have step : ∀ u v p q : V, u ∉ A ∪ Q → v ∉ A ∪ Q → B.Adj u v →
      p ∈ A → q ∈ A.erase s → p ≠ q → B.Adj u p → B.Adj v q → False := by
    intro u v p q hu hv uv hp hq pq up vq
    have path := l.anchor_path ds na nq hp hq pq
    have hu' : u ∉ A ∪ Q.erase s := fun h => hu (union_subset_union Subset.rfl (erase_subset s Q) h)
    have hv0 : v ∉ A ∪ Q.erase s := fun h => hv (union_subset_union Subset.rfl (erase_subset s Q) h)
    have hv' : v ∉ insert u (A ∪ Q.erase s) := fun h => (mem_insert.mp h).elim uv.ne.symm hv0
    exact no (((path.prepend hu' up).prepend hv' uv.symm).close (by omega) vq.symm)
  by_cases hbs : b = s
  · exact step y x b a hy hx xy.symm hb (mem_erase.mpr ⟨hbs ▸ ab, ha⟩) ab.symm yb xa
  · exact step x y a b hx hy xy ha (mem_erase.mpr ⟨hbs, hb⟩) ab xa yb

lemma star_extension {V : Type} {B : SimpleGraph V} {A Q Y : Finset V}
    (no : ¬ (cycleGraph 7 ⊑ B)) (ds : Disjoint A Q) (da : Disjoint A Y) (dq : Disjoint Q Y)
    (na : 4 ≤ A.card) (nq : 4 ≤ Q.card) (iq : IsIndep B Q)
    {s : V} (l : Live B A Q s) :
    IsIndep B (Q ∪ heavy B A Y) := by
  have out {x : V} (hx : x ∈ heavy B A Y) : x ∉ A ∪ Q.erase s := by
    have hy := heavy_sub B A Y hx
    simp [disjoint_left.mp da.symm hy, disjoint_left.mp dq.symm hy]
  have avoid {x y b : V} (hx : x ∈ heavy B A Y) (hy : y ∉ A ∪ Q.erase s)
      (hb : b ∈ A.erase s) (yb : B.Adj y b) : ¬ B.Adj x y := by
    intro e
    obtain ⟨a, ha, xa⟩ := heavy_attachment hx b
    obtain ⟨ab, ha'⟩ := mem_erase.mp ha
    have path := l.anchor_path ds na nq ha' hb ab
    have hy' : y ∉ insert x (A ∪ Q.erase s) := by simp [e.ne.symm, hy]
    exact no (((path.prepend (out hx) xa).prepend hy' e.symm).close (by omega) yb.symm)
  refine indep_union iq ?_ ?_
  · intro x hx y hy
    obtain ⟨b, hb, yb⟩ := heavy_attachment hy s
    exact avoid hx (out hy) hb yb
  · intro q hq x hx e
    by_cases h : q = s
    · subst q
      obtain ⟨b, hb, bs⟩ := l.right hq
      have os : s ∉ A ∪ Q.erase s := by simp [disjoint_left.mp ds.symm hq]
      exact avoid hx os (mem_erase.mpr ⟨apart ds hb hq, hb⟩) bs.symm e.symm
    · exact l.avoids_core no ds da dq na nq hx (mem_erase.mpr ⟨h, hq⟩) e.symm

lemma Frame.blue_heavy_indep_and_bound {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J A : Finset V} (f : Frame R B G m P Q J)
    (ap : A ⊆ P) (na : 4 ≤ A.card) (nq : 4 ≤ Q.card) {s : V} (l : Live B A Q s) :
    IsIndep B (Q ∪ heavy B A J) ∧ (heavy B A J).card ≤ P.card := by
  have ind := star_extension f.c.noB (f.pq.mono_left ap) (f.pj.mono_left ap) f.qj na nq f.iq l
  have hb := f.c.maxB _ ind
  rw [card_union_of_disjoint (f.qj.mono_right (heavy_sub B A J))] at hb
  have := f.size
  exact ⟨ind, by omega⟩

private lemma zero_or_touch {V : Type} (B : SimpleGraph V) (P : Finset V) (x : V) :
    (P.filter (B.Adj x)).card = 0 ∨ Touch B P x := by
  by_cases h : (P.filter (B.Adj x)).card = 0
  · exact Or.inl h
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact Or.inr ⟨p, mem_filter.mp hp⟩

private lemma degree_le_one {V : Type} {B : SimpleGraph V} {P : Finset V} {x s : V}
    (h : ∀ p ∈ P, B.Adj x p → p = s) : (P.filter (B.Adj x)).card ≤ 1 := by
  have sub : P.filter (B.Adj x) ⊆ {s} := fun p hp =>
    mem_singleton.mpr (h p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  exact (card_le_card sub).trans (by simp)

lemma green_cross_obstruction {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : 3 ≤ P.card) (nq : 3 ≤ Q.card) {x s b : V}
    (hx : x ∈ J) (hs : s ∈ P) (xs : B.Adj x s)
    (unique : ∀ q ∈ Q, B.Adj s q → q = b) :
    (P.filter (G.Adj x)).card = 0 ∨ (Q.filter (G.Adj x)).card = 0 := by
  rcases zero_or_touch G P x with h | ⟨u, hu, xu⟩
  · exact Or.inl h
  rcases zero_or_touch G Q x with h | ⟨v, hv, xv⟩
  · exact Or.inr h
  obtain ⟨q, hq, qb, qv⟩ := pickTwo nq b v
  have sq := (f.cross hs hq).resolve_left fun e => qb (unique q hq e)
  have us : u ≠ s := fun e => f.c.bg x s ⟨xs, e ▸ xu⟩
  have p := clique_segment (n := 3) (by omega) np f.cp hu hs us
  have r := clique_segment (n := 3) (by omega) nq f.cq hq hv qv
  have out : x ∉ P ∪ Q := by
    simp [disjoint_left.mp f.pj.symm hx, disjoint_left.mp f.qj.symm hx]
  exact (f.c.noG (((p.append r f.pq sq).prepend out xu).close (by omega) xv.symm)).elim

private lemma good_of_touching_both {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : 4 ≤ P.card) (nq : 4 ≤ Q.card) {s x : V}
    (l : Live B P Q s) (sq : s ∉ Q) (hx : x ∈ J)
    (tp : Touch B P x) (tq : Touch B Q x) : Good B G P x ∨ Good B G Q x := by
  have ds := f.pq.mono_left (erase_subset s P)
  have ne : 3 ≤ (P.erase s).card := core_size3 np s
  have full (p) (hp : p ∈ P.erase s) (q) (hq : q ∈ Q) : B.Adj p q :=
    l.core p (mem_of_mem_erase hp) q hq (mem_erase.mp hp).1 (fun e => sq (e ▸ hq))
  have only (p) (hp : p ∈ P) (xp : B.Adj x p) : p = s := by
    by_contra ps
    exact C11Stability.Exterior.not_both (k := 3) (by omega) f.c.noB ds ne (by omega)
      (f.ip.mono (erase_subset _ _)) f.iq full ⟨p, mem_erase.mpr ⟨ps, hp⟩, xp⟩ tq
  obtain ⟨p, hp, xp⟩ := tp
  have hs : s ∈ P := only p hp xp ▸ hp
  have xs : B.Adj x s := only p hp xp ▸ xp
  have same (q) (hq : q ∈ Q) (xq : B.Adj x q) (r) (hr : r ∈ Q) (sr : B.Adj s r) : q = r := by
    by_contra qr
    have path := alternate_same (m := 2) (by omega) ds.symm (by omega) (by omega)
      (fun u hu v hv => (full v hv u hu).symm) hq hr qr
    have ox : x ∉ Q ∪ P.erase s := by
      simp [disjoint_left.mp f.pj.symm hx, disjoint_left.mp f.qj.symm hx]
    have os : s ∉ insert x (Q ∪ P.erase s) := by simp [sq, xs.ne.symm]
    exact f.c.noB (((path.prepend ox xq).prepend os xs.symm).close (by omega) sr.symm)
  obtain ⟨b, hb, xb⟩ := tq
  have unique (r) (hr : r ∈ Q) (sr : B.Adj s r) : r = b := (same b hb xb r hr sr).symm
  rcases green_cross_obstruction f (by omega) (by omega) hx hs xs unique with gp | gq
  · exact Or.inl (Or.inr ⟨degree_le_one only, gp⟩)
  obtain ⟨r, hr, sr⟩ := l.left hs
  exact Or.inr (Or.inr ⟨degree_le_one (s := r) (fun q hq xq => same q hq xq r hr sr), gq⟩)

lemma Frame.good_either {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : 4 ≤ P.card) (nq : 4 ≤ Q.card) {s : V} (l : Live B P Q s)
    (x : V) (hx : x ∈ J) : Good B G P x ∨ Good B G Q x := by
  rcases zero_or_touch B P x with h | tp
  · exact Or.inl (Or.inl h)
  rcases zero_or_touch B Q x with h | tq
  · exact Or.inr (Or.inl h)
  by_cases hs : s ∈ Q
  · exact (good_of_touching_both f.flip nq np l.flip
      (disjoint_left.mp f.pq.symm hs) hx tq tp).symm
  exact good_of_touching_both f np nq l hs hx tp tq

lemma good_side_D1 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : 4 ≤ P.card) (nq : 4 ≤ Q.card) (nj : 15 ≤ J.card)
    {s : V} (l : Live B P Q s) :
    8 ≤ (goodSet B G P J).card ∨ 8 ≤ (goodSet B G Q J).card := by
  have sub : J ⊆ goodSet B G P J ∪ goodSet B G Q J := fun x hx =>
    mem_union.mpr ((f.good_either np nq l x hx).imp
      (fun h => mem_filter.mpr ⟨hx, h⟩) (fun h => mem_filter.mpr ⟨hx, h⟩))
  have hle := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Second-stability rows: on a `B`-independent `Q ∪ Y` of size `≥ 10` where `Q` is a `G`-clique
of size `≥ 3`, we recover `Z ⊆ Y` of size `≥ |Q| + |Y| - 7` with `deg_R(z, Q) ≥ |Q| - 1`. -/
lemma stability_rows {V : Type} {R B G : SimpleGraph V} {Q Y : Finset V} {m : ℕ}
    (c : Colors R B G m) (qy : Disjoint Q Y) (cl : IsCliqueSet G Q)
    (blue : IsIndep B (Q ∪ Y)) (nq : 3 ≤ Q.card) (big : 10 ≤ Q.card + Y.card) :
    ∃ Z ⊆ Y, Q.card + Y.card ≤ Z.card + 7 ∧
      ∀ z ∈ Z, Q.card ≤ (Q.filter (R.Adj z)).card + 1 := by
  have size : 10 ≤ (Q ∪ Y).card := by rwa [card_union_of_disjoint qy]
  obtain ⟨C, D, ds, parts, le, nc, lay⟩ := stability_on size c.noR c.noG
    (fun x hx y hy ne => (c.cover x y ne).imp_right
      (fun e => e.resolve_left (blue x hx y hy))) c.rg
  have cover : Q ⊆ C ∪ D := by rw [parts]; exact subset_union_left
  have opposite : ∀ (C' D' : Finset V), Disjoint C' D' → C' ∪ D' = Q ∪ Y → C'.card ≤ 6 →
      ∀ s : V, Q.erase s ⊆ C' → (∀ a ∈ C', ∀ x ∈ D', G.Adj a x → a = s ∨ x = s) →
      ∃ Z ⊆ Y, Q.card + Y.card ≤ Z.card + 7 ∧
        ∀ z ∈ Z, Q.card ≤ (Q.filter (R.Adj z)).card + 1 := by
    intro C' D' ds' parts' nc' s sub' star'
    have rows : D'.erase s ⊆ Y := by
      intro z hz
      obtain ⟨ne, hd⟩ := mem_erase.mp hz
      have hm : z ∈ Q ∪ Y := by rw [← parts']; exact mem_union_right _ hd
      exact (mem_union.mp hm).resolve_left fun hq =>
        disjoint_left.mp ds' (sub' (mem_erase.mpr ⟨ne, hq⟩)) hd
    refine ⟨D'.erase s, rows, ?_, ?_⟩
    · have total := congrArg Finset.card parts'
      rw [card_union_of_disjoint ds', card_union_of_disjoint qy] at total
      have loss : D'.card - 1 ≤ (D'.erase s).card := pred_card_le_card_erase
      omega
    · intro z hz
      obtain ⟨zs, zd⟩ := mem_erase.mp hz
      have neighbors : Q.erase s ⊆ Q.filter (R.Adj z) := by
        intro a ha
        have ac := sub' ha
        obtain ⟨as', aq⟩ := mem_erase.mp ha
        exact mem_filter.mpr ⟨aq, c.red (apart ds'.symm zd ac)
          (blue z (mem_union_right _ (rows hz)) a (mem_union_left _ aq))
          (fun e => (star' a ac z zd e.symm).elim as' zs)⟩
      exact Nat.sub_le_iff_le_add.mp (pred_card_le_card_erase.trans (card_le_card neighbors))
  rcases lay with ⟨_, _, _, _, s, _, star⟩ | ⟨iC, iD, _, _, _⟩
  · by_cases sub : Q.erase s ⊆ C
    · exact opposite C D ds parts nc s sub star
    have sub' : Q.erase s ⊆ D := by
      obtain ⟨a, ha, hac⟩ := not_subset.mp sub
      obtain ⟨as', aq⟩ := mem_erase.mp ha
      have ad := (mem_union.mp (cover aq)).resolve_left hac
      intro x hx
      obtain ⟨xs, xq⟩ := mem_erase.mp hx
      refine (mem_union.mp (cover xq)).resolve_left fun xc => ?_
      exact (star x xc a ad (cl x xq a aq (apart ds xc ad))).elim xs as'
    exact opposite D C ds.symm (by rw [union_comm, parts]) (le.trans nc) s sub'
      (fun x hx y hy e => (star y hy x hx e.symm).symm)
  · have meet : ∀ E : Finset V, IsIndep G E → (Q ∩ E).card ≤ 1 := fun E iE =>
      card_le_one.mpr fun x hx y hy => by
        by_contra ne
        exact iE x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
          (cl x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 ne)
    have bound := card_union_le (Q ∩ C) (Q ∩ D)
    rw [← inter_union_distrib_left, inter_eq_left.mpr cover] at bound
    have := meet C iC
    have := meet D iD
    omega

/-! ## Section 4: `R`-path constructors, `join_indep`, `deficit_elim`, and `tight_clique_conflict` -/

/-- Build a 3-vertex segment `u - a - v` inside `A ∪ U`. -/
lemma seg3_of_common {V : Type} {R : SimpleGraph V} {A U : Finset V} {u v a : V}
    (au : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (uv : u ≠ v)
    (ha : a ∈ A) (ua : R.Adj u a) (av : R.Adj a v) : Segment R (A ∪ U) 3 u v := by
  have p1 : Segment R ({v} : Finset V) 1 v v :=
    ⟨by omega, fun _ => v, rfl, rfl, fun _ _ => mem_singleton_self v,
      fun _ _ h1 h2 _ => by omega, fun _ h => by omega⟩
  have hav : a ∉ ({v} : Finset V) := by simp [apart au ha hv]
  have p2 := p1.prepend hav av
  have huv : u ∉ insert a ({v} : Finset V) := by simp [apart au.symm hu ha, uv]
  have p3 := p2.prepend huv ua
  refine p3.mono ?_
  intro x hx; simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_union_right _ hu
  · exact mem_union_left _ ha
  · exact mem_union_right _ hv

/-- Build a 5-vertex segment `u - a1 - h - a2 - v` inside `A ∪ U`. -/
lemma seg5_of_helper {V : Type} {R : SimpleGraph V} {A U : Finset V} {u v h a1 a2 : V}
    (au : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (hh : h ∈ U)
    (huv : u ≠ v) (huh : u ≠ h) (hhv : h ≠ v)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (h12 : a1 ≠ a2)
    (ua1 : R.Adj u a1) (a1h : R.Adj a1 h) (ha2' : R.Adj h a2) (a2v : R.Adj a2 v) :
    Segment R (A ∪ U) 5 u v := by
  have p1 : Segment R ({v} : Finset V) 1 v v :=
    ⟨by omega, fun _ => v, rfl, rfl, fun _ _ => mem_singleton_self v,
      fun _ _ h1 h2 _ => by omega, fun _ h => by omega⟩
  have p2 := p1.prepend (by simp [apart au ha2 hv] : a2 ∉ ({v} : Finset V)) a2v
  have p3 := p2.prepend (by simp [apart au.symm hh ha2, hhv] : h ∉ insert a2 {v}) ha2'
  have p4 := p3.prepend
    (by simp [apart au ha1 hh, h12, apart au ha1 hv] : a1 ∉ insert h (insert a2 {v})) a1h
  have p5 := p4.prepend
    (by simp [apart au.symm hu ha1, huh, apart au.symm hu ha2, huv] :
      u ∉ insert a1 (insert h (insert a2 {v}))) ua1
  refine p5.mono ?_
  intro x hx; simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact mem_union_right _ hu
  · exact mem_union_left _ ha1
  · exact mem_union_right _ hh
  · exact mem_union_left _ ha2
  · exact mem_union_right _ hv

/-- Build an `R`-`C_7` `u - a1 - h1 - a2 - h2 - a3 - v - u` from two helpers and three columns. -/
lemma c7_of_two_helpers {V : Type} {R : SimpleGraph V} {A U : Finset V}
    {u v h1 h2 a1 a2 a3 : V} (au : Disjoint A U)
    (hu : u ∈ U) (hv : v ∈ U) (hh1 : h1 ∈ U) (hh2 : h2 ∈ U)
    (huv : u ≠ v) (hu1 : u ≠ h1) (hu2 : u ≠ h2) (hv1 : v ≠ h1) (hv2 : v ≠ h2) (h12 : h1 ≠ h2)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A)
    (ha12 : a1 ≠ a2) (ha23 : a2 ≠ a3) (ha13 : a1 ≠ a3)
    (e1 : R.Adj u a1) (e2 : R.Adj a1 h1) (e3 : R.Adj h1 a2) (e4 : R.Adj a2 h2)
    (e5 : R.Adj h2 a3) (e6 : R.Adj a3 v) (e7 : R.Adj v u) : cycleGraph 7 ⊑ R := by
  have neAU : ∀ x ∈ U, ∀ a ∈ A, x ≠ a := fun x hx a ha => apart au.symm hx ha
  have hnd : [u, a1, h1, a2, h2, a3, v].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨neAU u hu a1 ha1, hu1, neAU u hu a2 ha2, hu2, neAU u hu a3 ha3, huv⟩,
      ⟨(neAU h1 hh1 a1 ha1).symm, ha12, (neAU h2 hh2 a1 ha1).symm, ha13, (neAU v hv a1 ha1).symm⟩,
      ⟨neAU h1 hh1 a2 ha2, h12, neAU h1 hh1 a3 ha3, hv1.symm⟩,
      ⟨(neAU h2 hh2 a2 ha2).symm, ha23, (neAU v hv a2 ha2).symm⟩,
      ⟨neAU h2 hh2 a3 ha3, hv2.symm⟩,
      (neAU v hv a3 ha3).symm⟩
  exact has_c7_of_nodup u a1 h1 a2 h2 a3 v hnd e1 e2 e3 e4 e5 e6 e7

/-- Closing a 5-vertex segment with a 2-vertex exterior path `v - x - y - u`. -/
lemma cycle7_of_ext2 {V : Type} {R : SimpleGraph V} {S : Finset V} {u v x y : V}
    (p : Segment R S 5 u v) (hx : x ∉ S) (hy : y ∉ S)
    (hv : R.Adj v x) (exy : R.Adj x y) (hu : R.Adj y u) : cycleGraph 7 ⊑ R := by
  have p1 := p.prepend hy hu
  have hx' : x ∉ insert y S := fun h => (mem_insert.mp h).elim exy.ne hx
  exact (p1.prepend hx' exy).close (by omega) hv

/-- Closing a 3-vertex segment with a 4-vertex exterior path `v - a - b - c - d - u`. -/
lemma cycle7_of_ext4 {V : Type} {R : SimpleGraph V} {S : Finset V} {u v a b c d : V}
    (p : Segment R S 3 u v)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S) (nd : [a, b, c, d].Nodup)
    (e1 : R.Adj v a) (e2 : R.Adj a b) (e3 : R.Adj b c) (e4 : R.Adj c d) (e5 : R.Adj d u) :
    cycleGraph 7 ⊑ R := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := nd
  have p1 := p.prepend hd e5
  have hc' : c ∉ insert d S := fun h => (mem_insert.mp h).elim hcd hc
  have p2 := p1.prepend hc' e4
  have hb' : b ∉ insert c (insert d S) := by simp [hbc, hbd, hb]
  have ha' : a ∉ insert c (insert d S) := by simp [hac, had, ha]
  exact cycle7_of_ext2 p2 ha' hb' e1 e2 e3

/-- 6-set pigeonhole: among 4 subsets of a 6-set each of size `≥ 4`, two intersect in `≥ 3`. -/
private lemma card6_exists_pair_inter3 {V : Type} {A H : Finset V} {f : V → Finset V}
    (na : A.card = 6) (nh : 4 ≤ H.card)
    (hsub : ∀ h ∈ H, f h ⊆ A) (hdeg : ∀ h ∈ H, 4 ≤ (f h).card) :
    ∃ h1 ∈ H, ∃ h2 ∈ H, h1 ≠ h2 ∧ 3 ≤ (f h1 ∩ f h2).card := by
  obtain ⟨S, hSH, hScard⟩ := exists_subset_card_eq nh
  by_contra! hall
  have hmiss : ∀ x ∈ S, (A \ f x).card = 2 := by
    intro x hx
    obtain ⟨y, hy, yx⟩ := pickOne (by omega : 2 ≤ S.card) x
    have hlt := hall x (hSH hx) y (hSH hy) yx.symm
    have h1 := card_sdiff_add_card_eq_card (hsub x (hSH hx))
    have h2 := card_sdiff_add_card_eq_card (hsub y (hSH hy))
    have h3 := inter_card_ge (hsub x (hSH hx)) (hsub y (hSH hy))
    have := hdeg x (hSH hx); have := hdeg y (hSH hy)
    omega
  have hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (A \ f x) (A \ f y) := by
    intro x hx y hy xy
    have hlt := hall x (hSH hx) y (hSH hy) xy
    have h1 : (A \ f x) ∪ (A \ f y) = A \ (f x ∩ f y) := by
      ext z; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have h2 : (A \ (f x ∩ f y)).card = 6 - (f x ∩ f y).card := by
      have hsubxy : f x ∩ f y ⊆ A := inter_subset_left.trans (hsub x (hSH hx))
      have := card_sdiff_add_card_eq_card hsubxy
      omega
    have h3 := card_union_add_card_inter (A \ f x) (A \ f y)
    rw [h1, h2, hmiss x hx, hmiss y hy] at h3
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  have hbi : (S.biUnion (fun x => A \ f x)).card = ∑ x ∈ S, (A \ f x).card :=
    card_biUnion fun x hx y hy xy => hdisj x hx y hy xy
  have hle : (S.biUnion (fun x => A \ f x)).card ≤ A.card :=
    card_le_card (biUnion_subset.mpr fun _ _ => sdiff_subset)
  have hsum : ∑ x ∈ S, (A \ f x).card = 8 := by
    rw [sum_congr rfl fun x hx => hmiss x hx, sum_const, hScard]; rfl
  omega

/-- Anchor of size 6: `|A| = 6`, `|U| ≥ 6`, `deg_R(x, A) ≥ 4` gives 3- and 5-vertex segments
and forces `U` to be `R`-independent. -/
lemma paths_of_card6 {V : Type} {R : SimpleGraph V} {A U : Finset V}
    (noR : ¬ (cycleGraph 7 ⊑ R)) (au : Disjoint A U) (na : A.card = 6) (nu : 6 ≤ U.card)
    (deg : ∀ x ∈ U, 4 ≤ (A.filter (R.Adj x)).card) :
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 3 u v) ∧
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 5 u v) ∧
    IsIndep R U := by
  have inter2 : ∀ x ∈ U, ∀ y ∈ U, 2 ≤ (A.filter (R.Adj x) ∩ A.filter (R.Adj y)).card := by
    intro x hx y hy
    have := inter_card_ge (filter_subset (R.Adj x) A) (filter_subset (R.Adj y) A)
    have := deg x hx; have := deg y hy; omega
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv uv
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (inter2 u hu v hv))
    obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
    exact seg3_of_common au hu hv uv (mem_filter.mp ha1).1
      (mem_filter.mp ha1).2 (mem_filter.mp ha2).2.symm
  · intro u hu v hv uv
    obtain ⟨h, hh, hhu, hhv⟩ := pickTwo (by omega : 3 ≤ U.card) u v
    obtain ⟨a1, ha1, a2, ha2, h12⟩ := exists_two_distinct
      (le_trans (by omega : 1 ≤ 2) (inter2 u hu h hh))
      (inter2 h hh v hv)
    obtain ⟨h1u, h1h⟩ := mem_inter.mp ha1
    obtain ⟨h2h, h2v⟩ := mem_inter.mp ha2
    exact seg5_of_helper au hu hv hh uv hhu.symm hhv (mem_filter.mp h1u).1 (mem_filter.mp h2h).1
      h12 (mem_filter.mp h1u).2 (mem_filter.mp h1h).2.symm
      (mem_filter.mp h2h).2 (mem_filter.mp h2v).2.symm
  · intro u hu v hv e
    let H := (U.erase u).erase v
    have hH : 4 ≤ H.card := by
      have h1 := card_erase_of_mem hu
      have h2 := card_erase_of_mem (mem_erase.mpr ⟨e.ne.symm, hv⟩)
      change 4 ≤ ((U.erase u).erase v).card
      omega
    have hHU : H ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨h1, hh1, h2, hh2, h12, hi3⟩ :=
      card6_exists_pair_inter3 (f := fun x => A.filter (R.Adj x)) na hH
        (fun x _ => filter_subset _ _) (fun x hx => deg x (hHU hx))
    obtain ⟨a1, ha1, a2, ha2, a3, ha3, ha12, ha23, ha13⟩ :=
      exists_three_distinct (le_trans (by omega : 1 ≤ 2) (inter2 u hu h1 (hHU hh1))) hi3
        (inter2 h2 (hHU hh2) v hv)
    have hh1v : h1 ≠ v := (mem_erase.mp hh1).1
    have hh1u : h1 ≠ u := (mem_erase.mp (mem_erase.mp hh1).2).1
    have hh2v : h2 ≠ v := (mem_erase.mp hh2).1
    have hh2u : h2 ≠ u := (mem_erase.mp (mem_erase.mp hh2).2).1
    exact noR (c7_of_two_helpers au hu hv (hHU hh1) (hHU hh2) e.ne hh1u.symm hh2u.symm
      hh1v.symm hh2v.symm h12
      (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1
      (mem_filter.mp (mem_inter.mp ha3).1).1 ha12 ha23 ha13
      (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
      (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
      (mem_filter.mp (mem_inter.mp ha3).1).2 (mem_filter.mp (mem_inter.mp ha3).2).2.symm e.symm)

/-- Anchor of size 5 with a pool `H ⊆ U` of `≥ 4` degree-4 helpers and all rows of degree `≥ 3`. -/
lemma paths_of_card5_helpers {V : Type} {R : SimpleGraph V} {A U H : Finset V}
    (noR : ¬ (cycleGraph 7 ⊑ R)) (au : Disjoint A U) (na : A.card = 5)
    (huSub : H ⊆ U) (nh : 4 ≤ H.card)
    (degH : ∀ h ∈ H, 4 ≤ (A.filter (R.Adj h)).card)
    (degU : ∀ x ∈ U, 3 ≤ (A.filter (R.Adj x)).card) :
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 3 u v) ∧
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 5 u v) ∧
    IsIndep R U := by
  have interUH : ∀ x ∈ U, ∀ h ∈ H, 2 ≤ (A.filter (R.Adj x) ∩ A.filter (R.Adj h)).card := by
    intro x hx h hh
    have := inter_card_ge (filter_subset (R.Adj x) A) (filter_subset (R.Adj h) A)
    have := degU x hx; have := degH h hh; omega
  have interHH : ∀ h1 ∈ H, ∀ h2 ∈ H, 3 ≤ (A.filter (R.Adj h1) ∩ A.filter (R.Adj h2)).card := by
    intro h1 hh1 h2 hh2
    have := inter_card_ge (filter_subset (R.Adj h1) A) (filter_subset (R.Adj h2) A)
    have := degH h1 hh1; have := degH h2 hh2; omega
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv uv
    have h1 : 1 ≤ (A.filter (R.Adj u) ∩ A.filter (R.Adj v)).card := by
      have := inter_card_ge (filter_subset (R.Adj u) A) (filter_subset (R.Adj v) A)
      have := degU u hu; have := degU v hv; omega
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) h1)
    obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
    exact seg3_of_common au hu hv uv (mem_filter.mp ha1).1
      (mem_filter.mp ha1).2 (mem_filter.mp ha2).2.symm
  · intro u hu v hv uv
    obtain ⟨h, hh, hhu, hhv⟩ := pickTwo (by omega : 3 ≤ H.card) u v
    obtain ⟨a1, ha1, a2, ha2, h12⟩ := exists_two_distinct
      (le_trans (by omega : 1 ≤ 2) (interUH u hu h hh))
      (inter_comm (A.filter (R.Adj v)) (A.filter (R.Adj h)) ▸ interUH v hv h hh)
    obtain ⟨h1u, h1h⟩ := mem_inter.mp ha1
    obtain ⟨h2h, h2v⟩ := mem_inter.mp ha2
    exact seg5_of_helper au hu hv (huSub hh) uv hhu.symm hhv
      (mem_filter.mp h1u).1 (mem_filter.mp h2h).1 h12
      (mem_filter.mp h1u).2 (mem_filter.mp h1h).2.symm
      (mem_filter.mp h2h).2 (mem_filter.mp h2v).2.symm
  · intro u hu v hv e
    let H' := (H.erase u).erase v
    have hH' : 2 ≤ H'.card := by
      have h1 := pred_card_le_card_erase (s := H) (a := u)
      have h2 := pred_card_le_card_erase (s := H.erase u) (a := v)
      change 2 ≤ ((H.erase u).erase v).card
      omega
    obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < H'.card)
    have hh1v : h1 ≠ v := (mem_erase.mp hh1).1
    have hh1u : h1 ≠ u := (mem_erase.mp (mem_erase.mp hh1).2).1
    have hh1H : h1 ∈ H := (mem_erase.mp (mem_erase.mp hh1).2).2
    have hh2v : h2 ≠ v := (mem_erase.mp hh2).1
    have hh2u : h2 ≠ u := (mem_erase.mp (mem_erase.mp hh2).2).1
    have hh2H : h2 ∈ H := (mem_erase.mp (mem_erase.mp hh2).2).2
    obtain ⟨a1, ha1, a2, ha2, a3, ha3, ha12, ha23, ha13⟩ :=
      exists_three_distinct (le_trans (by omega : 1 ≤ 2) (interUH u hu h1 hh1H))
        (interHH h1 hh1H h2 hh2H)
        (inter_comm (A.filter (R.Adj v)) (A.filter (R.Adj h2)) ▸ interUH v hv h2 hh2H)
    exact noR (c7_of_two_helpers au hu hv (huSub hh1H) (huSub hh2H) e.ne hh1u.symm hh2u.symm
      hh1v.symm hh2v.symm h12
      (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1
      (mem_filter.mp (mem_inter.mp ha3).1).1 ha12 ha23 ha13
      (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
      (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
      (mem_filter.mp (mem_inter.mp ha3).1).2 (mem_filter.mp (mem_inter.mp ha3).2).2.symm e.symm)

/-- Unified `(5, 5)` helper-mix lemma when `2 ≤ |D1|` (degree `≥ 4` in `P`) and `3 ≤ |D2|`
(complete to 3-set `T ⊆ P`): every distinct pair in `W` has both a 5-vertex segment and no
`R`-edge. -/
lemma paths_of_card5_w2_mix {V : Type} {R : SimpleGraph V} {P T W D1 D2 : Finset V}
    (noR : ¬ (cycleGraph 7 ⊑ R)) (pw : Disjoint P W) (np : P.card = 5)
    (tSub : T ⊆ P) (nt : T.card = 3)
    (d1W : D1 ⊆ W) (d2W : D2 ⊆ W) (d12 : Disjoint D1 D2)
    (nd1 : 2 ≤ D1.card) (nd2 : 3 ≤ D2.card)
    (degD1 : ∀ h ∈ D1, 4 ≤ (P.filter (R.Adj h)).card)
    (compD2 : ∀ h ∈ D2, ∀ t ∈ T, R.Adj h t)
    (degW : ∀ x ∈ W, 3 ≤ (P.filter (R.Adj x)).card ∨ 2 ≤ (T.filter (R.Adj x)).card) :
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Segment R (P ∪ W) 5 u v) ∧ IsIndep R W := by
  have fromD1 : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      3 ≤ (P.filter (R.Adj u)).card → 3 ≤ (P.filter (R.Adj v)).card →
      u ∉ D1 → v ∉ D1 →
      Segment R (P ∪ W) 5 u v ∧ ¬ R.Adj u v := by
    intro u hu v hv uv du dv nu1 nv1
    obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < D1.card)
    have hh1u : h1 ≠ u := fun e => nu1 (e ▸ hh1)
    have hh1v : h1 ≠ v := fun e => nv1 (e ▸ hh1)
    have hh2u : h2 ≠ u := fun e => nu1 (e ▸ hh2)
    have hh2v : h2 ≠ v := fun e => nv1 (e ▸ hh2)
    have i1 : 2 ≤ (P.filter (R.Adj u) ∩ P.filter (R.Adj h1)).card := by
      have := inter_card_ge (filter_subset (R.Adj u) P) (filter_subset (R.Adj h1) P)
      have := degD1 h1 hh1; omega
    have i2 : 3 ≤ (P.filter (R.Adj h1) ∩ P.filter (R.Adj h2)).card := by
      have := inter_card_ge (filter_subset (R.Adj h1) P) (filter_subset (R.Adj h2) P)
      have := degD1 h1 hh1; have := degD1 h2 hh2; omega
    have i3 : 2 ≤ (P.filter (R.Adj h2) ∩ P.filter (R.Adj v)).card := by
      have := inter_card_ge (filter_subset (R.Adj h2) P) (filter_subset (R.Adj v) P)
      have := degD1 h2 hh2; omega
    have i1v : 2 ≤ (P.filter (R.Adj h1) ∩ P.filter (R.Adj v)).card := by
      have := inter_card_ge (filter_subset (R.Adj h1) P) (filter_subset (R.Adj v) P)
      have := degD1 h1 hh1; omega
    constructor
    · obtain ⟨a1, ha1, a2, ha2, h12'⟩ := exists_two_distinct (le_trans (by omega : 1 ≤ 2) i1) i1v
      exact seg5_of_helper pw hu hv (d1W hh1) uv hh1u.symm hh1v
        (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1 h12'
        (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
        (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
    · intro e
      obtain ⟨a1, ha1, a2, ha2, a3, ha3, ha12, ha23, ha13⟩ :=
        exists_three_distinct (le_trans (by omega : 1 ≤ 2) i1) i2 i3
      exact noR (c7_of_two_helpers pw hu hv (d1W hh1) (d1W hh2) uv hh1u.symm hh2u.symm
        hh1v.symm hh2v.symm h12
        (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1
        (mem_filter.mp (mem_inter.mp ha3).1).1 ha12 ha23 ha13
        (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
        (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
        (mem_filter.mp (mem_inter.mp ha3).1).2 (mem_filter.mp (mem_inter.mp ha3).2).2.symm e.symm)
  have hitT : ∀ x ∈ W, 1 ≤ (T.filter (R.Adj x)).card := by
    intro x hx
    rcases degW x hx with h3 | h2
    · have := inter_card_ge (filter_subset (R.Adj x) P) tSub
      have hsub : P.filter (R.Adj x) ∩ T ⊆ T.filter (R.Adj x) := by
        intro a ha; obtain ⟨h1, h2⟩ := mem_inter.mp ha
        exact mem_filter.mpr ⟨h2, (mem_filter.mp h1).2⟩
      have := card_le_card hsub; omega
    · omega
  have both : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Segment R (P ∪ W) 5 u v ∧ ¬ R.Adj u v := by
    intro u hu v hv uv
    by_cases huv2 : u ∈ D2 ∧ v ∈ D2
    · have deg3 : ∀ x ∈ D2, 3 ≤ (P.filter (R.Adj x)).card := fun x hx => by
        have hsub : T ⊆ P.filter (R.Adj x) := fun t ht => mem_filter.mpr ⟨tSub ht, compD2 x hx t ht⟩
        have := card_le_card hsub; omega
      exact fromD1 u hu v hv uv (deg3 u huv2.1) (deg3 v huv2.2)
        (Finset.disjoint_right.mp d12 huv2.1) (Finset.disjoint_right.mp d12 huv2.2)
    · have hD2rem : 2 ≤ ((D2.erase u).erase v).card := by
        by_cases hu2 : u ∈ D2
        · have hv2 : v ∉ D2 := fun h => huv2 ⟨hu2, h⟩
          rw [erase_eq_of_notMem (fun h => hv2 (mem_of_mem_erase h)), card_erase_of_mem hu2]
          omega
        · rw [erase_eq_of_notMem hu2]
          have := pred_card_le_card_erase (s := D2) (a := v); omega
      by_cases hdiff : ∃ a1 ∈ T.filter (R.Adj u), ∃ a3 ∈ T.filter (R.Adj v), a1 ≠ a3
      · obtain ⟨a1, ha1, a3, ha3, h13⟩ := hdiff
        obtain ⟨a2, ha2T, ha21, ha23⟩ := pickTwo (by omega : 3 ≤ T.card) a1 a3
        obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hD2rem)
        have hh1v : h1 ≠ v := (mem_erase.mp hh1).1
        have hh1u : h1 ≠ u := (mem_erase.mp (mem_erase.mp hh1).2).1
        have hh1D : h1 ∈ D2 := (mem_erase.mp (mem_erase.mp hh1).2).2
        have hh2v : h2 ≠ v := (mem_erase.mp hh2).1
        have hh2u : h2 ≠ u := (mem_erase.mp (mem_erase.mp hh2).2).1
        have hh2D : h2 ∈ D2 := (mem_erase.mp (mem_erase.mp hh2).2).2
        obtain ⟨ha1T, ua1⟩ := mem_filter.mp ha1
        obtain ⟨ha3T, va3⟩ := mem_filter.mp ha3
        refine ⟨seg5_of_helper pw hu hv (d2W hh1D) uv hh1u.symm hh1v
          (tSub ha1T) (tSub ha3T) h13 ua1 (compD2 h1 hh1D a1 ha1T).symm
          (compD2 h1 hh1D a3 ha3T) va3.symm, fun e => noR ?_⟩
        exact c7_of_two_helpers pw hu hv (d2W hh1D) (d2W hh2D) uv hh1u.symm hh2u.symm
          hh1v.symm hh2v.symm h12 (tSub ha1T) (tSub ha2T) (tSub ha3T)
          ha21.symm ha23 h13 ua1 (compD2 h1 hh1D a1 ha1T).symm
          (compD2 h1 hh1D a2 ha2T) (compD2 h2 hh2D a2 ha2T).symm
          (compD2 h2 hh2D a3 ha3T) va3.symm e.symm
      · push Not at hdiff
        have hT1 : ∀ x ∈ W, (∀ a ∈ T.filter (R.Adj x), ∀ b ∈ T.filter (R.Adj x), a = b) →
            3 ≤ (P.filter (R.Adj x)).card ∧ x ∉ D1 := by
          intro x hx hsing
          have hle1 : (T.filter (R.Adj x)).card ≤ 1 := card_le_one.mpr hsing
          have h3 : 3 ≤ (P.filter (R.Adj x)).card := (degW x hx).resolve_right (by omega)
          have hnot : x ∉ D1 := by
            intro hxD1
            have := inter_card_ge (filter_subset (R.Adj x) P) tSub
            have hsub : P.filter (R.Adj x) ∩ T ⊆ T.filter (R.Adj x) := by
              intro a ha; obtain ⟨h1, h2⟩ := mem_inter.mp ha
              exact mem_filter.mpr ⟨h2, (mem_filter.mp h1).2⟩
            have := card_le_card hsub; have := degD1 x hxD1; omega
          exact ⟨h3, hnot⟩
        obtain ⟨tu, htu⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (hitT u hu))
        obtain ⟨tv, htv⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (hitT v hv))
        have huInfo := hT1 u hu fun a ha b hb => (hdiff a ha tv htv).trans (hdiff b hb tv htv).symm
        have hvInfo := hT1 v hv fun a ha b hb => (hdiff tu htu a ha).symm.trans (hdiff tu htu b hb)
        exact fromD1 u hu v hv uv huInfo.1 hvInfo.1 huInfo.2 hvInfo.2
  exact ⟨fun u hu v hv uv => (both u hu v hv uv).1,
    fun u hu v hv e => (both u hu v hv e.ne).2 e⟩

/-- Double-anchor join: if `U` and `W` are `R`-independent with a common vertex `w ∈ U ∩ W`,
`U` is dense into a 5+-set `A` disjoint from `Q ∪ W`, and `W` has 5-vertex segments from `w` to
every other vertex of `W` in `Q ∪ W`, then `U ∪ W` is `R`-independent. -/
lemma join_indep {V : Type} {R : SimpleGraph V} {A Q J U W : Finset V} {w : V}
    (no : ¬ (cycleGraph 7 ⊑ R))
    (aq : Disjoint A Q) (aj : Disjoint A J) (qj : Disjoint Q J)
    (uj : U ⊆ J) (wj : W ⊆ J) (iu : IsIndep R U) (iw : IsIndep R W)
    (wu : w ∈ U) (_ww : w ∈ W)
    (pathW : ∀ y ∈ W, w ≠ y → Segment R (Q ∪ W) 5 w y)
    (na : 5 ≤ A.card)
    (dense : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) :
    IsIndep R (U ∪ W) := by
  refine indep_union iu iw fun x hx y hy e => ?_
  by_cases xw : x ∈ W
  · exact iw x xw y hy e
  by_cases wy : w = y
  · subst y; exact iu x hx w wu e
  have size : 0 < (A.filter (R.Adj x) ∩ A.filter (R.Adj w)).card := by
    have := inter_card_ge (filter_subset (R.Adj x) A) (filter_subset (R.Adj w) A)
    have := dense x hx; have := dense w wu; omega
  obtain ⟨z, hz⟩ := card_pos.mp size
  obtain ⟨za, xz⟩ := mem_filter.mp (mem_inter.mp hz).1
  have wz := (mem_filter.mp (mem_inter.mp hz).2).2
  have outx : x ∉ Q ∪ W := fun h =>
    (mem_union.mp h).elim (Finset.disjoint_left.mp qj.symm (uj hx)) xw
  have outz : z ∉ Q ∪ W :=
    Finset.disjoint_left.mp (disjoint_union_right.mpr ⟨aq, aj.mono_right wj⟩) za
  exact no (cycle7_of_ext2 (pathW y hy wy) outx outz e.symm xz wz.symm)

/-! ### Deficit extension (`k = 3`) -/

lemma deficit_neighborhood_bound {V : Type} {R : SimpleGraph V} {U Q : Finset V} {m d : ℕ}
    (bound : AlphaBound R m) (hu : IsIndep R U) (hq : IsIndep R Q)
    (ds : Disjoint U Q) (size : U.card + d = m) (D : Finset V) (sub : D ⊆ Q) :
    D.card ≤ (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card + d := by
  let N := U.filter (fun x => ∃ q ∈ D, R.Adj q x)
  have i : IsIndep R ((U \ N) ∪ D) := by
    refine indep_union (hu.mono sdiff_subset) (hq.mono sub) fun x hx q hq' e => ?_
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, q, hq', e.symm⟩)
  have b := bound _ i
  rw [card_union_of_disjoint (ds.mono sdiff_subset sub)] at b
  have := card_sdiff_add_card_eq_card (show N ⊆ U from filter_subset _ _)
  change D.card ≤ N.card + d
  omega

structure DeficitAttachment {V : Type} (R : SimpleGraph V) (Q U : Finset V) (y q u : V) : Prop where
  memQ : q ∈ Q
  memU : u ∈ U
  yq : R.Adj y q
  qu : R.Adj q u

def DeficitPair {V : Type} (R : SimpleGraph V) (Q U : Finset V) (y z : V) : Prop :=
  ∃ q u r v, DeficitAttachment R Q U y q u ∧ DeficitAttachment R Q U z r v ∧ q ≠ r ∧ u ≠ v

lemma deficit_matching {V : Type} {R : SimpleGraph V} {U Q : Finset V} {m d : ℕ}
    (bound : AlphaBound R m) (hu : IsIndep R U) (hq : IsIndep R Q)
    (ds : Disjoint U Q) (size : U.card + d = m) {y : V}
    (deg : d + 2 ≤ (Q.filter (R.Adj y)).card) : DeficitPair R Q U y y := by
  let D := Q.filter (R.Adj y)
  have sub : D ⊆ Q := filter_subset _ _
  have expand := deficit_neighborhood_bound bound hu hq ds size
  have two : 2 ≤ (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card := by
    have := expand D sub; change d + 2 ≤ D.card at deg; omega
  obtain ⟨u, huN, v, hvN, uv⟩ := exists_two_distinct (le_trans (by omega : 1 ≤ 2) two) two
  obtain ⟨hu', q, hq', qu⟩ := mem_filter.mp huN
  obtain ⟨hv, r, hr, rv⟩ := mem_filter.mp hvN
  have route {a t : V} (ha : a ∈ D) (ht : t ∈ U) (at' : R.Adj a t) :
      DeficitAttachment R Q U y a t := ⟨sub ha, ht, (mem_filter.mp ha).2, at'⟩
  by_cases qr : q = r
  · subst r
    have one : 0 < (U.filter (fun x => ∃ s ∈ D \ {q}, R.Adj s x)).card := by
      have := expand (D \ {q}) (sdiff_subset.trans sub)
      have rem := le_card_sdiff ({q} : Finset V) D
      rw [card_singleton] at rem
      change d + 2 ≤ D.card at deg; omega
    obtain ⟨w, hwN⟩ := card_pos.mp one
    obtain ⟨hw, s, hs, sw⟩ := mem_filter.mp hwN
    obtain ⟨hsD, hsq⟩ := mem_sdiff.mp hs
    have sq : s ≠ q := by simpa using hsq
    by_cases wu : w = u
    · subst w; exact ⟨s, u, q, v, route hsD hw sw, route hr hv rv, sq, uv⟩
    exact ⟨s, w, q, u, route hsD hw sw, route hq' hu' qu, sq, wu⟩
  exact ⟨q, u, r, v, route hq' hu' qu, route hr hv rv, qr, uv⟩

lemma deficit_crossed_choice {V : Type} {R : SimpleGraph V} {Q U : Finset V} {y z : V}
    (my : DeficitPair R Q U y y) (mz : DeficitPair R Q U z z) : DeficitPair R Q U y z := by
  obtain ⟨q1, u1, q2, u2, a1, a2, nq, nu⟩ := my
  obtain ⟨r1, v1, r2, v2, b1, b2, nr, nv⟩ := mz
  by_contra bad
  have meets {q u r v : V} (a : DeficitAttachment R Q U y q u)
      (b : DeficitAttachment R Q U z r v) : q = r ∨ u = v := by
    by_cases eq : q = r
    · exact Or.inl eq
    exact Or.inr (by_contra fun ne => bad ⟨q, u, r, v, a, b, eq, ne⟩)
  have crossed {r v : V} (b : DeficitAttachment R Q U z r v) :
      (q1 = r ∧ u2 = v) ∨ (q2 = r ∧ u1 = v) := by
    rcases meets a1 b with h | h <;> rcases meets a2 b with k | k
    · exact (nq (h.trans k.symm)).elim
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨k, h⟩
    · exact (nu (h.trans k.symm)).elim
  have yr : R.Adj y r1 := by
    rcases crossed b1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h ▸ a1.yq
    · exact h ▸ a2.yq
  exact bad ⟨r1, v1, r2, v2, ⟨b1.memQ, b1.memU, yr, b1.qu⟩, b2, nr, nv⟩

/-- General deficit elimination (`d ≥ 0`), requiring both 5-vertex and 3-vertex segments in `A ∪ U`. -/
lemma deficit_elim {V : Type} {R : SimpleGraph V} {A U Q Z : Finset V} {m d : ℕ}
    (no : ¬ (cycleGraph 7 ⊑ R)) (bound : AlphaBound R m)
    (hu : IsIndep R U) (hq : IsIndep R Q) (size : U.card + d = m)
    (dq : Disjoint (A ∪ U) Q) (dz : Disjoint (A ∪ U) Z) (qz : Disjoint Q Z)
    (long : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 5 u v)
    (short : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 3 u v)
    (deg : ∀ z ∈ Z, d + 2 ≤ (Q.filter (R.Adj z)).card) :
    IsIndep R (U ∪ Z) ∧ Z.card ≤ d := by
  have pair (z) (hz : z ∈ Z) : DeficitPair R Q U z z :=
    deficit_matching bound hu hq (disjoint_union_left.mp dq).2 size (deg z hz)
  have nq := Finset.disjoint_left.mp dq.symm
  have nz := Finset.disjoint_left.mp dz.symm
  have cross : ∀ u ∈ U, ∀ z ∈ Z, ¬ R.Adj u z := by
    intro u hu' z hz e
    have close {q v : V} (a : DeficitAttachment R Q U z q v) (vu : v ≠ u) : False :=
      no (cycle7_of_ext2 (long v a.memU u hu' vu) (nz hz) (nq a.memQ) e a.yq a.qu)
    obtain ⟨q, v, r, w, a, b, _, vw⟩ := pair z hz
    by_cases vu : v = u
    · exact close b (fun h => vw (vu.trans h.symm))
    exact close a vu
  have iz : IsIndep R Z := by
    intro y hy z hz e
    obtain ⟨q, u, r, v, a, b, qr, uv⟩ := deficit_crossed_choice (pair y hy) (pair z hz)
    have nd : [r, z, y, q].Nodup := by
      simp [apart qz b.memQ hz, apart qz b.memQ hy, qr.symm, e.ne.symm,
        apart qz.symm hz a.memQ, apart qz.symm hy a.memQ]
    exact no (cycle7_of_ext4 (short u a.memU v b.memU uv)
      (nq b.memQ) (nz hz) (nz hy) (nq a.memQ) nd b.qu.symm b.yq.symm e.symm a.yq a.qu)
  have ind := indep_union hu iz cross
  have b := bound _ ind
  rw [card_union_of_disjoint (disjoint_union_left.mp dz).2] at b
  exact ⟨ind, by omega⟩

/-- Zero-deficit elimination (`|U| = m`): ONLY needs 5-vertex segments (never 3-vertex segments!). -/
lemma deficit_elim_d0 {V : Type} {R : SimpleGraph V} {A U Q : Finset V} {m : ℕ} {z : V}
    (no : ¬ (cycleGraph 7 ⊑ R)) (bound : AlphaBound R m)
    (hu : IsIndep R U) (hq : IsIndep R Q) (size : U.card = m)
    (dq : Disjoint (A ∪ U) Q) (hz : z ∉ A ∪ U)
    (long : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 5 u v)
    (deg : 2 ≤ (Q.filter (R.Adj z)).card) : False := by
  have pair : DeficitPair R Q U z z :=
    deficit_matching (d := 0) bound hu hq (disjoint_union_left.mp dq).2 (by omega) (by omega)
  have hzU : z ∉ U := fun h => hz (mem_union_right _ h)
  have attach : ∃ u ∈ U, R.Adj u z := by
    by_contra! miss
    have ind : IsIndep R (insert z U) := by
      intro a ha b hb e
      rcases mem_insert.mp ha with rfl | au <;> rcases mem_insert.mp hb with rfl | bu
      · exact e.ne rfl
      · exact miss b bu e.symm
      · exact miss a au e
      · exact hu a au b bu e
    have hb := bound _ ind
    rw [card_insert_of_notMem hzU] at hb; omega
  obtain ⟨u, hu', e⟩ := attach
  have nq := Finset.disjoint_left.mp dq.symm
  have close {q v : V} (a : DeficitAttachment R Q U z q v) (vu : v ≠ u) : False :=
    no (cycle7_of_ext2 (long v a.memU u hu' vu) hz (nq a.memQ) e a.yq a.qu)
  obtain ⟨q, v, r, w, a, b, _, vw⟩ := pair
  by_cases vu : v = u
  · exact close b (fun h => vw (vu.trans h.symm))
  exact close a vu

/-! ### Tight boundary conflict (`|Q| = 4, |Y| = 5`, `|U| = m`) -/

private lemma double_insertion_cycle3 {V : Type} {G : SimpleGraph V} {Q Y S : Finset V}
    (ds : Disjoint Q Y) (cl : IsCliqueSet G Q) (sub : S ⊆ Q) (ns : S.card = 3) (ny : 3 ≤ Y.card)
    (cross : ∀ y ∈ Y, ∀ z ∈ S, G.Adj y z)
    {w u v : V} (hw : w ∈ Q \ S) (hu : u ∈ Y) (hv : v ∈ Y) (uv : G.Adj u v) :
    cycleGraph 7 ⊑ G := by
  obtain ⟨wq, ws⟩ := mem_sdiff.mp hw
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨h, hh, hhu, hhv⟩ := pickTwo ny u v
  have wh : w ≠ h := apart ds wq hh
  have sep : Disjoint S {w, h} := by
    rw [Finset.disjoint_right]
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ws
    · exact fun t => Finset.disjoint_left.mp ds (sub t) hh
  have adj : ∀ z ∈ S, ∀ y ∈ ({w, h} : Finset V), G.Adj z y := by
    intro z hz y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact cl z (sub hz) y wq (fun e => ws (e ▸ hz))
    · exact (cross y hh z hz).symm
  have hcard2 : ({w, h} : Finset V).card = 2 := by
    rw [card_insert_of_notMem (by simp [wh]), card_singleton]
  have path := alternate_same (m := 2) (by omega) sep (by omega) (by omega) adj ha hb ab
  have fresh (z : V) (hz : z ∈ Y) (zh : z ≠ h) : z ∉ S ∪ ({w, h} : Finset V) := by
    have zq := Finset.disjoint_right.mp ds hz
    intro hm
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with hS | rfl | rfl
    · exact zq (sub hS)
    · exact zq wq
    · exact zh rfl
  have p1 := path.prepend (fresh v hv hhv.symm) (cross v hv a ha)
  have p2 := p1.prepend (fun t => (mem_insert.mp t).elim uv.ne (fresh u hu hhu.symm)) uv
  exact p2.close (by omega) (cross u hu b hb).symm

/-- Tight case conflict for `(6, 4)` at `|Y| = 5, |U| = m`: `∀ y ∈ Y, deg_G(y, Q) ≥ 3` forces an
`R`-clique of size 6 in `Q ∪ Y`, whose common `R`-neighbor in `U` creates an `R`-`K_7`. -/
lemma tight_clique_conflict {V : Type} {R G : SimpleGraph V} {Q Y A U : Finset V}
    (ds : Disjoint Q Y) (nq : Q.card = 4) (ny : Y.card = 5)
    (cl : IsCliqueSet G Q) (noG : ¬ (cycleGraph 7 ⊑ G)) (noR : ¬ (cycleGraph 7 ⊑ R))
    (deg : ∀ x ∈ Y, 3 ≤ (Q.filter (G.Adj x)).card)
    (cover : ∀ x ∈ Q ∪ Y, ∀ z ∈ Q ∪ Y, x ≠ z → R.Adj x z ∨ G.Adj x z)
    (sep : Disjoint (A ∪ U) (Q ∪ Y))
    (ind : IsIndep R U) (maxU : AlphaBound R U.card)
    (path : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (A ∪ U) 5 u v) : False := by
  obtain ⟨S, sub, ns, same⟩ := clique4_common_nbhd noG cl nq ds (by omega) deg
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Q \ S).card by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨wq, ws⟩ := mem_sdiff.mp hw
  have wy : w ∉ Y := Finset.disjoint_left.mp ds wq
  have cross : ∀ y ∈ Y, ∀ z ∈ S, G.Adj y z := fun y hy z hz =>
    (mem_filter.mp (same y hy ▸ hz)).2
  have miss : ∀ y ∈ Y, ¬ G.Adj y w := fun y hy yw =>
    ws (same y hy ▸ mem_filter.mpr ⟨wq, yw⟩)
  let K := insert w Y
  have incl : K ⊆ Q ∪ Y := insert_subset (mem_union_left _ wq) subset_union_right
  have nk : K.card = 6 := by rw [card_insert_of_notMem wy]; omega
  have redK : IsCliqueSet R K := by
    intro x hx z hz xz
    refine (cover x (incl hx) z (incl hz) xz).resolve_right fun e => ?_
    rcases mem_insert.mp hx with rfl | hxy <;> rcases mem_insert.mp hz with rfl | hzy
    · exact xz rfl
    · exact miss z hzy e.symm
    · exact miss x hxy e
    · exact noG (double_insertion_cycle3 ds cl sub ns (by omega) cross hw hxy hzy e)
  have sepK : Disjoint (A ∪ U) K := sep.mono_right incl
  have attached (x) (hx : x ∈ K) : ∃ u ∈ U, R.Adj x u := by
    have xU : x ∉ U := fun h => Finset.disjoint_right.mp sepK hx (mem_union_right _ h)
    by_contra! hmiss
    have hle : (insert x U).card ≤ U.card := maxU _ fun a ha b hb e => by
      rcases mem_insert.mp ha with rfl | au <;> rcases mem_insert.mp hb with rfl | bu
      · exact e.ne rfl
      · exact hmiss b bu e
      · exact hmiss a au e.symm
      · exact ind a au b bu e
    rw [card_insert_of_notMem xU] at hle; omega
  have agree {x z u v : V} (hx : x ∈ K) (hz : z ∈ K) (ne : x ≠ z)
      (hu : u ∈ U) (hv : v ∈ U) (xu : R.Adj x u) (zv : R.Adj z v) : u = v := by
    by_contra uv
    have px := (path u hu v hv uv).prepend (Finset.disjoint_right.mp sepK hx) xu
    have pz := px.prepend
      (fun h => (mem_insert.mp h).elim ne.symm (Finset.disjoint_right.mp sepK hz))
      (redK z hz x hx ne.symm)
    exact noR (pz.close (by omega) zv.symm)
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  obtain ⟨u, hu, au⟩ := attached a ha
  have all (x) (hx : x ∈ K) : R.Adj x u := by
    by_cases xa : x = a
    · exact xa ▸ au
    obtain ⟨v, hv, xv⟩ := attached x hx
    exact (agree hx ha xa hv hu xv au) ▸ xv
  have fresh : u ∉ K := Finset.disjoint_left.mp sepK (mem_union_right _ hu)
  have big : (insert u K).card ≤ 6 := by
    apply C11Stability.clique_bound (k := 3) (by omega) noR
    intro x hx z hz ne
    rcases mem_insert.mp hx with rfl | xk <;> rcases mem_insert.mp hz with rfl | zk
    · exact (ne rfl).elim
    · exact (all z zk).symm
    · exact all x xk
    · exact redK x xk z zk ne
  rw [card_insert_of_notMem fresh, nk] at big
  omega

/-! ## Section 5: Case Eliminators -/

/-- Universal `(6, 5)`: `s ∈ P` has no `B`-neighbor in `Q`. -/
private lemma elim_univ_65_oriented {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 5) {s : V} (hs : s ∈ P)
    (hstar : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s)
    (none : ∀ q ∈ Q, ¬ B.Adj s q)
    (hdom : 7 ≤ (J.filter (fun x => ((P.erase s).filter (B.Adj x)).card = 0)).card) : False := by
  have hm : m = 11 := by have := f.size; omega
  have hJ : J.card = 14 := by have := f.total; omega
  let A := P.erase s
  have aSub : A ⊆ P := erase_subset s P
  have na : A.card = 5 := by rw [card_erase_of_mem hs]; omega
  have full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q := fun a ha q hq =>
    (f.cross (aSub ha) hq).resolve_right fun e =>
      (hstar a (aSub ha) q hq e).elim (mem_erase.mp ha).1 (apart f.pq hs hq).symm
  obtain ⟨sL, liveAQ⟩ := Live.complete (by omega : 0 < A.card) (by omega : 0 < Q.card) full
  let X := heavy B A J
  let Y := heavy B Q J
  have xJ : X ⊆ J := heavy_sub B A J
  have yJ : Y ⊆ J := heavy_sub B Q J
  have ⟨indQX, hXle⟩ := f.blue_heavy_indep_and_bound aSub (by omega) (by omega) liveAQ
  change X.card ≤ P.card at hXle
  have indAY : IsIndep B (A ∪ Y) :=
    star_extension f.c.noB (f.pq.mono_left aSub).symm f.qj (f.pj.mono_left aSub)
      (by omega) (by omega) (f.ip.mono aSub) liveAQ.flip
  have hYle : Y.card ≤ 6 := by
    have hb := f.c.maxB _ indAY
    rw [card_union_of_disjoint ((f.pj.mono_left aSub).mono_right yJ)] at hb; omega
  have dXY : Disjoint X Y :=
    (liveAQ.separate f.c.noB (f.pq.mono_left aSub) (f.pj.mono_left aSub) f.qj
      (by omega) (by omega)).symm
  have hfm := f.move hs hstar none
  have hG_A : ∀ x ∈ J, (A.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    (card_le_card (filter_subset_filter _ aSub)).trans
      (clique6_ext_deg_le_1 f.c.noG f.cp np (Finset.disjoint_right.mp f.pj hx))
  have hG_Q : ∀ x ∈ J, (Q.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    (card_le_card (filter_subset_filter _ (subset_insert s Q))).trans
      (clique6_ext_deg_le_1 f.c.noG hfm.cp
        (by rw [card_insert_of_notMem (Finset.disjoint_left.mp f.pq hs)]; omega)
        (Finset.disjoint_right.mp hfm.pj hx))
  let U := J \ X
  let W := J \ Y
  let DA := J.filter (fun x => (A.filter (B.Adj x)).card = 0)
  let DQ := J.filter (fun x => (Q.filter (B.Adj x)).card = 0)
  change 7 ≤ DA.card at hdom
  have daU : DA ⊆ U := by
    intro x hx; obtain ⟨hxJ, h0⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxJ, fun hbad => by have := (mem_filter.mp hbad).2; omega⟩
  have dqW : DQ ⊆ W := by
    intro x hx; obtain ⟨hxJ, h0⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxJ, fun hbad => by have := (mem_filter.mp hbad).2; omega⟩
  have xDQ : X ⊆ DQ := by
    intro x hx; refine mem_filter.mpr ⟨xJ hx, ?_⟩
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq e
    exact indQX x (mem_union_right _ hx) q (mem_union_left _ hq) e
  have degU : ∀ x ∈ U, 3 ≤ (A.filter (R.Adj x)).card := by
    intro x hx; obtain ⟨hxJ, hxX⟩ := mem_sdiff.mp hx
    have hB : (A.filter (B.Adj x)).card ≤ 1 := by
      by_contra! h; exact hxX (mem_filter.mpr ⟨hxJ, h⟩)
    have hcnt := f.c.count (Finset.disjoint_right.mp (f.pj.mono_left aSub) hxJ)
    have := hG_A x hxJ; omega
  have degDA : ∀ h ∈ DA, 4 ≤ (A.filter (R.Adj h)).card := by
    intro h hh; obtain ⟨hhJ, h0⟩ := mem_filter.mp hh
    have hcnt := f.c.count (Finset.disjoint_right.mp (f.pj.mono_left aSub) hhJ)
    have := hG_A h hhJ; omega
  obtain ⟨_, seg5U, indU⟩ := paths_of_card5_helpers f.c.noR
    ((f.pj.mono_left aSub).mono_right sdiff_subset) na daU (by omega) degDA degU
  have hUcard : U.card + X.card = 14 := by rw [card_sdiff_add_card_eq_card xJ, hJ]
  have hWcard : W.card + Y.card = 14 := by rw [card_sdiff_add_card_eq_card yJ, hJ]
  by_cases hDQ : DQ.card ≤ 3
  · have hXle3 : X.card ≤ 3 := (card_le_card xDQ).trans hDQ
    have hUle11 : U.card ≤ 11 := by rw [← hm]; exact f.c.maxR _ indU
    have hX3 : X.card = 3 := by omega
    have hU11 : U.card = m := by omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < X.card)
    have hzR : 2 ≤ (Q.filter (R.Adj z)).card := by
      have hcnt := f.c.count (Finset.disjoint_right.mp f.qj (xJ hz))
      have hB0 : (Q.filter (B.Adj z)).card = 0 := (mem_filter.mp (xDQ hz)).2
      have := hG_Q z (xJ hz); omega
    have dq : Disjoint (A ∪ U) Q := disjoint_union_left.mpr
      ⟨f.pq.mono_left aSub, f.qj.symm.mono_left sdiff_subset⟩
    have hzAU : z ∉ A ∪ U := by
      intro h; rcases mem_union.mp h with hA | hU
      · exact Finset.disjoint_left.mp (f.pj.mono_left aSub) hA (xJ hz)
      · exact (mem_sdiff.mp hU).2 hz
    exact deficit_elim_d0 f.c.noR f.c.maxR indU f.redQ hU11 dq hzAU seg5U hzR
  · push Not at hDQ
    have degW : ∀ x ∈ W, 3 ≤ (Q.filter (R.Adj x)).card := by
      intro x hx; obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hx
      have hB : (Q.filter (B.Adj x)).card ≤ 1 := by
        by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
      have hcnt := f.c.count (Finset.disjoint_right.mp f.qj hxJ)
      have := hG_Q x hxJ; omega
    have degDQ : ∀ h ∈ DQ, 4 ≤ (Q.filter (R.Adj h)).card := by
      intro h hh; obtain ⟨hhJ, h0⟩ := mem_filter.mp hh
      have hcnt := f.c.count (Finset.disjoint_right.mp f.qj hhJ)
      have := hG_Q h hhJ; omega
    obtain ⟨_, seg5W, indW⟩ := paths_of_card5_helpers f.c.noR
      (f.qj.mono_right sdiff_subset) nq dqW (by omega) degDQ degW
    have hUW : 0 < (U ∩ W).card := by
      have := inter_card_ge (show U ⊆ J from sdiff_subset) (show W ⊆ J from sdiff_subset)
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hUW
    obtain ⟨hwU, hwW⟩ := mem_inter.mp hw
    have indUW := join_indep f.c.noR (f.pq.mono_left aSub) (f.pj.mono_left aSub) f.qj
      sdiff_subset sdiff_subset indU indW hwU hwW (fun y hy wy => seg5W w hwW y hy wy)
      (by omega) (fun x hx => by have := degU x hx; omega)
    have hJsub : J ⊆ U ∪ W := by
      intro x hx
      by_cases hxX : x ∈ X
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp dXY hxX⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxX⟩)
    have hle := (card_le_card hJsub).trans (f.c.maxR _ indUW)
    omega

private lemma elim_univ_65 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 5) {s : V} (hs : s ∈ P)
    (hstar : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s)
    (none : ∀ q ∈ Q, ¬ B.Adj s q) : False := by
  have hm : m = 11 := by have := f.size; omega
  have hJ : J.card = 14 := by have := f.total; omega
  let A := P.erase s
  have aSub : A ⊆ P := erase_subset s P
  have na : A.card = 5 := by rw [card_erase_of_mem hs]; omega
  have full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q := fun a ha q hq =>
    (f.cross (aSub ha) hq).resolve_right fun e =>
      (hstar a (aSub ha) q hq e).elim (mem_erase.mp ha).1 (apart f.pq hs hq).symm
  have hcov : J ⊆ J.filter (fun x => (A.filter (B.Adj x)).card = 0) ∪
      J.filter (fun x => (Q.filter (B.Adj x)).card = 0) := by
    intro x hx
    rcases zero_or_touch B A x with h0 | tA
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h0⟩)
    rcases zero_or_touch B Q x with h0 | tQ
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h0⟩)
    exact (C11Stability.Exterior.not_both (k := 3) (by omega) f.c.noB
      (f.pq.mono_left aSub) (by omega) (by omega) (f.ip.mono aSub) f.iq full tA tQ).elim
  have hle := (card_le_card hcov).trans (card_union_le _ _)
  by_cases hdom : 7 ≤ (J.filter (fun x => (A.filter (B.Adj x)).card = 0)).card
  · exact elim_univ_65_oriented f np nq hs hstar none hdom
  · have hfm := f.move hs hstar none
    have hP' : (insert s Q).card = 6 := by
      rw [card_insert_of_notMem (Finset.disjoint_left.mp f.pq hs)]; omega
    have hstar' : ∀ p ∈ insert s Q, ∀ q ∈ P.erase s, G.Adj p q → p = s ∨ q = s := by
      intro p hp q hq e
      rcases mem_insert.mp hp with rfl | hpQ
      · exact Or.inl rfl
      · obtain ⟨qs, qP⟩ := mem_erase.mp hq
        exact (hstar q qP p hpQ e.symm).elim (fun h => (qs h).elim)
          (fun h => (apart f.pq hs hpQ h.symm).elim)
    have none' : ∀ q ∈ P.erase s, ¬ B.Adj s q := fun q hq e =>
      f.ip s hs q (mem_of_mem_erase hq) e
    have heq : (insert s Q).erase s = Q := erase_insert (Finset.disjoint_left.mp f.pq hs)
    exact elim_univ_65_oriented hfm hP' na (mem_insert_self s Q) hstar' none'
      (by rw [heq]; omega)

/-- Universal `(6, 4)`: `s ∈ P` has no `B`-neighbor in `Q`. -/
private lemma elim_univ_64 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 4) {s : V} (hs : s ∈ P)
    (hstar : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q → p = s ∨ q = s)
    (none : ∀ q ∈ Q, ¬ B.Adj s q) : False := by
  have hm : m = 10 := by have := f.size; omega
  have hJ : J.card = 15 := by have := f.total; omega
  let A := P.erase s
  have aSub : A ⊆ P := erase_subset s P
  have na : A.card = 5 := by rw [card_erase_of_mem hs]; omega
  have full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q := fun a ha q hq =>
    (f.cross (aSub ha) hq).resolve_right fun e =>
      (hstar a (aSub ha) q hq e).elim (mem_erase.mp ha).1 (apart f.pq hs hq).symm
  obtain ⟨sL, liveAQ⟩ := Live.complete (by omega : 0 < A.card) (by omega : 0 < Q.card) full
  let Q' := insert s Q
  have nQ' : Q'.card = 5 := by rw [card_insert_of_notMem (Finset.disjoint_left.mp f.pq hs)]; omega
  have clQ' : IsCliqueSet G Q' := (f.move hs hstar none).cp
  have dQ'J : Disjoint Q' J := (f.move hs hstar none).pj
  have hG_A : ∀ x ∈ J, (A.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    (card_le_card (filter_subset_filter _ aSub)).trans
      (clique6_ext_deg_le_1 f.c.noG f.cp np (Finset.disjoint_right.mp f.pj hx))
  have hG_disj : ∀ x ∈ J, (A.filter (G.Adj x)).card = 0 ∨ (Q.filter (G.Adj x)).card = 0 := by
    intro x hx
    rcases zero_or_touch G A x with h0 | ⟨a, haA, xa⟩
    · exact Or.inl h0
    rcases zero_or_touch G Q x with h0 | ⟨q, hqQ, xq⟩
    · exact Or.inr h0
    exfalso
    obtain ⟨aNe, aP⟩ := mem_erase.mp haA
    obtain ⟨q1, hq1, hq1ne⟩ := pickOne (by omega : 2 ≤ Q.card) q
    have sq1 : G.Adj s q1 := (f.cross hs hq1).resolve_left (none q1 hq1)
    have p1 := clique_segment (n := 4) (by omega) (by omega : 4 ≤ P.card) f.cp aP hs aNe
    have p2 := clique_segment (n := 2) (by omega) (by omega : 2 ≤ Q.card) f.cq hq1 hqQ hq1ne
    have out : x ∉ P ∪ Q := by
      simp [Finset.disjoint_right.mp f.pj hx, Finset.disjoint_right.mp f.qj hx]
    exact f.c.noG (((p1.append p2 f.pq sq1).prepend out xa).close (by omega) xq.symm)
  let Y := heavy B A J
  have yJ : Y ⊆ J := heavy_sub B A J
  have ⟨indQY, hYle⟩ := f.blue_heavy_indep_and_bound aSub (by omega) (by omega) liveAQ
  change Y.card ≤ P.card at hYle
  let U := J \ Y
  have hUcard : U.card + Y.card = 15 := by rw [card_sdiff_add_card_eq_card yJ, hJ]
  let DA := U.filter (fun x => (A.filter (B.Adj x)).card = 0 ∨ (A.filter (G.Adj x)).card = 0)
  have daU : DA ⊆ U := filter_subset _ _
  have hQ_ge3 : (J.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card ≤ 1 := by
    have hsub : J.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card) ⊆
        J.filter (fun z => 3 ≤ (Q'.filter (G.Adj z)).card) := by
      intro z hz; obtain ⟨hzJ, h3⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzJ, h3.trans (card_le_card (filter_subset_filter _ (subset_insert s Q)))⟩
    exact (card_le_card hsub).trans (clique5_few_ge3 f.c.noG clQ' nQ' dQ'J)
  by_cases hDA : 4 ≤ DA.card
  · have degU : ∀ x ∈ U, 3 ≤ (A.filter (R.Adj x)).card := by
      intro x hx; obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hx
      have hB : (A.filter (B.Adj x)).card ≤ 1 := by
        by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
      have hcnt := f.c.count (Finset.disjoint_right.mp (f.pj.mono_left aSub) hxJ)
      have := hG_A x hxJ; omega
    have degDA : ∀ h ∈ DA, 4 ≤ (A.filter (R.Adj h)).card := by
      intro h hh; obtain ⟨hhU, hor⟩ := mem_filter.mp hh
      obtain ⟨hhJ, hhY⟩ := mem_sdiff.mp hhU
      have hB : (A.filter (B.Adj h)).card ≤ 1 := by
        by_contra! h'; exact hhY (mem_filter.mpr ⟨hhJ, h'⟩)
      have hcnt := f.c.count (Finset.disjoint_right.mp (f.pj.mono_left aSub) hhJ)
      have := hG_A h hhJ
      rcases hor with h0 | h0 <;> omega
    obtain ⟨seg3U, seg5U, indU⟩ := paths_of_card5_helpers f.c.noR
      ((f.pj.mono_left aSub).mono_right sdiff_subset) na daU hDA degDA degU
    have hUle10 : U.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indU
    have dq : Disjoint (A ∪ U) Q := disjoint_union_left.mpr
      ⟨f.pq.mono_left aSub, f.qj.symm.mono_left sdiff_subset⟩
    by_cases hY6 : Y.card = 6
    · have hU9 : U.card = 9 := by omega
      obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
        stability_rows f.c (f.qj.mono_right yJ) f.cq indQY (by omega) (by omega)
      have dZ : Disjoint (A ∪ U) Z := disjoint_union_left.mpr
        ⟨(f.pj.mono_left aSub).mono_right (zy.trans yJ), sdiff_disjoint.mono_right zy⟩
      have hle := (deficit_elim (d := 1) f.c.noR f.c.maxR indU f.redQ (by change U.card + 1 = m; omega)
        dq dZ (f.qj.mono_right (zy.trans yJ)) seg5U seg3U
        (fun z hz => by have := hZdeg z hz; omega)).2
      omega
    · have hY5 : Y.card = 5 := by omega
      have hU10 : U.card = m := by omega
      have hfewY : (Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ yJ)).trans hQ_ge3
      have hgoodY : 0 < (Y \ Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card := by
        have := card_sdiff_add_card_eq_card (filter_subset (fun z => 3 ≤ (Q.filter (G.Adj z)).card) Y)
        omega
      obtain ⟨z, hz⟩ := card_pos.mp hgoodY
      obtain ⟨hzY, hzNot⟩ := mem_sdiff.mp hz
      have hzG : (Q.filter (G.Adj z)).card ≤ 2 := by
        by_contra! h; exact hzNot (mem_filter.mpr ⟨hzY, h⟩)
      have hzR : 2 ≤ (Q.filter (R.Adj z)).card := by
        have := f.c.count_two (f.qj.mono_right yJ) indQY hzY; omega
      have hzAU : z ∉ A ∪ U := by
        intro h; rcases mem_union.mp h with hA | hU
        · exact Finset.disjoint_left.mp (f.pj.mono_left aSub) hA (yJ hzY)
        · exact (mem_sdiff.mp hU).2 hzY
      exact deficit_elim_d0 f.c.noR f.c.maxR indU f.redQ hU10 dq hzAU seg5U hzR
  · push Not at hDA
    let UQ := U \ DA
    have hUQcard : 6 ≤ UQ.card := by
      have := card_sdiff_add_card_eq_card daU
      change UQ.card + DA.card = U.card at this; omega
    have hUQ_comp : ∀ z ∈ UQ, ∀ q ∈ Q, R.Adj z q := by
      intro z hz q hq
      obtain ⟨hzU, hzDA⟩ := mem_sdiff.mp hz
      obtain ⟨hzJ, _⟩ := mem_sdiff.mp hzU
      have hBA : (A.filter (B.Adj z)).card ≠ 0 := fun h0 =>
        hzDA (mem_filter.mpr ⟨hzU, Or.inl h0⟩)
      have hGA : (A.filter (G.Adj z)).card ≠ 0 := fun h0 =>
        hzDA (mem_filter.mpr ⟨hzU, Or.inr h0⟩)
      have hBQ0 : (Q.filter (B.Adj z)).card = 0 := by
        rcases zero_or_touch B Q z with h0 | tQ
        · exact h0
        rcases zero_or_touch B A z with h0 | tA
        · exact (hBA h0).elim
        exact (C11Stability.Exterior.not_both (k := 3) (by omega) f.c.noB
          (f.pq.mono_left aSub) (by omega) (by omega) (f.ip.mono aSub) f.iq full tA tQ).elim
      have hGQ0 : (Q.filter (G.Adj z)).card = 0 := (hG_disj z hzJ).resolve_left hGA
      refine f.c.red (apart f.qj.symm hzJ hq) ?_ ?_
      · intro e; exact Finset.notMem_empty q (card_eq_zero.mp hBQ0 ▸ mem_filter.mpr ⟨hq, e⟩)
      · intro e; exact Finset.notMem_empty q (card_eq_zero.mp hGQ0 ▸ mem_filter.mpr ⟨hq, e⟩)
    let VQ := J.filter (fun z => 2 ≤ (Q.filter (R.Adj z)).card)
    have uqVQ : UQ ⊆ VQ := by
      intro z hz
      have hzJ : z ∈ J := sdiff_subset (sdiff_subset hz)
      refine mem_filter.mpr ⟨hzJ, ?_⟩
      have hQeq : Q.filter (R.Adj z) = Q := by
        ext q; simp only [mem_filter, and_iff_left_iff_imp]; exact hUQ_comp z hz q
      rw [hQeq]; omega
    have indVQ : IsIndep R VQ := by
      intro u hu v hv e
      let H := (UQ.erase u).erase v
      have hH : 4 ≤ H.card := by
        have h1 := pred_card_le_card_erase (s := UQ) (a := u)
        have h2 := pred_card_le_card_erase (s := UQ.erase u) (a := v)
        change 4 ≤ ((UQ.erase u).erase v).card; omega
      obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
      have hh1v : h1 ≠ v := (mem_erase.mp hh1).1
      have hh1u : h1 ≠ u := (mem_erase.mp (mem_erase.mp hh1).2).1
      have hh1UQ : h1 ∈ UQ := (mem_erase.mp (mem_erase.mp hh1).2).2
      have hh2v : h2 ≠ v := (mem_erase.mp hh2).1
      have hh2u : h2 ≠ u := (mem_erase.mp (mem_erase.mp hh2).2).1
      have hh2UQ : h2 ∈ UQ := (mem_erase.mp (mem_erase.mp hh2).2).2
      obtain ⟨q1, hq1, q3, hq3, h13⟩ := exists_two_distinct
        (le_trans (by omega : 1 ≤ 2) (mem_filter.mp hu).2) (mem_filter.mp hv).2
      obtain ⟨q2, hq2Q, h21, h23⟩ := pickTwo (by omega : 3 ≤ Q.card) q1 q3
      exact f.c.noR (c7_of_two_helpers (f.qj.mono_right (filter_subset _ _))
        hu hv (uqVQ hh1UQ) (uqVQ hh2UQ) e.ne hh1u.symm hh2u.symm hh1v.symm hh2v.symm h12
        (mem_filter.mp hq1).1 hq2Q (mem_filter.mp hq3).1 h21.symm h23 h13
        (mem_filter.mp hq1).2 (hUQ_comp h1 hh1UQ q1 (mem_filter.mp hq1).1).symm
        (hUQ_comp h1 hh1UQ q2 hq2Q) (hUQ_comp h2 hh2UQ q2 hq2Q).symm
        (hUQ_comp h2 hh2UQ q3 (mem_filter.mp hq3).1) (mem_filter.mp hq3).2.symm e.symm)
    have hVQle : VQ.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indVQ
    have hsub : J \ VQ ⊆ DA ∪ (Y \ VQ) := by
      intro z hz; obtain ⟨hzJ, hzVQ⟩ := mem_sdiff.mp hz
      by_cases hzY : z ∈ Y
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzY, hzVQ⟩)
      · have hzU : z ∈ U := mem_sdiff.mpr ⟨hzJ, hzY⟩
        by_cases hzDA : z ∈ DA
        · exact mem_union_left _ hzDA
        · exact (hzVQ (uqVQ (mem_sdiff.mpr ⟨hzU, hzDA⟩))).elim
    have hYV : 2 ≤ (Y \ VQ).card := by
      have h1 := card_sdiff_add_card_eq_card (show VQ ⊆ J from filter_subset _ _)
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hYVsub : Y \ VQ ⊆ J.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card) := by
      intro z hz; obtain ⟨hzY, hzVQ⟩ := mem_sdiff.mp hz
      have hzR : (Q.filter (R.Adj z)).card ≤ 1 := by
        by_contra! h; exact hzVQ (mem_filter.mpr ⟨yJ hzY, h⟩)
      have := f.c.count_two (f.qj.mono_right yJ) indQY hzY
      exact mem_filter.mpr ⟨yJ hzY, by omega⟩
    have := (card_le_card hYVsub).trans hQ_ge3
    omega

/-- Live `(6, 6)`. -/
private lemma elim_live_66 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 6) {s : V} (l : Live B P Q s) : False := by
  have hm : m = 12 := by have := f.size; omega
  have hJ : J.card = 13 := by have := f.total; omega
  let X := heavy B P J
  let Y := heavy B Q J
  have xJ : X ⊆ J := heavy_sub B P J
  have yJ : Y ⊆ J := heavy_sub B Q J
  have ⟨_, hXle⟩ := f.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l
  have ⟨_, hYle⟩ := f.flip.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l.flip
  change X.card ≤ P.card at hXle
  change Y.card ≤ Q.card at hYle
  have dXY : Disjoint X Y := (l.separate f.c.noB f.pq f.pj f.qj (by omega) (by omega)).symm
  let U := J \ X
  let W := J \ Y
  have hUcard : U.card + X.card = 13 := by rw [card_sdiff_add_card_eq_card xJ, hJ]
  have hWcard : W.card + Y.card = 13 := by rw [card_sdiff_add_card_eq_card yJ, hJ]
  have degU : ∀ x ∈ U, 4 ≤ (P.filter (R.Adj x)).card := by
    intro x hx; obtain ⟨hxJ, hxX⟩ := mem_sdiff.mp hx
    have hB : (P.filter (B.Adj x)).card ≤ 1 := by
      by_contra! h; exact hxX (mem_filter.mpr ⟨hxJ, h⟩)
    have hG := clique6_ext_deg_le_1 f.c.noG f.cp np (Finset.disjoint_right.mp f.pj hxJ)
    have := f.c.count (Finset.disjoint_right.mp f.pj hxJ); omega
  have degW : ∀ x ∈ W, 4 ≤ (Q.filter (R.Adj x)).card := by
    intro x hx; obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hx
    have hB : (Q.filter (B.Adj x)).card ≤ 1 := by
      by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
    have hG := clique6_ext_deg_le_1 f.c.noG f.cq nq (Finset.disjoint_right.mp f.qj hxJ)
    have := f.c.count (Finset.disjoint_right.mp f.qj hxJ); omega
  obtain ⟨_, _, indU⟩ := paths_of_card6 f.c.noR (f.pj.mono_right sdiff_subset) np (show 6 ≤ U.card by omega) degU
  obtain ⟨_, seg5W, indW⟩ := paths_of_card6 f.c.noR (f.qj.mono_right sdiff_subset) nq (show 6 ≤ W.card by omega) degW
  have hUW : 0 < (U ∩ W).card := by
    have := inter_card_ge (show U ⊆ J from sdiff_subset) (show W ⊆ J from sdiff_subset)
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hUW
  obtain ⟨hwU, hwW⟩ := mem_inter.mp hw
  have indUW := join_indep f.c.noR f.pq f.pj f.qj sdiff_subset sdiff_subset indU indW hwU hwW
    (fun y hy wy => seg5W w hwW y hy wy) (by omega) (fun x hx => by have := degU x hx; omega)
  have hJsub : J ⊆ U ∪ W := by
    intro x hx
    by_cases hxX : x ∈ X
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp dXY hxX⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxX⟩)
  have hle := (card_le_card hJsub).trans (f.c.maxR _ indUW)
  omega

/-- Live `(6, 5)`. -/
private lemma elim_live_65 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 5) {s : V} (l : Live B P Q s) : False := by
  have hm : m = 11 := by have := f.size; omega
  have hJ : J.card = 14 := by have := f.total; omega
  let X := heavy B P J
  let Y := heavy B Q J
  have xJ : X ⊆ J := heavy_sub B P J
  have yJ : Y ⊆ J := heavy_sub B Q J
  have ⟨indQX, hXle⟩ := f.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l
  have ⟨_, hYle⟩ := f.flip.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l.flip
  change X.card ≤ P.card at hXle
  change Y.card ≤ Q.card at hYle
  have dXY : Disjoint X Y := (l.separate f.c.noB f.pq f.pj f.qj (by omega) (by omega)).symm
  let U := J \ X
  have hUcard : U.card + X.card = 14 := by rw [card_sdiff_add_card_eq_card xJ, hJ]
  have degU : ∀ x ∈ U, 4 ≤ (P.filter (R.Adj x)).card := by
    intro x hx; obtain ⟨hxJ, hxX⟩ := mem_sdiff.mp hx
    have hB : (P.filter (B.Adj x)).card ≤ 1 := by
      by_contra! h; exact hxX (mem_filter.mpr ⟨hxJ, h⟩)
    have hG := clique6_ext_deg_le_1 f.c.noG f.cp np (Finset.disjoint_right.mp f.pj hxJ)
    have := f.c.count (Finset.disjoint_right.mp f.pj hxJ); omega
  obtain ⟨seg3U, seg5U, indU⟩ :=
    paths_of_card6 f.c.noR (f.pj.mono_right sdiff_subset) np (show 6 ≤ U.card by omega) degU
  have hUle11 : U.card ≤ 11 := by rw [← hm]; exact f.c.maxR _ indU
  have dq : Disjoint (P ∪ U) Q :=
    disjoint_union_left.mpr ⟨f.pq, f.qj.symm.mono_left sdiff_subset⟩
  by_cases hX4 : X.card ≤ 4
  · let d := 11 - U.card
    have hZfew := clique5_few_ge3 f.c.noG f.cq nq (f.qj.mono_right xJ)
    let Z := X \ X.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)
    have zy : Z ⊆ X := sdiff_subset
    have hZcard : X.card ≤ Z.card + 1 := by
      have := card_sdiff_add_card_eq_card (filter_subset (fun z => 3 ≤ (Q.filter (G.Adj z)).card) X)
      change Z.card + (X.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card = X.card at this
      omega
    have dZ : Disjoint (P ∪ U) Z := disjoint_union_left.mpr
      ⟨f.pj.mono_right (zy.trans xJ), sdiff_disjoint.mono_right zy⟩
    have hle := (deficit_elim (d := d) f.c.noR f.c.maxR indU f.redQ (by change U.card + (11 - U.card) = m; omega)
      dq dZ (f.qj.mono_right (zy.trans xJ)) seg5U seg3U fun z hz => by
        obtain ⟨hzX, hzN⟩ := mem_sdiff.mp hz
        have hG : (Q.filter (G.Adj z)).card ≤ 2 := by
          by_contra! h; exact hzN (mem_filter.mpr ⟨hzX, h⟩)
        have := f.c.count_two (f.qj.mono_right xJ) indQX hzX
        change (11 - U.card) + 2 ≤ (Q.filter (R.Adj z)).card
        omega).2
    change Z.card ≤ 11 - U.card at hle
    omega
  by_cases hX5 : X.card = 5
  · obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
      stability_rows f.c (f.qj.mono_right xJ) f.cq indQX (by omega) (by omega)
    have dZ : Disjoint (P ∪ U) Z := disjoint_union_left.mpr
      ⟨f.pj.mono_right (zy.trans xJ), sdiff_disjoint.mono_right zy⟩
    have hle := (deficit_elim (d := 2) f.c.noR f.c.maxR indU f.redQ (by change U.card + 2 = m; omega)
      dq dZ (f.qj.mono_right (zy.trans xJ)) seg5U seg3U
      (fun z hz => by have := hZdeg z hz; omega)).2
    omega
  -- Now |X| = 6, |U| = 8.
  have hX6 : X.card = 6 := by omega
  have hU8 : U.card = 8 := by omega
  let W0 := J \ Y
  have hW0card : W0.card + Y.card = 14 := by rw [card_sdiff_add_card_eq_card yJ, hJ]
  have xW0 : X ⊆ W0 := fun x hx => mem_sdiff.mpr ⟨xJ hx, Finset.disjoint_left.mp dXY hx⟩
  by_cases hhigh : ∃ x0 ∈ W0, 3 ≤ (Q.filter (G.Adj x0)).card
  · obtain ⟨x0, hx0W0, hx0G⟩ := hhigh
    let W := W0.erase x0
    let H := X.erase x0
    have hHW : H ⊆ W := erase_subset_erase x0 xW0
    have hHcard : 4 ≤ H.card := by
      have := pred_card_le_card_erase (s := X) (a := x0)
      change 4 ≤ (X.erase x0).card; omega
    have hWcard : 8 ≤ W.card := by
      change 8 ≤ (W0.erase x0).card
      rw [card_erase_of_mem hx0W0]; omega
    have hW_G1 : ∀ x ∈ W, (Q.filter (G.Adj x)).card ≤ 1 := by
      intro x hx; obtain ⟨xx0, hxW0⟩ := mem_erase.mp hx
      by_contra! h2
      have := (clique5_two_high f.c.noG f.cq nq
        (Finset.disjoint_right.mp f.qj (sdiff_subset hxW0))
        (Finset.disjoint_right.mp f.qj (sdiff_subset hx0W0)) xx0 h2 (by omega)).2
      have hsame := (clique5_two_high f.c.noG f.cq nq
        (Finset.disjoint_right.mp f.qj (sdiff_subset hxW0))
        (Finset.disjoint_right.mp f.qj (sdiff_subset hx0W0)) xx0 h2 (by omega)).1
      rw [hsame] at this; omega
    have degW : ∀ x ∈ W, 3 ≤ (Q.filter (R.Adj x)).card := by
      intro x hx
      have hxW0 : x ∈ W0 := mem_of_mem_erase hx
      obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hxW0
      have hB : (Q.filter (B.Adj x)).card ≤ 1 := by
        by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
      have := hW_G1 x hx
      have := f.c.count (Finset.disjoint_right.mp f.qj hxJ); omega
    have degH : ∀ h ∈ H, 4 ≤ (Q.filter (R.Adj h)).card := by
      intro h hh
      have := hW_G1 h (hHW hh)
      have := f.c.count_two (f.qj.mono_right xJ) indQX (mem_of_mem_erase hh); omega
    have wJ : W ⊆ J := (erase_subset _ _).trans sdiff_subset
    obtain ⟨_, seg5W, indW⟩ :=
      paths_of_card5_helpers f.c.noR (f.qj.mono_right wJ) nq hHW hHcard degH degW
    have hUW : 0 < (U ∩ W).card := by
      have := inter_card_ge (show U ⊆ J from sdiff_subset) wJ; omega
    obtain ⟨w, hw⟩ := card_pos.mp hUW
    obtain ⟨hwU, hwW⟩ := mem_inter.mp hw
    have indUW := join_indep f.c.noR f.pq f.pj f.qj sdiff_subset wJ indU indW hwU hwW
      (fun y hy wy => seg5W w hwW y hy wy) (by omega) (fun x hx => by have := degU x hx; omega)
    have hsub : J.erase x0 ⊆ U ∪ W := by
      intro x hx; obtain ⟨xx0, hxJ⟩ := mem_erase.mp hx
      by_cases hxX : x ∈ X
      · exact mem_union_right _ (mem_erase.mpr ⟨xx0, mem_sdiff.mpr ⟨hxJ, Finset.disjoint_left.mp dXY hxX⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hxJ, hxX⟩)
    have hle := (card_le_card hsub).trans (f.c.maxR _ indUW)
    rw [card_erase_of_mem (sdiff_subset hx0W0), hJ] at hle; omega
  · push Not at hhigh
    let W1 := W0.filter (fun x => (Q.filter (G.Adj x)).card ≤ 1)
    let X1 := X.filter (fun x => (Q.filter (G.Adj x)).card ≤ 1)
    let X2 := X \ X1
    have x1W1 : X1 ⊆ W1 := filter_subset_filter _ xW0
    have w1J : W1 ⊆ J := (filter_subset _ _).trans sdiff_subset
    have hX2le1 : X2.card ≤ 1 := by
      by_contra! h2
      obtain ⟨x1, hx1, x2, hx2, h12⟩ := Finset.one_lt_card.mp h2
      have hG2 : ∀ x ∈ X2, (Q.filter (G.Adj x)).card = 2 := by
        intro x hx; obtain ⟨hxX, hxN⟩ := mem_sdiff.mp hx
        have h1 : ¬ (Q.filter (G.Adj x)).card ≤ 1 := fun h => hxN (mem_filter.mpr ⟨hxX, h⟩)
        have h2' := hhigh x (xW0 hxX); omega
      have hGeq : ∀ x ∈ X2, Q.filter (G.Adj x) = Q.filter (G.Adj x1) := by
        intro x hx
        by_cases hxx1 : x = x1
        · rw [hxx1]
        · exact (clique5_two_high f.c.noG f.cq nq
            (Finset.disjoint_right.mp f.qj (xJ (sdiff_subset hx)))
            (Finset.disjoint_right.mp f.qj (xJ (sdiff_subset hx1)))
            hxx1 (by rw [hG2 x hx]) (by rw [hG2 x1 hx1])).1
      have hR12 : R.Adj x1 x2 := by
        refine f.c.red h12 (indQX x1 (mem_union_right _ (sdiff_subset hx1))
          x2 (mem_union_right _ (sdiff_subset hx2))) fun eG => ?_
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hG2 x1 hx1]; omega : 1 < _)
        have hb2 : b ∈ Q.filter (G.Adj x2) := (hGeq x2 hx2).symm ▸ hb
        exact clique5_adj_no_distinct f.c.noG f.cq nq
          (Finset.disjoint_right.mp f.qj (xJ (sdiff_subset hx1)))
          (Finset.disjoint_right.mp f.qj (xJ (sdiff_subset hx2))) eG
          (mem_filter.mp ha).1 (mem_filter.mp hb2).1 hab
          (mem_filter.mp ha).2 (mem_filter.mp hb2).2
      have hRx : ∀ x ∈ X2, (Q.filter (R.Adj x)).card = 3 ∧ Q.filter (R.Adj x) = Q \ Q.filter (G.Adj x1) := by
        intro x hx
        have hcnt := f.c.count_two (f.qj.mono_right xJ) indQX (sdiff_subset hx)
        have hG := hG2 x hx
        have hsub : Q.filter (R.Adj x) ⊆ Q \ Q.filter (G.Adj x1) := by
          intro q hq; obtain ⟨hqQ, xqR⟩ := mem_filter.mp hq
          refine mem_sdiff.mpr ⟨hqQ, fun hqG => ?_⟩
          have hqGx : q ∈ Q.filter (G.Adj x) := (hGeq x hx).symm ▸ hqG
          exact f.c.rg x q ⟨xqR, (mem_filter.mp hqGx).2⟩
        have hcard : (Q \ Q.filter (G.Adj x1)).card = 3 := by
          rw [card_sdiff_of_subset (filter_subset _ _), nq, hG2 x1 hx1]
        exact ⟨by omega, eq_of_subset_of_card_le hsub (by omega)⟩
      by_cases hX2_4 : 4 ≤ X2.card
      · let H := (X2.erase x1).erase x2
        have hH : 2 ≤ H.card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hx2⟩), card_erase_of_mem hx1]; omega
        obtain ⟨h1, hh1, h2, hh2, hh12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
        have hh1_2 : h1 ≠ x2 := (mem_erase.mp hh1).1
        have hh1_1 : h1 ≠ x1 := (mem_erase.mp (mem_erase.mp hh1).2).1
        have hh1X : h1 ∈ X2 := (mem_erase.mp (mem_erase.mp hh1).2).2
        have hh2_2 : h2 ≠ x2 := (mem_erase.mp hh2).1
        have hh2_1 : h2 ≠ x1 := (mem_erase.mp (mem_erase.mp hh2).2).1
        have hh2X : h2 ∈ X2 := (mem_erase.mp (mem_erase.mp hh2).2).2
        let T := Q \ Q.filter (G.Adj x1)
        have hTcard : T.card = 3 := by
          rw [card_sdiff_of_subset (filter_subset _ _), nq, hG2 x1 hx1]
        obtain ⟨q1, hq1, q3, hq3, hq13⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        obtain ⟨q2, hq2, hq21, hq23⟩ := pickTwo (by omega : 3 ≤ T.card) q1 q3
        have adjT : ∀ x ∈ X2, ∀ q ∈ T, R.Adj x q := fun x hx q hq => by
          have hq' : q ∈ Q.filter (R.Adj x) := (hRx x hx).2.symm ▸ hq
          exact (mem_filter.mp hq').2
        exact f.c.noR (c7_of_two_helpers (f.qj.mono_right (sdiff_subset.trans xJ))
          hx1 hx2 hh1X hh2X h12 hh1_1.symm hh2_1.symm hh1_2.symm hh2_2.symm hh12
          (sdiff_subset hq1) (sdiff_subset hq2) (sdiff_subset hq3) hq21.symm hq23 hq13
          (adjT x1 hx1 q1 hq1) (adjT h1 hh1X q1 hq1).symm
          (adjT h1 hh1X q2 hq2) (adjT h2 hh2X q2 hq2).symm
          (adjT h2 hh2X q3 hq3) (adjT x2 hx2 q3 hq3).symm hR12.symm)
      · have hX1_2 : 2 ≤ X1.card := by
          have := card_sdiff_add_card_eq_card (filter_subset (fun x => (Q.filter (G.Adj x)).card ≤ 1) X)
          change X2.card + X1.card = X.card at this
          omega
        obtain ⟨h1, hh1, h2, hh2, hh12⟩ := Finset.one_lt_card.mp (by omega : 1 < X1.card)
        have degX1 : ∀ h ∈ X1, 4 ≤ (Q.filter (R.Adj h)).card := fun h hh => by
          have := f.c.count_two (f.qj.mono_right xJ) indQX (mem_filter.mp hh).1
          have := (mem_filter.mp hh).2; omega
        have i1 : 2 ≤ (Q.filter (R.Adj x1) ∩ Q.filter (R.Adj h1)).card := by
          have := inter_card_ge (filter_subset (R.Adj x1) Q) (filter_subset (R.Adj h1) Q)
          have := (hRx x1 hx1).1; have := degX1 h1 hh1; omega
        have i2 : 3 ≤ (Q.filter (R.Adj h1) ∩ Q.filter (R.Adj h2)).card := by
          have := inter_card_ge (filter_subset (R.Adj h1) Q) (filter_subset (R.Adj h2) Q)
          have := degX1 h1 hh1; have := degX1 h2 hh2; omega
        have i3 : 2 ≤ (Q.filter (R.Adj h2) ∩ Q.filter (R.Adj x2)).card := by
          have := inter_card_ge (filter_subset (R.Adj h2) Q) (filter_subset (R.Adj x2) Q)
          have := degX1 h2 hh2; have := (hRx x2 hx2).1; omega
        obtain ⟨q1, hq1, q2, hq2, q3, hq3, hq12, hq23, hq13⟩ :=
          exists_three_distinct (le_trans (by omega : 1 ≤ 2) i1) i2 i3
        have ne11 : x1 ≠ h1 := fun e => (mem_sdiff.mp hx1).2 (e ▸ hh1)
        have ne12 : x1 ≠ h2 := fun e => (mem_sdiff.mp hx1).2 (e ▸ hh2)
        have ne21 : x2 ≠ h1 := fun e => (mem_sdiff.mp hx2).2 (e ▸ hh1)
        have ne22 : x2 ≠ h2 := fun e => (mem_sdiff.mp hx2).2 (e ▸ hh2)
        exact f.c.noR (c7_of_two_helpers (f.qj.mono_right xJ)
          (sdiff_subset hx1) (sdiff_subset hx2) (mem_filter.mp hh1).1 (mem_filter.mp hh2).1
          h12 ne11 ne12 ne21 ne22 hh12
          (mem_filter.mp (mem_inter.mp hq1).1).1 (mem_filter.mp (mem_inter.mp hq2).1).1
          (mem_filter.mp (mem_inter.mp hq3).1).1 hq12 hq23 hq13
          (mem_filter.mp (mem_inter.mp hq1).1).2 (mem_filter.mp (mem_inter.mp hq1).2).2.symm
          (mem_filter.mp (mem_inter.mp hq2).1).2 (mem_filter.mp (mem_inter.mp hq2).2).2.symm
          (mem_filter.mp (mem_inter.mp hq3).1).2 (mem_filter.mp (mem_inter.mp hq3).2).2.symm hR12.symm)
    have hX1card : 5 ≤ X1.card := by
      have := card_sdiff_add_card_eq_card (filter_subset (fun x => (Q.filter (G.Adj x)).card ≤ 1) X)
      change X2.card + X1.card = X.card at this
      omega
    have degW1 : ∀ x ∈ W1, 3 ≤ (Q.filter (R.Adj x)).card := by
      intro x hx; obtain ⟨hxW0, hxG1⟩ := mem_filter.mp hx
      obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hxW0
      have hB : (Q.filter (B.Adj x)).card ≤ 1 := by
        by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
      have := f.c.count (Finset.disjoint_right.mp f.qj hxJ); omega
    have degX1 : ∀ h ∈ X1, 4 ≤ (Q.filter (R.Adj h)).card := fun h hh => by
      have := f.c.count_two (f.qj.mono_right xJ) indQX (mem_filter.mp hh).1
      have := (mem_filter.mp hh).2; omega
    obtain ⟨_, seg5W1, indW1⟩ :=
      paths_of_card5_helpers f.c.noR (f.qj.mono_right w1J) nq x1W1 (by omega) degX1 degW1
    have hFree : 0 < (J \ (X ∪ Y)).card := by
      have hle := card_le_card (union_subset xJ yJ)
      have h1 := card_sdiff_add_card_eq_card (union_subset xJ yJ)
      have h2 := card_union_of_disjoint dXY; omega
    obtain ⟨w, hw⟩ := card_pos.mp hFree
    obtain ⟨hwJ, hwXY⟩ := mem_sdiff.mp hw
    have hwX : w ∉ X := fun h => hwXY (mem_union_left _ h)
    have hwY : w ∉ Y := fun h => hwXY (mem_union_right _ h)
    have hwU : w ∈ U := mem_sdiff.mpr ⟨hwJ, hwX⟩
    have hwW0 : w ∈ W0 := mem_sdiff.mpr ⟨hwJ, hwY⟩
    have degw : 2 ≤ (Q.filter (R.Adj w)).card := by
      have hB : (Q.filter (B.Adj w)).card ≤ 1 := by
        by_contra! h; exact hwY (mem_filter.mpr ⟨hwJ, h⟩)
      have := hhigh w hwW0
      have := f.c.count (Finset.disjoint_right.mp f.qj hwJ); omega
    let W' := insert w W1
    have w'J : W' ⊆ J := insert_subset hwJ w1J
    have hwX1 : w ∉ X1 := fun h => hwX (mem_filter.mp h).1
    have seg5W' : ∀ y ∈ W', w ≠ y → Segment R (Q ∪ W') 5 w y := by
      intro y hy wy
      have hyW1 : y ∈ W1 := (mem_insert.mp hy).resolve_left wy.symm
      obtain ⟨h, hh, hhy⟩ := pickOne (by omega : 2 ≤ X1.card) y
      have hhw : h ≠ w := fun e => hwX1 (e ▸ hh)
      have i1 : 1 ≤ (Q.filter (R.Adj w) ∩ Q.filter (R.Adj h)).card := by
        have := inter_card_ge (filter_subset (R.Adj w) Q) (filter_subset (R.Adj h) Q)
        have := degX1 h hh; omega
      have i2 : 2 ≤ (Q.filter (R.Adj h) ∩ Q.filter (R.Adj y)).card := by
        have := inter_card_ge (filter_subset (R.Adj h) Q) (filter_subset (R.Adj y) Q)
        have := degX1 h hh; have := degW1 y hyW1; omega
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := exists_two_distinct i1 i2
      exact seg5_of_helper (f.qj.mono_right w'J) (mem_insert_self w W1) hy
        (mem_insert_of_mem (x1W1 hh)) wy hhw.symm hhy
        (mem_filter.mp (mem_inter.mp hq1).1).1 (mem_filter.mp (mem_inter.mp hq2).1).1 hq12
        (mem_filter.mp (mem_inter.mp hq1).1).2 (mem_filter.mp (mem_inter.mp hq1).2).2.symm
        (mem_filter.mp (mem_inter.mp hq2).1).2 (mem_filter.mp (mem_inter.mp hq2).2).2.symm
    have indW' : IsIndep R W' := by
      have noEdge : ∀ v ∈ W1, ¬ R.Adj w v := by
        intro v hv e
        have hX1v : 4 ≤ (X1.erase v).card := by
          have := pred_card_le_card_erase (s := X1) (a := v); omega
        obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (X1.erase v).card)
        obtain ⟨hh1v, hh1X⟩ := mem_erase.mp hh1
        obtain ⟨hh2v, hh2X⟩ := mem_erase.mp hh2
        have hh1w : h1 ≠ w := fun eq => hwX1 (eq ▸ hh1X)
        have hh2w : h2 ≠ w := fun eq => hwX1 (eq ▸ hh2X)
        have i1 : 1 ≤ (Q.filter (R.Adj w) ∩ Q.filter (R.Adj h1)).card := by
          have := inter_card_ge (filter_subset (R.Adj w) Q) (filter_subset (R.Adj h1) Q)
          have := degX1 h1 hh1X; omega
        have i2 : 3 ≤ (Q.filter (R.Adj h1) ∩ Q.filter (R.Adj h2)).card := by
          have := inter_card_ge (filter_subset (R.Adj h1) Q) (filter_subset (R.Adj h2) Q)
          have := degX1 h1 hh1X; have := degX1 h2 hh2X; omega
        have i3 : 2 ≤ (Q.filter (R.Adj h2) ∩ Q.filter (R.Adj v)).card := by
          have := inter_card_ge (filter_subset (R.Adj h2) Q) (filter_subset (R.Adj v) Q)
          have := degX1 h2 hh2X; have := degW1 v hv; omega
        obtain ⟨q1, hq1, q2, hq2, q3, hq3, hq12, hq23, hq13⟩ :=
          exists_three_distinct i1 i2 i3
        exact f.c.noR (c7_of_two_helpers (f.qj.mono_right w'J)
          (mem_insert_self w W1) (mem_insert_of_mem hv)
          (mem_insert_of_mem (x1W1 hh1X)) (mem_insert_of_mem (x1W1 hh2X))
          e.ne hh1w.symm hh2w.symm hh1v.symm hh2v.symm h12
          (mem_filter.mp (mem_inter.mp hq1).1).1 (mem_filter.mp (mem_inter.mp hq2).1).1
          (mem_filter.mp (mem_inter.mp hq3).1).1 hq12 hq23 hq13
          (mem_filter.mp (mem_inter.mp hq1).1).2 (mem_filter.mp (mem_inter.mp hq1).2).2.symm
          (mem_filter.mp (mem_inter.mp hq2).1).2 (mem_filter.mp (mem_inter.mp hq2).2).2.symm
          (mem_filter.mp (mem_inter.mp hq3).1).2 (mem_filter.mp (mem_inter.mp hq3).2).2.symm e.symm)
      intro a ha b hb e
      rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
      · exact e.ne rfl
      · exact noEdge b hb1 e
      · exact noEdge a ha1 e.symm
      · exact indW1 a ha1 b hb1 e
    have indUW' := join_indep f.c.noR f.pq f.pj f.qj sdiff_subset w'J indU indW'
      hwU (mem_insert_self w W1) seg5W' (by omega) (fun x hx => by have := degU x hx; omega)
    have dUX1 : Disjoint U X1 := sdiff_disjoint.mono_right (filter_subset _ _)
    have hsub : U ∪ X1 ⊆ U ∪ W' :=
      union_subset_union Subset.rfl (x1W1.trans (subset_insert w W1))
    have hle := (card_le_card hsub).trans (f.c.maxR _ indUW')
    rw [card_union_of_disjoint dUX1] at hle; omega

/-- Live `(6, 4)`. -/
private lemma elim_live_64 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 6) (nq : Q.card = 4) {s : V} (l : Live B P Q s) : False := by
  have hm : m = 10 := by have := f.size; omega
  have hJ : J.card = 15 := by have := f.total; omega
  let X := heavy B P J
  have xJ : X ⊆ J := heavy_sub B P J
  have ⟨indQX, hXle⟩ := f.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l
  change X.card ≤ P.card at hXle
  let U := J \ X
  have hUcard : U.card + X.card = 15 := by rw [card_sdiff_add_card_eq_card xJ, hJ]
  have degU : ∀ x ∈ U, 4 ≤ (P.filter (R.Adj x)).card := by
    intro x hx; obtain ⟨hxJ, hxX⟩ := mem_sdiff.mp hx
    have hB : (P.filter (B.Adj x)).card ≤ 1 := by
      by_contra! h; exact hxX (mem_filter.mpr ⟨hxJ, h⟩)
    have hG := clique6_ext_deg_le_1 f.c.noG f.cp np (Finset.disjoint_right.mp f.pj hxJ)
    have := f.c.count (Finset.disjoint_right.mp f.pj hxJ); omega
  obtain ⟨seg3U, seg5U, indU⟩ :=
    paths_of_card6 f.c.noR (f.pj.mono_right sdiff_subset) np (show 6 ≤ U.card by omega) degU
  have hUle10 : U.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indU
  have dq : Disjoint (P ∪ U) Q :=
    disjoint_union_left.mpr ⟨f.pq, f.qj.symm.mono_left sdiff_subset⟩
  by_cases hX6 : X.card = 6
  · obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
      stability_rows f.c (f.qj.mono_right xJ) f.cq indQX (by omega) (by omega)
    have dZ : Disjoint (P ∪ U) Z := disjoint_union_left.mpr
      ⟨f.pj.mono_right (zy.trans xJ), sdiff_disjoint.mono_right zy⟩
    have hle := (deficit_elim (d := 1) f.c.noR f.c.maxR indU f.redQ (by change U.card + 1 = m; omega)
      dq dZ (f.qj.mono_right (zy.trans xJ)) seg5U seg3U
      (fun z hz => by have := hZdeg z hz; omega)).2
    omega
  · have hX5 : X.card = 5 := by omega
    have hU10 : U.card = m := by omega
    by_cases hR2 : ∃ z ∈ X, 2 ≤ (Q.filter (R.Adj z)).card
    · obtain ⟨z, hzX, hzR⟩ := hR2
      have hzPU : z ∉ P ∪ U := by
        intro h; rcases mem_union.mp h with hP | hU
        · exact Finset.disjoint_left.mp f.pj hP (xJ hzX)
        · exact (mem_sdiff.mp hU).2 hzX
      exact deficit_elim_d0 f.c.noR f.c.maxR indU f.redQ hU10 dq hzPU seg5U hzR
    · push Not at hR2
      have hG3 : ∀ z ∈ X, 3 ≤ (Q.filter (G.Adj z)).card := fun z hz => by
        have := f.c.count_two (f.qj.mono_right xJ) indQX hz
        have := hR2 z hz; omega
      have hcov : ∀ x ∈ Q ∪ X, ∀ z ∈ Q ∪ X, x ≠ z → R.Adj x z ∨ G.Adj x z :=
        fun x hx z hz ne => (f.c.cover x z ne).imp_right fun h => h.resolve_left (indQX x hx z hz)
      have sep : Disjoint (P ∪ U) (Q ∪ X) := disjoint_union_right.mpr
        ⟨dq, disjoint_union_left.mpr ⟨f.pj.mono_right xJ, sdiff_disjoint⟩⟩
      exact tight_clique_conflict (f.qj.mono_right xJ) nq hX5 f.cq f.c.noG f.c.noR
        hG3 hcov sep indU (by rw [hU10]; exact f.c.maxR) seg5U

/-- Helper for `(5, 5)` Branch B3: a 5-set with no `R`-independent triple and no disjoint
`R`-`P_2` and `R`-`P_3` contains an `R`-clique of size 4. -/
private lemma exists_r_k4_of_5 {V : Type} {R : SimpleGraph V} {C : Finset V}
    (nc : 5 ≤ C.card)
    (noI3 : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → b ≠ c → a ≠ c →
      R.Adj a b ∨ R.Adj b c ∨ R.Adj a c)
    (noP23 : ∀ x1 ∈ C, ∀ x2 ∈ C, ∀ x3 ∈ C, ∀ x4 ∈ C, ∀ x5 ∈ C,
      [x1, x2, x3, x4, x5].Nodup → ¬ (R.Adj x1 x2 ∧ R.Adj x3 x4 ∧ R.Adj x4 x5)) :
    ∃ K ⊆ C, K.card = 4 ∧ IsCliqueSet R K := by
  obtain ⟨S, hSC, hScard⟩ := exists_subset_card_eq nc
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb, hba⟩ := pickOne (by omega : 2 ≤ S.card) a
  obtain ⟨c, hc, hca, hcb⟩ := pickTwo (by omega : 3 ≤ S.card) a b
  have hS3 : 2 ≤ (S \ {a, b, c}).card := by
    have hsub : ({a, b, c} : Finset V) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, c} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hcb.symm]
      · simp [hba.symm, hca.symm]
    rw [card_sdiff_of_subset hsub, hScard, hc3]
  obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ {a, b, c}).card)
  obtain ⟨hdS, hdN⟩ := mem_sdiff.mp hd
  obtain ⟨heS, heN⟩ := mem_sdiff.mp he
  simp only [mem_insert, mem_singleton, not_or] at hdN heN
  -- First pick an R-edge (u1, u2) inside {a, b, c}; let u3 be the remaining vertex of {a, b, c}.
  have step1 : ∃ u1 u2 u3 : V, ({u1, u2, u3} : Finset V) = {a, b, c} ∧
      u1 ∈ C ∧ u2 ∈ C ∧ u3 ∈ C ∧ [u1, u2, u3, d, e].Nodup ∧ R.Adj u1 u2 := by
    have hnd_perm : ∀ x y z : V, ({x, y, z} : Finset V) = {a, b, c} →
        x ≠ y → y ≠ z → x ≠ z → [x, y, z, d, e].Nodup := by
      intro x y z heq xy yz xz
      have mem_ne : ∀ w, w ∈ ({a, b, c} : Finset V) → w ≠ d ∧ w ≠ e := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨Ne.symm hdN.1, Ne.symm heN.1⟩
        · exact ⟨Ne.symm hdN.2.1, Ne.symm heN.2.1⟩
        · exact ⟨Ne.symm hdN.2.2, Ne.symm heN.2.2⟩
      have hx := mem_ne x (heq ▸ mem_insert_self x _)
      have hy := mem_ne y (heq ▸ mem_insert_of_mem (mem_insert_self y _))
      have hz := mem_ne z (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))
      simp [xy, xz, yz, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hde]
    rcases noI3 a (hSC ha) b (hSC hb) c (hSC hc) hba.symm hcb.symm hca.symm with hab | hbc | hac
    · exact ⟨a, b, c, rfl, hSC ha, hSC hb, hSC hc, hnd_perm a b c rfl hba.symm hcb.symm hca.symm, hab⟩
    · refine ⟨b, c, a, ?_, hSC hb, hSC hc, hSC ha, hnd_perm b c a ?_ hcb.symm hca hba, hbc⟩
      · ext x; simp only [mem_insert, mem_singleton]; tauto
      · ext x; simp only [mem_insert, mem_singleton]; tauto
    · refine ⟨a, c, b, ?_, hSC ha, hSC hc, hSC hb, hnd_perm a c b ?_ hca.symm hcb hba.symm, hac⟩
      · ext x; simp only [mem_insert, mem_singleton]; tauto
      · ext x; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨u1, u2, u3, _, hu1, hu2, hu3, hnd5, e12⟩ := step1
  have hdC : d ∈ C := hSC hdS
  have heC : e ∈ C := hSC heS
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd5
  obtain ⟨⟨h12, h13, h1d, h1e⟩, ⟨h23, h2d, h2e⟩, ⟨h3d, h3e⟩, _⟩ := hnd5
  -- Next pick an R-edge (v1, v2) inside {u3, d, e}, with remaining vertex v3.
  have finish : ∀ v1 v2 v3 : V, v1 ∈ C → v2 ∈ C → v3 ∈ C →
      [u1, u2, v1, v2, v3].Nodup → R.Adj v1 v2 →
      ∃ K ⊆ C, K.card = 4 ∧ IsCliqueSet R K := by
    intro v1 v2 v3 hv1 hv2 hv3 hnd eV
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hu12, hu1v1, hu1v2, hu1v3⟩, ⟨hu2v1, hu2v2, hu2v3⟩, ⟨hv12, hv13⟩, hv23⟩ := hnd
    have no_u1 : ¬ R.Adj v3 u1 := fun e =>
      noP23 v1 hv1 v2 hv2 v3 hv3 u1 hu1 u2 hu2
        (by simp [hv12, hv13, Ne.symm hu1v1, Ne.symm hu2v1, hv23, Ne.symm hu1v2, Ne.symm hu2v2,
          Ne.symm hu1v3, Ne.symm hu2v3, hu12]) ⟨eV, e, e12⟩
    have no_u2 : ¬ R.Adj v3 u2 := fun e =>
      noP23 v1 hv1 v2 hv2 v3 hv3 u2 hu2 u1 hu1
        (by simp [hv12, hv13, Ne.symm hu2v1, Ne.symm hu1v1, hv23, Ne.symm hu2v2, Ne.symm hu1v2,
          Ne.symm hu2v3, Ne.symm hu1v3, Ne.symm hu12]) ⟨eV, e, e12.symm⟩
    have no_v1 : ¬ R.Adj v3 v1 := fun e =>
      noP23 u1 hu1 u2 hu2 v3 hv3 v1 hv1 v2 hv2
        (by simp [hu12, hu1v3, hu1v1, hu1v2, hu2v3, hu2v1, hu2v2, Ne.symm hv13, Ne.symm hv23, hv12])
        ⟨e12, e, eV⟩
    have no_v2 : ¬ R.Adj v3 v2 := fun e =>
      noP23 u1 hu1 u2 hu2 v3 hv3 v2 hv2 v1 hv1
        (by simp [hu12, hu1v3, hu1v2, hu1v1, hu2v3, hu2v2, hu2v1, Ne.symm hv23, Ne.symm hv13,
          Ne.symm hv12]) ⟨e12, e, eV.symm⟩
    let K : Finset V := {u1, u2, v1, v2}
    have hKC : K ⊆ C := by
      intro x hx; simp only [K, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hKcard : K.card = 4 := by
      simp only [K]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hv12]
      · simp [hu2v1, hu2v2]
      · simp [hu12, hu1v1, hu1v2]
    refine ⟨K, hKC, hKcard, fun x hx y hy xy => ?_⟩
    have hno : ∀ w ∈ K, w ≠ v3 ∧ ¬ R.Adj v3 w := by
      intro w hw; simp only [K, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hu1v3, no_u1⟩
      · exact ⟨hu2v3, no_u2⟩
      · exact ⟨hv13, no_v1⟩
      · exact ⟨hv23, no_v2⟩
    rcases noI3 v3 hv3 x (hKC hx) y (hKC hy) (hno x hx).1.symm xy (hno y hy).1.symm with h | h | h
    · exact ((hno x hx).2 h).elim
    · exact h
    · exact ((hno y hy).2 h).elim
  rcases noI3 u3 hu3 d hdC e heC h3d hde h3e with h | h | h
  · exact finish u3 d e hu3 hdC heC
      (by simp [h12, h13, h1d, h1e, h23, h2d, h2e, h3d, h3e, hde]) h
  · exact finish d e u3 hdC heC hu3
      (by simp [h12, h1d, h1e, h13, h2d, h2e, h23, hde, Ne.symm h3d, Ne.symm h3e]) h
  · exact finish u3 e d hu3 heC hdC
      (by simp [h12, h13, h1e, h1d, h23, h2e, h2d, h3e, h3d, Ne.symm hde]) h

/-- Live `(5, 5)`, oriented so `8 ≤ |goodSet B G P J|`. -/
private lemma elim_live_55_oriented {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 5) (nq : Q.card = 5) {s : V} (l : Live B P Q s)
    (hD8 : 8 ≤ (goodSet B G P J).card) : False := by
  have hm : m = 10 := by have := f.size; omega
  have hJ : J.card = 15 := by have := f.total; omega
  let Y := heavy B P J
  have yJ : Y ⊆ J := heavy_sub B P J
  have ⟨indQY, hYle⟩ := f.blue_heavy_indep_and_bound Subset.rfl (by omega) (by omega) l
  change Y.card ≤ P.card at hYle
  let W := J \ Y
  have hWcard : W.card + Y.card = 15 := by rw [card_sdiff_add_card_eq_card yJ, hJ]
  let D := goodSet B G P J
  change 8 ≤ D.card at hD8
  have dW : D ⊆ W := goodSet_sub_sdiff_heavy B G P J
  have hB1 : ∀ x ∈ W, (P.filter (B.Adj x)).card ≤ 1 := fun x hx => by
    obtain ⟨hxJ, hxY⟩ := mem_sdiff.mp hx
    by_contra! h; exact hxY (mem_filter.mpr ⟨hxJ, h⟩)
  have dqW : Disjoint (P ∪ W) Q := disjoint_union_left.mpr ⟨f.pq, f.qj.symm.mono_left sdiff_subset⟩
  -- Helper: killing `|Y| = 5` whenever `U ⊆ W` has `|U| = 10`, `IsIndep R U`, `Seg5`.
  have kill_d0_Y5 : ∀ {U : Finset V}, U ⊆ W → U.card = 10 → IsIndep R U →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Segment R (P ∪ U) 5 u v) → Y.card = 5 → False := by
    intro U uW hU10 indU seg5U hY5
    obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
      stability_rows f.c (f.qj.mono_right yJ) f.cq indQY (by omega) (by omega)
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < Z.card)
    have hzPU : z ∉ P ∪ U := by
      intro h; rcases mem_union.mp h with hP | hU
      · exact Finset.disjoint_left.mp f.pj hP (yJ (zy hz))
      · exact (mem_sdiff.mp (uW hU)).2 (zy hz)
    exact deficit_elim_d0 f.c.noR f.c.maxR indU f.redQ (by omega)
      (dqW.mono_left (union_subset_union Subset.rfl uW)) hzPU seg5U
      (by have := hZdeg z hz; omega)
  -- Branch A: some `x0 ∈ W` has `deg_G(x0, P) ≥ 3`.
  by_cases hhigh : ∃ x0 ∈ W, 3 ≤ (P.filter (G.Adj x0)).card
  · obtain ⟨x0, hx0W, hx0G⟩ := hhigh
    let U := W.erase x0
    let D' := D.erase x0
    have uW : U ⊆ W := erase_subset x0 W
    have d'U : D' ⊆ U := erase_subset_erase x0 dW
    have hD'card : 4 ≤ D'.card := by
      have := pred_card_le_card_erase (s := D) (a := x0)
      change 4 ≤ (D.erase x0).card; omega
    have hUcard : U.card + 1 = W.card := by
      change (W.erase x0).card + 1 = W.card
      rw [card_erase_of_mem hx0W]; omega
    have hU_G1 : ∀ x ∈ U, (P.filter (G.Adj x)).card ≤ 1 := by
      intro x hx; obtain ⟨xx0, hxW⟩ := mem_erase.mp hx
      by_contra! h2
      have hsame := clique5_two_high f.c.noG f.cp np
        (Finset.disjoint_right.mp f.pj (sdiff_subset hxW))
        (Finset.disjoint_right.mp f.pj (sdiff_subset hx0W)) xx0 h2 (by omega)
      rw [hsame.1] at hsame; omega
    have degU : ∀ x ∈ U, 3 ≤ (P.filter (R.Adj x)).card := fun x hx => by
      have := hB1 x (uW hx); have := hU_G1 x hx
      have := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (uW hx))); omega
    have degD' : ∀ h ∈ D', 4 ≤ (P.filter (R.Adj h)).card := fun h hh => by
      have hhD : h ∈ D := mem_of_mem_erase hh
      have hgood := (mem_filter.mp hhD).2
      have := hB1 h (uW (d'U hh)); have := hU_G1 h (d'U hh)
      have := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (uW (d'U hh))))
      rcases hgood with h0 | ⟨_, h0⟩ <;> omega
    obtain ⟨seg3U, seg5U, indU⟩ := paths_of_card5_helpers f.c.noR
      (f.pj.mono_right (uW.trans sdiff_subset)) np d'U hD'card degD' degU
    have hUle10 : U.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indU
    by_cases hY5 : Y.card = 5
    · obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
        stability_rows f.c (f.qj.mono_right yJ) f.cq indQY (by omega) (by omega)
      have dZ : Disjoint (P ∪ U) Z := disjoint_union_left.mpr
        ⟨f.pj.mono_right (zy.trans yJ), sdiff_disjoint.mono uW zy⟩
      have hle := (deficit_elim (d := 1) f.c.noR f.c.maxR indU f.redQ (by omega)
        (dqW.mono_left (union_subset_union Subset.rfl uW)) dZ (f.qj.mono_right (zy.trans yJ))
        seg5U seg3U (fun z hz => by have := hZdeg z hz; omega)).2
      omega
    · have hY4 : Y.card = 4 := by omega
      have hU10 : U.card = m := by omega
      have hfew := clique5_few_ge3 f.c.noG f.cq nq (f.qj.mono_right yJ)
      have hpos : 0 < (Y \ Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card := by
        have := card_sdiff_add_card_eq_card (filter_subset (fun z => 3 ≤ (Q.filter (G.Adj z)).card) Y)
        omega
      obtain ⟨z, hz⟩ := card_pos.mp hpos
      obtain ⟨hzY, hzN⟩ := mem_sdiff.mp hz
      have hG2 : (Q.filter (G.Adj z)).card ≤ 2 := by
        by_contra! h; exact hzN (mem_filter.mpr ⟨hzY, h⟩)
      have hR3 : 2 ≤ (Q.filter (R.Adj z)).card := by
        have := f.c.count_two (f.qj.mono_right yJ) indQY hzY; omega
      have hzPU : z ∉ P ∪ U := by
        intro h; rcases mem_union.mp h with hP | hU
        · exact Finset.disjoint_left.mp f.pj hP (yJ hzY)
        · exact (mem_sdiff.mp (uW hU)).2 hzY
      exact deficit_elim_d0 f.c.noR f.c.maxR indU f.redQ hU10
        (dqW.mono_left (union_subset_union Subset.rfl uW)) hzPU seg5U hR3
  -- Branch B: `∀ x ∈ W, deg_G(x, P) ≤ 2`.
  push Not at hhigh
  let W1 := W.filter (fun x => (P.filter (G.Adj x)).card ≤ 1)
  let W2 := W \ W1
  let D1 := D ∩ W1
  let D2 := D ∩ W2
  have w1W : W1 ⊆ W := filter_subset _ _
  have w2W : W2 ⊆ W := sdiff_subset
  have d1W : D1 ⊆ W := inter_subset_right.trans w1W
  have d2W : D2 ⊆ W := inter_subset_right.trans w2W
  have d12 : Disjoint D1 D2 := sdiff_disjoint.symm.mono inter_subset_right inter_subset_right
  have hDsum : D1.card + D2.card = D.card := by
    have hun : D1 ∪ D2 = D := by
      ext x; simp only [D1, D2, W2, mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h1 : x ∈ W1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, dW hx, h1⟩
    rw [← card_union_of_disjoint d12, hun]
  have degW1 : ∀ x ∈ W1, 3 ≤ (P.filter (R.Adj x)).card := fun x hx => by
    have := hB1 x (w1W hx); have := (mem_filter.mp hx).2
    have := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (w1W hx))); omega
  have degD1 : ∀ h ∈ D1, 4 ≤ (P.filter (R.Adj h)).card := fun h hh => by
    obtain ⟨hhD, hhW1⟩ := mem_inter.mp hh
    have hgood := (mem_filter.mp hhD).2
    have := hB1 h (w1W hhW1); have := (mem_filter.mp hhW1).2
    have := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (w1W hhW1)))
    rcases hgood with h0 | ⟨_, h0⟩ <;> omega
  -- Case W2 empty: all of W has degree ≥ 3 and D1 = D has size ≥ 8.
  by_cases hW2e : W2 = ∅
  · have hW1eq : W1 = W := eq_of_subset_of_card_le w1W (by
      have := card_sdiff_add_card_eq_card w1W; change W2.card + W1.card = W.card at this
      rw [hW2e, card_empty] at this; omega)
    have hD1eq : D1 = D := by rw [show D1 = D ∩ W1 from rfl, hW1eq, inter_eq_left.mpr dW]
    obtain ⟨_, seg5W, indW⟩ := paths_of_card5_helpers f.c.noR
      (f.pj.mono_right sdiff_subset) np dW (by omega) (fun h hh => degD1 h (hD1eq.symm ▸ hh))
      (fun x hx => degW1 x (hW1eq.symm ▸ hx))
    have hWle10 : W.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indW
    exact kill_d0_Y5 Subset.rfl (by omega) indW seg5W (by omega)
  -- Now W2 is nonempty: extract common 2-element G-neighborhood `S0 ⊆ P` and `T = P \ S0`.
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hW2e
  let S0 := P.filter (G.Adj w0)
  have hW2_G2 : ∀ x ∈ W2, (P.filter (G.Adj x)).card = 2 := fun x hx => by
    obtain ⟨hxW, hxN⟩ := mem_sdiff.mp hx
    have h1 : ¬ (P.filter (G.Adj x)).card ≤ 1 := fun h => hxN (mem_filter.mpr ⟨hxW, h⟩)
    have := hhigh x hxW; omega
  have hW2_S0 : ∀ x ∈ W2, P.filter (G.Adj x) = S0 := fun x hx => by
    by_cases hxw : x = w0
    · rw [hxw]
    · exact (clique5_two_high f.c.noG f.cp np
        (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hx)))
        (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hw0))) hxw
        (by rw [hW2_G2 x hx]) (by rw [hW2_G2 w0 hw0])).1
  have indG_W2 : IsIndep G W2 := by
    intro x hx y hy eG
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hW2_G2 w0 hw0]; omega : 1 < S0.card)
    have ha' : a ∈ P.filter (G.Adj x) := (hW2_S0 x hx).symm ▸ ha
    have hb' : b ∈ P.filter (G.Adj y) := (hW2_S0 y hy).symm ▸ hb
    exact clique5_adj_no_distinct f.c.noG f.cp np
      (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hx)))
      (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hy))) eG
      (mem_filter.mp ha').1 (mem_filter.mp hb').1 hab (mem_filter.mp ha').2 (mem_filter.mp hb').2
  let T := P \ S0
  have tSub : T ⊆ P := sdiff_subset
  have nt : T.card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), np, hW2_G2 w0 hw0]
  have hW2_Rsub : ∀ x ∈ W2, P.filter (R.Adj x) ⊆ T := by
    intro x hx a ha; obtain ⟨haP, xaR⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨haP, fun haS0 => ?_⟩
    have haGx : a ∈ P.filter (G.Adj x) := (hW2_S0 x hx).symm ▸ haS0
    exact f.c.rg x a ⟨xaR, (mem_filter.mp haGx).2⟩
  have hW2_Rdeg : ∀ x ∈ W2, 2 ≤ (T.filter (R.Adj x)).card := by
    intro x hx
    have hcnt := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hx)))
    have hB := hB1 x (w2W hx); have hG := hW2_G2 x hx
    have hsub : P.filter (R.Adj x) ⊆ T.filter (R.Adj x) := fun a ha =>
      mem_filter.mpr ⟨hW2_Rsub x hx ha, (mem_filter.mp ha).2⟩
    have := card_le_card hsub; omega
  have hD2_B0 : ∀ h ∈ D2, (P.filter (B.Adj h)).card = 0 := by
    intro h hh; obtain ⟨hhD, hhW2⟩ := mem_inter.mp hh
    have hG2 := hW2_G2 h hhW2
    rcases (mem_filter.mp hhD).2 with h0 | ⟨_, h0⟩
    · exact h0
    · omega
  have hD2_comp : ∀ h ∈ D2, ∀ t ∈ T, R.Adj h t := by
    intro h hh t ht
    obtain ⟨hhD, hhW2⟩ := mem_inter.mp hh
    obtain ⟨htP, htS0⟩ := mem_sdiff.mp ht
    refine f.c.red (apart f.pj.symm (sdiff_subset (w2W hhW2)) htP) ?_ ?_
    · intro eB
      exact Finset.notMem_empty t (card_eq_zero.mp (hD2_B0 h hh) ▸ mem_filter.mpr ⟨htP, eB⟩)
    · intro eG
      exact htS0 (hW2_S0 h hhW2 ▸ mem_filter.mpr ⟨htP, eG⟩)
  -- Subbranch B1+B2: `3 ≤ D2.card`.
  by_cases hD2_3 : 3 ≤ D2.card
  · have hD2le6 : D2.card ≤ 6 := by
      by_cases h4 : 4 ≤ D2.card
      · refine C11Stability.clique_bound (k := 3) (by omega) f.c.noB fun x hx y hy xy => ?_
        have hnotG : ¬ G.Adj x y := indG_W2 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hnotR : ¬ R.Adj x y := by
          intro eR
          let H := (D2.erase x).erase y
          have hH : 2 ≤ H.card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm, hy⟩), card_erase_of_mem hx]; omega
          obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
          have hh1y : h1 ≠ y := (mem_erase.mp hh1).1
          have hh1x : h1 ≠ x := (mem_erase.mp (mem_erase.mp hh1).2).1
          have hh1D : h1 ∈ D2 := (mem_erase.mp (mem_erase.mp hh1).2).2
          have hh2y : h2 ≠ y := (mem_erase.mp hh2).1
          have hh2x : h2 ≠ x := (mem_erase.mp (mem_erase.mp hh2).2).1
          have hh2D : h2 ∈ D2 := (mem_erase.mp (mem_erase.mp hh2).2).2
          obtain ⟨t1, ht1, t3, ht3, h13⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
          obtain ⟨t2, ht2, h21, h23⟩ := pickTwo (by omega : 3 ≤ T.card) t1 t3
          exact f.c.noR (c7_of_two_helpers (f.pj.mono_right (d2W.trans sdiff_subset))
            hx hy hh1D hh2D xy hh1x.symm hh2x.symm hh1y.symm hh2y.symm h12
            (tSub ht1) (tSub ht2) (tSub ht3) h21.symm h23 h13
            (hD2_comp x hx t1 ht1) (hD2_comp h1 hh1D t1 ht1).symm
            (hD2_comp h1 hh1D t2 ht2) (hD2_comp h2 hh2D t2 ht2).symm
            (hD2_comp h2 hh2D t3 ht3) (hD2_comp y hy t3 ht3).symm eR.symm)
        exact ((f.c.cover x y xy).resolve_left hnotR).resolve_right hnotG
      · omega
    have hD1_2 : 2 ≤ D1.card := by omega
    have degW : ∀ x ∈ W, 3 ≤ (P.filter (R.Adj x)).card ∨ 2 ≤ (T.filter (R.Adj x)).card := by
      intro x hx
      by_cases hx1 : x ∈ W1
      · exact Or.inl (degW1 x hx1)
      · exact Or.inr (hW2_Rdeg x (mem_sdiff.mpr ⟨hx, hx1⟩))
    obtain ⟨seg5W, indW⟩ := paths_of_card5_w2_mix f.c.noR (f.pj.mono_right sdiff_subset) np
      tSub nt d1W d2W d12 hD1_2 hD2_3 degD1 hD2_comp degW
    have hWle10 : W.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indW
    exact kill_d0_Y5 Subset.rfl (by omega) indW seg5W (by omega)
  -- Subbranch B3: `D2.card ≤ 2` and `6 ≤ D1.card`.
  have hD1_6 : 6 ≤ D1.card := by omega
  let U := W1 ∪ D2
  have uW : U ⊆ W := union_subset w1W d2W
  have dU : D ⊆ U := by
    intro x hx; by_cases hx1 : x ∈ W1
    · exact mem_union_left _ hx1
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨dW hx, hx1⟩⟩)
  have d1U : D1 ⊆ U := inter_subset_right.trans subset_union_left
  have degU : ∀ x ∈ U, 3 ≤ (P.filter (R.Adj x)).card := by
    intro x hx; rcases mem_union.mp hx with hx1 | hx2
    · exact degW1 x hx1
    · have hsub : T ⊆ P.filter (R.Adj x) := fun t ht => mem_filter.mpr ⟨tSub ht, hD2_comp x hx2 t ht⟩
      have := card_le_card hsub; omega
  obtain ⟨seg3U, seg5U, indU⟩ := paths_of_card5_helpers f.c.noR
    (f.pj.mono_right (uW.trans sdiff_subset)) np d1U (by omega) degD1 degU
  have hUge8 : 8 ≤ U.card := hD8.trans (card_le_card dU)
  -- No R-edge between `W2 \ D2` and `U`.
  have noCross : ∀ x ∈ W2 \ D2, ∀ y ∈ U, ¬ R.Adj x y := by
    intro x hx y hy eR
    have hxW2 : x ∈ W2 := (mem_sdiff.mp hx).1
    have hxD1 : x ∉ D1 := fun h => (mem_sdiff.mp hxW2).2 (mem_inter.mp h).2
    have hD1y : 5 ≤ (D1.erase y).card := by
      have := pred_card_le_card_erase (s := D1) (a := y); omega
    obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D1.erase y).card)
    obtain ⟨hh1y, hh1D⟩ := mem_erase.mp hh1
    obtain ⟨hh2y, hh2D⟩ := mem_erase.mp hh2
    have hh1x : h1 ≠ x := fun e => hxD1 (e ▸ hh1D)
    have hh2x : h2 ≠ x := fun e => hxD1 (e ▸ hh2D)
    have hxR2 : 2 ≤ (P.filter (R.Adj x)).card :=
      (hW2_Rdeg x hxW2).trans (card_le_card (filter_subset_filter _ tSub))
    have i1 : 1 ≤ (P.filter (R.Adj x) ∩ P.filter (R.Adj h1)).card := by
      have := inter_card_ge (filter_subset (R.Adj x) P) (filter_subset (R.Adj h1) P)
      have := degD1 h1 hh1D; omega
    have i2 : 3 ≤ (P.filter (R.Adj h1) ∩ P.filter (R.Adj h2)).card := by
      have := inter_card_ge (filter_subset (R.Adj h1) P) (filter_subset (R.Adj h2) P)
      have := degD1 h1 hh1D; have := degD1 h2 hh2D; omega
    have i3 : 2 ≤ (P.filter (R.Adj h2) ∩ P.filter (R.Adj y)).card := by
      have := inter_card_ge (filter_subset (R.Adj h2) P) (filter_subset (R.Adj y) P)
      have := degD1 h2 hh2D; have := degU y hy; omega
    obtain ⟨a1, ha1, a2, ha2, a3, ha3, ha12, ha23, ha13⟩ := exists_three_distinct i1 i2 i3
    exact f.c.noR (c7_of_two_helpers (f.pj.mono_right sdiff_subset)
      (w2W hxW2) (uW hy) (d1W hh1D) (d1W hh2D) eR.ne hh1x.symm hh2x.symm hh1y.symm hh2y.symm h12
      (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1
      (mem_filter.mp (mem_inter.mp ha3).1).1 ha12 ha23 ha13
      (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
      (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
      (mem_filter.mp (mem_inter.mp ha3).1).2 (mem_filter.mp (mem_inter.mp ha3).2).2.symm eR.symm)
  -- Case |Y| = 5: killed immediately by stability_rows + deficit_elim on U (d ≤ 2).
  by_cases hY5 : Y.card = 5
  · have hUle10 : U.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indU
    let d := 10 - U.card
    obtain ⟨Z, zy, hZcard, hZdeg⟩ :=
      stability_rows f.c (f.qj.mono_right yJ) f.cq indQY (by omega) (by omega)
    have dZ : Disjoint (P ∪ U) Z := disjoint_union_left.mpr
      ⟨f.pj.mono_right (zy.trans yJ), sdiff_disjoint.mono uW zy⟩
    have hle := (deficit_elim (d := d) f.c.noR f.c.maxR indU f.redQ (by omega)
      (dqW.mono_left (union_subset_union Subset.rfl uW)) dZ (f.qj.mono_right (zy.trans yJ))
      seg5U seg3U (fun z hz => by have := hZdeg z hz; omega)).2
    omega
  -- Now |Y| ≤ 4, so |W| ≥ 11 > 10 = m.
  have hWge11 : 11 ≤ W.card := by omega
  -- Structural characterization of every `x ∈ W2 \ D2`: deg_B = 1, deg_R = 2, N_R ⊆ T.
  have w2_clean : ∀ x ∈ W2 \ D2, (P.filter (B.Adj x)).card = 1 ∧ (P.filter (R.Adj x)).card = 2 := by
    intro x hx; obtain ⟨hxW2, hxD2⟩ := mem_sdiff.mp hx
    have hxB0 : (P.filter (B.Adj x)).card ≠ 0 := fun h0 =>
      hxD2 (mem_inter.mpr ⟨mem_filter.mpr ⟨sdiff_subset (w2W hxW2), Or.inl h0⟩, hxW2⟩)
    have hB := hB1 x (w2W hxW2)
    have hG := hW2_G2 x hxW2
    have hcnt := f.c.count (Finset.disjoint_right.mp f.pj (sdiff_subset (w2W hxW2)))
    omega
  -- Key W2-W2 lemma: an R-edge `x - y` in `W2 \ D2` forces `N_R(x, P) = N_R(y, P)` and
  -- every pair `h1 ≠ h2 ∈ D1` to miss the same vertex `p0 ∈ N_R(x, P)`.
  have w2_edge_forces : ∀ x ∈ W2 \ D2, ∀ y ∈ W2 \ D2, R.Adj x y →
      ∀ h1 ∈ D1, ∀ h2 ∈ D1, h1 ≠ h2 →
        ∃ p0 ∈ P.filter (R.Adj x) ∩ P.filter (R.Adj y), ¬ R.Adj h1 p0 ∧ ¬ R.Adj h2 p0 := by
    intro x hx y hy eR h1 hh1 h2 hh2 h12
    have hxW2 := (mem_sdiff.mp hx).1
    have hyW2 := (mem_sdiff.mp hy).1
    have hxD1 : x ∉ D1 := fun h => (mem_sdiff.mp hxW2).2 (mem_inter.mp h).2
    have hyD1 : y ∉ D1 := fun h => (mem_sdiff.mp hyW2).2 (mem_inter.mp h).2
    have killPair : ∀ k1 ∈ D1, ∀ k2 ∈ D1, k1 ≠ k2 →
        ∀ a1 ∈ P.filter (R.Adj x) ∩ P.filter (R.Adj k1),
        ∀ a3 ∈ P.filter (R.Adj k2) ∩ P.filter (R.Adj y), a1 ≠ a3 → False := by
      intro k1 hk1 k2 hk2 hk12 a1 ha1 a3 ha3 ha13
      have i2 : 3 ≤ (P.filter (R.Adj k1) ∩ P.filter (R.Adj k2)).card := by
        have := inter_card_ge (filter_subset (R.Adj k1) P) (filter_subset (R.Adj k2) P)
        have := degD1 k1 hk1; have := degD1 k2 hk2; omega
      obtain ⟨a2, ha2, ha21, ha23⟩ := pickTwo i2 a1 a3
      have hk1x : k1 ≠ x := fun e => hxD1 (e ▸ hk1)
      have hk2x : k2 ≠ x := fun e => hxD1 (e ▸ hk2)
      have hk1y : k1 ≠ y := fun e => hyD1 (e ▸ hk1)
      have hk2y : k2 ≠ y := fun e => hyD1 (e ▸ hk2)
      exact f.c.noR (c7_of_two_helpers (f.pj.mono_right sdiff_subset)
        (w2W hxW2) (w2W hyW2) (d1W hk1) (d1W hk2) eR.ne hk1x.symm hk2x.symm hk1y.symm hk2y.symm hk12
        (mem_filter.mp (mem_inter.mp ha1).1).1 (mem_filter.mp (mem_inter.mp ha2).1).1
        (mem_filter.mp (mem_inter.mp ha3).1).1 ha21.symm ha23 ha13
        (mem_filter.mp (mem_inter.mp ha1).1).2 (mem_filter.mp (mem_inter.mp ha1).2).2.symm
        (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
        (mem_filter.mp (mem_inter.mp ha3).1).2 (mem_filter.mp (mem_inter.mp ha3).2).2.symm eR.symm)
    have nonemp : ∀ z ∈ W2 \ D2, ∀ k ∈ D1, 1 ≤ (P.filter (R.Adj z) ∩ P.filter (R.Adj k)).card := by
      intro z hz k hk
      have := inter_card_ge (filter_subset (R.Adj z) P) (filter_subset (R.Adj k) P)
      have := (w2_clean z hz).2; have := degD1 k hk; omega
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (nonemp x hx h1 hh1))
    obtain ⟨b, hb⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (nonemp y hy h2 hh2))
    have hab : a = b := by
      by_contra hne
      exact killPair h1 hh1 h2 hh2 h12 a ha b (by rwa [inter_comm]) hne
    subst b
    -- Since |N_R(x)| = 2 and `a ∈ N_R(x)`, pick the other vertex `p1 ∈ N_R(x) \ {a}`.
    obtain ⟨p1, hp1, hp1a⟩ := pickOne (by rw [(w2_clean x hx).2]) a
    have hp1_nh1 : ¬ R.Adj h1 p1 := by
      intro e1
      exact killPair h1 hh1 h2 hh2 h12 p1 (mem_inter.mpr ⟨hp1, mem_filter.mpr ⟨(mem_filter.mp hp1).1, e1⟩⟩)
        a (by rwa [inter_comm]) hp1a
    -- Similarly pick `p2 ∈ N_R(y) \ {a}`, which h2 must miss.
    obtain ⟨p2, hp2, hp2a⟩ := pickOne (by rw [(w2_clean y hy).2]) a
    have hp2_nh2 : ¬ R.Adj h2 p2 := by
      intro e2
      exact killPair h1 hh1 h2 hh2 h12 a ha p2
        (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp2).1, e2⟩, hp2⟩) hp2a.symm
    -- Show `p1 = p2` (if `p1 ≠ p2`, then h2 sees p1 and h1 sees p2, killing via `(h2, h1)`!).
    have hp12 : p1 = p2 := by
      by_contra hne
      have h1_p2 : R.Adj h1 p2 := by
        by_contra hn
        have hsub : P.filter (R.Adj h1) ⊆ (P.erase p1).erase p2 := by
          intro q hq; obtain ⟨hqP, h1q⟩ := mem_filter.mp hq
          exact mem_erase.mpr ⟨fun e => hn (e ▸ h1q), mem_erase.mpr ⟨fun e => hp1_nh1 (e ▸ h1q), hqP⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp hp2).1⟩),
          card_erase_of_mem (mem_filter.mp hp1).1, np] at hle
        have := degD1 h1 hh1; omega
      have h2_p1 : R.Adj h2 p1 := by
        by_contra hn
        have hsub : P.filter (R.Adj h2) ⊆ (P.erase p2).erase p1 := by
          intro q hq; obtain ⟨hqP, h2q⟩ := mem_filter.mp hq
          exact mem_erase.mpr ⟨fun e => hn (e ▸ h2q), mem_erase.mpr ⟨fun e => hp2_nh2 (e ▸ h2q), hqP⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne, (mem_filter.mp hp1).1⟩),
          card_erase_of_mem (mem_filter.mp hp2).1, np] at hle
        have := degD1 h2 hh2; omega
      exact killPair h2 hh2 h1 hh1 h12.symm p1
        (mem_inter.mpr ⟨hp1, mem_filter.mpr ⟨(mem_filter.mp hp1).1, h2_p1⟩⟩)
        p2 (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp2).1, h1_p2⟩, hp2⟩) hne
    exact ⟨p1, mem_inter.mpr ⟨hp1, hp12 ▸ hp2⟩, hp1_nh1, hp12 ▸ hp2_nh2⟩
  -- Since |W| ≥ 11 > 10 = m, `W` is not R-independent, so `W2 \ D2` has an R-edge `u - v`.
  have hasEdge : ∃ u ∈ W2 \ D2, ∃ v ∈ W2 \ D2, R.Adj u v := by
    by_contra! hno
    have hW_eq : W = U ∪ (W2 \ D2) := by
      ext x; simp only [U, W2, D2, mem_union, mem_sdiff, mem_inter]
      constructor
      · intro hx; by_cases h1 : x ∈ W1
        · exact Or.inl (Or.inl h1)
        · by_cases hD : x ∈ D
          · exact Or.inl (Or.inr ⟨hD, hx, h1⟩)
          · exact Or.inr ⟨⟨hx, h1⟩, fun h => hD h.1⟩
      · rintro ((h1 | ⟨_, hx, _⟩) | ⟨⟨hx, _⟩, _⟩)
        · exact w1W h1
        · exact hx
        · exact hx
    have indW : IsIndep R W := by
      rw [hW_eq]
      exact indep_union indU hno fun a ha b hb e => noCross b hb a ha e.symm
    have hWle := f.c.maxR _ indW; omega
  obtain ⟨u, hu, v, hv, euv⟩ := hasEdge
  -- Extract the unique `p0 ∈ N_R(u, P) ∩ N_R(v, P)` missed by EVERY `h ∈ D1`, plus `a ∈ N_R(u, P) \ {p0}`
  -- and `c ∈ T \ {a, p0}` (`B.Adj u c`).
  obtain ⟨h0, hh0, h0', hh0', hh0ne⟩ := Finset.one_lt_card.mp (by omega : 1 < D1.card)
  obtain ⟨p0, hp0, hp0_h0, _⟩ := w2_edge_forces u hu v hv euv h0 hh0 h0' hh0' hh0ne
  have hp0u : p0 ∈ P.filter (R.Adj u) := (mem_inter.mp hp0).1
  have hp0P : p0 ∈ P := (mem_filter.mp hp0u).1
  have hall_miss : ∀ h ∈ D1, ¬ R.Adj h p0 := by
    intro h hh
    by_cases heq : h = h0
    · exact heq ▸ hp0_h0
    · obtain ⟨p1, hp1, hp1_h, hp1_h0⟩ := w2_edge_forces u hu v hv euv h hh h0 hh0 heq
      have hp1eq : p1 = p0 := by
        by_contra hne
        have hsub : P.filter (R.Adj h0) ⊆ (P.erase p0).erase p1 := by
          intro q hq; obtain ⟨hqP, h0q⟩ := mem_filter.mp hq
          exact mem_erase.mpr ⟨fun e => hp1_h0 (e ▸ h0q), mem_erase.mpr ⟨fun e => hp0_h0 (e ▸ h0q), hqP⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne, (mem_filter.mp (mem_inter.mp hp1).1).1⟩),
          card_erase_of_mem hp0P, np] at hle
        have := degD1 h0 hh0; omega
      exact hp1eq ▸ hp1_h
  have hall_D1 : ∀ h ∈ D1, ∀ p ∈ P, p ≠ p0 → R.Adj h p := by
    intro h hh p hpP pp0
    by_contra hn
    have hsub : P.filter (R.Adj h) ⊆ (P.erase p0).erase p := by
      intro q hq; obtain ⟨hqP, hqR⟩ := mem_filter.mp hq
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hqR), mem_erase.mpr ⟨fun e => hall_miss h hh (e ▸ hqR), hqP⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨pp0, hpP⟩), card_erase_of_mem hp0P, np] at hle
    have := degD1 h hh; omega
  obtain ⟨a, ha, hap0⟩ := pickOne (by rw [(w2_clean u hu).2]) p0
  have haP : a ∈ P := (mem_filter.mp ha).1
  have huR_a : R.Adj u a := (mem_filter.mp ha).2
  have huR_p0 : R.Adj u p0 := (mem_filter.mp hp0u).2
  have hU_W2_card : U.card + (W2 \ D2).card = W.card := by
    have hd : Disjoint U (W2 \ D2) := by
      rw [Finset.disjoint_left]; intro x hxU hxWD
      obtain ⟨hxW2, hxD2⟩ := mem_sdiff.mp hxWD
      rcases mem_union.mp hxU with hxW1 | hxD2'
      · exact (mem_sdiff.mp hxW2).2 hxW1
      · exact hxD2 hxD2'
    have hun : U ∪ (W2 \ D2) = W := by
      ext x; simp only [U, W2, D2, mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro ((h1 | ⟨_, hx, _⟩) | ⟨⟨hx, _⟩, _⟩)
        · exact w1W h1
        · exact hx
        · exact hx
      · intro hx; by_cases h1 : x ∈ W1
        · exact Or.inl (Or.inl h1)
        · by_cases hD : x ∈ D
          · exact Or.inl (Or.inr ⟨hD, hx, h1⟩)
          · exact Or.inr ⟨⟨hx, h1⟩, fun h => hD h.1⟩
    rw [← card_union_of_disjoint hd, hun]
  -- Build `U' = insert u U` (R-independent, with 5-vertex segments on `P ∪ U'`).
  let U' := insert u U
  have huU : u ∉ U := by
    intro h; rcases mem_union.mp h with h1 | h2
    · exact (mem_sdiff.mp (mem_sdiff.mp hu).1).2 h1
    · exact (mem_sdiff.mp hu).2 h2
  have u'W : U' ⊆ W := insert_subset (w2W (mem_sdiff.mp hu).1) uW
  have indU' : IsIndep R U' := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU
    · exact e.ne rfl
    · exact noCross x hu y hyU e
    · exact noCross y hu x hxU e.symm
    · exact indU x hxU y hyU e
  have hU'card : U'.card = U.card + 1 := card_insert_of_notMem huU
  have hU'le10 : U'.card ≤ 10 := by rw [← hm]; exact f.c.maxR _ indU'
  have seg5U' : ∀ x ∈ U', ∀ y ∈ U', x ≠ y → Segment R (P ∪ U') 5 x y := by
    have fromU : ∀ y ∈ U, Segment R (P ∪ U') 5 u y := by
      intro y hy
      obtain ⟨h, hh, hhy⟩ := pickOne (by omega : 2 ≤ D1.card) y
      have hhu : h ≠ u := fun e => huU (e ▸ d1U hh)
      have i2 : 2 ≤ (P.filter (R.Adj h) ∩ P.filter (R.Adj y)).card := by
        have := inter_card_ge (filter_subset (R.Adj h) P) (filter_subset (R.Adj y) P)
        have := degD1 h hh; have := degU y hy; omega
      obtain ⟨a2, ha2, ha2a⟩ := pickOne i2 a
      exact seg5_of_helper (f.pj.mono_right (u'W.trans sdiff_subset))
        (mem_insert_self u U) (mem_insert_of_mem hy) (mem_insert_of_mem (d1U hh))
        (fun e => huU (e ▸ hy)) hhu.symm hhy haP (mem_filter.mp (mem_inter.mp ha2).1).1 ha2a.symm
        huR_a (hall_D1 h hh a haP hap0).symm
        (mem_filter.mp (mem_inter.mp ha2).1).2 (mem_filter.mp (mem_inter.mp ha2).2).2.symm
    intro x hx y hy xy
    rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU
    · exact (xy rfl).elim
    · exact fromU y hyU
    · obtain ⟨hn, g, g0, g4, hg, hinj, hadj⟩ := fromU x hxU
      refine ⟨by omega, fun i => g (4 - i), by simp [g4], by simp [g0],
        fun i hi => hg (4 - i) (by omega),
        fun i j hi hj eq => by have := hinj (4 - i) (4 - j) (by omega) (by omega) eq; omega,
        fun i hi => by
          dsimp only
          rw [show 4 - i = 3 - i + 1 by omega, show 4 - (i + 1) = 3 - i by omega]
          exact (hadj (3 - i) (by omega)).symm⟩
    · exact (seg5U x hxU y hyU xy).mono (union_subset_union Subset.rfl (subset_insert u U))
  -- Now eliminate `(U.card = 9 ∧ 2 ≤ Y.card)` and `(U.card = 8 ∧ 3 ≤ Y.card)`, forcing `5 ≤ (W2 \ D2).card`.
  have hW2D2_ge5 : 5 ≤ (W2 \ D2).card := by
    by_cases hU9 : U.card = 9
    · by_cases hY2 : 2 ≤ Y.card
      · exfalso
        have hfew := clique5_few_ge3 f.c.noG f.cq nq (f.qj.mono_right yJ)
        have hpos : 0 < (Y \ Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card := by
          have := card_sdiff_add_card_eq_card (filter_subset (fun z => 3 ≤ (Q.filter (G.Adj z)).card) Y)
          omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        obtain ⟨hzY, hzN⟩ := mem_sdiff.mp hz
        have hG2 : (Q.filter (G.Adj z)).card ≤ 2 := by
          by_contra! h; exact hzN (mem_filter.mpr ⟨hzY, h⟩)
        have hR3 : 2 ≤ (Q.filter (R.Adj z)).card := by
          have := f.c.count_two (f.qj.mono_right yJ) indQY hzY; omega
        have hzPU' : z ∉ P ∪ U' := by
          intro h; rcases mem_union.mp h with hP | hU'
          · exact Finset.disjoint_left.mp f.pj hP (yJ hzY)
          · exact (mem_sdiff.mp (u'W hU')).2 hzY
        exact deficit_elim_d0 f.c.noR f.c.maxR indU' f.redQ (by omega)
          (dqW.mono_left (union_subset_union Subset.rfl u'W)) hzPU' seg5U' hR3
      · omega
    · have hU8 : U.card = 8 := by omega
      have hUeqD : U = D := (eq_of_subset_of_card_le dU (by omega)).symm
      by_cases hY3 : 3 ≤ Y.card
      · exfalso
        have haT : a ∈ T := hW2_Rsub u (mem_sdiff.mp hu).1 ha
        have hU_a : ∀ y ∈ U, R.Adj y a := by
          intro y hy
          have hyD : y ∈ D := hUeqD ▸ hy
          by_cases hy1 : y ∈ W1
          · exact hall_D1 y (mem_inter.mpr ⟨hyD, hy1⟩) a haP hap0
          · exact hD2_comp y (mem_inter.mpr ⟨hyD, mem_sdiff.mpr ⟨dW hyD, hy1⟩⟩) a haT
        have seg3U' : ∀ x ∈ U', ∀ y ∈ U', x ≠ y → Segment R (P ∪ U') 3 x y := by
          intro x hx y hy xy
          rcases mem_insert.mp hx with hxu | hxU <;> rcases mem_insert.mp hy with hyu | hyU
          · exact (xy (hxu.trans hyu.symm)).elim
          · rw [hxu]
            exact seg3_of_common (f.pj.mono_right (u'W.trans sdiff_subset))
              (mem_insert_self u U) (mem_insert_of_mem hyU) (hxu ▸ xy) haP huR_a (hU_a y hyU).symm
          · rw [hyu]
            exact seg3_of_common (f.pj.mono_right (u'W.trans sdiff_subset))
              (mem_insert_of_mem hxU) (mem_insert_self u U) (hyu ▸ xy) haP (hU_a x hxU) huR_a.symm
          · exact (seg3U x hxU y hyU xy).mono (union_subset_union Subset.rfl (subset_insert u U))
        have hfew := clique5_few_ge3 f.c.noG f.cq nq (f.qj.mono_right yJ)
        let Z := Y \ Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)
        have zy : Z ⊆ Y := sdiff_subset
        have hZcard : Y.card ≤ Z.card + 1 := by
          have := card_sdiff_add_card_eq_card (filter_subset (fun z => 3 ≤ (Q.filter (G.Adj z)).card) Y)
          change Z.card + (Y.filter (fun z => 3 ≤ (Q.filter (G.Adj z)).card)).card = Y.card at this
          omega
        have dZ : Disjoint (P ∪ U') Z := disjoint_union_left.mpr
          ⟨f.pj.mono_right (zy.trans yJ), sdiff_disjoint.mono u'W zy⟩
        have hle := (deficit_elim (d := 1) f.c.noR f.c.maxR indU' f.redQ (by omega)
          (dqW.mono_left (union_subset_union Subset.rfl u'W)) dZ (f.qj.mono_right (zy.trans yJ))
          seg5U' seg3U' fun z hz => by
            obtain ⟨hzY, hzN⟩ := mem_sdiff.mp hz
            have hG2 : (Q.filter (G.Adj z)).card ≤ 2 := by
              by_contra! h; exact hzN (mem_filter.mpr ⟨hzY, h⟩)
            have := f.c.count_two (f.qj.mono_right yJ) indQY hzY; omega).2
        omega
      · omega
  -- Now `5 ≤ (W2 \ D2).card`. Show EVERY `x ∈ W2 \ D2` has `R.Adj x a ∧ R.Adj x p0`!
  obtain ⟨cu, hcu⟩ := card_pos.mp (by rw [(w2_clean u hu).1]; omega : 0 < _)
  obtain ⟨hcuP, uBcu⟩ := mem_filter.mp hcu
  have hall_ap0 : ∀ x ∈ W2 \ D2, R.Adj x a ∧ R.Adj x p0 := by
    intro x hx
    by_cases hxu : x = u
    · exact hxu ▸ ⟨huR_a, huR_p0⟩
    obtain ⟨bx, hbx⟩ := card_pos.mp (by rw [(w2_clean x hx).1]; omega : 0 < _)
    obtain ⟨hbxP, xBbx⟩ := mem_filter.mp hbx
    have hbx_eq : bx = cu := by
      by_contra hne
      have hnotG : ¬ G.Adj x u := indG_W2 x (mem_sdiff.mp hx).1 u (mem_sdiff.mp hu).1
      have hnotB : ¬ B.Adj x u := fun eB =>
        l.no_blue_bridge f.c.noB f.pq (by omega) (by omega)
          (by simp [Finset.disjoint_right.mp f.pj (sdiff_subset (w2W (mem_sdiff.mp hx).1)),
            Finset.disjoint_right.mp f.qj (sdiff_subset (w2W (mem_sdiff.mp hx).1))])
          (by simp [Finset.disjoint_right.mp f.pj (sdiff_subset (w2W (mem_sdiff.mp hu).1)),
            Finset.disjoint_right.mp f.qj (sdiff_subset (w2W (mem_sdiff.mp hu).1))])
          eB hbxP hcuP hne xBbx uBcu
      have hR : R.Adj x u := ((f.c.cover x u hxu).resolve_right (fun h => h.elim hnotB hnotG))
      -- `R.Adj x u` forces `N_R(x, P) = N_R(u, P)`? Wait: even directly, `x` and `u` share `p0`
      -- and we check `bx ∉ {a, p0}`!
      have hbxT : bx ∈ T := by
        refine mem_sdiff.mpr ⟨hbxP, fun hS0 => ?_⟩
        exact f.c.bg x bx ⟨xBbx, (mem_filter.mp ((hW2_S0 x (mem_sdiff.mp hx).1).symm ▸ hS0)).2⟩
      have hcuT : cu ∈ T := by
        refine mem_sdiff.mpr ⟨hcuP, fun hS0 => ?_⟩
        exact f.c.bg u cu ⟨uBcu, (mem_filter.mp ((hW2_S0 u (mem_sdiff.mp hu).1).symm ▸ hS0)).2⟩
      have haT : a ∈ T := hW2_Rsub u (mem_sdiff.mp hu).1 ha
      have hp0T : p0 ∈ T := hW2_Rsub u (mem_sdiff.mp hu).1 hp0u
      have hcu_ne_a : cu ≠ a := fun e => f.c.rb u cu ⟨e ▸ huR_a, uBcu⟩
      have hcu_ne_p0 : cu ≠ p0 := fun e => f.c.rb u cu ⟨e ▸ huR_p0, uBcu⟩
      -- Since `bx ∈ T \ {cu}` and `T = {a, p0, cu}`, `bx = a ∨ bx = p0`.
      -- In either case `x` is R-adjacent to `cu` (not `bx`, not in `S0`), and `cu ≠ p0`, `a ≠ p0`, `cu ≠ a`!
      have hxRcu : R.Adj x cu := by
        refine f.c.red (apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp hx).1)) hcuP) ?_ ?_
        · intro eB
          have hsub : ({bx, cu} : Finset V) ⊆ P.filter (B.Adj x) := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_filter.mpr ⟨hbxP, xBbx⟩
            · exact mem_filter.mpr ⟨hcuP, eB⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne]), card_singleton, (w2_clean x hx).1] at hle
          omega
        · intro eG
          exact (mem_sdiff.mp hcuT).2 (hW2_S0 x (mem_sdiff.mp hx).1 ▸ mem_filter.mpr ⟨hcuP, eG⟩)
      obtain ⟨s1, hs1⟩ := card_pos.mp (by rw [hW2_G2 w0 hw0]; omega : 0 < S0.card)
      have hs1P : s1 ∈ P := (filter_subset _ _) hs1
      have hs1_ne_p0 : s1 ≠ p0 := fun e => (mem_sdiff.mp hp0T).2 (e ▸ hs1)
      have hs1_ne_a : s1 ≠ a := fun e => (mem_sdiff.mp haT).2 (e ▸ hs1)
      have hs1_ne_cu : s1 ≠ cu := fun e => (mem_sdiff.mp hcuT).2 (e ▸ hs1)
      have hxD1 : x ∉ D1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_inter.mp h).2
      have huD1 : u ∉ D1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_inter.mp h).2
      exact f.c.noR (c7_of_two_helpers (f.pj.mono_right sdiff_subset)
        (w2W (mem_sdiff.mp hx).1) (w2W (mem_sdiff.mp hu).1) (d1W hh0) (d1W hh0')
        hxu (fun e => hxD1 (e ▸ hh0)) (fun e => hxD1 (e ▸ hh0'))
        (fun e => huD1 (e ▸ hh0)) (fun e => huD1 (e ▸ hh0')) hh0ne
        hcuP hs1P haP hs1_ne_cu.symm hs1_ne_a hcu_ne_a
        hxRcu (hall_D1 h0 hh0 cu hcuP hcu_ne_p0).symm
        (hall_D1 h0 hh0 s1 hs1P hs1_ne_p0) (hall_D1 h0' hh0' s1 hs1P hs1_ne_p0).symm
        (hall_D1 h0' hh0' a haP hap0) huR_a.symm hR.symm)
    subst bx
    have hxB : ∀ p ∈ P, B.Adj x p → p = cu := fun p hp eB => by
      by_contra hne
      have hsub : ({p, cu} : Finset V) ⊆ P.filter (B.Adj x) := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact mem_filter.mpr ⟨hp, eB⟩
        · exact mem_filter.mpr ⟨hcuP, xBbx⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne]), card_singleton, (w2_clean x hx).1] at hle; omega
    have hcu_ne_a : cu ≠ a := fun e => f.c.rb u cu ⟨e ▸ huR_a, uBcu⟩
    have hcu_ne_p0 : cu ≠ p0 := fun e => f.c.rb u cu ⟨e ▸ huR_p0, uBcu⟩
    refine ⟨f.c.red (apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp hx).1)) haP)
        (fun eB => hcu_ne_a (hxB a haP eB).symm)
        (fun eG => (mem_sdiff.mp (hW2_Rsub u (mem_sdiff.mp hu).1 ha)).2
          (hW2_S0 x (mem_sdiff.mp hx).1 ▸ mem_filter.mpr ⟨haP, eG⟩)),
      f.c.red (apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp hx).1)) hp0P)
        (fun eB => hcu_ne_p0 (hxB p0 hp0P eB).symm)
        (fun eG => (mem_sdiff.mp (hW2_Rsub u (mem_sdiff.mp hu).1 hp0u)).2
          (hW2_S0 x (mem_sdiff.mp hx).1 ▸ mem_filter.mpr ⟨hp0P, eG⟩))⟩
  -- Extract R-K_4 `K ⊆ W2 \ D2` using `exists_r_k4_of_5`.
  have hnoI3 : ∀ x1 ∈ W2 \ D2, ∀ x2 ∈ W2 \ D2, ∀ x3 ∈ W2 \ D2,
      x1 ≠ x2 → x2 ≠ x3 → x1 ≠ x3 → R.Adj x1 x2 ∨ R.Adj x2 x3 ∨ R.Adj x1 x3 := by
    intro x1 hx1 x2 hx2 x3 hx3 h12 h23 h13
    by_contra! hno
    let T3 : Finset V := {x1, x2, x3}
    have hT3sub : T3 ⊆ W2 \ D2 := by
      intro x hx; simp only [T3, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT3card : T3.card = 3 := by
      simp only [T3]; rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have indT3 : IsIndep R T3 := by
      intro x hx y hy e; simp only [T3, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact e.ne rfl
      · exact hno.1 e
      · exact hno.2.2 e
      · exact hno.1 e.symm
      · exact e.ne rfl
      · exact hno.2.1 e
      · exact hno.2.2 e.symm
      · exact hno.2.1 e.symm
      · exact e.ne rfl
    have dUT3 : Disjoint U T3 := by
      rw [Finset.disjoint_left]; intro x hxU hxT3
      have hxWD := hT3sub hxT3
      rcases mem_union.mp hxU with hxW1 | hxD2
      · exact (mem_sdiff.mp (mem_sdiff.mp hxWD).1).2 hxW1
      · exact (mem_sdiff.mp hxWD).2 hxD2
    have indUT3 : IsIndep R (U ∪ T3) :=
      indep_union indU indT3 fun x hx y hy e => noCross y (hT3sub hy) x hx e.symm
    have hle := f.c.maxR _ indUT3
    rw [card_union_of_disjoint dUT3, hT3card] at hle; omega
  have hnoP23 : ∀ x1 ∈ W2 \ D2, ∀ x2 ∈ W2 \ D2, ∀ x3 ∈ W2 \ D2, ∀ x4 ∈ W2 \ D2, ∀ x5 ∈ W2 \ D2,
      [x1, x2, x3, x4, x5].Nodup → ¬ (R.Adj x1 x2 ∧ R.Adj x3 x4 ∧ R.Adj x4 x5) := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 x5 hx5 hnd ⟨e12, e34, e45⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hnd
    have neP : ∀ z ∈ W2 \ D2, z ≠ a ∧ z ≠ p0 := fun z hz =>
      ⟨apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp hz).1)) haP,
       apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp hz).1)) hp0P⟩
    have hnd7 : [a, x1, x2, p0, x3, x4, x5].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(neP x1 hx1).1.symm, (neP x2 hx2).1.symm, hap0, (neP x3 hx3).1.symm,
          (neP x4 hx4).1.symm, (neP x5 hx5).1.symm⟩,
        ⟨h12, (neP x1 hx1).2, h13, h14, h15⟩,
        ⟨(neP x2 hx2).2, h23, h24, h25⟩,
        ⟨(neP x3 hx3).2.symm, (neP x4 hx4).2.symm, (neP x5 hx5).2.symm⟩,
        ⟨h34, h35⟩, h45⟩
    exact f.c.noR (has_c7_of_nodup a x1 x2 p0 x3 x4 x5 hnd7
      (hall_ap0 x1 hx1).1.symm e12 (hall_ap0 x2 hx2).2
      (hall_ap0 x3 hx3).2.symm e34 e45 (hall_ap0 x5 hx5).1)
  obtain ⟨K, hKW2, hKcard, clRK⟩ := exists_r_k4_of_5 hW2D2_ge5 hnoI3 hnoP23
  -- Double count `crossEdges R Q K`: ≤ 5 from Q, ≥ 9 from K!
  have hQ_le1 : ∀ q ∈ Q, degIn R K q ≤ 1 := by
    intro q hq
    by_contra! h2
    obtain ⟨v0, hv0, v1, hv1, h01⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hv0K, qv0⟩ := mem_filter.mp hv0
    obtain ⟨hv1K, qv1⟩ := mem_filter.mp hv1
    have hKrem : 2 ≤ (K \ {v0, v1}).card := by
      have hsub : ({v0, v1} : Finset V) ⊆ K := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [h01]), card_singleton, hKcard]
    obtain ⟨v2, hv2, v3, hv3, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ {v0, v1}).card)
    obtain ⟨hv2K, hv2N⟩ := mem_sdiff.mp hv2
    obtain ⟨hv3K, hv3N⟩ := mem_sdiff.mp hv3
    simp only [mem_insert, mem_singleton, not_or] at hv2N hv3N
    have nePQ : ∀ z ∈ K, z ≠ a ∧ z ≠ p0 ∧ z ≠ q := fun z hz =>
      ⟨apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp (hKW2 hz)).1)) haP,
       apart f.pj.symm (sdiff_subset (w2W (mem_sdiff.mp (hKW2 hz)).1)) hp0P,
       apart f.qj.symm (sdiff_subset (w2W (mem_sdiff.mp (hKW2 hz)).1)) hq⟩
    have hqa : q ≠ a := apart f.pq.symm hq haP
    have hqp0 : q ≠ p0 := apart f.pq.symm hq hp0P
    have hnd7 : [q, v0, a, v2, p0, v3, v1].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(nePQ v0 hv0K).2.2.symm, hqa, (nePQ v2 hv2K).2.2.symm, hqp0,
          (nePQ v3 hv3K).2.2.symm, (nePQ v1 hv1K).2.2.symm⟩,
        ⟨(nePQ v0 hv0K).1, Ne.symm hv2N.1, (nePQ v0 hv0K).2.1, Ne.symm hv3N.1, h01⟩,
        ⟨(nePQ v2 hv2K).1.symm, hap0, (nePQ v3 hv3K).1.symm, (nePQ v1 hv1K).1.symm⟩,
        ⟨(nePQ v2 hv2K).2.1, h23, hv2N.2⟩,
        ⟨(nePQ v3 hv3K).2.1.symm, (nePQ v1 hv1K).2.1.symm⟩,
        hv3N.2⟩
    exact f.c.noR (has_c7_of_nodup q v0 a v2 p0 v3 v1 hnd7
      qv0 (hall_ap0 v0 (hKW2 hv0K)).1 (hall_ap0 v2 (hKW2 hv2K)).1.symm
      (hall_ap0 v2 (hKW2 hv2K)).2 (hall_ap0 v3 (hKW2 hv3K)).2.symm
      (clRK v3 hv3K v1 hv1K hv3N.2) qv1.symm)
  have hupper : crossEdges R Q K ≤ 5 := by
    rw [crossEdges_eq_sum_deg]
    calc ∑ q ∈ Q, degIn R K q ≤ ∑ _q ∈ Q, 1 := sum_le_sum hQ_le1
      _ = Q.card := by simp
      _ = 5 := nq
  have hKJ : K ⊆ J := hKW2.trans (sdiff_subset.trans (w2W.trans sdiff_subset))
  have hfewK := clique5_few_ge3 f.c.noG f.cq nq (f.qj.mono_right hKJ)
  let Kgood := K \ K.filter (fun x => 3 ≤ (Q.filter (G.Adj x)).card)
  have hKgood_card : 3 ≤ Kgood.card := by
    have := card_sdiff_add_card_eq_card (filter_subset (fun x => 3 ≤ (Q.filter (G.Adj x)).card) K)
    change Kgood.card + (K.filter (fun x => 3 ≤ (Q.filter (G.Adj x)).card)).card = K.card at this
    omega
  have hKgood_deg : ∀ x ∈ Kgood, 3 ≤ degIn R Q x := by
    intro x hx; obtain ⟨hxK, hxN⟩ := mem_sdiff.mp hx
    have hG2 : (Q.filter (G.Adj x)).card ≤ 2 := by
      by_contra! h; exact hxN (mem_filter.mpr ⟨hxK, h⟩)
    have hnotGP : ¬ Good B G P x := by
      have h1 := (w2_clean x (hKW2 hxK)).1
      have h2 := hW2_G2 x (mem_sdiff.mp (hKW2 hxK)).1
      rintro (h0 | ⟨_, h0⟩) <;> omega
    have hGQ : Good B G Q x := (f.good_either (by omega) (by omega) l x (hKJ hxK)).resolve_left hnotGP
    have hcnt := f.c.count (Finset.disjoint_right.mp f.qj (hKJ hxK))
    change 3 ≤ (Q.filter (R.Adj x)).card
    rcases hGQ with h0 | ⟨h1, h0⟩ <;> omega
  have hlower : 9 ≤ crossEdges R K Q := by
    rw [crossEdges_eq_sum_deg]
    have h1 : ∑ x ∈ Kgood, degIn R Q x ≤ ∑ x ∈ K, degIn R Q x :=
      sum_le_sum_of_subset sdiff_subset
    have h2 : ∑ _x ∈ Kgood, 3 ≤ ∑ x ∈ Kgood, degIn R Q x := sum_le_sum hKgood_deg
    simp only [sum_const, smul_eq_mul] at h2
    omega
  rw [crossEdges_comm] at hlower
  omega

/-- Live `(5, 5)`: orient by `good_side_D1` and call `elim_live_55_oriented`. -/
private lemma elim_live_55 {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (np : P.card = 5) (nq : Q.card = 5) {s : V} (l : Live B P Q s) : False := by
  have hm : m = 10 := by have := f.size; omega
  have hJ : J.card = 15 := by have := f.total; omega
  rcases good_side_D1 f (by omega) (by omega) (by omega) l with hP | hQ
  · exact elim_live_55_oriented f np nq l hP
  · exact elim_live_55_oriented f.flip nq np l.flip hQ

/-- Eliminate any frame with `Q.card ≤ P.card ≤ 6` and `10 ≤ m`. -/
private lemma eliminate_frame {V : Type} [Fintype V] {R B G : SimpleGraph V} {m : ℕ}
    {P Q J : Finset V} (f : Frame R B G m P Q J)
    (hm : 10 ≤ m) (hle : Q.card ≤ P.card) (hP6 : P.card ≤ 6) : False := by
  obtain ⟨s, hs, hstar⟩ := f.star
  have hcore : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := fun p hp q hq ps qs =>
    (f.cross hp hq).resolve_right fun e => (hstar p hp q hq e).elim ps qs
  by_cases hL : s ∈ P → ∃ q ∈ Q, B.Adj s q
  · by_cases hR : s ∈ Q → ∃ p ∈ P, B.Adj p s
    · have live : Live B P Q s := ⟨hcore, hL, hR⟩
      have := f.size
      by_cases hP : P.card = 6
      · by_cases hQ6 : Q.card = 6
        · exact elim_live_66 f hP hQ6 live
        · by_cases hQ5 : Q.card = 5
          · exact elim_live_65 f hP hQ5 live
          · exact elim_live_64 f hP (by omega) live
      · exact elim_live_55 f (by omega) (by omega) live
    · obtain ⟨hsQ, noneQ⟩ := Classical.not_imp.mp hR
      push Not at noneQ
      -- `s ∈ Q` has no `B`-neighbor in `P`, so `insert s P` is a `G`-clique of size `|P| + 1 ≤ 6`.
      have hfm := f.flip.move hsQ (fun q hq p hp e => (hstar p hp q hq e.symm).symm)
        (fun p hp e => noneQ p hp e.symm)
      have hP1le6 : (insert s P).card ≤ 6 := C11Stability.clique_bound (k := 3) (by omega) f.c.noG hfm.cp
      rw [card_insert_of_notMem (Finset.disjoint_right.mp f.pq hsQ)] at hP1le6
      have := f.size
      have hP5 : P.card = 5 := by omega
      have hQ5 : Q.card = 5 := by omega
      -- `hfm` is a universal `(6, 4)` frame with center `s ∈ insert s P`!
      have hstar' : ∀ p ∈ insert s P, ∀ q ∈ Q.erase s, G.Adj p q → p = s ∨ q = s := by
        intro p hp q hq e
        rcases mem_insert.mp hp with rfl | hpP
        · exact Or.inl rfl
        · obtain ⟨qs, qQ⟩ := mem_erase.mp hq
          exact (hstar p hpP q qQ e).elim (fun h => (apart f.pq hpP hsQ h).elim)
            (fun h => (qs h).elim)
      exact elim_univ_64 hfm
        (by rw [card_insert_of_notMem (Finset.disjoint_right.mp f.pq hsQ)]; omega)
        (by rw [card_erase_of_mem hsQ]; omega)
        (mem_insert_self s P) hstar' (fun q hq e => f.iq s hsQ q (mem_of_mem_erase hq) e)
  · obtain ⟨hsP, noneP⟩ := Classical.not_imp.mp hL
    push Not at noneP
    -- `s ∈ P` has no `B`-neighbor in `Q`, so `insert s Q` is a `G`-clique of size `|Q| + 1 ≤ 6`.
    have hfm := f.move hsP hstar noneP
    have hQ1le6 : (insert s Q).card ≤ 6 := C11Stability.clique_bound (k := 3) (by omega) f.c.noG hfm.cp
    rw [card_insert_of_notMem (Finset.disjoint_left.mp f.pq hsP)] at hQ1le6
    have := f.size
    by_cases hP6' : P.card = 6
    · by_cases hQ5 : Q.card = 5
      · exact elim_univ_65 f hP6' hQ5 hsP hstar noneP
      · exact elim_univ_64 f hP6' (by omega) hsP hstar noneP
    · -- `(5, 5)` universal: move `s` to `Q`, giving universal `(6, 4)`.
      have hstar' : ∀ p ∈ insert s Q, ∀ q ∈ P.erase s, G.Adj p q → p = s ∨ q = s := by
        intro p hp q hq e
        rcases mem_insert.mp hp with rfl | hpQ
        · exact Or.inl rfl
        · obtain ⟨qs, qP⟩ := mem_erase.mp hq
          exact (hstar q qP p hpQ e.symm).elim (fun h => (qs h).elim)
            (fun h => (apart f.pq hsP hpQ h.symm).elim)
      exact elim_univ_64 hfm
        (by rw [card_insert_of_notMem (Finset.disjoint_left.mp f.pq hsP)]; omega)
        (by rw [card_erase_of_mem hsP]; omega)
        (mem_insert_self s Q) hstar' (fun q hq e => f.ip s hsP q (mem_of_mem_erase hq) e)

end C7Bridge

/-! ## Section 6: Main Strong Bridge Theorem `α(c) ≤ 9` on `K_{25}` -/

theorem c7_strong_bridge_alpha_le_9
    (c : Fin 3 → SimpleGraph (Fin 25))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c)
    (hfree : ∀ i : Fin 3, ¬ (cycleGraph 7 ⊑ c i))
    (col : Fin 3) (I : Finset (Fin 25))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c col).Adj u v) :
    I.card ≤ 9 := by
  by_contra! h10
  -- Maximize independent-set size over ALL three colors simultaneously.
  let cand : Finset (Fin 3 × Finset (Fin 25)) :=
    Finset.univ.filter fun p => C7Bridge.IsIndep (c p.1) p.2
  have hne : cand.Nonempty := ⟨(col, I), mem_filter.mpr ⟨mem_univ _, hind⟩⟩
  obtain ⟨⟨col0, I0⟩, hmem, hmax⟩ := Finset.exists_max_image cand (fun p => p.2.card) hne
  have hind0 : C7Bridge.IsIndep (c col0) I0 := (mem_filter.mp hmem).2
  have hm10 : 10 ≤ I0.card := le_trans h10 (hmax (col, I) (mem_filter.mpr ⟨mem_univ _, hind⟩))
  have hbound : ∀ i : Fin 3, C7Bridge.AlphaBound (c i) I0.card := fun i S hS =>
    hmax (i, S) (mem_filter.mpr ⟨mem_univ _, hS⟩)
  obtain ⟨hcov, hdisj⟩ := (isEdgeColouring_top_iff c).mp hcol
  -- Pick the two other colors distinct from `col0`.
  let col1 : Fin 3 := ⟨(col0.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let col2 : Fin 3 := ⟨(col0.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hne01 : col0 ≠ col1 := by
    intro h; have := congrArg Fin.val h; dsimp only [col1] at this; omega
  have hne02 : col0 ≠ col2 := by
    intro h; have := congrArg Fin.val h; dsimp only [col2] at this; omega
  have hne12 : col1 ≠ col2 := by
    intro h; have := congrArg Fin.val h; dsimp only [col1, col2] at this; omega
  have htri : ∀ i : Fin 3, i = col0 ∨ i = col1 ∨ i = col2 := by
    intro i
    by_cases h0 : i.val = col0.val
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : i.val = (col0.val + 1) % 3
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp only [col2]; omega)))
  have hC : C7Bridge.Colors (c col0) (c col1) (c col2) I0.card :=
    { cover := fun x y ne => by
        obtain ⟨i, hi⟩ := hcov x y ne
        rcases htri i with rfl | rfl | rfl
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      rb := hdisj col0 col1 hne01
      rg := hdisj col0 col2 hne02
      bg := hdisj col1 col2 hne12
      noR := hfree col0
      noB := hfree col1
      noG := hfree col2
      maxR := hbound col0
      maxB := hbound col1
      maxG := hbound col2 }
  obtain ⟨P, Q, hPQ, hPQeq, hQleP, hP6, hside⟩ :=
    C7Bridge.stability_on hm10 (hfree col1) (hfree col2)
      (fun x hx y hy ne => (hC.cover x y ne).resolve_left (hind0 x hx y hy))
      (hdisj col1 col2 hne12)
  let J : Finset (Fin 25) := Finset.univ \ I0
  have hPQeq' : P ∪ Q = I0 := by
    ext x; have := Finset.ext_iff.mp hPQeq x; simpa only [mem_union] using this
  have hPI : P ⊆ I0 := hPQeq' ▸ subset_union_left
  have hQI : Q ⊆ I0 := hPQeq' ▸ subset_union_right
  have hSize : P.card + Q.card = I0.card := by rw [← card_union_of_disjoint hPQ, hPQeq']
  have hTotal : I0.card + J.card = 25 := by
    have := card_sdiff_add_card_eq_card (subset_univ I0)
    simp only [card_univ, Fintype.card_fin] at this
    change I0.card + (Finset.univ \ I0).card = 25
    omega
  have hdisjJI : Disjoint J I0 := sdiff_disjoint
  rcases hside with ⟨iP, iQ, cP, cQ, star⟩ | ⟨iP, iQ, cP, cQ, star⟩
  · exact C7Bridge.eliminate_frame
      ⟨hC, hPQ, hdisjJI.symm.mono_left hPI, hdisjJI.symm.mono_left hQI,
       hSize, hTotal, hPQeq.symm ▸ hind0, iP, iQ, cP, cQ, star⟩ hm10 hQleP hP6
  · exact C7Bridge.eliminate_frame
      ⟨hC.swapBG, hPQ, hdisjJI.symm.mono_left hPI, hdisjJI.symm.mono_left hQI,
       hSize, hTotal, hPQeq.symm ▸ hind0, iP, iQ, cP, cQ, star⟩ hm10 hQleP hP6


end R3OddSmall

