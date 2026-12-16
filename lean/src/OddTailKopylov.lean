import OddTailBridge

/-!
# OddTailKopylov — General Kopylov (1977) & General Erdős–Gallai Cycle and Path Theorems

Proved from first principles on top of `OddTailBridge.path_lemma_k`:
1. `kopylov_2conn`: for `k ≥ 2`, any 2-connected graph on `n ≥ 2k + 1` vertices with no cycle
   of length `≥ 2k + 1` has at most `max(h₁(n, k), h₂(n, k))` edges (hence `≤ fg k n`).
2. `erdos_gallai_cycle`: for all `c ≥ 2`, any graph on `S` with no cycle of length `> c`
   satisfies `2 * edges G S ≤ c * (S.card - 1)`.
3. `erdos_gallai_path`: for all `r ≥ 2`, any graph on `S` with `(r - 2) * S.card < 2 * edges G S`
   contains a simple path on `r` vertices (`r - 1` edges).
-/

open SimpleGraph Finset
open scoped Classical

namespace OddTail556
namespace Kopylov
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

section Saturation
variable {W : Type} {H : SimpleGraph W} {r : ℕ} {x y : W} {P : List W}

/-- `H` contains no simple cycle of length `≥ r`. -/
def ShortR (H : SimpleGraph W) (r : ℕ) : Prop :=
  ∀ n, r ≤ n → ∀ f : Fin n → W,
    Function.Injective f → (∀ i, H.Adj (f i) (f (step i))) → False

/-- A simple `x, y`-path in `H` on at least `r` vertices (`r ≥ 1`). -/
def PathR (H : SimpleGraph W) (r : ℕ) (P : List W) (x y : W) : Prop :=
  IsSimplePath H P ∧ ∃ h : r ≤ P.length ∧ 0 < P.length,
    P[0]'h.2 = x ∧ P[P.length - 1]'(by omega) = y

lemma PathR.rev (p : PathR H r P x y) : PathR H r P.reverse y x := by
  obtain ⟨hp, ⟨hl, hpos⟩, hx, hy⟩ := p
  refine ⟨isSimplePath_reverse hp, ⟨by rw [List.length_reverse]; omega, by rw [List.length_reverse]; exact hpos⟩, ?_, ?_⟩
  · simpa [List.getElem_reverse] using hy
  · rw [List.getElem_reverse]
    convert hx using 2
    simp [List.length_reverse]

lemma PathR.prepend (p : PathR H r P x y) {z : W} (h : H.Adj z x) (hz : z ∉ P) :
    PathR H r (z :: P) z y := by
  obtain ⟨⟨nd, ch⟩, ⟨hl, hpos⟩, hx, hy⟩ := p
  refine ⟨⟨List.nodup_cons.mpr ⟨hz, nd⟩, ?_⟩, ⟨by simp; omega, by simp⟩, rfl, ?_⟩
  · cases P with
    | nil => simp at hpos
    | cons a t =>
      change a = x at hx
      exact List.isChain_cons_cons.mpr ⟨hx.symm ▸ h, ch⟩
  · simp only [List.length_cons, Nat.add_sub_cancel]
    have h1 : (z :: P)[P.length] = (z :: P)[P.length - 1 + 1]'(by simp; omega) := by congr 1; omega
    rw [h1, List.getElem_cons_succ]; exact hy

private lemma step_shiftR {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : step i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  rw [Fin.val_one', Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)]

lemma path_of_extensionR (hr : 3 ≤ r) (hs : ShortR H r) (h : ¬ ShortR (H ⊔ SimpleGraph.edge x y) r) :
    ∃ P, PathR H r P x y := by
  unfold ShortR at h
  push Not at h
  obtain ⟨n, hn, f, fi, fa, _⟩ := h
  have : NeZero n := ⟨by omega⟩
  have bad : ∃ i, ¬ H.Adj (f i) (f (step i)) := by
    by_contra! ha
    exact hs _ hn f fi ha
  obtain ⟨i, hi⟩ := bad
  let g : Fin n → W := fun j => f (step i + j)
  have gi : Function.Injective g := fun _ _ he => add_left_cancel (fi he)
  let z : Fin n := ⟨n - 1, by omega⟩
  have end_eq : step i + z = i := by
    rw [step_shiftR (by omega), add_assoc, show (1 : Fin n) + z = 0 by
      apply Fin.ext
      change ((1 : Fin n).val + (n - 1)) % n = 0
      rw [Fin.val_one', Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega),
        show 1 + (n - 1) = n by omega, Nat.mod_self], add_zero]
  have ae : (SimpleGraph.edge x y).Adj (g z) (g 0) := by
    dsimp [g]
    rw [end_eq, add_zero]
    exact (fa i).resolve_left hi
  have pa : PathR H r (List.ofFn g) (g 0) (g z) := by
    refine ⟨⟨List.nodup_ofFn.mpr gi, ?_⟩, ⟨by simpa, by simp; omega⟩, ?_, ?_⟩
    · rw [isChain_iff_get]
      intro j hj
      rw [List.length_ofFn] at hj
      let u : Fin n := ⟨j, by omega⟩
      let v : Fin n := ⟨j + 1, hj⟩
      have e : step (step i + u) = step i + v := by
        rw [step_shiftR (by omega), add_assoc, ← step_shiftR (by omega)]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj))
      have a := fa (step i + u)
      rw [e] at a
      simp only [List.getElem_ofFn]
      change H.Adj (g u) (g v)
      apply Or.resolve_right a
      change ¬ (SimpleGraph.edge x y).Adj (g u) (g v)
      have p : g u ≠ g z := gi.ne (by simp [u, z]; omega)
      have q : g u ≠ g 0 ∨ g v ≠ g z := by
        by_cases hj0 : j = 0
        · exact .inr (gi.ne (by simp [v, z]; omega))
        · exact .inl (gi.ne (by intro eq; have := congrArg Fin.val eq; simp [u, hj0] at this))
      rw [SimpleGraph.edge_adj] at ae ⊢
      intro hbad
      have rev : g u = g z ∨ g u = g 0 ∧ g v = g z := by
        rcases ae.1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
          rcases hbad.1 with ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩ <;> simp only [e₁, e₂, e₃, e₄] <;> tauto
      obtain ⟨r', s'⟩ := rev.resolve_left p
      exact q.elim (fun h => h r') (fun h => h s')
    · simp only [List.getElem_ofFn]
      exact congrArg g (Fin.ext rfl)
    · simp only [List.getElem_ofFn, List.length_ofFn]
      exact congrArg g (Fin.ext rfl)
  rcases (SimpleGraph.edge_adj _ _ _ _).mp ae with ⟨⟨e, b⟩ | ⟨e, b⟩, _⟩
  · exact ⟨_, e ▸ b ▸ pa.rev⟩
  · exact ⟨_, e ▸ b ▸ pa⟩

def SaturatedR (H : SimpleGraph W) (r : ℕ) : Prop :=
  ShortR H r ∧ ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ P, PathR H r P x y

lemma saturateR [Fintype W] [DecidableEq W] (hr : 3 ≤ r) (hs : ShortR H r) :
    ∃ K : SimpleGraph W, H ≤ K ∧ SaturatedR K r := by
  classical
  obtain ⟨K, hk, sk, mx⟩ := (Set.toFinite {K : SimpleGraph W | ShortR K r}).exists_le_maximal
    (show H ∈ {K : SimpleGraph W | ShortR K r} from hs)
  refine ⟨K, hk, sk, fun x y ne na => path_of_extensionR hr sk ?_⟩
  intro sh
  have h : K ⊔ SimpleGraph.edge x y ≤ K := mx sh le_sup_left
  exact na (h (.inr (by simp [SimpleGraph.edge_adj, ne])))

lemma two_mono {K : SimpleGraph W} (h : H ≤ K) (hc : IsTwoConnected H) :
    IsTwoConnected K := by
  have up (P : List W) (hp : IsSimplePath H P) : IsSimplePath K P :=
    ⟨hp.1, (isChain_iff_get _).mpr fun i hi => h ((isChain_iff_get P).mp hp.2 i hi)⟩
  constructor
  · intro x y
    obtain ⟨P, p, e⟩ := hc.1 x y
    exact ⟨P, up _ p, e⟩
  · intro z x y xz yz
    obtain ⟨P, p, e⟩ := hc.2 z x y xz yz
    exact ⟨P, up _ p, e⟩

end Saturation

section CoreBound
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

def Core (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (d : ℕ) : Prop :=
  ∀ x ∈ A, d ≤ deg H A x

lemma joinedR {r : ℕ} (hr : 3 ≤ r) (sat : SaturatedR H r) (hc : IsTwoConnected H)
    {A B : Finset W} {a b : ℕ} (ha : Core H A a) (hb : Core H B b) (h : r ≤ a + b)
    (u : W) (hu : u ∈ A) (v : W) (hv : v ∈ B) (hne : u ≠ v) : H.Adj u v := by
  classical
  by_contra na
  obtain ⟨P, p⟩ := sat.2 _ _ hne na
  let lens := (range (Fintype.card W + 1)).filter fun n =>
    ∃ L : List W, L.length = n ∧ ∃ x ∈ A, ∃ y ∈ B, PathR H r L x y
  have mem (L : List W) (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (q : PathR H r L x y) :
      L.length ∈ lens := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, L, rfl, x, hx, y, hy, q⟩
    have le := card_le_univ L.toFinset
    rw [List.toFinset_card_of_nodup q.1.1] at le
    omega
  obtain ⟨n, hn, mx⟩ := lens.exists_max_image id ⟨_, mem _ _ hu _ hv p⟩
  obtain ⟨L, rfl, x, hx, y, hy, q⟩ := (mem_filter.mp hn).2
  have h₁ : a ≤ deg H L.toFinset x := by
    apply (ha x hx).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz, adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, adj⟩
    by_contra out
    have lt := mx _ (mem _ z hz y hy (q.prepend adj.symm out))
    simp at lt
  have h₂ : b ≤ deg H L.toFinset y := by
    apply (hb y hy).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz, adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, adj⟩
    by_contra out
    have lt := mx _ (mem _ x hx z hz (q.rev.prepend adj.symm (by simpa)).rev)
    simp at lt
  obtain ⟨lp, ⟨hl, _⟩, rfl, rfl⟩ := q
  obtain ⟨C, c, cl⟩ := path_lemma_k hc lp (by omega) hr (h.trans (Nat.add_le_add h₁ h₂))
  exact sat.1 _ (by omega) C.get (List.nodup_iff_injective_get.mp c.2.1) c.2.2

lemma min_twoR (hn : 3 ≤ Fintype.card W) (hc : IsTwoConnected H) : Core H univ 2 := by
  intro x _
  have avoid (y : W) (ne : x ≠ y) : ∃ z, z ≠ y ∧ H.Adj x z := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (univ \ ({x, y} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ne]; omega)
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hu
    obtain ⟨L, lp, ly, ln, lx, lu⟩ := hc.2 y x u ne hu.2
    cases L with
    | nil => contradiction
    | cons w L =>
      cases L with
      | nil => simp at lx lu; exact (hu.1 (lu.symm.trans lx)).elim
      | cons z L =>
        change w = x at lx
        subst w
        exact ⟨z, fun e => ly (by simp [e]), (List.isChain_cons_cons.mp lp.2).1⟩
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  obtain ⟨u, _, au⟩ := avoid w (mem_erase.mp hw).1.symm
  obtain ⟨v, ne, av⟩ := avoid u au.ne
  have sub : ({v, u} : Finset W) ⊆ univ.filter (H.Adj x) := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  exact (card_pair ne).symm.le.trans (card_le_card sub)

lemma no_coreR {t : ℕ} (ht : 1 ≤ t) (no : ∀ C, Core H C t → C.card = 0)
    (A : Finset W) (ha : t - 1 ≤ A.card) :
    2 * edges H A ≤ 2 * (t - 1) * A.card - t * (t - 1) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [← hn]
    by_cases he : A.card = t - 1
    · have h := complete_bound H A
      rw [he] at h ⊢
      have hsq : (t - 1) * (t - 1 - 1) + t * (t - 1) = 2 * (t - 1) * (t - 1) := by
        by_cases ht1 : t = 1
        · subst ht1; simp
        · have h1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          have h2 : ((t - 1 - 1 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
          zify; rw [h1, h2]; ring
      omega
    have non : ¬ Core H A t := fun h => by have := no A h; omega
    unfold Core at non
    push Not at non
    obtain ⟨x, hx, d⟩ := non
    have eq := card_erase_of_mem hx
    have prev := ih (A.erase x).card (by omega) _ (by omega) rfl
    rw [erase_edges H hx]
    have hmul : 2 * (t - 1) * A.card = 2 * (t - 1) * (A.erase x).card + 2 * (t - 1) := by
      have : A.card = (A.erase x).card + 1 := by omega
      rw [this]; ring
    have hge : t * (t - 1) ≤ 2 * (t - 1) * (A.erase x).card := by
      by_cases ht1 : t = 1
      · subst ht1; simp
      · have hle : t ≤ 2 * (A.erase x).card := by omega
        have : t * (t - 1) ≤ (2 * (A.erase x).card) * (t - 1) := Nat.mul_le_mul_right (t - 1) hle
        linarith
    omega

lemma missesR {t : ℕ} {C : Finset W} (hc : Core H C t) (mx : ∀ A, Core H A t → A.card ≤ C.card)
    (lo : t ≤ C.card) (y : W) (hy : y ∉ C) : ∃ x ∈ C, ¬ H.Adj x y := by
  by_contra! ha
  have old : C ⊆ insert y C := subset_insert y C
  have more : Core H (insert y C) t := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · apply lo.trans
      exact card_le_card fun w hw => mem_filter.mpr ⟨old hw, (ha w hw).symm⟩
    exact (hc z hz).trans (deg_mono H old _)
  have h := mx _ more
  rw [card_insert_of_notMem hy] at h
  omega

lemma clique_sizeR {r : ℕ} (hr : 3 ≤ r) {C : Finset W} (sat : SaturatedR H r)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) : C.card < r := by
  by_contra! big
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq big
  let f : Fin r → W := fun i => ((equivFinOfCardEq size).symm i).val
  have fi : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq size).symm.injective
  have fm (i : Fin r) : f i ∈ C := sub (Subtype.prop _)
  exact sat.1 r le_rfl f fi (fun i => cl _ (fm _) _ (fm _) (fi.ne (by
    intro heq
    have hv := congrArg Fin.val heq
    change i.val = (i.val + 1) % r at hv
    by_cases hlast : i.val + 1 < r
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = r := by omega
      rw [this, Nat.mod_self] at hv; omega)))

lemma peel_to_coreR {C : Finset W} {a : ℕ} (hc : Core H C (a + 1))
    (limit : ∀ B, Core H B (a + 1) → B ⊆ C) (A : Finset W) (sub : C ⊆ A) :
    edges H A ≤ edges H C + a * (A.card - C.card) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases eq : A ⊆ C
    · rw [Subset.antisymm eq sub]; omega
    have h : ¬ Core H A (a + 1) := fun h => eq (limit A h)
    unfold Core at h
    push Not at h
    obtain ⟨x, hx, d⟩ := h
    have xo : x ∉ C := fun m => d.not_ge ((hc x m).trans (deg_mono H sub x))
    have sub' : C ⊆ A.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => xo (e ▸ hy), sub hy⟩
    have ca := card_erase_of_mem hx
    have pos := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
    have prev := ih (A.erase x).card (by omega) _ sub' rfl
    have sz := card_le_card sub'
    rw [erase_edges H hx, show n - C.card = ((A.erase x).card - C.card) + 1 by omega,
      Nat.mul_add, Nat.mul_one]
    omega

/-- **Unified 2-connected Kopylov core theorem for any forbidden threshold `r ≥ 3`:**
Either `2 * edges H univ ≤ 2 * (t - 1) * n - t * (t - 1)` (where `t = (r + 1) / 2`),
OR there exists `a` with `2 ≤ a ≤ t - 1` such that
`2 * edges H univ ≤ (r - a) * (r - a - 1) + 2 * a * (n - (r - a))`. -/
theorem kopylov_core_dichotomy {r : ℕ} (hr : 3 ≤ r) (hn : r ≤ Fintype.card W)
    (hc : IsTwoConnected H) (hs : ShortR H r) :
    let t := (r + 1) / 2
    2 * edges H univ ≤ 2 * (t - 1) * Fintype.card W - t * (t - 1) ∨
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ t - 1 ∧
      2 * edges H univ ≤ (r - a) * (r - a - 1) + 2 * a * (Fintype.card W - (r - a)) := by
  classical
  obtain ⟨K, hk, sat⟩ := saturateR hr hs
  have mono : edges H univ ≤ edges K univ := by
    have hord : orderedEdgesIn H univ ≤ orderedEdgesIn K univ :=
      card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hk (mem_filter.mp hp).2⟩
    rw [← double, ← double] at hord
    omega
  have hcK : IsTwoConnected K := two_mono hk hc
  let t := (r + 1) / 2
  have ht2 : r ≤ t + t := by omega
  have ht1 : 1 ≤ t := by omega
  let sets := (univ : Finset (Finset W)).filter fun A => Core K A t
  have em : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _, by simp [Core]⟩
  obtain ⟨C, mem, maxC⟩ := sets.exists_max_image card ⟨_, em⟩
  have core := (mem_filter.mp mem).2
  have mx (A : Finset W) (h : Core K A t) : A.card ≤ C.card :=
    maxC A (mem_filter.mpr ⟨mem_univ _, h⟩)
  by_cases zero : C.card = 0
  · left
    have no (A : Finset W) (h : Core K A t) : A.card = 0 := by have := mx _ h; omega
    have hno := no_coreR ht1 no univ (by rw [card_univ]; omega)
    rw [card_univ] at hno
    exact (Nat.mul_le_mul_left 2 mono).trans hno
  · have lo : t + 1 ≤ C.card := by
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      have h := (core x hx).trans (deg_le_pred K hx)
      omega
    have cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y :=
      joinedR hr sat hcK core core ht2
    have hi : C.card < r := clique_sizeR hr sat cl
    have highC : Core K C (C.card - 1) := by
      intro x hx
      rw [← card_erase_of_mem hx]
      exact card_le_card fun y hy => mem_filter.mpr ⟨mem_of_mem_erase hy,
        cl x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
    have limit : ∀ B, Core K B (r + 1 - C.card) → B ⊆ C := by
      intro B hb y hy
      by_contra yo
      obtain ⟨x, hx, na⟩ := missesR core mx (by omega) y yo
      exact na (joinedR hr sat hcK highC hb (by omega) x hx y hy (fun e => yo (e ▸ hx)))
    have lt_r1 : C.card ≤ r - 2 := by
      by_contra! h
      have heq : r + 1 - C.card = 2 := by omega
      rw [heq] at limit
      have hsub := card_le_card (limit univ (min_twoR (by omega) hcK))
      rw [card_univ] at hsub
      omega
    right
    let a := r - C.card
    have ha2 : 2 ≤ a := by omega
    have hat : a ≤ t - 1 := by omega
    have ha_core : Core K C (a + 1) := fun x hx => (show a + 1 ≤ t by omega).trans (core x hx)
    have hlim : ∀ B, Core K B (a + 1) → B ⊆ C := by
      have : a + 1 = r + 1 - C.card := by omega
      rwa [this]
    have hpeel := peel_to_coreR ha_core hlim univ (subset_univ _)
    have hcb := complete_bound K C
    rw [card_univ] at hpeel
    have hCeq : C.card = r - a := by omega
    rw [hCeq] at hpeel hcb
    refine ⟨a, ha2, hat, ?_⟩
    have h2 : 2 * edges K univ ≤ 2 * edges K C + 2 * a * (Fintype.card W - (r - a)) := by
      have := Nat.mul_le_mul_left 2 hpeel
      rw [Nat.mul_add, ← Nat.mul_assoc] at this
      exact this
    omega

/-- **General Kopylov (1977) for `C_{2k+1}+`-free 2-connected graphs (`k ≥ 2`)**:
`edges H univ ≤ fg k n`! -/
theorem kopylov_2conn_le_fg {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ Fintype.card W)
    (hc : IsTwoConnected H) (hs : ShortR H (2 * k + 1)) :
    edges H univ ≤ fg k (Fintype.card W) := by
  have hdich := kopylov_core_dichotomy (r := 2 * k + 1) (by omega) hn hc hs
  dsimp only at hdich
  have ht : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [ht] at hdich
  set n := Fintype.card W
  have hfg1 := fg_ge_kopylov1 hk hn
  have hfg2 := fg_ge_kopylov2 hk hn
  rcases hdich with h1 | ⟨a, ha2, hak, ha_bd⟩
  · -- Branch 1: `2 * edges ≤ 2 * k * n - (k + 1) * k = 2 * h_1(n, k)`
    simp only [Nat.add_sub_cancel] at h1
    have h_even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      have hd : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (k - 1), by rw [hr]; ring⟩
        · have : k - 1 = 2 * r := by omega
          exact ⟨k * r, by rw [this]; ring⟩
      exact Nat.mul_div_cancel' hd
    have heq : 2 * k * n - (k + 1) * k = 2 * (k * (k - 1) / 2 + k * (n - k)) := by
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
      have hge : (k + 1) * k ≤ 2 * k * n := by nlinarith
      set c := k * (k - 1) / 2
      have hcZ : (2 : ℤ) * c = (k : ℤ) * ((k : ℤ) - 1) := by
        zify at h_even; rw [hk1] at h_even; exact h_even
      have hadd : 2 * (c + k * (n - k)) + (k + 1) * k = 2 * k * n := by
        zify; rw [hnk]; linarith
      omega
    omega
  · -- Branch 2: convex quadratic in `a ∈ [2, k]` bounded by `max(f(2), f(k))`!
    set f2 := (2 * k - 1) * (2 * k - 2) + 2 * 2 * (n - (2 * k - 1))
    set fk := (k + 1) * k + 2 * k * (n - (k + 1))
    set fa := (2 * k + 1 - a) * (2 * k + 1 - a - 1) + 2 * a * (n - (2 * k + 1 - a))
    have hconv : fa ≤ max f2 fk := by
      by_cases hk2 : k = 2
      · have : a = 2 := by omega
        subst hk2; subst this; exact le_max_left _ _
      · -- `(k - 2) * fa ≤ (k - a) * f2 + (a - 2) * fk`!
        have hineq : (k - 2) * fa ≤ (k - a) * f2 + (a - 2) * fk := by
          have ha_le : a ≤ k := by omega
          have h1 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          have h2 : ((k - a : ℕ) : ℤ) = (k : ℤ) - a := by omega
          have h3 : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
          have h4 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
          have h5 : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by omega
          have h6 : ((n - (2 * k - 1) : ℕ) : ℤ) = (n : ℤ) - (2 * k - 1) := by omega
          have h7 : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - (k + 1) := by omega
          have h8 : ((2 * k + 1 - a : ℕ) : ℤ) = 2 * (k : ℤ) + 1 - a := by omega
          have h9 : ((2 * k + 1 - a - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - a := by omega
          have h10 : ((n - (2 * k + 1 - a) : ℕ) : ℤ) = (n : ℤ) - (2 * k + 1 - a) := by omega
          have hfaZ : (fa : ℤ) = (2 * (k : ℤ) + 1 - a) * (2 * k - a) + 2 * a * (n - (2 * k + 1 - a)) := by
            dsimp only [fa]; zify; rw [h8, h9, h10]
          have hf2Z : (f2 : ℤ) = (2 * (k : ℤ) - 1) * (2 * k - 2) + 4 * (n - (2 * k - 1)) := by
            dsimp only [f2]; zify; rw [h4, h5, h6]; ring
          have hfkZ : (fk : ℤ) = ((k : ℤ) + 1) * k + 2 * k * (n - (k + 1)) := by
            dsimp only [fk]; zify; rw [h7]
          have hdiff : ((k : ℤ) - a) * f2 + ((a : ℤ) - 2) * fk - ((k : ℤ) - 2) * fa =
              3 * ((k : ℤ) - 2) * ((k : ℤ) - a) * ((a : ℤ) - 2) := by
            rw [hfaZ, hf2Z, hfkZ]; ring
          have hpos : (0 : ℤ) ≤ 3 * ((k : ℤ) - 2) * ((k : ℤ) - a) * ((a : ℤ) - 2) := by
            have : (2 : ℤ) ≤ a := by omega
            have : (a : ℤ) ≤ k := by omega
            have : (2 : ℤ) ≤ k := by omega
            positivity
          zify; rw [h1, h2, h3]; linarith
        have hmx : (k - a) * f2 + (a - 2) * fk ≤ (k - 2) * max f2 fk := by
          have h1 : (k - a) * f2 ≤ (k - a) * max f2 fk := Nat.mul_le_mul_left _ (le_max_left _ _)
          have h2 : (a - 2) * fk ≤ (a - 2) * max f2 fk := Nat.mul_le_mul_left _ (le_max_right _ _)
          have hsum : (k - a) * max f2 fk + (a - 2) * max f2 fk = (k - 2) * max f2 fk := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        have hk2pos : 0 < k - 2 := by omega
        exact Nat.le_of_mul_le_mul_left (hineq.trans hmx) hk2pos
    have hf2_le : f2 ≤ 2 * fg k n := by
      have hev : 2 * ((2 * k - 1) * (2 * k - 2) / 2) = (2 * k - 1) * (2 * k - 2) := by
        have : (2 * k - 1) * (2 * k - 2) = 2 * ((2 * k - 1) * (k - 1)) := by
          have : 2 * k - 2 = 2 * (k - 1) := by omega
          rw [this]; ring
        omega
      dsimp only [f2]; omega
    have hfk_le : fk ≤ 2 * fg k n := by
      have hev : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have hd : 2 ∣ k * (k - 1) := by
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (k - 1), by rw [hr]; ring⟩
          · have : k - 1 = 2 * r := by omega
            exact ⟨k * r, by rw [this]; ring⟩
        exact Nat.mul_div_cancel' hd
      have heq : fk = 2 * (k * (k - 1) / 2 + k * (n - k)) := by
        dsimp only [fk]
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
        have hnk1 : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - (k + 1) := by omega
        set c := k * (k - 1) / 2
        have hcZ : (2 : ℤ) * c = (k : ℤ) * ((k : ℤ) - 1) := by
          zify at hev; rw [hk1] at hev; exact hev
        zify; rw [hnk, hnk1]; linarith
      omega
    have hmax : max f2 fk ≤ 2 * fg k n := max_le hf2_le hfk_le
    omega

/-- **2-connected Erdős–Gallai Cycle Theorem (`c ≥ 2`)**:
if `H` is 2-connected on `n ≥ c + 1` vertices and has no cycle of length `> c`,
then `2 * edges H univ ≤ c * (n - 1)`. -/
theorem erdos_gallai_cycle_2conn {c : ℕ} (hc2 : 2 ≤ c) (hn : c + 1 ≤ Fintype.card W)
    (h2c : IsTwoConnected H) (hs : ShortR H (c + 1)) :
    2 * edges H univ ≤ c * (Fintype.card W - 1) := by
  have hdich := kopylov_core_dichotomy (r := c + 1) (by omega) hn h2c hs
  dsimp only at hdich
  set n := Fintype.card W
  set t := (c + 1 + 1) / 2
  rcases hdich with h1 | ⟨a, ha2, hat, ha_bd⟩
  · -- `2 * (t - 1) * n - t * (t - 1) ≤ c * (n - 1)`
    have hle : 2 * (t - 1) * n - t * (t - 1) ≤ c * (n - 1) := by
      have ht_le : 2 * (t - 1) ≤ c := by omega
      have hge : t * (t - 1) ≤ 2 * (t - 1) * n := by
        have : t ≤ 2 * n := by omega
        nlinarith
      have hadd : 2 * (t - 1) * n ≤ c * (n - 1) + t * (t - 1) := by
        have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        zify; rw [ht1, hn1]
        rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
        · have htm : t = m + 1 := by omega
          have : (c : ℤ) = 2 * m := by omega
          have : (t : ℤ) = m + 1 := by omega
          have : (1 : ℤ) ≤ m := by omega
          nlinarith
        · have htm : t = m + 1 := by omega
          have : (c : ℤ) = 2 * m + 1 := by omega
          have : (t : ℤ) = m + 1 := by omega
          have : (2 * m + 2 : ℤ) ≤ n := by omega
          nlinarith
      omega
    exact h1.trans hle
  · -- `2 ≤ a ≤ t - 1` (so `4 ≤ c` and `2 * a ≤ c`)
    have hc4 : 4 ≤ c := by omega
    have h2a : 2 * a ≤ c := by omega
    have hle : (c + 1 - a) * (c + 1 - a - 1) + 2 * a * (n - (c + 1 - a)) ≤ c * (n - 1) := by
      have h1 : ((c + 1 - a : ℕ) : ℤ) = (c : ℤ) + 1 - a := by omega
      have h2 : ((c + 1 - a - 1 : ℕ) : ℤ) = (c : ℤ) - a := by omega
      have h3 : ((n - (c + 1 - a) : ℕ) : ℤ) = (n : ℤ) - ((c : ℤ) + 1 - a) := by omega
      have h4 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      zify; rw [h1, h2, h3, h4]
      have hlin : (0 : ℤ) ≤ ((c : ℤ) - 2 * a) * ((n : ℤ) - (c + 1)) := by
        have : (0 : ℤ) ≤ (c : ℤ) - 2 * a := by omega
        have : (0 : ℤ) ≤ (n : ℤ) - (c + 1) := by omega
        positivity
      have hquad : (0 : ℤ) ≤ (2 * (c : ℤ) + 1) * a - 3 * a * a - c := by
        have hprod : (0 : ℤ) ≤ ((c : ℤ) - 2 * a) * ((a : ℤ) - 2) := by
          have : (0 : ℤ) ≤ (c : ℤ) - 2 * a := by omega
          have : (0 : ℤ) ≤ (a : ℤ) - 2 := by omega
          positivity
        have hrem : (0 : ℤ) ≤ ((c : ℤ) - 4) * ((a : ℤ) - 1) := by
          have : (0 : ℤ) ≤ (c : ℤ) - 4 := by omega
          have : (0 : ℤ) ≤ (a : ℤ) - 1 := by omega
          positivity
        nlinarith
      nlinarith
    exact ha_bd.trans hle

end CoreBound

/-! ## General Erdős–Gallai Cycle Theorem & Path Theorem (Arbitrary Graphs) -/

/-- **General Erdős–Gallai Cycle Theorem (`c ≥ 2`):**
Any finite graph on `S` with no cycle of length `> c` satisfies `2 * edges G S ≤ c * (S.card - 1)`. -/
theorem erdos_gallai_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {c : ℕ} (hc : 2 ≤ c)
    (hno : ∀ m, c + 1 ≤ m → ¬ HasC G S m) :
    2 * edges G S ≤ c * (S.card - 1) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← hn]
    by_cases hsmall : S.card ≤ c
    · have hcb := complete_bound G S
      have : S.card * (S.card - 1) ≤ c * (S.card - 1) := Nat.mul_le_mul_right _ hsmall
      omega
    · by_cases h2c : TwoOn G S
      · let H : SimpleGraph S := G.comap Subtype.val
        have hs : ShortR H (c + 1) := by
          intro m hm f fi fa
          exact hno m hm ⟨Subtype.val ∘ f, Subtype.val_injective.comp fi,
            fun i => (f i).prop, fa⟩
        have hbd := erdos_gallai_cycle_2conn hc (by rw [Fintype.card_coe]; omega) h2c hs
        rw [on_all, Fintype.card_coe, ← on_image G Subtype.val Subtype.val_injective, image_val] at hbd
        exact hbd
      · obtain ⟨A, hAS, B, hBS, hA2, hB2, hAlt, hBlt, hsum, hedges⟩ := separate (by omega) h2c
        have hA := ih A.card (by omega) (fun m hm hcA => hno m hm (hcA.mono hAS)) rfl
        have hB := ih B.card (by omega) (fun m hm hcB => hno m hm (hcB.mono hBS)) rfl
        have hadd : c * (A.card - 1) + c * (B.card - 1) = c * (S.card - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega

/-- **General Erdős–Gallai Path Theorem (`r ≥ 2`, arbitrary possibly disconnected graphs):**
If `(r - 2) * S.card < 2 * edges G S`, then `G[S]` contains a simple path on `r` vertices
(`r - 1` edges). -/
theorem erdos_gallai_path {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {r : ℕ} (hr : 2 ≤ r)
    (he : (r - 2) * S.card < 2 * edges G S) :
    HasPathVerts G S r := by
  by_cases hr2 : r = 2
  · subst hr2
    have hpos : 0 < orderedEdgesIn G S := by rw [← double G S]; omega
    obtain ⟨⟨u, v⟩, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hmem
    refine ⟨[u, v], ⟨by simp [hadj.ne], by simp [hadj]⟩, ?_, rfl⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · -- `r ≥ 3`: Adjoin a universal apex vertex `none : Option S`!
    by_contra hnoP
    let H : SimpleGraph (Option S) :=
      { Adj := fun a b => match a, b with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some x, some y => G.Adj x.val y.val
        symm := ⟨by
          intro a b hab
          cases a <;> cases b <;> first | exact hab | exact hab.symm⟩
        loopless := ⟨by
          intro a ha
          cases a with
          | none => exact ha
          | some x => exact G.loopless.irrefl x.val ha⟩ }
    -- Show `H` has no cycle of length `≥ r + 1`!
    have hnoC : ∀ m, r + 1 ≤ m → ¬ HasC H univ m := by
      intro m hm ⟨f, cf⟩
      apply hnoP
      by_cases hnone : ∃ i : Fin m, f i = none
      · obtain ⟨i₀, hi₀⟩ := hnone
        -- Take the `r` vertices starting right after `i₀`: `i₀ + 1, ..., i₀ + r`!
        let g : Fin r → S := fun j =>
          match hval : f ⟨(i₀.val + 1 + j.val) % m, Nat.mod_lt _ (by omega)⟩ with
          | some x => x
          | none =>
            -- Impossible since `f` is injective and `f i₀ = none`!
            False.elim (by
              have heq := cf.inj (hval.trans hi₀.symm)
              have hv := congrArg Fin.val heq
              dsimp only at hv
              have hj : j.val < r := j.isLt
              have hlt : 1 + j.val < m := by omega
              by_cases hw : i₀.val + 1 + j.val < m
              · rw [Nat.mod_eq_of_lt hw] at hv; omega
              · have : (i₀.val + 1 + j.val) % m = i₀.val + 1 + j.val - m := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [this] at hv; omega)
        have hfg : ∀ j : Fin r, f ⟨(i₀.val + 1 + j.val) % m, Nat.mod_lt _ (by omega)⟩ = some (g j) := by
          intro j
          dsimp only [g]
          split
          · rename_i x hx; exact hx
          · rename_i hx; exfalso
            have heq := cf.inj (hx.trans hi₀.symm)
            have hv := congrArg Fin.val heq
            dsimp only at hv
            have hj : j.val < r := j.isLt
            by_cases hw : i₀.val + 1 + j.val < m
            · rw [Nat.mod_eq_of_lt hw] at hv; omega
            · have : (i₀.val + 1 + j.val) % m = i₀.val + 1 + j.val - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at hv; omega
        let L : List V := List.ofFn (fun j : Fin r => (g j).val)
        refine ⟨L, ⟨?_, ?_⟩, ?_, by simp [L]⟩
        · rw [List.nodup_ofFn]
          intro a b hab
          have habS : g a = g b := Subtype.ext hab
          have hfEq : f ⟨(i₀.val + 1 + a.val) % m, Nat.mod_lt _ (by omega)⟩ =
              f ⟨(i₀.val + 1 + b.val) % m, Nat.mod_lt _ (by omega)⟩ := by
            rw [hfg a, hfg b, habS]
          have hfin := congrArg Fin.val (cf.inj hfEq)
          dsimp only at hfin
          apply Fin.ext
          have ha := a.isLt; have hb := b.isLt
          by_cases hwa : i₀.val + 1 + a.val < m <;> by_cases hwb : i₀.val + 1 + b.val < m
          · rw [Nat.mod_eq_of_lt hwa, Nat.mod_eq_of_lt hwb] at hfin; omega
          · rw [Nat.mod_eq_of_lt hwa, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
          · rw [Nat.mod_eq_of_lt hwb, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
        · rw [isChain_iff_get]
          intro j hj
          rw [List.length_ofFn] at hj
          simp only [L, List.getElem_ofFn]
          let idx : Fin m := ⟨(i₀.val + 1 + j) % m, Nat.mod_lt _ (by omega)⟩
          have hstep : step idx = ⟨(i₀.val + 1 + (j + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            change ((i₀.val + 1 + j) % m + 1) % m = (i₀.val + 1 + (j + 1)) % m
            rw [Nat.mod_add_mod, show i₀.val + 1 + j + 1 = i₀.val + 1 + (j + 1) by omega]
          have hadjH := cf.adj idx
          rw [hstep, hfg ⟨j, by omega⟩, hfg ⟨j + 1, hj⟩] at hadjH
          exact hadjH
        · intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (g j).prop
      · push Not at hnone
        let g : Fin r → S := fun j =>
          match hval : f ⟨j.val, by omega⟩ with
          | some x => x
          | none => False.elim (hnone ⟨j.val, by omega⟩ hval)
        have hfg : ∀ j : Fin r, f ⟨j.val, by omega⟩ = some (g j) := by
          intro j
          dsimp only [g]
          split
          · rename_i x hx; exact hx
          · rename_i hx; exact False.elim (hnone ⟨j.val, by omega⟩ hx)
        let L : List V := List.ofFn (fun j : Fin r => (g j).val)
        refine ⟨L, ⟨?_, ?_⟩, ?_, by simp [L]⟩
        · rw [List.nodup_ofFn]
          intro a b hab
          have habS : g a = g b := Subtype.ext hab
          have hfEq : f ⟨a.val, by omega⟩ = f ⟨b.val, by omega⟩ := by rw [hfg a, hfg b, habS]
          have hfin := congrArg Fin.val (cf.inj hfEq)
          exact Fin.ext hfin
        · rw [isChain_iff_get]
          intro j hj
          rw [List.length_ofFn] at hj
          simp only [L, List.getElem_ofFn]
          let idx : Fin m := ⟨j, by omega⟩
          have hstep : step idx = ⟨j + 1, by omega⟩ := by
            apply Fin.ext
            change (j + 1) % m = j + 1
            exact Nat.mod_eq_of_lt (by omega)
          have hadjH := cf.adj idx
          rw [hstep, hfg ⟨j, by omega⟩, hfg ⟨j + 1, hj⟩] at hadjH
          exact hadjH
        · intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (g j).prop
    -- Apply `erdos_gallai_cycle` to `H` on `univ : Finset (Option S)`!
    have hEG := erdos_gallai_cycle (G := H) (S := univ) (c := r) (by omega) hnoC
    -- Compute `edges H univ = edges G S + S.card`!
    have hcardH : (univ : Finset (Option S)).card = S.card + 1 := by
      simp [Fintype.card_option, Fintype.card_coe]
    have hsplit := erase_edges H (A := (univ : Finset (Option S))) (x := none) (mem_univ none)
    have hdeg_none : deg H univ none = S.card := by
      have hfilt : (univ : Finset (Option S)).filter (H.Adj none) = univ.image (some : S → Option S) := by
        ext a
        cases a with
        | none => simp [H]
        | some x => simp [H]
      rw [deg, hfilt, card_image_of_injective _ (Option.some_injective S), card_univ, Fintype.card_coe]
    have herase_eq : (univ : Finset (Option S)).erase none = univ.image (some : S → Option S) := by
      ext a
      cases a with
      | none => simp
      | some x => simp
    have hedges_sub : edges H ((univ : Finset (Option S)).erase none) = edges G S := by
      rw [herase_eq, edges, image_edges H (some : S → Option S) (Option.some_injective S) univ]
      have hord : orderedEdgesIn (H.comap (some : S → Option S)) univ =
          orderedEdgesIn (G.comap (@Subtype.val V (· ∈ S))) univ := by
        unfold orderedEdgesIn; congr 1; ext ⟨a, b⟩; simp [H]
      rw [hord, ← image_edges G (@Subtype.val V (· ∈ S)) Subtype.val_injective univ, image_val]
      rfl
    rw [hcardH, hsplit, hdeg_none, hedges_sub, Nat.add_sub_cancel] at hEG
    have hmul : (r - 2) * S.card + 2 * S.card = r * S.card := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

end Kopylov

#print axioms Kopylov.kopylov_2conn_le_fg
#print axioms Kopylov.erdos_gallai_cycle
#print axioms Kopylov.erdos_gallai_path
end OddTail556
