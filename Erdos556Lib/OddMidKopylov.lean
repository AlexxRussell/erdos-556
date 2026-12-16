module

public import Erdos556Lib.OddMidBridge

@[expose] public section

/-!
# General Kopylov (1977) Circumference Bound and General Dirac Theorem

Proves from first principles in stock Lean 4.33.1:
1. `OddMid.kopylov`: For every `k ≥ 2`, every 2-connected graph on `t ≥ 2k + 1` vertices
   with circumference at most `2k` has at most
   `max ((2k - 1) * (2k - 2) / 2 + 2 * (t - 2k + 1)) (k * t - k * (k + 1) / 2)` edges.
2. `OddMid.dirac_bound`: For every `δ ≥ 2`, every 2-connected graph on `n ≥ 2δ` vertices
   with minimum degree at least `δ` has a cycle of length at least `2δ`.
-/

open SimpleGraph Finset

namespace OddMid
namespace Kopylov
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {W : Type} {H : SimpleGraph W} {x y : W} {P : List W}

def Short (c : ℕ) (H : SimpleGraph W) : Prop :=
  ∀ n, c ≤ n → ∀ f : Fin n → W,
    Function.Injective f → (∀ i, H.Adj (f i) (f (step i))) → False

def Path (c : ℕ) (H : SimpleGraph W) (P : List W) (x y : W) : Prop :=
  IsSimplePath H P ∧ ∃ h : max 1 c ≤ P.length, P[0]'(by omega) = x ∧ P[P.length - 1]'(by omega) = y

lemma Path.rev {c : ℕ} (p : Path c H P x y) : Path c H P.reverse y x := by
  obtain ⟨hp, hl, hx, hy⟩ := p
  refine ⟨isSimplePath_reverse hp, by rw [List.length_reverse]; omega, ?_, ?_⟩
  · simpa [List.getElem_reverse] using hy
  · rw [List.getElem_reverse]
    convert hx using 2
    simp [List.length_reverse]

lemma Path.prepend {c : ℕ} (p : Path c H P x y) {z : W}
    (h : H.Adj z x) (hz : z ∉ P) :
    Path c H (z :: P) z y := by
  obtain ⟨⟨nd, ch⟩, hl, hx, hy⟩ := p
  refine ⟨⟨List.nodup_cons.mpr ⟨hz, nd⟩, ?_⟩, by simp; omega, rfl, ?_⟩
  · cases P with
    | nil => simp at hl
    | cons a t =>
      change a = x at hx
      exact List.isChain_cons_cons.mpr ⟨hx.symm ▸ h, ch⟩
  · simp only [List.length_cons, Nat.add_sub_cancel]
    have h1 : (z :: P)[P.length] = (z :: P)[P.length - 1 + 1]'(by simp; omega) := by congr 1; omega
    rw [h1, List.getElem_cons_succ]; exact hy

private lemma step_shift {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : step i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  rw [show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)]

lemma path_of_extension {c : ℕ} (hc : 3 ≤ c) (hs : Short c H)
    (h : ¬ Short c (H ⊔ edge x y)) : ∃ P, Path c H P x y := by
  unfold Short at h
  push Not at h
  obtain ⟨n, hn, f, fi, fa, _⟩ := h
  have : NeZero n := ⟨by omega⟩
  have h1lt : 1 < n := by omega
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1lt
  have bad : ∃ i, ¬ H.Adj (f i) (f (step i)) := by
    by_contra! ha
    exact hs _ hn f fi ha
  obtain ⟨i, hi⟩ := bad
  let g : Fin n → W := fun j => f (step i + j)
  have gi : Function.Injective g := fun _ _ he => add_left_cancel (fi he)
  let z : Fin n := ⟨n - 1, by omega⟩
  have end_eq : step i + z = i := by
    rw [step_shift (by omega), add_assoc, show (1 : Fin n) + z = 0 by
      apply Fin.ext
      change ((1 : Fin n).val + (n - 1)) % n = 0
      rw [h1val, show 1 + (n - 1) = n by omega, Nat.mod_self], add_zero]
  have ae : (edge x y).Adj (g z) (g 0) := by
    dsimp [g]
    rw [end_eq, add_zero]
    exact (fa i).resolve_left hi
  have pa : Path c H (List.ofFn g) (g 0) (g z) := by
    refine ⟨⟨List.nodup_ofFn.mpr gi, ?_⟩, by simp; omega, ?_, ?_⟩
    · rw [isChain_iff_get]
      intro j hj
      rw [List.length_ofFn] at hj
      let u : Fin n := ⟨j, by omega⟩
      let v : Fin n := ⟨j + 1, hj⟩
      have e : step (step i + u) = step i + v := by
        rw [step_shift (by omega), add_assoc, ← step_shift (by omega)]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj))
      have a := fa (step i + u)
      rw [e] at a
      simp only [List.getElem_ofFn]
      change H.Adj (g u) (g v)
      apply Or.resolve_right a
      change ¬ (edge x y).Adj (g u) (g v)
      have p : g u ≠ g z := gi.ne (by simp [u, z]; omega)
      have q : g u ≠ g 0 ∨ g v ≠ g z := by
        by_cases h0 : j = 0
        · exact .inr (gi.ne (by simp [v, z]; omega))
        · exact .inl (gi.ne (by intro eq; have := congrArg Fin.val eq; simp [u, h0] at this))
      rw [edge_adj] at ae ⊢
      intro hbad
      have rev : g u = g z ∨ g u = g 0 ∧ g v = g z := by
        rcases ae.1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
          rcases hbad.1 with ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩ <;> simp only [e₁, e₂, e₃, e₄] <;> tauto
      obtain ⟨r, s⟩ := rev.resolve_left p
      exact q.elim (fun h => h r) (fun h => h s)
    · simp only [List.getElem_ofFn]
      exact congrArg g (Fin.ext rfl)
    · simp only [List.getElem_ofFn, List.length_ofFn]
      exact congrArg g (Fin.ext rfl)
  rcases (edge_adj _ _ _ _).mp ae with ⟨⟨e, b⟩ | ⟨e, b⟩, _⟩
  · exact ⟨_, e ▸ b ▸ pa.rev⟩
  · exact ⟨_, e ▸ b ▸ pa⟩

def Saturated (c : ℕ) (H : SimpleGraph W) : Prop :=
  Short c H ∧ ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ P, Path c H P x y

lemma saturate [Fintype W] [DecidableEq W] {c : ℕ} (hc : 3 ≤ c) (hs : Short c H) :
    ∃ K : SimpleGraph W, H ≤ K ∧ Saturated c K := by
  classical
  obtain ⟨K, hk, sk, mx⟩ := (Set.toFinite {K : SimpleGraph W | Short c K}).exists_le_maximal
    (show H ∈ {K : SimpleGraph W | Short c K} from hs)
  refine ⟨K, hk, sk, fun x y ne na => path_of_extension hc sk ?_⟩
  intro sh
  have h : K ⊔ edge x y ≤ K := mx sh le_sup_left
  exact na (h (.inr (by simp [edge_adj, ne])))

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

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

def Core (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (d : ℕ) : Prop :=
  ∀ x ∈ A, d ≤ deg H A x

lemma joined {c : ℕ} (hc3 : 3 ≤ c) (sat : Saturated c H) (hc : IsTwoConnected H)
    {A B : Finset W} {a b : ℕ} (ha : Core H A a) (hb : Core H B b) (h : c ≤ a + b)
    (u : W) (hu : u ∈ A) (v : W) (hv : v ∈ B) (hne : u ≠ v) : H.Adj u v := by
  classical
  by_contra na
  obtain ⟨P, p⟩ := sat.2 _ _ hne na
  let lens := (range (Fintype.card W + 1)).filter fun n =>
    ∃ L : List W, L.length = n ∧ ∃ x ∈ A, ∃ y ∈ B, Path c H L x y
  have mem (L : List W) (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (q : Path c H L x y) :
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
    have lt := mx _ (mem _ x hx z hz ((q.rev.prepend adj.symm (by simpa)).rev))
    simp at lt
  obtain ⟨lp, hl, rfl, rfl⟩ := q
  obtain ⟨C, hC, cl⟩ := path_lemma_k (k := c) hc lp (by omega) hc3 (h.trans (Nat.add_le_add h₁ h₂))
  have hcl : c ≤ C.length := by omega
  exact sat.1 _ hcl C.get (List.nodup_iff_injective_get.mp hC.2.1) hC.2.2

lemma min_two (hn : 3 ≤ Fintype.card W) (hc : IsTwoConnected H) :
    Core H univ 2 := by
  intro x _
  have avoid (y : W) (ne : x ≠ y) : ∃ z, z ≠ y ∧ H.Adj x z := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (univ \ ({x, y} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ne]; omega)
    simp at hu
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

lemma no_core {k : ℕ} (no : ∀ C, Core H C (k + 1) → C.card = 0) (A : Finset W) (ha : k ≤ A.card) :
    edges H A ≤ k * A.card - k * (k + 1) / 2 := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [← hn]
    by_cases he : A.card = k
    · have h := complete_bound H A
      rw [he] at h ⊢
      have hsub : 2 * (k * k - k * (k + 1) / 2) = k * (k - 1) := by
        have hev : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        obtain ⟨q, hq⟩ := hev
        have hqle : q ≤ k * k := by nlinarith
        rw [hq, Nat.mul_div_right q (by omega)]
        cases k with
        | zero => simp at hq; omega
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          have : 2 * ((k' + 1) * (k' + 1)) - 2 * q = (k' + 1) * k' := by
            have hqz : 2 * q = (k' + 1) * (k' + 2) := hq.symm
            have hle2 : 2 * q ≤ 2 * ((k' + 1) * (k' + 1)) := by nlinarith
            zify [hle2]
            nlinarith
          rw [Nat.mul_sub_left_distrib]
          exact this
      omega
    have non : ¬ Core H A (k + 1) := fun h => by have := no A h; omega
    unfold Core at non
    push Not at non
    obtain ⟨x, hx, d⟩ := non
    have eq := card_erase_of_mem hx
    have prev := ih (A.erase x).card (by omega) _ (by omega) rfl
    have hmul : k * (k + 1) / 2 ≤ k * (A.erase x).card := by
      have h1 : k ≤ (A.erase x).card := by omega
      have h2 : k * (k + 1) ≤ 2 * (k * (A.erase x).card) := by
        cases k with
        | zero => simp
        | succ k' => nlinarith
      omega
    rw [erase_edges H hx]
    have hadd : k * (A.erase x).card + k = k * A.card := by
      rw [eq, ← Nat.mul_succ, Nat.succ_eq_add_one, show A.card - 1 + 1 = A.card by omega]
    omega

lemma misses {k : ℕ} {C : Finset W} (hc : Core H C (k + 1))
    (mx : ∀ A, Core H A (k + 1) → A.card ≤ C.card)
    (lo : k + 2 ≤ C.card) (y : W) (hy : y ∉ C) : ∃ x ∈ C, ¬ H.Adj x y := by
  by_contra! ha
  have old : C ⊆ insert y C := subset_insert y C
  have more : Core H (insert y C) (k + 1) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · apply (show k + 1 ≤ C.card by omega).trans
      exact card_le_card fun w hw => mem_filter.mpr ⟨old hw, (ha w hw).symm⟩
    exact (hc z hz).trans (deg_mono H old _)
  have h := mx _ more
  rw [card_insert_of_notMem hy] at h
  omega

lemma clique_size {c : ℕ} (hc3 : 3 ≤ c) {C : Finset W} (sat : Saturated c H)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) : C.card ≤ c - 1 := by
  by_contra! big
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (show c ≤ C.card by omega)
  let f : Fin c → W := fun i => ((equivFinOfCardEq size).symm i).val
  have fi : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq size).symm.injective
  have fm (i : Fin c) : f i ∈ C := sub (Subtype.prop _)
  exact sat.1 c le_rfl f fi (fun i => cl _ (fm _) _ (fm _)
    (fi.ne (by
      intro he
      have hv := congrArg Fin.val he
      simp only [step] at hv
      by_cases h : i.val + 1 < c
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · rw [show i.val + 1 = c by omega, Nat.mod_self] at hv; omega)))

lemma core_limit {k : ℕ} (hk : 2 ≤ k) (sat : Saturated (2 * k + 1) H) (conn : IsTwoConnected H)
    {C : Finset W} (hc : Core H C (k + 1)) (mx : ∀ A, Core H A (k + 1) → A.card ≤ C.card)
    (lo : k + 2 ≤ C.card) (hi : C.card ≤ 2 * k) :
    ∀ B, Core H B (2 * k + 2 - C.card) → B ⊆ C := by
  have cl := joined (by omega) sat conn hc hc (by omega)
  have high : Core H C (C.card - 1) := by
    intro x hx
    rw [← card_erase_of_mem hx]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_of_mem_erase hy,
      cl x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
  intro B hb y hy
  by_contra yo
  obtain ⟨x, hx, na⟩ := misses hc mx lo y yo
  exact na (joined (by omega) sat conn high hb (by omega) x hx y hy (fun e => yo (e ▸ hx)))

lemma peel_to_core {C : Finset W} {r : ℕ} (hc : Core H C (r + 1))
    (limit : ∀ B, Core H B (r + 1) → B ⊆ C) (A : Finset W) (sub : C ⊆ A) :
    edges H A ≤ edges H C + r * (A.card - C.card) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases eq : A ⊆ C
    · rw [Subset.antisymm eq sub]
      omega
    have h : ¬ Core H A (r + 1) := fun h => eq (limit A h)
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

private lemma kopylov_convex (k n m : ℕ) (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hlo : k + 2 ≤ m) (hhi : m ≤ 2 * k - 1) :
    m * (m - 1) + 2 * (2 * k + 1 - m) * (n - m) ≤
      max ((2 * k - 1) * (2 * k - 2) + 4 * (n - (2 * k - 1))) (2 * k * n - k * (k + 1)) := by
  have hk3 : 3 ≤ k := by omega
  have hev1 : k * (k + 1) ≤ 2 * k * n := by nlinarith
  have hm1 : 1 ≤ m := by omega
  have hsub1 : m ≤ 2 * k + 1 := by omega
  have hsub2 : m ≤ n := by omega
  have hsub3 : 2 * k - 1 ≤ n := by omega
  set A : ℤ := (2 * k - 1 : ℤ) * (2 * k - 2) + 4 * ((n : ℤ) - (2 * k - 1))
  set B : ℤ := 2 * (k : ℤ) * n - (k : ℤ) * (k + 1)
  set F : ℤ := (m : ℤ) * (m - 1) + 2 * (2 * (k : ℤ) + 1 - m) * ((n : ℤ) - m)
  set a : ℤ := (m : ℤ) - ((k : ℤ) + 1)
  set b : ℤ := (2 * (k : ℤ) - 1) - (m : ℤ)
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hab : 0 < a + b := by dsimp [a, b]; omega
  have hid : b * B + a * A - (a + b) * F = 3 * a * b * (a + b) := by
    dsimp [A, B, F, a, b]; ring
  have hle : (a + b) * F ≤ (a + b) * max A B := by
    have h1 : B ≤ max A B := le_max_right _ _
    have h2 : A ≤ max A B := le_max_left _ _
    have h3 : 0 ≤ 3 * a * b * (a + b) := by positivity
    nlinarith
  have hF : F ≤ max A B := by nlinarith
  rcases le_max_iff.mp hF with hFA | hFB
  · apply le_max_of_le_left
    zify [hm1, hsub1, hsub2, hsub3, show 2 ≤ 2 * k by omega, show 1 ≤ 2 * k by omega]
    exact hFA
  · apply le_max_of_le_right
    zify [hm1, hsub1, hsub2, hev1]
    exact hFB

theorem saturated_bound {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ Fintype.card W)
    (hc : IsTwoConnected H) (sat : Saturated (2 * k + 1) H) :
    edges H univ ≤ max ((2 * k - 1) * (2 * k - 2) / 2 + 2 * (Fintype.card W - (2 * k - 1)))
      (k * Fintype.card W - k * (k + 1) / 2) := by
  classical
  let sets := (univ : Finset (Finset W)).filter fun A => Core H A (k + 1)
  have em : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _, by simp [Core]⟩
  obtain ⟨C, mem, maxC⟩ := sets.exists_max_image card ⟨_, em⟩
  have core := (mem_filter.mp mem).2
  have mx (A : Finset W) (h : Core H A (k + 1)) : A.card ≤ C.card :=
    maxC A (mem_filter.mpr ⟨mem_univ _, h⟩)
  by_cases zero : C.card = 0
  · have no (A : Finset W) (h : Core H A (k + 1)) : A.card = 0 := by have := mx _ h; omega
    have hnc := no_core no univ (by rw [card_univ]; omega)
    rw [card_univ] at hnc
    exact hnc.trans (le_max_right _ _)
  have lo : k + 2 ≤ C.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    have p : C.filter (H.Adj x) ⊆ C.erase x :=
      fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have h := (core x hx).trans (card_le_card p)
    rw [card_erase_of_mem hx] at h
    omega
  have hi : C.card ≤ 2 * k := clique_size (by omega) sat (joined (by omega) sat hc core core (by omega))
  have limit := core_limit hk sat hc core mx lo hi
  have lt : C.card ≤ 2 * k - 1 := by
    by_contra! h
    rw [show 2 * k + 2 - C.card = 2 by omega] at limit
    have := card_le_card (limit univ (min_two (by omega) hc))
    rw [card_univ] at this
    omega
  let r := 2 * k + 1 - C.card
  have high : Core H C (r + 1) := fun x hx =>
    (show r + 1 ≤ k + 1 by unfold r; omega).trans (core x hx)
  rw [show 2 * k + 2 - C.card = r + 1 by unfold r; omega] at limit
  have edge := peel_to_core high limit univ (subset_univ _)
  have cb := complete_bound H C
  rw [card_univ] at edge
  have hconv := kopylov_convex k (Fintype.card W) C.card hk hn lo lt
  have hev_k : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hev_c : 2 ∣ (2 * k - 1) * (2 * k - 2) := by
    exact ⟨(2 * k - 1) * (k - 1), by
      have : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [this]; ring⟩
  obtain ⟨qk, hqk⟩ := hev_k
  obtain ⟨qc, hqc⟩ := hev_c
  rw [hqk, hqc, Nat.mul_div_right qk (by omega), Nat.mul_div_right qc (by omega)]
  have h2e : 2 * edges H univ ≤ C.card * (C.card - 1) + 2 * (2 * k + 1 - C.card) * (Fintype.card W - C.card) := by
    have hed : edges H univ ≤ edges H C + (2 * k + 1 - C.card) * (Fintype.card W - C.card) := edge
    have hmul2 : 2 * ((2 * k + 1 - C.card) * (Fintype.card W - C.card)) =
        2 * (2 * k + 1 - C.card) * (Fintype.card W - C.card) := by ring
    omega
  have hle := h2e.trans hconv
  rw [hqk, hqc] at hle
  have h2kn : 2 * k * Fintype.card W - 2 * qk = 2 * (k * Fintype.card W - qk) := by
    rw [Nat.mul_sub_left_distrib, show 2 * (k * Fintype.card W) = 2 * k * Fintype.card W by ring]
  rw [h2kn] at hle
  rcases le_max_iff.mp hle with h1 | h2
  · exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right (by omega)

theorem circumference_bound {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ Fintype.card W)
    (hc : IsTwoConnected H) (hs : Short (2 * k + 1) H) :
    edges H univ ≤ max ((2 * k - 1) * (2 * k - 2) / 2 + 2 * (Fintype.card W - (2 * k - 1)))
      (k * Fintype.card W - k * (k + 1) / 2) := by
  classical
  obtain ⟨K, hkK, sat⟩ := saturate (by omega) hs
  have mono : orderedEdgesIn H univ ≤ orderedEdgesIn K univ :=
    card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hkK (mem_filter.mp hp).2⟩
  rw [← double, ← double] at mono
  have := saturated_bound hk hn (two_mono hkK hc) sat
  omega

end Kopylov

/-- General Kopylov (1977) theorem for arbitrary `k ≥ 2` on induced subgraphs `S`. -/
theorem kopylov {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {S : Finset V} (lo : 2 * k + 1 ≤ S.card)
    (hc : TwoOn G S) (short : ∀ n, 2 * k + 1 ≤ n → ¬ HasC G S n) :
    edges G S ≤ max ((2 * k - 1) * (2 * k - 2) / 2 + 2 * (S.card - (2 * k - 1)))
      (k * S.card - k * (k + 1) / 2) := by
  let H : SimpleGraph S := G.comap Subtype.val
  have hs : Kopylov.Short (2 * k + 1) H := by
    intro n hn f fi fa
    exact short n hn ⟨Subtype.val ∘ f, Subtype.val_injective.comp fi, fun i => (f i).prop, fa⟩
  have h := Kopylov.circumference_bound hk (by simpa : 2 * k + 1 ≤ Fintype.card S) hc hs
  have himg : (Finset.univ : Finset S).image Subtype.val = S := by
    ext v; simp
  have hed : edges H univ = edges G S := by
    rw [on_image G Subtype.val Subtype.val_injective univ, himg]
  rw [hed, Fintype.card_coe] at h
  exact h

/-- General Dirac circumference theorem (`δ ≥ 2`, `2 * δ ≤ |W|`, 2-connected). -/
theorem dirac_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {δ : ℕ}
    (lo : 2 ≤ δ) (hn : 2 * δ ≤ Fintype.card W)
    (h2c : IsTwoConnected H) (hd : ∀ x, δ ≤ deg H univ x) :
    ∃ C, Kopylov.IsSimpleCycle H C ∧ 2 * δ ≤ C.length := by
  classical
  have hlen_le : ∀ L : List W, IsSimplePath H L → L.length ≤ Fintype.card W := by
    intro L hL
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.1
    calc L.length = L.toFinset.card := hcard.symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  let validLens : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter (fun m =>
    ∃ L : List W, IsSimplePath H L ∧ L.length = m)
  have h1_mem : 1 ∈ validLens := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [v0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
  let p := validLens.max' ⟨1, h1_mem⟩
  have hp_mem : p ∈ validLens := Finset.max'_mem validLens ⟨1, h1_mem⟩
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp hp_mem).2
  have hPmax : ∀ L : List W, IsSimplePath H L → L.length ≤ P.length := by
    intro L hL
    have hmem : L.length ∈ validLens := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hlen_le L hL), L, hL, rfl⟩
    rw [hPlen]; exact Finset.le_max' validLens L.length hmem
  have hp_pos : 0 < P.length := by
    have := Finset.le_max' validLens 1 h1_mem; omega
  have hN0_in_P : ∀ w : W, H.Adj (P[0]'hp_pos) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (w :: P) := by
      refine ⟨List.nodup_cons.mpr ⟨hnot, hP.1⟩, ?_⟩
      rw [Kopylov.isChain_iff_get]
      intro i hi
      cases i with
      | zero => simpa using hadj.symm
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (Kopylov.isChain_iff_get P).mp hP.2 j (by simp only [List.length_cons] at hi; omega)
    have := hPmax (w :: P) hL; simp at this
  have hNl_in_P : ∀ w : W, H.Adj (P[P.length - 1]'(by omega)) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (P ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton _, fun x hx y hy hxy =>
        hnot (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
      rw [Kopylov.isChain_iff_get]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact (Kopylov.isChain_iff_get P).mp hP.2 i hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : i + 1 - P.length = 0 := by omega
        have hi' : P[i]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
        simp only [h0, List.getElem_singleton, hi']; exact hadj
    have := hPmax (P ++ [w]) hL; simp at this
  have d0 : δ ≤ deg H P.toFinset (P[0]'hp_pos) := by
    apply (hd _).trans
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hN0_in_P x (mem_filter.mp hx).2), (mem_filter.mp hx).2⟩
  have dl : δ ≤ deg H P.toFinset (P[P.length - 1]'(by omega)) := by
    apply (hd _).trans
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hNl_in_P x (mem_filter.mp hx).2), (mem_filter.mp hx).2⟩
  have len := d0.trans (deg_le H _ _)
  rw [List.toFinset_card_of_nodup hP.1] at len
  have hP3 : 3 ≤ P.length := by
    have h0 : deg H P.toFinset (P[0]'hp_pos) ≤ P.toFinset.card - 1 := by
      have hm : P[0]'hp_pos ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem hp_pos)
      rw [← card_erase_of_mem hm]
      exact card_le_card fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
    rw [List.toFinset_card_of_nodup hP.1] at h0; omega
  obtain ⟨C, hC, b⟩ := Kopylov.path_lemma_k (k := 2 * δ) h2c hP hP3 (by omega) (by omega)
  refine ⟨C, hC, ?_⟩
  by_contra! lt
  have hC_pos : 0 < C.length := by have := hC.1; omega
  have hnot_all : ∃ w : W, w ∉ C := by
    by_contra hall; push Not at hall
    have huniv : C.toFinset = Finset.univ := by ext x; simp [hall x]
    have := List.toFinset_card_of_nodup hC.2.1
    rw [huniv, Finset.card_univ] at this; omega
  obtain ⟨w0, hw0⟩ := hnot_all
  obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := h2c.1 w0 (C[0]'hC_pos)
  have hex_in : ∃ k : ℕ, ∃ hk : k < Q.length, Q[k]'hk ∈ C :=
    ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) (by omega), by
      rw [← List.getLast_eq_getElem hQne, hQtl]; exact List.getElem_mem hC_pos⟩
  let k0 := Nat.find hex_in
  obtain ⟨hk0, hQk0_in⟩ := Nat.find_spec hex_in
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have : Q[0]'(by omega) = w0 := by simpa [List.head_eq_getElem_zero] using hQhd
    have hEq : Q[k0]'hk0 = Q[0]'(by omega) := by congr 1; omega
    rw [hEq, this] at hQk0_in; exact hw0 hQk0_in
  let w := Q[k0 - 1]'(by omega)
  have hw_not_P : w ∉ C := fun hmem =>
    Nat.find_min hex_in (by omega : k0 - 1 < k0) ⟨by omega, hmem⟩
  have hwu : H.Adj w (Q[k0]'hk0) := by
    have hstep := (Kopylov.isChain_iff_get Q).mp hQp.2 (k0 - 1) (by omega)
    have h1 : k0 - 1 + 1 = k0 := by omega
    simpa [w, h1] using hstep
  obtain ⟨pos, hpos, hCpos⟩ := List.mem_iff_getElem.mp hQk0_in
  let Crot : List W := (List.range C.length).map fun t => C[(pos + t) % C.length]'(Nat.mod_lt _ (by omega))
  have hCrot_len : Crot.length = C.length := by simp [Crot]
  have hCrot_mem : ∀ x ∈ Crot, x ∈ C := by
    intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact List.getElem_mem _
  have hCrot_nd : Crot.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    have ha : a.val < C.length := by rw [← hCrot_len]; exact a.isLt
    have hb : b.val < C.length := by rw [← hCrot_len]; exact b.isLt
    simp only [Crot, List.get_eq_getElem, List.getElem_map, List.getElem_range] at hab
    have hfin : (⟨(pos + a.val) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) =
                ⟨(pos + b.val) % C.length, Nat.mod_lt _ (by omega)⟩ :=
      List.nodup_iff_injective_get.mp hC.2.1 hab
    have hv := congrArg Fin.val hfin; dsimp at hv
    apply Fin.ext
    by_cases h1 : pos + a.val < C.length <;> by_cases h2 : pos + b.val < C.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hCrot_ch : Crot.IsChain H.Adj := by
    rw [Kopylov.isChain_iff_get]
    intro t ht
    rw [hCrot_len] at ht
    simp only [Crot, List.getElem_map, List.getElem_range]
    have hstep := hC.2.2 ⟨(pos + t) % C.length, Nat.mod_lt _ (by omega)⟩
    have hmod : ((pos + t) % C.length + 1) % C.length = (pos + (t + 1)) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    simpa [hmod] using hstep
  have hw_not_Crot : w ∉ Crot := fun h => hw_not_P (hCrot_mem w h)
  have hLbig : IsSimplePath H (w :: Crot) := by
    refine ⟨List.nodup_cons.mpr ⟨hw_not_Crot, hCrot_nd⟩, ?_⟩
    rw [Kopylov.isChain_iff_get]
    intro t ht
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Crot, List.getElem_map, List.getElem_range]
      have hmod' : pos % C.length = pos := Nat.mod_eq_of_lt hpos
      simpa [hmod', hCpos] using hwu
    | succ m =>
      simp only [List.getElem_cons_succ]
      exact (Kopylov.isChain_iff_get Crot).mp hCrot_ch m (by simp only [List.length_cons] at ht; omega)
  have := hPmax (w :: Crot) hLbig
  simp only [List.length_cons, hCrot_len] at this; omega


end OddMid
