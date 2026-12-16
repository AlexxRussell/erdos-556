module

public import Mathlib

@[expose] public section

/-! A rational upper bound for the induced-subgraph induction. -/

namespace Even556

/-- The small orders use the clique bound. The three linear pieces start at
`2*k-1`, `3*k` and `6*k`. -/
def F (k t : ℚ) : ℚ :=
  if t ≤ 2*k-1 then t*(t-1)/2 else
    (k-1)*t + k*(t-(2*k-1))/6 +
      7*k*max (t-3*k) 0/24 + 5*k*max (t-6*k) 0/48

/-- Excess slope for deletion of one vertex, using the left slope at a join. -/
def d (k n : ℚ) : ℚ :=
  if n ≤ 3*k then k/6 else if n ≤ 6*k then 11*k/24 else 9*k/16

/-- Slack in the attachment inequality after clearing the denominator. -/
def Q (k n L δ : ℚ) : ℚ :=
  δ * (F k n - F k (n-L) - L*(L-1)/2 - n + 1) - (n-L)*(L-2)

variable {k n L : ℚ}

lemma F_small (hn : n ≤ 2*k-1) : F k n = n*(n-1)/2 := if_pos hn

lemma F_large (hk : 25 ≤ k) (hn : 2*k-1 ≤ n) :
    F k n = (k-1)*n + k*(n-(2*k-1))/6 +
      7*k*max (n-3*k) 0/24 + 5*k*max (n-6*k) 0/48 := by
  rcases hn.eq_or_lt with h | h
  · subst n
    rw [F_small le_rfl, max_eq_right (by linarith : 2*k-1-3*k ≤ 0),
      max_eq_right (by linarith : 2*k-1-6*k ≤ 0)]
    ring
  · exact if_neg (not_le.mpr h)

lemma F_base (hk : 25 ≤ k) (hn : 2*k ≤ n) : (k-1)*n ≤ F k n := by
  rw [F_large hk (by linarith : 2*k-1 ≤ n)]
  have hk₀ : 0 ≤ k := by linarith
  have hn₀ : 0 ≤ n-(2*k-1) := by linarith
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

lemma F_first (hk : 25 ≤ k) (hn : 2*k-1 ≤ n) (hn' : n ≤ 3*k) :
    F k n = (k-1+k/6)*n - k*(2*k-1)/6 := by
  rw [F_large hk hn, max_eq_right (by linarith : n-3*k ≤ 0),
    max_eq_right (by linarith : n-6*k ≤ 0)]
  ring

lemma F_second (hk : 25 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ 6*k) :
    F k n = (k-1+11*k/24)*n - k*(2*k-1)/6 - 7*k*(3*k)/24 := by
  rw [F_large hk (by linarith : 2*k-1 ≤ n), max_eq_left (by linarith : 0 ≤ n-3*k),
    max_eq_right (by linarith : n-6*k ≤ 0)]
  ring

lemma F_third (hk : 25 ≤ k) (hn : 6*k ≤ n) :
    F k n = (k-1+9*k/16)*n - k*(2*k-1)/6 - 7*k*(3*k)/24 - 5*k*(6*k)/48 := by
  rw [F_large hk (by linarith : 2*k-1 ≤ n), max_eq_left (by linarith : 0 ≤ n-3*k),
    max_eq_left (by linarith : 0 ≤ n-6*k)]
  ring

lemma F_increment (hk : 25 ≤ k) (hn : 2*k ≤ n)
    (h3 : n ≤ 3*k ∨ 3*k+1 ≤ n) (h6 : n ≤ 6*k ∨ 6*k+1 ≤ n) :
    F k n - F k (n-1) = k-1+d k n := by
  unfold d
  split_ifs with h h'
  · rw [F_first hk (by linarith) h, F_first hk (n := n-1) (by linarith) (by linarith)]
    ring
  · have := h3.resolve_left h
    rw [F_second hk (by linarith) h', F_second hk (n := n-1) (by linarith) (by linarith)]
    ring
  · have := h6.resolve_left h'
    rw [F_third hk (n := n) (by linarith), F_third hk (n := n-1) (by linarith)]
    ring

lemma F_final (hk : 25 ≤ k) :
    (8*k-3)*(8*k-4)/6 - F k (8*k-3) = 51*k/16 - 1 := by
  rw [F_third hk (n := 8*k-3) (by linarith)]
  ring

lemma d_ge (hk : 25 ≤ k) (n : ℚ) : 2 ≤ d k n := by
  unfold d
  split_ifs <;> linarith

lemma d_mark (hk : 25 ≤ k) (hn : n ≤ 8*k-3) :
    n + 2*k - 1 < 7*(k-1+d k n) := by
  unfold d
  split_ifs <;> linarith

namespace Tail

variable {a b x δ : ℚ}

/-- Each hinge is convex, including across its join. -/
private lemma hinge_chord (c : ℚ) (ha : a ≤ x) (hb : x ≤ b) :
    (b-a)*max (x-c) 0 ≤ (b-x)*max (a-c) 0 + (x-a)*max (b-c) 0 := by
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hb
  rcases le_total 0 (x-c) with h | h
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (a-c) 0) hy,
      mul_le_mul_of_nonneg_left (le_max_left (b-c) 0) hx]
  · rw [max_eq_right h, mul_zero]
    exact add_nonneg (mul_nonneg hy (le_max_right ..)) (mul_nonneg hx (le_max_right ..))

/-- The ceiling is convex on either side of the clique threshold. -/
private lemma F_chord (hk : 25 ≤ k) (ha : a ≤ x) (hb : x ≤ b)
    (hs : b ≤ 2*k-1 ∨ 2*k-1 ≤ a) :
    (b-a)*F k x ≤ (b-x)*F k a + (x-a)*F k b := by
  rcases hs with h | h
  · rw [F_small (hb.trans h), F_small (ha.trans (hb.trans h)), F_small h]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (sub_nonneg.mpr (ha.trans hb))]
  · rw [F_large hk (h.trans ha), F_large hk h, F_large hk (h.trans (ha.trans hb))]
    have hk₀ : 0 ≤ k := by linarith
    linarith only [mul_le_mul_of_nonneg_left (hinge_chord (3*k) ha hb) hk₀,
      mul_le_mul_of_nonneg_left (hinge_chord (6*k) ha hb) hk₀]

/-- A band is an interval on which the ceiling is affine. -/
private def Band (k a b : ℚ) : Prop :=
  ∃ u v : ℚ, ∀ t : ℚ, a ≤ t → t ≤ b → F k t = u*t+v

variable {lo hi : ℚ}

private lemma Band.chord (h : Band k lo hi) (ha : a ≤ x) (hb : x ≤ b)
    (hl : lo ≤ a) (hh : b ≤ hi) :
    (b-a)*F k x = (b-x)*F k a + (x-a)*F k b := by
  obtain ⟨u, v, he⟩ := h
  rw [he x (hl.trans ha) (hb.trans hh), he a hl (ha.trans (hb.trans hh)),
    he b (hl.trans (ha.trans hb)) hh]
  ring

private lemma chord_nonneg {f : ℚ → ℚ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : 0 ≤ f a) (h₂ : 0 ≤ f b)
    (hc : (b-x)*f a + (x-a)*f b ≤ (b-a)*f x) : 0 ≤ f x := by
  rcases (ha.trans hb).eq_or_lt with e | h
  · rwa [le_antisymm (hb.trans e.ge) ha]
  · exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (sub_nonneg.mpr hb) h₁)
      (mul_nonneg (sub_nonneg.mpr ha) h₂)).trans hc) (sub_pos.mpr h)

/-- Split once at a possible change of convexity. -/
private lemma split_nonneg {f : ℚ → ℚ} {s : ℚ}
    (hx : lo ≤ x) (hy : x ≤ hi) (hl : 0 ≤ f lo) (hh : 0 ≤ f hi)
    (hs : lo ≤ s → s ≤ hi → 0 ≤ f s)
    (h : ∀ a b, lo ≤ a → b ≤ hi → a ≤ x → x ≤ b →
      (b ≤ s ∨ s ≤ a) → 0 ≤ f a → 0 ≤ f b → 0 ≤ f x) : 0 ≤ f x := by
  rcases le_total s lo with h₁ | h₁
  · exact h lo hi le_rfl le_rfl hx hy (.inr h₁) hl hh
  rcases le_total hi s with h₂ | h₂
  · exact h lo hi le_rfl le_rfl hx hy (.inl h₂) hl hh
  rcases le_total x s with h₃ | h₃
  · exact h lo s le_rfl h₂ hx h₃ (.inl le_rfl) hl (hs h₁ h₂)
  · exact h s hi h₁ le_rfl h₃ hy (.inr le_rfl) (hs h₁ h₂) hh

/-- For fixed order, the positive quadratic from the exterior term costs
one unit of curvature. The cycle term supplies `δ/2` units. -/
private lemma edge (hk : 25 ≤ k) (hδ : 2 ≤ δ) (hl : k/3 ≤ L) (hh : L ≤ 2*k-2)
    (hx : 0 ≤ Q k n (k/3) δ) (hy : 0 ≤ Q k n (2*k-2) δ)
    (hz : k/3 ≤ n-(2*k-1) → n-(2*k-1) ≤ 2*k-2 → 0 ≤ Q k n (n-(2*k-1)) δ) :
    0 ≤ Q k n L δ := by
  refine split_nonneg (f := fun t => Q k n t δ) hl hh hx hy hz ?_
  intro a b _ _ ha hb hs h₁ h₂
  refine chord_nonneg (f := fun t => Q k n t δ) ha hb h₁ h₂ ?_
  have hf := F_chord hk (sub_le_sub_left hb n) (sub_le_sub_left ha n)
    (by rcases hs with h | h
        · right; linarith
        · left; linarith)
  have hd : 0 ≤ δ := by linarith
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (mul_nonneg (sub_nonneg.mpr (ha.trans hb)) (sub_nonneg.mpr hδ))
  dsimp only [Q]
  linarith only [hp, mul_le_mul_of_nonneg_left hf hd]

/-- On the separating diagonal the smaller order is constant. -/
private lemma diagonal (hband : Band k lo hi) (hδ : 2 ≤ δ)
    (ha : a ≤ L) (hb : L ≤ b) (hl : lo ≤ 2*k-1+a) (hh : 2*k-1+b ≤ hi)
    (h₁ : 0 ≤ Q k (2*k-1+a) a δ) (h₂ : 0 ≤ Q k (2*k-1+b) b δ) :
    0 ≤ Q k (2*k-1+L) L δ := by
  refine chord_nonneg (f := fun t => Q k (2*k-1+t) t δ) ha hb h₁ h₂ ?_
  have hf := hband.chord (add_le_add_right ha (2*k-1)) (add_le_add_right hb (2*k-1)) hl hh
  have hd : 0 ≤ δ := by linarith
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (mul_nonneg (sub_nonneg.mpr (ha.trans hb)) hd)
  simp only [Q, add_sub_cancel_right]
  linarith only [hp, congrArg (δ * ·) hf]

/-- At fixed length it suffices to check the band's two ends and the diagonal. -/
private lemma band (hk : 25 ≤ k) (hδ : 2 ≤ δ) (hband : Band k lo hi)
    (hn : lo ≤ n) (hn' : n ≤ hi)
    (hx : 0 ≤ Q k lo L δ) (hy : 0 ≤ Q k hi L δ)
    (hz : lo ≤ 2*k-1+L → 2*k-1+L ≤ hi → 0 ≤ Q k (2*k-1+L) L δ) :
    0 ≤ Q k n L δ := by
  refine split_nonneg (f := fun t => Q k t L δ) hn hn' hx hy hz ?_
  intro a b hl hh ha hb hs h₁ h₂
  refine chord_nonneg (f := fun t => Q k t L δ) ha hb h₁ h₂ ?_
  have hf := F_chord hk (sub_le_sub_right ha L) (sub_le_sub_right hb L)
    (by rcases hs with h | h
        · left; linarith
        · right; linarith)
  have hd : 0 ≤ δ := by linarith
  dsimp only [Q]
  linarith only [mul_le_mul_of_nonneg_left hf hd, congrArg (δ * ·) (hband.chord ha hb hl hh)]

/- Band 1. Expand each endpoint at k = 25. -/

private lemma a1 (hk : 25 ≤ k) : 0 ≤ Q k (2*k) (k/3) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 96325/108 + 2263/18*(k-25) + 71/12*(k-25)^2 + 5/54*(k-25)^3 := by positivity
    _ = Q k (2*k) (k/3) (k/6) := by
      unfold Q
      rw [F_first hk (n := 2*k) (by linarith) (by linarith),
        F_small (k := k) (n := (2*k)-(k/3)) (by linarith)]
      ring

private lemma a2 (hk : 25 ≤ k) : 0 ≤ Q k (2*k) (2*k-2) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 613/36 + 47/9*(k-25) + 7/36*(k-25)^2 := by positivity
    _ = Q k (2*k) (2*k-2) (k/6) := by
      unfold Q
      rw [F_first hk (n := 2*k) (by linarith) (by linarith),
        F_small (k := k) (n := (2*k)-(2*k-2)) (by linarith)]
      ring

private lemma a3 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (k/3) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 4325/36 + 233/6*(k-25) + 11/4*(k-25)^2 + 1/18*(k-25)^3 := by positivity
    _ = Q k (3*k) (k/3) (k/6) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_first hk (n := (3*k)-(k/3)) (by linarith) (by linarith)]
      ring

private lemma a4 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (k+1) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 1916/9 + 752/9*(k-25) + 52/9*(k-25)^2 + 1/9*(k-25)^3 := by positivity
    _ = Q k (3*k) (k+1) (k/6) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_small (k := k) (n := (3*k)-(k+1)) (by linarith)]
      ring

private lemma a5 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (2*k-2) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 2147/9 + 1591/18*(k-25) + 107/18*(k-25)^2 + 1/9*(k-25)^3 := by positivity
    _ = Q k (3*k) (2*k-2) (k/6) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_small (k := k) (n := (3*k)-(2*k-2)) (by linarith)]
      ring

private lemma a6 (hk : 25 ≤ k) : 0 ≤ Q k (2*k-1+k/3) (k/3) (k/6) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 11003/36 + 164/3*(k-25) + 37/12*(k-25)^2 + 1/18*(k-25)^3 := by positivity
    _ = Q k (2*k-1+k/3) (k/3) (k/6) := by
      unfold Q
      rw [F_first hk (n := 2*k-1+k/3) (by linarith) (by linarith),
        F_small (k := k) (n := (2*k-1+k/3)-(k/3)) (by linarith)]
      ring

/- Band 2. Expand each endpoint at k = 25. -/

private lemma b1 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (k/3) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 51325/48 + 12617/72*(k-25) + 1313/144*(k-25)^2 + 11/72*(k-25)^3 := by positivity
    _ = Q k (3*k) (k/3) (11*k/24) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_first hk (n := (3*k)-(k/3)) (by linarith) (by linarith)]
      ring

private lemma b2 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (k+1) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 23791/9 + 14383/36*(k-25) + 349/18*(k-25)^2 + 11/36*(k-25)^3 := by positivity
    _ = Q k (3*k) (k+1) (11*k/24) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_small (k := k) (n := (3*k)-(k+1)) (by linarith)]
      ring

private lemma b3 (hk : 25 ≤ k) : 0 ≤ Q k (3*k) (2*k-2) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 101863/36 + 30101/72*(k-25) + 1429/72*(k-25)^2 + 11/36*(k-25)^3 := by positivity
    _ = Q k (3*k) (2*k-2) (11*k/24) := by
      unfold Q
      rw [F_first hk (n := 3*k) (by linarith) (by linarith),
        F_small (k := k) (n := (3*k)-(2*k-2)) (by linarith)]
      ring

private lemma b4 (hk : 25 ≤ k) : 0 ≤ Q k (2*k-1+(2*k-2)) (2*k-2) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 302623/288 + 145177/576*(k-25) + 140/9*(k-25)^2 + 55/192*(k-25)^3 := by positivity
    _ = Q k (2*k-1+(2*k-2)) (2*k-2) (11*k/24) := by
      unfold Q
      rw [F_second hk (n := 2*k-1+(2*k-2)) (by linarith) (by linarith),
        F_small (k := k) (n := (2*k-1+(2*k-2))-(2*k-2)) (by linarith)]
      ring

private lemma b5 (hk : 25 ≤ k) : 0 ≤ Q k (6*k) (k/3) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 745025/1728 + 28039/192*(k-25) + 5809/576*(k-25)^2 + 341/1728*(k-25)^3 := by positivity
    _ = Q k (6*k) (k/3) (11*k/24) := by
      unfold Q
      rw [F_second hk (n := 6*k) (by linarith) (by linarith),
        F_second hk (n := (6*k)-(k/3)) (by linarith) (by linarith)]
      ring

private lemma b6 (hk : 25 ≤ k) : 0 ≤ Q k (6*k) (2*k-2) (11*k/24) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 4267/24 + 76081/288*(k-25) + 2995/144*(k-25)^2 + 121/288*(k-25)^3 := by positivity
    _ = Q k (6*k) (2*k-2) (11*k/24) := by
      unfold Q
      rw [F_second hk (n := 6*k) (by linarith) (by linarith),
        F_second hk (n := (6*k)-(2*k-2)) (by linarith) (by linarith)]
      ring

/- Band 3. Expand each endpoint at k = 25. -/

private lemma c1 (hk : 25 ≤ k) : 0 ≤ Q k (6*k) (k/3) (9*k/16) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 844475/1152 + 228229/1152*(k-25) + 14753/1152*(k-25)^2 + 31/128*(k-25)^3 := by positivity
    _ = Q k (6*k) (k/3) (9*k/16) := by
      unfold Q
      rw [F_second hk (n := 6*k) (by linarith) (by linarith),
        F_second hk (n := (6*k)-(k/3)) (by linarith) (by linarith)]
      ring

private lemma c2 (hk : 25 ≤ k) : 0 ≤ Q k (6*k) (2*k-2) (9*k/16) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 20553/16 + 26393/64*(k-25) + 875/32*(k-25)^2 + 33/64*(k-25)^3 := by positivity
    _ = Q k (6*k) (2*k-2) (9*k/16) := by
      unfold Q
      rw [F_second hk (n := 6*k) (by linarith) (by linarith),
        F_second hk (n := (6*k)-(2*k-2)) (by linarith) (by linarith)]
      ring

private lemma c3 (hk : 25 ≤ k) : 0 ≤ Q k (8*k-3) (k/3) (9*k/16) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 183451/2304 + 349841/2304*(k-25) + 28753/2304*(k-25)^2 + 67/256*(k-25)^3 := by positivity
    _ = Q k (8*k-3) (k/3) (9*k/16) := by
      unfold Q
      rw [F_third hk (n := 8*k-3) (by linarith),
        F_third hk (n := (8*k-3)-(k/3)) (by linarith)]
      ring

private lemma c4 (hk : 25 ≤ k) : 0 ≤ Q k (8*k-3) (2*k-2) (9*k/16) := by
  have hz : 0 ≤ k-25 := sub_nonneg.mpr hk
  calc
    0 ≤ 46801/256 + 24497/64*(k-25) + 7893/256*(k-25)^2 + 81/128*(k-25)^3 := by positivity
    _ = Q k (8*k-3) (2*k-2) (9*k/16) := by
      unfold Q
      rw [F_third hk (n := 8*k-3) (by linarith),
        F_second hk (n := (8*k-3)-(2*k-2)) (by linarith) (by linarith)]
      ring

private lemma band₁ (hk : 25 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 3*k)
    (hl : k/3 ≤ L) (hl' : L ≤ 2*k-2) : 0 ≤ Q k n L (k/6) := by
  have h : Band k (2*k) (3*k) := by
    refine ⟨k-1+k/6, -(k*(2*k-1)/6), fun t ht ht' => ?_⟩
    rw [F_first hk (by linarith) ht', sub_eq_add_neg _ (k*(2*k-1)/6)]
  have hd : 2 ≤ k/6 := by linarith
  refine band hk hd h hn hn' ?_ ?_ ?_
  · exact edge hk hd hl hl' (a1 hk) (a2 hk) (by intros; linarith)
  · refine edge hk hd hl hl' (a3 hk) (a5 hk) ?_
    intros
    rw [show 3*k-(2*k-1) = k+1 by ring]
    exact a4 hk
  · intro _ hu
    refine diagonal h hd hl (b := k+1) (by linarith) (by linarith)
      (by linarith) (a6 hk) ?_
    rw [show 2*k-1+(k+1) = 3*k by ring]
    exact a4 hk

private lemma band₂ (hk : 25 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ 6*k)
    (hl : k/3 ≤ L) (hl' : L ≤ 2*k-2) : 0 ≤ Q k n L (11*k/24) := by
  have h : Band k (3*k) (6*k) := by
    refine ⟨k-1+11*k/24, -(k*(2*k-1)/6) - 7*k*(3*k)/24, fun t ht ht' => ?_⟩
    rw [F_second hk ht ht']
    ring
  have hd : 2 ≤ 11*k/24 := by linarith
  refine band hk hd h hn hn' ?_ ?_ ?_
  · refine edge hk hd hl hl' (b1 hk) (b3 hk) ?_
    intros
    rw [show 3*k-(2*k-1) = k+1 by ring]
    exact b2 hk
  · exact edge hk hd hl hl' (b5 hk) (b6 hk) (by intros; linarith)
  · intro hu _
    refine diagonal h hd (a := k+1) (by linarith) hl' (by linarith)
      (by linarith) ?_ (b4 hk)
    rw [show 2*k-1+(k+1) = 3*k by ring]
    exact b2 hk

private lemma band₃ (hk : 25 ≤ k) (hn : 6*k ≤ n) (hn' : n ≤ 8*k-3)
    (hl : k/3 ≤ L) (hl' : L ≤ 2*k-2) : 0 ≤ Q k n L (9*k/16) := by
  have h : Band k (6*k) (8*k-3) := by
    refine ⟨k-1+9*k/16, -(k*(2*k-1)/6) - 7*k*(3*k)/24 - 5*k*(6*k)/48,
      fun t ht _ => ?_⟩
    rw [F_third hk ht]
    ring
  have hd : 2 ≤ 9*k/16 := by linarith
  exact band hk hd h hn hn'
    (edge hk hd hl hl' (c1 hk) (c2 hk) (by intros; linarith))
    (edge hk hd hl hl' (c3 hk) (c4 hk) (by intros; linarith))
    (by intros; linarith)

end Tail

/-- The cycle removal and exterior terms fit in the change of the ceiling.
All inequalities in this statement hold over the rationals. -/
theorem Q_nonneg (hk : 25 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 8*k-3)
    (hl : k/3 ≤ L) (hl' : L ≤ 2*k-2) : 0 ≤ Q k n L (d k n) := by
  unfold d
  split_ifs with h h'
  · exact Tail.band₁ hk hn h hl hl'
  · exact Tail.band₂ hk (by linarith) h' hl hl'
  · exact Tail.band₃ hk (by linarith) hn' hl hl'

end Even556
