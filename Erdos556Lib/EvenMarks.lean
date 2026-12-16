module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Incidences between regularly spaced path vertices and their neighbours. -/

open Finset SimpleGraph
namespace Even556

variable {V : Type}

/-- A common neighbour outside a closed segment gives one extra vertex
when the segment is closed to a cycle. -/
private lemma close_segment {G : SimpleGraph V} {S : Finset V} {f : ℕ → V}
    {m a d : ℕ} {x : V}
    (hm : ∀ i ≤ m, f i ∈ S)
    (hi : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j)
    (ha : ∀ i < m, G.Adj (f i) (f (i+1)))
    (hle : a + d ≤ m) (hx : x ∈ S)
    (h₁ : G.Adj (f a) x) (h₂ : G.Adj (f (a+d)) x)
    (hout : ∀ t ≤ d, f (a+t) ≠ x) :
    HasC G S (d+2) := by
  let g : Fin (d+2) → V := fun i => if i.val = d+1 then x else f (a+i.val)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    unfold g at hij
    split_ifs at hij with h₃ h₄ h₄
    · omega
    · exact (hout j.val (by omega) hij.symm).elim
    · exact (hout i.val (by omega) hij).elim
    · exact Nat.add_left_cancel (hi _ (by omega) _ (by omega) hij)
  · intro i
    unfold g
    split
    · exact hx
    · exact hm _ (by omega)
  · intro i
    by_cases ht : i.val = d+1
    · have hz : (step i).val = 0 := by
        change (i.val + 1) % (d+2) = 0
        rw [ht, Nat.mod_self]
      simpa [g, ht, hz] using h₁.symm
    · have hn : (step i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases he : i.val = d
      · simpa [g, ht, hn, he] using h₂
      · simpa [g, ht, hn, he, Nat.add_assoc] using ha (a+i.val) (by omega)

private lemma ordered_pair {A : Finset ℕ} (h : 1 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i < j := by
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp h
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact ⟨i, hi, j, hj, hij⟩
  · exact ⟨j, hj, i, hi, hji⟩

variable [DecidableEq V]

/-- Two marks seen by the same vertex locate it strictly between them.
Three would locate it in two disjoint open intervals. -/
private lemma mark_count {m b : ℕ} {f : ℕ → V} {x : V} {A : Finset ℕ}
    (hi : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j)
    (hpair : ∀ i ∈ A, ∀ j ∈ A, i < j →
      ∃ t, i*b < t ∧ t < j*b ∧ t < m ∧ f t = x) :
    A.card ≤ 1 + if x ∈ (Ioo 0 m).image f then 1 else 0 := by
  by_cases hc : 1 < A.card
  · obtain ⟨i, hi', j, hj, hij⟩ := ordered_pair hc
    obtain ⟨t, ht, _, htm, he⟩ := hpair i hi' j hj hij
    have him : x ∈ (Ioo 0 m).image f :=
      mem_image.mpr ⟨t, mem_Ioo.mpr ⟨by omega, htm⟩, he⟩
    rw [if_pos him]
    let a := A.min' ⟨i, hi'⟩
    have ha : a ∈ A := min'_mem _ _
    by_contra! h
    have hlarge : 1 < (A.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := ordered_pair hlarge
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    have hap : a < p := lt_of_le_of_ne (min'_le _ _ hp') hne.symm
    obtain ⟨u, _, hup, hum, hu⟩ := hpair a ha p hp' hap
    obtain ⟨v, hpv, _, hvm, hv⟩ := hpair p hp' q (mem_erase.mp hq).2 hpq
    have huv := hi u hum.le v hvm.le (hu.trans hv.symm)
    omega
  · omega

/-- Count incidences at the first `s` marks of a simple path, starting
at its first vertex with spacing `b`. The only possible extra incidences
come from the `(s-1)*b-1` internal vertices of the marked segment. -/
theorem marked_path (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (s b D : ℕ) (hs : 2 ≤ s) (hb : 0 < b)
    (hd : ∀ x ∈ S, D ≤ deg G S x)
    (l : List V) (hp : IsSimplePath G l) (hsub : ∀ x ∈ l, x ∈ S)
    (hl : (s-1)*b < l.length)
    (hno : ∀ j : ℕ, 1 ≤ j → j < s → ¬ HasC G S (j*b+2)) :
    s*D ≤ S.card + (s-1)*b - 1 := by
  let m := (s-1)*b
  have hmpos : 0 < m := Nat.mul_pos (by omega) hb
  have hml : m < l.length := hl
  let f : ℕ → V := fun i => if h : i < l.length then l[i] else l[0]'(by omega)
  have hm : ∀ i ≤ m, f i ∈ S := by
    intro i hi
    unfold f
    rw [dif_pos (show i < l.length by omega)]
    exact hsub _ (List.getElem_mem _)
  have hinj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j := by
    intro i hi j hj
    unfold f
    rw [dif_pos (show i < l.length by omega), dif_pos (show j < l.length by omega)]
    exact hp.1.getElem_inj_iff.mp
  have ha : ∀ i < m, G.Adj (f i) (f (i+1)) := by
    intro i hi
    unfold f
    rw [dif_pos (show i < l.length by omega), dif_pos (show i+1 < l.length by omega)]
    exact hp.2.getElem i (by omega)
  have hidx : ∀ i ∈ range s, i*b ≤ m := by
    intro i hi
    have := mem_range.mp hi
    exact Nat.mul_le_mul_right b (by omega)
  let A := fun x => (range s).filter fun i => G.Adj (f (i*b)) x
  let I := (Ioo 0 m).image f
  have hcount : ∀ x ∈ S, (A x).card ≤ 1 + if x ∈ I then 1 else 0 := by
    intro x hx
    apply mark_count (b := b) hinj
    intro i hi j hj hij
    obtain ⟨hi', ha₁⟩ := mem_filter.mp hi
    obtain ⟨hj', ha₂⟩ := mem_filter.mp hj
    have he : i*b + (j-i)*b = j*b := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hij.le]
    have hjm := hidx j hj'
    have hmid : ∃ t ≤ (j-i)*b, f (i*b+t) = x := by
      by_contra! hout
      apply hno (j-i) (by omega) (by have := mem_range.mp hj'; omega)
      exact close_segment hm hinj ha (by omega) hx ha₁ (by rw [he]; exact ha₂) hout
    obtain ⟨t, ht, htx⟩ := hmid
    have hne₁ : i*b ≠ i*b+t := fun h => ha₁.ne ((congrArg f h).trans htx)
    have hne₂ : j*b ≠ i*b+t := fun h => ha₂.ne ((congrArg f h).trans htx)
    exact ⟨i*b+t, by omega, by omega, by omega, htx⟩
  have hI : I.card ≤ m - 1 := by
    apply card_image_le.trans
    rw [Nat.card_Ioo, Nat.sub_zero]
  calc
    s*D = ∑ _i ∈ range s, D := by simp
    _ ≤ ∑ i ∈ range s, deg G S (f (i*b)) := by
      exact sum_le_sum fun i hi => hd _ (hm _ (hidx i hi))
    _ = ∑ x ∈ S, (A x).card := by
      simp only [deg, A, card_filter]
      rw [sum_comm]
    _ ≤ ∑ x ∈ S, (1 + if x ∈ I then 1 else 0) := sum_le_sum hcount
    _ = S.card + (S ∩ I).card := by
      rw [sum_add_distrib, sum_ite_mem]
      simp
    _ ≤ S.card + (s-1)*b - 1 := by
      have hc : (S ∩ I).card ≤ I.card := card_le_card inter_subset_right
      change S.card + (S ∩ I).card ≤ S.card + m - 1
      omega

/-- If the minimum degree exceeds the incidence budget, two marks
force a cycle with length two more than their spacing along the path. -/
theorem marked_path_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (s b D : ℕ) (hs : 2 ≤ s) (hb : 0 < b)
    (hd : ∀ x ∈ S, D ≤ deg G S x)
    (l : List V) (hp : IsSimplePath G l) (hsub : ∀ x ∈ l, x ∈ S)
    (hl : (s-1)*b < l.length) (hbig : S.card + (s-1)*b - 1 < s*D) :
    ∃ j : ℕ, 1 ≤ j ∧ j < s ∧ HasC G S (j*b+2) := by
  by_contra! hno
  exact hbig.not_ge (marked_path G S s b D hs hb hd l hp hsub hl hno)

/-- Seven marks force an even cycle of length at least `k/3`.
Choose the largest even length below `2*k` to exclude its next extension. -/
theorem seven_marks_max (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k D : ℕ) (hk : 7 ≤ k) (hd : ∀ x ∈ S, D ≤ deg G S x)
    (hb : S.card + 2*k - 1 < 7*D) (hc : ¬ HasC G S (2*k))
    (l : List V) (hp : IsSimplePath G l) (hs : ∀ x ∈ l, x ∈ S)
    (hl : 2*k - 1 ≤ l.length) :
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧ HasC G S L ∧
      (∀ r, Even r → L < r → r ≤ 2*k → ¬ HasC G S r) := by
  classical
  let b := 2*((k-1)/6)
  have hb₂ : 2 ≤ b := by unfold b; omega
  have hfit : 6*b + 2 ≤ 2*k := by unfold b; omega
  have hlow : k ≤ 3*(b+2) := by unfold b; omega
  obtain ⟨j, hj, hj', hcycle⟩ :=
    marked_path_cycle G S 7 b D (by decide) (by omega) hd l hp hs
      (by change 6*b < l.length; omega)
      (by change S.card + 6*b - 1 < 7*D; omega)
  have hmin : b ≤ j*b := by simpa using Nat.mul_le_mul_right b hj
  have hmax : j*b ≤ 6*b := Nat.mul_le_mul_right b (by omega)
  have hev : Even (j*b+2) := by
    exact (Nat.even_mul.mpr (Or.inr (show Even b by unfold b; rw [Nat.even_iff]; omega))).add
      (show Even (2 : ℕ) by decide)
  let C := (range (2*k+1)).filter fun r => Even r ∧ HasC G S r
  have hmem : j*b+2 ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hev, hcycle⟩
  let L := C.max' ⟨_, hmem⟩
  have hL : j*b+2 ≤ L := le_max' _ _ hmem
  obtain ⟨hr, heven, hhas⟩ := mem_filter.mp (show L ∈ C from max'_mem _ _)
  have hu := mem_range.mp hr
  have hne : L ≠ 2*k := fun h => hc (h ▸ hhas)
  have hmod := Nat.even_iff.mp heven
  have htop : L ≤ 2*k-2 := by omega
  refine ⟨L, by omega, heven, by omega, htop, hhas, ?_⟩
  intro r hr hlt hle hnext
  have hnextmem : r ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega),hr,hnext⟩
  exact hlt.not_ge (le_max' _ _ hnextmem)

/-- The next even length is absent, including when it equals 2*k. -/
theorem seven_marks (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k D : ℕ) (hk : 7 ≤ k) (hd : ∀ x ∈ S, D ≤ deg G S x)
    (hb : S.card + 2*k - 1 < 7*D) (hc : ¬ HasC G S (2*k))
    (l : List V) (hp : IsSimplePath G l) (hs : ∀ x ∈ l, x ∈ S)
    (hl : 2*k - 1 ≤ l.length) :
    ∃ L : ℕ, 4 ≤ L ∧ Even L ∧ k ≤ 3*L ∧ L ≤ 2*k-2 ∧ HasC G S L ∧ ¬ HasC G S (L+2) := by
  obtain ⟨L,hL,hev,hl,hu,hc',hmax⟩ := seven_marks_max G S k D hk hd hb hc l hp hs hl
  refine ⟨L,hL,hev,hl,hu,hc',hmax _ ?_ (by omega) (by omega)⟩
  exact hev.add (by decide : Even (2 : ℕ))

end Even556
