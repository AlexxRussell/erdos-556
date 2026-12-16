module

public import Erdos556Lib.C7C8Cert

@[expose] public section

/-!
# The eight-cycle branch

Choose an eight-cycle with as many induced edges as possible. Each
certificate is transferred through its injective labelling. The minimum
degree sum on the cycle is used throughout, including at orders 14 and 15.
-/

open SimpleGraph Finset

namespace R3OddSmall
namespace C8
open C7Seed

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {V : Type*} {G : SimpleGraph V} {A B C R S T U H K : Finset V} {x y z : V}
  {v : Ix → V} {g b f t k m n : ℕ}

variable [DecidableEq V] [DecidableRel G.Adj]

/-! ## Counting on the cycle and its complement -/

lemma split_edges (G : SimpleGraph V) [DecidableRel G.Adj] (sub : A ⊆ B) :
    edgeCount G B = edgeCount G A + edgeCount G (B \ A) + crossEdges G A (B \ A) := by
  conv => lhs; rw [← union_sdiff_of_subset sub, edgeCount_union_disjoint G disjoint_sdiff]

lemma split_cross (G : SimpleGraph V) [DecidableRel G.Adj] (sub : A ⊆ B) (C : Finset V) :
    crossEdges G B C = crossEdges G A C + crossEdges G (B \ A) C := by
  conv => lhs; rw [← union_sdiff_of_subset sub, crossEdges_union_left G disjoint_sdiff]

lemma deg_bound (sub : ∀ y ∈ A, G.Adj x y → y ∈ B) : degIn G A x ≤ B.card := by
  apply card_le_card
  intro y hy; exact sub _ (mem_filter.mp hy).1 (mem_filter.mp hy).2

lemma deg_pos (h : 0 < degIn G A x) : ∃ a ∈ A, G.Adj x a := by
  obtain ⟨a,ha⟩ := card_pos.mp h
  exact ⟨a,mem_filter.mp ha⟩

lemma pos_deg (hy : y ∈ A) (e : G.Adj x y) : 0 < degIn G A x :=
  card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩

lemma cross_self (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    crossEdges G C C = 2*edgeCount G C := (two_mul_edgeCount G C).symm

structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (S C R : Finset V) : Prop where
  free : Free G S
  no : ¬ HasK44Minus2e G S
  alpha : Alpha G S
  card : C.card = 8
  size : R.card ≤ 17
  ds : Disjoint C R
  all : C ∪ R = S
  sub : ∀ T ⊆ R, edgeCount G T ≤ M14 T.card
  low : ∀ x ∈ S, delta R.card ≤ degIn G S x
  cap : edgeCount G C ≤ 13
  top : ∀ x ∈ R, degIn G C x ≤ 3

namespace Core
variable (c : Core G S C R)
include c

lemma cs : C ⊆ S := c.all ▸ (subset_union_left : C ⊆ C ∪ R)
lemma rs : R ⊆ S := c.all ▸ (subset_union_right : R ⊆ C ∪ R)
lemma out (hx : x ∈ R) : x ∉ C := fun h => disjoint_left.mp c.ds h hx
lemma deg (hx : x ∈ S) : delta R.card ≤ degIn G C x + degIn G R x := by
  rw [← deg_add G c.ds,c.all]; exact c.low _ hx

lemma demand (asub : A ⊆ C) :
    A.card * delta R.card ≤ crossEdges G A C + crossEdges G R A := by
  rw [crossEdges_comm G R A,crossEdges_eq_sum_deg,crossEdges_eq_sum_deg,← sum_add_distrib]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := A) (fun x hx => c.deg (c.cs (asub hx)))

lemma total : 8 * delta R.card ≤ 2 * edgeCount G C + crossEdges G R C := by
  have q := c.demand (Subset.refl C); rw [c.card,cross_self] at q; exact q

lemma add : edgeCount G S = edgeCount G C + crossEdges G R C + edgeCount G R := by
  rw [← c.all,edgeCount_union_disjoint G c.ds,crossEdges_comm,add_right_comm]

lemma sizeEq : S.card = 8+R.card := by rw [← c.all,card_union_of_disjoint c.ds,c.card]

lemma base : edgeCount G R ≤ M14 R.card := c.sub _ Subset.rfl

lemma bound : crossEdges G R C ≤ 3*R.card := by rw [mul_comm]; exact cut_le c.top

lemma edge_split (sub : A ⊆ R) :
    edgeCount G R ≤ M14 (R.card-A.card) + edgeCount G A + crossEdges G A (R \ A) := by
  have q := c.sub (R \ A) sdiff_subset
  rw [card_sdiff_of_subset sub] at q
  rw [split_edges G sub]
  omega

lemma tripleCost (sub : H ⊆ R) (lo : ∀ x ∈ R \ H, degIn G C x ≤ 2) :
    crossEdges G R C ≤ 2*R.card+H.card := by
  have q := cut_le (fun x hx => c.top x (sub hx))
  have d := cut_le lo
  have h := card_sdiff_add_card_eq_card sub
  rw [split_cross G sub]; omega

lemma ban (hx : x ∈ R) (hy : y ∈ R) {a b : V} (xa : G.Adj x a) (yb : G.Adj y b)
    (p : Route G C 4 a b) : ¬ G.Adj x y :=
  ban4 c.free c.cs (c.rs hx) (c.rs hy) (c.out hx) (c.out hy) xa yb p

lemma sparse (ec : edgeCount G C ≤ 12) (h : ∀ x ∈ R, degIn G C x ≤ 2) :
    edgeCount G S ≤ M14 S.card := by
  have ds := c.total
  have cross := cut_le h
  have bound := countA c.size (by omega)
  have r := c.base
  rw [c.sizeEq,c.add]; omega

end Core

omit [DecidableRel G.Adj] in
lemma part_sub (v : Ix → V) (s : ℕ) : part v s ⊆ univ.image v :=
  image_mono v (subset_univ _)

structure View (G : SimpleGraph V) [DecidableRel G.Adj] (S C R : Finset V)
    (v : Ix → V) (g b f t k : ℕ) : Prop extends Core G S C R where
  ring : RingOn G S v
  eq : C = univ.image v
  real : Realizes G v g
  four : Supported step4 g b
  five : Supported step5 g f
  two : Supported step2 g t
  shape : kind g b f t k = true
  ext : ∀ x ∈ R, allowed k b (neigh G v x) = true

namespace View
variable (d : View G S C R v g b f t k)
include d

lemma cost (s : ℕ) : crossEdges G (part v s) C = charge g s := by
  rw [d.eq]; exact d.ring.sum d.real s

lemma ec : 2*edgeCount G C = charge g 255 := by
  have e := d.cost 255
  rw [part,allBits,← d.eq,cross_self] at e
  exact e

lemma pc (x : V) : degIn G C x = pop (neigh G v x) := by
  rw [d.eq]; exact neigh_deg d.ring x

lemma rule3 (hx : x ∈ R) (h3 : degIn G C x = 3) : rule k b (neigh G v x) = true := by
  rw [d.pc] at h3
  have q := d.ext _ hx
  rw [allowed,Bool.and_eq_true] at q
  have q' := q.1
  rw [Bool.and_eq_true] at q'
  simpa [h3] using q'.2

lemma block (hx : x ∈ R) (hy : y ∈ R) {s : ℕ}
    (h : forces b (neigh G v x) s = true) (pos : 0 < degIn G (part v s) y) :
    ¬ G.Adj x y := by
  obtain ⟨a,ha,ya⟩ := deg_pos pos
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have q := checked h i.isLt
  rw [mem_bits.mp hi,Bool.not_true,Bool.false_or] at q
  obtain ⟨j,xj,e⟩ := meet q
  intro adj
  exact d.ban hy hx ya ((neigh_bit G v x j).mp xj) (by rw [d.eq]; exact path4 d.ring d.real d.four i j e)
    adj.symm

end View

/-! ## Rectangles and independent sets -/

lemma rectangle_delete (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (ha : 4 ≤ A.card) {n : ℕ} (sub : ∀ x ∈ A, crossEdges G (A.erase x) B ≤ n) :
    crossEdges G A B ≤ A.card*n/(A.card-1) := by
  obtain ⟨x,hx,lo⟩ := exists_min_image A (degIn G B) (card_pos.mp (by omega))
  have low : A.card * degIn G B x ≤ crossEdges G A B := by
    rw [crossEdges_eq_sum_deg]
    simpa using sum_le_sum lo
  have eq : crossEdges G (A.erase x) B + degIn G B x = crossEdges G A B := by
    rw [crossEdges_eq_sum_deg,crossEdges_eq_sum_deg,sum_erase_add _ _ hx]
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_sub,Nat.mul_one,mul_comm (crossEdges G A B)]
  have le := Nat.mul_le_mul_left A.card (sub x hx)
  have e := congrArg (fun i => A.card*i) eq
  rw [mul_add] at e
  omega

theorem rectangle (no : ¬ HasK44Minus2e G S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (ds : Disjoint A B) (ha : A.card ≤ 25) (hb : B.card ≤ 25) :
    crossEdges G A B ≤ z14 A.card B.card := by
  induction hn : A.card+B.card using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    by_cases sm : A.card < 4 ∨ B.card < 4
    · rw [z14,if_pos sm]; exact crossEdges_le_mul ..
    by_cases big : 4 < A.card ∨ 4 < B.card
    · rw [z14_step ha hb (by omega) (by omega) big]
      apply le_min
      · apply rectangle_delete _ _ (by omega)
        intro x hx
        have e := card_erase_of_mem hx
        rw [← e]
        exact ih _ (by omega) ((erase_subset ..).trans asub) bsub
          (ds.mono_left (erase_subset ..)) (by omega) hb rfl
      · rw [crossEdges_comm]
        apply rectangle_delete _ _ (by omega)
        intro x hx
        have e := card_erase_of_mem hx
        rw [crossEdges_comm, ← e]
        exact ih _ (by omega) asub ((erase_subset ..).trans bsub)
          (ds.mono_right (erase_subset ..)) ha (by omega) rfl
    have a : A.card = 4 := by omega
    have b : B.card = 4 := by omega
    rw [a,b]
    exact Nat.le_of_not_gt (fun he => no ⟨A,B,asub,bsub,ds,a,b,he⟩)

omit [DecidableRel G.Adj] in
lemma Indep.join (ia : Indep G A) (ib : Indep G B)
    (no : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Indep G (A ∪ B) := by
  intro x hx y hy e
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact ia x h y k e
  · exact no x h y k e
  · exact no y k x h e.symm
  · exact ib x h y k e

omit [DecidableRel G.Adj] in
lemma Alpha.add (al : Alpha G S) (a : A ⊆ S) (b : B ⊆ S) (d : Disjoint A B)
    (ia : Indep G A) (ib : Indep G B) (no : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    A.card + B.card ≤ 9 := by
  rw [← card_union_of_disjoint d]; exact al _ (union_subset a b) (ia.join ib no)

lemma Alpha.sat (al : Alpha G S) (a : A ⊆ S) (ia : Indep G A)
    (sz : A.card = 9) (xs : x ∈ S) (xo : x ∉ A) : 0 < degIn G A x := by
  by_contra! h
  have hi : Indep G {x} := by
    intro u hu v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]; simp
  have t := al.add (singleton_subset_iff.mpr xs) a (disjoint_singleton_left.mpr xo) hi ia
    (by intro u hu y hy e; rw [mem_singleton.mp hu] at e; exact (pos_deg hy e).not_ge h)
  rw [card_singleton] at t; omega

/-! ## Triples blocking the entire cycle -/

def high (G : SimpleGraph V) [DecidableRel G.Adj] (C R : Finset V) :=
  R.filter (fun x => degIn G C x = 3)

lemma Core.small (c : Core G S C R) (h : x ∈ R \ high G C R) : degIn G C x ≤ 2 := by
  obtain ⟨hx,n⟩ := mem_sdiff.mp h
  have q := c.top _ hx
  exact Nat.le_of_lt_succ (lt_of_le_of_ne q fun e => n (mem_filter.mpr ⟨hx,e⟩))

lemma Core.fullBlock (c : Core G S C R) (block : ∀ x ∈ high G C R, ∀ y ∈ R,
    0 < degIn G C y → ¬ G.Adj x y) : edgeCount G S ≤ M14 S.card := by
  let H := high G C R
  let Z := R.filter (fun x => degIn G C x = 0)
  have hr : H ⊆ R := filter_subset ..
  have zr : Z ⊆ R := filter_subset ..
  have zt : Z ⊆ R \ H := by
    intro x hx
    exact mem_sdiff.mpr ⟨zr hx,fun h => by
      have eq : degIn G C x = 3 := (mem_filter.mp h).2
      exact (by omega : 3 ≠ 0) (eq.symm.trans (mem_filter.mp hx).2)⟩
  have hit (x) (hx : x ∈ H) (y) (hy : y ∈ R) (e : G.Adj x y) : y ∈ Z :=
    mem_filter.mpr ⟨hy,Nat.eq_zero_of_not_pos fun pos => block x hx y hy pos e⟩
  have ih : Indep G H := fun x hx y hy => block x hx y (hr hy)
    (by rw [show degIn G C y = 3 from (mem_filter.mp hy).2]; decide)
  have hh := c.alpha H (hr.trans c.rs) ih
  have sat (n : H.card = 9) : H.card+Z.card = R.card := by
    have eq : R \ H = Z := by
      refine Subset.antisymm ?_ zt
      intro y hy
      obtain ⟨yr,yo⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,e⟩ := deg_pos (c.alpha.sat (hr.trans c.rs) ih n (c.rs yr) yo)
      exact hit x hx y yr e.symm
    rw [← eq,add_comm,card_sdiff_add_card_eq_card hr]
  have low : H.card = 0 ∨ delta R.card ≤ 3+Z.card := by
    by_cases a : H.card = 0
    · exact .inl a
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero a)
    have q := c.deg (c.rs (hr hx))
    rw [show degIn G C x = 3 from (mem_filter.mp hx).2] at q
    exact .inr (q.trans (Nat.add_le_add_left (deg_bound (hit x hx)) 3))
  have cost : crossEdges G R C + 2*Z.card ≤ 2*R.card+H.card := by
    have a := cut_le (fun x hx => c.top x (hr hx))
    have d := cut_le (A := (R \ H) \ Z) (fun x hx => c.small (mem_sdiff.mp hx).1)
    have e := cut_le (G := G) (A := Z) (B := C) (b := 0)
      (fun x hx => le_of_eq (mem_filter.mp hx).2)
    have s := card_sdiff_add_card_eq_card hr
    have t := card_sdiff_add_card_eq_card zt
    rw [split_cross G hr,split_cross G zt]; omega
  have zip := cut_le (A := H) (B := R \ H) (G := G)
    (fun x hx => deg_bound (B := Z) (fun y hy => hit x hx y (mem_sdiff.mp hy).1))
  have rem := c.edge_split hr
  rw [edgeCount_indep_eq_zero G ih] at rem
  have hsize := card_sdiff_add_card_eq_card hr
  have zsize := card_le_card zt
  have ds := c.total
  have ec := c.cap
  have fin := countB c.size hh (z := Z.card) (by omega) low (by omega) sat
  have r := c.base
  rw [c.sizeEq,c.add]
  omega

/-! ## A cut with no edges between two specified sets -/

lemma cover (G : SimpleGraph V) [DecidableRel G.Adj] (a : A ⊆ R) (d : Disjoint A K)
    (no : ∀ x ∈ A, ∀ y ∈ K, ¬ G.Adj x y) :
    edgeCount G R ≤ edgeCount G (R \ K) + edgeCount G (R \ A) := by
  have sub : A ⊆ R \ K := fun x hx => mem_sdiff.mpr ⟨a hx,disjoint_left.mp d hx⟩
  have le : crossEdges G A (R \ A) ≤ crossEdges G A ((R \ K) \ A) := by
    rw [crossEdges_eq_sum_deg,crossEdges_eq_sum_deg]
    refine sum_le_sum fun x hx => card_le_card ?_
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    obtain ⟨yr,yo⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yr,fun yk => no _ hx _ yk e⟩,yo⟩,e⟩
  have h1 := split_edges G a
  have h2 := split_edges G sub
  omega

lemma Core.cut (c : Core G S C R) (a : A ⊆ R) (u : U ⊆ C)
    (miss : ∀ x ∈ A, degIn G U x = 0)
    (bound : ∀ x ∈ R, degIn G U x ≤ 2)
    (no : ∀ x ∈ A, ∀ y ∈ R, 0 < degIn G U y → ¬ G.Adj x y) :
    ∃ k, A.card + k ≤ R.card ∧ U.card * delta R.card ≤ crossEdges G U C + 2*k ∧
      edgeCount G R ≤ min (M14 R.card) (M14 (R.card-k)+M14 (R.card-A.card)) := by
  let K := R.filter (fun x => 0 < degIn G U x)
  have kr : K ⊆ R := filter_subset ..
  have ds : Disjoint A K := disjoint_left.mpr fun x hx hk =>
    (Nat.ne_of_gt (mem_filter.mp hk).2) (miss x hx)
  have e := cover G a ds (fun x hx y hy => no x hx y (kr hy) (mem_filter.mp hy).2)
  have l := c.sub (R \ K) sdiff_subset
  have r := c.sub (R \ A) sdiff_subset
  rw [card_sdiff_of_subset kr] at l
  rw [card_sdiff_of_subset a] at r
  refine ⟨K.card,?_,?_,le_min c.base (e.trans (Nat.add_le_add l r))⟩
  · rw [← card_union_of_disjoint ds]; exact card_le_card (union_subset a kr)
  have q := c.demand u
  have t := cut_le (fun x hx => bound x (kr hx))
  have z := cut_le (G := G) (B := U) (A := R \ K) (b := 0) (by
    intro x hx
    exact Nat.le_of_not_gt fun pos => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,pos⟩))
  rw [split_cross G kr] at q
  omega

lemma View.single (d : View G S C R v g b f t 1) : edgeCount G S ≤ M14 S.card := by
  have sh := d.shape
  simp only [kind,show (1 == 0) = false by decide,show (1 == 1) = true by decide,
    Bool.false_eq_true, ↓reduceIte,Bool.and_eq_true,beq_iff_eq] at sh
  let U := part v 240
  let H := high G C R
  have hr : H ⊆ R := filter_subset ..
  have hit (x) (hx : x ∈ H) : degIn G U x = 0 ∧ forces b (neigh G v x) 240 = true := by
    have h := d.rule3 (hr hx) (mem_filter.mp hx).2
    rw [show U = part v 240 from rfl,d.ring.restrict]
    simpa [rule] using h
  have cap (x) (hx : x ∈ R) : degIn G U x ≤ 2 := by
    by_cases h : x ∈ H
    · exact (hit x h).1.le.trans (by decide)
    exact (deg_mono G (show U ⊆ C by rw [d.eq]; exact part_sub ..) x).trans
      (d.toCore.small (mem_sdiff.mpr ⟨hx,h⟩))
  obtain ⟨j,hj,need,rest⟩ := d.toCore.cut hr (show U ⊆ C by rw [d.eq]; exact part_sub ..)
    (fun x hx => (hit x hx).1) cap (fun x hx y hy => d.block (hr hx) hy (hit x hx).2)
  have co := d.cost 240
  have u : U.card = 4 := (d.ring.card 240).trans (by decide)
  rw [u,show crossEdges G U C = 8 from co.trans sh.2] at need
  have ec := d.ec.trans sh.1
  have tot := d.toCore.total
  have cross := d.toCore.bound
  have fin := (countD d.size hj).1 need (by omega)
  have low := d.toCore.tripleCost hr (fun _ => d.toCore.small)
  rw [d.toCore.add,d.toCore.sizeEq]; omega

/-! ## Alternating sides -/

def Same (G : SimpleGraph V) (C A : Finset V) (n : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Route G C n x y

omit [DecidableRel G.Adj] in
lemma alt (s : ℕ) (hs : s = 85 ∨ s = 170) (i : Ix) :
    i ∈ bits s ↔ i.val%2 = (if s = 85 then 0 else 1) := by
  rw [mem_bits]
  rcases hs with rfl|rfl <;> revert i <;> decide

omit [DecidableRel G.Adj] in
lemma sides (p : RingOn G S v) (real : Realizes G v g) (bp : bip g = true) :
    Disjoint (part v 85) (part v 170) ∧ part v 85 ∪ part v 170 = univ.image v ∧
    Indep G (part v 85) ∧ Indep G (part v 170) := by
  have a := alt 85 (.inl rfl)
  have b := alt 170 (.inr rfl)
  have ind (s : ℕ) (hs : s = 85 ∨ s = 170) : Indep G (part v s) := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have eq := ((alt s hs i).mp hi).trans ((alt s hs j).mp hj).symm
    have q := checked (checked bp i.isLt) j.isLt
    simp [eq,(real i j).mp e] at q
  refine ⟨disjoint_left.mpr ?_,?_,ind 85 (.inl rfl),ind 170 (.inr rfl)⟩
  · intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    have := p.inj e
    subst j
    have h1 := (a i).mp hi; have h2 := (b i).mp hj
    simp at h1 h2; omega
  · have u : bits 85 ∪ bits 170 = univ := by
      ext i; rw [mem_union,a,b]; simp; omega
    rw [part,part,← image_union,u]

lemma View.same4 (d : View G S C R v g b f t k) (h : same b n = true) :
    Same G C (part v n) 4 := by
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have q := checked (checked h i.isLt) j.isLt
  have ij : i.val ≠ j.val := fun e => ne (congrArg v (Fin.ext e))
  simp [mem_bits.mp hi,mem_bits.mp hj,ij] at q
  rw [d.eq]; exact path4 d.ring d.real d.four i j q

lemma View.same2 (d : View G S C R v g b f t k) (h : same t n = true) :
    Same G C (part v n) 2 := by
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have q := checked (checked h i.isLt) j.isLt
  have ij : i.val ≠ j.val := fun e => ne (congrArg v (Fin.ext e))
  simp [mem_bits.mp hi,mem_bits.mp hj,ij] at q
  rw [d.eq]; exact path2 d.ring d.real d.two i j q

lemma Core.ind (c : Core G S C R) (sub : H ⊆ R)
    (four : Same G C A 4) (hi : ∀ x ∈ H, 2 ≤ degIn G A x) : Indep G H := by
  intro x hx y hy e
  obtain ⟨a,ha,xa,_⟩ := neighbor_ne (hi x hx) x
  obtain ⟨b,hb,yb,ne⟩ := neighbor_ne (hi y hy) a
  exact c.ban (sub hx) (sub hy) xa yb (four a ha b hb ne.symm) e

lemma zero_sep (h : degIn G A x = 0) (hy : y ∈ A) : ¬ G.Adj x y :=
  fun e => (Nat.ne_of_gt (pos_deg hy e)) h

lemma Core.five (c : Core G S C R) (asub : A ⊆ C) (ia : Indep G A) (a4 : A.card = 4)
    (hs : H ⊆ R) (ih : Indep G H) (miss : ∀ x ∈ H, degIn G A x = 0) : H.card ≤ 5 := by
  have q := c.alpha.add (hs.trans c.rs) (asub.trans c.cs) (c.ds.symm.mono hs asub) ih ia
    (fun x hx _ hy => zero_sep (miss x hx) hy)
  omega

lemma indicator (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :
    (∑ y ∈ A, if G.Adj y x then 1 else 0) = degIn G A x := by
  rw [degIn,card_filter]
  exact sum_congr rfl fun i _ => by simp only [G.adj_comm i x]

lemma Core.fiveRest (c : Core G S C R) (ec : edgeCount G C = 10) (sz : R.card = 5)
    (_sub : H ⊆ high G C R) (size : H.card ≤ 3)
    (no : ∀ x ∈ high G C R, x ∉ H → ∀ y ∈ high G C R, ¬ G.Adj x y) :
    edgeCount G S ≤ M14 S.card := by
  let P := high G C R
  have pr : P ⊆ R := filter_subset ..
  have cost := c.tripleCost pr (fun _ => c.small)
  have base := c.base
  rw [sz,show M14 5 = 10 by decide] at base
  rw [c.add,c.sizeEq,sz,show M14 (8+5) = 33 by decide]
  by_cases h : P.card ≤ 3
  · omega
  obtain ⟨x,hx,xo⟩ := exists_mem_notMem_of_card_lt_card (show H.card < P.card by omega)
  have du : degIn G R x ≤ (R \ P).card :=
    deg_bound fun y hy e => mem_sdiff.mpr ⟨hy,fun hp => no x hx xo y hp e⟩
  have r := c.sub _ (erase_subset x R)
  rw [card_erase_of_mem (pr hx),sz,show M14 (5-1) = 6 by decide] at r
  have q := card_sdiff_add_card_eq_card pr
  rw [edgeCount_erase G (pr hx)]
  omega

lemma View.double (d : View G S C R v g b f t 3) : edgeCount G S ≤ M14 S.card := by
  have sh := d.shape
  simp [kind] at sh
  obtain ⟨⟨⟨⟨ec,cu⟩,six⟩,bp⟩,p4⟩ := sh
  have ec' : edgeCount G C = 10 := by have := d.ec.trans ec; omega
  let E := part v 85
  let O := part v 170
  let U := part v 241
  obtain ⟨ds,un,_,io⟩ := sides d.ring d.real bp
  rw [← d.eq] at un
  have c := d.toCore
  have es : E ⊆ C := by rw [d.eq]; exact part_sub ..
  have os : O ⊆ C := by rw [d.eq]; exact part_sub ..
  have us : U ⊆ C := by rw [d.eq]; exact part_sub ..
  have split (x : V) : degIn G C x = degIn G E x + degIn G O x := by
    rw [← un]; exact deg_add G ds x
  let H := (high G C R).filter (fun x => neigh G v x = 14)
  have sub : H ⊆ high G C R := filter_subset ..
  have hr : H ⊆ R := sub.trans (filter_subset ..)
  have cases3 (x) (hx : x ∈ high G C R) :
      (neigh G v x = 14 ∧ forces b (neigh G v x) 241 = true) ∨
      (neigh G v x = 21 ∧ forces b (neigh G v x) 85 = true) := by
    simpa [rule] using d.rule3 (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have ha (x) (hx : x ∈ H) := (mem_filter.mp hx).2
  have hb (x) (hx : x ∈ high G C R) (xo : x ∉ H) :=
    (cases3 x hx).resolve_left fun a => xo (mem_filter.mpr ⟨hx,a.1⟩)
  have miss (x) (hx : x ∈ H) : degIn G U x = 0 := by
    unfold U; rw [d.ring.restrict,ha x hx]; decide
  have cap (x) (hx : x ∈ R) : degIn G U x ≤ 2 := by
    by_cases q : x ∈ high G C R
    · unfold U; rw [d.ring.restrict]
      rcases cases3 x q with h|h <;> rw [h.1] <;> decide
    exact (deg_mono G us x).trans (c.small (mem_sdiff.mpr ⟨hx,q⟩))
  have no (x) (hx : x ∈ H) (y) (hy : y ∈ R) :
      0 < degIn G U y → ¬ G.Adj x y := by
    have h := (cases3 x (sub hx)).resolve_right (fun h => by have := ha x hx; omega)
    exact d.block (hr hx) hy h.2
  obtain ⟨j,hj,need,rest⟩ := c.cut hr us miss cap no
  rw [show U.card = 5 from (d.ring.card 241).trans (by decide),
      show crossEdges G U C = 12 from (d.cost 241).trans cu] at need
  by_cases sz : R.card = 5
  · rw [sz,show delta 5 = 3 by decide] at need
    refine c.fiveRest ec' sz sub (by omega) ?_
    intro x hx xo y hy
    have pos : 0 < degIn G (part v 85) y := by
      rw [d.ring.restrict]; rcases cases3 y hy with h|h <;> rw [h.1] <;> decide
    exact d.block (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hb x hx xo).2 pos
  let P := R.filter (fun x => 2 ≤ degIn G E x ∧ degIn G O x = 0)
  have pr : P ⊆ R := filter_subset ..
  have pp := c.ind pr (d.same4 p4) (fun _ h => (mem_filter.mp h).2.1)
  have hp := c.five os io ((d.ring.card 170).trans (by decide)) pr pp
    (fun _ h => (mem_filter.mp h).2.2)
  have localCost (x) (hx : x ∈ R) :
      degIn G C x + (if G.Adj x (v 6) then 1 else 0) ≤
      2 + (if x ∈ H then 1 else 0) + (if x ∈ P then 1 else 0) := by
    by_cases h : x ∈ high G C R
    · have three := (mem_filter.mp h).2
      have nn : ¬ G.Adj x (v 6) := by
        rw [← neigh_bit]
        rcases cases3 x h with q|q <;> rw [q.1] <;> decide
      rw [if_neg nn]
      by_cases m : x ∈ H
      · rw [if_pos m]; omega
      have mem : x ∈ P := by
        refine mem_filter.mpr ⟨hx,?_⟩
        unfold E O; rw [d.ring.restrict,d.ring.restrict,(hb x h m).1]; decide
      rw [if_pos mem]; omega
    have lt := c.small (mem_sdiff.mpr ⟨hx,h⟩)
    by_cases e : G.Adj x (v 6)
    · rw [if_pos e]
      by_cases two : 2 ≤ degIn G C x
      · have rule := d.ext x hx
        have test : (neigh G v x).testBit 6 = true := (neigh_bit G v x 6).mpr e
        have hi : ¬ pop (neigh G v x) ≤ 1 := by rw [← d.pc]; omega
        have oz : degIn G O x = 0 := by
          unfold O; rw [d.ring.restrict]
          rw [allowed,Bool.and_eq_true] at rule
          simpa [test,hi] using rule.2
        have eq := split x
        have mem : x ∈ P := mem_filter.mpr ⟨hx,by omega,oz⟩
        rw [if_pos mem]; omega
      omega
    rw [if_neg e]; omega
  have cost := sum_le_sum localCost
  have sumcard (T : Finset V) (tr : T ⊆ R) :
      (∑ x ∈ R, if x ∈ T then 1 else 0) = T.card := by
    rw [sum_ite_mem,inter_eq_right.mpr tr]; simp
  simp only [sum_add_distrib,indicator,← crossEdges_eq_sum_deg,sumcard H hr,sumcard P pr,
    sum_const,smul_eq_mul] at cost
  have sx := c.deg (d.ring.mem 6)
  have di : degIn G C (v 6) = 2 := by rw [d.eq,d.ring.degree (d.real 6)]; exact six
  have tot := c.total
  have bd := c.bound
  have goal := (countD c.size hj).2 need (by omega) sz
  rw [c.add,c.sizeEq]
  omega

/-! ## Expanding the alternating sides -/

omit [DecidableRel G.Adj] in
lemma RingOn.arc (p : RingOn G S v) (i : Ix) :
    Route G (univ.image v) 3 (v i) (v (i+3)) := by
  have nd : ∀ j : Ix, [j,j+1,j+2,j+3].Nodup := by decide
  have e (a : Ix) : G.Adj (v (i+a)) (v (i+(a+1))) := by
    rw [← add_assoc]; exact p.step _
  refine ⟨[v (i+1),v (i+2)],rfl,(nd i).map p.inj,?_,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨p.step i,List.isChain_cons_cons.mpr
      ⟨e 1,List.isChain_cons_cons.mpr ⟨e 2,by simp⟩⟩⟩
  · intro z hz
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)

def far (i j : Ix) := j = i+3 ∨ i = j+3
instance (i j : Ix) : Decidable (far i j) := by unfold far; infer_instance

lemma twoPairs (i j a b : Ix) (hi : i.val%2 = 0) (hj : j.val%2 = 0) (ne : i ≠ j)
    (ha : a.val%2 = 1) (hb : b.val%2 = 1) (ab : a ≠ b) :
    far i a ∨ far i b ∨ far j a ∨ far j b := by
  revert hi hj ne ha hb ab
  revert j a b
  fin_cases i <;> decide +kernel

lemma pair_on (h : 2 ≤ degIn G (part v n) x) :
    ∃ i j : Ix, i ∈ bits n ∧ j ∈ bits n ∧ i ≠ j ∧ G.Adj x (v i) ∧ G.Adj x (v j) := by
  obtain ⟨a,ha,e,_⟩ := neighbor_ne h x
  obtain ⟨b,hb,f,ne⟩ := neighbor_ne h a
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact ⟨i,j,hi,hj,fun q => ne (congrArg v q.symm),e,f⟩

lemma RingOn.between (p : RingOn G S v)
    (hx : 2 ≤ degIn G (part v 85) x) (hy : 2 ≤ degIn G (part v 170) y) :
    ∃ a b, G.Adj x a ∧ G.Adj y b ∧ Route G (univ.image v) 3 a b := by
  obtain ⟨i,j,hi,hj,ne,xi,xj⟩ := pair_on hx
  obtain ⟨a,b,ha,hb,ab,ya,yb⟩ := pair_on hy
  have l (i) (h : i ∈ bits 85) : i.val%2 = 0 := (alt 85 (.inl rfl) i).mp h
  have r (i) (h : i ∈ bits 170) : i.val%2 = 1 := (alt 170 (.inr rfl) i).mp h
  have arc (i j) (h : far i j) : Route G (univ.image v) 3 (v i) (v j) := by
    rcases h with h|h
    · rw [h]; exact p.arc _
    · rw [h]; exact (p.arc _).flip
  rcases twoPairs i j a b (l _ hi) (l _ hj) ne (r _ ha) (r _ hb) ab with e|e|e|e
  · exact ⟨_,_,xi,ya,arc _ _ e⟩
  · exact ⟨_,_,xi,yb,arc _ _ e⟩
  · exact ⟨_,_,xj,ya,arc _ _ e⟩
  · exact ⟨_,_,xj,yb,arc _ _ e⟩

omit [DecidableRel G.Adj] in
lemma extend {n : ℕ} {a b : V} (p : Route G C n a b)
    (xa : G.Adj x a) (yb : G.Adj y b) (xo : x ∉ C) (yo : y ∉ C)
    (ne : x ≠ y) (xs : x ∈ T) (ys : y ∈ T) (sub : C ⊆ T) :
    Route G T (n+2) x y := by
  have h : y ∉ insert x C := fun e => (mem_insert.mp e).elim ne.symm yo
  exact ((p.pre xa xo).flip.pre yb h).flip.mono (insert_subset ys (insert_subset xs sub))

def Across (G : SimpleGraph V) (C A B : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ B, Route G C 5 x y

lemma View.across (d : View G S C R v g b f t k) (h : across f = true) :
    Across G C (part v 85) (part v 170) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have e : i.val%2 = 0 := (alt 85 (.inl rfl) i).mp hi
  have o : j.val%2 = 1 := (alt 170 (.inr rfl) j).mp hj
  have q := checked (checked h i.isLt) j.isLt
  simp [e,o] at q
  rw [d.eq]; exact path5 d.ring d.real d.five i j q

omit [DecidableRel G.Adj] in
lemma Across.sep (p : Across G C A B) (free : Free G S) (cs : C ⊆ S)
    (xs : x ∈ S) (xo : x ∉ C) (ha : y ∈ A) (hb : z ∈ B)
    (xy : G.Adj x y) (xz : G.Adj x z) : False :=
  free.close (((p _ ha _ hb).pre xy xo).mono (insert_subset xs cs)) xz

def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (R A : Finset V) :=
  R.filter fun x => 2 ≤ degIn G A x

lemma View.expand (d : View G S C R v g b f t k)
    (a : A = part v 85) (b' : B = part v 170)
    (hs : H = heavy G R A) (ks : K = heavy G R B) (dis : Disjoint H K)
    (four : Same G C A 4) (four' : Same G C B 4) (five : Across G C A B) :
    Across G (C ∪ (H ∪ K)) (A ∪ K) (B ∪ H) := by
  have hi (x) (hx : x ∈ H) : x ∈ R ∧ 2 ≤ degIn G A x := mem_filter.mp (hs ▸ hx : x ∈ heavy G R A)
  have kj (x) (hx : x ∈ K) : x ∈ R ∧ 2 ≤ degIn G B x := mem_filter.mp (ks ▸ hx : x ∈ heavy G R B)
  have sub : C ⊆ C ∪ (H ∪ K) := subset_union_left
  intro x hx y hy
  rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with by'|hy
  · exact (five _ ax _ by').mono sub
  · obtain ⟨u,hu,e,n⟩ := neighbor_ne (hi _ hy).2 x
    exact (((four _ hu _ ax n).pre e (d.toCore.out (hi _ hy).1)).mono
      (insert_subset (mem_union_right _ (mem_union_left _ hy)) sub)).flip
  · obtain ⟨u,hu,e,n⟩ := neighbor_ne (kj _ kx).2 y
    exact ((four' _ hu _ by' n).pre e (d.toCore.out (kj _ kx).1)).mono
      (insert_subset (mem_union_right _ (mem_union_right _ kx)) sub)
  · have xx := kj _ kx
    have yy := hi _ hy
    rw [a] at yy
    rw [b'] at xx
    obtain ⟨u,w,yu,xw,p⟩ := d.ring.between yy.2 xx.2
    rw [← d.eq] at p
    exact extend p.flip xw yu (d.toCore.out xx.1) (d.toCore.out yy.1)
      (fun e => disjoint_left.mp dis hy (e ▸ kx)) (mem_union_right _ (mem_union_right _ kx))
      (mem_union_right _ (mem_union_left _ hy)) sub

lemma Core.lift4 (c : Core G S C R) (hr : H ⊆ R) (hi : ∀ x ∈ H, 2 ≤ degIn G A x)
    (sub : C ∪ H ⊆ T) (p : Same G C A 2) : Same G T H 4 := by
  intro x hx y hy ne
  obtain ⟨a,ha,xa,_⟩ := neighbor_ne (hi _ hx) x
  obtain ⟨b,hb,yb,n⟩ := neighbor_ne (hi _ hy) a
  exact extend (p a ha b hb n.symm) xa yb (c.out (hr hx)) (c.out (hr hy)) ne
    (sub (mem_union_right _ hx)) (sub (mem_union_right _ hy)) (subset_union_left.trans sub)

lemma no_both (free : Free G S) (ts : T ⊆ S) (p : Across G T A B)
    (xs : x ∈ S) (xo : x ∉ T) : degIn G A x = 0 ∨ degIn G B x = 0 := by
  by_contra! h
  obtain ⟨a,ha,e⟩ := deg_pos (Nat.pos_of_ne_zero h.1)
  obtain ⟨b,hb,f⟩ := deg_pos (Nat.pos_of_ne_zero h.2)
  exact p.sep free ts xs xo ha hb e f

lemma extra_bound (al : Alpha G S) (free : Free G S) (ts : T ⊆ S)
    (ws : U ⊆ S) (ds : Disjoint U T) (at' : A ⊆ T) (ia : Indep G A)
    (p : Same G T H 4) (sep : ∀ x ∈ U, degIn G A x = 0 ∨ degIn G H x = 0) :
    (heavy G U H).card + A.card ≤ 9 := by
  have sub : heavy G U H ⊆ U := filter_subset ..
  have dis := ds.mono_left sub
  have hi (x) (hx : x ∈ heavy G U H) : 2 ≤ degIn G H x := (mem_filter.mp hx).2
  have ind : Indep G (heavy G U H) := by
    intro x hx y hy e
    obtain ⟨a,ha,xa,_⟩ := neighbor_ne (hi _ hx) x
    obtain ⟨b,hb,yb,n⟩ := neighbor_ne (hi _ hy) a
    exact ban4 free ts (ws (sub hx)) (ws (sub hy)) (disjoint_left.mp dis hx)
      (disjoint_left.mp dis hy) xa yb (p _ ha _ hb n.symm) e
  apply al.add (sub.trans ws) (at'.trans ts) (dis.mono_right at') ind ia
  intro x hx y hy
  have d := hi _ hx
  exact zero_sep ((sep _ (sub hx)).resolve_right (by omega)) hy

lemma small_charge (dis : Disjoint H K) (sep : ∀ x ∈ U, degIn G H x = 0 ∨ degIn G K x = 0) :
    crossEdges G U (H ∪ K) ≤ U.card * max H.card K.card := by
  apply cut_le
  intro x hx
  rw [deg_add G dis]
  have l := degIn_le_card G H x; have r := degIn_le_card G K x
  rcases sep x hx with e|e <;> omega

lemma reduced_charge (dis : Disjoint H K) (h : H.card ≤ 5) (k : K.card ≤ 5)
    (sep : ∀ x ∈ U, degIn G H x = 0 ∨ degIn G K x = 0)
    (few : (heavy G U H).card + (heavy G U K).card ≤ 1) :
    crossEdges G U (H ∪ K) ≤ U.card + 5 := by
  let D := heavy G U H ∪ heavy G U K
  have du : D ⊆ U := union_subset (filter_subset ..) (filter_subset ..)
  have sm := (card_union_le (heavy G U H) (heavy G U K)).trans few
  have b := small_charge dis (U := D) (fun x hx => sep x (du hx))
  have low : crossEdges G (U \ D) (H ∪ K) ≤ (U \ D).card * 1 := by
    apply cut_le
    intro x hx
    obtain ⟨xu,xo⟩ := mem_sdiff.mp hx
    have a : ¬ 2 ≤ degIn G H x := fun e => xo (mem_union_left _ (mem_filter.mpr ⟨xu,e⟩))
    have c : ¬ 2 ≤ degIn G K x := fun e => xo (mem_union_right _ (mem_filter.mpr ⟨xu,e⟩))
    rw [deg_add G dis]; rcases sep _ xu with t|t <;> omega
  have bound := b.trans (Nat.mul_le_mul sm (show max H.card K.card ≤ 5 by omega))
  rw [split_cross G du]
  have := card_sdiff_add_card_eq_card du
  omega

lemma Core.alternating (c : Core G S C R) (asub : A ⊆ C) (bsub : B ⊆ C)
    (a4 : A.card = 4) (b4 : B.card = 4)
    (hr : H ⊆ R) (kr : K ⊆ R) (ds : Disjoint H K)
    (ih : Indep G (A ∪ K)) (ik : Indep G (B ∪ H))
    (dis : Disjoint (A ∪ K) (B ∪ H)) (eq : A ∪ K ∪ (B ∪ H) = C ∪ (H ∪ K))
    (five : Across G (C ∪ (H ∪ K)) (A ∪ K) (B ∪ H))
    (lo : ∀ x ∈ R \ (H ∪ K), degIn G C x ≤ 1)
    (four : 12 < edgeCount G C →
      Same G (C ∪ (H ∪ K)) H 4 ∧ Same G (C ∪ (H ∪ K)) K 4) :
    edgeCount G S ≤ M14 S.card := by
  let P := H ∪ K
  let T := C ∪ P
  let U := R \ P
  have pr : P ⊆ R := union_subset hr kr
  have ur : U ⊆ R := sdiff_subset
  have us := ur.trans c.rs
  have ts : T ⊆ S := union_subset c.cs (pr.trans c.rs)
  have at' : A ∪ K ⊆ T := by rw [show T = _ from eq.symm]; exact subset_union_left
  have bt : B ∪ H ⊆ T := by rw [show T = _ from eq.symm]; exact subset_union_right
  have ut : Disjoint U T := disjoint_union_right.mpr
    ⟨c.ds.symm.mono_left ur,disjoint_sdiff.symm⟩
  have ac : (A ∪ K).card = 4+K.card := by rw [card_union_of_disjoint (c.ds.mono asub kr),a4]
  have bc : (B ∪ H).card = 4+H.card := by rw [card_union_of_disjoint (c.ds.mono bsub hr),b4]
  have aa := c.alpha _ (at'.trans ts) ih
  have bb := c.alpha _ (bt.trans ts) ik
  have kh : K.card ≤ 5 := by omega
  have hh : H.card ≤ 5 := by omega
  have pc : P.card = H.card+K.card := card_union_of_disjoint ds
  have uc : R.card = H.card+K.card+U.card := by
    rw [← pc,add_comm]; exact (card_sdiff_add_card_eq_card pr).symm
  have sep (x) (hx : x ∈ U) :=
    no_both c.free ts five (us hx) (disjoint_left.mp ut hx)
  have sep' (x) (hx : x ∈ U) : degIn G H x = 0 ∨ degIn G K x = 0 := by
    rcases sep x hx with e|e
    · exact .inr (Nat.eq_zero_of_le_zero ((deg_mono G subset_union_right x).trans e.le))
    · exact .inl (Nat.eq_zero_of_le_zero ((deg_mono G subset_union_right x).trans e.le))
  have sat (s : H.card+K.card = 10) : R.card = H.card+K.card := by
    by_contra ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    have xo := disjoint_left.mp ut hx
    have left := c.alpha.sat (at'.trans ts) ih (by omega) (us hx) (fun e => xo (at' e))
    have right := c.alpha.sat (bt.trans ts) ik (by omega) (us hx) (fun e => xo (bt e))
    rcases sep _ hx with h|h <;> omega
  have cheap : crossEdges G U C ≤ U.card := by simpa using cut_le lo
  have cost : crossEdges G R C ≤ 2*(H.card+K.card)+R.card := by
    have h := cut_le (fun x hx => c.top x (pr hx))
    have e : crossEdges G R C = crossEdges G P C + crossEdges G U C := split_cross G pr C
    omega
  have top : edgeCount G T ≤ z14 (4+H.card) (4+K.card) := by
    have q := rectangle c.no (bt.trans ts) (at'.trans ts) dis.symm (by omega) (by omega)
    rw [ac,bc] at q
    rw [show T = (B ∪ H) ∪ (A ∪ K) by rw [union_comm]; exact eq.symm,
      edgeCount_union_disjoint G dis.symm,edgeCount_indep_eq_zero G ik,edgeCount_indep_eq_zero G ih]
    simpa using q
  have rs := c.sub U ur
  have all : U ∪ T = S := by
    rw [union_comm,show T = C ∪ P from rfl,union_assoc,union_sdiff_of_subset pr,c.all]
  have alt : edgeCount G S = edgeCount G U + edgeCount G T + (crossEdges G U C + crossEdges G U P) := by
    rw [← all,edgeCount_union_disjoint G ut,crossEdges_union_right G (c.ds.mono_right pr)]
  have ds' := c.total
  have cap := c.cap
  have eq' := c.add
  have base := c.base
  rw [c.sizeEq]
  rcases countC c.size hh kh uc (by omega) sat with q | ⟨sum,_,small,big⟩
  · have z : crossEdges G U P ≤ (max H.card K.card)*U.card := by
      rw [mul_comm]; exact small_charge ds sep'
    rw [add_mul,one_mul] at q
    omega
  by_cases le : edgeCount G C ≤ 12
  · omega
  obtain ⟨ph,pk⟩ := four (by omega)
  have dh := extra_bound c.alpha c.free ts us ut at' ih ph (fun x hx =>
    (sep _ hx).imp_right fun e => Nat.eq_zero_of_le_zero ((deg_mono G subset_union_right x).trans e.le))
  have dk := extra_bound c.alpha c.free ts us ut bt ik pk (fun x hx =>
    (sep _ hx).symm.imp_right fun e => Nat.eq_zero_of_le_zero ((deg_mono G subset_union_right x).trans e.le))
  have cheap' : crossEdges G U P ≤ U.card+5 := reduced_charge ds hh kh sep' (by omega)
  omega

lemma View.parallelSides (d : View G S C R v g b f t 5) :
    edgeCount G S ≤ M14 S.card := by
  have sh := d.shape
  simp [kind] at sh
  obtain ⟨⟨⟨⟨bp,even⟩,odd⟩,cross⟩,two⟩ := sh
  let A := part v 85
  let B := part v 170
  let H := heavy G R A
  let K := heavy G R B
  have c := d.toCore
  obtain ⟨ds,un,ia,ib⟩ := sides d.ring d.real bp
  rw [← d.eq] at un
  have asub : A ⊆ C := by rw [d.eq]; exact part_sub ..
  have bsub : B ⊆ C := by rw [d.eq]; exact part_sub ..
  have hr : H ⊆ R := filter_subset ..
  have kr : K ⊆ R := filter_subset ..
  have hi (x) (hx : x ∈ H) : 2 ≤ degIn G A x := (mem_filter.mp hx).2
  have kj (x) (hx : x ∈ K) : 2 ≤ degIn G B x := (mem_filter.mp hx).2
  have p := d.same4 even
  have q := d.same4 odd
  have five := d.across cross
  have sep (x) (hx : x ∈ R) : degIn G A x = 0 ∨ degIn G B x = 0 :=
    no_both c.free c.cs five (c.rs hx) (c.out hx)
  have hk : Disjoint H K := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := hi x hx; have k := kj x hy
    rcases sep x (hr hx) with e|e <;> omega
  have iak := ia.join (c.ind kr q kj) (by
    intro x hx y hy e
    have j := kj y hy
    exact zero_sep ((sep _ (kr hy)).resolve_right (by omega)) hx e.symm)
  have ibh := ib.join (c.ind hr p hi) (by
    intro x hx y hy e
    have j := hi y hy
    exact zero_sep ((sep _ (hr hy)).resolve_left (by omega)) hx e.symm)
  have dis : Disjoint (A ∪ K) (B ∪ H) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ds,c.ds.mono asub hr⟩,
      disjoint_union_right.mpr ⟨c.ds.symm.mono kr bsub,hk.symm⟩⟩
  have eq : A ∪ K ∪ (B ∪ H) = C ∪ (H ∪ K) := by
    rw [← un]; unfold A B; ac_rfl
  refine c.alternating asub bsub ((d.ring.card 85).trans (by decide))
    ((d.ring.card 170).trans (by decide)) hr kr hk iak ibh dis eq
    (d.expand rfl rfl rfl rfl hk p q five) ?_ ?_
  · intro x hx
    obtain ⟨xr,xo⟩ := mem_sdiff.mp hx
    have l : ¬ 2 ≤ degIn G A x := fun e => xo (mem_union_left _ (mem_filter.mpr ⟨xr,e⟩))
    have r : ¬ 2 ≤ degIn G B x := fun e => xo (mem_union_right _ (mem_filter.mpr ⟨xr,e⟩))
    have de : degIn G C x = degIn G A x + degIn G B x := by rw [← un]; exact deg_add G ds x
    rcases sep x xr with e|e <;> omega
  · intro big
    have ec := d.ec
    obtain ⟨l,r⟩ := two.resolve_left (by omega)
    exact ⟨c.lift4 hr hi (union_subset_union Subset.rfl subset_union_left) (d.same2 l),
      c.lift4 kr kj (union_subset_union Subset.rfl subset_union_right) (d.same2 r)⟩

/-! ## Bare cycle

Two triples with a common neighbour have the same centre. In particular
pairs sharing an outside neighbour form a matching. This permits counting
one representative of each pair without enumerating multiplicities.
-/

def near (i a : Ix) := a = i ∨ a = i+1 ∨ a = i+7
instance (i a : Ix) : Decidable (near i a) := by unfold near; infer_instance

def Fan (G : SimpleGraph V) (v : Ix → V) (x : V) (i : Ix) :=
  ∀ a, near i a → G.Adj x (v a)

lemma fan3 (d : View G S C R v g b f t 0) (hx : x ∈ high G C R) :
    ∃ i, Fan G v x i := by
  have q := d.rule3 (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have e : triple (neigh G v x) = true := by simpa [rule] using q
  rw [triple,Bool.and_eq_true,Bool.and_eq_true] at e
  let j := center (neigh G v x)
  have lt : j < 8 := by unfold j center; split_ifs <;> decide
  let i : Ix := ⟨j,lt⟩
  refine ⟨i,fun a ha => (neigh_bit G v x a).mp ?_⟩
  rcases ha with rfl|rfl|rfl
  · exact e.1.2
  · exact e.2
  · exact e.1.1

omit [DecidableRel G.Adj] in
lemma Fan.route3 (p : RingOn G S v) {i j : Ix}
    (a : Fan G v x i) (b : Fan G v y j) (ne : i ≠ j) :
    ∃ u w, G.Adj x u ∧ G.Adj y w ∧ Route G (univ.image v) 3 u w := by
  have test : ∀ i j : Ix, i ≠ j → ∃ u w : Ix, near i u ∧ near j w ∧ far u w := by
    decide +kernel
  obtain ⟨u,w,hu,hw,e⟩ := test i j ne
  refine ⟨_,_,a _ hu,b _ hw,?_⟩
  rcases e with e|e
  · rw [e]; exact p.arc _
  · rw [e]; exact (p.arc _).flip

omit [DecidableRel G.Adj] in
lemma Fan.route2 (p : RingOn G S v) {i j : Ix} (a : Fan G v x i) (b : Fan G v y j) :
    ∃ u w, G.Adj x u ∧ G.Adj y w ∧ Route G (univ.image v) 2 u w := by
  have test : ∀ i j : Ix, ∃ u : Ix, (near i u ∧ near j (u+2)) ∨ (near j u ∧ near i (u+2)) := by
    decide +kernel
  have path (u : Ix) : Route G (univ.image v) 2 (v u) (v (u+2)) := by
    have nd : ∀ j : Ix, [j,j+1,j+2].Nodup := by decide
    have e : G.Adj (v (u+1)) (v (u+2)) := by
      have h := p.step (u+1); rw [add_assoc] at h; exact h
    refine ⟨[v (u+1)],rfl,(nd u).map p.inj,by simp [List.isChain_cons_cons,p.step,e],?_⟩
    intro z hz
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨u,h⟩ := test i j
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨_,_,a _ l,b _ r,path u⟩
  · exact ⟨_,_,a _ r,b _ l,(path u).flip⟩

variable {u w : V}

lemma View.vout (d : View G S C R v g b f t k) (h : x ∈ R) (i) : x ≠ v i := by
  intro e
  apply d.toCore.out h
  rw [d.eq,e]; exact mem_image_of_mem _ (mem_univ _)

lemma center_eq (d : View G S C R v g b f t 0) (xu : G.Adj x u) (yu : G.Adj y u)
    (xr : x ∈ R) (yr : y ∈ R) (ur : u ∈ R) (ne : x ≠ y)
    {i j : Ix} (a : Fan G v x i) (b : Fan G v y j) : i = j := by
  by_contra ij
  obtain ⟨l,r,xl,yr',route⟩ := a.route3 d.ring b ij
  rw [← d.eq] at route
  have c := d.toCore
  have path := extend route xl yr' (c.out xr) (c.out yr) ne
    (mem_insert_self x (insert y C)) (mem_insert_of_mem (mem_insert_self y C))
    ((subset_insert ..).trans (subset_insert ..))
  have out : u ∉ insert x (insert y C) := by simp [xu.ne',yu.ne',c.out ur]
  exact c.free.close ((path.pre xu.symm out).mono
    (insert_subset (c.rs ur) (insert_subset (c.rs xr) (insert_subset (c.rs yr) c.cs)))) yu.symm

lemma no_three (d : View G S C R v g b f t 0) (hx : x ∈ high G C R)
    (hy : y ∈ high G C R) (hz : z ∈ high G C R) (ur : u ∈ R)
    (xu : G.Adj x u) (yu : G.Adj y u) (zu : G.Adj z u)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : False := by
  have xr := (mem_filter.mp hx).1
  have yr := (mem_filter.mp hy).1
  have zr := (mem_filter.mp hz).1
  obtain ⟨i,a⟩ := fan3 d hx
  obtain ⟨j,b⟩ := fan3 d hy
  obtain ⟨l,c⟩ := fan3 d hz
  obtain rfl := center_eq d xu yu xr yr ur xy a b
  obtain rfl := center_eq d xu zu xr zr ur xz a c
  have e : G.Adj (v (i+7)) (v i) := by
    have h := d.ring.step (i+7); rw [add_assoc, show (7:Ix)+1 = 0 by decide,add_zero] at h
    exact h
  have ij : ∀ i : Ix, i+1 ≠ i+7 ∧ i+1 ≠ i ∧ i+7 ≠ i := by decide
  have nd : [x,u,y,v (i+1),z,v (i+7),v i].Nodup := by
    simp [xy,xz,yz,xu.ne,yu.ne',zu.ne',d.vout xr,d.vout yr,d.vout ur,d.vout zr,
      (d.vout zr (i+1)).symm,d.ring.inj.eq_iff,(ij i).1,(ij i).2.1,(ij i).2.2]
  have s := d.toCore
  exact s.free.ban (s.rs xr) (s.rs ur) (s.rs yr) (d.ring.mem _) (s.rs zr)
    (d.ring.mem _) (d.ring.mem _) nd xu yu.symm (b _ (.inr (.inl rfl)))
    (c _ (.inr (.inl rfl))).symm (c _ (.inr (.inr rfl))) e (a _ (.inl rfl)).symm

lemma two_high (d : View G S C R v g b f t 0) (ur : u ∈ R) :
    degIn G (high G C R) u ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx,ux⟩ := deg_pos (show 0 < degIn G (high G C R) u by omega)
  obtain ⟨y,hy,uy,yx⟩ := neighbor_ne (show 2 ≤ degIn G (high G C R) u by omega) x
  have sm : ({x,y} : Finset V).card ≤ 2 := by simp [yx.symm]
  obtain ⟨z,hz,zo⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt sm big)
  simp only [mem_insert,mem_singleton,not_or] at zo
  exact no_three d hx hy (mem_filter.mp hz).1 ur ux.symm uy.symm (mem_filter.mp hz).2.symm
    yx.symm (Ne.symm zo.1) (Ne.symm zo.2)

def Share (G : SimpleGraph V) (U : Finset V) (x y : V) :=
  x ≠ y ∧ ∃ u ∈ U, G.Adj x u ∧ G.Adj y u

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Share.flip (h : Share G U x y) : Share G U y x := by
  obtain ⟨ne,u,hu,e,f⟩ := h
  exact ⟨ne.symm,u,hu,f,e⟩

lemma share_unique (d : View G S C R v g b f t 0) (hx : x ∈ high G C R)
    (hy : y ∈ high G C R) (hz : z ∈ high G C R)
    (p : Share G (R \ high G C R) x y) (q : Share G (R \ high G C R) x z) : y = z := by
  obtain ⟨xy,u,hu,xu,yu⟩ := p
  obtain ⟨xz,w,hw,xw,zw⟩ := q
  obtain ⟨ur,uo⟩ := mem_sdiff.mp hu
  obtain ⟨wr,wo⟩ := mem_sdiff.mp hw
  by_contra yz
  by_cases eq : u = w
  · subst w; exact no_three d hx hy hz ur xu yu zw xy xz yz
  have xr := (mem_filter.mp hx).1
  have yr := (mem_filter.mp hy).1
  have zr := (mem_filter.mp hz).1
  obtain ⟨i,a⟩ := fan3 d hx
  obtain ⟨j,b⟩ := fan3 d hy
  obtain ⟨l,c⟩ := fan3 d hz
  obtain rfl := center_eq d xu yu xr yr ur xy a b
  obtain rfl := center_eq d xw zw xr zr wr xz a c
  have yw : y ≠ w := fun e => wo (e ▸ hy)
  have uz : u ≠ z := fun e => uo (e.symm ▸ hz)
  have nd : [y,u,x,w,z,v i,v (i+1)].Nodup := by
    simp [yw,uz,eq,xy.symm,xz,yz,yu.ne,xu.ne',xw.ne,zw.ne',d.vout yr,d.vout ur,
      d.vout xr,d.vout wr,d.vout zr,(d.ring.step i).ne]
  have s := d.toCore
  exact s.free.ban (s.rs yr) (s.rs ur) (s.rs xr) (s.rs wr) (s.rs zr)
    (d.ring.mem _) (d.ring.mem _) nd yu xu.symm xw zw.symm (c _ (.inl rfl))
    (d.ring.step _) (b _ (.inr (.inl rfl))).symm

lemma share_degree (d : View G S C R v g b f t 0) (hx : x ∈ high G C R)
    (hy : y ∈ high G C R) (p : Share G (R \ high G C R) x y) :
    degIn G (high G C R) x ≤ 1 := by
  obtain ⟨xy,u,hu,xu,yu⟩ := p
  obtain ⟨ur,uo⟩ := mem_sdiff.mp hu
  rw [← card_singleton y]
  apply deg_bound
  intro z hz xz
  rw [mem_singleton]
  by_contra zy
  have xr := (mem_filter.mp hx).1
  have yr := (mem_filter.mp hy).1
  have zr := (mem_filter.mp hz).1
  obtain ⟨j,b⟩ := fan3 d hy
  obtain ⟨l,c⟩ := fan3 d hz
  obtain ⟨a,w,ya,zw,path⟩ := b.route2 d.ring c
  rw [← d.eq] at path
  have s := d.toCore
  have r := extend path ya zw (s.out yr) (s.out zr) (Ne.symm zy)
    (mem_insert_self y (insert z C)) (mem_insert_of_mem (mem_insert_self z C))
    ((subset_insert ..).trans (subset_insert ..))
  have uz : u ≠ z := fun e => uo (e.symm ▸ hz)
  have uout : u ∉ insert y (insert z C) := by simp [yu.ne',uz,s.out ur]
  have xout : x ∉ insert u (insert y (insert z C)) := by simp [xu.ne,xy,xz.ne,s.out xr]
  exact s.free.close (((r.pre yu.symm uout).pre xu xout).mono (insert_subset (s.rs xr)
    (insert_subset (s.rs ur) (insert_subset (s.rs yr) (insert_subset (s.rs zr) s.cs))))) xz

omit [DecidableRel G.Adj] in
lemma representatives (G : SimpleGraph V) (H U : Finset V)
    (unique : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, Share G U x y → Share G U x z → y = z) :
    ∃ A D, A ⊆ H ∧ D ⊆ A ∧ D.card = (H \ A).card ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ Share G U x y) ∧
      (∀ x ∈ (H \ A) ∪ D, ∃ y ∈ H, Share G U x y) := by
  classical
  let P := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, ¬ Share G U x y
  let F := H.powerset.filter P
  have fe : (∅ : Finset V) ∈ F := by simp [F,P]
  obtain ⟨A,ha,mx⟩ := exists_max_image F Finset.card ⟨_,fe⟩
  obtain ⟨ah,ok⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp ah
  have pair (x) (hx : x ∈ H \ A) : ∃ y ∈ A, Share G U x y := by
    obtain ⟨xh,xo⟩ := mem_sdiff.mp hx
    by_contra! no
    have h : insert x A ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xh sub),?_⟩
      intro y hy z hz e
      rcases mem_insert.mp hy with rfl|ay <;> rcases mem_insert.mp hz with rfl|az
      · exact e.1 rfl
      · exact no _ az e
      · exact no _ ay e.flip
      · exact ok _ ay _ az e
    have q := mx _ h
    rw [card_insert_of_notMem xo] at q
    omega
  let D := A.filter fun y => ∃ x ∈ H \ A, Share G U x y
  refine ⟨A,D,sub,filter_subset ..,?_,ok,?_⟩
  · symm
    apply card_bij (fun x hx => (pair x hx).choose)
    · intro x hx
      exact mem_filter.mpr ⟨(pair x hx).choose_spec.1,x,hx,(pair x hx).choose_spec.2⟩
    · intro x hx y hy e
      have q := (pair x hx).choose_spec
      rw [e] at q
      exact unique _ (sub q.1) _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 q.2.flip
        (pair y hy).choose_spec.2.flip
    · intro y hy
      obtain ⟨ay,x,hx,e⟩ := mem_filter.mp hy
      have q := (pair x hx).choose_spec
      exact ⟨x,hx,unique _ (mem_sdiff.mp hx).1 _ (sub q.1) _ (sub ay) q.2 e⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,e⟩ := pair x h
      exact ⟨y,sub hy,e⟩
    obtain ⟨_,y,hy,e⟩ := mem_filter.mp h
    exact ⟨y,(mem_sdiff.mp hy).1,e.flip⟩

lemma rep_edges (G : SimpleGraph V) [DecidableRel G.Adj] (ah : A ⊆ H) (hr : H ⊆ R) :
    edgeCount G R ≤ edgeCount G (R \ A) + edgeCount G H + crossEdges G A (R \ H) := by
  have eq : R \ A = (H \ A) ∪ (R \ H) := by
    ext x
    simp only [mem_union,mem_sdiff]
    by_cases hx : x ∈ H
    · simp [hx,hr hx]
    · have xo : x ∉ A := fun e => hx (ah e)
      simp [hx,xo]
  have ds : Disjoint (H \ A) (R \ H) := disjoint_sdiff.mono_left sdiff_subset
  have t := split_edges G (ah.trans hr)
  rw [eq,crossEdges_union_right G ds] at t
  have q := split_edges G ah
  rw [eq]; omega

lemma View.bare (d : View G S C R v g b f t 0) : edgeCount G S ≤ M14 S.card := by
  let H := high G C R
  let L := R \ H
  have hr : H ⊆ R := filter_subset ..
  have lr : L ⊆ R := sdiff_subset
  have c := d.toCore
  have ec := d.ec
  have sh := d.shape
  simp [kind] at sh
  obtain ⟨A,D,ah,da,eq,ind,pair⟩ := representatives G H L
    (fun _ hx _ hy _ hz => share_unique d hx hy hz)
  let P := (H \ A) ∪ D
  have ph : P ⊆ H := union_subset sdiff_subset (da.trans ah)
  have cardP : P.card = (H \ A).card + D.card :=
    card_union_of_disjoint (disjoint_sdiff.symm.mono_right da)
  have ca := card_sdiff_add_card_eq_card ah
  have ch := card_le_card hr
  have ad := card_le_card da
  have low : crossEdges G P H ≤ P.card * 1 := by
    apply cut_le
    intro x hx
    obtain ⟨y,hy,e⟩ := pair x hx
    exact share_degree d (ph hx) hy e
  have highDeg (x) (hx : x ∈ R) : degIn G H x ≤ 2 := two_high d hx
  have highCost := cut_le (A := H \ P) (fun x hx => highDeg x (hr (mem_sdiff.mp hx).1))
  have eh : edgeCount G H ≤ A.card := by
    have q := split_cross G ph H
    rw [cross_self] at q
    have := card_sdiff_add_card_eq_card ph
    omega
  have cutA : crossEdges G A L ≤ L.card * 1 := by
    rw [crossEdges_comm]
    apply cut_le
    intro u hu
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,ux⟩ := mem_filter.mp hx
    obtain ⟨ay,uy⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun ne => ind x ax y ay ⟨ne,u,hu,ux.symm,uy.symm⟩
  have cutH : crossEdges G H L ≤ L.card * 2 := by
    rw [crossEdges_comm]; exact cut_le (fun x hx => highDeg x (lr hx))
  have r1 := rep_edges G ah hr
  have r2 := c.edge_split hr
  have r3 := c.sub _ (sdiff_subset : R \ A ⊆ R)
  rw [card_sdiff_of_subset (ah.trans hr)] at r3
  have l : L.card = R.card-H.card := card_sdiff_of_subset hr
  have cost := c.tripleCost hr (fun _ => c.small)
  have base := c.base
  have goal := countBare c.size ch (card_le_card ah) (by omega)
  have remain : edgeCount G R ≤ min (M14 R.card)
      (min (M14 (R.card-A.card)+A.card+(R.card-H.card))
           (M14 (R.card-H.card)+A.card+2*(R.card-H.card))) := by
    refine le_min base (le_min ?_ ?_)
    · change edgeCount G R ≤ edgeCount G (R \ A) + edgeCount G H + crossEdges G A L at r1
      clear * - r1 r3 cutA eh l
      omega
    · change edgeCount G R ≤ M14 (R.card-H.card)+edgeCount G H+crossEdges G H L at r2
      clear * - r2 cutH eh l
      omega
  rw [c.sizeEq,c.add]
  clear * - remain goal cost ec sh
  exact le_trans (Nat.add_le_add (show edgeCount G C + crossEdges G R C ≤ 8+2*R.card+H.card by omega) remain) goal

/-! ## Putting the cases together -/

lemma View.finish (d : View G S C R v g b f t k) (hk : k ≤ 5) :
    edgeCount G S ≤ M14 S.card := by
  interval_cases k
  · exact d.bare
  · exact d.single
  · have sh := d.shape
    simp [kind] at sh
    have ec := d.ec
    refine d.toCore.sparse (by omega) ?_
    intro x hx
    have le := d.top x hx
    by_contra! big
    have rule3 := d.rule3 hx (by omega)
    simp [rule] at rule3
  · exact d.double
  · apply d.toCore.fullBlock
    intro x hx y hy h
    have xr := (mem_filter.mp hx).1
    have q := d.rule3 xr (mem_filter.mp hx).2
    have force : forces b (neigh G v x) 255 = true := by simpa [rule] using q
    exact d.block xr hy force (by rw [part,allBits,← d.eq]; exact h)
  · exact d.parallelSides

lemma large (p : RingOn G S v) (real : Realizes G v g)
    (bp : bip g = true) (big : 26 < charge g 255) : HasK44Minus2e G S := by
  obtain ⟨ds,un,ia,ib⟩ := sides p real bp
  have sub : univ.image v ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact p.mem _
  refine ⟨_,_,(part_sub _ _).trans sub,(part_sub _ _).trans sub,ds,
    (p.card 85).trans (by decide),(p.card 170).trans (by decide),?_⟩
  have e := p.sum real 255
  rw [part,allBits,C8.cross_self,← un,edgeCount_union_disjoint G ds,edgeCount_indep_eq_zero G ia,
    edgeCount_indep_eq_zero G ib] at e
  omega

end C8

open C8 in
theorem c7_has_c8_le_M14 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h8S : 8 ≤ S.card) (hcard : S.card ≤ 25)
    (h7 : ¬ (cycleGraph 7 ⊑ G.induce (S : Set V)))
    (hno44 : ¬ HasK44Minus2e G S)
    (halpha : ∀ I : Finset V, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (hsub : ∀ T ⊆ S, T.card < S.card → edgeCount G T ≤ M14 T.card)
    (hδ : ∀ u ∈ S, M14 S.card - M14 (S.card - 1) + 1 ≤ degIn G S u)
    (h8 : cycleGraph 8 ⊑ G.induce (S : Set V)) :
    edgeCount G S ≤ M14 S.card := by
  obtain ⟨v,m,p,mx,rep,lab⟩ := C8.choose h8 h7
  rcases classify rep with ⟨g,b,f,t,k,facts,hk⟩ | ⟨g,rows,bp,big⟩
  · let C := univ.image v
    let R := S \ C
    have cs : C ⊆ S := by
      intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact p.mem _
    have card : C.card = 8 := by unfold C; rw [card_image_of_injective _ p.inj]; simp
    have sz : R.card = S.card-8 := by unfold R; rw [card_sdiff_of_subset cs,card]
    have size : S.card = 8+R.card := by omega
    have real := lab.real facts.rows
    have ext (x) (hx : x ∈ R) : allowed k b (neigh G v x) = true := by
      obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
      exact facts.ext _ (pack_lt _ 8) (no_conflict p real facts.five h7 xs xo)
        (no_swap p real mx xs xo)
    have core : Core G S C R := by
      refine ⟨h7,hno44,halpha,card,by omega,disjoint_sdiff,union_sdiff_of_subset cs,?_,?_,?_,?_⟩
      · intro T sub
        have := card_le_card sub
        exact hsub T (sub.trans sdiff_subset) (by omega)
      · intro x hx
        rw [delta,← size]; exact hδ _ hx
      · have e := p.sum real 255
        rw [part,allBits,C8.cross_self] at e
        have le := facts.bound
        unfold C; omega
      · intro x hx
        have q := ext x hx
        simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at q
        unfold C; rw [neigh_deg p]; exact q.1.1
    have view : View G S C R v g b f t k :=
      ⟨core,p,rfl,real,facts.four,facts.five,facts.two,facts.shape,ext⟩
    exact view.finish hk
  · exact (hno44 (large p (lab.real rows) bp big)).elim


end R3OddSmall
