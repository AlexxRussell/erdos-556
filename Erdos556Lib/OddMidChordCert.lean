module

public import Erdos556Lib.OddMidBase
public import Erdos556Lib.OddLocalMath
public import Erdos556Lib.OddArcWitness

@[expose] public section

/-!
# Pure-Kernel Threshold-Chord & Incompatible-Group Certificate Verifier (`OddMidChordCert`)

Certifies `edges G (verts f) ≤ ℓ + H` for an odd cycle `f : Fin ℓ → V` (`ℓ = 2*k + 1 + 2*m`,
`m ≥ 1`) in `G[S]` avoiding odd cycles `2*k + 1, ..., ℓ - 2`, matching `cycles.cpp`'s exact
`Threshold` algorithm (pigeonhole on chord classes + dihedral canonicalization of `q`-anchors +
incompatible-group leaf covers + branch-and-bound), verified 100% inside Lean's pure kernel
via `OddMidWitness.arcCheck` with only the standard axioms.

Works uniformly for ALL `k ≥ 3` (including `k = 6..9` and `k = 10..13`, with both standard
pigeonhole `omitFour = false` and `k = 13, ℓ = 29` `omitFour = true`).
-/

open SimpleGraph Finset OddMidLocal OddMidWitness

namespace OddMidChord
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

/-! ## 1. Bridge Between `OddMid` and `OddMidLocal` Definitions -/

lemma hasCycleIn_iff_hasC {V : Type} {G : SimpleGraph V} {S : Finset V} {n : ℕ} :
    OddMidLocal.HasCycleIn G S n ↔ OddMid.HasC G S n := by
  constructor
  · rintro ⟨f, hinj, hmem, hadj⟩; exact ⟨f, hinj, hmem, hadj⟩
  · rintro ⟨f, c⟩; exact ⟨f, c.inj, c.mem, c.adj⟩

lemma localEdges_eq_edges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : OddMidLocal.edges G S = OddMid.edges G S := rfl

lemma localCrossEdges_eq_crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : OddMidLocal.crossEdges G S T = OddMid.crossEdges G S T := rfl

lemma localDeg_eq_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) : OddMidLocal.deg G S x = OddMid.deg G S x := rfl

/-! ## 2. Packed `ArcSeg` Unpacker and Chord-ID Encoding -/

/-- Unpack a compact `Nat`-encoded `List ArcSeg` (low 3 bits = count, 16 bits per segment:
`u:6, v:6, fwd:1, via:3`; chord certificates use `via = 0` i.e. `none`). -/
def unpackArcsAux : ℕ → ℕ → List ArcSeg → List ArcSeg
  | 0, _, acc => acc.reverse
  | n + 1, w, acc =>
    let u := w &&& 63
    let v := (w >>> 6) &&& 63
    let fwd := ((w >>> 12) &&& 1) == 1
    let viaRaw := (w >>> 13) &&& 7
    let via := if viaRaw == 0 then none else some (viaRaw - 1)
    unpackArcsAux n (w >>> 16) (⟨u, v, fwd, via⟩ :: acc)

def unpackArcs (w : ℕ) : List ArcSeg :=
  unpackArcsAux (w &&& 7) (w >>> 3) []

/-- Encode an even chord starting at `u < ℓ` of even length `2 * t` (`1 ≤ t ≤ k - 1`)
as `cid = (t - 1) * ℓ + u`. -/
@[inline] def chordId (ℓ t u : ℕ) : ℕ := (t - 1) * ℓ + u
@[inline] def cidStart (ℓ cid : ℕ) : ℕ := cid % ℓ
@[inline] def cidLen (ℓ cid : ℕ) : ℕ := 2 * (cid / ℓ + 1)
@[inline] def cidEnd (ℓ cid : ℕ) : ℕ := (cid % ℓ + 2 * (cid / ℓ + 1)) % ℓ

/-- Check if undirected pair `(a, b)` matches any chord ID in `active`. -/
def chordEdgeOk (ℓ : ℕ) (active : List ℕ) (a b : ℕ) : Bool :=
  active.any fun cid =>
    let u := cidStart ℓ cid
    let v := cidEnd ℓ cid
    (a == u && b == v) || (a == v && b == u)

/-- Verify a packed `ArcSeg` odd-cycle witness using ONLY rim edges + chords in `active`. -/
def checkChordWit (k ℓ : ℕ) (active : List ℕ) (w : ℕ) : Bool :=
  arcCheck ℓ 0 (chordEdgeOk ℓ active) (fun _ _ => false) (2 * k + 1) (ℓ - 2) (unpackArcs w)

/-- Bitmask of a list of chord IDs (`Nat` bitset for O(1) membership filtering). -/
def bitMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| bitMask xs

lemma testBit_bitMask_iff (xs : List ℕ) (i : ℕ) :
    (bitMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitMask]
  | cons x xs ih =>
    rw [bitMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · left
        rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        omega
      · exact .inr h
    · rintro (rfl | h)
      · left; rw [Nat.testBit_shiftLeft]; simp
      · exact .inr h

/-! ## 3. Extension-Exclusion Tree (`ExtTree`) with Incompatible-Group Leaves -/

/-- A single pairwise-incompatible group of candidates:
`[(c_0, []), (c_1, [w_{1,0}]), (c_2, [w_{2,0}, w_{2,1}]), ...]` where `w_{i, j}` witnesses
that `c_i` and `c_j` cannot coexist with `active`. -/
abbrev IncompatGroup := List (ℕ × List ℕ)

/-- Extension-exclusion proof tree at a fixed `active` chord set. -/
inductive ExtTree where
  /-- Remove individually blocked chords `(cid, w)` from `cands` and continue with `rest`. -/
  | filter (blocked : List (ℕ × ℕ)) (rest : ExtTree)
  /-- Leaf: partition remaining `cands` into pairwise-incompatible `groups` with
  `active.length + groups.length ≤ H`. -/
  | colorLeaf (groups : List IncompatGroup)
  /-- Branch on `cid`: `yes` adds `cid` to `active`, `no` drops `cid` from `cands`. -/
  | branch (cid : ℕ) (yes no : ExtTree)

/-- Verify pairwise incompatibility of `group` against `active`, accumulating seen members
in `prev` (order matching each member's witness list!). -/
def checkGroupAux (k ℓ : ℕ) (active : List ℕ) : List ℕ → IncompatGroup → Bool
  | _, [] => true
  | prev, (c, ws) :: rest =>
    ws.length == prev.length &&
    (List.zipWith (fun p w => checkChordWit k ℓ (c :: p :: active) w) prev ws).all id &&
    checkGroupAux k ℓ active (prev ++ [c]) rest

def groupMembers (g : IncompatGroup) : List ℕ := g.map Prod.fst

def groupsMask : List IncompatGroup → ℕ
  | [] => 0
  | g :: gs => bitMask (groupMembers g) ||| groupsMask gs

def checkExtTree (k ℓ H : ℕ) (active cands : List ℕ) : ExtTree → Bool
  | .filter blocked rest =>
    blocked.all (fun p => checkChordWit k ℓ (p.1 :: active) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    checkExtTree k ℓ H active (cands.filter fun c => !mask.testBit c) rest
  | .colorLeaf groups =>
    decide (active.length + groups.length ≤ H) &&
    groups.all (fun g => checkGroupAux k ℓ active [] g) &&
    let mask := groupsMask groups
    cands.all (fun c => mask.testBit c)
  | .branch cid yes no =>
    let rem := cands.filter (· != cid)
    checkExtTree k ℓ H (cid :: active) rem yes &&
    checkExtTree k ℓ H active rem no

/-! ## 4. Dihedral Canonicalization & Anchor-Prefix Tree (`AnchorTree`) -/

/-- Insert `x` into a sorted `List ℕ` (used to canonically sort a `q`-element dihedral orbit). -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

/-- Lexicographical strict `<` on `List ℕ`. -/
def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else listLt xs ys

/-- Dihedral image of start positions `xs ⊆ [0, ℓ)` for chord class `2*t`:
- `refl = false`: rotation by `-e`, mapping `a ↦ (a + ℓ - e) % ℓ`
- `refl = true`: reflection + shift, mapping `a ↦ (e + ℓ - a) % ℓ` -/
def dihedralMap (ℓ : ℕ) (refl : Bool) (e : ℕ) (xs : List ℕ) : List ℕ :=
  sortNat (xs.map fun a => if refl then (e + ℓ - a) % ℓ else (a + ℓ - e) % ℓ)

/-- Anchor-prefix search tree for fixed chord class `t` (`2*t`-chords). -/
inductive AnchorTree where
  /-- Current prefix `sel` alone creates a forbidden odd cycle witnessed by `w`. -/
  | pruned (w : ℕ)
  /-- Remove individually-blocked start positions `(u, w)` from `rem` and continue. -/
  | aFilter (blocked : List (ℕ × ℕ)) (rest : AnchorTree)
  /-- `sel.length == q`, and dihedral transform `(refl, e)` maps `sel` strictly below `sortNat sel`. -/
  | nonCanon (refl : Bool) (e : ℕ)
  /-- `sel.length == q`, and `ext` proves total even chords `≤ H`. -/
  | exclude (ext : ExtTree)
  /-- Branch on head `u` of `rem`: `take` includes `u` in anchor `A`, `skip` excludes `u`. -/
  | split (take skip : AnchorTree)
  /-- Not enough remaining positions: `sel.length + rem.length < q`. -/
  | impossible

def allChords (k ℓ : ℕ) : List ℕ := List.range ((k - 1) * ℓ)

def checkAnchorTree (k ℓ H q t : ℕ) (sel rem : List ℕ) : AnchorTree → Bool
  | .pruned w =>
    checkChordWit k ℓ (sel.map (chordId ℓ t)) w
  | .aFilter blocked rest =>
    let act := sel.map (chordId ℓ t)
    blocked.all (fun p => checkChordWit k ℓ (chordId ℓ t p.1 :: act) p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    checkAnchorTree k ℓ H q t sel (rem.filter fun u => !mask.testBit u) rest
  | .nonCanon refl e =>
    decide (sel.length = q) && decide (e < ℓ) &&
    listLt (dihedralMap ℓ refl e sel) (sortNat sel)
  | .exclude ext =>
    decide (sel.length = q) &&
    let act := sel.map (chordId ℓ t)
    let mask := bitMask act
    checkExtTree k ℓ H act ((allChords k ℓ).filter fun c => !mask.testBit c) ext
  | .split take skip =>
    match rem with
    | [] => false
    | u :: rem' =>
      checkAnchorTree k ℓ H q t (u :: sel) rem' take &&
      checkAnchorTree k ℓ H q t sel rem' skip
  | .impossible =>
    decide (sel.length + rem.length < q)

/-- Full threshold-chord certificate for `(k, m, H, q, omitFour)`:
one `AnchorTree` for each chord class `t ∈ [tMin, k - 1]` (`tMin = if omitFour then 3 else 2`),
starting from `sel = [0]` and `rem = [1, 2, ..., ℓ - 1]`. -/
def checkThresholdCert (k m H q : ℕ) (omitFour : Bool) (trees : List AnchorTree) : Bool :=
  let ℓ := 2 * k + 1 + 2 * m
  let tMin := if omitFour then 3 else 2
  let quotaOk :=
    if omitFour then decide (2 + 2 * ℓ / (m + 3) + (q - 1) * (k - 3) ≤ H)
    else decide (2 + (q - 1) * (k - 2) ≤ H)
  let rem0 := (List.range (ℓ - 1)).map (· + 1)
  decide (1 ≤ q) && quotaOk &&
  decide (trees.length = k - tMin) &&
  (List.zipWith (fun idx tr => checkAnchorTree k ℓ H q (tMin + idx) [0] rem0 tr)
    (List.range trees.length) trees).all id

/-! ## 5. Soundness Proofs -/

section Soundness

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

/-- The finset of encoded even chord IDs present in `G` on cycle `f : Fin ℓ → V`. -/
def presentChords {k ℓ : ℕ} (hℓpos : 0 < ℓ) (f : Fin ℓ → V) : Finset ℕ :=
  (Finset.range ((k - 1) * ℓ)).filter fun cid =>
    G.Adj (f ⟨cidStart ℓ cid, Nat.mod_lt _ hℓpos⟩)
          (f ⟨cidEnd ℓ cid, Nat.mod_lt _ hℓpos⟩)

lemma mem_presentChords_iff {k ℓ : ℕ} (hℓpos : 0 < ℓ) (f : Fin ℓ → V) (cid : ℕ) :
    cid ∈ presentChords (k := k) (G := G) hℓpos f ↔
      cid < (k - 1) * ℓ ∧
      G.Adj (f ⟨cidStart ℓ cid, Nat.mod_lt _ hℓpos⟩)
            (f ⟨cidEnd ℓ cid, Nat.mod_lt _ hℓpos⟩) := by
  simp [presentChords]

lemma chordId_mem_presentChords {k ℓ : ℕ} (hℓpos : 0 < ℓ) (f : Fin ℓ → V)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1) {u : Fin ℓ}
    (hadj : G.Adj (f u) (f (shift hℓpos u (2 * t)))) :
    chordId ℓ t u.val ∈ presentChords (k := k) (G := G) hℓpos f := by
  rw [mem_presentChords_iff]
  have hlt : (t - 1) * ℓ + u.val < (k - 1) * ℓ := by
    have : (t - 1) * ℓ + ℓ ≤ (k - 1) * ℓ := by
      have hle : t ≤ k - 1 := ht2
      have : (t - 1) + 1 ≤ k - 1 := by omega
      calc (t - 1) * ℓ + ℓ = ((t - 1) + 1) * ℓ := by ring
        _ ≤ (k - 1) * ℓ := Nat.mul_le_mul_right ℓ this
    have := u.isLt; omega
  refine ⟨hlt, ?_⟩
  have hst : cidStart ℓ (chordId ℓ t u.val) = u.val := by
    unfold cidStart chordId
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  have hdiv : chordId ℓ t u.val / ℓ = t - 1 := by
    unfold chordId
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓpos, Nat.div_eq_of_lt u.isLt, zero_add]
  have hen : cidEnd ℓ (chordId ℓ t u.val) = (shift hℓpos u (2 * t)).val := by
    unfold cidEnd shift
    rw [show chordId ℓ t u.val % ℓ = u.val from hst, hdiv, show t - 1 + 1 = t by omega]
  have h1 : (⟨cidStart ℓ (chordId ℓ t u.val), Nat.mod_lt _ hℓpos⟩ : Fin ℓ) = u := Fin.ext hst
  have h2 : (⟨cidEnd ℓ (chordId ℓ t u.val), Nat.mod_lt _ hℓpos⟩ : Fin ℓ) = shift hℓpos u (2 * t) :=
    Fin.ext hen
  rw [h1, h2]; exact hadj

lemma presentChords_card {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1)) :
    (presentChords (k := k) (G := G) (by omega : 0 < 2 * k + 1 + 2 * m) f).card +
      (2 * k + 1 + 2 * m) = OddMidLocal.edges G (Finset.univ.image f) := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  rw [edges_cycle_eq_add_sum_chords hk hm hf_inj hf_mem hf_adj hno]
  have hbi : presentChords (k := k) (G := G) hℓpos f =
      (Finset.Icc 1 (k - 1)).biUnion fun t =>
        (chordSet (G := G) hℓpos f (2 * t)).image (fun u : Fin ℓ => chordId ℓ t u.val) := by
    ext cid
    simp only [mem_presentChords_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
               chordSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hadj⟩
      have hdiv_lt : cid / ℓ < k - 1 := (Nat.div_lt_iff_lt_mul hℓpos).mpr hlt
      refine ⟨cid / ℓ + 1, ⟨Nat.succ_pos _, hdiv_lt⟩, ⟨cid % ℓ, Nat.mod_lt _ hℓpos⟩, ?_, ?_⟩
      · exact hadj
      · unfold chordId; rw [Nat.add_sub_cancel]; exact Nat.div_add_mod' cid ℓ
    · rintro ⟨t, ⟨ht1, ht2⟩, u, hadj, rfl⟩
      exact (mem_presentChords_iff hℓpos f _).mp (chordId_mem_presentChords hℓpos f ht1 ht2 hadj)
  rw [hbi, Finset.card_biUnion]
  · have hsum : ∑ t ∈ Finset.Icc 1 (k - 1),
        ((chordSet (G := G) hℓpos f (2 * t)).image (fun u : Fin ℓ => chordId ℓ t u.val)).card =
        ∑ t ∈ Finset.Icc 1 (k - 1), (chordSet (G := G) hℓpos f (2 * t)).card := by
      refine Finset.sum_congr rfl fun t _ => Finset.card_image_of_injective _ fun a b h => ?_
      unfold chordId at h; exact Fin.ext (by omega)
    rw [hsum]; omega
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro cid h1 h2
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
    have hd1 : chordId ℓ t₁ u₁.val / ℓ = t₁ - 1 := by
      unfold chordId; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓpos, Nat.div_eq_of_lt u₁.isLt, zero_add]
    have hd2 : chordId ℓ t₂ u₂.val / ℓ = t₂ - 1 := by
      unfold chordId; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓpos, Nat.div_eq_of_lt u₂.isLt, zero_add]
    rw [heq] at hd2; omega

/-- If every chord ID in `active` lies in `presentChords f`, then `checkChordWit` MUST be `false`. -/
lemma checkChordWit_false {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {active : List ℕ}
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    (w : ℕ) (hok : checkChordWit k (2 * k + 1 + 2 * m) active w = true) : False := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  have hedge : ∀ a b (ha : a < ℓ) (hb : b < ℓ),
      chordEdgeOk ℓ active a b = true → G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro a b ha hb hok'
    unfold chordEdgeOk at hok'
    obtain ⟨cid, hcid_mem, hmatch⟩ := List.any_eq_true.mp hok'
    have hpres := (mem_presentChords_iff hℓpos f cid).mp (hact cid hcid_mem)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpres.2
    · exact hpres.2.symm
  obtain ⟨L, hlo, hhi, hodd, hcyc⟩ := hasCycleIn_of_arcCheck
    (w := fun i : Fin 0 => Fin.elim0 i)
    (by omega : 3 ≤ ℓ) (by omega : 3 ≤ 2 * k + 1)
    hf_inj hf_mem hf_adj (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    hedge (fun e _ he => by omega) (unpackArcs w) hok
  have hlen : L = 2 * (L / 2) + 1 := by omega
  rw [hlen] at hcyc
  exact hno (L / 2) (by omega) (by omega) hcyc

/-- Every pairwise-incompatible group contains at most `1` chord from `presentChords f`. -/
lemma checkGroupAux_card_le_one {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {active : List ℕ}
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f) :
    ∀ (prev : List ℕ) (g : IncompatGroup),
      (∀ p ∈ prev, ∀ q ∈ prev, p ≠ q →
        ¬ (p ∈ presentChords (k := k) (G := G) (by omega) f ∧
           q ∈ presentChords (k := k) (G := G) (by omega) f)) →
      checkGroupAux k (2 * k + 1 + 2 * m) active prev g = true →
      ∀ x ∈ prev ++ groupMembers g, ∀ y ∈ prev ++ groupMembers g, x ≠ y →
        ¬ (x ∈ presentChords (k := k) (G := G) (by omega) f ∧
           y ∈ presentChords (k := k) (G := G) (by omega) f) := by
  intro prev g
  induction g generalizing prev with
  | nil => intro hprev _; simpa [groupMembers] using hprev
  | cons hd tl ih =>
    rcases hd with ⟨c, ws⟩
    intro hprev hok
    simp only [checkGroupAux, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at hok
    obtain ⟨⟨hlen, hwits⟩, hrest⟩ := hok
    have hc_vs_prev : ∀ p ∈ prev,
        ¬ (c ∈ presentChords (k := k) (G := G) (by omega) f ∧
           p ∈ presentChords (k := k) (G := G) (by omega) f) := by
      intro p hp ⟨hcP, hpP⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hjw : j < ws.length := by omega
      have hmem_zip : checkChordWit k (2 * k + 1 + 2 * m) (c :: prev[j] :: active) ws[j] ∈
          List.zipWith (fun p w => checkChordWit k (2 * k + 1 + 2 * m) (c :: p :: active) w) prev ws := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hj, hjw], by simp⟩
      have htrue := hwits _ hmem_zip
      refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ ws[j] htrue
      intro cid hcid
      rcases List.mem_cons.mp hcid with rfl | hcid'
      · exact hcP
      · rcases List.mem_cons.mp hcid' with rfl | hcid''
        · exact hpP
        · exact hact cid hcid''
    have hprev' : ∀ p ∈ prev ++ [c], ∀ q ∈ prev ++ [c], p ≠ q →
        ¬ (p ∈ presentChords (k := k) (G := G) (by omega) f ∧
           q ∈ presentChords (k := k) (G := G) (by omega) f) := by
      intro p hp q hq hne
      rcases List.mem_append.mp hp with hp1 | hp2 <;> rcases List.mem_append.mp hq with hq1 | hq2
      · exact hprev p hp1 q hq1 hne
      · rw [List.mem_singleton.mp hq2]; intro h; exact hc_vs_prev p hp1 ⟨h.2, h.1⟩
      · rw [List.mem_singleton.mp hp2]; exact hc_vs_prev q hq1
      · rw [List.mem_singleton.mp hp2, List.mem_singleton.mp hq2] at hne; exact (hne rfl).elim
    have hfin := ih (prev ++ [c]) hprev' hrest
    have heq : prev ++ groupMembers ((c, ws) :: tl) = (prev ++ [c]) ++ groupMembers tl := by
      simp [groupMembers, List.append_assoc]
    rwa [heq]

lemma testBit_groupsMask_iff (gs : List IncompatGroup) (c : ℕ) :
    (groupsMask gs).testBit c = true ↔ ∃ g ∈ gs, c ∈ groupMembers g := by
  induction gs with
  | nil => simp [groupsMask]
  | cons g gs ih =>
    rw [groupsMask, Nat.testBit_or, Bool.or_eq_true, testBit_bitMask_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨g', hg', hc⟩)
      · exact ⟨g, .inl rfl, h⟩
      · exact ⟨g', .inr hg', hc⟩
    · rintro ⟨g', rfl | hg', hc⟩
      · exact .inl hc
      · exact .inr ⟨g', hg', hc⟩

/-- Soundness of `checkExtTree`: proves `(presentChords f).card ≤ H`. -/
theorem checkExtTree_sound {k m H : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {tr : ExtTree} {active cands : List ℕ}
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    (hcov : ∀ cid ∈ presentChords (k := k) (G := G) (by omega) f, cid ∈ active ∨ cid ∈ cands)
    (hok : checkExtTree k (2 * k + 1 + 2 * m) H active cands tr = true) :
    (presentChords (k := k) (G := G) (by omega) f).card ≤ H := by
  let ℓ := 2 * k + 1 + 2 * m
  let P := presentChords (k := k) (G := G) (by omega : 0 < ℓ) f
  induction tr generalizing active cands with
  | filter blocked rest ih =>
    simp only [checkExtTree, Bool.and_eq_true, List.all_eq_true] at hok
    refine ih hact ?_ hok.2
    intro cid hcid
    rcases hcov cid hcid with ha | hc
    · exact .inl ha
    · right
      refine List.mem_filter.mpr ⟨hc, ?_⟩
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hbit
      rw [testBit_bitMask_iff] at hbit
      obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
      dsimp at hfst; subst hfst
      have htrue := hok.1 (c', w) hmem
      refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ w htrue
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcid
      · exact hact x hx'
  | colorLeaf groups =>
    simp only [checkExtTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨hH, hgs⟩, hmask⟩ := hok
    -- Partition `P` into `P ∩ active.toFinset` and `P \ active.toFinset`.
    let P_rem := P \ active.toFinset
    have hP_card : P.card ≤ active.length + P_rem.card := by
      have hsub : P ⊆ active.toFinset ∪ P_rem := by
        intro x hx; by_cases ha : x ∈ active.toFinset
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
      calc P.card ≤ (active.toFinset ∪ P_rem).card := Finset.card_le_card hsub
        _ ≤ active.toFinset.card + P_rem.card := Finset.card_union_le _ _
        _ ≤ active.length + P_rem.card := Nat.add_le_add_right (List.toFinset_card_le active) _
    -- Every `c ∈ P_rem` lies in `cands`, hence in `groupMembers g` for some `g ∈ groups`.
    -- Each group `g` contains AT MOST 1 element of `P_rem`, so `P_rem.card ≤ groups.length`!
    have hPrem_le : P_rem.card ≤ groups.length := by
      have hcov_g : P_rem ⊆ (Finset.range groups.length).biUnion fun idx =>
          if h : idx < groups.length then P ∩ (groupMembers groups[idx]).toFinset else ∅ := by
        intro c hc
        have hcP := (Finset.mem_sdiff.mp hc).1
        have hcNA : c ∉ active := fun h => (Finset.mem_sdiff.mp hc).2 (List.mem_toFinset.mpr h)
        have hcC : c ∈ cands := (hcov c hcP).resolve_left hcNA
        obtain ⟨g, hg, hcg⟩ := (testBit_groupsMask_iff groups c).mp (hmask c hcC)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx, by
          rw [dif_pos hidx]; exact Finset.mem_inter.mpr ⟨hcP, List.mem_toFinset.mpr hcg⟩⟩
      calc P_rem.card
          ≤ ((Finset.range groups.length).biUnion fun idx =>
              if h : idx < groups.length then P ∩ (groupMembers groups[idx]).toFinset else ∅).card :=
            Finset.card_le_card hcov_g
        _ ≤ ∑ idx ∈ Finset.range groups.length,
              (if h : idx < groups.length then P ∩ (groupMembers groups[idx]).toFinset else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ Finset.range groups.length, 1 := Finset.sum_le_sum fun idx hidx => by
            have hi : idx < groups.length := Finset.mem_range.mp hidx
            rw [dif_pos hi]
            refine Finset.card_le_one.mpr fun x hx y hy => ?_
            by_contra hne
            have hxP := (Finset.mem_inter.mp hx).1
            have hxG := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
            have hyP := (Finset.mem_inter.mp hy).1
            have hyG := List.mem_toFinset.mp (Finset.mem_inter.mp hy).2
            have hchk := hgs groups[idx] (List.getElem_mem hi)
            exact checkGroupAux_card_le_one hk hm hf_inj hf_mem hf_adj hno hact [] groups[idx]
              (by simp) hchk x (by simpa using hxG) y (by simpa using hyG) hne ⟨hxP, hyP⟩
        _ = groups.length := by simp
    change P.card ≤ H; omega
  | branch cid yes no ihy ihn =>
    simp only [checkExtTree, Bool.and_eq_true] at hok
    by_cases hcid : cid ∈ P
    · refine ihy (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hcid; exact hact x hx') ?_ hok.1
      intro x hx
      rcases hcov x hx with ha | hc
      · exact .inl (List.mem_cons_of_mem cid ha)
      · by_cases heq : x = cid
        · exact .inl (by simp [heq])
        · exact .inr (List.mem_filter.mpr ⟨hc, by simp [heq]⟩)
    · refine ihn hact ?_ hok.2
      intro x hx
      have hne : x ≠ cid := fun h => hcid (h ▸ hx)
      exact (hcov x hx).imp_right fun hc => List.mem_filter.mpr ⟨hc, by simp [hne]⟩

/-! ### Dihedral Canonicalization Lemmas -/

private lemma mem_insertSorted (x a : ℕ) (xs : List ℕ) :
    a ∈ insertSorted x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted; split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortNat (a : ℕ) (xs : List ℕ) : a ∈ sortNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertSorted, ih]

private lemma length_insertSorted (x : ℕ) (xs : List ℕ) :
    (insertSorted x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => unfold insertSorted; split_ifs <;> simp [ih]

private lemma length_sortNat (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, length_insertSorted, ih]

private lemma insertSorted_pairwise_le {x : ℕ} {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    (insertSorted x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    unfold insertSorted; split_ifs with hxy
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'; exact hxy; exact hxy.trans (h.1 z hz'),
        List.pairwise_cons.mpr h⟩
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih h.2⟩
      rcases (mem_insertSorted x z ys).mp hz with rfl | hz'
      · omega
      · exact h.1 z hz'

private lemma sortNat_pairwise_le (xs : List ℕ) : (sortNat xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => exact insertSorted_pairwise_le ih

private lemma nodup_insertSorted {x : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : x ∉ xs) :
    (insertSorted x xs).Nodup := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    unfold insertSorted; split_ifs
    · exact List.nodup_cons.mpr ⟨hx, List.nodup_cons.mpr hnd⟩
    · refine List.nodup_cons.mpr ⟨fun hy => ?_, ih hnd.2 hxs⟩
      rcases (mem_insertSorted x y ys).mp hy with h | h
      · exact hxy h.symm
      · exact hnd.1 h

private lemma nodup_sortNat {xs : List ℕ} (hnd : xs.Nodup) : (sortNat xs).Nodup := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    exact nodup_insertSorted (ih hnd.2) (fun h => hnd.1 ((mem_sortNat x xs).mp h))

private lemma sortNat_eq_of_eq_toFinset {xs ys : List ℕ} (h1 : xs.Nodup) (h2 : ys.Nodup)
    (heq : xs.toFinset = ys.toFinset) : sortNat xs = sortNat ys := by
  have aux : ∀ (a b : List ℕ), a.Nodup → b.Nodup → a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
      (∀ z, z ∈ a ↔ z ∈ b) → a = b := by
    intro a; induction a with
    | nil =>
      intro b _ _ _ _ hiff
      cases b with
      | nil => rfl
      | cons y ys => exact False.elim (by simpa using (hiff y).mpr List.mem_cons_self)
    | cons x xs ih =>
      intro b ha hb hpa hpb hiff
      cases b with
      | nil => exact False.elim (by simpa using (hiff x).mp List.mem_cons_self)
      | cons y ys =>
        rw [List.nodup_cons] at ha hb
        rw [List.pairwise_cons] at hpa hpb
        have hxy : x ≤ y := by
          rcases List.mem_cons.mp ((hiff y).mpr List.mem_cons_self) with rfl | hy
          · exact le_rfl
          · exact hpa.1 y hy
        have hyx : y ≤ x := by
          rcases List.mem_cons.mp ((hiff x).mp List.mem_cons_self) with rfl | hx
          · exact le_rfl
          · exact hpb.1 x hx
        have hEq : x = y := le_antisymm hxy hyx
        subst hEq
        congr 1
        refine ih ys ha.2 hb.2 hpa.2 hpb.2 fun z => ?_
        constructor
        · intro hz
          have hzx : z ≠ x := fun h => ha.1 (h ▸ hz)
          exact (List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hz))).resolve_left hzx
        · intro hz
          have hzx : z ≠ x := fun h => hb.1 (h ▸ hz)
          exact (List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hz))).resolve_left hzx
  refine aux (sortNat xs) (sortNat ys) (nodup_sortNat h1) (nodup_sortNat h2)
    (sortNat_pairwise_le xs) (sortNat_pairwise_le ys) fun z => ?_
  rw [mem_sortNat, mem_sortNat, ← List.mem_toFinset, ← List.mem_toFinset, heq]

/-- Lexicographical `<` on `List ℕ` is a strict total order (irreflexive, transitive, trichotomous). -/
private lemma listLt_irrefl (a : List ℕ) : listLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [listLt, ih]

private lemma listLt_trans {a b c : List ℕ} (h1 : listLt a b = true) (h2 : listLt b c = true) :
    listLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [listLt] at h1
    | cons _ _ =>
      cases c with
      | nil => simp [listLt] at h2
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [listLt] at h1
    | cons y ys =>
      cases c with
      | nil => simp [listLt] at h2
      | cons z zs =>
        unfold listLt at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> try omega
        · exact ih h1 h2

private lemma listLt_total (a b : List ℕ) :
    listLt a b = true ∨ a = b ∨ listLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .inr (.inl rfl)
    | cons _ _ => exact .inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact .inr (.inr rfl)
    | cons y ys =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · left; simp [listLt, hlt]
      · rcases ih ys with h | rfl | h
        · left; simp [listLt, h]
        · exact .inr (.inl rfl)
        · right; right; simp [listLt, h]
      · right; right; simp [listLt, hgt]

/-- Every finite nonempty set of `List ℕ` has a `listLt`-minimum element. -/
private lemma exists_min_listLt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (F : ι → List ℕ) :
    ∃ i : ι, ∀ j : ι, listLt (F j) (F i) = false := by
  suffices ∀ (s : Finset ι), s.Nonempty → ∃ i ∈ s, ∀ j ∈ s, listLt (F j) (F i) = false by
    obtain ⟨i, _, hi⟩ := this Finset.univ Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := ih hs
      by_cases hlt : listLt (F a) (F i) = true
      · refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact listLt_irrefl _
        · apply Bool.eq_false_iff.mpr; intro hja
          have hji := listLt_trans hja hlt
          exact Bool.eq_false_iff.mp (hmin j hj') hji
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Bool.eq_false_iff.mpr hlt
        · exact hmin j hj'
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact listLt_irrefl _⟩

/-- Soundness of `checkAnchorTree` for a canonical `q`-anchor `A ⊆ chordSet G f (2 * t)`. -/
lemma checkAnchorTree_sound {k m H q t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {A : Finset ℕ} (hA_card : A.card = q)
    (hA_sub : ∀ u ∈ A, ∃ hu : u < 2 * k + 1 + 2 * m,
      (⟨u, hu⟩ : Fin (2 * k + 1 + 2 * m)) ∈ chordSet (G := G) (by omega) f (2 * t))
    (hA_canon : ∀ (refl : Bool) (e : ℕ), e < 2 * k + 1 + 2 * m →
      ∀ (L : List ℕ), L.Nodup → L.toFinset = A →
        listLt (dihedralMap (2 * k + 1 + 2 * m) refl e L) (sortNat L) = false)
    {tr : AnchorTree} {sel rem : List ℕ}
    (hsel_nd : sel.Nodup) (hrem_nd : rem.Nodup) (hsel_sub : ∀ u ∈ sel, u ∈ A)
    (hcov : ∀ u ∈ A, u ∈ sel ∨ u ∈ rem) (hdisj : ∀ u ∈ sel, u ∉ rem)
    (hok : checkAnchorTree k (2 * k + 1 + 2 * m) H q t sel rem tr = true) :
    (presentChords (k := k) (G := G) (by omega) f).card ≤ H := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  have hact_of_sel : ∀ (xs : List ℕ), (∀ u ∈ xs, u ∈ A) →
      ∀ cid ∈ xs.map (chordId ℓ t), cid ∈ presentChords (k := k) (G := G) hℓpos f := by
    intro xs hxs cid hcid
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcid
    obtain ⟨hlt, hmem⟩ := hA_sub u (hxs u hu)
    exact chordId_mem_presentChords hℓpos f ht1 ht2 (Finset.mem_filter.mp hmem).2
  induction tr generalizing sel rem with
  | pruned w =>
    exact (checkChordWit_false hk hm hf_inj hf_mem hf_adj hno
      (hact_of_sel sel hsel_sub) w hok).elim
  | aFilter blocked rest ih =>
    simp only [checkAnchorTree, Bool.and_eq_true, List.all_eq_true] at hok
    refine ih hsel_nd (hrem_nd.filter _) hsel_sub ?_ (fun u hu h => hdisj u hu (List.mem_filter.mp h).1) hok.2
    intro u hu
    rcases hcov u hu with hs | hr
    · exact .inl hs
    · right
      refine List.mem_filter.mpr ⟨hr, ?_⟩
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hbit
      rw [testBit_bitMask_iff] at hbit
      obtain ⟨⟨u', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
      dsimp at hfst; subst hfst
      have htrue := hok.1 (u', w) hmem
      obtain ⟨hlt, hch⟩ := hA_sub u' hu
      refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ w htrue
      intro cid hcid
      rcases List.mem_cons.mp hcid with rfl | hcid'
      · exact chordId_mem_presentChords hℓpos f ht1 ht2 (Finset.mem_filter.mp hch).2
      · exact hact_of_sel sel hsel_sub cid hcid'
  | nonCanon refl e =>
    simp only [checkAnchorTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlen, he⟩, hlt⟩ := hok
    have hEq : sel.toFinset = A := Finset.eq_of_subset_of_card_le
      (fun u hu => hsel_sub u (List.mem_toFinset.mp hu))
      (by rw [List.toFinset_card_of_nodup hsel_nd, hlen, hA_card])
    have hfalse := hA_canon refl e he sel hsel_nd hEq
    rw [hfalse] at hlt; simp at hlt
  | exclude ext =>
    simp only [checkAnchorTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine checkExtTree_sound hk hm hf_inj hf_mem hf_adj hno
      (hact_of_sel sel hsel_sub) ?_ hok.2
    intro cid hcid
    by_cases hmem : cid ∈ sel.map (chordId ℓ t)
    · exact .inl hmem
    · right
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ((mem_presentChords_iff hℓpos f cid).mp hcid).1, ?_⟩
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hbit; exact hmem ((testBit_bitMask_iff _ _).mp hbit)
  | split take skip iht ihs =>
    cases rem with
    | nil => simp [checkAnchorTree] at hok
    | cons u rem' =>
      simp only [checkAnchorTree, Bool.and_eq_true] at hok
      rw [List.nodup_cons] at hrem_nd
      by_cases hu : u ∈ A
      · have hu_not_sel : u ∉ sel := fun h => hdisj u h List.mem_cons_self
        refine iht (List.nodup_cons.mpr ⟨hu_not_sel, hsel_nd⟩) hrem_nd.2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hu; exact hsel_sub x hx')
          (fun x hx => by
            rcases hcov x hx with hs | hr
            · exact .inl (List.mem_cons_of_mem u hs)
            · rcases List.mem_cons.mp hr with rfl | hr'
              · exact .inl List.mem_cons_self
              · exact .inr hr')
          (fun x hx hr => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hrem_nd.1 hr
            · exact hdisj x hx' (List.mem_cons_of_mem u hr))
          hok.1
      · refine ihs hsel_nd hrem_nd.2 hsel_sub
          (fun x hx => by
            rcases hcov x hx with hs | hr
            · exact .inl hs
            · rcases List.mem_cons.mp hr with rfl | hr'
              · exact (hu hx).elim
              · exact .inr hr')
          (fun x hx hr => hdisj x hx (List.mem_cons_of_mem u hr))
          hok.2
  | impossible =>
    simp only [checkAnchorTree, decide_eq_true_eq] at hok
    have hsub : A ⊆ sel.toFinset ∪ rem.toFinset := by
      intro u hu
      rcases hcov u hu with hs | hr
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hs)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hr)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := List.toFinset_card_le sel
    have h2 := List.toFinset_card_le rem
    omega

/-! ### Dihedral Action on `chordSet` & Canonical Anchor Selection -/

@[inline] private def dMap (ℓ : ℕ) (refl : Bool) (e a : ℕ) : ℕ :=
  if refl then (e + ℓ - a) % ℓ else (a + ℓ - e) % ℓ

private lemma dMap_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (refl : Bool) (e a : ℕ) : dMap ℓ refl e a < ℓ := by
  unfold dMap; split_ifs <;> exact Nat.mod_lt _ hℓ

private lemma dMap_inj {ℓ : ℕ} (_hℓ : 0 < ℓ) (refl : Bool) {e a b : ℕ}
    (he : e < ℓ) (ha : a < ℓ) (hb : b < ℓ) (h : dMap ℓ refl e a = dMap ℓ refl e b) : a = b := by
  unfold dMap at h
  have mod_sub : ∀ x y : ℕ, x < ℓ → y < ℓ →
      (x + ℓ - y) % ℓ = if y ≤ x then x - y else x + ℓ - y := by
    intro x y hx hy
    split_ifs with hle
    · rw [show x + ℓ - y = (x - y) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rw [mod_sub a e ha he, mod_sub b e hb he] at h; split_ifs at h <;> omega
  · rw [mod_sub e a he ha, mod_sub e b he hb] at h; split_ifs at h <;> omega

private lemma dMap_comp {ℓ : ℕ} (hℓ : 0 < ℓ) (r₂ : Bool) {e₂ : ℕ} (he₂ : e₂ < ℓ)
    (r₁ : Bool) {e₁ : ℕ} (he₁ : e₁ < ℓ) :
    ∃ (r₃ : Bool) (e₃ : ℕ), e₃ < ℓ ∧
      ∀ a, a < ℓ → dMap ℓ r₂ e₂ (dMap ℓ r₁ e₁ a) = dMap ℓ r₃ e₃ a := by
  have mod_sub : ∀ x y : ℕ, x < ℓ → y < ℓ →
      (x + ℓ - y) % ℓ = if y ≤ x then x - y else x + ℓ - y := by
    intro x y hx hy
    split_ifs with hle
    · rw [show x + ℓ - y = (x - y) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have mod_eq_of_sub : ∀ x y : ℕ, x < ℓ → y < ℓ → (x + ℓ - y) % ℓ < ℓ :=
    fun x y _ _ => Nat.mod_lt _ hℓ
  cases r₂ <;> cases r₁
  · refine ⟨false, (e₁ + e₂) % ℓ, Nat.mod_lt _ hℓ, fun a ha => ?_⟩
    simp only [dMap, Bool.false_eq_true, ↓reduceIte]
    have h1 := mod_sub a e₁ ha he₁
    have h2 := mod_sub ((a + ℓ - e₁) % ℓ) e₂ (Nat.mod_lt _ hℓ) he₂
    have h3 := mod_sub a ((e₁ + e₂) % ℓ) ha (Nat.mod_lt _ hℓ)
    have h4 : (e₁ + e₂) % ℓ = if e₁ + e₂ < ℓ then e₁ + e₂ else e₁ + e₂ - ℓ := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, h1, h3, h4]; split_ifs <;> omega
  · refine ⟨true, (e₁ + ℓ - e₂) % ℓ, Nat.mod_lt _ hℓ, fun a ha => ?_⟩
    simp only [dMap, Bool.false_eq_true, ↓reduceIte]
    have h1 := mod_sub e₁ a he₁ ha
    have h2 := mod_sub ((e₁ + ℓ - a) % ℓ) e₂ (Nat.mod_lt _ hℓ) he₂
    have h3 := mod_sub ((e₁ + ℓ - e₂) % ℓ) a (Nat.mod_lt _ hℓ) ha
    have h4 := mod_sub e₁ e₂ he₁ he₂
    rw [h2, h1, h3, h4]; split_ifs <;> omega
  · refine ⟨true, (e₁ + e₂) % ℓ, Nat.mod_lt _ hℓ, fun a ha => ?_⟩
    simp only [dMap, Bool.false_eq_true, ↓reduceIte]
    have h1 := mod_sub a e₁ ha he₁
    have h2 := mod_sub e₂ ((a + ℓ - e₁) % ℓ) he₂ (Nat.mod_lt _ hℓ)
    have h3 := mod_sub ((e₁ + e₂) % ℓ) a (Nat.mod_lt _ hℓ) ha
    have h4 : (e₁ + e₂) % ℓ = if e₁ + e₂ < ℓ then e₁ + e₂ else e₁ + e₂ - ℓ := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, h1, h3, h4]; split_ifs <;> omega
  · refine ⟨false, (e₁ + ℓ - e₂) % ℓ, Nat.mod_lt _ hℓ, fun a ha => ?_⟩
    simp only [dMap, Bool.false_eq_true, ↓reduceIte]
    have h1 := mod_sub e₁ a he₁ ha
    have h2 := mod_sub e₂ ((e₁ + ℓ - a) % ℓ) he₂ (Nat.mod_lt _ hℓ)
    have h3 := mod_sub a ((e₁ + ℓ - e₂) % ℓ) ha (Nat.mod_lt _ hℓ)
    have h4 := mod_sub e₁ e₂ he₁ he₂
    rw [h2, h1, h3, h4]; split_ifs <;> omega

/-- Dihedral cycle transform realizing `dMap ℓ refl e` on `chordSet f (2 * t)`. -/
private def symCycle {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) (f : Fin ℓ → V)
    (refl : Bool) (e : ℕ) : Fin ℓ → V :=
  if refl then rotCycle hℓ (revCycle f) ((ℓ - 1 - 2 * t + ℓ - e) % ℓ)
  else rotCycle hℓ f e

private lemma symCycle_inj {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) {f : Fin ℓ → V}
    (hf : Function.Injective f) (refl : Bool) (e : ℕ) :
    Function.Injective (symCycle hℓ t f refl e) := by
  unfold symCycle; split_ifs
  · exact rotCycle_inj hℓ (revCycle_inj hf) _
  · exact rotCycle_inj hℓ hf _

private lemma symCycle_mem {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) {f : Fin ℓ → V}
    (hf : ∀ i, f i ∈ S) (refl : Bool) (e : ℕ) :
    ∀ i, symCycle hℓ t f refl e i ∈ S := by
  intro i; unfold symCycle; split_ifs <;> exact hf _

private lemma symCycle_adj {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) {f : Fin ℓ → V}
    (hf : ∀ i, G.Adj (f i) (f (OddMidLocal.step i))) (refl : Bool) (e : ℕ) :
    ∀ i, G.Adj (symCycle hℓ t f refl e i) (symCycle hℓ t f refl e (OddMidLocal.step i)) := by
  unfold symCycle; split_ifs
  · exact rotCycle_adj hℓ (revCycle_adj hf) _
  · exact rotCycle_adj hℓ hf _

private lemma symCycle_image {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) {f : Fin ℓ → V}
    (hf : Function.Injective f) (refl : Bool) (e : ℕ) :
    Finset.univ.image (symCycle hℓ t f refl e) = Finset.univ.image f := by
  have hsub : Finset.univ.image (symCycle hℓ t f refl e) ⊆ Finset.univ.image f := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    unfold symCycle; split_ifs
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ (symCycle_inj hℓ t hf refl e)]

private lemma dMap_mem_chordSet {ℓ t : ℕ} (hℓ : 0 < ℓ) (h2t : 2 * t < ℓ)
    {f : Fin ℓ → V} (refl : Bool) {e : ℕ} (he : e < ℓ) {a : Fin ℓ}
    (ha : a ∈ chordSet (G := G) hℓ f (2 * t)) :
    (⟨dMap ℓ refl e a.val, dMap_lt hℓ refl e a.val⟩ : Fin ℓ) ∈
      chordSet (G := G) hℓ (symCycle hℓ t f refl e) (2 * t) := by
  have hadj : G.Adj (f a) (f (shift hℓ a (2 * t))) := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have ha_lt := a.isLt
  cases refl
  · -- Rotation: `b = (a + ℓ - e) % ℓ`, so `shift b e = a`!
    simp only [dMap, symCycle, Bool.false_eq_true, ↓reduceIte, rotCycle]
    have hsh : shift hℓ ⟨(a.val + ℓ - e) % ℓ, Nat.mod_lt _ hℓ⟩ e = a := by
      apply Fin.ext
      change ((a.val + ℓ - e) % ℓ + e) % ℓ = a.val
      rw [Nat.mod_add_mod, show a.val + ℓ - e + e = a.val + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
    have hsh2 : shift hℓ (shift hℓ ⟨(a.val + ℓ - e) % ℓ, Nat.mod_lt _ hℓ⟩ (2 * t)) e =
        shift hℓ a (2 * t) := by
      rw [shift_add, Nat.add_comm (2 * t) e, ← shift_add, hsh]
    rw [hsh, hsh2]; exact hadj
  · -- Reflection + rotation: `b = (e + ℓ - a) % ℓ`, `s = (ℓ - 1 - 2*t + ℓ - e) % ℓ`.
    simp only [dMap, symCycle, ↓reduceIte, rotCycle, revCycle]
    set s := (ℓ - 1 - 2 * t + ℓ - e) % ℓ
    set b : Fin ℓ := ⟨(e + ℓ - a.val) % ℓ, Nat.mod_lt _ hℓ⟩
    set j : Fin ℓ := shift hℓ b s
    set j2 : Fin ℓ := shift hℓ (shift hℓ b (2 * t)) s
    -- Show `j2.val = ℓ - 1 - a.val` and `ℓ - 1 - j.val = (a.val + 2 * t) % ℓ`.
    have hj2_val : j2.val = ℓ - 1 - a.val := by
      have hmod : (j2.val + a.val) % ℓ = ℓ - 1 := by
        have hj2_def : j2.val = (b.val + 2 * t + s) % ℓ := by
          change ((b.val + 2 * t) % ℓ + s) % ℓ = _
          rw [Nat.mod_add_mod]
        rw [hj2_def, Nat.mod_add_mod]
        have h1 : (b.val + 2 * t + s + a.val) % ℓ =
            ((e + ℓ - a.val) + 2 * t + (ℓ - 1 - 2 * t + ℓ - e) + a.val) % ℓ := by
          change (((e + ℓ - a.val) % ℓ + 2 * t + (ℓ - 1 - 2 * t + ℓ - e) % ℓ) + a.val) % ℓ = _
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have hsum : (e + ℓ - a.val) + 2 * t + (ℓ - 1 - 2 * t + ℓ - e) + a.val = (ℓ - 1) + 2 * ℓ := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hj2_lt := j2.isLt
      by_cases hlt : j2.val + a.val < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hj_val : ℓ - 1 - j.val = (a.val + 2 * t) % ℓ := by
      have hmod : (j.val + (a.val + 2 * t) % ℓ) % ℓ = ℓ - 1 := by
        rw [Nat.add_mod_mod]
        have hj_def : j.val = (b.val + s) % ℓ := rfl
        rw [hj_def, Nat.mod_add_mod]
        have h1 : (b.val + s + (a.val + 2 * t)) % ℓ =
            ((e + ℓ - a.val) + (ℓ - 1 - 2 * t + ℓ - e) + (a.val + 2 * t)) % ℓ := by
          change (((e + ℓ - a.val) % ℓ + (ℓ - 1 - 2 * t + ℓ - e) % ℓ) + (a.val + 2 * t)) % ℓ = _
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have hsum : (e + ℓ - a.val) + (ℓ - 1 - 2 * t + ℓ - e) + (a.val + 2 * t) = (ℓ - 1) + 2 * ℓ := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hj_lt := j.isLt
      have hr_lt : (a.val + 2 * t) % ℓ < ℓ := Nat.mod_lt _ hℓ
      by_cases hlt : j.val + (a.val + 2 * t) % ℓ < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have heq1 : (⟨ℓ - 1 - j.val, by omega⟩ : Fin ℓ) = shift hℓ a (2 * t) := Fin.ext hj_val
    have heq2 : (⟨ℓ - 1 - j2.val, by omega⟩ : Fin ℓ) = a := Fin.ext (show ℓ - 1 - j2.val = a.val by omega)
    rw [heq1, heq2]
    exact hadj.symm

/-- Given `q ≤ (chordSet G f (2*t)).card`, pick a dihedral transform `f'` of `f` and a `q`-element
anchor `A ⊆ chordSet G f' (2*t)` that is lexicographically minimal over `D_ℓ` and contains `0`. -/
lemma dihedral_min_anchor {ℓ t q : ℕ} (hℓ : 0 < ℓ) (h2t : 2 * t < ℓ) (hq : 1 ≤ q)
    {f : Fin ℓ → V} (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hcard : q ≤ (chordSet (G := G) hℓ f (2 * t)).card) :
    ∃ (f' : Fin ℓ → V) (A : Finset ℕ),
      Function.Injective f' ∧
      (∀ i, f' i ∈ S) ∧
      (∀ i, G.Adj (f' i) (f' (OddMidLocal.step i))) ∧
      Finset.univ.image f' = Finset.univ.image f ∧
      A.card = q ∧
      0 ∈ A ∧
      (∀ u ∈ A, ∃ hu : u < ℓ, (⟨u, hu⟩ : Fin ℓ) ∈ chordSet (G := G) hℓ f' (2 * t)) ∧
      (∀ (refl : Bool) (e : ℕ), e < ℓ → ∀ (L : List ℕ), L.Nodup → L.toFinset = A →
        listLt (dihedralMap ℓ refl e L) (sortNat L) = false) := by
  obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hcard
  let A₀nat : Finset ℕ := A₀.image Fin.val
  have hA₀nat_card : A₀nat.card = q := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hA₀_card]
  have hA₀nat_lt : ∀ a ∈ A₀nat, a < ℓ := by
    intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.isLt
  let L₀ : List ℕ := A₀nat.toList
  have hL₀_nd : L₀.Nodup := Finset.nodup_toList _
  have hL₀_mem : ∀ a, a ∈ L₀ ↔ a ∈ A₀nat := fun a => Finset.mem_toList
  -- Minimize `dihedralMap ℓ p.1 p.2.val L₀` over `Bool × Fin ℓ`.
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨⟨rstar, estar⟩, hmin⟩ :=
    exists_min_listLt (fun p : Bool × Fin ℓ => dihedralMap ℓ p.1 p.2.val L₀)
  let f' := symCycle hℓ t f rstar estar.val
  let A : Finset ℕ := A₀nat.image (dMap ℓ rstar estar.val)
  have hA_inj : Set.InjOn (dMap ℓ rstar estar.val) (A₀nat : Set ℕ) := fun x hx y hy hxy =>
    dMap_inj hℓ rstar estar.isLt (hA₀nat_lt x hx) (hA₀nat_lt y hy) hxy
  have hA_card : A.card = q := by
    rw [Finset.card_image_of_injOn hA_inj, hA₀nat_card]
  have hA_sub : ∀ u ∈ A, ∃ hu : u < ℓ, (⟨u, hu⟩ : Fin ℓ) ∈ chordSet (G := G) hℓ f' (2 * t) := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x, hxA₀, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨dMap_lt hℓ rstar estar.val x.val, dMap_mem_chordSet hℓ h2t rstar estar.isLt (hA₀_sub hxA₀)⟩
  have hA_canon : ∀ (refl : Bool) (e : ℕ), e < ℓ → ∀ (L : List ℕ), L.Nodup → L.toFinset = A →
      listLt (dihedralMap ℓ refl e L) (sortNat L) = false := by
    intro refl e he L hL_nd hL_fs
    have hL_lt : ∀ b ∈ L, b < ℓ := fun b hb => by
      have hbA : b ∈ A := hL_fs ▸ List.mem_toFinset.mpr hb
      exact (hA_sub b hbA).1
    have hL₀_map_nd : (L₀.map (dMap ℓ rstar estar.val)).Nodup :=
      List.Nodup.map_on (fun x hx y hy hxy =>
        dMap_inj hℓ rstar estar.isLt (hA₀nat_lt x ((hL₀_mem x).mp hx))
          (hA₀nat_lt y ((hL₀_mem y).mp hy)) hxy) hL₀_nd
    have hL₀_map_fs : (L₀.map (dMap ℓ rstar estar.val)).toFinset = A := by
      ext b; simp only [List.mem_toFinset, List.mem_map, A, Finset.mem_image, hL₀_mem]
    have hsortL : sortNat L = dihedralMap ℓ rstar estar.val L₀ :=
      sortNat_eq_of_eq_toFinset hL_nd hL₀_map_nd (hL_fs.trans hL₀_map_fs.symm)
    obtain ⟨r₃, e₃, he₃, hcomp⟩ := dMap_comp hℓ refl he rstar estar.isLt
    have hmap_nd1 : (L.map (dMap ℓ refl e)).Nodup :=
      List.Nodup.map_on (fun x hx y hy hxy =>
        dMap_inj hℓ refl he (hL_lt x hx) (hL_lt y hy) hxy) hL_nd
    have hmap_nd2 : (L₀.map (dMap ℓ r₃ e₃)).Nodup :=
      List.Nodup.map_on (fun x hx y hy hxy =>
        dMap_inj hℓ r₃ he₃ (hA₀nat_lt x ((hL₀_mem x).mp hx))
          (hA₀nat_lt y ((hL₀_mem y).mp hy)) hxy) hL₀_nd
    have hmap_fs : (L.map (dMap ℓ refl e)).toFinset = (L₀.map (dMap ℓ r₃ e₃)).toFinset := by
      ext z; simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨b, hbL, rfl⟩
        have hbA : b ∈ A := hL_fs ▸ List.mem_toFinset.mpr hbL
        obtain ⟨a, haA₀, rfl⟩ := Finset.mem_image.mp hbA
        exact ⟨a, (hL₀_mem a).mpr haA₀, (hcomp a (hA₀nat_lt a haA₀)).symm⟩
      · rintro ⟨a, haL₀, rfl⟩
        have haA₀ := (hL₀_mem a).mp haL₀
        have hbA : dMap ℓ rstar estar.val a ∈ A := Finset.mem_image_of_mem _ haA₀
        have hbL : dMap ℓ rstar estar.val a ∈ L := List.mem_toFinset.mp (hL_fs.symm ▸ hbA)
        exact ⟨_, hbL, hcomp a (hA₀nat_lt a haA₀)⟩
    have hdihL : dihedralMap ℓ refl e L = dihedralMap ℓ r₃ e₃ L₀ :=
      sortNat_eq_of_eq_toFinset hmap_nd1 hmap_nd2 hmap_fs
    rw [hdihL, hsortL]
    exact hmin (r₃, ⟨e₃, he₃⟩)
  -- Finally, `0 ∈ A` by minimality against rotating any element `u ∈ A` to `0`.
  have h0_mem : 0 ∈ A := by
    by_contra h0
    obtain ⟨u, huA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hu_lt : u < ℓ := (hA_sub u huA).1
    let L := A.toList
    have hL_nd : L.Nodup := Finset.nodup_toList A
    have hL_fs : L.toFinset = A := Finset.toList_toFinset A
    have hfalse := hA_canon false u hu_lt L hL_nd hL_fs
    -- `sortNat L` is nonempty with head `x ∈ A`, so `0 < x`.
    have hL_ne : L ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [L, Finset.length_toList, hA_card, List.length_nil] at this; omega
    have h0_in_dih : 0 ∈ dihedralMap ℓ false u L := by
      rw [dihedralMap, mem_sortNat]
      refine List.mem_map.mpr ⟨u, Finset.mem_toList.mpr huA, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show u + ℓ - u = ℓ by omega, Nat.mod_self]
    have hdih_ne : dihedralMap ℓ false u L ≠ [] := fun h => by rw [h] at h0_in_dih; simp at h0_in_dih
    cases hd : dihedralMap ℓ false u L with
    | nil => exact (hdih_ne hd).elim
    | cons d ds =>
      have hd0 : d = 0 := by
        have hp := sortNat_pairwise_le (L.map fun a => if false then (u + ℓ - a) % ℓ else (a + ℓ - u) % ℓ)
        change (dihedralMap ℓ false u L).Pairwise (· ≤ ·) at hp
        rw [hd, List.pairwise_cons] at hp
        rw [hd, List.mem_cons] at h0_in_dih
        rcases h0_in_dih with h | h
        · omega
        · have := hp.1 0 h; omega
      subst hd0
      cases hs : sortNat L with
      | nil =>
        have := length_sortNat L; rw [hs] at this
        have : L = [] := List.eq_nil_of_length_eq_zero this.symm
        exact (hL_ne this).elim
      | cons x xs =>
        have hxA : x ∈ A := by
          have : x ∈ sortNat L := hs ▸ List.mem_cons_self
          exact Finset.mem_toList.mp ((mem_sortNat x L).mp this)
        have hx_pos : 0 < x := by
          by_contra hx0; have : x = 0 := by omega
          exact h0 (this ▸ hxA)
        rw [hd, hs] at hfalse
        simp [listLt, hx_pos] at hfalse
  exact ⟨f', A, symCycle_inj hℓ t hf_inj rstar estar.val, symCycle_mem hℓ t hf_mem rstar estar.val,
    symCycle_adj hℓ t hf_adj rstar estar.val, symCycle_image hℓ t hf_inj rstar estar.val,
    hA_card, h0_mem, hA_sub, hA_canon⟩

/-- Master soundness theorem for `checkThresholdCert`:
a single pure-kernel `Bool` check certifies `OddMidLocal.edges G (univ.image f) ≤ (2*k + 1 + 2*m) + H`! -/
theorem checkThresholdCert_sound {k m H q : ℕ} {omitFour : Bool} {trees : List AnchorTree}
    (hk : if omitFour then 4 ≤ k else 3 ≤ k) (hm : 1 ≤ m)
    (hok : checkThresholdCert k m H q omitFour trees = true)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1)) :
    OddMidLocal.edges G (Finset.univ.image f) ≤ (2 * k + 1 + 2 * m) + H := by
  let ℓ := 2 * k + 1 + 2 * m
  have hk3 : 3 ≤ k := by cases omitFour <;> (simp_all; try omega)
  have hℓpos : 0 < ℓ := by omega
  by_contra hgt
  push Not at hgt
  simp only [checkThresholdCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hq, hquota⟩, hlen⟩, hall⟩ := hok
  -- Extract a chord class `t ∈ [tMin, k - 1]` with `q ≤ (chordSet G f (2*t)).card`.
  have hex : ∃ t : ℕ, (if omitFour then 3 else 2) ≤ t ∧ t ≤ k - 1 ∧
      q ≤ (chordSet (G := G) hℓpos f (2 * t)).card := by
    cases omitFour
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk hquota ⊢
      exact chord_quota_pigeonhole hk hm hq hf_inj hf_mem hf_adj hno hgt (by simpa using hquota)
    · simp only [↓reduceIte] at hk hquota ⊢
      exact chord_quota_pigeonhole_omit4 hk hm hq hf_inj hf_mem hf_adj hno hgt (by simpa using hquota)
  obtain ⟨t, htMin, htMax, hq_card⟩ := hex
  let tMin := if omitFour then 3 else 2
  have htMin_le : tMin ≤ t := htMin
  have h2t_lt : 2 * t < ℓ := by omega
  obtain ⟨f', A, hf'_inj, hf'_mem, hf'_adj, hf'_img, hA_card, h0A, hA_sub, hA_canon⟩ :=
    dihedral_min_anchor hℓpos h2t_lt hq hf_inj hf_mem hf_adj hq_card
  -- Pull out the certified `AnchorTree` for `idx = t - tMin`.
  have hidx_lt : t - tMin < trees.length := by
    have : trees.length = k - tMin := hlen
    omega
  have hmem_zip : checkAnchorTree k ℓ H q (tMin + (t - tMin)) [0]
      ((List.range (ℓ - 1)).map (· + 1)) trees[t - tMin] ∈
      List.zipWith (fun idx tr => checkAnchorTree k ℓ H q (tMin + idx) [0]
        ((List.range (ℓ - 1)).map (· + 1)) tr) (List.range trees.length) trees := by
    rw [List.mem_iff_getElem]
    refine ⟨t - tMin, by simp [hidx_lt], ?_⟩
    simp [List.getElem_zipWith]
  have htree_ok : checkAnchorTree k ℓ H q t [0] ((List.range (ℓ - 1)).map (· + 1)) trees[t - tMin] = true := by
    have h := hall _ hmem_zip
    rwa [show tMin + (t - tMin) = t by omega] at h
  have hrem_nd : ((List.range (ℓ - 1)).map (· + 1)).Nodup :=
    (List.nodup_range).map (fun _ _ h => by omega)
  have ht1 : 1 ≤ t := by
    have : 2 ≤ tMin := by dsimp [tMin]; split_ifs <;> omega
    omega
  have hpres_le := checkAnchorTree_sound (by omega : 2 ≤ k) hm ht1 htMax
    hf'_inj hf'_mem hf'_adj hno hA_card hA_sub hA_canon
    (List.nodup_singleton 0) hrem_nd
    (fun u hu => by rw [List.mem_singleton.mp hu]; exact h0A)
    (fun u hu => by
      by_cases hu0 : u = 0
      · exact .inl (by simp [hu0])
      · right; refine List.mem_map.mpr ⟨u - 1, List.mem_range.mpr ?_, by omega⟩
        have hlt := (hA_sub u hu).1; omega)
    (fun u hu hrem => by
      rw [List.mem_singleton.mp hu] at hrem
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hrem; omega)
    htree_ok
  have hcard_eq := presentChords_card (by omega : 2 ≤ k) hm hf'_inj hf'_mem hf'_adj hno
  rw [hf'_img] at hcard_eq
  omega

/-- `OddMid`-native wrapper for `OddMidSparseEngine`. -/
theorem chord_bound_of_thresholdCert {k m H q : ℕ} {omitFour : Bool} {trees : List AnchorTree}
    (hk : if omitFour then 4 ≤ k else 3 ≤ k) (hm : 1 ≤ m)
    (hok : checkThresholdCert k m H q omitFour trees = true)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + H := by
  rw [OddMid.verts, ← localEdges_eq_edges]
  exact checkThresholdCert_sound hk hm hok hf.inj hf.mem hf.adj
    (fun u hu1 hu2 h => hno u hu1 hu2 (hasCycleIn_iff_hasC.mp h))

end Soundness
end OddMidChord
