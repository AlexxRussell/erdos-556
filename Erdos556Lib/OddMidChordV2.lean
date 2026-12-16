module

public import Erdos556Lib.OddCond7Cert
public import Erdos556Lib.OddAttachCertV3

@[expose] public section

/-!
Batched chord checks for the middle odd cycles. Reuse the shift cache, witness
format, and group checker of OddMidChordFast. At an anchor split record a
specific reason for each deletion. At a full selection rotate whole rows of
incompatible chord IDs and check coverage with one bitwise inclusion.
-/

open SimpleGraph Finset OddMidLocal OddMidWitness OddMidChord OddMidChordFast
open OddMidCond7 (rotateRows rowPrefix)
open OddMidAttachV3 (testBit_fullMask_iff)

namespace OddMidChordV2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- Arguments below ℓ² identify the two selected starts of a cache lookup.
Larger arguments are packed cycle witnesses. -/
def checkDeletion (k ℓ t s0 : ℕ) (tr : CTrie) (sel : List ℕ) (u w : ℕ) : Bool :=
  if w < ℓ * ℓ then
    let a := w / ℓ
    let b := w % ℓ
    let c := shiftCid ℓ (chordId ℓ t u) a
    sel.contains a && (s0.testBit c ||
      (sel.contains b && (ctrieGet tr (shiftCid ℓ (chordId ℓ t b) a)).testBit c))
  else checkChordWit k ℓ (chordId ℓ t u :: sel.map (chordId ℓ t)) w

def rowMask (ℓ s0 : ℕ) (tr : CTrie) (a : ℕ) : List ℕ → ℕ
  | [] => s0
  | c :: cs => ctrieGet tr (shiftCid ℓ c a) ||| rowMask ℓ s0 tr a cs

def excluded (ℓ rows s0 : ℕ) (tr : CTrie) (active : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    rotateRows ℓ rows a (rowMask ℓ s0 tr a active) ||| excluded ℓ rows s0 tr active rest

def checkExt (k ℓ H : ℕ) (tr : CTrie) (anchors active : List ℕ) :
    ℕ → FastExtTree → Bool
  | seen, .filter blocked _ rest =>
    blocked.all (fun p => checkChordWit k ℓ (p.1 :: active) p.2) &&
    checkExt k ℓ H tr anchors active (seen ||| bitMask (blocked.map Prod.fst)) rest
  | seen, .colorLeaf groups =>
    decide (active.length + groups.length ≤ H) &&
    groups.all (fun g => checkFastGroup k ℓ tr anchors active g) &&
    let full := (1 <<< ((k - 1) * ℓ)) - 1
    ((seen ||| fastGroupsMask groups) &&& full) == full
  | _, _ => false

def checkTree (k ℓ H q t : ℕ) (s0Mask : ℕ) (f0Trie : CTrie)
    (sel rem : List ℕ) : FastAnchorTree → Bool
  | .autoFilter _ _ => false
  | .aFilter blocked remLit rest =>
    blocked.all (fun p => checkDeletion k ℓ t s0Mask f0Trie sel p.1 p.2) &&
    let mask := bitMask (blocked.map Prod.fst)
    ((rem.filter fun u => !mask.testBit u) == remLit) &&
    checkTree k ℓ H q t s0Mask f0Trie sel remLit rest
  | .nonCanon refl e =>
    decide (sel.length = q) && decide (e < ℓ) &&
    listLt (dihedralMap ℓ refl e sel) (sortNat sel)
  | .exclude actLit ext =>
    decide (sel.length = q) &&
    (sel.map (chordId ℓ t) == actLit) &&
    checkExt k ℓ H f0Trie sel actLit
      (bitMask actLit ||| excluded ℓ (k - 1) s0Mask f0Trie actLit sel) ext
  | .split take skip =>
    match rem with
    | [] => false
    | u :: rem' =>
      checkTree k ℓ H q t s0Mask f0Trie (u :: sel) rem' take &&
      checkTree k ℓ H q t s0Mask f0Trie sel rem' skip
  | .impossible =>
    decide (sel.length + rem.length < q)

def checkClass (k ℓ H q t : ℕ) (cert : FastClassCert) : Bool :=
  checkCache k ℓ t cert.s0Wits cert.f0Entries &&
  let s0Mask := bitMask (cert.s0Wits.map Prod.fst)
  let f0Trie := buildCTrie cert.f0Entries
  let rem0 := (List.range (ℓ - 1)).map (· + 1)
  checkTree k ℓ H q t s0Mask f0Trie [0] rem0 cert.tree

def checkAll (k m H q : ℕ) (omitFour : Bool) (certs : List FastClassCert) : Bool :=
  let ℓ := 2 * k + 1 + 2 * m
  let tMin := if omitFour then 3 else 2
  let quotaOk :=
    if omitFour then decide (2 + 2 * ℓ / (m + 3) + (q - 1) * (k - 3) ≤ H)
    else decide (2 + (q - 1) * (k - 2) ≤ H)
  decide (1 ≤ q) && quotaOk &&
  decide (certs.length = k - tMin) &&
  (List.zipWith (fun idx cert => checkClass k ℓ H q (tMin + idx) cert)
    (List.range certs.length) certs).all id

/-- Materialize `s0Mask`, `f0Trie`, and `rem0` ONCE as literal normal forms so `checkTree`
never re-evaluates `buildCTrie` or `List.range` under call-by-name kernel reduction! -/
theorem checkClass_of_parts {k ℓ H q t : ℕ} {cert : FastClassCert}
    {s0MaskLit : ℕ} {f0TrieLit : CTrie} {rem0Lit : List ℕ}
    (hcache : checkCache k ℓ t cert.s0Wits cert.f0Entries = true)
    (hs0 : bitMask (cert.s0Wits.map Prod.fst) = s0MaskLit)
    (hf0 : buildCTrie cert.f0Entries = f0TrieLit)
    (hrem0 : (List.range (ℓ - 1)).map (· + 1) = rem0Lit)
    (htree : checkTree k ℓ H q t s0MaskLit f0TrieLit [0] rem0Lit cert.tree = true) :
    checkClass k ℓ H q t cert = true := by
  unfold checkClass
  dsimp only
  rw [hcache, hs0, hf0, hrem0, htree]
  rfl

/-- Combine independently-verified per-class certificates in `O(k)` kernel time with zero re-evaluation. -/
theorem checkAll_of_all {k m H q : ℕ} {omitFour : Bool} {certs : List FastClassCert}
    (hhead : (decide (1 ≤ q) &&
      (if omitFour then decide (2 + 2 * (2 * k + 1 + 2 * m) / (m + 3) + (q - 1) * (k - 3) ≤ H)
       else decide (2 + (q - 1) * (k - 2) ≤ H)) &&
      decide (certs.length = k - (if omitFour then 3 else 2))) = true)
    (hall : ∀ i (hi : i < certs.length),
      checkClass k (2 * k + 1 + 2 * m) H q ((if omitFour then 3 else 2) + i) certs[i] = true) :
    checkAll k m H q omitFour certs = true := by
  unfold checkAll
  rw [Bool.and_eq_true]
  refine ⟨hhead, List.all_eq_true.mpr ?_⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [List.length_zipWith, List.length_range, min_self] at hi
  simp only [List.getElem_zipWith, List.getElem_range, id_eq]
  exact hall i hi

/-- Factor a binary split without reducing the checks of its children. -/
theorem joinSplit {k ℓ H q t s0 : ℕ} {tr : CTrie} {sel rem : List ℕ} {u : ℕ}
    {yes no : FastAnchorTree}
    (hy : checkTree k ℓ H q t s0 tr (u :: sel) rem yes = true)
    (hn : checkTree k ℓ H q t s0 tr sel rem no = true) :
    checkTree k ℓ H q t s0 tr sel (u :: rem) (.split yes no) = true := by
  simp only [checkTree, hy, hn, Bool.and_self]

theorem joinFilter {k ℓ H q t s0 : ℕ} {tr : CTrie} {sel rem lit : List ℕ}
    {rest : FastAnchorTree} {bs : List (ℕ × ℕ)}
    (h : (bs.all (fun p => checkDeletion k ℓ t s0 tr sel p.1 p.2) &&
      ((rem.filter fun u => !(bitMask (bs.map Prod.fst)).testBit u) == lit)) = true)
    (hr : checkTree k ℓ H q t s0 tr sel lit rest = true) :
    checkTree k ℓ H q t s0 tr sel rem (.aFilter bs lit rest) = true := by
  simp only [checkTree, Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2,hr⟩

-- The lookup and group lemmas are private in the peer module. Establish
-- their local forms against its public definitions.
private lemma ctrieGetAux_empty (d idx : ℕ) : ctrieGetAux d .empty idx = 0 := by
  cases d <;> rfl

private lemma testBit_ctrieInsertAux (d : ℕ) :
    ∀ (tr : CTrie) (k m idx c : ℕ), k < 2 ^ d → idx < 2 ^ d →
      (ctrieGetAux d (ctrieInsertAux d tr k m) idx).testBit c = true →
      (ctrieGetAux d tr idx).testBit c = true ∨ (idx = k ∧ m.testBit c = true) := by
  induction d with
  | zero =>
    intro tr k m idx c hk hidx hbit
    have hk0 : k = 0 := by omega
    have hidx0 : idx = 0 := by omega
    subst hk0; subst hidx0
    cases tr with
    | empty => right; exact ⟨rfl, hbit⟩
    | leaf old =>
      simp only [ctrieInsertAux, ctrieGetAux, Nat.testBit_or, Bool.or_eq_true] at hbit ⊢
      rcases hbit with h | h
      · exact .inl h
      · exact .inr ⟨trivial, h⟩
    | node _ _ => right; exact ⟨rfl, hbit⟩
  | succ d ih =>
    intro tr k m idx c hk hidx hbit
    have hk' : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    have hidx' : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    cases tr with
    | empty =>
      simp only [ctrieInsertAux] at hbit
      split_ifs at hbit with hk2
      · simp only [ctrieGetAux] at hbit
        split_ifs at hbit with hi2
        · rcases ih .empty (k / 2) m (idx / 2) c hk' hidx' hbit with h0 | ⟨heq, hm⟩
          · rw [ctrieGetAux_empty] at h0; simp at h0
          · right; exact ⟨by omega, hm⟩
        · simp at hbit
      · simp only [ctrieGetAux] at hbit
        split_ifs at hbit with hi2
        · simp at hbit
        · rcases ih .empty (k / 2) m (idx / 2) c hk' hidx' hbit with h0 | ⟨heq, hm⟩
          · rw [ctrieGetAux_empty] at h0; simp at h0
          · right; exact ⟨by omega, hm⟩
    | leaf old =>
      -- A leaf never appears at depth `d + 1` in trees built from `.empty`,
      -- wait: handle `leaf` cleanly just in case!
      simp only [ctrieInsertAux] at hbit
      split_ifs at hbit with hk2
      · simp only [ctrieGetAux] at hbit
        split_ifs at hbit with hi2
        · rcases ih .empty (k / 2) m (idx / 2) c hk' hidx' hbit with h0 | ⟨heq, hm⟩
          · rw [ctrieGetAux_empty] at h0; simp at h0
          · right; exact ⟨by omega, hm⟩
        · simp at hbit
      · simp only [ctrieGetAux] at hbit
        split_ifs at hbit with hi2
        · simp at hbit
        · rcases ih .empty (k / 2) m (idx / 2) c hk' hidx' hbit with h0 | ⟨heq, hm⟩
          · rw [ctrieGetAux_empty] at h0; simp at h0
          · right; exact ⟨by omega, hm⟩
    | node l r =>
      simp only [ctrieInsertAux] at hbit
      split_ifs at hbit with hk2
      · simp only [ctrieGetAux] at hbit ⊢
        split_ifs at hbit ⊢ with hi2
        · rcases ih l (k / 2) m (idx / 2) c hk' hidx' hbit with hl | ⟨heq, hm⟩
          · exact .inl hl
          · exact .inr ⟨by omega, hm⟩
        · exact .inl hbit
      · simp only [ctrieGetAux] at hbit ⊢
        split_ifs at hbit ⊢ with hi2
        · exact .inl hbit
        · rcases ih r (k / 2) m (idx / 2) c hk' hidx' hbit with hr | ⟨heq, hm⟩
          · exact .inl hr
          · exact .inr ⟨by omega, hm⟩

private lemma testBit_ctrieGet_buildCTrie (entries : List (ℕ × List (ℕ × ℕ)))
    (hlt : ∀ e ∈ entries, e.1 < 512) {c1 c2 : ℕ}
    (hbit : (ctrieGet (buildCTrie entries) c1).testBit c2 = true) :
    ∃ e ∈ entries, e.1 = c1 ∧ ∃ w, (c2, w) ∈ e.2 := by
  unfold ctrieGet at hbit
  split_ifs at hbit with hc1
  · suffices ∀ (tr : CTrie) (es : List (ℕ × List (ℕ × ℕ))),
        (∀ e ∈ es, e.1 < 512) →
        (ctrieGetAux 9 (es.foldl (fun t e => ctrieInsertAux 9 t e.1 (bitMask (e.2.map Prod.fst))) tr) c1).testBit c2 = true →
        (ctrieGetAux 9 tr c1).testBit c2 = true ∨ ∃ e ∈ es, e.1 = c1 ∧ ∃ w, (c2, w) ∈ e.2 by
      rcases this .empty entries hlt hbit with h0 | hex
      · rw [ctrieGetAux_empty] at h0; simp at h0
      · exact hex
    intro tr es
    induction es generalizing tr with
    | nil => intro _ h; exact .inl h
    | cons e es ih =>
      intro hlt' h
      simp only [List.foldl_cons] at h
      rcases ih _ (fun x hx => hlt' x (List.mem_cons_of_mem e hx)) h with hprev | ⟨e', he', hc1', hw'⟩
      · rcases testBit_ctrieInsertAux 9 tr e.1 (bitMask (e.2.map Prod.fst)) c1 c2
            (hlt' e List.mem_cons_self) hc1 hprev with htr | ⟨heq, hbm⟩
        · exact .inl htr
        · right
          rw [testBit_bitMask_iff] at hbm
          obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbm
          dsimp at hfst; subst hfst
          exact ⟨e, List.mem_cons_self, heq.symm, w, hmem⟩
      · exact .inr ⟨e', List.mem_cons_of_mem e he', hc1', hw'⟩
  · simp at hbit


section Soundness

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

private lemma shiftCid_mem_presentChords {k ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : s < ℓ)
    {f : Fin ℓ → V} {cid : ℕ}
    (hcid : cid ∈ presentChords (k := k) (G := G) hℓ f) :
    shiftCid ℓ cid s ∈ presentChords (k := k) (G := G) hℓ (rotCycle hℓ f s) := by
  rw [mem_presentChords_iff] at hcid ⊢
  obtain ⟨hlt, hadj⟩ := hcid
  have hdiv_lt : cid / ℓ < k - 1 := (Nat.div_lt_iff_lt_mul hℓ).mpr hlt
  have hmod_lt : (cid % ℓ + ℓ - s) % ℓ < ℓ := Nat.mod_lt _ hℓ
  have hsh_lt : shiftCid ℓ cid s < (k - 1) * ℓ := by
    unfold shiftCid
    have : (cid / ℓ + 1) * ℓ ≤ (k - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    have : (cid / ℓ) * ℓ + ℓ = (cid / ℓ + 1) * ℓ := by ring
    omega
  refine ⟨hsh_lt, ?_⟩
  have hst : cidStart ℓ (shiftCid ℓ cid s) = (cid % ℓ + ℓ - s) % ℓ := by
    unfold cidStart shiftCid
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
  have hdiv : shiftCid ℓ cid s / ℓ = cid / ℓ := by
    unfold shiftCid
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt hmod_lt, zero_add]
  have h1 : OddMidLocal.shift hℓ ⟨cidStart ℓ (shiftCid ℓ cid s), Nat.mod_lt _ hℓ⟩ s =
      ⟨cidStart ℓ cid, Nat.mod_lt _ hℓ⟩ := by
    apply Fin.ext
    change (cidStart ℓ (shiftCid ℓ cid s) + s) % ℓ = cid % ℓ
    rw [hst, Nat.mod_add_mod, show cid % ℓ + ℓ - s + s = cid % ℓ + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hℓ)]
  have h2 : OddMidLocal.shift hℓ ⟨cidEnd ℓ (shiftCid ℓ cid s), Nat.mod_lt _ hℓ⟩ s =
      ⟨cidEnd ℓ cid, Nat.mod_lt _ hℓ⟩ := by
    apply Fin.ext
    change (cidEnd ℓ (shiftCid ℓ cid s) + s) % ℓ = (cid % ℓ + 2 * (cid / ℓ + 1)) % ℓ
    unfold cidEnd
    rw [show shiftCid ℓ cid s % ℓ = (cid % ℓ + ℓ - s) % ℓ from hst, hdiv]
    rw [Nat.mod_add_mod]
    have hassoc : ((cid % ℓ + ℓ - s) % ℓ + 2 * (cid / ℓ + 1) + s) % ℓ =
        ((cid % ℓ + ℓ - s) + 2 * (cid / ℓ + 1) + s) % ℓ := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hassoc, show (cid % ℓ + ℓ - s) + 2 * (cid / ℓ + 1) + s = (cid % ℓ + 2 * (cid / ℓ + 1)) + ℓ by omega,
        Nat.add_mod_right]
  unfold rotCycle
  rw [h1, h2]
  exact hadj

private lemma shiftCid_anchor_zero {ℓ t a : ℕ} (hℓ : 0 < ℓ) (ha : a < ℓ) :
    shiftCid ℓ (chordId ℓ t a) a = chordId ℓ t 0 := by
  unfold shiftCid chordId
  have hdiv : ((t - 1) * ℓ + a) / ℓ = t - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt ha, zero_add]
  have hmod : ((t - 1) * ℓ + a) % ℓ = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  rw [hdiv, hmod, show a + ℓ - a = ℓ by omega, Nat.mod_self]

private lemma cache_s0_false {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {a c : ℕ} (ha_lt : a < 2 * k + 1 + 2 * m)
    (haP : chordId (2 * k + 1 + 2 * m) t a ∈ presentChords (k := k) (G := G) (by omega) f)
    (hcP : c ∈ presentChords (k := k) (G := G) (by omega) f)
    (hbit : (bitMask (s0Wits.map Prod.fst)).testBit (shiftCid (2 * k + 1 + 2 * m) c a) = true) :
    False := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓ : 0 < ℓ := by omega
  simp only [checkCache, Bool.and_eq_true, List.all_eq_true] at hcache
  rw [testBit_bitMask_iff] at hbit
  obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
  dsimp at hfst
  have hw := hcache.1 (c', w) hmem
  let f' := rotCycle hℓ f a
  have hc0' : chordId ℓ t 0 ∈ presentChords (k := k) (G := G) hℓ f' := by
    rw [← shiftCid_anchor_zero hℓ ha_lt]
    exact shiftCid_mem_presentChords hℓ ha_lt haP
  have hc' : c' ∈ presentChords (k := k) (G := G) hℓ f' := by
    rw [hfst]
    exact shiftCid_mem_presentChords hℓ ha_lt hcP
  refine checkChordWit_false hk hm (rotCycle_inj hℓ hf_inj a) (fun i => hf_mem _)
    (rotCycle_adj hℓ hf_adj a) hno ?_ w hw
  intro cid hcid
  rcases List.mem_cons.mp hcid with rfl | hcid'
  · exact hc0'
  · rcases List.mem_cons.mp hcid' with rfl | hnil
    · exact hc'
    · simp at hnil

private lemma cache_f0_false {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {a c1 c2 : ℕ} (ha_lt : a < 2 * k + 1 + 2 * m)
    (haP : chordId (2 * k + 1 + 2 * m) t a ∈ presentChords (k := k) (G := G) (by omega) f)
    (hc1P : c1 ∈ presentChords (k := k) (G := G) (by omega) f)
    (hc2P : c2 ∈ presentChords (k := k) (G := G) (by omega) f)
    (hbit : (ctrieGet (buildCTrie f0Entries) (shiftCid (2 * k + 1 + 2 * m) c1 a)).testBit
      (shiftCid (2 * k + 1 + 2 * m) c2 a) = true) :
    False := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓ : 0 < ℓ := by omega
  simp only [checkCache, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcache
  have hlt512 : ∀ e ∈ f0Entries, e.1 < 512 := fun e he => (hcache.2 e he).1
  obtain ⟨e, he_mem, he_eq, w, hw_mem⟩ := testBit_ctrieGet_buildCTrie f0Entries hlt512 hbit
  have hw := (hcache.2 e he_mem).2 _ hw_mem
  let f' := rotCycle hℓ f a
  have hc0' : chordId ℓ t 0 ∈ presentChords (k := k) (G := G) hℓ f' := by
    rw [← shiftCid_anchor_zero hℓ ha_lt]
    exact shiftCid_mem_presentChords hℓ ha_lt haP
  have hc1' : e.1 ∈ presentChords (k := k) (G := G) hℓ f' := by
    rw [he_eq]; exact shiftCid_mem_presentChords hℓ ha_lt hc1P
  have hc2' : shiftCid ℓ c2 a ∈ presentChords (k := k) (G := G) hℓ f' :=
    shiftCid_mem_presentChords hℓ ha_lt hc2P
  refine checkChordWit_false hk hm (rotCycle_inj hℓ hf_inj a) (fun i => hf_mem _)
    (rotCycle_adj hℓ hf_adj a) hno ?_ w hw
  intro cid hcid
  rcases List.mem_cons.mp hcid with rfl | h1
  · exact hc0'
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hc1'
    · rcases List.mem_cons.mp h2 with rfl | hnil
      · exact hc2'
      · simp at hnil

private lemma isAutoBlocked_false {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {anchors active : List ℕ}
    (hanc : ∀ a ∈ anchors, a < 2 * k + 1 + 2 * m ∧
      chordId (2 * k + 1 + 2 * m) t a ∈ presentChords (k := k) (G := G) (by omega) f)
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    {c : ℕ} (hcP : c ∈ presentChords (k := k) (G := G) (by omega) f)
    (hblk : isAutoBlocked (2 * k + 1 + 2 * m) (bitMask (s0Wits.map Prod.fst))
      (buildCTrie f0Entries) anchors active c = true) :
    False := by
  unfold isAutoBlocked at hblk
  obtain ⟨a, ha_mem, hor⟩ := List.any_eq_true.mp hblk
  obtain ⟨ha_lt, haP⟩ := hanc a ha_mem
  rcases Bool.or_eq_true _ _ |>.mp hor with hs0 | hf0
  · exact cache_s0_false hk hm hf_inj hf_mem hf_adj hno hcache ha_lt haP hcP hs0
  · obtain ⟨c1, hc1_mem, hbit⟩ := List.any_eq_true.mp hf0
    exact cache_f0_false hk hm hf_inj hf_mem hf_adj hno hcache ha_lt haP (hact c1 hc1_mem) hcP hbit

private lemma testBit_fastGroupsMask_iff (gs : List FastGroup) (c : ℕ) :
    (fastGroupsMask gs).testBit c = true ↔ ∃ g ∈ gs, c ∈ fastGroupMembers g := by
  induction gs with
  | nil => simp [fastGroupsMask]
  | cons g gs ih =>
    rw [fastGroupsMask, Nat.testBit_or, Bool.or_eq_true, testBit_bitMask_iff, ih]
    constructor
    · rintro (h | ⟨g', hg', hc⟩)
      · exact ⟨g, List.mem_cons_self, h⟩
      · exact ⟨g', List.mem_cons_of_mem g hg', hc⟩
    · rintro ⟨g', hg', hc⟩
      rcases List.mem_cons.mp hg' with rfl | hg''
      · exact .inl hc
      · exact .inr ⟨g', hg'', hc⟩

private lemma checkFastGroup_card_le_one {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {anchors active : List ℕ}
    (hanc : ∀ a ∈ anchors, a < 2 * k + 1 + 2 * m ∧
      chordId (2 * k + 1 + 2 * m) t a ∈ presentChords (k := k) (G := G) (by omega) f)
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    (g : FastGroup)
    (hok : checkFastGroup k (2 * k + 1 + 2 * m) (buildCTrie f0Entries) anchors active g = true) :
    ∀ x ∈ fastGroupMembers g, ∀ y ∈ fastGroupMembers g, x ≠ y →
      ¬ (x ∈ presentChords (k := k) (G := G) (by omega) f ∧
         y ∈ presentChords (k := k) (G := G) (by omega) f) := by
  let ℓ := 2 * k + 1 + 2 * m
  let P := presentChords (k := k) (G := G) (by omega : 0 < ℓ) f
  cases g with
  | singleAnchor a cs =>
    simp only [checkFastGroup, Bool.and_eq_true] at hok
    obtain ⟨ha_mem, hcs⟩ := hok
    obtain ⟨ha_lt, haP⟩ := hanc a (List.mem_of_elem_eq_true ha_mem)
    have aux : ∀ (prev prevSh : List ℕ) (rest : List ℕ),
        (∀ p ∈ prev, shiftCid ℓ p a ∈ prevSh) →
        (∀ x ∈ prev, ∀ y ∈ prev, x ≠ y → ¬ (x ∈ P ∧ y ∈ P)) →
        checkSingleAnchorAux ℓ (buildCTrie f0Entries) a prevSh rest = true →
        ∀ x ∈ prev ++ rest, ∀ y ∈ prev ++ rest, x ≠ y → ¬ (x ∈ P ∧ y ∈ P) := by
      intro prev prevSh rest
      induction rest generalizing prev prevSh with
      | nil => intro _ hprev _ x hx y hy hne; simpa using hprev x (by simpa using hx) y (by simpa using hy) hne
      | cons c rest ih =>
        intro hsh hprev hchk
        simp only [checkSingleAnchorAux, Bool.and_eq_true, List.all_eq_true] at hchk
        have hprev' : ∀ x ∈ prev ++ [c], ∀ y ∈ prev ++ [c], x ≠ y → ¬ (x ∈ P ∧ y ∈ P) := by
          intro x hx y hy hne ⟨hxP, hyP⟩
          simp only [List.mem_append, List.mem_singleton] at hx hy
          rcases hx with hx' | rfl <;> rcases hy with hy' | rfl
          · exact hprev x hx' y hy' hne ⟨hxP, hyP⟩
          · exact cache_f0_false hk hm hf_inj hf_mem hf_adj hno hcache ha_lt haP hxP hyP
              (hchk.1 (shiftCid ℓ x a) (hsh x hx'))
          · exact cache_f0_false hk hm hf_inj hf_mem hf_adj hno hcache ha_lt haP hyP hxP
              (hchk.1 (shiftCid ℓ y a) (hsh y hy'))
          · exact hne rfl
        have hres := ih (prev ++ [c]) (shiftCid ℓ c a :: prevSh)
          (fun p hp => by
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp' | rfl
            · exact List.mem_cons_of_mem _ (hsh p hp')
            · exact List.mem_cons_self)
          hprev' hchk.2
        simpa [List.append_assoc] using hres
    simpa [fastGroupMembers] using aux [] [] cs (by simp) (by simp) hcs
  | general entries =>
    have aux : ∀ (prev : List ℕ) (rest : List (ℕ × List PairProof)),
        (∀ x ∈ prev, ∀ y ∈ prev, x ≠ y → ¬ (x ∈ P ∧ y ∈ P)) →
        checkGeneralGroupAux k ℓ (buildCTrie f0Entries) anchors active prev rest = true →
        ∀ x ∈ prev ++ rest.map Prod.fst, ∀ y ∈ prev ++ rest.map Prod.fst, x ≠ y → ¬ (x ∈ P ∧ y ∈ P) := by
      intro prev rest
      induction rest generalizing prev with
      | nil => intro hprev _ x hx y hy hne; simpa using hprev x (by simpa using hx) y (by simpa using hy) hne
      | cons hd rest ih =>
        obtain ⟨c, pfs⟩ := hd
        intro hprev hchk
        simp only [checkGeneralGroupAux, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
        obtain ⟨⟨hlen, hzip⟩, hrest⟩ := hchk
        have hpair_false : ∀ p ∈ prev, p ∈ P → c ∈ P → False := by
          intro p hp hpP hcP
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have hip : i < pfs.length := by omega
          have hmem_z : (match pfs[i] with
              | .f0 a => anchors.contains a && (ctrieGet (buildCTrie f0Entries) (shiftCid ℓ prev[i] a)).testBit (shiftCid ℓ c a)
              | .wit w => checkChordWit k ℓ (c :: prev[i] :: active) w) ∈
              List.zipWith (fun p pf => match pf with
                | .f0 a => anchors.contains a && (ctrieGet (buildCTrie f0Entries) (shiftCid ℓ p a)).testBit (shiftCid ℓ c a)
                | .wit w => checkChordWit k ℓ (c :: p :: active) w) prev pfs := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [hi, hip], by simp [List.getElem_zipWith]⟩
          have htrue := hzip _ hmem_z
          cases hpf : pfs[i] with
          | f0 a =>
            rw [hpf] at htrue
            simp only [id_eq, Bool.and_eq_true] at htrue
            obtain ⟨ha_lt, haP⟩ := hanc a (List.mem_of_elem_eq_true htrue.1)
            exact cache_f0_false hk hm hf_inj hf_mem hf_adj hno hcache ha_lt haP hpP hcP htrue.2
          | wit w =>
            rw [hpf] at htrue
            refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ w htrue
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hcP
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · exact hpP
              · exact hact z hz2
        have hprev' : ∀ x ∈ prev ++ [c], ∀ y ∈ prev ++ [c], x ≠ y → ¬ (x ∈ P ∧ y ∈ P) := by
          intro x hx y hy hne ⟨hxP, hyP⟩
          simp only [List.mem_append, List.mem_singleton] at hx hy
          rcases hx with hx' | rfl <;> rcases hy with hy' | rfl
          · exact hprev x hx' y hy' hne ⟨hxP, hyP⟩
          · exact hpair_false x hx' hxP hyP
          · exact hpair_false y hy' hyP hxP
          · exact hne rfl
        have hres := ih (prev ++ [c]) hprev' hrest
        simpa [List.append_assoc] using hres
    simpa [fastGroupMembers] using aux [] entries (by simp) hok

private lemma testBit_bitDiff (a b i : ℕ) :
    (OddMidCond7.bitDiff a b).testBit i = (a.testBit i && !b.testBit i) :=
  OddMidAttachV3.testBit_bitDiff a b i

private lemma testBit_rowPrefix {ℓ a : ℕ} (ha : a < ℓ) (rows c : ℕ) (hc : c < rows * ℓ) :
    (rowPrefix ℓ a rows).testBit c = decide (c % ℓ < a) := by
  induction rows generalizing c with
  | zero => simp at hc
  | succ n ih =>
    rw [rowPrefix, Nat.testBit_or, testBit_fullMask_iff, Nat.testBit_shiftLeft]
    by_cases h : c < ℓ
    · rw [decide_eq_false (show ¬c ≥ ℓ by omega), Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt h]
    · rw [decide_eq_false (show ¬c < a by omega), Bool.false_or, decide_eq_true (show c ≥ ℓ by omega),
          Bool.true_and, ih (c - ℓ) (by rw [Nat.succ_mul] at hc; omega),
          ← Nat.mod_eq_sub_mod (by omega : ℓ ≤ c)]

private lemma testBit_rotateRows {ℓ rows a c : ℕ} (mask : ℕ) (ha : a < ℓ) (hc : c < rows * ℓ) :
    (rotateRows ℓ rows a mask).testBit c = mask.testBit (shiftCid ℓ c a) := by
  have hdiv : c / ℓ * ℓ + c % ℓ = c := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod := Nat.mod_lt c (by omega : 0 < ℓ)
  simp only [rotateRows, Nat.testBit_or, testBit_bitDiff, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_rowPrefix ha rows c hc, shiftCid]
  by_cases h : c % ℓ < a
  · rw [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
        Nat.mod_eq_of_lt (by omega : c % ℓ + ℓ - a < ℓ)]
    congr 1; omega
  · rw [decide_eq_false h, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
        decide_eq_true (show c ≥ a by omega), Bool.true_and,
        show c % ℓ + ℓ - a = c % ℓ - a + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : c % ℓ - a < ℓ)]
    congr 1; omega


private lemma rowMask_hit {ℓ s0 a c : ℕ} {tr : CTrie} {active : List ℕ}
    (h : (rowMask ℓ s0 tr a active).testBit c = true) :
    s0.testBit c = true ∨ ∃ d ∈ active, (ctrieGet tr (shiftCid ℓ d a)).testBit c = true := by
  induction active with
  | nil => exact .inl h
  | cons d ds ih =>
    rw [rowMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hd | hs
    · exact .inr ⟨d, List.mem_cons_self, hd⟩
    rcases ih hs with h0 | ⟨x,hx,hb⟩
    · exact .inl h0
    · exact .inr ⟨x,List.mem_cons_of_mem _ hx,hb⟩

private lemma excluded_hit {ℓ rows s0 c : ℕ} {tr : CTrie} {active anchors : List ℕ}
    (ha : ∀ a ∈ anchors, a < ℓ) (hc : c < rows * ℓ)
    (h : (excluded ℓ rows s0 tr active anchors).testBit c = true) :
    isAutoBlocked ℓ s0 tr anchors active c = true := by
  induction anchors with
  | nil => simp [excluded] at h
  | cons a rest ih =>
    rw [excluded, Nat.testBit_or, Bool.or_eq_true,
      testBit_rotateRows _ (ha _ List.mem_cons_self) hc] at h
    unfold isAutoBlocked
    rw [List.any_cons, Bool.or_eq_true]
    rcases h with hit | hit
    · left
      rw [Bool.or_eq_true, List.any_eq_true]
      exact rowMask_hit hit
    · exact .inr (ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hit)

private lemma checkExt_sound {k m H t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {anchors : List ℕ}
    (hanc : ∀ a ∈ anchors, a < 2 * k + 1 + 2 * m ∧
      chordId (2 * k + 1 + 2 * m) t a ∈ presentChords (k := k) (G := G) (by omega) f)
    {tr : FastExtTree} {active : List ℕ} {seen : ℕ}
    (hact : ∀ cid ∈ active, cid ∈ presentChords (k := k) (G := G) (by omega) f)
    (hcov : ∀ cid ∈ presentChords (k := k) (G := G) (by omega) f,
      seen.testBit cid = true → cid ∈ active)
    (hok : checkExt k (2 * k + 1 + 2 * m) H (buildCTrie f0Entries) anchors active seen tr = true) :
    (presentChords (k := k) (G := G) (by omega) f).card ≤ H := by
  let ℓ := 2 * k + 1 + 2 * m
  let P := presentChords (k := k) (G := G) (by omega : 0 < ℓ) f
  induction tr generalizing seen with
  | autoFilter | branch => simp [checkExt] at hok
  | filter blocked _ rest ih =>
    simp only [checkExt, Bool.and_eq_true, List.all_eq_true] at hok
    refine ih ?_ hok.2
    intro cid hcid hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hs | hbit
    · exact hcov _ hcid hs
    exfalso
    rw [testBit_bitMask_iff] at hbit
    obtain ⟨⟨c', w⟩, hmem, hfst⟩ := List.mem_map.mp hbit
    dsimp at hfst; subst hfst
    refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ w (hok.1 (c', w) hmem)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hcid
    · exact hact x hx'
  | colorLeaf groups =>
    simp only [checkExt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hH, hgs⟩, hmask_eq⟩ := hok
    have hmask : ∀ c ∈ P, c ∉ active → (fastGroupsMask groups).testBit c = true := by
      intro c hc hna
      have hlt := ((mem_presentChords_iff (by omega : 0 < ℓ) f c).mp hc).1
      have h2 := congrArg (fun x : ℕ => x.testBit c) hmask_eq
      rw [Nat.testBit_and, testBit_fullMask_iff, decide_eq_true hlt, Bool.and_true,
        Nat.testBit_or, Bool.or_eq_true] at h2
      exact h2.resolve_left (fun hs => hna (hcov c hc hs))
    let P_rem := P \ active.toFinset
    have hP_card : P.card ≤ active.length + P_rem.card := by
      have hsub : P ⊆ active.toFinset ∪ P_rem := by
        intro x hx; by_cases ha : x ∈ active.toFinset
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
      calc P.card ≤ (active.toFinset ∪ P_rem).card := Finset.card_le_card hsub
        _ ≤ active.toFinset.card + P_rem.card := Finset.card_union_le _ _
        _ ≤ active.length + P_rem.card := Nat.add_le_add_right (List.toFinset_card_le active) _
    have hPrem_le : P_rem.card ≤ groups.length := by
      have hcov_g : P_rem ⊆ (Finset.range groups.length).biUnion fun idx =>
          if h : idx < groups.length then P ∩ (fastGroupMembers groups[idx]).toFinset else ∅ := by
        intro c hc
        have hcP := (Finset.mem_sdiff.mp hc).1
        have hcNA : c ∉ active := fun h => (Finset.mem_sdiff.mp hc).2 (List.mem_toFinset.mpr h)
        obtain ⟨g, hg, hcg⟩ := (testBit_fastGroupsMask_iff groups c).mp (hmask c hcP hcNA)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx, by
          rw [dif_pos hidx]; exact Finset.mem_inter.mpr ⟨hcP, List.mem_toFinset.mpr hcg⟩⟩
      calc P_rem.card
          ≤ ((Finset.range groups.length).biUnion fun idx =>
              if h : idx < groups.length then P ∩ (fastGroupMembers groups[idx]).toFinset else ∅).card :=
            Finset.card_le_card hcov_g
        _ ≤ ∑ idx ∈ Finset.range groups.length,
              (if h : idx < groups.length then P ∩ (fastGroupMembers groups[idx]).toFinset else ∅).card :=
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
            exact checkFastGroup_card_le_one hk hm hf_inj hf_mem hf_adj hno hcache hanc hact
              groups[idx] (hgs groups[idx] (List.getElem_mem hi)) x hxG y hyG hne ⟨hxP, hyP⟩
        _ = groups.length := by simp
    change P.card ≤ H; omega

lemma checkTree_sound {k m H q t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ S)
    (hf_adj : ∀ i, G.Adj (f i) (f (OddMidLocal.step i)))
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1))
    {s0Wits : List (ℕ × ℕ)} {f0Entries : List (ℕ × List (ℕ × ℕ))}
    (hcache : checkCache k (2 * k + 1 + 2 * m) t s0Wits f0Entries = true)
    {A : Finset ℕ} (hA_card : A.card = q)
    (hA_sub : ∀ u ∈ A, ∃ hu : u < 2 * k + 1 + 2 * m,
      (⟨u, hu⟩ : Fin (2 * k + 1 + 2 * m)) ∈ chordSet (G := G) (by omega) f (2 * t))
    (hA_canon : ∀ (refl : Bool) (e : ℕ), e < 2 * k + 1 + 2 * m →
      ∀ (L : List ℕ), L.Nodup → L.toFinset = A →
        listLt (dihedralMap (2 * k + 1 + 2 * m) refl e L) (sortNat L) = false)
    {tr : FastAnchorTree} {sel rem : List ℕ}
    (hsel_nd : sel.Nodup) (hrem_nd : rem.Nodup) (hsel_sub : ∀ u ∈ sel, u ∈ A)
    (hcov : ∀ u ∈ A, u ∈ sel ∨ u ∈ rem) (hdisj : ∀ u ∈ sel, u ∉ rem)
    (hok : checkTree k (2 * k + 1 + 2 * m) H q t (bitMask (s0Wits.map Prod.fst))
      (buildCTrie f0Entries) sel rem tr = true) :
    (presentChords (k := k) (G := G) (by omega) f).card ≤ H := by
  let ℓ := 2 * k + 1 + 2 * m
  have hℓpos : 0 < ℓ := by omega
  have hanc_of_sel : ∀ (xs : List ℕ), (∀ u ∈ xs, u ∈ A) →
      ∀ a ∈ xs, a < ℓ ∧ chordId ℓ t a ∈ presentChords (k := k) (G := G) hℓpos f := by
    intro xs hxs a ha
    obtain ⟨hlt, hmem⟩ := hA_sub a (hxs a ha)
    exact ⟨hlt, chordId_mem_presentChords hℓpos f ht1 ht2 (Finset.mem_filter.mp hmem).2⟩
  have hact_of_sel : ∀ (xs : List ℕ), (∀ u ∈ xs, u ∈ A) →
      ∀ cid ∈ xs.map (chordId ℓ t), cid ∈ presentChords (k := k) (G := G) hℓpos f := by
    intro xs hxs cid hcid
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcid
    exact (hanc_of_sel xs hxs u hu).2
  induction tr generalizing sel rem with
  | autoFilter => simp [checkTree] at hok
  | aFilter blocked remLit rest ih =>
    simp only [checkTree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨hblk, heq, hrest⟩ := hok
    rw [← heq] at hrest
    refine ih hsel_nd (hrem_nd.filter _) hsel_sub ?_
      (fun u hu h => hdisj u hu (List.mem_filter.mp h).1) hrest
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
      obtain ⟨_, hch⟩ := hA_sub u' hu
      have hd := hblk (u', w) hmem
      have huP := chordId_mem_presentChords hℓpos f ht1 ht2 (Finset.mem_filter.mp hch).2
      simp only [checkDeletion] at hd
      split at hd
      · simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hd
        obtain ⟨ha,hs | ⟨hb,hb'⟩⟩ := hd
        · have ha' := hanc_of_sel sel hsel_sub _ ha
          exact cache_s0_false hk hm hf_inj hf_mem hf_adj hno hcache ha'.1 ha'.2 huP hs
        · have ha' := hanc_of_sel sel hsel_sub _ ha
          exact cache_f0_false hk hm hf_inj hf_mem hf_adj hno hcache ha'.1 ha'.2
            (hanc_of_sel sel hsel_sub _ hb).2 huP hb'
      · refine checkChordWit_false hk hm hf_inj hf_mem hf_adj hno ?_ w hd
        intro cid hcid
        rcases List.mem_cons.mp hcid with rfl | hcid'
        · exact huP
        · exact hact_of_sel sel hsel_sub cid hcid'
  | nonCanon refl e =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlen, he⟩, hlt⟩ := hok
    have hEq : sel.toFinset = A := Finset.eq_of_subset_of_card_le
      (fun u hu => hsel_sub u (List.mem_toFinset.mp hu))
      (by rw [List.toFinset_card_of_nodup hsel_nd, hlen, hA_card])
    have hfalse := hA_canon refl e he sel hsel_nd hEq
    rw [hfalse] at hlt; simp at hlt
  | exclude actLit ext =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨_, hact_eq⟩, hext⟩ := hok
    rw [← hact_eq] at hext
    refine checkExt_sound hk hm hf_inj hf_mem hf_adj hno hcache
      (hanc_of_sel sel hsel_sub) (hact_of_sel sel hsel_sub) ?_ hext
    intro cid hcid hbit
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_bitMask_iff] at hbit
    rcases hbit with h | hb
    · exact h
    exfalso
    exact isAutoBlocked_false hk hm hf_inj hf_mem hf_adj hno hcache
      (hanc_of_sel sel hsel_sub) (hact_of_sel sel hsel_sub) hcid
      (excluded_hit (fun x hx => (hanc_of_sel sel hsel_sub x hx).1)
        ((mem_presentChords_iff hℓpos f cid).mp hcid).1 hb)
  | split take skip iht ihs =>
    cases rem with
    | nil => simp [checkTree] at hok
    | cons u rem' =>
      simp only [checkTree, Bool.and_eq_true] at hok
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
    simp only [checkTree, decide_eq_true_eq] at hok
    have hsub : A ⊆ sel.toFinset ∪ rem.toFinset := by
      intro u hu
      rcases hcov u hu with hs | hr
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hs)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hr)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := List.toFinset_card_le sel
    have h2 := List.toFinset_card_le rem
    omega

/-- Master soundness theorem for shift-cached `checkAll`! -/
theorem chord_bound {k m H q : ℕ} {omitFour : Bool}
    {certs : List FastClassCert}
    (hk : if omitFour then 4 ≤ k else 3 ≤ k) (hm : 1 ≤ m)
    (hok : checkAll k m H q omitFour certs = true)
    {f : Fin (2 * k + 1 + 2 * m) → V}
    (hf : OddMid.Cyc G S f)
    (hno : ∀ u : ℕ, k ≤ u → u < k + m → ¬ OddMid.HasC G S (2 * u + 1)) :
    OddMid.edges G (OddMid.verts f) ≤ (2 * k + 1 + 2 * m) + H := by
  let ℓ := 2 * k + 1 + 2 * m
  have hk3 : 3 ≤ k := by cases omitFour <;> (simp_all; try omega)
  have hℓpos : 0 < ℓ := by omega
  have hno' : ∀ u : ℕ, k ≤ u → u < k + m → ¬ HasCycleIn G S (2 * u + 1) :=
    fun u hu1 hu2 h => hno u hu1 hu2 (hasCycleIn_iff_hasC.mp h)
  rw [OddMid.verts, ← localEdges_eq_edges]
  by_contra hgt; push Not at hgt
  simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hq, hquota⟩, hlen⟩, hall⟩ := hok
  have hex : ∃ t : ℕ, (if omitFour then 3 else 2) ≤ t ∧ t ≤ k - 1 ∧
      q ≤ (chordSet (G := G) hℓpos f (2 * t)).card := by
    cases omitFour
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk hquota ⊢
      exact chord_quota_pigeonhole hk hm hq hf.inj hf.mem hf.adj hno' hgt (by simpa using hquota)
    · simp only [↓reduceIte] at hk hquota ⊢
      exact chord_quota_pigeonhole_omit4 hk hm hq hf.inj hf.mem hf.adj hno' hgt (by simpa using hquota)
  obtain ⟨t, htMin, htMax, hq_card⟩ := hex
  let tMin := if omitFour then 3 else 2
  have htMin_le : tMin ≤ t := htMin
  have h2t_lt : 2 * t < ℓ := by omega
  obtain ⟨f', A, hf'_inj, hf'_mem, hf'_adj, hf'_img, hA_card, h0A, hA_sub, hA_canon⟩ :=
    OddMidChord.dihedral_min_anchor hℓpos h2t_lt hq hf.inj hf.mem hf.adj hq_card
  have hidx_lt : t - tMin < certs.length := by
    have : certs.length = k - tMin := hlen; omega
  have hmem_zip : checkClass k ℓ H q (tMin + (t - tMin)) certs[t - tMin] ∈
      List.zipWith (fun idx cert => checkClass k ℓ H q (tMin + idx) cert)
        (List.range certs.length) certs := by
    rw [List.mem_iff_getElem]
    exact ⟨t - tMin, by simp [hidx_lt], by simp [List.getElem_zipWith]⟩
  have hclass_ok : checkClass k ℓ H q t certs[t - tMin] = true := by
    have h := hall _ hmem_zip
    rwa [show tMin + (t - tMin) = t by omega] at h
  simp only [checkClass, Bool.and_eq_true] at hclass_ok
  have hrem_nd : ((List.range (ℓ - 1)).map (· + 1)).Nodup :=
    (List.nodup_range).map (fun _ _ h => by omega)
  have ht1 : 1 ≤ t := by
    have : 2 ≤ tMin := by dsimp [tMin]; split_ifs <;> omega
    omega
  have hpres_le := checkTree_sound (by omega : 2 ≤ k) hm ht1 htMax
    hf'_inj hf'_mem hf'_adj hno' hclass_ok.1 hA_card hA_sub hA_canon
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
    hclass_ok.2
  have hcard_eq := presentChords_card (by omega : 2 ≤ k) hm hf'_inj hf'_mem hf'_adj hno'
  rw [hf'_img] at hcard_eq
  omega

end Soundness
end OddMidChordV2
