import EvenWitnessRotate

/-! A witness using only some of the attachments of the first vertex applies to
every mask containing those bits. This permits a small list of shared chord
proofs. The degree bound on the unused vertices here comes from maximality. -/

open SimpleGraph Finset
namespace Even556.Witness
set_option maxHeartbeats 1200000

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m k q A B h : ℕ}
  {f : ℕ → V}

theorem Realizes.weaken (r : Realizes G S m [A] f) (hb : B &&& A = B) :
    Realizes G S m [B] f := by
  refine ⟨r.inj,r.mem,?_⟩
  intro i hi j hj h
  have sub (v : ℕ) (hv : B.testBit v = true) : A.testBit v = true := by
    have eq := congrArg (fun n : ℕ => n.testBit v) hb
    simpa [Nat.testBit_and,hv] using eq
  apply r.adj i hi j hj
  simp only [List.length_singleton] at hi hj
  by_cases li : i < m
  · by_cases lj : j < m
    · simpa [fixed,li,lj] using h
    · have eq : j-m = 0 := by omega
      simp only [fixed,if_pos li,if_neg lj,eq,List.getElem?_cons_zero,Option.getD_some] at h ⊢
      exact sub _ h
  · by_cases lj : j < m
    · have eq : i-m = 0 := by omega
      simp only [fixed,if_neg li,if_pos lj,eq,List.getElem?_cons_zero,Option.getD_some] at h ⊢
      exact sub _ h
    · simp [fixed,li,lj] at h

def ChordCap (k m B h : ℕ) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {f : ℕ → V},
    Realizes G S m [B] f → NoShorter G S k m → (chords G f m).card ≤ h

theorem cap_of_check {b : Blocks} {tr : Tree}
    (hc : chordCheck k m [B] h (fun _ => true) b tr = true) : ChordCap k m B h := by
  intro V G _ S f r no
  exact chord_bound r no hc

def supported (choices : List (ℕ × ℕ)) (caps : List (ℕ × ℕ)) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  choices.all fun a =>
    rows.any fun r => r.1 == a.2 && r.2.2 == a.2 &&
      caps.any fun b => (b.1 &&& a.1) == b.1 && b.2 ≤ r.2.1

theorem subset_cover {paths : List Row} {choices caps : List (ℕ × ℕ)}
    {rows : List (ℕ × ℕ × ℕ)} (cover : covers k m q paths choices = true)
    (support : supported choices caps rows = true)
    (proofs : ∀ b ∈ caps, ChordCap k m b.1 b.2) : One k m q rows := by
  apply covers_sound cover
  intro a ha
  obtain ⟨⟨u,h,r⟩,hr,hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp support _ ha)
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨rfl',rfl''⟩,b,hm,he,hle⟩ := hb
  subst u r
  refine ⟨h,a.2,hr,?_⟩
  intro V G _ S f re no
  exact ⟨(proofs _ hm (re.weaken he) no).trans hle, fun _ _ hh => hh⟩

#print axioms Realizes.weaken
#print axioms cap_of_check
#print axioms subset_cover
end Even556.Witness
