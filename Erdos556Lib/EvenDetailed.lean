module

public import Erdos556Lib.EvenMarksInput
public import Erdos556Lib.EvenRate
public import Erdos556Lib.EvenRatePath
public import Erdos556Lib.EvenRateSquare
public import Erdos556Lib.EvenRateLoss
public import Erdos556Lib.EvenPackExtension

@[expose] public section

open SimpleGraph Finset
namespace Even556.Small
set_option maxHeartbeats 1400000

/-- The exterior budget is used once, after proving all local obstructions. -/
theorem detailed_trial {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k M D : ℕ} {v : ℕ → ℕ} (inp : ShortInputs) (hk : 7 ≤ k)
    (tr : Trial G S k v M D) (hg : gate k S.card M D = true) :
    ShortEvidence k v S.card M D := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at hg
  have sz := tr.size
  have high : (2*k-2)*S.card < 2*edges G S := by
    rw [show 2*k-2 = 2*(k-1) by omega, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left tr.excess (by decide)
  obtain ⟨l,hp,sub,len⟩ := rate_long_path G S _ high
  have plen : 2*k-1 ≤ l.length := by omega
  obtain ⟨L,lo,ev,_,hi,⟨f,c⟩,mx⟩ :=
    inp.cycle G S k D hk tr.degree hg.1 tr.no l hp sub plen
  have no := mx (L+2) (ev.add (show Even 2 from ⟨1,rfl⟩)) (by omega) (by omega)
  have le : L*S.card ≤ 2*M := by
    apply (Nat.mul_le_mul_right S.card hi).trans
    rw [show 2*k-2 = 2*(k-1) by omega, mul_assoc]
    exact Nat.mul_le_mul_left 2 hg.2.le
  refine ⟨L,lo,ev,hi,get_marks inp.marked tr l hp sub plen lo ev hi mx,
    rate_square rate_long_path ev lo no tr.large le,?_⟩
  have su : (S \ verts f).card = S.card-L := by rw [card_sdiff_of_subset c.sub,vc c.inj]
  have prev := tr.prev _ sdiff_subset (show (S \ verts f).card < S.card by omega)
  rw [← su]
  exact rate_graph c ev lo (by have := tr.kd; omega) tr.large tr.degree prev
    (inp.heavy c (by omega) ev no tr.degree) (pair_graph_of_no c no)
    (pack_graph_of_no c no) (rate_missing c ev lo no)

theorem hybrid {k : ℕ} {v : ℕ → ℕ} {rows : Catalogue}
    (hk : 7 ≤ k) (step : LongStep) (cap : Caps) (inp : ShortInputs) (cover : Cover k rows)
    (gateOK : gates k v = true)
    (ok : valid k v (eitherTest (shortTest k v) (longTest k v rows)) = true) : Bound k := by
  refine finish (by omega) (add_gate gateOK ok) ?_
  intro V _ G _ S M D tr h
  rw [withGate,Bool.and_eq_true,eitherTest,Bool.or_eq_true] at h
  rcases h with ⟨hg,hs|hl⟩
  · exact shortTest_excludes (detailed_trial inp hk tr hg) hs
  · exact long_sound step cap (by omega) cover tr hl

end Even556.Small
