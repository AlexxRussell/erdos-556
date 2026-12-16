import EvenLong
import EvenRateDefs

/-! Integer replay for the detailed short-cycle obstruction. An inequality
rejects only the current threshold. There is no monotonicity assumption on
the sequence of choices between long and short arguments. -/

namespace Even556.Small
set_option maxHeartbeats 1600000

def rateFails (L u D M F a b loss : ℕ) : Bool :=
  let d := D-a
  let budget := u*L-a*d
  let T := M+loss
  let B := F+a+(u-1)
  let den := b*(D-b)
  let c := packThreshold L-1
  let p := (u-d)/(D-b)
  decide (B+(u-1)*(b-1) < T) || decide (B*den+budget*(b-1) < T*den) ||
    (decide (c < b) && decide ((B+p*(b-1))*(c*(D-c))+budget*(c-1) <
      T*(c*(D-c))+p*den*(c-1)))

theorem rateFails_sound {L u D M F a b loss : ℕ} (h : rateOK L u D M F a b loss)
    (fail : rateFails L u D M F a b loss = true) : False := by
  simp only [rateFails,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at fail
  unfold rateOK at h
  rcases fail with (f|f)|⟨g,f⟩
  · exact f.not_ge h.1
  · exact f.not_ge h.2.1
  · exact f.not_ge (h.2.2 g)

def loss (L a b i : ℕ) : ℕ :=
  let j := i - (if a ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)
  j * (L-1-i) - pairs j

def detailed (L u D M F : ℕ) : Bool :=
  decide (F+L+(u-1) < M) &&
    every (fun x =>
      let a := x+2
      decide (u ≤ D-a) || decide (u*L < a*(D-a)) ||
        every (fun y =>
          let b := y+2
          every (fun z => rateFails L u D M F a b (loss L a b (z+2))) (L/2-1))
          (min a (min (L/2) (L+1-a)) - 1)) (L-1)

theorem detailed_sound {L u D M F : ℕ} (ok : detailed L u D M F = true)
    (h : rateResult L u D M F) : False := by
  rw [detailed,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases h with h|⟨a,b,ha,la,hb,lb,hu,hcost,i,hi,li,pass⟩
  · exact ok.1.not_ge h
  have x := every_at ok.2 (show a-2 < L-1 by omega)
  simp only [Nat.sub_add_cancel ha,Bool.or_eq_true,decide_eq_true_eq] at x
  rcases x with (x|x)|x
  · omega
  · omega
  have y := every_at x (show b-2 < min a (min (L/2) (L+1-a))-1 by omega)
  have z := every_at y (show i-2 < L/2-1 by omega)
  rw [Nat.sub_add_cancel hb,Nat.sub_add_cancel hi] at z
  simp only [loss,pairs_eq] at z
  exact rateFails_sound pass z

def marks (k L : ℕ) := (2*k-2)/L + 1

def shortTest (k : ℕ) (v : ℕ → ℕ) (n M D : ℕ) : Bool :=
  every (fun j =>
    let L := 2*j
    let s := marks k L
    decide (L < 4) || decide (n+(s-1)*L-1 < s*D) ||
      decide (L*2*M*n+(L/2)*(n-1)*n*n < 4*M*M) ||
      detailed L (n-L) D M (v (n-L) + pairs L)) k

/-- Arithmetic form of the three consequences of a largest short cycle. -/
def ShortEvidence (k : ℕ) (v : ℕ → ℕ) (n M D : ℕ) : Prop :=
  ∃ L, 4 ≤ L ∧ Even L ∧ L ≤ 2*k-2 ∧
    marks k L * D ≤ n+(marks k L-1)*L-1 ∧
    4*M*M ≤ L*2*M*n + (L/2)*(n-1)*n*n ∧
    rateResult L (n-L) D M (v (n-L) + L.choose 2)

theorem shortTest_excludes {k n M D : ℕ} {v : ℕ → ℕ}
    (h : ShortEvidence k v n M D) (ok : shortTest k v n M D = true) : False := by
  obtain ⟨L,lo,⟨j,eq⟩,hi,hm,hs,hr⟩ := h
  have chk := every_at ok (show j < k by omega)
  simp only [show 2*j = L by omega,Bool.or_eq_true,decide_eq_true_eq,pairs_eq] at chk
  rcases chk with ((f|f)|f)|f
  · omega
  · exact f.not_ge hm
  · exact f.not_ge hs
  · exact detailed_sound f hr

#print axioms rateFails_sound
#print axioms detailed_sound
#print axioms shortTest_excludes
end Even556.Small
