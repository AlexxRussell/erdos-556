module

public import Erdos556Lib.EvenBase

@[expose] public section

/-! Arithmetic interface for the two largest exterior masks in Lemmas 9 and 10. -/
namespace Even556

def packThreshold (L : ℕ) : ℕ :=
  if L = 8 then 4 else if L = 10 then 5 else if L = 12 then 5 else
  if L = 14 then 6 else L + 1

def lossAt (L a b i : ℕ) : ℕ :=
  let j := i - (if a ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)
  j * (L - 1 - i) - j.choose 2

/-- Necessary inequalities on the trial edge count. The packing test moves all
subtracted costs to the left, so even a negative residual budget is exact. -/
def rateOK (L u D M F a b loss : ℕ) : Prop :=
  let d := D - a
  let P := u * L - a * d
  let T := M + loss
  let B := F + a + (u - 1)
  let den := b * (D - b)
  T ≤ B + (u - 1) * (b - 1) ∧ T * den ≤ B * den + P * (b - 1) ∧
    (let c := packThreshold L - 1
     let p := (u - d) / (D - b)
     c < b → T * (c * (D - c)) + p * den * (c - 1) ≤
       (B + p * (b - 1)) * (c * (D - c)) + P * (c - 1))

/-- Here `F` includes the exterior edge allowance and every pair on the cycle. -/
def rateResult (L u D M F : ℕ) : Prop :=
  M ≤ F + L + (u - 1) ∨
    ∃ a b : ℕ, 2 ≤ a ∧ a ≤ L ∧ 2 ≤ b ∧ b ≤ min a (min (L / 2) (L + 1 - a)) ∧
      D - a < u ∧ a * (D - a) ≤ u * L ∧
      ∃ i : ℕ, 2 ≤ i ∧ i ≤ L / 2 ∧ rateOK L u D M F a b (lossAt L a b i)

end Even556
