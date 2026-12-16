module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v12 := entry 12237888093654231692027616640117533324125036361081382121745868026928518307302561385989147239528196849501804774956133392174379346035406092759320913655270095802144884605109472237446942321854244841136908448848570055211283252987058266735858543992292195973172860101394928910405826156591901415355867182537058457750104992619405308411847300389553062946701907122755903237914624

set_option Elab.async false
private def p := line 12 v12 (eitherTest (shortTest 12 v12) (longTest 12 v12 emptyRows))

private lemma extend {n size : ℕ} (old : every p n = true)
    (part : every (fun i => p (n+i)) size = true) : every p (n+size) = true := by
  induction size with
  | zero => exact old
  | succ size ih =>
    rw [every,Bool.and_eq_true] at part
    rw [Nat.add_succ,every,Bool.and_eq_true]
    exact ⟨part.1,ih part.2⟩

private theorem through0 : every p 0 = true := rfl
private theorem through8 : every p 8 = true :=
  extend (size := 8) through0 (by decide +kernel)
private theorem through16 : every p 16 = true :=
  extend (size := 8) through8 (by decide +kernel)
private theorem through24 : every p 24 = true :=
  extend (size := 8) through16 (by decide +kernel)
private theorem through32 : every p 32 = true :=
  extend (size := 8) through24 (by decide +kernel)
private theorem through40 : every p 40 = true :=
  extend (size := 8) through32 (by decide +kernel)
private theorem through48 : every p 48 = true :=
  extend (size := 8) through40 (by decide +kernel)
private theorem through56 : every p 56 = true :=
  extend (size := 8) through48 (by decide +kernel)
private theorem through64 : every p 64 = true :=
  extend (size := 8) through56 (by decide +kernel)
private theorem through72 : every p 72 = true :=
  extend (size := 8) through64 (by decide +kernel)
private theorem through80 : every p 80 = true :=
  extend (size := 8) through72 (by decide +kernel)
private theorem through88 : every p 88 = true :=
  extend (size := 8) through80 (by decide +kernel)
private theorem through94 : every p 94 = true :=
  extend (size := 6) through88 (by decide +kernel)
theorem check12 : valid 12 v12 (eitherTest (shortTest 12 v12) (longTest 12 v12 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through94, by decide +kernel⟩
theorem end12 : v12 93 = 1388 := by decide +kernel
end Even556.Small
