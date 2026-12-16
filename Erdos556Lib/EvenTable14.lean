module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v14 := entry 6826150714841663675288291390117837784250343398222838516672296392965170802789182037969073016841535178600125459228730186628311127817461782722085947850410870957246826037442278833111380492265717598622211466395503809492551517432764081311533246818698045276879026424641680300267360262844697858358737332894455031227621595199636180989267050619603286361393519909210609603590132858716997274042780982430363453239696370995399087782056196833280

set_option Elab.async false
private def p := line 14 v14 (eitherTest (shortTest 14 v14) (longTest 14 v14 emptyRows))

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
private theorem through96 : every p 96 = true :=
  extend (size := 8) through88 (by decide +kernel)
private theorem through104 : every p 104 = true :=
  extend (size := 8) through96 (by decide +kernel)
private theorem through110 : every p 110 = true :=
  extend (size := 6) through104 (by decide +kernel)
theorem check14 : valid 14 v14 (eitherTest (shortTest 14 v14) (longTest 14 v14 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through110, by decide +kernel⟩
theorem end14 : v14 109 = 1882 := by decide +kernel
end Even556.Small
