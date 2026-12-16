module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v15 := entry 158460685669137340304305275247480959071728549137800390025885529194372999424187435885200575291463933236896327511952972202009988472164154747745597777662871762623552718692743320055779311755956995827329264272766198853648940382383217047445717732516597333399778112266483350545037406285199004161265818976001394787065105629878532714694385666476193882081884438697461257501907381918288282395439238575567197456686148176359519243832449127664071130657290341982945717574959104

set_option Elab.async false
private def p := line 15 v15 (eitherTest (shortTest 15 v15) (longTest 15 v15 emptyRows))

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
private theorem through112 : every p 112 = true :=
  extend (size := 8) through104 (by decide +kernel)
private theorem through118 : every p 118 = true :=
  extend (size := 6) through112 (by decide +kernel)
theorem check15 : valid 15 v15 (eitherTest (shortTest 15 v15) (longTest 15 v15 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through118, by decide +kernel⟩
theorem end15 : v15 117 = 2154 := by decide +kernel
end Even556.Small
