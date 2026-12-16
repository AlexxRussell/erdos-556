module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v16 := entry 3651147678919157613886626532631422910112181029377262837256376328898623102537940821026548484928096056657724503271261994606565344664284313391675922967104253695684094089359725424563874501946692990645941124453370461073076643727943034186559618348939139517002784508987774671346121829419030816888069384650023130719265373574892004042565112988971940981514094508674882093822314248380857723029434415573519631055852146350416176256013268954660725196491309077363897689206961424311337128101097703689343205376

set_option Elab.async false
private def p := line 16 v16 (eitherTest (shortTest 16 v16) (longTest 16 v16 emptyRows))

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
private theorem through120 : every p 120 = true :=
  extend (size := 8) through112 (by decide +kernel)
private theorem through126 : every p 126 = true :=
  extend (size := 6) through120 (by decide +kernel)
theorem check16 : valid 16 v16 (eitherTest (shortTest 16 v16) (longTest 16 v16 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through126, by decide +kernel⟩
theorem end16 : v16 125 = 2447 := by decide +kernel
end Even556.Small
