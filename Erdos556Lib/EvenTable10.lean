module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v10 := entry 20768327526278968774554980201120517732567110529684449404075406755103841531596647623896365104586467686478534425116175443959651819435622212688198727943471073802555200181219989872407252421651585126189817428962229138116936054692803459079799528457141069252556442794661608179045422854490329965674453503446089728

set_option Elab.async false
private def p := line 10 v10 (eitherTest (shortTest 10 v10) (longTest 10 v10 emptyRows))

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
private theorem through78 : every p 78 = true :=
  extend (size := 6) through72 (by decide +kernel)
theorem check10 : valid 10 v10 (eitherTest (shortTest 10 v10) (longTest 10 v10 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through78, by decide +kernel⟩
theorem end10 : v10 77 = 969 := by decide +kernel
end Even556.Small
