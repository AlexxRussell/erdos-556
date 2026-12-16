module

public import Erdos556Lib.EvenNumeric

@[expose] public section

namespace Even556.Small
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def v11 := entry 508608100055552705655263508266356201834035715067547973083266962303976360905876893783977148644610677292781409921303338692953654028635558923861315198392047580681015171669535010461038796418500937180154240372159362828187273955600109742548632464395352821579261482176231361965252234952559108111560554880129969336498410426977178776384009404416

set_option Elab.async false
private def p := line 11 v11 (eitherTest (shortTest 11 v11) (longTest 11 v11 emptyRows))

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
private theorem through86 : every p 86 = true :=
  extend (size := 6) through80 (by decide +kernel)
theorem check11 : valid 11 v11 (eitherTest (shortTest 11 v11) (longTest 11 v11 emptyRows)) = true := by
  rw [valid,Bool.and_eq_true]
  exact ⟨through86, by decide +kernel⟩
theorem end11 : v11 85 = 1170 := by decide +kernel
end Even556.Small
