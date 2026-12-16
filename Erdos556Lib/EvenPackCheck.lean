module

public import Erdos556Lib.EvenRateDefs

@[expose] public section

/-! A finite test for Lemma 10. First choose the contacts of one vertex,
then discard the positions forbidden by a common exterior neighbour. -/
namespace Even556.Packing

variable {L : ℕ}

def free (A : List (Fin L)) : List (Fin L) :=
  (List.finRange L).filter fun j =>
    A.all fun i => step (step i) != j && step (step j) != i

def starts (A B : List (Fin L)) := A.filter fun i => B.contains (step i)

def distinct (A B : List (Fin L)) := A.any fun i => B.any fun j => i != j

def conflict (A B : List (Fin L)) :=
  distinct (starts A B) (starts A B) || distinct (starts B A) (starts B A) ||
    distinct (starts A A) (starts B B)

def check (L t : ℕ) :=
  (List.sublistsLen t (List.finRange L)).all fun A =>
    let F := free A
    decide (F.length < t) || (List.sublistsLen t F).all (conflict A)

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem check8 : check 8 4 = true := by decide +kernel
theorem check10 : check 10 5 = true := by decide +kernel
theorem check12 : check 12 5 = true := by decide +kernel
theorem check14 : check 14 6 = true := by decide +kernel


end Even556.Packing
