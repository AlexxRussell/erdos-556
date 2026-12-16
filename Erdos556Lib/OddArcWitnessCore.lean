module

@[expose] public section

/-! Executable checks for `OddMidWitness`. Graph soundness is proved in `OddArcWitness`. -/

namespace OddMidWitness

/-- One cyclic arc along `C_ℓ` from `u` to `v` (in direction `fwd`), followed by either
a direct chord (`via = none`) or a 2-edge jump through exterior vertex `e` (`via = some e`)
to the start `u'` of the next segment. -/
structure ArcSeg where
  u : Nat
  v : Nat
  fwd : Bool
  via : Option Nat
  deriving DecidableEq, Repr

@[inline] def ArcSeg.arcStart (seg : ArcSeg) : Nat :=
  if seg.fwd then seg.u else seg.v

@[inline] def ArcSeg.arcLen (ℓ : Nat) (seg : ArcSeg) : Nat :=
  if seg.fwd then (seg.v + ℓ - seg.u) % ℓ else (seg.u + ℓ - seg.v) % ℓ

@[inline] def ArcSeg.segLen (ℓ : Nat) (seg : ArcSeg) : Nat :=
  seg.arcLen ℓ + match seg.via with | none => 1 | some _ => 2

@[inline] def intervalsDisjoint (ℓ s₁ L₁ s₂ L₂ : Nat) : Bool :=
  decide (L₁ < (s₂ + ℓ - s₁) % ℓ) && decide (L₂ < (s₁ + ℓ - s₂) % ℓ)

def allPairsCheck {α : Type _} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => p x y) && allPairsCheck p xs

def segsBoundsOk (ℓ s : Nat) (segs : List ArcSeg) : Bool :=
  segs.all fun seg =>
    decide (seg.u < ℓ) && decide (seg.v < ℓ) &&
    match seg.via with
    | none => true
    | some e => decide (e < s)

def segsArcsDisjoint (ℓ : Nat) (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b => intervalsDisjoint ℓ a.arcStart (a.arcLen ℓ) b.arcStart (b.arcLen ℓ)) segs

def segsViasNodup (segs : List ArcSeg) : Bool :=
  allPairsCheck (fun a b =>
    match a.via, b.via with
    | some e₁, some e₂ => decide (e₁ ≠ e₂)
    | _, _ => true) segs

def jumpOk (edgeOk extOk : Nat → Nat → Bool) (seg nextSeg : ArcSeg) : Bool :=
  match seg.via with
  | none => edgeOk seg.v nextSeg.u
  | some e => extOk e seg.v && extOk e nextSeg.u

def allJumpsOkAux (edgeOk extOk : Nat → Nat → Bool) (first : ArcSeg) : List ArcSeg → Bool
  | [] => true
  | [last] => jumpOk edgeOk extOk last first
  | a :: b :: rest => jumpOk edgeOk extOk a b && allJumpsOkAux edgeOk extOk first (b :: rest)

def allJumpsOk (edgeOk extOk : Nat → Nat → Bool) : List ArcSeg → Bool
  | [] => false
  | first :: rest => allJumpsOkAux edgeOk extOk first (first :: rest)

def totalArcLen (ℓ : Nat) (segs : List ArcSeg) : Nat :=
  segs.foldl (fun acc seg => acc + seg.segLen ℓ) 0

/-- Pure-`Bool` kernel verifier for an `ArcSeg` odd-cycle witness. -/
def arcCheck (ℓ s : Nat) (edgeOk extOk : Nat → Nat → Bool) (lo hi : Nat) (segs : List ArcSeg) : Bool :=
  !segs.isEmpty &&
  segsBoundsOk ℓ s segs &&
  segsArcsDisjoint ℓ segs &&
  segsViasNodup segs &&
  allJumpsOk edgeOk extOk segs &&
  let L := totalArcLen ℓ segs
  decide (lo ≤ L) && decide (L ≤ hi) && decide (L % 2 = 1)

end OddMidWitness
