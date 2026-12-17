module

public meta import Lean

public meta section


/-!
Compact syntax for large closed certificate data. Each prefix token applies a
constructor to its children. The elaborator only produces constructor terms
and natural number literals. All certificate checks are separate theorems.
-/

namespace OddMidLiterals
open Lean

private def listTy (a : Expr) := mkApp (mkConst ``List [0]) a
private def pairTy (a b : Expr) := mkApp2 (mkConst ``Prod [0,0]) a b

private def dictionary : Array (Option (Expr × Nat)) := Id.run do
  let n := mkConst ``Nat
  let nn := pairTy n n
  let pf := mkConst `OddMidChordFast.PairProof
  -- A–V encode the list and product types. Keep the original token numbers.
  let mut ops : Array (Option (Expr × Nat)) := #[
    some (mkConst ``Bool.false, 0), some (mkConst ``Bool.true, 0), none, none]
  for (a, b) in [(n,n), (n,nn), (n,listTy nn), (n,listTy pf)] do
    ops := ops.push (some (mkApp2 (mkConst ``Prod.mk [0,0]) a b, 2))
  for a in [n, nn, pairTy n nn, pairTy n (listTy nn), pf,
      pairTy n (listTy pf), mkConst `OddMidChordFast.FastGroup] do
    ops := ops.push (some (mkApp (mkConst ``List.nil [0]) a, 0))
    ops := ops.push (some (mkApp (mkConst ``List.cons [0]) a, 2))
  -- W–c were used for attachment certificates. Chord constructors start at d.
  ops := ops ++ Array.replicate 13 none
  for (ty, ctors) in [
      (`OddMidChordFast.PairProof, [("f0",1),("wit",1)]),
      (`OddMidChordFast.FastGroup, [("singleAnchor",2),("general",1)]),
      (`OddMidChordFast.FastExtTree, [("autoFilter",2),("filter",3),("colorLeaf",1),("branch",4)]),
      (`OddMidChordFast.FastAnchorTree, [("autoFilter",2),("aFilter",3),("nonCanon",2),
        ("exclude",2),("split",2),("impossible",0)])] do
    for (ctor, arity) in ctors do
      ops := ops.push (some (mkConst (ty.str ctor), arity))
  return ops

elab "certData% " s:str : term => do
  let mut stack : List Expr := []
  for token in (s.getString.splitOn " ").reverse do
    if let some n := token.toNat? then
      stack := mkRawNatLit n :: stack
    else
      let [op] := token.toList | throwError "invalid token"
      let some (some (head, arity)) := dictionary[op.toNat - 65]? | throwError "bad constructor"
      let mut e := head
      for _ in [0:arity] do
        let x :: rest := stack | throwError "missing field"
        stack := rest
        e := mkApp e x
      stack := e :: stack
  let [result] := stack | throwError "extra data"
  return result

end OddMidLiterals
