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

private def dictionary : Array (Expr × Nat) := Id.run do
  let n := mkConst ``Nat
  let nn := pairTy n n
  let tr := mkConst `OddMidAttachV3.Trie
  let pf := mkConst `OddMidChordFast.PairProof
  let mut ops := #[
    (mkConst ``Bool.false, 0), (mkConst ``Bool.true, 0),
    (mkApp (mkConst ``Option.none [0]) tr, 0),
    (mkApp (mkConst ``Option.some [0]) tr, 1)]
  for (a, b) in [(n,n), (n,nn), (n,listTy nn), (n,listTy pf)] do
    ops := ops.push (mkApp2 (mkConst ``Prod.mk [0,0]) a b, 2)
  for a in [n, nn, pairTy n nn, pairTy n (listTy nn), pf,
      pairTy n (listTy pf), mkConst `OddMidChordFast.FastGroup] do
    ops := ops.push (mkApp (mkConst ``List.nil [0]) a, 0)
    ops := ops.push (mkApp (mkConst ``List.cons [0]) a, 2)
  for (ty, ctors) in [
      (`OddMidAttachV3.Trie, [("leaf",1),("node",2)]),
      (`OddMidAttachV3.MaskCapCert, [("triv",0),("cover",1),("split",3)]),
      (`OddMidAttachV3.AttachNode, [("leafUnw",4),("leafWt",10),("branch",3)]),
      (`OddMidAttachV3.AttachEnum, [("done",2),("skipNonCanon",2),("skipTie",0),
        ("pin",1),("split",3)]),
      (`OddMidChordFast.PairProof, [("f0",1),("wit",1)]),
      (`OddMidChordFast.FastGroup, [("singleAnchor",2),("general",1)]),
      (`OddMidChordFast.FastExtTree, [("autoFilter",2),("filter",3),("colorLeaf",1),("branch",4)]),
      (`OddMidChordFast.FastAnchorTree, [("autoFilter",2),("aFilter",3),("nonCanon",2),
        ("exclude",2),("split",2),("impossible",0)]),
      (`OddMidChordFast.CTrie, [("empty",0),("leaf",1),("node",2)])] do
    for (ctor, arity) in ctors do
      ops := ops.push (mkConst (ty.str ctor), arity)
  let mut zero := mkApp (mkConst `OddMidAttachV3.Trie.leaf) (mkRawNatLit 0)
  for _ in [0:6] do
    zero := mkApp2 (mkConst `OddMidAttachV3.Trie.node) zero zero
    ops := ops.push (zero, 0)
  return ops

elab "certData% " s:str : term => do
  let mut stack : List Expr := []
  for token in (s.getString.splitOn " ").reverse do
    if let some n := token.toNat? then
      stack := mkRawNatLit n :: stack
    else
      let some op := token.toList.head? | throwError "empty token"
      let some (head, arity) := dictionary[op.toNat - 65]? | throwError "bad constructor"
      let mut e := head
      for _ in [0:arity] do
        let x :: rest := stack | throwError "missing field"
        stack := rest
        e := mkApp e x
      stack := e :: stack
  let [result] := stack | throwError "extra data"
  return result

end OddMidLiterals
