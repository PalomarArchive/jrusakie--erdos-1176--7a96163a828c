import Lean4Lean.Replay
import Lean.Replay

/- OpenAI Codex, #1176 replay check. The harness is external to the proof.
   Include types, proof terms (including opaque bodies), mutual blocks, eliminators,
   and recursor computation rules. Require identical exported types in two replays. -/
open Lean

def refs (e : Environment) (c : ConstantInfo) : Array Name := Id.run do
  let mut ns := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
  match c with
  | .inductInfo i =>
    ns := ns ++ i.ctors.toArray ++ i.all.toArray
    for t in i.all do
      if e.contains (mkRecName t) then ns := ns.push (mkRecName t)
  | .ctorInfo i => ns := ns.push i.induct
  | .recInfo i =>
    ns := ns ++ i.all.toArray
    for r in i.rules do ns := ns ++ r.rhs.getUsedConstants
  | _ => pure ()
  return ns

unsafe def main (a : List String) : IO UInt32 := do
  let mod :: first :: rest := a | throw <| IO.userError "module and target required"
  let names := (first :: rest).map String.toName
  initSearchPath (← findSysroot)
  Lean.withImportModules #[mod.toName] {} (trustLevel := 0) fun env => do
    let mut todo := names.toArray ++ #[``Quot,``Quot.mk,``Quot.ind,``Quot.lift,``Eq,``String,``Char,``Nat,``List,``Char.ofNat,``String.ofList]
    let mut cs : Std.HashMap Name ConstantInfo := {}
    while h : todo.size > 0 do
      let n := todo[todo.size - 1]
      todo := todo.pop
      if cs.contains n then continue
      let some c := env.constants.map₁[n]? | throw <| IO.userError s!"missing {n}"
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe/partial {n}"
      if c matches .axiomInfo _ then
        IO.println s!"axiom {n}"
        unless [``Quot.sound,``propext,``Classical.choice].contains n do throw <| IO.userError s!"unexpected axiom {n}"
      cs := cs.insert n c
      todo := todo ++ (refs env c)
    IO.println s!"closure {cs.size}"
    for n in (cs.toList.map Prod.fst).mergeSort Name.lt do
      IO.println s!"dep {n}"
    let k ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    let (added, alt) ← Lean4Lean.Replay.replay {newConstants := cs} (.empty mod.toName (stage₁ := false))
    IO.println s!"Lean4Lean added {added} declarations"
    for n in names do
      let some c := cs[n]? | throw <| IO.userError s!"missing target {n}"
      for e in [k,alt] do
        let some d := e.find? n | throw <| IO.userError s!"target not reconstructed {n}"
        unless d.type == c.type do throw <| IO.userError s!"type changed {n}"
      IO.println s!"BOTH OK {n}"
    return 0
