import Lean.CoreM
import Lean.Replay

/-!
Replay desde un entorno vacío, limitado al cierre transitivo de las constantes de las que depende
cada teorema indicado. Es la misma llamada que `leanchecker --fresh` (`Lean.Kernel.Environment.replay`
sobre `mkEmptyEnvironment`), pero sin las constantes de Mathlib que el teorema no usa.

Uso: lake env lean --run ReplayCierre.lean Modulo Teorema₁ Teorema₂ …
-/

open Lean

/-- Constantes de las que depende `ci`, incluidas las del bloque inductivo completo. -/
def deps (env : Environment) (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  match ci with
  | .inductInfo v =>
    out := out ++ v.ctors.toArray ++ v.all.toArray
    for n in v.all do
      if env.constants.contains (mkRecName n) then out := out.push (mkRecName n)
  | .ctorInfo v => out := out.push v.induct
  | .recInfo v =>
    out := out ++ v.all.toArray
    for r in v.rules do out := out ++ r.rhs.getUsedConstants
  | _ => pure ()
  return out

unsafe def cierre (env : Environment) (raices : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut pila := raices
  let mut res : Std.HashMap Name ConstantInfo := {}
  while h : pila.size > 0 do
    let n := pila[pila.size - 1]
    pila := pila.pop
    if res.contains n then continue
    -- `find?` sobre las tablas de los `.olean`: devuelve la constante completa, con su prueba
    match env.constants.map₁[n]? with
    | none => throw <| IO.userError s!"constante desconocida: {n}"
    | some ci =>
      res := res.insert n ci
      for d in deps env ci do
        unless res.contains d do pila := pila.push d
  return res

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | [] | [_] => IO.eprintln "uso: ReplayCierre.lean Modulo Teorema…"; return 2
  | m :: ts =>
    Lean.withImportModules #[{module := m.toName}] {} fun env => do
      IO.println s!"constantes en el entorno importado: {env.constants.map₁.size}"
      -- El núcleo usa estas constantes sin nombrarlas: el cociente en bloque y los literales
      let base : Array Name := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq, ``Nat, ``String, ``Char,
        ``List, ``Char.ofNat, ``String.ofList]
      let cs ← cierre env (base ++ (ts.map String.toName).toArray)
      let ax := cs.toList.filter fun (_, c) => c matches .axiomInfo _
      let ui := cs.toList.filter fun (_, c) => c.isUnsafe || c.isPartial
      IO.println s!"cierre transitivo: {cs.size} constantes"
      IO.println s!"axiomas en el cierre: {ax.map (·.1)}"
      IO.println s!"constantes unsafe o partial en el cierre: {ui.map (·.1)}"
      -- C3. Report every dependency, including auxiliary declarations.
      for n in (cs.toList.map Prod.fst).mergeSort Name.lt do
        IO.println s!"dep {n}"
      let t₀ ← IO.monoMsNow
      let nuevo ← (← mkEmptyEnvironment).toKernelEnv.replay cs
      let t₁ ← IO.monoMsNow
      for t in ts do
        match nuevo.find? t.toName with
        | some c =>
          let igual := match env.constants.map₁[t.toName]? with
            | some c' => c.type == c'.type
            | none => false
          IO.println s!"aceptado por el núcleo desde cero: {t} (mismo enunciado: {igual})"
        | none => throw <| IO.userError s!"no se ha añadido {t}"
      IO.println s!"replay completo en {(t₁ - t₀) / 1000} s"
      return 0
